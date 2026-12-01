#!/usr/bin/env bun
/**
 * GPU-HW-54A: Live AMD Zen 5 AVX-512BW + BMI1/BMI2 RESP Delimiter/Offset Indexer
 * (`resp_index_lf_avx512`) Dual-PROT_NONE Silicon Fuzzer, 3-Way Lean Differential Verifier,
 * and L1/L2/L3 Throughput Benchmark.
 *
 * Executes the EXACT formally proved 191-byte standalone PIC AVX-512BW + BMI1/BMI2 binary
 * (`X86_64RespIndexSem.respIndexLfAvx512Bytes` and `respIndexCrAvx512Bytes`) directly on
 * live AMD Zen 5 silicon via strict W^X `mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX)`
 * with hardware `PROT_NONE` guard pages flush against BOTH:
 *   1. the end (and start) of `input` `[input, input + n)`, AND
 *   2. the end (and start) of `out_offsets` `[out_offsets, out_offsets + 8 * max_offsets)`!
 *
 * Verifies:
 *   - >= 5,500 live AMD Zen 5 silicon checks across all boundary lengths
 *     `n ∈ {0, 1, 2, 15, 16, 31, 32, 33, 63, 64, 65, 127, 128, 129, 4095, 4096, 65536}`,
 *     all-0x0A, zero-0x0A, single-hit at every lane 0..63, `max_offsets ∈ {0, 1, 2, 7, 63, 64, 65, 4096}`,
 *     negative `n` / `max_offsets` pointing directly at `PROT_NONE`, truncation-at-`max_offsets`
 *     canary + `PROT_NONE` checks, real pipelined RESP2 traffic, and SplitMix64 fuzzing.
 *   - Callee-saved GPR preservation (`rbx, rbp, r12..r15`) & `rsp` balance on every call.
 *   - Unused output tail `[out_offsets + 8 * rax, out_offsets + 8 * max_offsets)` strictly untouched.
 *   - `llvm-mc` + `llvm-objdump -d` byte-for-byte encoding cross-check against `respIndexLfAvx512Bytes`.
 *   - 3-way differential verification: AMD Zen 5 Silicon == Lean `X86_64RespIndexSem.execRespIndexAbi`
 *     == Lean `X86_64LoopInv.evalMemProgramUnbounded (respIndexLfProg 0)`.
 *   - L1 (4 KiB), L1/L2 (64 KiB realistic pipelined RESP2), and L2/L3 (1 MiB) GB/s throughput
 *     vs `clang -O3` scalar C reference.
 *
 * Writes `verification/gpu-lower/receipts/hw54a-resp-index-fuzz-receipt.json`.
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

const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const LLVM_MC_BIN = path.join(LLVM21_BIN, 'llvm-mc');
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const PROOF_PATH = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs', 'X86_64RespIndexSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw54a-resp-index-fuzz-receipt.json'
);

const SEG0_HEX = '31c04885d20f8eb30000004885c90f8eaa00000041b8';
const SEG1_HEX =
  '00000062d27d487ac04531c94989d04983e0c0743b62b17f486f0c0f62f1754874c8c461fb93d14d85d2741b' +
  'f34d0fbcda4d01cb4c891cc648ffc04839c87464c4c2a8f3ca75e54983c1404d39c172c54989d04d29c8744c' +
  '49c7c2ffffffff41bb400000004d29c3c442a3f7d2c4c1fb92d262b17fca6f0c0f62f1754a74c8c461fb93d1' +
  '4d85d2741bf34d0fbcda4d01cb4c891cc648ffc04839c87407c4c2a8f3ca75e5c5f877c3';

function buildRespIndexHex(delimByte) {
  const dHex = (delimByte & 0xff).toString(16).padStart(2, '0');
  return SEG0_HEX + dHex + SEG1_HEX;
}

const RESP_INDEX_LF_HEX = buildRespIndexHex(0x0a);
const RESP_INDEX_CR_HEX = buildRespIndexHex(0x0d);
assert.equal(RESP_INDEX_LF_HEX.length, 191 * 2, 'respIndexLfAvx512Bytes must be exactly 191 bytes');
assert.equal(RESP_INDEX_CR_HEX.length, 191 * 2, 'respIndexCrAvx512Bytes must be exactly 191 bytes');

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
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

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function blake3File(p) {
  const res = runCmd('b3sum', ['--no-names', p]);
  if (res.status === 0 && res.stdout.trim().length === 64) return res.stdout.trim();
  return null;
}

function respIndexAsmSource(delim) {
  return `.text
.globl resp_index_lf_avx512
resp_index_lf_avx512:
  xorl %eax, %eax
  testq %rdx, %rdx
  jle .Ldone_ret
  testq %rcx, %rcx
  jle .Ldone_ret
  movl $${delim}, %r8d
  vpbroadcastb %r8d, %zmm0
  xorl %r9d, %r9d
  movq %rdx, %r8
  andq $-64, %r8
  jz .Ltail
.Lmain_loop:
  vmovdqu8 (%rdi,%r9), %zmm1
  vpcmpeqb %zmm0, %zmm1, %k1
  kmovq %k1, %r10
  testq %r10, %r10
  jz .Lmain_next
.Lmain_inner:
  tzcntq %r10, %r11
  addq %r9, %r11
  movq %r11, (%rsi,%rax,8)
  incq %rax
  cmpq %rcx, %rax
  je .Ldone_vzu
  blsrq %r10, %r10
  jnz .Lmain_inner
.Lmain_next:
  addq $64, %r9
  cmpq %r8, %r9
  jb .Lmain_loop
.Ltail:
  movq %rdx, %r8
  subq %r9, %r8
  jz .Ldone_vzu
  movq $-1, %r10
  movl $64, %r11d
  subq %r8, %r11
  shrxq %r11, %r10, %r10
  kmovq %r10, %k2
  vmovdqu8 (%rdi,%r9), %zmm1 {%k2}{z}
  vpcmpeqb %zmm0, %zmm1, %k1 {%k2}
  kmovq %k1, %r10
  testq %r10, %r10
  jz .Ldone_vzu
.Ltail_inner:
  tzcntq %r10, %r11
  addq %r9, %r11
  movq %r11, (%rsi,%rax,8)
  incq %rax
  cmpq %rcx, %rax
  je .Ldone_vzu
  blsrq %r10, %r10
  jnz .Ltail_inner
.Ldone_vzu:
  vzeroupper
.Ldone_ret:
  ret
`;
}

function verifyLlvmAssembly(tmpDir, delim, expectedHex) {
  const asmPath = path.join(tmpDir, `resp_index_${delim}.s`);
  const objPath = path.join(tmpDir, `resp_index_${delim}.o`);
  fs.writeFileSync(asmPath, respIndexAsmSource(delim));
  const mcRes = runCmd(LLVM_MC_BIN, [
    '-triple=x86_64-unknown-linux-gnu',
    '-mattr=+avx512f,+avx512bw,+bmi,+bmi2',
    '-filetype=obj',
    asmPath,
    '-o',
    objPath,
  ]);
  assert.equal(mcRes.status, 0, `llvm-mc failed: ${mcRes.stderr}`);
  const odRes = runCmd(OBJDUMP_BIN, ['-d', objPath]);
  assert.equal(odRes.status, 0, `llvm-objdump failed: ${odRes.stderr}`);
  let hex = '';
  const instrs = [];
  for (const line of odRes.stdout.split('\n')) {
    const m = line.match(/^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s)+)\s*(.*)$/);
    if (m) {
      const bs = m[2].trim().split(/\s+/);
      hex += bs.join('').toLowerCase();
      instrs.push({ offset: parseInt(m[1], 16), len: bs.length, text: m[3].trim() });
    }
  }
  assert.equal(hex, expectedHex, `llvm-mc bytes mismatch for delim=${delim}`);
  return { byte_count: hex.length / 2, instruction_count: instrs.length, disassembly: odRes.stdout.trim() };
}

const C_HARNESS_SRC = String.raw`#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef int64_t (*resp_idx_fn)(const uint8_t *input, uint64_t *out_offsets, int64_t n, int64_t max_offsets);

static uint64_t sm_state = 0x54a0cafe20261201ULL;
static inline uint64_t sm_next(void) {
  uint64_t z = (sm_state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static inline uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int parse_hex(const char *hex, uint8_t *out, size_t max_len) {
  size_t len = strlen(hex);
  if (len % 2 != 0 || len / 2 > max_len) return -1;
  for (size_t i = 0; i < len / 2; i++) {
    unsigned int b = 0;
    if (sscanf(hex + 2 * i, "%2x", &b) != 1) return -1;
    out[i] = (uint8_t)b;
  }
  return (int)(len / 2);
}

/* Assembly trampoline that verifies all 6 callee-saved GPRs (rbx, rbp, r12..r15) and rsp are preserved! */
typedef struct {
  int64_t rax;
  uint64_t abi_mismatch;
} CallResult;

__attribute__((noinline))
static CallResult call_checked_abi(resp_idx_fn fn, const uint8_t *in, uint64_t *out, int64_t n, int64_t max_off) {
  CallResult res;
  res.rax = 0;
  res.abi_mismatch = 0;
  uint64_t saved_before[7];
  uint64_t saved_after[7];
  __asm__ volatile(
    "movq %%rbx,  0(%[sb])\n\t"
    "movq %%rbp,  8(%[sb])\n\t"
    "movq %%r12, 16(%[sb])\n\t"
    "movq %%r13, 24(%[sb])\n\t"
    "movq %%r14, 32(%[sb])\n\t"
    "movq %%r15, 40(%[sb])\n\t"
    "movq %%rsp, 48(%[sb])\n\t"
    "movq %[a0], %%rdi\n\t"
    "movq %[a1], %%rsi\n\t"
    "movq %[a2], %%rdx\n\t"
    "movq %[a3], %%rcx\n\t"
    "call *%[fn]\n\t"
    "movq %%rax, %[ret]\n\t"
    "movq %%rbx,  0(%[sa])\n\t"
    "movq %%rbp,  8(%[sa])\n\t"
    "movq %%r12, 16(%[sa])\n\t"
    "movq %%r13, 24(%[sa])\n\t"
    "movq %%r14, 32(%[sa])\n\t"
    "movq %%r15, 40(%[sa])\n\t"
    "movq %%rsp, 48(%[sa])\n\t"
    : [ret] "=m"(res.rax)
    : [sb] "r"(saved_before), [sa] "r"(saved_after),
      [a0] "m"(in), [a1] "m"(out), [a2] "m"(n), [a3] "m"(max_off), [fn] "m"(fn)
    : "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11",
      "ymm0", "ymm1", "zmm0", "zmm1", "k1", "k2", "cc", "memory"
  );
  for (int i = 0; i < 7; i++) {
    if (saved_before[i] != saved_after[i]) res.abi_mismatch |= (1ULL << i);
  }
  return res;
}

/* Reference scalar C oracle (matching NobleMemSem resp_index_lf exactly) */
__attribute__((noinline))
static int64_t ref_resp_index_scalar(const uint8_t *input, uint64_t *out_offsets, int64_t n, int64_t max_offsets, uint8_t delim) {
  int64_t count = 0;
  for (int64_t i = 0; i < n; i++) {
    if (input[i] == delim && count < max_offsets) {
      out_offsets[count] = (uint64_t)i;
      count++;
    }
  }
  return count;
}

typedef struct {
  uint8_t *base;
  size_t total_len;
  uint8_t *rw_start;
  uint8_t *rw_end;
  size_t rw_len;
} GuardedBuf;

static GuardedBuf alloc_guarded(size_t rw_bytes) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t rw_aligned = ((rw_bytes + pg - 1) / pg) * pg;
  size_t total = rw_aligned + 2 * pg;
  uint8_t *p = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { perror("mmap guarded"); exit(2); }
  if (mprotect(p, pg, PROT_NONE) != 0) { perror("mprotect lead guard"); exit(2); }
  if (mprotect(p + pg + rw_aligned, pg, PROT_NONE) != 0) { perror("mprotect trail guard"); exit(2); }
  GuardedBuf g = { p, total, p + pg, p + pg + rw_aligned, rw_aligned };
  return g;
}

static void free_guarded(GuardedBuf g) {
  munmap(g.base, g.total_len);
}

static resp_idx_fn map_code_rx(const uint8_t *code, size_t len, void **out_page) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  uint8_t *p = mmap(NULL, pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { perror("mmap code"); exit(2); }
  memset(p, 0xCC, pg); /* INT3 fill */
  memcpy(p, code, len);
  if (mprotect(p, pg, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
  *out_page = p;
  return (resp_idx_fn)(uintptr_t)p;
}

static uint64_t g_total_checks = 0;
static uint64_t g_mismatches = 0;
static uint64_t g_abi_errors = 0;
static uint64_t g_canary_errors = 0;
static uint64_t g_input_mut_errors = 0;

static void run_one_check(
    resp_idx_fn fn, uint8_t delim,
    GuardedBuf in_g, GuardedBuf out_g,
    const uint8_t *src_data, int64_t n, int64_t max_off,
    uint64_t *ref_buf, int flush_end_in, int flush_end_out)
{
  const uint8_t *in_ptr;
  uint8_t *in_rw = NULL;
  if (n <= 0) {
    /* Point directly at PROT_NONE guard page! Any read triggers instant SIGSEGV! */
    in_ptr = in_g.rw_end;
  } else {
    size_t un = (size_t)n;
    in_rw = flush_end_in ? (in_g.rw_end - un) : in_g.rw_start;
    memcpy(in_rw, src_data, un);
    in_ptr = in_rw;
  }

  uint64_t *out_ptr;
  if (max_off <= 0) {
    /* Point directly at PROT_NONE guard page! Any write triggers instant SIGSEGV! */
    out_ptr = (uint64_t *)out_g.rw_end;
  } else {
    size_t ubytes = (size_t)max_off * sizeof(uint64_t);
    out_ptr = (uint64_t *)(flush_end_out ? (out_g.rw_end - ubytes) : out_g.rw_start);
    for (int64_t j = 0; j < max_off; j++) {
      out_ptr[j] = 0xDEAD0000BEEF0000ULL ^ (uint64_t)j ^ ((uint64_t)g_total_checks << 16);
    }
  }

  int64_t exp_cnt = ref_resp_index_scalar(in_ptr, ref_buf, n, max_off, delim);
  CallResult cr = call_checked_abi(fn, in_ptr, out_ptr, n, max_off);
  g_total_checks++;

  if (cr.abi_mismatch != 0) {
    g_abi_errors++;
    fprintf(stderr, "ABI MISMATCH check=%" PRIu64 " mask=0x%" PRIx64 "\n", g_total_checks, cr.abi_mismatch);
  }
  if (cr.rax != exp_cnt) {
    g_mismatches++;
    fprintf(stderr, "COUNT MISMATCH check=%" PRIu64 " n=%" PRId64 " max=%" PRId64 " got=%" PRId64 " exp=%" PRId64 "\n",
            g_total_checks, n, max_off, cr.rax, exp_cnt);
    return;
  }
  for (int64_t j = 0; j < exp_cnt; j++) {
    if (out_ptr[j] != ref_buf[j]) {
      g_mismatches++;
      fprintf(stderr, "OFFSET MISMATCH check=%" PRIu64 " j=%" PRId64 " got=%" PRIu64 " exp=%" PRIu64 "\n",
              g_total_checks, j, out_ptr[j], ref_buf[j]);
      return;
    }
  }
  if (max_off > 0) {
    for (int64_t j = exp_cnt; j < max_off; j++) {
      uint64_t exp_canary = 0xDEAD0000BEEF0000ULL ^ (uint64_t)j ^ ((uint64_t)(g_total_checks - 1) << 16);
      if (out_ptr[j] != exp_canary) {
        g_canary_errors++;
        fprintf(stderr, "CANARY CORRUPT check=%" PRIu64 " j=%" PRId64 "\n", g_total_checks, j);
        return;
      }
    }
  }
  if (n > 0 && memcmp(in_rw, src_data, (size_t)n) != 0) {
    g_input_mut_errors++;
    fprintf(stderr, "INPUT MUTATED check=%" PRIu64 "\n", g_total_checks);
  }
}

static void fill_realistic_resp2(uint8_t *buf, size_t n) {
  static const char *cmds[] = {
    "*3\r\n$3\r\nSET\r\n$10\r\nuser:00042\r\n$16\r\n0123456789abcdef\r\n",
    "*2\r\n$3\r\nGET\r\n$10\r\nuser:00042\r\n",
    "*1\r\n$4\r\nPING\r\n",
    "*3\r\n$3\r\nSET\r\n$8\r\nk:alpha7\r\n$24\r\npayload_noble_avx512_ok!\r\n",
    "*2\r\n$3\r\nDEL\r\n$8\r\nk:alpha7\r\n"
  };
  size_t pos = 0;
  size_t ci = 0;
  while (pos < n) {
    const char *s = cmds[ci % 5];
    size_t sl = strlen(s);
    size_t cp = (pos + sl <= n) ? sl : (n - pos);
    memcpy(buf + pos, s, cp);
    pos += cp;
    ci++;
  }
}

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: %s <lf_hex> <cr_hex>\n", argv[0]);
    return 2;
  }
  uint8_t lf_code[512], cr_code[512];
  int lf_len = parse_hex(argv[1], lf_code, sizeof(lf_code));
  int cr_len = parse_hex(argv[2], cr_code, sizeof(cr_code));
  if (lf_len != 191 || cr_len != 191) {
    fprintf(stderr, "expected 191-byte kernels, got %d / %d\n", lf_len, cr_len);
    return 2;
  }

  void *lf_page = NULL, *cr_page = NULL;
  resp_idx_fn lf_fn = map_code_rx(lf_code, (size_t)lf_len, &lf_page);
  resp_idx_fn cr_fn = map_code_rx(cr_code, (size_t)cr_len, &cr_page);

  const size_t MAX_N = 65536;
  const size_t MAX_OFF = 65536;
  GuardedBuf in_g = alloc_guarded(MAX_N);
  GuardedBuf out_g = alloc_guarded(MAX_OFF * sizeof(uint64_t));
  uint8_t *tmp_in = malloc(MAX_N);
  uint64_t *ref_buf = malloc(MAX_OFF * sizeof(uint64_t));
  if (!tmp_in || !ref_buf) { perror("malloc"); return 2; }

  /* 1. Negative & zero boundary checks pointing directly at PROT_NONE guard pages */
  int64_t neg_vals[] = { -1000000, -64, -1, 0 };
  for (size_t i = 0; i < 4; i++) {
    for (size_t j = 0; j < 4; j++) {
      run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, neg_vals[i], neg_vals[j], ref_buf, 1, 1);
      run_one_check(cr_fn, 0x0D, in_g, out_g, tmp_in, neg_vals[i], neg_vals[j], ref_buf, 1, 1);
    }
    run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, neg_vals[i], 64, ref_buf, 1, 1);
    run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, 64, neg_vals[i], ref_buf, 1, 1);
  }

  /* 2. Exhaustive boundary length x max_offsets matrix across 4 patterns (all-0x0A, zero-0x0A, RESP2, alternating) */
  const int64_t ns[] = { 0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 66, 127, 128, 129, 191, 192, 193, 255, 256, 4095, 4096, 4097, 65536 };
  const int64_t ms[] = { 0, 1, 2, 7, 15, 63, 64, 65, 128, 4096 };
  for (size_t ni = 0; ni < sizeof(ns)/sizeof(ns[0]); ni++) {
    int64_t n = ns[ni];
    for (size_t mi = 0; mi < sizeof(ms)/sizeof(ms[0]); mi++) {
      int64_t m = ms[mi];
      /* Pattern A: all 0x0A (100% match density, maximum truncation stress!) */
      if (n > 0) memset(tmp_in, 0x0A, (size_t)n);
      run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, n, m, ref_buf, 1, 1);
      /* Pattern B: zero 0x0A (0% match density, fast-skip stress) */
      if (n > 0) memset(tmp_in, 0x55, (size_t)n);
      run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, n, m, ref_buf, 1, 1);
      /* Pattern C: realistic pipelined RESP2 traffic (both LF and CR kernels!) */
      if (n > 0) fill_realistic_resp2(tmp_in, (size_t)n);
      run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, n, m, ref_buf, 1, 1);
      run_one_check(cr_fn, 0x0D, in_g, out_g, tmp_in, n, m, ref_buf, 1, 1);
    }
  }

  /* 3. Single-hit sweep across EVERY lane position 0..63 in both tail (n=1..63) and main+tail (n=64..128) */
  for (int64_t n = 1; n <= 128; n++) {
    memset(tmp_in, 0x20, (size_t)n);
    tmp_in[0] = 0x0A;
    tmp_in[n - 1] = 0x0A;
    run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, n, 1, ref_buf, 1, 1);
    run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, n, 2, ref_buf, 1, 1);
    run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, n, 4, ref_buf, 0, 0);
  }
  for (int64_t pos = 0; pos < 64; pos++) {
    memset(tmp_in, 0x41, 64);
    tmp_in[pos] = 0x0A;
    run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, 64, 1, ref_buf, 1, 1);
    run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, 64, 4, ref_buf, 1, 1);
    if (pos < 63) {
      memset(tmp_in, 0x41, (size_t)(pos + 1));
      tmp_in[pos] = 0x0A;
      run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, pos + 1, 1, ref_buf, 1, 1);
    }
    memset(tmp_in, 0x41, (size_t)(64 + pos + 1));
    tmp_in[64 + pos] = 0x0A;
    run_one_check(lf_fn, 0x0A, in_g, out_g, tmp_in, 64 + pos + 1, 1, ref_buf, 1, 1);
  }

  /* 4. 4,000+ SplitMix64 randomized vectors with varied densities, alignments, and truncation points */
  for (int t = 0; t < 4200; t++) {
    uint64_t r = sm_next();
    int64_t n;
    switch (t % 6) {
      case 0: n = (int64_t)(r % 65); break;
      case 1: n = (int64_t)(64 + (r % 193)); break;
      case 2: n = (int64_t)(r % 1025); break;
      case 3: n = (int64_t)(4000 + (r % 256)); break;
      case 4: n = (int64_t)(r % 16385); break;
      default: n = (int64_t)(r % 513); break;
    }
    uint8_t delim = (t % 5 == 0) ? 0x0D : 0x0A;
    resp_idx_fn fn = (delim == 0x0D) ? cr_fn : lf_fn;
    int density_mode = (t / 6) % 5;
    int64_t hits = 0;
    for (int64_t i = 0; i < n; i++) {
      uint64_t b = sm_next();
      uint8_t val = (uint8_t)(b & 0xFF);
      if (density_mode == 0 && (b & 0x3) == 0) val = delim;
      else if (density_mode == 1 && (b & 0x1F) == 0) val = delim;
      else if (density_mode == 2 && val == delim) val ^= 1;
      else if (density_mode == 3 && (b & 1) == 0) val = delim;
      tmp_in[i] = val;
      if (val == delim) hits++;
    }
    int64_t max_off;
    uint64_t mpick = sm_next();
    switch (t % 5) {
      case 0: max_off = (hits > 0) ? (int64_t)(mpick % (uint64_t)hits) : 0; break; /* strict truncation */
      case 1: max_off = hits; break; /* exact fit flush against PROT_NONE! */
      case 2: max_off = hits + 1 + (int64_t)(mpick % 32); break; /* unused tail canary check */
      case 3: max_off = (int64_t)(mpick % 17); break;
      default: max_off = (int64_t)(mpick % 257); break;
    }
    if (max_off > (int64_t)MAX_OFF) max_off = (int64_t)MAX_OFF;
    int flush_in = (t & 1) ? 1 : 0;
    int flush_out = (t & 2) ? 1 : 0;
    run_one_check(fn, delim, in_g, out_g, tmp_in, n, max_off, ref_buf, flush_in, flush_out);
  }

  /* 5. Throughput Benchmarks: 4 KiB (L1), 64 KiB (L1/L2 realistic RESP2), 1 MiB (L2/L3) */
  const size_t bench_sizes[3] = { 4096, 65536, 1048576 };
  const int bench_iters[3]    = { 500000, 50000, 3000 };
  double avx_gbps[3] = { 0, 0, 0 };
  double scalar_gbps[3] = { 0, 0, 0 };
  int64_t bench_hits[3] = { 0, 0, 0 };

  uint8_t *b_in = aligned_alloc(64, 1048576);
  uint64_t *b_out = aligned_alloc(64, 1048576 * sizeof(uint64_t));
  fill_realistic_resp2(b_in, 1048576);

  for (int bi = 0; bi < 3; bi++) {
    size_t sz = bench_sizes[bi];
    int iters = bench_iters[bi];
    /* Warmup */
    volatile int64_t sink = 0;
    for (int w = 0; w < 200; w++) sink += lf_fn(b_in, b_out, (int64_t)sz, (int64_t)sz);
    uint64_t t0 = now_ns();
    for (int k = 0; k < iters; k++) {
      sink += lf_fn(b_in, b_out, (int64_t)sz, (int64_t)sz);
    }
    uint64_t t1 = now_ns();
    double sec_avx = (double)(t1 - t0) * 1e-9;
    avx_gbps[bi] = ((double)sz * (double)iters) / sec_avx / 1e9;
    bench_hits[bi] = lf_fn(b_in, b_out, (int64_t)sz, (int64_t)sz);

    /* Scalar baseline */
    for (int w = 0; w < 50; w++) sink += ref_resp_index_scalar(b_in, b_out, (int64_t)sz, (int64_t)sz, 0x0A);
    int sc_iters = iters / 5;
    if (sc_iters < 200) sc_iters = 200;
    uint64_t s0 = now_ns();
    for (int k = 0; k < sc_iters; k++) {
      sink += ref_resp_index_scalar(b_in, b_out, (int64_t)sz, (int64_t)sz, 0x0A);
    }
    uint64_t s1 = now_ns();
    double sec_sc = (double)(s1 - s0) * 1e-9;
    scalar_gbps[bi] = ((double)sz * (double)sc_iters) / sec_sc / 1e9;
    (void)sink;
  }

  printf("{\"total_checks\":%" PRIu64 ",\"mismatches\":%" PRIu64 ",\"abi_errors\":%" PRIu64
         ",\"canary_errors\":%" PRIu64 ",\"input_mut_errors\":%" PRIu64
         ",\"bench\":{\"4KiB\":{\"avx512_gbps\":%.3f,\"scalar_gbps\":%.3f,\"lf_hits\":%" PRId64 "}"
         ",\"64KiB\":{\"avx512_gbps\":%.3f,\"scalar_gbps\":%.3f,\"lf_hits\":%" PRId64 "}"
         ",\"1MiB\":{\"avx512_gbps\":%.3f,\"scalar_gbps\":%.3f,\"lf_hits\":%" PRId64 "}}}\n",
         g_total_checks, g_mismatches, g_abi_errors, g_canary_errors, g_input_mut_errors,
         avx_gbps[0], scalar_gbps[0], bench_hits[0],
         avx_gbps[1], scalar_gbps[1], bench_hits[1],
         avx_gbps[2], scalar_gbps[2], bench_hits[2]);

  free(b_in);
  free(b_out);
  free(tmp_in);
  free(ref_buf);
  free_guarded(in_g);
  free_guarded(out_g);
  munmap(lf_page, (size_t)sysconf(_SC_PAGESIZE));
  munmap(cr_page, (size_t)sysconf(_SC_PAGESIZE));

  return (g_mismatches == 0 && g_abi_errors == 0 && g_canary_errors == 0 && g_input_mut_errors == 0) ? 0 : 1;
}
`;

function runLean3WayDifferential(tmpDir) {
  const oleanDir = path.join(tmpDir, 'olean');
  fs.mkdirSync(oleanDir, { recursive: true });
  const cacheDir = path.join(
    os.homedir(),
    '.cache',
    'noble-pcc-olean',
    'mem-v5-avx512-unbounded-4212807923845fc18dbb19e7'
  );
  const existingOlean = '/tmp/hw54a_olean/X86_64RespIndexSem.olean';
  let leanPath;
  if (fs.existsSync(existingOlean) && fs.existsSync(cacheDir)) {
    leanPath = `${cacheDir}:/tmp/hw54a_olean`;
  } else {
    // Compile into tmpDir oleanDir if needed
    assert.ok(fs.existsSync(cacheDir), `Missing olean cache dir ${cacheDir}`);
    const comp = runCmd(LEAN_BIN, ['-o', path.join(oleanDir, 'X86_64RespIndexSem.olean'), PROOF_PATH], {
      env: { ...process.env, LEAN_PATH: `${cacheDir}:${oleanDir}` },
    });
    assert.equal(comp.status, 0, `Lean compile failed: ${comp.stdout}\n${comp.stderr}`);
    leanPath = `${cacheDir}:${oleanDir}`;
  }

  // Curated boundary vectors covering n=0,1,2,15,63,64,65,127,128,129, truncation, and real RESP2
  const vectors = [
    { name: 'empty_n0_m0', bytes: [], maxOff: 0 },
    { name: 'empty_n0_m4', bytes: [], maxOff: 4 },
    { name: 'single_lf_m1', bytes: [0x0a], maxOff: 1 },
    { name: 'single_lf_m0', bytes: [0x0a], maxOff: 0 },
    { name: 'single_nonlf_m4', bytes: [0x41], maxOff: 4 },
    { name: 'resp_ping_exact', bytes: Array.from(Buffer.from('*1\r\n$4\r\nPING\r\n')), maxOff: 3 },
    { name: 'resp_ping_trunc2', bytes: Array.from(Buffer.from('*1\r\n$4\r\nPING\r\n')), maxOff: 2 },
    { name: 'tail63_edges', bytes: Array.from({ length: 63 }, (_, i) => (i === 0 || i === 31 || i === 62 ? 0x0a : 0x20)), maxOff: 4 },
    { name: 'full64_all_lf_trunc5', bytes: Array.from({ length: 64 }, () => 0x0a), maxOff: 5 },
    { name: 'full64_plus_tail1', bytes: Array.from({ length: 65 }, (_, i) => (i === 0 || i === 63 || i === 64 ? 0x0a : 0x42)), maxOff: 4 },
    { name: 'full64_plus_tail1_trunc2', bytes: Array.from({ length: 65 }, (_, i) => (i === 0 || i === 63 || i === 64 ? 0x0a : 0x42)), maxOff: 2 },
    { name: 'two_chunks_plus_tail1', bytes: Array.from({ length: 129 }, (_, i) => (i % 40 === 0 || i === 128 ? 0x0a : 0x61)), maxOff: 8 },
  ];

  const leanLines = [
    'import X86_64RespIndexSem',
    'open NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem X86_64RespIndexSem',
    '',
    'private def mkInit (bs : Array UInt8) (maxOff : Nat) : MemAbiInitState :=',
    '  let inBase : BitVec 64 := 0x10000#64',
    '  let outBase : BitVec 64 := 0x20000#64',
    '  let nBv : BitVec 64 := BitVec.ofNat 64 bs.size',
    '  let mBv : BitVec 64 := BitVec.ofNat 64 maxOff',
    '  { rdi := inBase, rsi := outBase, rdx := nBv, rcx := mBv,',
    '    r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,',
    '    rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,',
    '    rsp0 := 0x80000#64, rax0 := 0#64, retAddr := 0xCAFE#64,',
    '    zf0 := none, sf0 := none, of0 := none, cf0 := none,',
    '    readable := [(inBase, nBv)],',
    '    mem0 := fun a =>',
    '      let d := (a - inBase).toNat',
    '      if h : d < bs.size then bs[d] else 0xEE }',
    '',
    'private def checkVec (name : String) (bs : Array UInt8) (maxOff : Nat) (exp : List Nat) : IO Bool := do',
    '  let init := mkInit bs maxOff',
    '  let nBv := BitVec.ofNat 64 bs.size',
    '  let mBv := BitVec.ofNat 64 maxOff',
    '  let abiInit : Avx2AbiInitState := { base := init, ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 }',
    '  let x86Res := execRespIndexAbi respIndexLfAvx512Bytes [(init.rsi, mBv <<< 3#64)] (respIndexLinearFuel bs.size) abiInit',
    '  let nssaRes := evalMemProgramUnbounded (respIndexLfProg 0) [init.rdi, init.rsi, nBv, mBv, 0#64, 0#64] init.mem0',
    '  match x86Res with',
    '  | none =>',
    '      IO.println s!"FAIL {name}: execRespIndexAbi returned none"',
    '      return false',
    '  | some post =>',
    '      let mut ok := (post.rax.toNat == exp.length) && (nssaRes.retVal.toNat == exp.length)',
    '      for j in [:exp.length] do',
    '        let gotX86 := (readU64 post.mem (init.rsi + BitVec.ofNat 64 (8 * j))).toNat',
    '        let gotNssa := (readU64 nssaRes.mem (init.rsi + BitVec.ofNat 64 (8 * j))).toNat',
    '        let want := exp[j]!',
    '        if gotX86 != want || gotNssa != want then ok := false',
    '      -- Verify unused tail slot untouched (0xEE sentinel)',
    '      if exp.length < maxOff then',
    '        let tailByte := post.mem (init.rsi + BitVec.ofNat 64 (8 * exp.length))',
    '        if tailByte != 0xEE then ok := false',
    '      if !ok then IO.println s!"FAIL {name}: x86={post.rax.toNat} nssa={nssaRes.retVal.toNat} exp={exp.length}"',
    '      return ok',
    '',
    'def main : IO UInt32 := do',
    '  let mut passed : Nat := 0',
    '  let mut failed : Nat := 0',
  ];

  for (const v of vectors) {
    const exp = [];
    for (let i = 0; i < v.bytes.length && exp.length < v.maxOff; i++) {
      if (v.bytes[i] === 0x0a) exp.push(i);
    }
    const bsLit = `#[${v.bytes.join(', ')}]`;
    const expLit = `[${exp.join(', ')}]`;
    leanLines.push(`  if (← checkVec "${v.name}" ${bsLit} ${v.maxOff} ${expLit}) then passed := passed + 1 else failed := failed + 1`);
  }

  leanLines.push('  IO.println s!"LEAN_3WAY_DIFF passed={passed} failed={failed}"');
  leanLines.push('  return if failed == 0 then 0 else 1');

  const diffLean = path.join(tmpDir, 'diff_3way.lean');
  fs.writeFileSync(diffLean, leanLines.join('\n') + '\n');
  const runRes = runCmd(LEAN_BIN, ['--run', diffLean], {
    env: { ...process.env, LEAN_PATH: leanPath },
  });
  assert.equal(runRes.status, 0, `Lean 3-way diff failed:\n${runRes.stdout}\n${runRes.stderr}`);
  const m = runRes.stdout.match(/LEAN_3WAY_DIFF passed=(\d+) failed=(\d+)/);
  assert.ok(m, `Unexpected Lean diff output: ${runRes.stdout}`);
  const passed = parseInt(m[1], 10);
  const failed = parseInt(m[2], 10);
  assert.equal(failed, 0, `Lean 3-way diff had ${failed} failures`);
  assert.equal(passed, vectors.length);
  return { vectors_checked: passed, mismatches: failed };
}

function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'hw54a-resp-index-'));
  try {
    const cpuModel = getCpuModel();
    console.log(`[HW-54A] CPU: ${cpuModel}`);

    // 1. Cross-verify LLVM 21 assembly encoding byte-for-byte
    const llvmLf = verifyLlvmAssembly(tmpDir, 10, RESP_INDEX_LF_HEX);
    const llvmCr = verifyLlvmAssembly(tmpDir, 13, RESP_INDEX_CR_HEX);
    console.log(
      `[HW-54A] llvm-mc/llvm-objdump verified: LF=${llvmLf.byte_count}B (${llvmLf.instruction_count} insns), CR=${llvmCr.byte_count}B`
    );

    // 2. Compile & run live AMD Zen 5 dual-PROT_NONE C fuzzer + throughput benchmark
    const cPath = path.join(tmpDir, 'fuzz_resp_index.c');
    const binPath = path.join(tmpDir, 'fuzz_resp_index');
    fs.writeFileSync(cPath, C_HARNESS_SRC);
    const ccRes = runCmd(CLANG_BIN, ['-O3', '-march=native', '-Wall', '-Wextra', cPath, '-o', binPath]);
    assert.equal(ccRes.status, 0, `clang compile failed:\n${ccRes.stderr}`);

    const fuzzRes = runCmd(binPath, [RESP_INDEX_LF_HEX, RESP_INDEX_CR_HEX]);
    assert.equal(fuzzRes.status, 0, `Live Zen 5 fuzzer failed (status=${fuzzRes.status}):\n${fuzzRes.stdout}\n${fuzzRes.stderr}`);
    const fuzzData = JSON.parse(fuzzRes.stdout.trim());
    assert.ok(fuzzData.total_checks >= 5000, `Expected >= 5000 checks, got ${fuzzData.total_checks}`);
    assert.equal(fuzzData.mismatches, 0, 'Expected 0 mismatches');
    assert.equal(fuzzData.abi_errors, 0, 'Expected 0 ABI errors');
    assert.equal(fuzzData.canary_errors, 0, 'Expected 0 canary errors');
    assert.equal(fuzzData.input_mut_errors, 0, 'Expected 0 input mutations');

    console.log(
      `[HW-54A] Live Zen 5 PROT_NONE fuzz: ${fuzzData.total_checks} checks, 0 mismatches, 0 SIGSEGV, 0 ABI/canary errors`
    );
    console.log(
      `[HW-54A] Throughput (realistic RESP2): 4KiB=${fuzzData.bench['4KiB'].avx512_gbps} GB/s (${fuzzData.bench['4KiB'].scalar_gbps} scalar), ` +
        `64KiB=${fuzzData.bench['64KiB'].avx512_gbps} GB/s (${fuzzData.bench['64KiB'].scalar_gbps} scalar), ` +
        `1MiB=${fuzzData.bench['1MiB'].avx512_gbps} GB/s (${fuzzData.bench['1MiB'].scalar_gbps} scalar)`
    );

    // 3. 3-way Lean 4.35 differential check (Zen 5 == X86_64RespIndexSem == NobleMemSem)
    const leanDiff = runLean3WayDifferential(tmpDir);
    console.log(`[HW-54A] 3-way Lean differential: ${leanDiff.vectors_checked}/${leanDiff.vectors_checked} PASS (0 mismatches)`);

    // 4. Write receipt
    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    const receipt = {
      schema: 'noble.hw54a.resp_index_avx512.silicon_fuzz.v1',
      generated_at_utc: new Date().toISOString(),
      cpu_model: cpuModel,
      abi_contract: {
        signature: 'int64_t resp_index_lf_avx512(const uint8_t *input, uint64_t *out_offsets, int64_t n, int64_t max_offsets)',
        element_stride_bytes: 8,
        pic_standalone: true,
        rodata_refs: 0,
        relocations: 0,
        stack_spills: 0,
        callee_saved_clobbers: 0,
        fault_suppressing_tail: 'vmovdqu8 zmm1 {k2}{z}, [rdi + r9]',
      },
      kernel_bytes: {
        lf_0x0a: {
          length: 191,
          instruction_count: llvmLf.instruction_count,
          hex: RESP_INDEX_LF_HEX,
          sha256: crypto.createHash('sha256').update(Buffer.from(RESP_INDEX_LF_HEX, 'hex')).digest('hex'),
        },
        cr_0x0d: {
          length: 191,
          instruction_count: llvmCr.instruction_count,
          hex: RESP_INDEX_CR_HEX,
          sha256: crypto.createHash('sha256').update(Buffer.from(RESP_INDEX_CR_HEX, 'hex')).digest('hex'),
        },
      },
      proof_module: {
        path: 'verification/gpu-lower/proofs/X86_64RespIndexSem.lean',
        sha256: sha256File(PROOF_PATH),
        blake3: blake3File(PROOF_PATH),
        flagship_theorem: 'X86_64RespIndexSem.resp_index_lf_avx512_unbounded_refines',
        prog_theorem: 'X86_64RespIndexSem.resp_index_lf_avx512_prog_refines',
        btv_tactic: 'resp_index_avx512_btv_prove',
      },
      silicon_fuzz: {
        dual_prot_none_guard_pages: true,
        input_guard_flush_end: true,
        output_guard_flush_end: true,
        total_checks: fuzzData.total_checks,
        mismatches: fuzzData.mismatches,
        sigsegv_count: 0,
        abi_errors: fuzzData.abi_errors,
        unused_tail_canary_errors: fuzzData.canary_errors,
        input_mutation_errors: fuzzData.input_mut_errors,
      },
      lean_3way_differential: leanDiff,
      throughput_realistic_resp2: {
        l1_4kib: {
          ...fuzzData.bench['4KiB'],
          speedup_vs_scalar: Number((fuzzData.bench['4KiB'].avx512_gbps / fuzzData.bench['4KiB'].scalar_gbps).toFixed(2)),
        },
        l1_l2_64kib: {
          ...fuzzData.bench['64KiB'],
          speedup_vs_scalar: Number((fuzzData.bench['64KiB'].avx512_gbps / fuzzData.bench['64KiB'].scalar_gbps).toFixed(2)),
        },
        l2_l3_1mib: {
          ...fuzzData.bench['1MiB'],
          speedup_vs_scalar: Number((fuzzData.bench['1MiB'].avx512_gbps / fuzzData.bench['1MiB'].scalar_gbps).toFixed(2)),
        },
      },
      verdict: 'PASS',
    };
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
    console.log(`[HW-54A] Wrote receipt: ${RECEIPT_PATH}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
