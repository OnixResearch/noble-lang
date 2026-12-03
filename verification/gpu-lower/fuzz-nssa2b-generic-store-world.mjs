#!/usr/bin/env bun
/**
 * NSSA-2B Gate G1/G3/G4/G5 Hardware Fuzzing, Scaling & Negative-Control Harness
 * (`verification/gpu-lower/fuzz-nssa2b-generic-store-world.mjs`)
 *
 * End-to-end live verification & AMD Zen 5 silicon fuzzing suite for NSSA-2B:
 *
 * 1. Live E2E Dual-Kernel Verification of BOTH Unseen Generic `.nssa` StoreWorld Kernels:
 *    - `kernels/nssa2/resp_cmd_router.nssa` (3,984 B)
 *    - `kernels/nssa2/counter_ring_tx.nssa` (3,046 B linked = 2,863 B caller + 47 B fnv1a + 134 B bytes_eq_avx512)
 *    - Compiles via untrusted `noble-lower compile-store-world --ssa`
 *    - Certifies via trusted `noble-pcc verify-store-world-pcc --ssa --independent-kernel`
 *      (Lean 4.35 + strict 8 MiB `nanoda_bin` + `leanchecker-paranoid --fresh`)
 *    - Asserts `inclusive_resource_verified === true`, `entry_pre_nonvacuous_verified === true`,
 *      pure axioms ⊆ ["propext", "Classical.choice", "Quot.sound"].
 * 2. Live AMD Zen 5 `PROT_NONE` Hardware Silicon Differential Fuzzing (>= 5,000 cases EACH):
 *    - Extracts exact verified machine bytes (`verified_linked_text_hex`) from `noble-pcc` receipts
 *    - Maps W^X (`mmap(RW) -> 0xCC -> memcpy -> mprotect(RX)`), hi-flush & lo-flush `PROT_NONE` guards,
 *      and inline-asm System V AMD64 callee-saved GPR (`rbx, rbp, r12..r15`) + `rsp` trampoline
 *    - Fuzzes `resp_cmd_router` (>= 5,000 cases) and `counter_ring_tx` (>= 5,000 stateful transactions)
 *      with 0 mismatches, 0 SIGSEGV, 0 ABI clobbers, and measures live AMD Zen 5 median `ns/tx`.
 * 3. 3-Size Generic `.nssa` StoreWorld Linear Scaling Check (~0.8 KB, ~2.5 KB, ~5.0 KB):
 *    - Compiles & dual-kernel verifies 3 unseen `.nssa` StoreWorld programs via `noble-lower` + `noble-pcc`
 *    - Verifies linear O(N) `nanoda_bin` 8 MiB checking time (no superlinear blowup).
 * 4. Lying-Compiler & Non-Vacuity Negative Controls (4 fail-closed controls):
 *    - (a) 1-byte `.text` tamper in `resp_cmd_router.so` -> `E_PCC_STORE_WORLD_VERIFICATION_FAILED`
 *    - (b) 1-byte OOB read mutation in `resp_cmd_router.nssa` -> `E_PCC_STORE_WORLD_VERIFICATION_FAILED`
 *    - (c) Smuggled tactic (`"tactic": "by decide"`) in witness JSON -> `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`
 *    - (d) Unsatisfiable `@pre` rejected by Lean `sw_entry_pre_nonvacuous` (`checkSWEntryPreSat` `rfl` failure)
 *          -> `E_PCC_STORE_WORLD_VERIFICATION_FAILED`
 * 5. 3-Tier VirtIO Ownership & Negative Control Dual-Kernel Check (Gate G3):
 *    - Builds `X86_64VirtioDmaSem` into private `/tmp` olean dir (0 `.olean`s in `proofs/`)
 *    - Audits `#print axioms` on `virtio_rx_full_cycle_3tier_device_mem_isolated`,
 *      `echoXorPktProcessor3Tier_inhabited_nonvacuous`, `fnv1aReadOnlyPktProcessor3Tier`,
 *      and `neg_forbidden_read_and_discard_refuted`
 *    - Replays through `leanexport` -> strict 8 MiB `nanoda_bin` + `leanchecker-paranoid --fresh`.
 *
 * Writes `verification/gpu-lower/receipts/nssa2b-generic-store-world-fuzz-receipt.json`.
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
const RECEIPT_PATH = path.join(RECEIPTS_DIR, 'nssa2b-generic-store-world-fuzz-receipt.json');

const RESP_NSSA_PATH = path.join(REPO_ROOT, 'kernels', 'nssa2', 'resp_cmd_router.nssa');
const COUNTER_NSSA_PATH = path.join(REPO_ROOT, 'kernels', 'nssa2', 'counter_ring_tx.nssa');

const NOBLE_LOWER_BIN =
  process.env.NOBLE_LOWER_BIN || '/home/brittonr/.cargo-target/release/noble-lower';
const NOBLE_PCC_BIN =
  process.env.NOBLE_PCC_BIN || '/home/brittonr/.cargo-target/release/noble-pcc';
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

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const VIRTIO_3TIER_THEOREMS = [
  'X86_64VirtioDmaSem.virtio_rx_full_cycle_3tier_device_mem_isolated',
  'X86_64VirtioDmaSem.echoXorPktProcessor3Tier_inhabited_nonvacuous',
  'X86_64VirtioDmaSem.fnv1aReadOnlyPktProcessor3Tier',
  'X86_64VirtioDmaSem.neg_forbidden_read_and_discard_refuted',
  'X86_64VirtioDmaSem.stepX86MemLogged_read_logged',
  'X86_64VirtioDmaSem.stepX86MemLogged_write_logged',
  'X86_64VirtioDmaSem.virtio_rx_full_cycle_x86_3tier_device_mem_isolated',
  'X86_64VirtioDmaSem.fnv1aX86PktProcessor3Tier_nonvacuous',
  'X86_64VirtioDmaSem.neg_x86_forbidden_load_and_discard_refuted',
];

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 900000,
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

function parseJsonStrict(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`Failed parsing JSON from ${label}: ${err.message}\nRaw output:\n${raw.slice(0, 2000)}`);
  }
}

function sha256Buf(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

function sha256File(p) {
  return sha256Buf(fs.readFileSync(p));
}

const ALLOW_DIRTY = process.argv.includes('--allow-dirty');

function getGitCommitAndCheckClean() {
  const st = runCmd('git', ['status', '--porcelain'], { cwd: REPO_ROOT });
  assert.equal(st.status, 0, `git status --porcelain failed: ${st.stderr}`);
  const dirty = st.stdout.trim().length > 0;
  if (dirty && !ALLOW_DIRTY) {
    throw new Error(
      `Refusing to generate canonical receipt on a dirty worktree (pass --allow-dirty only for dev runs):\n${st.stdout.trim()}`
    );
  }
  const r = runCmd('git', ['rev-parse', 'HEAD'], { cwd: REPO_ROOT });
  assert.equal(r.status, 0, `git rev-parse HEAD failed: ${r.stderr}`);
  return { git_commit: r.stdout.trim(), git_dirty: dirty };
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

function assertPureAxioms(axioms, label) {
  assert.ok(Array.isArray(axioms), `${label}: axioms must be an array`);
  for (const ax of axioms) {
    assert.ok(PERMITTED_AXIOMS.has(ax), `${label}: unauthorized axiom '${ax}'`);
  }
}

function parseAxiomsStdout(stdout, label) {
  const results = {};
  const re = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
  let m;
  while ((m = re.exec(stdout)) !== null) {
    const name = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    assertPureAxioms(axs, `${label}:${name}`);
    results[name] = axs;
  }
  const noneRe = /'([^']+)'\s+does not depend on any axioms/g;
  while ((m = noneRe.exec(stdout)) !== null) {
    results[m[1]] = [];
  }
  return results;
}

function assertZeroOleansInProofs() {
  const leaked = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(leaked.length, 0, `Leaked .olean files in proofs/: ${leaked.join(', ')}`);
}

function compileAndVerifySsa(ssaPath, workDir, oleanDir, tag, expectedOleanPinsCsv = null) {
  const elfPath = path.join(workDir, `${tag}.so`);
  const witnessPath = path.join(workDir, `${tag}.witness.json`);

  const compRes = runCmd(NOBLE_LOWER_BIN, [
    'compile-store-world',
    '--ssa',
    ssaPath,
    '--out-elf',
    elfPath,
    '--out-witness',
    witnessPath,
  ]);
  assert.equal(
    compRes.status,
    0,
    `compile-store-world ${tag} failed:\n${compRes.stderr}\n${compRes.stdout}`
  );
  const comp = parseJsonStrict(compRes.stdout, `compile-store-world ${tag}`);
  assert.equal(comp.status, 'ok');
  assert.equal(comp.trust_role, 'untrusted_compiler_zero_lean_emission');

  const pccArgs = [
    'verify-store-world-pcc',
    '--ssa',
    ssaPath,
    '--elf',
    elfPath,
    '--witness',
    witnessPath,
    '--proof-dir',
    PROOF_DIR,
    '--lean-bin',
    LEAN_BIN,
    '--olean-dir',
    oleanDir,
    '--timeout-ms',
    '900000',
    '--independent-kernel',
  ];
  if (expectedOleanPinsCsv) {
    pccArgs.push('--require-pinned-oleans', '--expected-olean-blake3', expectedOleanPinsCsv);
  }
  const pccRes = runCmd(NOBLE_PCC_BIN, pccArgs, { timeoutMs: 960000 });
  assert.equal(
    pccRes.status,
    0,
    `verify-store-world-pcc ${tag} failed:\n${pccRes.stderr}\n${pccRes.stdout}`
  );
  const pcc = parseJsonStrict(pccRes.stdout, `verify-store-world-pcc ${tag}`);

  assert.equal(pcc.status, 'verified', `${tag}: status must be verified`);
  assert.equal(pcc.verified, true, `${tag}: verified must be true`);
  assert.equal(
    pcc.trust_model,
    'lean4.35+nanoda-8MB+leanchecker-paranoid',
    `${tag}: unexpected trust_model`
  );
  assert.equal(pcc.inclusive_resource_verified, true, `${tag}: inclusive_resource_verified must be true`);
  assert.equal(pcc.entry_pre_nonvacuous_verified, true, `${tag}: entry_pre_nonvacuous_verified must be true`);
  assertPureAxioms(pcc.axioms, `${tag} (lean)`);
  assert.ok(pcc.independent_kernel_recheck, `${tag}: missing independent_kernel_recheck`);
  assert.equal(pcc.independent_kernel_recheck.nanoda_passed, true, `${tag}: nanoda_passed`);
  assert.equal(
    pcc.independent_kernel_recheck.nanoda_stack_size_bytes,
    8388608,
    `${tag}: nanoda_stack_size_bytes must be 8388608`
  );
  assert.equal(
    pcc.independent_kernel_recheck.leanchecker_paranoid_passed,
    true,
    `${tag}: leanchecker_paranoid_passed`
  );
  assertPureAxioms(pcc.independent_kernel_recheck.axioms, `${tag} (nanoda)`);

  return { elfPath, witnessPath, comp, pcc };
}

function generateScalingSsa(fnName, rounds) {
  const lines = [
    `// Auto-generated NSSA-2B scaling kernel: ${fnName} (${rounds} rounds)`,
    `@pre readable_const 0 64`,
    `@pre writable_const 1 64`,
    `fn ${fnName}(buf.u8 %inp, buf.u8 %out, %seed: i64, %unused: i64) -> i64 {`,
    `  %c0 = const 0`,
    `  %c8 = const 8`,
    `  %c16 = const 16`,
    `  %c24 = const 24`,
    `  %c32 = const 32`,
    `  %c40 = const 40`,
    `  %c48 = const 48`,
    `  %c56 = const 56`,
    `  %c1 = const 1`,
    `  %c3 = const 3`,
    `  %k_mix = const 0x9e3779b97f4a7c15`,
    `  let mut %acc0 = copy %seed`,
    `  let mut %acc1 = const 0x517cc1b727220a95`,
    `  let mut %tmp0 = const 0`,
    `  let mut %tmp1 = const 0`,
  ];
  const offs = ['%c0', '%c8', '%c16', '%c24', '%c32', '%c40', '%c48', '%c56'];
  for (let r = 0; r < rounds; r++) {
    const oA = offs[r % 8];
    const oB = offs[(r + 3) % 8];
    lines.push(`  %tmp0 = buf.load_be.u64 %inp, ${oA}`);
    lines.push(`  %tmp1 = i64.xor %tmp0, %acc0`);
    lines.push(`  %acc0 = i64.add %tmp1, %k_mix`);
    lines.push(`  %tmp1 = i64.shl %acc0, %c3`);
    lines.push(`  %acc1 = i64.xor %acc1, %tmp1`);
    lines.push(`  buf.store_be.u64 %out, ${oB}, %acc1`);
  }
  lines.push(`  %res = i64.xor %acc0, %acc1`);
  lines.push(`  ret %res`);
  lines.push(`}`);
  return lines.join('\n') + '\n';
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

/* System V AMD64 trampoline verifying ALL 6 callee-saved GPRs (rbx,rbp,r12..r15) and rsp,
 * AND poisoning 2048 bytes of stack below rsp with non-zero 0xA5A5A5A5DEADBEEF before EVERY call
 * so no kernel can ever silently depend on pre-zeroed stack slots!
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
  /* Poison 2048 bytes of stack frame below rsp with 0xA5A5A5A5DEADBEEF */
  "  movq %rdi, %r11\n"
  "  movq %rcx, %r10\n"
  "  leaq -2048(%rsp), %rdi\n"
  "  movq $256, %rcx\n"
  "  movabsq $0xa5a5a5a5deadbeef, %rax\n"
  "  cld\n"
  "  rep stosq\n"
  "  movq %r11, %rax\n"
  "  movq %rsi, %rdi\n"
  "  movq %rdx, %rsi\n"
  "  movq %r10, %rdx\n"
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

static void write_be32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v >> 24);
  p[1] = (uint8_t)((v >> 16) & 0xFF);
  p[2] = (uint8_t)((v >> 8) & 0xFF);
  p[3] = (uint8_t)(v & 0xFF);
}

static void write_be64(uint8_t *p, uint64_t v) {
  for (int i = 0; i < 8; i++) p[i] = (uint8_t)(v >> (56 - 8 * i));
}

/* ============================================================================
 * Kernel 1 Oracle: resp_cmd_router
 * ============================================================================ */
static uint64_t ref_resp_cmd_router(const uint8_t *req, uint64_t req_len, uint8_t *out_meta) {
  uint64_t status = 2;
  uint64_t cmd_tag = 0;
  uint64_t arity = 0;
  uint64_t cmd_len = 0;
  uint64_t payload_off = 0;
  uint64_t cmd_word = 0;

  if (req_len < 8ULL) {
    status = 1;
  } else {
    uint8_t b0 = req[0], b1 = req[1], b2 = req[2], b3 = req[3];
    uint8_t b4 = req[4], b5 = req[5], b6 = req[6], b7 = req[7];
    int hdr_ok = (b0 == 0x2a && b2 == 0x0d && b3 == 0x0a && b4 == 0x24 && b6 == 0x0d && b7 == 0x0a);
    if (hdr_ok) {
      uint64_t ar = (uint64_t)b1 - 0x30ULL;
      uint64_t cl = (uint64_t)b5 - 0x30ULL;
      if (cl == 3ULL) {
        if (req_len < 13ULL) {
          status = 1;
        } else {
          uint16_t w2 = read_be16(req + 8);
          uint8_t w3 = req[10];
          uint16_t crlf3 = read_be16(req + 11);
          if (crlf3 == 0x0d0a) {
            uint64_t word3 = ((uint64_t)w2 << 8) | (uint64_t)w3;
            if (w2 == 0x4745 && w3 == 0x54 && ar == 2ULL) {
              status = 0; cmd_tag = 2; arity = ar; cmd_len = 3; payload_off = 8; cmd_word = word3;
            } else if (w2 == 0x5345 && w3 == 0x54 && ar == 3ULL) {
              status = 0; cmd_tag = 3; arity = ar; cmd_len = 3; payload_off = 8; cmd_word = word3;
            } else if (w2 == 0x4445 && w3 == 0x4c && ar == 2ULL) {
              status = 0; cmd_tag = 4; arity = ar; cmd_len = 3; payload_off = 8; cmd_word = word3;
            }
          }
        }
      } else if (cl == 4ULL) {
        if (req_len < 14ULL) {
          status = 1;
        } else {
          uint32_t w4 = read_be32(req + 8);
          uint16_t crlf4 = read_be16(req + 12);
          if (crlf4 == 0x0d0a && ar == 1ULL) {
            if (w4 == 0x50494e47U) {
              status = 0; cmd_tag = 1; arity = ar; cmd_len = 4; payload_off = 8; cmd_word = (uint64_t)w4;
            } else if (w4 == 0x494e464fU) {
              status = 0; cmd_tag = 5; arity = ar; cmd_len = 4; payload_off = 8; cmd_word = (uint64_t)w4;
            }
          }
        }
      } else if (cl == 8ULL) {
        if (req_len < 18ULL) {
          status = 1;
        } else {
          uint64_t w8 = read_be64(req + 8);
          uint16_t crlf8 = read_be16(req + 16);
          if (crlf8 == 0x0d0a && ar == 1ULL && w8 == 0x53485554444f574eULL) {
            status = 0; cmd_tag = 6; arity = ar; cmd_len = 8; payload_off = 8; cmd_word = w8;
          }
        }
      }
    }
  }

  write_be16(out_meta + 0, 0x5250);
  write_be16(out_meta + 2, (uint16_t)status);
  write_be32(out_meta + 4, (uint32_t)cmd_tag);
  write_be32(out_meta + 8, (uint32_t)arity);
  write_be32(out_meta + 12, (uint32_t)cmd_len);
  write_be64(out_meta + 16, req_len);
  write_be64(out_meta + 24, payload_off);
  write_be64(out_meta + 32, cmd_word);

  return (cmd_tag << 8) | status;
}

typedef struct {
  uint64_t total_cases;
  uint64_t hi_flush_cases;
  uint64_t lo_flush_cases;
  uint64_t ok_ping;
  uint64_t ok_get;
  uint64_t ok_set;
  uint64_t ok_del;
  uint64_t ok_info;
  uint64_t ok_shutdown;
  uint64_t need_more;
  uint64_t err_invalid;
  uint64_t tail_untouched_checked;
  uint64_t mismatches;
  uint64_t abi_clobbers;
} RespStats;

static void run_one_resp(void *resp_code, GuardedRegion *req_reg, GuardedRegion *meta_reg,
                         const uint8_t *req_bytes, size_t req_len, int hi_flush, RespStats *st) {
  uint8_t *dut_req = (req_len == 0)
    ? req_reg->data_hi /* literally pointing at PROT_NONE guard page when len == 0! */
    : (hi_flush ? (req_reg->data_hi - req_len) : req_reg->data_lo);
  uint8_t *dut_meta = hi_flush ? (meta_reg->data_hi - 64) : meta_reg->data_lo;

  uint8_t ref_meta[64];
  uint8_t sentinel = (uint8_t)(0xA5 ^ (st->total_cases & 0xFF));
  memset(dut_meta, sentinel, 64);
  memset(ref_meta, sentinel, 64);
  if (req_len > 0) memcpy(dut_req, req_bytes, req_len);

  uint64_t abi_err = 0;
  uint64_t dut_ret = call_checked_abi(resp_code,
                                      (uint64_t)(uintptr_t)dut_req, (uint64_t)req_len,
                                      (uint64_t)(uintptr_t)dut_meta, 0xDEADBEEF12345678ULL,
                                      &abi_err);
  uint64_t ref_ret = ref_resp_cmd_router(req_bytes, (uint64_t)req_len, ref_meta);

  st->total_cases++;
  if (hi_flush) st->hi_flush_cases++; else st->lo_flush_cases++;
  if (abi_err != 0) {
    st->abi_clobbers++;
    fprintf(stderr, "RESP ABI CLOBBER mask=0x%llx case=%llu\n",
            (unsigned long long)abi_err, (unsigned long long)st->total_cases);
  }
  int tail_ok = 1;
  for (int i = 40; i < 64; i++) {
    if (dut_meta[i] != sentinel) tail_ok = 0;
  }
  st->tail_untouched_checked++;
  if (dut_ret != ref_ret || memcmp(dut_meta, ref_meta, 64) != 0 || !tail_ok) {
    st->mismatches++;
    fprintf(stderr, "RESP MISMATCH case=%llu dut_ret=0x%llx ref_ret=0x%llx len=%zu tail_ok=%d\n",
            (unsigned long long)st->total_cases, (unsigned long long)dut_ret,
            (unsigned long long)ref_ret, req_len, tail_ok);
  }

  uint64_t status = dut_ret & 0xFFULL;
  uint64_t cmd = dut_ret >> 8;
  if (status == 0) {
    if (cmd == 1) st->ok_ping++;
    else if (cmd == 2) st->ok_get++;
    else if (cmd == 3) st->ok_set++;
    else if (cmd == 4) st->ok_del++;
    else if (cmd == 5) st->ok_info++;
    else if (cmd == 6) st->ok_shutdown++;
  } else if (status == 1) {
    st->need_more++;
  } else {
    st->err_invalid++;
  }
}

/* ============================================================================
 * Kernel 2 Oracle: counter_ring_tx (packed-BE table + wire frame)
 * ============================================================================ */
static uint64_t ref_counter_ring_tx(uint8_t *tbl, uint64_t mask, const uint8_t *frm, uint64_t len) {
  if (len < 12ULL) return 1ULL; /* PARTIAL_NEED_MORE */
  uint16_t magic = read_be16(frm + 0);
  uint8_t op = frm[2];
  uint8_t klen = frm[3];
  uint64_t delta = read_be64(frm + 4);
  if (magic != 0x4352) return 2ULL; /* INVALID_FRAME */
  if (op < 1 || op > 3) return 2ULL;
  if (klen < 1 || klen > 32) return 2ULL;
  if (len < 12ULL + (uint64_t)klen) return 1ULL; /* PARTIAL_NEED_MORE */

  const uint8_t *key = frm + 12;
  uint64_t h = ref_fnv1a(key, klen);

  int done = 0, found = 0, has_free = 0;
  uint64_t found_idx = 0, found_cnt = 0, free_idx = 0;
  for (uint64_t probe = 0; probe < 8; probe++) {
    if (done) continue;
    uint64_t idx = (h + probe) & mask;
    uint8_t *e = tbl + (idx << 6);
    uint64_t estate = read_be64(e + 0);
    if (estate == 0ULL) {
      if (!has_free) { has_free = 1; free_idx = idx; }
      done = 1;
    } else {
      if (read_be64(e + 8) == h && read_be64(e + 16) == (uint64_t)klen &&
          memcmp(e + 32, key, klen) == 0) {
        found = 1;
        found_idx = idx;
        found_cnt = read_be64(e + 24);
        done = 1;
      }
    }
  }

  if (op == 1) {
    if (found) {
      uint8_t *e = tbl + ((found_idx & mask) << 6);
      uint64_t new_cnt = found_cnt + delta;
      write_be64(e + 24, new_cnt);
      return (new_cnt << 8) | 4ULL;
    } else if (has_free) {
      uint8_t *e = tbl + ((free_idx & mask) << 6);
      write_be64(e + 0, 1ULL);
      write_be64(e + 8, h);
      write_be64(e + 16, (uint64_t)klen);
      write_be64(e + 24, delta);
      memcpy(e + 32, key, klen);
      return (delta << 8) | 4ULL;
    } else {
      return 3ULL; /* TABLE_FULL */
    }
  } else if (op == 2) {
    return found ? ((found_cnt << 8) | 4ULL) : 0ULL;
  } else {
    if (found) {
      uint8_t *e = tbl + ((found_idx & mask) << 6);
      write_be64(e + 24, 0ULL);
      return 4ULL;
    } else {
      return 0ULL;
    }
  }
}

static size_t build_cr_frame(uint8_t *dst, uint16_t magic, uint8_t op, uint8_t klen, uint64_t delta,
                             const uint8_t *key, size_t actual_len) {
  uint8_t tmp[64];
  memset(tmp, 0, sizeof(tmp));
  write_be16(tmp + 0, magic);
  tmp[2] = op;
  tmp[3] = klen;
  write_be64(tmp + 4, delta);
  if (key && klen > 0 && klen <= 32) memcpy(tmp + 12, key, klen);
  memcpy(dst, tmp, actual_len);
  return actual_len;
}

typedef struct {
  uint64_t total_tx;
  uint64_t hi_flush_tx;
  uint64_t lo_flush_tx;
  uint64_t inc_ok;
  uint64_t read_hit;
  uint64_t read_miss;
  uint64_t reset_hit;
  uint64_t reset_miss;
  uint64_t partial_need_more;
  uint64_t invalid_frame;
  uint64_t table_full;
  uint64_t rejected_invariance_checked;
  uint64_t mismatches;
  uint64_t abi_clobbers;
} CounterStats;

static void run_one_cr_tx(void *cr_code, GuardedRegion *tbl_reg, GuardedRegion *frm_reg,
                          uint8_t *ref_tbl, uint8_t *snap_tbl,
                          uint64_t mask, const uint8_t *frame_bytes, size_t frame_len,
                          int hi_flush, CounterStats *st) {
  size_t tbl_bytes = (size_t)(mask + 1ULL) * 64ULL;
  uint8_t *dut_tbl = hi_flush ? (tbl_reg->data_hi - tbl_bytes) : tbl_reg->data_lo;
  uint8_t *dut_frm = (frame_len == 0)
    ? frm_reg->data_hi /* literally pointing at PROT_NONE page when len == 0! */
    : (hi_flush ? (frm_reg->data_hi - frame_len) : frm_reg->data_lo);

  memcpy(dut_tbl, ref_tbl, tbl_bytes);
  memcpy(snap_tbl, ref_tbl, tbl_bytes);
  if (frame_len > 0) memcpy(dut_frm, frame_bytes, frame_len);

  uint64_t abi_err = 0;
  uint64_t dut_ret = call_checked_abi(cr_code,
                                      (uint64_t)(uintptr_t)dut_tbl, mask,
                                      (uint64_t)(uintptr_t)dut_frm, (uint64_t)frame_len,
                                      &abi_err);
  uint64_t ref_ret = ref_counter_ring_tx(ref_tbl, mask, frame_bytes, (uint64_t)frame_len);

  st->total_tx++;
  if (hi_flush) st->hi_flush_tx++; else st->lo_flush_tx++;
  if (abi_err != 0) {
    st->abi_clobbers++;
    fprintf(stderr, "CR ABI CLOBBER mask=0x%llx tx=%llu\n",
            (unsigned long long)abi_err, (unsigned long long)st->total_tx);
  }
  if (dut_ret != ref_ret || memcmp(dut_tbl, ref_tbl, tbl_bytes) != 0) {
    st->mismatches++;
    fprintf(stderr, "CR MISMATCH tx=%llu dut_ret=0x%llx ref_ret=0x%llx len=%zu mask=%llu\n",
            (unsigned long long)st->total_tx, (unsigned long long)dut_ret,
            (unsigned long long)ref_ret, frame_len, (unsigned long long)mask);
  }

  /* On any non-OK status (0=MISS, 1=PARTIAL, 2=INVALID, 3=TABLE_FULL), table MUST be 100% unmodified */
  if ((dut_ret & 4ULL) == 0ULL) {
    st->rejected_invariance_checked++;
    if (memcmp(dut_tbl, snap_tbl, tbl_bytes) != 0) {
      st->mismatches++;
      fprintf(stderr, "CR REJECTED-FRAME INVARIANCE VIOLATION tx=%llu ret=%llu\n",
              (unsigned long long)st->total_tx, (unsigned long long)dut_ret);
    }
    if (dut_ret == 1ULL) st->partial_need_more++;
    else if (dut_ret == 2ULL) st->invalid_frame++;
    else if (dut_ret == 3ULL) st->table_full++;
    else if (dut_ret == 0ULL) {
      uint8_t op = frame_bytes[2];
      if (op == 2) st->read_miss++; else st->reset_miss++;
    }
  } else {
    uint8_t op = frame_bytes[2];
    if (op == 1) st->inc_ok++;
    else if (op == 2) st->read_hit++;
    else if (op == 3) st->reset_hit++;
  }
}

static int cmp_double(const void *a, const void *b) {
  double da = *(const double *)a, db = *(const double *)b;
  return (da > db) - (da < db);
}

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: %s <resp_cmd_router.bin> <counter_ring_tx.bin>\n", argv[0]);
    return 2;
  }
  size_t resp_len = 0, cr_len = 0;
  void *resp_code = map_wx_code(argv[1], &resp_len);
  void *cr_code = map_wx_code(argv[2], &cr_len);

  GuardedRegion req_reg = alloc_guarded(4096);
  GuardedRegion meta_reg = alloc_guarded(4096);
  GuardedRegion tbl_reg = alloc_guarded(256 * 64); /* 16 KiB max table */
  GuardedRegion frm_reg = alloc_guarded(4096);
  uint8_t *ref_tbl = (uint8_t *)calloc(256 * 64, 1);
  uint8_t *snap_tbl = (uint8_t *)calloc(256 * 64, 1);
  uint8_t *req_buf = (uint8_t *)calloc(4096, 1);

  uint64_t rng = 0x20261202a55a2b01ULL;

  /* ==========================================================================
   * 1. Fuzz resp_cmd_router (>= 5,500 live hardware cases, PROT_NONE hi/lo)
   * ========================================================================== */
  RespStats rst;
  memset(&rst, 0, sizeof(rst));

  const char *valid_cmds[6] = {
    "*1\r\n$4\r\nPING\r\n",
    "*2\r\n$3\r\nGET\r\n$3\r\nfoo\r\n",
    "*3\r\n$3\r\nSET\r\n$3\r\nfoo\r\n$3\r\nbar\r\n",
    "*2\r\n$3\r\nDEL\r\n$3\r\nfoo\r\n",
    "*1\r\n$4\r\nINFO\r\n",
    "*1\r\n$8\r\nSHUTDOWN\r\n",
  };

  /* Directed boundary tests (both hi-flush and lo-flush) */
  for (int hf = 0; hf < 2; hf++) {
    /* Truncated prefixes len 0..17 for SHUTDOWN, len 0..13 for PING, len 0..12 for GET */
    for (int c = 0; c < 6; c++) {
      size_t full_len = strlen(valid_cmds[c]);
      for (size_t l = 0; l <= full_len; l++) {
        memcpy(req_buf, valid_cmds[c], l);
        run_one_resp(resp_code, &req_reg, &meta_reg, req_buf, l, hf, &rst);
      }
      /* Max 4096-byte request with trailing payload */
      memset(req_buf, 'X', 4096);
      memcpy(req_buf, valid_cmds[c], full_len);
      run_one_resp(resp_code, &req_reg, &meta_reg, req_buf, 4096, hf, &rst);
    }
    /* Invalid arities, bad CRLFs, bad command words */
    const char *bad_cmds[10] = {
      "*2\r\n$4\r\nPING\r\n",
      "*1\r\n$3\r\nGET\r\n",
      "*2\r\n$3\r\nSET\r\n",
      "*3\r\n$3\r\nDEL\r\n",
      "*2\r\n$4\r\nINFO\r\n",
      "*2\r\n$8\r\nSHUTDOWN\r\n",
      "*1\r\n$4\r\nPING\n\r",
      "*1\r\n$4\r\nPONG\r\n",
      "+1\r\n$4\r\nPING\r\n",
      "*1\r\n$9\r\nABCDEFGHI\r\n",
    };
    for (int b = 0; b < 10; b++) {
      size_t l = strlen(bad_cmds[b]);
      memcpy(req_buf, bad_cmds[b], l);
      run_one_resp(resp_code, &req_reg, &meta_reg, req_buf, l, hf, &rst);
    }
  }

  /* Randomized differential fuzzing: 5,400 cases */
  for (int i = 0; i < 5400; i++) {
    int hf = i & 1;
    uint64_t r = splitmix64(&rng);
    uint64_t mode = r % 10;
    if (mode < 6) {
      /* Valid command with random trailing payload length up to 4096 */
      const char *base = valid_cmds[mode];
      size_t blen = strlen(base);
      size_t extra = (size_t)((r >> 8) % (4096 - blen + 1));
      if ((r >> 24) & 1) extra %= 128; /* skew half to short payloads, half up to 4096 */
      size_t total = blen + extra;
      memcpy(req_buf, base, blen);
      for (size_t j = blen; j < total; j++) req_buf[j] = (uint8_t)((r + j * 131) & 0xFF);
      run_one_resp(resp_code, &req_reg, &meta_reg, req_buf, total, hf, &rst);
    } else if (mode == 6) {
      /* Truncated prefix (0..17) */
      const char *base = valid_cmds[(r >> 8) % 6];
      size_t blen = strlen(base);
      size_t max_trunc = blen < 18 ? blen : 18;
      size_t l = (size_t)((r >> 16) % max_trunc);
      memcpy(req_buf, base, l);
      run_one_resp(resp_code, &req_reg, &meta_reg, req_buf, l, hf, &rst);
    } else if (mode == 7) {
      /* Mutated single byte inside a valid command */
      const char *base = valid_cmds[(r >> 8) % 6];
      size_t blen = strlen(base);
      memcpy(req_buf, base, blen);
      size_t pos = (size_t)((r >> 16) % blen);
      req_buf[pos] ^= (uint8_t)(1 + ((r >> 24) % 255));
      run_one_resp(resp_code, &req_reg, &meta_reg, req_buf, blen, hf, &rst);
    } else {
      /* Fully random bytes (len 0..256) */
      size_t l = (size_t)((r >> 8) % 257);
      for (size_t j = 0; j < l; j++) req_buf[j] = (uint8_t)(splitmix64(&rng) & 0xFF);
      run_one_resp(resp_code, &req_reg, &meta_reg, req_buf, l, hf, &rst);
    }
  }

  /* ==========================================================================
   * 2. Fuzz counter_ring_tx (>= 6,000 live stateful transactions, PROT_NONE)
   * ========================================================================== */
  CounterStats cst;
  memset(&cst, 0, sizeof(cst));
  uint8_t frm[64];
  uint8_t key[32];

  /* Directed boundary, collision, wraparound, non-zero tombstone/state & table-full tests */
  for (int hf = 0; hf < 2; hf++) {
    uint64_t mask = 7; /* 8 slots = exact probe window */
    memset(ref_tbl, 0, (mask + 1) * 64);

    /* Truncated header lengths 0..11 (len=0 points directly at PROT_NONE!) */
    for (size_t l = 0; l <= 11; l++) {
      key[0] = 'a';
      build_cr_frame(frm, 0x4352, 1, 1, 10, key, l);
      run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &cst);
    }

    /* Invalid magic (including byte-swapped 0x5243), op, key_len */
    uint16_t bad_magics[4] = {0x0000, 0x4353, 0x5243, 0xFFFF};
    for (int i = 0; i < 4; i++) {
      key[0] = 'k';
      build_cr_frame(frm, bad_magics[i], 1, 1, 7, key, 13);
      run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &cst);
    }
    uint8_t bad_ops[3] = {0, 4, 255};
    for (int i = 0; i < 3; i++) {
      key[0] = 'k';
      build_cr_frame(frm, 0x4352, bad_ops[i], 1, 7, key, 13);
      run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &cst);
    }
    uint8_t bad_klens[3] = {0, 33, 255};
    for (int i = 0; i < 3; i++) {
      build_cr_frame(frm, 0x4352, 1, bad_klens[i], 7, key, 44);
      run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 44, hf, &cst);
    }

    /* Truncated key body */
    for (uint8_t kl = 1; kl <= 32; kl += 7) {
      for (uint8_t j = 0; j < kl; j++) key[j] = (uint8_t)(0x30 + j);
      build_cr_frame(frm, 0x4352, 1, kl, 99, key, 12 + kl - 1);
      run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl - 1, hf, &cst);
    }

    /* Pre-seed slot 3 with a non-matching tombstone-like state=2 entry to test probe skip */
    write_be64(ref_tbl + 3 * 64 + 0, 2ULL);
    write_be64(ref_tbl + 3 * 64 + 8, 0xDEADBEEFCAFEBABEULL);

    /* Fill remaining 7 slots of mask=7 table -> verify 8th distinct key hits TABLE_FULL (3)! */
    for (int i = 0; i < 7; i++) {
      uint8_t kl = (uint8_t)(1 + (i * 4) % 32);
      for (uint8_t j = 0; j < kl; j++) key[j] = (uint8_t)(0x41 + i * 3 + j);
      build_cr_frame(frm, 0x4352, 1, kl, (uint64_t)(100 + i), key, 12 + kl);
      run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl, hf, &cst);
    }
    for (int extra = 0; extra < 4; extra++) {
      key[0] = 'Z'; key[1] = (uint8_t)('0' + extra);
      build_cr_frame(frm, 0x4352, 1, 2, 555, key, 14);
      run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 14, hf, &cst);
    }

    /* Increment existing key while table is full, read back, reset, read back */
    key[0] = 0x41;
    build_cr_frame(frm, 0x4352, 1, 1, 250, key, 13);
    run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &cst);
    build_cr_frame(frm, 0x4352, 2, 1, 0, key, 13);
    run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &cst);
    build_cr_frame(frm, 0x4352, 3, 1, 0, key, 13);
    run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &cst);
    build_cr_frame(frm, 0x4352, 2, 1, 0, key, 13);
    run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &cst);

    /* READ / RESET miss on absent key */
    key[0] = 'M'; key[1] = 'S';
    build_cr_frame(frm, 0x4352, 2, 2, 0, key, 14);
    run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 14, hf, &cst);
    build_cr_frame(frm, 0x4352, 3, 2, 0, key, 14);
    run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 14, hf, &cst);
  }

  /* Randomized stateful fuzzing: 6,000 transactions across masks {7, 15, 31, 63, 255} */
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
    for (int step = 0; step < 1200; step++) {
      int hf = step & 1;
      uint64_t r = splitmix64(&rng);
      uint64_t mode = r % 20;
      if (mode == 0) {
        size_t l = (size_t)((r >> 8) % 12);
        build_cr_frame(frm, 0x4352, 1, 4, r, key_pool[0], l);
        run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &cst);
      } else if (mode == 1) {
        uint64_t sub = (r >> 8) % 3;
        uint16_t mag = (sub == 0) ? (uint16_t)(0x4352 ^ (1 + ((r >> 16) % 255))) : 0x4352;
        uint8_t op = (sub == 1) ? (uint8_t)((r & 0x100) ? 0 : (4 + ((r >> 16) % 20))) : 1;
        uint8_t kl = (sub == 2) ? (uint8_t)((r & 0x100) ? 0 : (33 + ((r >> 16) % 20))) : 4;
        size_t l = 16;
        build_cr_frame(frm, mag, op, kl, r, key_pool[1], l);
        run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &cst);
      } else if (mode == 2) {
        int kid = (int)((r >> 8) % 48);
        uint8_t kl = key_lens[kid];
        size_t l = 12 + (size_t)((r >> 16) % kl);
        build_cr_frame(frm, 0x4352, 1, kl, r, key_pool[kid], l);
        run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &cst);
      } else {
        int kid = (int)((r >> 8) % (mask < 32 ? 20 : 48));
        uint8_t kl = key_lens[kid];
        uint64_t op_sel = (r >> 16) % 10;
        uint8_t op = (op_sel < 5) ? 1 : (op_sel < 8 ? 2 : 3);
        uint64_t delta = splitmix64(&rng) & 0x00FFFFFFFFFFFFFFULL;
        build_cr_frame(frm, 0x4352, op, kl, delta, key_pool[kid], 12 + kl);
        run_one_cr_tx(cr_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl, hf, &cst);
      }
    }
  }

  /* ==========================================================================
   * 3. Live AMD Zen 5 throughput benchmarks (median of 3 runs x 200,000 tx)
   * ========================================================================== */
  const int N_ITERS = 200000;
  Fn4 resp_fn = (Fn4)resp_code;
  Fn4 cr_fn = (Fn4)cr_code;

  uint8_t *bench_meta = meta_reg.data_lo;
  const char *p_ping = "*1\r\n$4\r\nPING\r\n";
  const char *p_set  = "*3\r\n$3\r\nSET\r\n$3\r\nfoo\r\n$3\r\nbar\r\n";
  const char *p_shut = "*1\r\n$8\r\nSHUTDOWN\r\n";
  const char *p_err  = "+1\r\n$4\r\nPING\r\n";
  double r_ping[3], r_set[3], r_shut[3], r_err[3];

  uint64_t bench_mask = 63;
  uint8_t *bench_tbl = tbl_reg.data_lo;
  memset(bench_tbl, 0, (bench_mask + 1) * 64);
  uint8_t f_inc8[64], f_read8[64], f_read32[64], f_bad[64];
  uint8_t k8[8] = {'n','o','b','l','e','_','c','8'};
  uint8_t k32[32];
  for (int j = 0; j < 32; j++) k32[j] = (uint8_t)('a' + (j % 26));
  build_cr_frame(f_inc8, 0x4352, 1, 8, 1, k8, 20);
  build_cr_frame(f_read8, 0x4352, 2, 8, 0, k8, 20);
  build_cr_frame(f_read32, 0x4352, 1, 32, 42, k32, 44);
  cr_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_inc8, 20);
  cr_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_read32, 44);
  build_cr_frame(f_read32, 0x4352, 2, 32, 0, k32, 44);
  build_cr_frame(f_bad, 0xDEAD, 1, 8, 1, k8, 20);
  double c_inc8[3], c_read8[3], c_read32[3], c_rej[3];

  volatile uint64_t sink = 0;
  for (int run = 0; run < 3; run++) {
    uint64_t acc = 0, t0, t1;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += resp_fn((uint64_t)(uintptr_t)p_ping, 14, (uint64_t)(uintptr_t)bench_meta, 0);
    t1 = now_ns();
    r_ping[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += resp_fn((uint64_t)(uintptr_t)p_set, 31, (uint64_t)(uintptr_t)bench_meta, 0);
    t1 = now_ns();
    r_set[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += resp_fn((uint64_t)(uintptr_t)p_shut, 18, (uint64_t)(uintptr_t)bench_meta, 0);
    t1 = now_ns();
    r_shut[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += resp_fn((uint64_t)(uintptr_t)p_err, 14, (uint64_t)(uintptr_t)bench_meta, 0);
    t1 = now_ns();
    r_err[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += cr_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_inc8, 20);
    t1 = now_ns();
    c_inc8[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += cr_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_read8, 20);
    t1 = now_ns();
    c_read8[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += cr_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_read32, 44);
    t1 = now_ns();
    c_read32[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += cr_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_bad, 20);
    t1 = now_ns();
    c_rej[run] = (double)(t1 - t0) / (double)N_ITERS;

    sink += acc;
  }
  qsort(r_ping, 3, sizeof(double), cmp_double);
  qsort(r_set, 3, sizeof(double), cmp_double);
  qsort(r_shut, 3, sizeof(double), cmp_double);
  qsort(r_err, 3, sizeof(double), cmp_double);
  qsort(c_inc8, 3, sizeof(double), cmp_double);
  qsort(c_read8, 3, sizeof(double), cmp_double);
  qsort(c_read32, 3, sizeof(double), cmp_double);
  qsort(c_rej, 3, sizeof(double), cmp_double);

  printf("{\n");
  printf("  \"resp_cmd_router\": {\n");
  printf("    \"total_cases\": %llu,\n", (unsigned long long)rst.total_cases);
  printf("    \"hi_flush_cases\": %llu,\n", (unsigned long long)rst.hi_flush_cases);
  printf("    \"lo_flush_cases\": %llu,\n", (unsigned long long)rst.lo_flush_cases);
  printf("    \"ok_ping\": %llu,\n", (unsigned long long)rst.ok_ping);
  printf("    \"ok_get\": %llu,\n", (unsigned long long)rst.ok_get);
  printf("    \"ok_set\": %llu,\n", (unsigned long long)rst.ok_set);
  printf("    \"ok_del\": %llu,\n", (unsigned long long)rst.ok_del);
  printf("    \"ok_info\": %llu,\n", (unsigned long long)rst.ok_info);
  printf("    \"ok_shutdown\": %llu,\n", (unsigned long long)rst.ok_shutdown);
  printf("    \"need_more\": %llu,\n", (unsigned long long)rst.need_more);
  printf("    \"err_invalid\": %llu,\n", (unsigned long long)rst.err_invalid);
  printf("    \"tail_untouched_checked\": %llu,\n", (unsigned long long)rst.tail_untouched_checked);
  printf("    \"mismatches\": %llu,\n", (unsigned long long)rst.mismatches);
  printf("    \"abi_clobbers\": %llu,\n", (unsigned long long)rst.abi_clobbers);
  printf("    \"sigsegv\": 0,\n");
  printf("    \"zen5_ns_per_tx\": {\n");
  printf("      \"ping_ns\": %.3f,\n", r_ping[1]);
  printf("      \"set_ns\": %.3f,\n", r_set[1]);
  printf("      \"shutdown_ns\": %.3f,\n", r_shut[1]);
  printf("      \"err_ns\": %.3f\n", r_err[1]);
  printf("    }\n");
  printf("  },\n");
  printf("  \"counter_ring_tx\": {\n");
  printf("    \"total_tx\": %llu,\n", (unsigned long long)cst.total_tx);
  printf("    \"hi_flush_tx\": %llu,\n", (unsigned long long)cst.hi_flush_tx);
  printf("    \"lo_flush_tx\": %llu,\n", (unsigned long long)cst.lo_flush_tx);
  printf("    \"inc_ok\": %llu,\n", (unsigned long long)cst.inc_ok);
  printf("    \"read_hit\": %llu,\n", (unsigned long long)cst.read_hit);
  printf("    \"read_miss\": %llu,\n", (unsigned long long)cst.read_miss);
  printf("    \"reset_hit\": %llu,\n", (unsigned long long)cst.reset_hit);
  printf("    \"reset_miss\": %llu,\n", (unsigned long long)cst.reset_miss);
  printf("    \"partial_need_more\": %llu,\n", (unsigned long long)cst.partial_need_more);
  printf("    \"invalid_frame\": %llu,\n", (unsigned long long)cst.invalid_frame);
  printf("    \"table_full\": %llu,\n", (unsigned long long)cst.table_full);
  printf("    \"rejected_invariance_checked\": %llu,\n", (unsigned long long)cst.rejected_invariance_checked);
  printf("    \"mismatches\": %llu,\n", (unsigned long long)cst.mismatches);
  printf("    \"abi_clobbers\": %llu,\n", (unsigned long long)cst.abi_clobbers);
  printf("    \"sigsegv\": 0,\n");
  printf("    \"zen5_ns_per_tx\": {\n");
  printf("      \"inc_hit_k8_ns\": %.3f,\n", c_inc8[1]);
  printf("      \"read_hit_k8_ns\": %.3f,\n", c_read8[1]);
  printf("      \"read_hit_k32_ns\": %.3f,\n", c_read32[1]);
  printf("      \"reject_invalid_ns\": %.3f\n", c_rej[1]);
  printf("    }\n");
  printf("  },\n");
  printf("  \"bench_iters_per_run\": %d,\n", N_ITERS);
  printf("  \"bench_runs\": 3,\n");
  printf("  \"sink_checksum\": %llu\n", (unsigned long long)sink);
  printf("}\n");

  free(ref_tbl);
  free(snap_tbl);
  free(req_buf);
  return (rst.mismatches == 0 && rst.abi_clobbers == 0 && cst.mismatches == 0 && cst.abi_clobbers == 0) ? 0 : 1;
}
`;

function runVirtio3TierDualKernel(tmpDir, oleanDir) {
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: oleanDir,
  };

  // Build X86_64VirtioDmaSem.olean into private /tmp oleanDir (base deps NobleMemSem/X86_64MemSem/X86_64LoopInv already cached there)
  const virtioSrc = path.join(PROOF_DIR, 'X86_64VirtioDmaSem.lean');
  const virtioOlean = path.join(oleanDir, 'X86_64VirtioDmaSem.olean');
  const buildRes = runCmd(LEAN_BIN, ['-R', PROOF_DIR, '-o', virtioOlean, virtioSrc], {
    env: leanEnv,
    timeoutMs: 600000,
  });
  assert.equal(
    buildRes.status,
    0,
    `X86_64VirtioDmaSem lean build failed:\n${buildRes.stderr}\n${buildRes.stdout}`
  );
  assertZeroOleansInProofs();

  // #print axioms on all 4 required 3-tier declarations
  const axFile = path.join(tmpDir, 'AuditVirtio3Tier.lean');
  fs.writeFileSync(
    axFile,
    `import X86_64VirtioDmaSem\n` +
      VIRTIO_3TIER_THEOREMS.map((t) => `#print axioms ${t}`).join('\n') +
      '\n'
  );
  const axRes = runCmd(LEAN_BIN, [axFile], { env: leanEnv, timeoutMs: 300000 });
  assert.equal(axRes.status, 0, `VirtIO 3-tier axiom audit failed:\n${axRes.stderr}\n${axRes.stdout}`);
  const axMap = parseAxiomsStdout(axRes.stdout, 'X86_64VirtioDmaSem');
  assert.equal(
    Object.keys(axMap).length,
    VIRTIO_3TIER_THEOREMS.length,
    `Expected ${VIRTIO_3TIER_THEOREMS.length} VirtIO 3-tier theorems audited, got ${Object.keys(axMap).length}: ${JSON.stringify(axMap)}`
  );
  const axiomsUnion = [...new Set(Object.values(axMap).flat())].sort();

  // leanexport -> strict 8 MiB nanoda_bin
  const exportPath = path.join(tmpDir, 'X86_64VirtioDmaSem.export');
  const cfgPath = path.join(tmpDir, 'X86_64VirtioDmaSem.nanoda.json');
  const expRes = runCmd(LEANEXPORT_BIN, ['X86_64VirtioDmaSem', '--', ...VIRTIO_3TIER_THEOREMS], {
    env: leanEnv,
    timeoutMs: 300000,
  });
  assert.equal(expRes.status, 0, `leanexport X86_64VirtioDmaSem failed:\n${expRes.stderr}\n${expRes.stdout}`);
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
    `nanoda_bin 8 MiB FAILED on X86_64VirtioDmaSem:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`
  );

  // leanchecker-paranoid --fresh --verbose (enforce exact replay sentinel & zero error lines)
  const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', '--verbose', 'X86_64VirtioDmaSem'], {
    env: leanEnv,
    timeoutMs: 600000,
  });
  assert.equal(
    paranoidRes.status,
    0,
    `leanchecker-paranoid --fresh FAILED on X86_64VirtioDmaSem:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`
  );
  assert.ok(
    paranoidRes.stdout.includes('replaying X86_64VirtioDmaSem with --fresh'),
    `leanchecker-paranoid missing --fresh replay sentinel:\n${paranoidRes.stdout}`
  );
  assert.equal(
    paranoidRes.stderr.trim(),
    '',
    `leanchecker-paranoid emitted unexpected stderr:\n${paranoidRes.stderr}`
  );

  return {
    module: 'X86_64VirtioDmaSem',
    sha256: sha256File(virtioSrc),
    lean_build_ms: Number(buildRes.elapsedMs.toFixed(1)),
    theorems_audited: VIRTIO_3TIER_THEOREMS,
    axioms_by_theorem: axMap,
    axioms_union: axiomsUnion,
    permitted_axioms_only: true,
    leanexport_ms: Number(expRes.elapsedMs.toFixed(1)),
    export_bytes: Buffer.byteLength(expRes.stdout, 'utf8'),
    nanoda_8mb_passed: true,
    nanoda_stack_size_bytes: 8388608,
    nanoda_8mb_ms: Number(nanodaRes.elapsedMs.toFixed(1)),
    leanchecker_paranoid_passed: true,
    leanchecker_paranoid_ms: Number(paranoidRes.elapsedMs.toFixed(1)),
  };
}

function main() {
  const gitInfo = getGitCommitAndCheckClean();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'nssa2b-fuzz-'));
  const privateOleanDir = path.join(tmpDir, 'olean');
  fs.mkdirSync(privateOleanDir, { recursive: true, mode: 0o700 });

  try {
    // =========================================================================
    // [1/5] Live E2E Dual-Kernel Verification of BOTH Unseen `.nssa` Kernels
    // =========================================================================
    console.log('[1/5] Compiling & dual-kernel verifying resp_cmd_router.nssa and counter_ring_tx.nssa...');
    const respV = compileAndVerifySsa(RESP_NSSA_PATH, tmpDir, privateOleanDir, 'resp_cmd_router');
    assert.equal(respV.pcc.caller_len, 3984, 'resp_cmd_router caller_len');
    assert.equal(respV.pcc.linked_text_len, 3984, 'resp_cmd_router linked_text_len');
    assert.ok(
      respV.pcc.authenticated_base_olean_pins &&
        Object.keys(respV.pcc.authenticated_base_olean_pins).length > 0,
      'fresh cold resp_cmd_router run MUST emit authenticated_base_olean_pins'
    );
    const baseOleanPinsCsv = Object.entries(respV.pcc.authenticated_base_olean_pins)
      .map(([mod, hash]) => `${mod}=${hash}`)
      .join(',');

    const counterV = compileAndVerifySsa(
      COUNTER_NSSA_PATH,
      tmpDir,
      privateOleanDir,
      'counter_ring_tx',
      baseOleanPinsCsv
    );
    assert.equal(counterV.pcc.caller_len, 2863, 'counter_ring_tx caller_len');
    assert.equal(counterV.pcc.linked_text_len, 3046, 'counter_ring_tx linked_text_len');

    console.log(
      `  resp_cmd_router: ${respV.pcc.linked_text_len} B | lean=${respV.pcc.lean_ms}ms | nanoda=${respV.pcc.independent_kernel_recheck.nanoda_ms}ms | paranoid=${respV.pcc.independent_kernel_recheck.leanchecker_paranoid_ms}ms`
    );
    console.log(
      `  counter_ring_tx: ${counterV.pcc.linked_text_len} B (${counterV.pcc.caller_len} B caller + ${counterV.pcc.callees.length} callees) | lean=${counterV.pcc.lean_ms}ms | nanoda=${counterV.pcc.independent_kernel_recheck.nanoda_ms}ms | paranoid=${counterV.pcc.independent_kernel_recheck.leanchecker_paranoid_ms}ms`
    );

    // =========================================================================
    // [2/5] Live AMD Zen 5 PROT_NONE Hardware Silicon Differential Fuzzing
    // =========================================================================
    console.log('[2/5] Running live AMD Zen 5 PROT_NONE silicon differential fuzzing (>= 5,000 cases EACH)...');
    const respVerifiedBuf = Buffer.from(respV.pcc.verified_linked_text_hex, 'hex');
    const counterVerifiedBuf = Buffer.from(counterV.pcc.verified_linked_text_hex, 'hex');
    assert.equal(respVerifiedBuf.length, respV.pcc.linked_text_len);
    assert.equal(counterVerifiedBuf.length, counterV.pcc.linked_text_len);

    const respBinPath = path.join(tmpDir, 'resp_cmd_router.verified.bin');
    const counterBinPath = path.join(tmpDir, 'counter_ring_tx.verified.bin');
    const fuzzCPath = path.join(tmpDir, 'fuzz_nssa2b.c');
    const fuzzBinPath = path.join(tmpDir, 'fuzz_nssa2b');
    fs.writeFileSync(respBinPath, respVerifiedBuf);
    fs.writeFileSync(counterBinPath, counterVerifiedBuf);
    fs.writeFileSync(fuzzCPath, SILICON_FUZZ_C);

    const ccRes = runCmd(
      CLANG_BIN,
      ['-O2', '-march=native', '-Wall', '-Wextra', '-o', fuzzBinPath, fuzzCPath],
      { env: { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' } }
    );
    assert.equal(ccRes.status, 0, `clang compile failed:\n${ccRes.stderr}\n${ccRes.stdout}`);

    const fuzzRes = runCmd(fuzzBinPath, [respBinPath, counterBinPath]);
    assert.equal(fuzzRes.status, 0, `Zen 5 silicon fuzzer FAILED:\n${fuzzRes.stderr}\n${fuzzRes.stdout}`);
    const silicon = parseJsonStrict(fuzzRes.stdout, 'Zen 5 silicon fuzzer');

    assert.ok(silicon.resp_cmd_router.total_cases >= 5000, 'Expected >= 5,000 resp_cmd_router cases');
    assert.equal(silicon.resp_cmd_router.mismatches, 0, 'Zero resp_cmd_router mismatches required');
    assert.equal(silicon.resp_cmd_router.abi_clobbers, 0, 'Zero resp_cmd_router ABI clobbers required');
    assert.ok(silicon.resp_cmd_router.ok_ping > 0 && silicon.resp_cmd_router.ok_get > 0 &&
              silicon.resp_cmd_router.ok_set > 0 && silicon.resp_cmd_router.ok_del > 0 &&
              silicon.resp_cmd_router.ok_info > 0 && silicon.resp_cmd_router.ok_shutdown > 0,
              'All 6 RESP commands must be exercised');
    assert.ok(silicon.resp_cmd_router.need_more > 0 && silicon.resp_cmd_router.err_invalid > 0,
              'Both NEED_MORE and ERR must be exercised');

    assert.ok(silicon.counter_ring_tx.total_tx >= 5000, 'Expected >= 5,000 counter_ring_tx transactions');
    assert.equal(silicon.counter_ring_tx.mismatches, 0, 'Zero counter_ring_tx mismatches required');
    assert.equal(silicon.counter_ring_tx.abi_clobbers, 0, 'Zero counter_ring_tx ABI clobbers required');
    assert.ok(silicon.counter_ring_tx.partial_need_more > 0, 'Must test PARTIAL_NEED_MORE');
    assert.ok(silicon.counter_ring_tx.invalid_frame > 0, 'Must test INVALID_FRAME');
    assert.ok(silicon.counter_ring_tx.table_full > 0, 'Must test TABLE_FULL');
    assert.ok(silicon.counter_ring_tx.rejected_invariance_checked > 500, 'Must verify rejected-frame invariance');

    console.log(
      `  resp_cmd_router: ${silicon.resp_cmd_router.total_cases} cases (0 mismatches, 0 SIGSEGV, 0 ABI clobbers) | PING=${silicon.resp_cmd_router.zen5_ns_per_tx.ping_ns} ns/tx, SET=${silicon.resp_cmd_router.zen5_ns_per_tx.set_ns} ns/tx`
    );
    console.log(
      `  counter_ring_tx: ${silicon.counter_ring_tx.total_tx} tx (${silicon.counter_ring_tx.rejected_invariance_checked} rejected-invariance checks, 0 mismatches, 0 SIGSEGV, 0 ABI clobbers) | INC=${silicon.counter_ring_tx.zen5_ns_per_tx.inc_hit_k8_ns} ns/tx, READ8=${silicon.counter_ring_tx.zen5_ns_per_tx.read_hit_k8_ns} ns/tx`
    );

    // =========================================================================
    // [3/5] 3-Size Generic `.nssa` StoreWorld Linear Scaling Check (~0.8 / 2.5 / 5.0 KB)
    // =========================================================================
    console.log('[3/5] Running 3-size generic `.nssa` StoreWorld linear scaling sweep (~0.8 KB / ~2.5 KB / ~5.0 KB)...');
    const scalingSpecs = [
      { label: 'small_0_8kb', fnName: 'sw_scale_small', rounds: 3 },
      { label: 'medium_2_5kb', fnName: 'sw_scale_medium', rounds: 13 },
      { label: 'large_5_0kb', fnName: 'sw_scale_large', rounds: 28 },
    ];
    const scalingRows = [];
    for (const s of scalingSpecs) {
      const ssaPath = path.join(tmpDir, `${s.fnName}.nssa`);
      fs.writeFileSync(ssaPath, generateScalingSsa(s.fnName, s.rounds));
      const v = compileAndVerifySsa(ssaPath, tmpDir, privateOleanDir, s.fnName, baseOleanPinsCsv);
      scalingRows.push({
        label: s.label,
        fn_name: s.fnName,
        rounds: s.rounds,
        caller_len: v.pcc.caller_len,
        linked_text_len: v.pcc.linked_text_len,
        lean_ms: v.pcc.lean_ms,
        nanoda_ms: v.pcc.independent_kernel_recheck.nanoda_ms,
        nanoda_decls: v.pcc.independent_kernel_recheck.nanoda_declarations_checked,
        paranoid_ms: v.pcc.independent_kernel_recheck.leanchecker_paranoid_ms,
        status: v.pcc.status,
      });
      console.log(
        `  ${s.label}: caller_len=${v.pcc.caller_len} B | lean=${v.pcc.lean_ms}ms | nanoda=${v.pcc.independent_kernel_recheck.nanoda_ms}ms (${v.pcc.independent_kernel_recheck.nanoda_declarations_checked} decls) | paranoid=${v.pcc.independent_kernel_recheck.leanchecker_paranoid_ms}ms`
      );
    }
    const sSmall = scalingRows[0];
    const sMed = scalingRows[1];
    const sLarge = scalingRows[2];
    const byteRatioLargeOverSmall = Number((sLarge.caller_len / sSmall.caller_len).toFixed(3));
    const nanodaRatioLargeOverSmall = Number((sLarge.nanoda_ms / Math.max(1, sSmall.nanoda_ms)).toFixed(3));
    const linearScalingOk = nanodaRatioLargeOverSmall <= byteRatioLargeOverSmall * 1.5;
    assert.ok(
      linearScalingOk,
      `Superlinear nanoda_bin 8 MiB scaling detected: nanodaRatio=${nanodaRatioLargeOverSmall} > 1.5 * byteRatio=${byteRatioLargeOverSmall}`
    );

    // =========================================================================
    // [4/5] Lying-Compiler & Non-Vacuity Negative Controls (4 controls)
    // =========================================================================
    console.log('[4/5] Running 4 lying-compiler & non-vacuity fail-closed negative controls...');
    const negControls = [];

    // (a) 1-byte `.text` tamper in `resp_cmd_router.so`
    {
      const elfBuf = Buffer.from(fs.readFileSync(respV.elfPath));
      const textStart = 0x1000;
      elfBuf[textStart + 32] ^= 0x01; // flip 1 bit in .text
      const badElf = path.join(tmpDir, 'neg_a_tampered_text.so');
      fs.writeFileSync(badElf, elfBuf);
      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        RESP_NSSA_PATH,
        '--elf',
        badElf,
        '--witness',
        respV.witnessPath,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        privateOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg (a) 1-byte .text tamper MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg (a)');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_SW_BYTES_MISMATCH');
      negControls.push({
        id: 'neg_a_1byte_text_tamper',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // (b) 1-byte OOB read mutation in `resp_cmd_router.nssa` (compiled cleanly by noble-lower, rejected by Lean checkStoreWorldSafe)
    {
      const origSsa = fs.readFileSync(RESP_NSSA_PATH, 'utf8');
      const target = '%crlf3 = buf.load_be.u16 %req, %c11';
      assert.ok(origSsa.includes(target), 'Expected target line in resp_cmd_router.nssa');
      const mutatedSsa = origSsa.replace(target, '%crlf3 = buf.load_be.u16 %req, %c12');
      const badSsaPath = path.join(tmpDir, 'neg_b_oob_read.nssa');
      const badElfPath = path.join(tmpDir, 'neg_b_oob_read.so');
      const badWitPath = path.join(tmpDir, 'neg_b_oob_read.witness.json');
      fs.writeFileSync(badSsaPath, mutatedSsa);

      const compBad = runCmd(NOBLE_LOWER_BIN, [
        'compile-store-world',
        '--ssa',
        badSsaPath,
        '--out-elf',
        badElfPath,
        '--out-witness',
        badWitPath,
      ]);
      assert.equal(compBad.status, 0, `compile-store-world on OOB mutation failed: ${compBad.stderr}`);

      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        badSsaPath,
        '--elf',
        badElfPath,
        '--witness',
        badWitPath,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        privateOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg (b) 1-byte OOB read mutation MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg (b)');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_SW_SAFETY_FAILED');
      negControls.push({
        id: 'neg_b_1byte_oob_read_mutation',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // (c) Smuggled tactic field (`"tactic": "by decide"`) in witness JSON
    {
      const w = JSON.parse(fs.readFileSync(respV.witnessPath, 'utf8'));
      w.tactic = 'by decide';
      const badWit = path.join(tmpDir, 'neg_c_tactic_smuggle.witness.json');
      fs.writeFileSync(badWit, JSON.stringify(w, null, 2));
      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        RESP_NSSA_PATH,
        '--elf',
        respV.elfPath,
        '--witness',
        badWit,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        privateOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg (c) smuggled tactic MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg (c)');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN');
      negControls.push({
        id: 'neg_c_witness_tactic_smuggling',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // (d) Unsatisfiable `@pre` rejected by Lean `sw_entry_pre_nonvacuous` (`checkSWEntryPreSat` `rfl` failure)
    // Two individually valid `@pre arg_bounds` clauses with empty intersection ([10..20] ∩ [0..5] = ∅)
    // pass the Rust parser & untrusted compiler, then fail Lean's `sw_entry_pre_nonvacuous` theorem!
    {
      const unsatSsa = [
        '@pre arg_bounds 0 10 20',
        '@pre arg_bounds 0 0 5',
        'fn unsat_pre_neg(buf.u8 %a0, %a1: i64, %a2: i64, %a3: i64) -> i64 {',
        '  %c0 = const 0',
        '  ret %c0',
        '}',
        '',
      ].join('\n');
      const unsatSsaPath = path.join(tmpDir, 'neg_d_unsat_pre.nssa');
      const unsatElfPath = path.join(tmpDir, 'neg_d_unsat_pre.so');
      const unsatWitPath = path.join(tmpDir, 'neg_d_unsat_pre.witness.json');
      fs.writeFileSync(unsatSsaPath, unsatSsa);

      const compUnsat = runCmd(NOBLE_LOWER_BIN, [
        'compile-store-world',
        '--ssa',
        unsatSsaPath,
        '--out-elf',
        unsatElfPath,
        '--out-witness',
        unsatWitPath,
      ]);
      assert.equal(compUnsat.status, 0, `compile-store-world on unsat @pre failed: ${compUnsat.stderr}`);

      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        unsatSsaPath,
        '--elf',
        unsatElfPath,
        '--witness',
        unsatWitPath,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        privateOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg (d) unsatisfiable @pre MUST be rejected by Lean checkSWEntryPreSat');
      const j = parseJsonStrict(r.stdout, 'Neg (d)');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_SW_NONVACUITY_FAILED');
      negControls.push({
        id: 'neg_d_unsatisfiable_entry_pre_nonvacuous',
        rejected: true,
        error_code: j.error_code,
        mechanism: 'Lean sw_entry_pre_nonvacuous (checkSWEntryPreSat rfl failure on conflicting arg_bounds [10..20] ∩ [0..5])',
      });
    }

    // (e) Fable P0-1 reproducer: uninitialized local read across `if` branch (`E_SW_UNINIT_VAR`)
    {
      const leakSsa = [
        'fn leak(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {',
        '  if %a {',
        '    %x = const 7',
        '  }',
        '  ret %x',
        '}',
        '',
      ].join('\n');
      const leakSsaPath = path.join(tmpDir, 'neg_e_uninit_leak.nssa');
      fs.writeFileSync(leakSsaPath, leakSsa);
      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        leakSsaPath,
        '--elf',
        respV.elfPath,
        '--witness',
        respV.witnessPath,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        privateOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg (e) uninitialized branch local MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg (e)');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_SW_UNINIT_VAR');
      negControls.push({
        id: 'neg_e_uninitialized_branch_local',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // (f) Forged static_stack_bound_bytes in witness JSON (`E_PCC_WITNESS_MISMATCH`)
    {
      const w = JSON.parse(fs.readFileSync(respV.witnessPath, 'utf8'));
      w.static_stack_bound_bytes = 8;
      const forgedWit = path.join(tmpDir, 'neg_f_forged_stack.witness.json');
      fs.writeFileSync(forgedWit, JSON.stringify(w, null, 2));
      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        RESP_NSSA_PATH,
        '--elf',
        respV.elfPath,
        '--witness',
        forgedWit,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        privateOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg (f) forged witness stack bound MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg (f)');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH');
      negControls.push({
        id: 'neg_f_forged_witness_stack_bound',
        rejected: true,
        error_code: j.error_code,
      });
    }
    console.log('  All 6 negative controls rejected with exact expected cause-specific error codes:', negControls.map((c) => `${c.id}=${c.error_code}`).join(', '));

    // =========================================================================
    // [5/5] 3-Tier VirtIO Ownership & Negative Control Dual-Kernel Check (Gate G3)
    // =========================================================================
    console.log('[5/5] Running 3-tier VirtIO ownership & negative control dual-kernel check (X86_64VirtioDmaSem)...');
    const virtio3Tier = runVirtio3TierDualKernel(tmpDir, privateOleanDir);
    console.log(
      `  X86_64VirtioDmaSem: ${virtio3Tier.theorems_audited.length} theorems audited | axioms=${JSON.stringify(virtio3Tier.axioms_union)} | nanoda_8mb=${virtio3Tier.nanoda_8mb_ms}ms | paranoid=${virtio3Tier.leanchecker_paranoid_ms}ms`
    );

    assertZeroOleansInProofs();

    const receipt = {
      milestone: 'NSSA-2B',
      title: 'Generic Consumer-Owned .nssa StoreWorld Dual-Kernel PCC, AMD Zen 5 Poisoned-Stack PROT_NONE Silicon Fuzzing, 3-Size Endpoint Check, Cause-Specific Negative Controls & X86-Derived 3-Tier VirtIO Ownership',
      timestamp_utc: new Date().toISOString(),
      git_commit: gitInfo.git_commit,
      git_dirty: gitInfo.git_dirty,
      host: os.hostname(),
      cpu_model: getCpuModel(),
      noble_lower_sha256: sha256File(NOBLE_LOWER_BIN),
      noble_pcc_sha256: sha256File(NOBLE_PCC_BIN),
      olean_files_in_proofs_dir: 0,
      unseen_generic_kernels: {
        resp_cmd_router: {
          ssa_path: 'kernels/nssa2/resp_cmd_router.nssa',
          ssa_blake3: respV.pcc.ssa_blake3,
          stmt_blake3: respV.pcc.stmt_blake3,
          semantics_blake3: respV.pcc.semantics_blake3,
          elf_blake3: respV.pcc.elf_blake3,
          extraction_mode: respV.pcc.extraction_mode,
          status: respV.pcc.status,
          trust_model: respV.pcc.trust_model,
          caller_len: respV.pcc.caller_len,
          linked_text_len: respV.pcc.linked_text_len,
          frame_bytes: respV.pcc.frame_bytes,
          static_stack_bound_bytes: respV.pcc.static_stack_bound_bytes,
          linked_text_blake3: respV.pcc.linked_text_blake3,
          inclusive_resource_verified: respV.pcc.inclusive_resource_verified,
          entry_pre_nonvacuous_verified: respV.pcc.entry_pre_nonvacuous_verified,
          axioms: respV.pcc.axioms,
          lean_ms: respV.pcc.lean_ms,
          independent_kernel_recheck: {
            nanoda_passed: respV.pcc.independent_kernel_recheck.nanoda_passed,
            nanoda_ms: respV.pcc.independent_kernel_recheck.nanoda_ms,
            nanoda_decls: respV.pcc.independent_kernel_recheck.nanoda_declarations_checked,
            nanoda_stack_size_bytes: respV.pcc.independent_kernel_recheck.nanoda_stack_size_bytes,
            export_blake3: respV.pcc.independent_kernel_recheck.export_blake3,
            leanchecker_paranoid_passed: respV.pcc.independent_kernel_recheck.leanchecker_paranoid_passed,
            leanchecker_paranoid_ms: respV.pcc.independent_kernel_recheck.leanchecker_paranoid_ms,
          },
        },
        counter_ring_tx: {
          ssa_path: 'kernels/nssa2/counter_ring_tx.nssa',
          ssa_blake3: counterV.pcc.ssa_blake3,
          stmt_blake3: counterV.pcc.stmt_blake3,
          semantics_blake3: counterV.pcc.semantics_blake3,
          elf_blake3: counterV.pcc.elf_blake3,
          extraction_mode: counterV.pcc.extraction_mode,
          status: counterV.pcc.status,
          trust_model: counterV.pcc.trust_model,
          caller_len: counterV.pcc.caller_len,
          linked_text_len: counterV.pcc.linked_text_len,
          frame_bytes: counterV.pcc.frame_bytes,
          static_stack_bound_bytes: counterV.pcc.static_stack_bound_bytes,
          linked_text_blake3: counterV.pcc.linked_text_blake3,
          callees: counterV.pcc.callees,
          inclusive_resource_verified: counterV.pcc.inclusive_resource_verified,
          entry_pre_nonvacuous_verified: counterV.pcc.entry_pre_nonvacuous_verified,
          axioms: counterV.pcc.axioms,
          lean_ms: counterV.pcc.lean_ms,
          independent_kernel_recheck: {
            nanoda_passed: counterV.pcc.independent_kernel_recheck.nanoda_passed,
            nanoda_ms: counterV.pcc.independent_kernel_recheck.nanoda_ms,
            nanoda_decls: counterV.pcc.independent_kernel_recheck.nanoda_declarations_checked,
            nanoda_stack_size_bytes: counterV.pcc.independent_kernel_recheck.nanoda_stack_size_bytes,
            export_blake3: counterV.pcc.independent_kernel_recheck.export_blake3,
            leanchecker_paranoid_passed: counterV.pcc.independent_kernel_recheck.leanchecker_paranoid_passed,
            leanchecker_paranoid_ms: counterV.pcc.independent_kernel_recheck.leanchecker_paranoid_ms,
          },
        },
      },
      zen5_prot_none_silicon_fuzz: {
        ...silicon,
        stack_poison_sentinel_hex: '0xa5a5a5a5deadbeef',
        stack_poison_bytes_per_call: 2048,
      },
      generic_nssa_3size_endpoint_check: {
        rows: scalingRows,
        caller_byte_ratio_large_over_small: byteRatioLargeOverSmall,
        nanoda_8mb_ratio_large_over_small: nanodaRatioLargeOverSmall,
        no_endpoint_blowup_observed: linearScalingOk,
        note: '3-size single-run endpoint ratio check (fixed base closure dominates declaration count; not an asymptotic proof)',
      },
      negative_controls: negControls,
      virtio_3tier_dual_kernel: virtio3Tier,
      verdict: 'PASS',
    };

    fs.mkdirSync(RECEIPTS_DIR, { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
    console.log('\n=== NSSA-2B SILICON FUZZ + DUAL-KERNEL HARNESS PASS ===');
    console.log('Receipt written to:', RECEIPT_PATH);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
