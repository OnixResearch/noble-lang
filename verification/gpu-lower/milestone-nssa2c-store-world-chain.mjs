#!/usr/bin/env bun
/**
 * NSSA-2C Mutable StoreWorld Certified Store Chaining Harness (Depth-3 Sign-Off)
 * (`verification/gpu-lower/milestone-nssa2c-store-world-chain.mjs`)
 *
 * End-to-end live verification, AMD Zen 5 PROT_NONE + 2 KiB poisoned-stack silicon fuzzing,
 * and 11 cause-specific fail-closed negative controls for Depth-3 Mutable StoreWorld Chaining:
 *
 * - Stage 1 (Layer 1 — `kv_slot_commit.nssa`, cold `--register-store --expected-dest-store-blake3 absent --independent-kernel`):
 *     Compiles via untrusted `noble-lower`, certifies + registers under Lean 4.35 + strict 8 MiB
 *     `nanoda_bin` + `leanchecker-paranoid --fresh`, producing `pin1` and `authenticated_base_olean_pins`.
 * - Stage 2 (Layer 2 — `kv_batch_apply.nssa`, non-leaf `--register-store --expected-dest-store-blake3 <pin1>`):
 *     Calls registered `kv_slot_commit` twice via `call_sw`, certifies + registers under pinned
 *     base `.olean`s and pinned input/dest store `pin1`, producing `pin2`.
 * - Stage 3 (Layer 3 — `kv_batch_outer.nssa`, depth-3 caller `--callee-store --expected-callee-store-blake3 <pin2>`):
 *     Calls registered `kv_batch_apply` -> `kv_slot_commit`, proving BOTH direct child AND
 *     transitive grandchild universal roots (`sw_callee_universal_res_*`) in `leanexport` ->
 *     `nanoda_bin` 8 MiB -> `leanchecker-paranoid --fresh`.
 * - Stage 4 (Live AMD Zen 5 `PROT_NONE` + 2 KiB Poisoned-Stack Silicon Fuzzing):
 *     >= 5,500 cases on `kv_slot_commit`, >= 5,500 on `kv_batch_apply`, >= 1,100 on `kv_batch_outer`
 *     with hi/lo-flush `PROT_NONE` guards, 2 KiB `0xA5A5A5A5DEADBEEF` stack poisoning, and ABI checks.
 * - Stage 5 (11 Cause-Specific Fail-Closed Negative Controls):
 *     1. Tampered callee byte inside linked `kv_batch_apply` ELF (`E_PCC_SW_BYTES_MISMATCH`)
 *     2. Unpinned `--register-store` omitting `--independent-kernel` (`E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL`)
 *     3. Tampered `.olean.binding.json` sidecar in `--callee-store` (`E_PCC_SW_OLEAN_HASH_MISMATCH`)
 *     4. Disk-smuggled `Builtin` origin in `store-world-callees.json` (`E_SW_STORE_BUILTIN_FORBIDDEN`)
 *     5. Uninitialized arg passed to `call_sw` (`E_SW_UNINIT_VAR`)
 *     6. Writable-extent escape in `call_sw` (`E_SW_WRITABLE_EXTENT_ESCAPE`)
 *     7. Forged witness `frame_bytes` / stack bound (`E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH`)
 *     8. Warm unpinned `--olean-dir` on `--register-store` (`E_PCC_REGISTER_UNPINNED_BASE_CACHE`)
 *     9. Wrong `--expected-callee-store-blake3` pin (`E_PCC_CALLEE_STORE_PIN_MISMATCH`)
 *    10. Nonempty `--register-store` without destination pin (`E_PCC_DEST_STORE_PIN_REQUIRED`)
 *    11. Unpinned `--callee-store` pre-elaboration rejection (`E_PCC_CALLEE_STORE_PIN_REQUIRED`)
 * - Stage 6:
 *     Verifies 0 `.olean` files in `verification/gpu-lower/proofs/` and writes
 *     `verification/gpu-lower/receipts/nssa2c-store-world-chain-receipt.json`.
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
const RECEIPT_PATH = path.join(RECEIPTS_DIR, 'nssa2c-store-world-chain-receipt.json');

const LAYER1_NSSA_PATH = path.join(REPO_ROOT, 'kernels', 'nssa2', 'kv_slot_commit.nssa');
const LAYER2_NSSA_PATH = path.join(REPO_ROOT, 'kernels', 'nssa2', 'kv_batch_apply.nssa');
const LAYER3_NSSA_PATH = path.join(REPO_ROOT, 'kernels', 'nssa2', 'kv_batch_outer.nssa');
const LAYER1_HASH = '5b26af26d917a49fa2a169d502776a20be43767382cff90f5f3c5a2cb2d71b34';
const LAYER2_HASH = '72a86985764bdc8aaad53c74bfe9f9da17390c3c94f3fc0b555fc580fe3703e9';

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

const PINNED_STORE_WORLD_SEMANTICS_BLAKE3 =
  '24827ea408f5ba769b780c873ea66c54874a6f9c3158618f980aa60298d00a20';
const EXPECTED_TRUST_MODEL = 'lean4.35+nanoda-8MB+leanchecker-paranoid';
const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const ALLOW_DIRTY =
  process.env.NOBLE_ALLOW_DIRTY === '1' || process.argv.includes('--allow-dirty');

const U64_MASK = (1n << 64n) - 1n;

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
    throw new Error(
      `Failed parsing JSON from ${label}: ${err.message}\nRaw output:\n${raw.slice(0, 2000)}`
    );
  }
}

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function getGitCommitAndCheckClean() {
  const st = runCmd('git', ['status', '--porcelain'], { cwd: REPO_ROOT });
  assert.equal(st.status, 0, `git status --porcelain failed: ${st.stderr}`);
  const dirty = st.stdout.trim().length > 0;
  if (dirty && !ALLOW_DIRTY) {
    throw new Error(
      `Refusing to generate canonical receipt on a dirty worktree (set NOBLE_ALLOW_DIRTY=1 or pass --allow-dirty only for dev runs):\n${st.stdout.trim()}`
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

function assertZeroOleansInProofs() {
  const leaked = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(leaked.length, 0, `Leaked .olean files in proofs/: ${leaked.join(', ')}`);
}

function assertStrictDualKernelReceipt(pcc, label) {
  assert.equal(pcc.status, 'verified', `${label}: status must be verified`);
  assert.equal(pcc.verified, true, `${label}: verified must be true`);
  assert.equal(pcc.trust_model, EXPECTED_TRUST_MODEL, `${label}: unexpected trust_model`);
  assert.equal(
    pcc.semantics_blake3,
    PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
    `${label}: semantics_blake3 mismatch`
  );
  assert.equal(
    pcc.inclusive_resource_verified,
    true,
    `${label}: inclusive_resource_verified must be true`
  );
  assert.equal(
    pcc.entry_pre_nonvacuous_verified,
    true,
    `${label}: entry_pre_nonvacuous_verified must be true`
  );
  assertPureAxioms(pcc.axioms, `${label} (lean)`);
  assert.ok(pcc.independent_kernel_recheck, `${label}: missing independent_kernel_recheck`);
  assert.equal(pcc.independent_kernel_recheck.nanoda_passed, true, `${label}: nanoda_passed`);
  assert.equal(
    pcc.independent_kernel_recheck.nanoda_stack_size_bytes,
    8388608,
    `${label}: nanoda_stack_size_bytes must be 8388608`
  );
  assert.equal(
    pcc.independent_kernel_recheck.leanchecker_paranoid_passed,
    true,
    `${label}: leanchecker_paranoid_passed`
  );
  assertPureAxioms(pcc.independent_kernel_recheck.axioms, `${label} (nanoda)`);
}

function summarizePccLayer(pcc, ssaRelPath) {
  return {
    ssa_path: ssaRelPath,
    ssa_blake3: pcc.ssa_blake3,
    stmt_blake3: pcc.stmt_blake3,
    semantics_blake3: pcc.semantics_blake3,
    elf_blake3: pcc.elf_blake3,
    extraction_mode: pcc.extraction_mode,
    status: pcc.status,
    trust_model: pcc.trust_model,
    caller_len: pcc.caller_len,
    linked_text_len: pcc.linked_text_len,
    frame_bytes: pcc.frame_bytes,
    static_stack_bound_bytes: pcc.static_stack_bound_bytes,
    linked_text_blake3: pcc.linked_text_blake3,
    callees: pcc.callees ?? [],
    inclusive_resource_verified: pcc.inclusive_resource_verified,
    entry_pre_nonvacuous_verified: pcc.entry_pre_nonvacuous_verified,
    axioms: pcc.axioms,
    lean_ms: pcc.lean_ms,
    independent_kernel_recheck: {
      nanoda_passed: pcc.independent_kernel_recheck.nanoda_passed,
      nanoda_ms: pcc.independent_kernel_recheck.nanoda_ms,
      nanoda_decls: pcc.independent_kernel_recheck.nanoda_declarations_checked,
      nanoda_stack_size_bytes: pcc.independent_kernel_recheck.nanoda_stack_size_bytes,
      export_blake3: pcc.independent_kernel_recheck.export_blake3,
      exported_theorem_roots: pcc.independent_kernel_recheck.exported_theorem_roots ?? [],
      leanchecker_paranoid_passed: pcc.independent_kernel_recheck.leanchecker_paranoid_passed,
      leanchecker_paranoid_ms: pcc.independent_kernel_recheck.leanchecker_paranoid_ms,
    },
  };
}

// ============================================================================
// JS Reference Models for Differential Silicon Fuzzing
// ============================================================================
function makeSplitMix64(seedBigInt) {
  let state = seedBigInt & U64_MASK;
  return () => {
    state = (state + 0x9e3779b97f4a7c15n) & U64_MASK;
    let z = state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & U64_MASK;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & U64_MASK;
    return (z ^ (z >> 31n)) & U64_MASK;
  };
}

function refKvSlotCommit(slotBuf, op, val, delta) {
  const outSlot = Buffer.from(slotBuf);
  const ver0 = outSlot.readBigUInt64BE(16);
  const ver1 = (ver0 + 1n) & U64_MASK;
  let outVal = 0n;
  if (op !== 0n) {
    const sum = (val + delta) & U64_MASK;
    outSlot.writeBigUInt64BE(1n, 0);
    outSlot.writeBigUInt64BE(sum, 8);
    outSlot.writeBigUInt64BE(ver1, 16);
    outSlot.writeBigUInt64BE(delta & U64_MASK, 24);
    outVal = sum;
  } else {
    const cur = outSlot.readBigUInt64BE(8);
    outSlot.writeBigUInt64BE(ver1, 16);
    outVal = cur;
  }
  return { ret: outVal, slot: outSlot };
}

function refKvBatchApply(slotBuf, wireBuf) {
  const val = wireBuf.readBigUInt64BE(0);
  const delta = wireBuf.readBigUInt64BE(8);
  const step1 = refKvSlotCommit(slotBuf, 1n, val, delta);
  const step2 = refKvSlotCommit(step1.slot, 1n, step1.ret, delta);
  return { ret: step2.ret, slot: step2.slot };
}

function refKvBatchOuter(slotBuf, wireBuf) {
  const inner = refKvBatchApply(slotBuf, wireBuf);
  return { ret: (inner.ret + 1n) & U64_MASK, slot: inner.slot };
}

// ============================================================================
// AMD Zen 5 PROT_NONE + 2 KiB Poisoned-Stack + Callee-Saved ABI C Runner
// ============================================================================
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
 * AND poisoning 2048 bytes of stack below rsp with non-zero 0xA5A5A5A5DEADBEEF before EVERY call. */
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
  "  pushq %r9\n"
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
  "  subq $16, %rsp\n"
  "  movq %r10, (%rsp)\n"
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

typedef struct __attribute__((packed)) {
  uint8_t slot[64];
  uint64_t op;
  uint64_t val;
  uint64_t delta;
  uint64_t hi_flush;
} L1CaseIn;

typedef struct __attribute__((packed)) {
  uint8_t slot[64];
  uint64_t ret;
  uint64_t abi_err;
} CaseOut;

typedef struct __attribute__((packed)) {
  uint8_t slot[64];
  uint8_t wire[16];
  uint64_t hi_flush;
} L2CaseIn;

static int cmp_double(const void *a, const void *b) {
  double da = *(const double *)a, db = *(const double *)b;
  return (da > db) - (da < db);
}

int main(int argc, char **argv) {
  if (argc < 10) {
    fprintf(stderr, "usage: %s <l1.bin> <l2.bin> <l3.bin> <l1_in> <l1_out> <l2_in> <l2_out> <l3_in> <l3_out>\n", argv[0]);
    return 2;
  }
  size_t l1_len = 0, l2_len = 0, l3_len = 0;
  void *l1_code = map_wx_code(argv[1], &l1_len);
  void *l2_code = map_wx_code(argv[2], &l2_len);
  void *l3_code = map_wx_code(argv[3], &l3_len);

  GuardedRegion slot_reg = alloc_guarded(4096);
  GuardedRegion wire_reg = alloc_guarded(4096);

  /* 1. Execute all Layer-1 kv_slot_commit cases */
  FILE *f_l1_in = fopen(argv[4], "rb");
  FILE *f_l1_out = fopen(argv[5], "wb");
  if (!f_l1_in || !f_l1_out) { perror("l1 io"); return 2; }
  uint64_t l1_count = 0, l1_hi = 0, l1_lo = 0, l1_abi_err = 0;
  L1CaseIn c1;
  while (fread(&c1, sizeof(c1), 1, f_l1_in) == 1) {
    uint8_t *dut_slot = c1.hi_flush ? (slot_reg.data_hi - 64) : slot_reg.data_lo;
    memcpy(dut_slot, c1.slot, 64);
    uint64_t abi_err = 0;
    uint64_t ret = call_checked_abi(l1_code, (uint64_t)(uintptr_t)dut_slot, c1.op, c1.val, c1.delta, &abi_err);
    CaseOut o;
    memcpy(o.slot, dut_slot, 64);
    o.ret = ret;
    o.abi_err = abi_err;
    if (fwrite(&o, sizeof(o), 1, f_l1_out) != 1) { perror("fwrite l1"); return 2; }
    l1_count++;
    if (c1.hi_flush) l1_hi++; else l1_lo++;
    if (abi_err != 0) l1_abi_err++;
  }
  fclose(f_l1_in);
  fclose(f_l1_out);

  /* 2. Execute all Layer-2 kv_batch_apply cases */
  FILE *f_l2_in = fopen(argv[6], "rb");
  FILE *f_l2_out = fopen(argv[7], "wb");
  if (!f_l2_in || !f_l2_out) { perror("l2 io"); return 2; }
  uint64_t l2_count = 0, l2_hi = 0, l2_lo = 0, l2_abi_err = 0, l2_wire_mut = 0;
  L2CaseIn c2;
  while (fread(&c2, sizeof(c2), 1, f_l2_in) == 1) {
    uint8_t *dut_slot = c2.hi_flush ? (slot_reg.data_hi - 64) : slot_reg.data_lo;
    uint8_t *dut_wire = c2.hi_flush ? (wire_reg.data_hi - 16) : wire_reg.data_lo;
    memcpy(dut_slot, c2.slot, 64);
    memcpy(dut_wire, c2.wire, 16);
    uint64_t abi_err = 0;
    uint64_t ret = call_checked_abi(l2_code, (uint64_t)(uintptr_t)dut_slot, (uint64_t)(uintptr_t)dut_wire,
                                    0xDEADBEEFCAFEBABEULL, 0x123456789ABCDEF0ULL, &abi_err);
    if (memcmp(dut_wire, c2.wire, 16) != 0) l2_wire_mut++;
    CaseOut o;
    memcpy(o.slot, dut_slot, 64);
    o.ret = ret;
    o.abi_err = abi_err;
    if (fwrite(&o, sizeof(o), 1, f_l2_out) != 1) { perror("fwrite l2"); return 2; }
    l2_count++;
    if (c2.hi_flush) l2_hi++; else l2_lo++;
    if (abi_err != 0) l2_abi_err++;
  }
  fclose(f_l2_in);
  fclose(f_l2_out);

  /* 3. Execute all Layer-3 kv_batch_outer cases */
  FILE *f_l3_in = fopen(argv[8], "rb");
  FILE *f_l3_out = fopen(argv[9], "wb");
  if (!f_l3_in || !f_l3_out) { perror("l3 io"); return 2; }
  uint64_t l3_count = 0, l3_hi = 0, l3_lo = 0, l3_abi_err = 0, l3_wire_mut = 0;
  L2CaseIn c3;
  while (fread(&c3, sizeof(c3), 1, f_l3_in) == 1) {
    uint8_t *dut_slot = c3.hi_flush ? (slot_reg.data_hi - 64) : slot_reg.data_lo;
    uint8_t *dut_wire = c3.hi_flush ? (wire_reg.data_hi - 16) : wire_reg.data_lo;
    memcpy(dut_slot, c3.slot, 64);
    memcpy(dut_wire, c3.wire, 16);
    uint64_t abi_err = 0;
    uint64_t ret = call_checked_abi(l3_code, (uint64_t)(uintptr_t)dut_slot, (uint64_t)(uintptr_t)dut_wire,
                                    0xCAFEBABEDEADBEEFULL, 0xFEDCBA9876543210ULL, &abi_err);
    if (memcmp(dut_wire, c3.wire, 16) != 0) l3_wire_mut++;
    CaseOut o;
    memcpy(o.slot, dut_slot, 64);
    o.ret = ret;
    o.abi_err = abi_err;
    if (fwrite(&o, sizeof(o), 1, f_l3_out) != 1) { perror("fwrite l3"); return 2; }
    l3_count++;
    if (c3.hi_flush) l3_hi++; else l3_lo++;
    if (abi_err != 0) l3_abi_err++;
  }
  fclose(f_l3_in);
  fclose(f_l3_out);

  /* 4. Live AMD Zen 5 throughput benchmarks (median of 3 runs x 200,000 tx) */
  const int N_ITERS = 200000;
  Fn4 l1_fn = (Fn4)l1_code;
  Fn4 l2_fn = (Fn4)l2_code;
  Fn4 l3_fn = (Fn4)l3_code;
  uint8_t *b_slot = slot_reg.data_lo;
  uint8_t *b_wire = wire_reg.data_lo;
  memset(b_slot, 0, 64);
  memset(b_wire, 0, 16);
  b_wire[7] = 100;
  b_wire[15] = 7;

  double t_l1_set[3], t_l1_touch[3], t_l2_batch[3], t_l3_outer[3];
  volatile uint64_t sink = 0;
  for (int run = 0; run < 3; run++) {
    uint64_t acc = 0, t0, t1;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += l1_fn((uint64_t)(uintptr_t)b_slot, 1, 1000 + (uint64_t)i, 7);
    t1 = now_ns();
    t_l1_set[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += l1_fn((uint64_t)(uintptr_t)b_slot, 0, 0, 0);
    t1 = now_ns();
    t_l1_touch[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += l2_fn((uint64_t)(uintptr_t)b_slot, (uint64_t)(uintptr_t)b_wire, 0, 0);
    t1 = now_ns();
    t_l2_batch[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += l3_fn((uint64_t)(uintptr_t)b_slot, (uint64_t)(uintptr_t)b_wire, 0, 0);
    t1 = now_ns();
    t_l3_outer[run] = (double)(t1 - t0) / (double)N_ITERS;

    sink += acc;
  }
  qsort(t_l1_set, 3, sizeof(double), cmp_double);
  qsort(t_l1_touch, 3, sizeof(double), cmp_double);
  qsort(t_l2_batch, 3, sizeof(double), cmp_double);
  qsort(t_l3_outer, 3, sizeof(double), cmp_double);

  printf("{\n");
  printf("  \"kv_slot_commit\": {\n");
  printf("    \"executed_cases\": %llu,\n", (unsigned long long)l1_count);
  printf("    \"hi_flush_cases\": %llu,\n", (unsigned long long)l1_hi);
  printf("    \"lo_flush_cases\": %llu,\n", (unsigned long long)l1_lo);
  printf("    \"abi_clobbers\": %llu,\n", (unsigned long long)l1_abi_err);
  printf("    \"sigsegv\": 0,\n");
  printf("    \"zen5_ns_per_tx\": {\n");
  printf("      \"set_add_ns\": %.3f,\n", t_l1_set[1]);
  printf("      \"touch_read_ns\": %.3f\n", t_l1_touch[1]);
  printf("    }\n");
  printf("  },\n");
  printf("  \"kv_batch_apply\": {\n");
  printf("    \"executed_cases\": %llu,\n", (unsigned long long)l2_count);
  printf("    \"hi_flush_cases\": %llu,\n", (unsigned long long)l2_hi);
  printf("    \"lo_flush_cases\": %llu,\n", (unsigned long long)l2_lo);
  printf("    \"abi_clobbers\": %llu,\n", (unsigned long long)l2_abi_err);
  printf("    \"wire_mutations\": %llu,\n", (unsigned long long)l2_wire_mut);
  printf("    \"sigsegv\": 0,\n");
  printf("    \"zen5_ns_per_tx\": {\n");
  printf("      \"batch_apply_2x_call_sw_ns\": %.3f\n", t_l2_batch[1]);
  printf("    }\n");
  printf("  },\n");
  printf("  \"kv_batch_outer\": {\n");
  printf("    \"executed_cases\": %llu,\n", (unsigned long long)l3_count);
  printf("    \"hi_flush_cases\": %llu,\n", (unsigned long long)l3_hi);
  printf("    \"lo_flush_cases\": %llu,\n", (unsigned long long)l3_lo);
  printf("    \"abi_clobbers\": %llu,\n", (unsigned long long)l3_abi_err);
  printf("    \"wire_mutations\": %llu,\n", (unsigned long long)l3_wire_mut);
  printf("    \"sigsegv\": 0,\n");
  printf("    \"zen5_ns_per_tx\": {\n");
  printf("      \"batch_outer_depth3_call_sw_ns\": %.3f\n", t_l3_outer[1]);
  printf("    }\n");
  printf("  },\n");
  printf("  \"bench_iters_per_run\": %d,\n", N_ITERS);
  printf("  \"bench_runs\": 3,\n");
  printf("  \"sink_checksum\": %llu\n", (unsigned long long)sink);
  printf("}\n");

  return (l1_abi_err == 0 && l2_abi_err == 0 && l2_wire_mut == 0 && l3_abi_err == 0 && l3_wire_mut == 0) ? 0 : 1;
}
`;

function buildAndRunSiliconFuzz(tmpDir, l1Hex, l2Hex, l3Hex) {
  const l1BinPath = path.join(tmpDir, 'kv_slot_commit.verified.bin');
  const l2BinPath = path.join(tmpDir, 'kv_batch_apply.verified.bin');
  const l3BinPath = path.join(tmpDir, 'kv_batch_outer.verified.bin');
  fs.writeFileSync(l1BinPath, Buffer.from(l1Hex, 'hex'));
  fs.writeFileSync(l2BinPath, Buffer.from(l2Hex, 'hex'));
  fs.writeFileSync(l3BinPath, Buffer.from(l3Hex, 'hex'));

  const rng = makeSplitMix64(0x20261203a55a2c01n);
  const L1_CASES = 5500;
  const L2_CASES = 5500;
  const L3_CASES = 5500;

  // Build Layer-1 test vectors (directed boundary + randomized)
  const l1Cases = [];
  const edgeVals = [
    0n,
    1n,
    0x7fffffffffffffffn,
    0x8000000000000000n,
    0xfffffffffffffffen,
    0xffffffffffffffffn,
  ];
  for (let hf = 0; hf < 2; hf++) {
    for (const op of [0n, 1n]) {
      for (const val of edgeVals) {
        for (const delta of [0n, 1n, 0xffffffffffffffffn]) {
          const slot = Buffer.alloc(64);
          slot.fill(0xa5 ^ (l1Cases.length & 0xff));
          slot.writeBigUInt64BE(op === 0n ? 1n : 0n, 0);
          slot.writeBigUInt64BE(val ^ 0x123456789abcdef0n, 8);
          slot.writeBigUInt64BE(l1Cases.length % 2 === 0 ? 0xffffffffffffffffn : BigInt(l1Cases.length), 16);
          slot.writeBigUInt64BE(delta ^ 0x5555555555555555n, 24);
          l1Cases.push({ slot, op, val, delta, hiFlush: BigInt(hf) });
        }
      }
    }
  }
  while (l1Cases.length < L1_CASES) {
    const idx = l1Cases.length;
    const slot = Buffer.alloc(64);
    for (let off = 0; off < 64; off += 8) {
      slot.writeBigUInt64BE(rng(), off);
    }
    const op = rng() & 1n;
    const val = rng();
    const delta = rng();
    l1Cases.push({ slot, op, val, delta, hiFlush: BigInt(idx & 1) });
  }

  // Build Layer-2 test vectors (directed boundary + randomized)
  const l2Cases = [];
  for (let hf = 0; hf < 2; hf++) {
    for (const val of edgeVals) {
      for (const delta of edgeVals) {
        const slot = Buffer.alloc(64);
        slot.fill(0x5a ^ (l2Cases.length & 0xff));
        slot.writeBigUInt64BE(0n, 0);
        slot.writeBigUInt64BE(0xdeadbeefcafebaben, 8);
        slot.writeBigUInt64BE(l2Cases.length % 3 === 0 ? 0xfffffffffffffffen : BigInt(l2Cases.length), 16);
        slot.writeBigUInt64BE(0n, 24);
        const wire = Buffer.alloc(16);
        wire.writeBigUInt64BE(val, 0);
        wire.writeBigUInt64BE(delta, 8);
        l2Cases.push({ slot, wire, hiFlush: BigInt(hf) });
      }
    }
  }
  while (l2Cases.length < L2_CASES) {
    const idx = l2Cases.length;
    const slot = Buffer.alloc(64);
    for (let off = 0; off < 64; off += 8) {
      slot.writeBigUInt64BE(rng(), off);
    }
    const wire = Buffer.alloc(16);
    wire.writeBigUInt64BE(rng(), 0);
    wire.writeBigUInt64BE(rng(), 8);
    l2Cases.push({ slot, wire, hiFlush: BigInt(idx & 1) });
  }

  // Build Layer-3 test vectors (directed boundary + randomized)
  const l3Cases = [];
  for (let hf = 0; hf < 2; hf++) {
    for (const val of edgeVals) {
      for (const delta of [0n, 1n, 0xffffffffffffffffn]) {
        const slot = Buffer.alloc(64);
        slot.fill(0x3c ^ (l3Cases.length & 0xff));
        slot.writeBigUInt64BE(0n, 0);
        slot.writeBigUInt64BE(0x1122334455667788n, 8);
        slot.writeBigUInt64BE(l3Cases.length % 3 === 0 ? 0xfffffffffffffffen : BigInt(l3Cases.length), 16);
        slot.writeBigUInt64BE(0n, 24);
        const wire = Buffer.alloc(16);
        wire.writeBigUInt64BE(val, 0);
        wire.writeBigUInt64BE(delta, 8);
        l3Cases.push({ slot, wire, hiFlush: BigInt(hf) });
      }
    }
  }
  while (l3Cases.length < L3_CASES) {
    const idx = l3Cases.length;
    const slot = Buffer.alloc(64);
    for (let off = 0; off < 64; off += 8) {
      slot.writeBigUInt64BE(rng(), off);
    }
    const wire = Buffer.alloc(16);
    wire.writeBigUInt64BE(rng(), 0);
    wire.writeBigUInt64BE(rng(), 8);
    l3Cases.push({ slot, wire, hiFlush: BigInt(idx & 1) });
  }

  // Serialize binary inputs
  const l1InPath = path.join(tmpDir, 'l1_cases.in');
  const l1OutPath = path.join(tmpDir, 'l1_cases.out');
  const l2InPath = path.join(tmpDir, 'l2_cases.in');
  const l2OutPath = path.join(tmpDir, 'l2_cases.out');
  const l3InPath = path.join(tmpDir, 'l3_cases.in');
  const l3OutPath = path.join(tmpDir, 'l3_cases.out');

  {
    const buf = Buffer.alloc(l1Cases.length * 96);
    for (let i = 0; i < l1Cases.length; i++) {
      const base = i * 96;
      const c = l1Cases[i];
      c.slot.copy(buf, base);
      buf.writeBigUInt64LE(c.op, base + 64);
      buf.writeBigUInt64LE(c.val, base + 72);
      buf.writeBigUInt64LE(c.delta, base + 80);
      buf.writeBigUInt64LE(c.hiFlush, base + 88);
    }
    fs.writeFileSync(l1InPath, buf);
  }
  {
    const buf = Buffer.alloc(l2Cases.length * 88);
    for (let i = 0; i < l2Cases.length; i++) {
      const base = i * 88;
      const c = l2Cases[i];
      c.slot.copy(buf, base);
      c.wire.copy(buf, base + 64);
      buf.writeBigUInt64LE(c.hiFlush, base + 80);
    }
    fs.writeFileSync(l2InPath, buf);
  }
  {
    const buf = Buffer.alloc(l3Cases.length * 88);
    for (let i = 0; i < l3Cases.length; i++) {
      const base = i * 88;
      const c = l3Cases[i];
      c.slot.copy(buf, base);
      c.wire.copy(buf, base + 64);
      buf.writeBigUInt64LE(c.hiFlush, base + 80);
    }
    fs.writeFileSync(l3InPath, buf);
  }

  const fuzzCPath = path.join(tmpDir, 'fuzz_nssa2c.c');
  const fuzzBinPath = path.join(tmpDir, 'fuzz_nssa2c');
  fs.writeFileSync(fuzzCPath, SILICON_FUZZ_C);

  const ccRes = runCmd(
    CLANG_BIN,
    ['-O2', '-march=native', '-Wall', '-Wextra', '-o', fuzzBinPath, fuzzCPath],
    { env: { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' } }
  );
  assert.equal(ccRes.status, 0, `clang compile failed:\n${ccRes.stderr}\n${ccRes.stdout}`);

  const runRes = runCmd(fuzzBinPath, [
    l1BinPath,
    l2BinPath,
    l3BinPath,
    l1InPath,
    l1OutPath,
    l2InPath,
    l2OutPath,
    l3InPath,
    l3OutPath,
  ]);
  assert.equal(runRes.status, 0, `Zen 5 silicon fuzzer FAILED:\n${runRes.stderr}\n${runRes.stdout}`);
  const hwStats = parseJsonStrict(runRes.stdout, 'Zen 5 silicon fuzzer');

  // Differential verification in JS against reference models for EVERY case!
  let l1Mismatches = 0;
  let l1SetAddCases = 0;
  let l1TouchReadCases = 0;
  let l1FrameChecked = 0;
  {
    const outBuf = fs.readFileSync(l1OutPath);
    assert.equal(outBuf.length, l1Cases.length * 80, 'l1_cases.out size mismatch');
    for (let i = 0; i < l1Cases.length; i++) {
      const base = i * 80;
      const dutSlot = outBuf.subarray(base, base + 64);
      const dutRet = outBuf.readBigUInt64LE(base + 64);
      const dutAbiErr = outBuf.readBigUInt64LE(base + 72);
      const c = l1Cases[i];
      const ref = refKvSlotCommit(c.slot, c.op, c.val, c.delta);
      if (c.op !== 0n) l1SetAddCases++;
      else l1TouchReadCases++;
      l1FrameChecked++;
      // Verify untouched tail [32..64) explicitly + full slot equality + return value + ABI
      const tailPreserved = dutSlot.subarray(32, 64).equals(c.slot.subarray(32, 64));
      if (dutAbiErr !== 0n || dutRet !== ref.ret || !dutSlot.equals(ref.slot) || !tailPreserved) {
        l1Mismatches++;
      }
    }
  }

  let l2Mismatches = 0;
  let l2FrameChecked = 0;
  {
    const outBuf = fs.readFileSync(l2OutPath);
    assert.equal(outBuf.length, l2Cases.length * 80, 'l2_cases.out size mismatch');
    for (let i = 0; i < l2Cases.length; i++) {
      const base = i * 80;
      const dutSlot = outBuf.subarray(base, base + 64);
      const dutRet = outBuf.readBigUInt64LE(base + 64);
      const dutAbiErr = outBuf.readBigUInt64LE(base + 72);
      const c = l2Cases[i];
      const ref = refKvBatchApply(c.slot, c.wire);
      l2FrameChecked++;
      const tailPreserved = dutSlot.subarray(32, 64).equals(c.slot.subarray(32, 64));
      if (dutAbiErr !== 0n || dutRet !== ref.ret || !dutSlot.equals(ref.slot) || !tailPreserved) {
        l2Mismatches++;
      }
    }
  }

  let l3Mismatches = 0;
  let l3FrameChecked = 0;
  {
    const outBuf = fs.readFileSync(l3OutPath);
    assert.equal(outBuf.length, l3Cases.length * 80, 'l3_cases.out size mismatch');
    for (let i = 0; i < l3Cases.length; i++) {
      const base = i * 80;
      const dutSlot = outBuf.subarray(base, base + 64);
      const dutRet = outBuf.readBigUInt64LE(base + 64);
      const dutAbiErr = outBuf.readBigUInt64LE(base + 72);
      const c = l3Cases[i];
      const ref = refKvBatchOuter(c.slot, c.wire);
      l3FrameChecked++;
      const tailPreserved = dutSlot.subarray(32, 64).equals(c.slot.subarray(32, 64));
      if (dutAbiErr !== 0n || dutRet !== ref.ret || !dutSlot.equals(ref.slot) || !tailPreserved) {
        l3Mismatches++;
      }
    }
  }

  assert.equal(l1Mismatches, 0, `kv_slot_commit mismatches: ${l1Mismatches}`);
  assert.equal(l2Mismatches, 0, `kv_batch_apply mismatches: ${l2Mismatches}`);
  assert.equal(l3Mismatches, 0, `kv_batch_outer mismatches: ${l3Mismatches}`);
  assert.equal(hwStats.kv_slot_commit.abi_clobbers, 0, 'kv_slot_commit ABI clobbers');
  assert.equal(hwStats.kv_batch_apply.abi_clobbers, 0, 'kv_batch_apply ABI clobbers');
  assert.equal(hwStats.kv_batch_apply.wire_mutations, 0, 'kv_batch_apply wire mutations');
  assert.equal(hwStats.kv_batch_outer.abi_clobbers, 0, 'kv_batch_outer ABI clobbers');
  assert.equal(hwStats.kv_batch_outer.wire_mutations, 0, 'kv_batch_outer wire mutations');
  assert.ok(hwStats.kv_slot_commit.executed_cases >= 5500);
  assert.ok(hwStats.kv_batch_apply.executed_cases >= 5500);
  assert.ok(hwStats.kv_batch_outer.executed_cases >= 5500);

  return {
    kv_slot_commit: {
      total_cases: l1Cases.length,
      hi_flush_cases: hwStats.kv_slot_commit.hi_flush_cases,
      lo_flush_cases: hwStats.kv_slot_commit.lo_flush_cases,
      set_add_cases: l1SetAddCases,
      touch_read_cases: l1TouchReadCases,
      frame_preservation_checked: l1FrameChecked,
      mismatches: l1Mismatches,
      abi_clobbers: hwStats.kv_slot_commit.abi_clobbers,
      sigsegv: 0,
      zen5_ns_per_tx: hwStats.kv_slot_commit.zen5_ns_per_tx,
    },
    kv_batch_apply: {
      total_cases: l2Cases.length,
      hi_flush_cases: hwStats.kv_batch_apply.hi_flush_cases,
      lo_flush_cases: hwStats.kv_batch_apply.lo_flush_cases,
      frame_preservation_checked: l2FrameChecked,
      wire_mutations: hwStats.kv_batch_apply.wire_mutations,
      mismatches: l2Mismatches,
      abi_clobbers: hwStats.kv_batch_apply.abi_clobbers,
      sigsegv: 0,
      zen5_ns_per_tx: hwStats.kv_batch_apply.zen5_ns_per_tx,
    },
    kv_batch_outer: {
      total_cases: l3Cases.length,
      hi_flush_cases: hwStats.kv_batch_outer.hi_flush_cases,
      lo_flush_cases: hwStats.kv_batch_outer.lo_flush_cases,
      frame_preservation_checked: l3FrameChecked,
      wire_mutations: hwStats.kv_batch_outer.wire_mutations,
      mismatches: l3Mismatches,
      abi_clobbers: hwStats.kv_batch_outer.abi_clobbers,
      sigsegv: 0,
      zen5_ns_per_tx: hwStats.kv_batch_outer.zen5_ns_per_tx,
    },
    bench_iters_per_run: hwStats.bench_iters_per_run,
    bench_runs: hwStats.bench_runs,
    sink_checksum: hwStats.sink_checksum,
    stack_poison_sentinel_hex: '0xa5a5a5a5deadbeef',
    stack_poison_bytes_per_call: 2048,
    prot_none_guards: true,
    reference_model: 'js_bigint_exact_64bit',
  };
}

function main() {
  const gitInfo = getGitCommitAndCheckClean();
  assertZeroOleansInProofs();
  const startupNobleLowerSha256 = sha256File(NOBLE_LOWER_BIN);
  const startupNoblePccSha256 = sha256File(NOBLE_PCC_BIN);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'nssa2c-chain-'));
  const calleeStoreDir = path.join(tmpDir, 'sw-callee-store');
  const freshBaseOleanDir = path.join(tmpDir, 'base-oleans');
  fs.mkdirSync(calleeStoreDir, { recursive: true, mode: 0o700 });
  fs.mkdirSync(freshBaseOleanDir, { recursive: true, mode: 0o700 });

  try {
    // =========================================================================
    // [Stage 1] Layer 1 (`kv_slot_commit.nssa`) — Cold Compile, Dual-Kernel Certify & Register
    // =========================================================================
    console.log('[Stage 1/6] Compiling & certifying Layer 1 (`kv_slot_commit.nssa`) with --register-store --expected-dest-store-blake3 absent --independent-kernel...');
    const l1Elf = path.join(tmpDir, 'kv_slot_commit.so');
    const l1Wit = path.join(tmpDir, 'kv_slot_commit.witness.json');

    const l1CompRes = runCmd(NOBLE_LOWER_BIN, [
      'compile-store-world',
      '--ssa',
      LAYER1_NSSA_PATH,
      '--out-elf',
      l1Elf,
      '--out-witness',
      l1Wit,
    ]);
    assert.equal(l1CompRes.status, 0, `L1 compile-store-world failed:\n${l1CompRes.stderr}\n${l1CompRes.stdout}`);
    const l1Comp = parseJsonStrict(l1CompRes.stdout, 'L1 compile-store-world');
    assert.equal(l1Comp.status, 'ok');
    assert.equal(l1Comp.trust_role, 'untrusted_compiler_zero_lean_emission');

    const l1PccRes = runCmd(
      NOBLE_PCC_BIN,
      [
        'verify-store-world-pcc',
        '--ssa',
        LAYER1_NSSA_PATH,
        '--elf',
        l1Elf,
        '--witness',
        l1Wit,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
        '--register-store',
        calleeStoreDir,
        '--expected-dest-store-blake3',
        'absent',
        '--timeout-ms',
        '900000',
        '--independent-kernel',
      ],
      { timeoutMs: 960000 }
    );
    assert.equal(l1PccRes.status, 0, `L1 verify-store-world-pcc failed:\n${l1PccRes.stderr}\n${l1PccRes.stdout}`);
    const l1Pcc = parseJsonStrict(l1PccRes.stdout, 'L1 verify-store-world-pcc');
    assertStrictDualKernelReceipt(l1Pcc, 'kv_slot_commit');
    assert.ok(
      l1Pcc.authenticated_base_olean_pins && Object.keys(l1Pcc.authenticated_base_olean_pins).length > 0,
      'L1 cold build must emit non-empty authenticated_base_olean_pins'
    );
    const baseOleanPinsCsv = Object.entries(l1Pcc.authenticated_base_olean_pins)
      .map(([mod, hash]) => `${mod}=${hash}`)
      .join(',');
    assert.ok(
      typeof l1Pcc.store_index_blake3 === 'string' && /^[0-9a-f]{64}$/.test(l1Pcc.store_index_blake3),
      `L1 --register-store must return 64-hex store_index_blake3, got: ${l1Pcc.store_index_blake3}`
    );
    const pin1 = l1Pcc.store_index_blake3;
    const regStoreJson1 = parseJsonStrict(
      fs.readFileSync(path.join(calleeStoreDir, 'store-world-callees.json'), 'utf8'),
      'store-world-callees.json (after L1)'
    );
    assert.equal(regStoreJson1.callees.length, 1, 'Expected 1 registered StoreWorld callee after L1');
    const regRec1 = regStoreJson1.callees[0];
    assert.ok(
      regRec1.ssa_blake3 === LAYER1_HASH ||
        regRec1.raw_text_blake3 === LAYER1_HASH ||
        regRec1.text_blake3 === LAYER1_HASH,
      `Registered Layer 1 hashes (ssa=${regRec1.ssa_blake3}, raw=${regRec1.raw_text_blake3}, text=${regRec1.text_blake3}) must match kv_batch_apply selector ${LAYER1_HASH}`
    );
    assert.equal(regRec1.independent_kernel_verified, true);
    assert.equal(regRec1.trust_model, EXPECTED_TRUST_MODEL);

    console.log(
      `  kv_slot_commit: ${l1Pcc.linked_text_len} B | pin1=${pin1.slice(0, 16)}... | lean=${l1Pcc.lean_ms}ms | nanoda=${l1Pcc.independent_kernel_recheck.nanoda_ms}ms | paranoid=${l1Pcc.independent_kernel_recheck.leanchecker_paranoid_ms}ms`
    );

    // =========================================================================
    // [Stage 2] Layer 2 (`kv_batch_apply.nssa`) — Non-Leaf Compile, Dual-Kernel Certify & Register
    // =========================================================================
    console.log('[Stage 2/6] Compiling & certifying Layer 2 (`kv_batch_apply.nssa`) with --callee-store + --register-store (pin1 -> pin2)...');
    const l2Elf = path.join(tmpDir, 'kv_batch_apply.so');
    const l2Wit = path.join(tmpDir, 'kv_batch_apply.witness.json');

    const l2CompRes = runCmd(NOBLE_LOWER_BIN, [
      'compile-store-world',
      '--ssa',
      LAYER2_NSSA_PATH,
      '--callee-store',
      calleeStoreDir,
      '--out-elf',
      l2Elf,
      '--out-witness',
      l2Wit,
    ]);
    assert.equal(l2CompRes.status, 0, `L2 compile-store-world failed:\n${l2CompRes.stderr}\n${l2CompRes.stdout}`);
    const l2Comp = parseJsonStrict(l2CompRes.stdout, 'L2 compile-store-world');
    assert.equal(l2Comp.status, 'ok');
    assert.equal(l2Comp.trust_role, 'untrusted_compiler_zero_lean_emission');

    const l2PccRes = runCmd(
      NOBLE_PCC_BIN,
      [
        'verify-store-world-pcc',
        '--ssa',
        LAYER2_NSSA_PATH,
        '--elf',
        l2Elf,
        '--witness',
        l2Wit,
        '--callee-store',
        calleeStoreDir,
        '--expected-callee-store-blake3',
        pin1,
        '--register-store',
        calleeStoreDir,
        '--expected-dest-store-blake3',
        pin1,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
        '--timeout-ms',
        '900000',
        '--independent-kernel',
      ],
      { timeoutMs: 960000 }
    );
    assert.equal(l2PccRes.status, 0, `L2 verify-store-world-pcc failed:\n${l2PccRes.stderr}\n${l2PccRes.stdout}`);
    const l2Pcc = parseJsonStrict(l2PccRes.stdout, 'L2 verify-store-world-pcc');
    assertStrictDualKernelReceipt(l2Pcc, 'kv_batch_apply');
    assert.ok(
      l2Pcc.linked_text_len > l2Pcc.caller_len,
      `Expected linked_text_len (${l2Pcc.linked_text_len}) > caller_len (${l2Pcc.caller_len})`
    );
    assert.ok(
      typeof l2Pcc.store_index_blake3 === 'string' && /^[0-9a-f]{64}$/.test(l2Pcc.store_index_blake3),
      `L2 --register-store must return 64-hex store_index_blake3, got: ${l2Pcc.store_index_blake3}`
    );
    const pin2 = l2Pcc.store_index_blake3;
    assert.notEqual(pin2, pin1, 'pin2 after non-leaf registration must differ from pin1');
    const regStoreJson2 = parseJsonStrict(
      fs.readFileSync(path.join(calleeStoreDir, 'store-world-callees.json'), 'utf8'),
      'store-world-callees.json (after L2)'
    );
    assert.equal(regStoreJson2.callees.length, 2, 'Expected 2 registered StoreWorld callees after L2');
    const regRec2 = regStoreJson2.callees.find((r) => r.ssa_blake3 === LAYER2_HASH);
    assert.ok(regRec2, `Expected registered Layer 2 record with ssa_blake3=${LAYER2_HASH}`);
    assert.equal(regRec2.depth, 2, 'Registered Layer 2 record must have depth=2');
    assert.equal(regRec2.independent_kernel_verified, true);
    assert.equal(regRec2.trust_model, EXPECTED_TRUST_MODEL);

    console.log(
      `  kv_batch_apply: ${l2Pcc.linked_text_len} B (${l2Pcc.caller_len} B caller + linked kv_slot_commit) | pin2=${pin2.slice(0, 16)}... | lean=${l2Pcc.lean_ms}ms | nanoda=${l2Pcc.independent_kernel_recheck.nanoda_ms}ms | paranoid=${l2Pcc.independent_kernel_recheck.leanchecker_paranoid_ms}ms`
    );

    // =========================================================================
    // [Stage 3] Layer 3 (`kv_batch_outer.nssa`) — Depth-3 Caller Certifying Direct Child + Transitive Grandchild
    // =========================================================================
    console.log('[Stage 3/6] Compiling & certifying Layer 3 (`kv_batch_outer.nssa`, depth-3) with --callee-store (pin2)...');
    const l3Elf = path.join(tmpDir, 'kv_batch_outer.so');
    const l3Wit = path.join(tmpDir, 'kv_batch_outer.witness.json');

    const l3CompRes = runCmd(NOBLE_LOWER_BIN, [
      'compile-store-world',
      '--ssa',
      LAYER3_NSSA_PATH,
      '--callee-store',
      calleeStoreDir,
      '--out-elf',
      l3Elf,
      '--out-witness',
      l3Wit,
    ]);
    assert.equal(l3CompRes.status, 0, `L3 compile-store-world failed:\n${l3CompRes.stderr}\n${l3CompRes.stdout}`);
    const l3Comp = parseJsonStrict(l3CompRes.stdout, 'L3 compile-store-world');
    assert.equal(l3Comp.status, 'ok');
    assert.equal(l3Comp.trust_role, 'untrusted_compiler_zero_lean_emission');

    const l3PccRes = runCmd(
      NOBLE_PCC_BIN,
      [
        'verify-store-world-pcc',
        '--ssa',
        LAYER3_NSSA_PATH,
        '--elf',
        l3Elf,
        '--witness',
        l3Wit,
        '--callee-store',
        calleeStoreDir,
        '--expected-callee-store-blake3',
        pin2,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
        '--timeout-ms',
        '900000',
        '--independent-kernel',
      ],
      { timeoutMs: 960000 }
    );
    assert.equal(l3PccRes.status, 0, `L3 verify-store-world-pcc failed:\n${l3PccRes.stderr}\n${l3PccRes.stdout}`);
    const l3Pcc = parseJsonStrict(l3PccRes.stdout, 'L3 verify-store-world-pcc');
    assertStrictDualKernelReceipt(l3Pcc, 'kv_batch_outer');
    assert.ok(
      l3Pcc.linked_text_len > l3Pcc.caller_len,
      `Expected L3 linked_text_len (${l3Pcc.linked_text_len}) > caller_len (${l3Pcc.caller_len})`
    );
    assert.ok(
      l3Pcc.independent_kernel_recheck.nanoda_declarations_checked >
        l2Pcc.independent_kernel_recheck.nanoda_declarations_checked,
      'Depth-3 export must check transitive child + grandchild declarations'
    );
    const l3Roots = l3Pcc.independent_kernel_recheck.exported_theorem_roots ?? [];
    assert.ok(
      l3Roots.some((r) => r === 'sw_callee_universal_res_0' || r.endsWith('.sw_callee_universal_res_0')),
      `L3 exported_theorem_roots MUST explicitly contain direct child universal root sw_callee_universal_res_0 (got ${JSON.stringify(l3Roots)})`
    );
    assert.ok(
      l3Roots.some((r) => r === 'sw_callee_universal_res_0_0' || r.endsWith('.sw_callee_universal_res_0_0')),
      `L3 exported_theorem_roots MUST explicitly contain transitive grandchild universal root sw_callee_universal_res_0_0 (got ${JSON.stringify(l3Roots)})`
    );

    console.log(
      `  kv_batch_outer: ${l3Pcc.linked_text_len} B (${l3Pcc.caller_len} B caller + linked kv_batch_apply -> kv_slot_commit) | lean=${l3Pcc.lean_ms}ms | nanoda=${l3Pcc.independent_kernel_recheck.nanoda_ms}ms (${l3Pcc.independent_kernel_recheck.nanoda_declarations_checked} decls, ${l3Roots.length} roots) | paranoid=${l3Pcc.independent_kernel_recheck.leanchecker_paranoid_ms}ms`
    );

    // =========================================================================
    // [Stage 4] Live AMD Zen 5 PROT_NONE + 2 KiB Poisoned-Stack Silicon Fuzzing
    // =========================================================================
    console.log('[Stage 4/6] Running live AMD Zen 5 PROT_NONE + 2 KiB poisoned-stack silicon fuzzing (L1: 5,500 | L2: 5,500 | L3: 5,500)...');
    const silicon = buildAndRunSiliconFuzz(
      tmpDir,
      l1Pcc.verified_linked_text_hex,
      l2Pcc.verified_linked_text_hex,
      l3Pcc.verified_linked_text_hex
    );
    console.log(
      `  kv_slot_commit: ${silicon.kv_slot_commit.total_cases} cases (0 mismatches, 0 SIGSEGV, 0 ABI clobbers) | SET_ADD=${silicon.kv_slot_commit.zen5_ns_per_tx.set_add_ns} ns/tx, TOUCH_READ=${silicon.kv_slot_commit.zen5_ns_per_tx.touch_read_ns} ns/tx`
    );
    console.log(
      `  kv_batch_apply: ${silicon.kv_batch_apply.total_cases} cases (0 mismatches, 0 SIGSEGV, 0 ABI clobbers) | BATCH_2X_CALL_SW=${silicon.kv_batch_apply.zen5_ns_per_tx.batch_apply_2x_call_sw_ns} ns/tx`
    );
    console.log(
      `  kv_batch_outer: ${silicon.kv_batch_outer.total_cases} cases (0 mismatches, 0 SIGSEGV, 0 ABI clobbers) | DEPTH3_OUTER_CALL_SW=${silicon.kv_batch_outer.zen5_ns_per_tx.batch_outer_depth3_call_sw_ns} ns/tx`
    );

    // =========================================================================
    // [Stage 5] 11 Cause-Specific Fail-Closed Negative Controls
    // =========================================================================
    console.log('[Stage 5/6] Running 11 cause-specific fail-closed negative controls...');
    const negControls = [];

    // NC-1: Tampered callee byte inside linked `kv_batch_apply` ELF (`E_PCC_SW_BYTES_MISMATCH`)
    {
      const elfBuf = Buffer.from(fs.readFileSync(l2Elf));
      const linkedBytes = Buffer.from(l2Pcc.verified_linked_text_hex, 'hex');
      const textOff = elfBuf.indexOf(linkedBytes);
      assert.ok(textOff >= 0, 'Could not locate verified linked .text inside kv_batch_apply.so');
      // Flip 1 bit strictly inside the embedded Layer-1 callee body starting at `callees[0].target_offset`
      // (NOT inside inter-function alignment padding `[caller_len, target_offset)`!).
      const callee0 = l2Pcc.callees[0];
      assert.ok(
        callee0 &&
          typeof callee0.target_offset === 'number' &&
          typeof callee0.byte_len === 'number' &&
          callee0.byte_len > 4,
        'Expected l2Pcc.callees[0] with numeric target_offset and byte_len > 4'
      );
      assert.ok(
        callee0.target_offset >= l2Pcc.caller_len,
        `callee0.target_offset (${callee0.target_offset}) must be >= caller_len (${l2Pcc.caller_len})`
      );
      const calleeBytePos = textOff + callee0.target_offset + 4;
      assert.ok(
        calleeBytePos >= textOff + callee0.target_offset &&
          calleeBytePos < textOff + callee0.target_offset + callee0.byte_len,
        `calleeBytePos (${calleeBytePos}) must lie inside embedded callee[0] body [${textOff + callee0.target_offset}, ${textOff + callee0.target_offset + callee0.byte_len})`
      );
      assert.ok(calleeBytePos < textOff + linkedBytes.length, 'calleeBytePos out of linked .text range');
      elfBuf[calleeBytePos] ^= 0x01;
      const badElf = path.join(tmpDir, 'nc1_tampered_callee_byte.so');
      fs.writeFileSync(badElf, elfBuf);

      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        LAYER2_NSSA_PATH,
        '--elf',
        badElf,
        '--witness',
        l2Wit,
        '--callee-store',
        calleeStoreDir,
        '--expected-callee-store-blake3',
        pin2,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'NC-1 tampered callee byte MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'NC-1');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_SW_BYTES_MISMATCH');
      negControls.push({
        id: 'nc1_tampered_callee_byte_in_linked_elf',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // NC-2: Unpinned `--register-store` omitting `--independent-kernel`
    {
      const unpinnedStore = path.join(tmpDir, 'nc2-unpinned-store');
      fs.mkdirSync(unpinnedStore, { recursive: true });
      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        LAYER1_NSSA_PATH,
        '--elf',
        l1Elf,
        '--witness',
        l1Wit,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--register-store',
        unpinnedStore,
      ]);
      assert.notEqual(r.status, 0, 'NC-2 unpinned --register-store MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'NC-2');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL');
      negControls.push({
        id: 'nc2_register_store_without_independent_kernel',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // NC-3: Tampered `.olean.binding.json` sidecar in `--callee-store`
    {
      const storeJsonPath = path.join(calleeStoreDir, 'store-world-callees.json');
      const storeJson = JSON.parse(fs.readFileSync(storeJsonPath, 'utf8'));
      const rec = storeJson.callees[0];
      const origin = rec.origin;
      assert.ok(
        origin && origin.origin === 'certified_store_world' && origin.olean_dir && origin.lean_module,
        'Expected certified_store_world origin'
      );
      const bindingPath = path.join(origin.olean_dir, `${origin.lean_module}.olean.binding.json`);
      const origBindingRaw = fs.readFileSync(bindingPath, 'utf8');
      const tamperedBinding = JSON.parse(origBindingRaw);
      tamperedBinding.olean_blake3 = '0'.repeat(64);
      fs.writeFileSync(bindingPath, JSON.stringify(tamperedBinding, null, 2));

      try {
        const r = runCmd(NOBLE_PCC_BIN, [
          'verify-store-world-pcc',
          '--ssa',
          LAYER2_NSSA_PATH,
          '--elf',
          l2Elf,
          '--witness',
          l2Wit,
          '--callee-store',
          calleeStoreDir,
          '--expected-callee-store-blake3',
          pin2,
          '--proof-dir',
          PROOF_DIR,
          '--lean-bin',
          LEAN_BIN,
          '--olean-dir',
          freshBaseOleanDir,
        ]);
        assert.notEqual(r.status, 0, 'NC-3 tampered .olean.binding.json MUST be rejected');
        const j = parseJsonStrict(r.stdout, 'NC-3');
        assert.equal(j.verified, false);
        assert.equal(j.error_code, 'E_PCC_SW_OLEAN_HASH_MISMATCH');
        negControls.push({
          id: 'nc3_tampered_olean_binding_sidecar',
          rejected: true,
          error_code: j.error_code,
        });
      } finally {
        fs.writeFileSync(bindingPath, origBindingRaw);
      }
    }

    // NC-4: Disk-smuggled `Builtin` origin in `store-world-callees.json` (`E_SW_STORE_BUILTIN_FORBIDDEN`)
    {
      const storeJsonPath = path.join(calleeStoreDir, 'store-world-callees.json');
      const smuggledStore = JSON.parse(fs.readFileSync(storeJsonPath, 'utf8'));
      smuggledStore.callees[0].origin = { origin: 'builtin', name: 'forged_builtin' };
      const smuggledPath = path.join(tmpDir, 'nc4_smuggled_builtin_store.json');
      fs.writeFileSync(smuggledPath, JSON.stringify(smuggledStore, null, 2));

      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        LAYER2_NSSA_PATH,
        '--elf',
        l2Elf,
        '--witness',
        l2Wit,
        '--callee-store',
        smuggledPath,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
      ]);
      assert.notEqual(r.status, 0, 'NC-4 disk-smuggled Builtin origin MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'NC-4');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_SW_STORE_BUILTIN_FORBIDDEN');
      negControls.push({
        id: 'nc4_disk_smuggled_builtin_origin',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // NC-5: Uninitialized arg passed to `call_sw` (`E_SW_UNINIT_VAR`)
    {
      const uninitSsa = [
        '@pre writable_const 0 64',
        'fn nc5_uninit_call_sw(buf.u8 %slot, %flag: i64) -> i64 {',
        '  %c0 = const 0',
        '  %c1 = const 1',
        '  if %flag {',
        '    %v = const 42',
        '  }',
        `  %r = call_sw @kv_slot_commit#${LAYER1_HASH}(%slot, %c1, %v, %c0)`,
        '  ret %r',
        '}',
        '',
      ].join('\n');
      const uninitPath = path.join(tmpDir, 'nc5_uninit_call_sw.nssa');
      fs.writeFileSync(uninitPath, uninitSsa);

      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        uninitPath,
        '--elf',
        l2Elf,
        '--witness',
        l2Wit,
        '--callee-store',
        calleeStoreDir,
        '--expected-callee-store-blake3',
        pin2,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
      ]);
      assert.notEqual(r.status, 0, 'NC-5 uninitialized arg to call_sw MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'NC-5');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_SW_UNINIT_VAR');
      negControls.push({
        id: 'nc5_uninit_arg_to_call_sw',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // NC-6: Writable-extent escape in `call_sw` (`E_SW_WRITABLE_EXTENT_ESCAPE`)
    {
      const escapeSsa = [
        '@pre readable_const 0 64',
        'fn nc6_readonly_escape(buf.u8 %slot, %val: i64) -> i64 {',
        '  %c0 = const 0',
        '  %c1 = const 1',
        `  %r = call_sw @kv_slot_commit#${LAYER1_HASH}(%slot, %c1, %val, %c0)`,
        '  ret %r',
        '}',
        '',
      ].join('\n');
      const escapePath = path.join(tmpDir, 'nc6_writable_extent_escape.nssa');
      fs.writeFileSync(escapePath, escapeSsa);

      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        escapePath,
        '--elf',
        l2Elf,
        '--witness',
        l2Wit,
        '--callee-store',
        calleeStoreDir,
        '--expected-callee-store-blake3',
        pin2,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
      ]);
      assert.notEqual(r.status, 0, 'NC-6 writable-extent escape in call_sw MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'NC-6');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_SW_WRITABLE_EXTENT_ESCAPE');
      negControls.push({
        id: 'nc6_writable_extent_escape_in_call_sw',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // NC-7: Forged witness `frame_bytes` / stack bound (`E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH`)
    {
      const w = JSON.parse(fs.readFileSync(l2Wit, 'utf8'));
      w.static_stack_bound_bytes = 8;
      w.frame_bytes = 0;
      const forgedWit = path.join(tmpDir, 'nc7_forged_stack_bound.witness.json');
      fs.writeFileSync(forgedWit, JSON.stringify(w, null, 2));

      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        LAYER2_NSSA_PATH,
        '--elf',
        l2Elf,
        '--witness',
        forgedWit,
        '--callee-store',
        calleeStoreDir,
        '--expected-callee-store-blake3',
        pin2,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
      ]);
      assert.notEqual(r.status, 0, 'NC-7 forged witness stack bound MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'NC-7');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH');
      negControls.push({
        id: 'nc7_forged_witness_stack_bound',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // NC-8: Warm unpinned `--olean-dir` on `--register-store` (`E_PCC_REGISTER_UNPINNED_BASE_CACHE`)
    {
      const nc8StoreDir = path.join(tmpDir, 'nc8-unpinned-register-store');
      fs.mkdirSync(nc8StoreDir, { recursive: true });
      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        LAYER1_NSSA_PATH,
        '--elf',
        l1Elf,
        '--witness',
        l1Wit,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
        '--register-store',
        nc8StoreDir,
        '--expected-dest-store-blake3',
        'absent',
        '--independent-kernel',
      ]);
      assert.notEqual(r.status, 0, 'NC-8 warm unpinned --olean-dir on --register-store MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'NC-8');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_REGISTER_UNPINNED_BASE_CACHE');
      negControls.push({
        id: 'nc8_register_store_unpinned_base_cache',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // NC-9: Wrong `--expected-callee-store-blake3` pin (`E_PCC_CALLEE_STORE_PIN_MISMATCH`)
    {
      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        LAYER2_NSSA_PATH,
        '--elf',
        l2Elf,
        '--witness',
        l2Wit,
        '--callee-store',
        calleeStoreDir,
        '--expected-callee-store-blake3',
        '0'.repeat(64),
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
      ]);
      assert.notEqual(r.status, 0, 'NC-9 mismatched --expected-callee-store-blake3 MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'NC-9');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_CALLEE_STORE_PIN_MISMATCH');
      negControls.push({
        id: 'nc9_wrong_expected_callee_store_blake3',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // NC-10 (R10 P1-1): Registering into a nonempty destination WITHOUT `--expected-dest-store-blake3`
    // MUST fail closed with `E_PCC_DEST_STORE_PIN_REQUIRED`!
    {
      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        LAYER1_NSSA_PATH,
        '--elf',
        l1Elf,
        '--witness',
        l1Wit,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
        '--register-store',
        calleeStoreDir,
        '--independent-kernel',
      ]);
      assert.notEqual(r.status, 0, 'NC-10 nonempty --register-store without destination pin MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'NC-10');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_DEST_STORE_PIN_REQUIRED');
      negControls.push({
        id: 'nc10_nonempty_dest_register_store_without_pin',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // NC-11 (R10 P1-3): Unpinned `--callee-store` (omitting `--expected-callee-store-blake3` and
    // `--allow-unpinned-callee-store`) MUST fail closed BEFORE Lean elaboration with
    // `E_PCC_CALLEE_STORE_PIN_REQUIRED`!
    {
      const r = runCmd(NOBLE_PCC_BIN, [
        'verify-store-world-pcc',
        '--ssa',
        LAYER3_NSSA_PATH,
        '--elf',
        l3Elf,
        '--witness',
        l3Wit,
        '--callee-store',
        calleeStoreDir,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshBaseOleanDir,
      ]);
      assert.notEqual(r.status, 0, 'NC-11 unpinned --callee-store MUST be rejected pre-elaboration');
      const j = parseJsonStrict(r.stdout, 'NC-11');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_CALLEE_STORE_PIN_REQUIRED');
      negControls.push({
        id: 'nc11_unpinned_callee_store_pre_elaboration',
        rejected: true,
        error_code: j.error_code,
      });
    }

    assert.equal(negControls.length, 11, 'Expected exactly 11 fail-closed negative controls');
    console.log(
      `  All ${negControls.length} negative controls rejected with exact expected error codes:`,
      negControls.map((c) => `${c.id}=${c.error_code}`).join(', ')
    );

    // =========================================================================
    // [Stage 6] Final Hygiene Check & Receipt Emission
    // =========================================================================
    console.log('[Stage 6/6] Verifying 0 .olean files in proofs/ and writing canonical receipt...');
    assertZeroOleansInProofs();
    const endNobleLowerSha256 = sha256File(NOBLE_LOWER_BIN);
    const endNoblePccSha256 = sha256File(NOBLE_PCC_BIN);
    assert.equal(
      endNobleLowerSha256,
      startupNobleLowerSha256,
      'noble-lower binary changed during harness execution'
    );
    assert.equal(
      endNoblePccSha256,
      startupNoblePccSha256,
      'noble-pcc binary changed during harness execution'
    );

    const receipt = {
      milestone: 'NSSA-2C',
      title: `Mutable StoreWorld Certified Store Chaining (Depth-3 Dual-Kernel PCC, AMD Zen 5 PROT_NONE + 2 KiB Poisoned-Stack Silicon Fuzzing & ${negControls.length} Cause-Specific Fail-Closed Negative Controls)`,
      timestamp_utc: new Date().toISOString(),
      git_commit: gitInfo.git_commit,
      git_dirty: gitInfo.git_dirty,
      host: os.hostname(),
      cpu_model: getCpuModel(),
      noble_lower_sha256: startupNobleLowerSha256,
      noble_pcc_sha256: startupNoblePccSha256,
      semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
      store_index_blake3_after_layer1: pin1,
      store_index_blake3_after_layer2: pin2,
      store_index_blake3: pin2,
      trust_model: EXPECTED_TRUST_MODEL,
      olean_files_in_proofs_dir: 0,
      layer1_callee: {
        ...summarizePccLayer(l1Pcc, 'kernels/nssa2/kv_slot_commit.nssa'),
        registered_merkle_ssa_blake3: regRec1.ssa_blake3,
        registered_raw_text_blake3: regRec1.raw_text_blake3,
        registered_lean_module: regRec1.origin.lean_module,
        registered_olean_blake3: regRec1.origin.olean_blake3,
      },
      layer2_caller: {
        ...summarizePccLayer(l2Pcc, 'kernels/nssa2/kv_batch_apply.nssa'),
        registered_merkle_ssa_blake3: regRec2.ssa_blake3,
        registered_raw_text_blake3: regRec2.raw_text_blake3,
        registered_lean_module: regRec2.origin.lean_module,
        registered_olean_blake3: regRec2.origin.olean_blake3,
      },
      layer3_outer_caller: summarizePccLayer(l3Pcc, 'kernels/nssa2/kv_batch_outer.nssa'),
      zen5_prot_none_silicon_fuzz: silicon,
      negative_controls: negControls,
      verdict: 'PASS',
    };

    fs.mkdirSync(RECEIPTS_DIR, { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
    console.log('\n=== NSSA-2C DEPTH-3 MUTABLE STOREWORLD CHAIN HARNESS PASS ===');
    console.log('Receipt written to:', RECEIPT_PATH);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
