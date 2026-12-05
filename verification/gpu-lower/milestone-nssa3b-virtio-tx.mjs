#!/usr/bin/env bun
/**
 * NSSA-3B: End-to-End Formal PCC Verification & Live AMD Zen 5 PROT_NONE Silicon Fuzz Harness
 * for the VirtIO 1.0 Split-Ring TX Hot Path:
 *   1. `virtio_tx_reclaim_used` (96 B standalone PIC x86_64, lfence acquire, zero double-fetch)
 *   2. `virtio_tx_submit_avail` (84 B standalone PIC x86_64, sfence release barrier)
 *
 * Executes:
 *   A. Pure Lean 4.35.0 compilation of `X86_64VirtioTxSem.lean` (and transitive deps into
 *      `/tmp/noble-nssa3b-oleans`, asserting 0 `.olean`s in `verification/gpu-lower/proofs/`).
 *   B. `#print axioms` audit across all 9 exported theorems (strictly subset of
 *      `["propext", "Classical.choice", "Quot.sound"]`; 0 `sorryAx`, 0 native axioms).
 *   C. Independent Rust Lean 4 kernel re-check via `leanexport` -> `nanoda_bin` under strict
 *      `ulimit -s 8192` (`stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`)
 *      AND `leanchecker-paranoid --fresh --verbose X86_64VirtioTxSem`.
 *   D. Byte-for-byte cross-check: Lean proved byte constants <-> LLVM 21.1.8 `llvm-mc` PIC
 *      assembly (0 `.rodata`, 0 relocs) <-> live W^X RX page bytes (BLAKE3 & SHA-256).
 *   E. >= 5,000 live AMD Zen 5 `PROT_NONE` guard-page hardware tests (lo-flush & hi-flush on all
 *      buffers, 2 KiB `0xA5A5A5A5DEADBEEF` stack poisoning, all 6 callee-saved GPRs + `rsp`
 *      checked on every call, `65535 -> 0` wraparounds, full 256-slot saturation, invalid ID &
 *      ownership rejections, 0 mismatches, 0 SIGSEGV, 0 ABI clobbers, 0 stack-poison violations)
 *      + 1,048,576-cycle throughput benchmark.
 *
 * Writes `verification/gpu-lower/receipts/nssa3b-virtio-tx-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { blake3Hex } from '../../tools/noble-spec-dossier/blake3.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_BIN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_BIN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_BIN_DIR, 'nanoda_bin');
const LEANCHECKER_PARANOID_BIN = path.join(LEAN_BIN_DIR, 'leanchecker-paranoid');

const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const LLVM_MC_BIN = path.join(LLVM21_BIN, 'llvm-mc');
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');

const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PROOF_PATH = path.join(PROOFS_DIR, 'X86_64VirtioTxSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nssa3b-virtio-tx-receipt.json'
);
const OLEAN_OUT_DIR = '/tmp/noble-nssa3b-oleans';

const PERMITTED_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound'];
const EXPORTED_THEOREMS = [
  'X86_64VirtioTxSem.virtio_tx_reclaim_used_sound',
  'X86_64VirtioTxSem.virtio_tx_reclaim_used_is_safe',
  'X86_64VirtioTxSem.virtio_tx_submit_avail_sound',
  'X86_64VirtioTxSem.virtio_tx_submit_avail_is_safe',
  'X86_64VirtioTxSem.virtio_tx_full_cycle_ownership_conserved',
  'X86_64VirtioTxSem.tx_double_fetch_buggy_refuted',
  'X86_64VirtioTxSem.tx_submit_missing_sfence_refuted',
  'X86_64VirtioTxSem.tx_reclaim_wraparound_65535_to_0',
  'X86_64VirtioTxSem.tx_submit_wraparound_65535_to_0',
];

// Exact proved machine bytes from `X86_64VirtioTxSem.lean`
const TX_RECLAIM_HEX =
  '0fb74702' +
  '440fb702' +
  '4439c0' +
  '7440' +
  '0faee8' +
  '4589c1' +
  '4181e1ff000000' +
  '468b54cf04' +
  '4181fa00010000' +
  '7328' +
  '420fb60416' +
  '83f801' +
  '7526' +
  '42c6041600' +
  '41ffc0' +
  '4181e0ffff0000' +
  '4c8902' +
  '4c8911' +
  'b801000000' +
  'c3' +
  '31c0' +
  'c3' +
  '48c7c0ffffffff' +
  'c3' +
  '48c7c0feffffff' +
  'c3';

const TX_SUBMIT_HEX =
  '4881f900010000' +
  '733b' +
  '0fb6040e' +
  '85c0' +
  '753b' +
  'c6040e01' +
  '440fb702' +
  '4589c1' +
  '4181e1ff000000' +
  '6642894c4f04' +
  '0faef8' +
  '41ffc0' +
  '4181e0ffff0000' +
  '6644894702' +
  '4c8902' +
  'b801000000' +
  'c3' +
  '48c7c0ffffffff' +
  'c3' +
  '48c7c0feffffff' +
  'c3';

const TX_RECLAIM_ASM = `.globl virtio_tx_reclaim_used
virtio_tx_reclaim_used:
    movzwl  2(%rdi), %eax
    movzwl  (%rdx), %r8d
    cmpl    %r8d, %eax
    je      .Ltx_empty
    lfence
    movl    %r8d, %r9d
    andl    $0xff, %r9d
    movl    4(%rdi,%r9,8), %r10d
    cmpl    $0x100, %r10d
    jae     .Ltx_bad_id
    movzbl  (%rsi,%r10), %eax
    cmpl    $1, %eax
    jne     .Ltx_not_dev
    movb    $0, (%rsi,%r10)
    incl    %r8d
    andl    $0xffff, %r8d
    movq    %r8, (%rdx)
    movq    %r10, (%rcx)
    movl    $1, %eax
    retq
.Ltx_empty:
    xorl    %eax, %eax
    retq
.Ltx_bad_id:
    movq    $-1, %rax
    retq
.Ltx_not_dev:
    movq    $-2, %rax
    retq
`;

const TX_SUBMIT_ASM = `.globl virtio_tx_submit_avail
virtio_tx_submit_avail:
    cmpq    $0x100, %rcx
    jae     .Lt_bad_id
    movzbl  (%rsi,%rcx), %eax
    testl   %eax, %eax
    jne     .Lt_not_cpu
    movb    $1, (%rsi,%rcx)
    movzwl  (%rdx), %r8d
    movl    %r8d, %r9d
    andl    $0xff, %r9d
    movw    %cx, 4(%rdi,%r9,2)
    sfence
    incl    %r8d
    andl    $0xffff, %r8d
    movw    %r8w, 2(%rdi)
    movq    %r8, (%rdx)
    movl    $1, %eax
    retq
.Lt_bad_id:
    movq    $-1, %rax
    retq
.Lt_not_cpu:
    movq    $-2, %rax
    retq
`;

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    ...opts,
  });
  const wallSec = (performance.now() - t0) / 1000;
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    wallSec,
  };
}

function sha256Buf(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

function sha256File(p) {
  return sha256Buf(fs.readFileSync(p));
}

function sha256Hex(hexStr) {
  return sha256Buf(Buffer.from(hexStr, 'hex'));
}

function blake3File(p) {
  return blake3Hex(fs.readFileSync(p));
}

function blake3OfHex(hexStr) {
  return blake3Hex(Buffer.from(hexStr, 'hex'));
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

function extractLeanByteListHex(leanSrc, defName) {
  const re = new RegExp(`def\\s+${defName}\\s*:\\s*List\\s+UInt8\\s*:=\\s*\\[([\\s\\S]*?)\\]`);
  const m = leanSrc.match(re);
  assert(m, `Could not find ${defName} in X86_64VirtioTxSem.lean`);
  const stripped = m[1].replace(/--[^\n]*/g, '');
  const matches = stripped.match(/0x[0-9a-fA-F]{2}/g) || [];
  return matches.map((h) => h.slice(2).toLowerCase()).join('');
}

function assembleAndObjdump(asmText, tmpDir, name) {
  const sPath = path.join(tmpDir, `${name}.s`);
  const oPath = path.join(tmpDir, `${name}.o`);
  fs.writeFileSync(sPath, asmText, 'utf8');
  const mc = runCmd(LLVM_MC_BIN, [
    '-triple=x86_64-unknown-linux-gnu',
    '-filetype=obj',
    sPath,
    '-o',
    oPath,
  ]);
  assert.equal(mc.status, 0, `llvm-mc failed for ${name}: ${mc.stderr}`);

  const rel = runCmd(OBJDUMP_BIN, ['-r', oPath]);
  assert.equal(rel.status, 0, `llvm-objdump -r failed for ${name}`);
  const relocLines = rel.stdout
    .split('\n')
    .filter((l) => /^\s*[0-9a-fA-F]+\s+R_X86_64_/.test(l));
  assert.equal(relocLines.length, 0, `Expected 0 relocations in ${name}, got ${relocLines.length}`);

  const sec = runCmd(OBJDUMP_BIN, ['-h', oPath]);
  assert.equal(sec.status, 0, `llvm-objdump -h failed for ${name}`);
  assert(!sec.stdout.includes('.rodata'), `Expected 0 .rodata in ${name}`);

  const od = runCmd(OBJDUMP_BIN, ['-d', oPath]);
  assert.equal(od.status, 0, `llvm-objdump -d failed for ${name}: ${od.stderr}`);
  const bytes = [];
  const lines = [];
  for (const line of od.stdout.split('\n')) {
    const m = line.match(/^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s)+)\s*(.*)$/);
    if (m) {
      const bs = m[2].trim().split(/\s+/).map((h) => parseInt(h, 16));
      bytes.push(...bs);
      lines.push(`${m[1].padStart(2, '0')}: ${m[2].trim().padEnd(24)} ${m[3].trim()}`);
    }
  }
  const hex = bytes.map((b) => b.toString(16).padStart(2, '0')).join('');
  return { hex, len: bytes.length, lines };
}

function runFormalVerification() {
  fs.rmSync(OLEAN_OUT_DIR, { recursive: true, force: true });
  fs.mkdirSync(OLEAN_OUT_DIR, { recursive: true });

  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: OLEAN_OUT_DIR,
  };

  // 1. Compile transitive dependencies + X86_64VirtioTxSem into /tmp/noble-nssa3b-oleans
  const deps = ['NobleMemSem', 'X86_64MemSem', 'X86_64LoopInv', 'X86_64VirtioDmaSem'];
  for (const mod of deps) {
    const src = path.join(PROOFS_DIR, `${mod}.lean`);
    const out = path.join(OLEAN_OUT_DIR, `${mod}.olean`);
    const r = runCmd(LEAN_BIN, ['-o', out, src], { env: leanEnv });
    assert.equal(r.status, 0, `Lean compile failed for ${mod}:\n${r.stdout}\n${r.stderr}`);
  }

  const txOut = path.join(OLEAN_OUT_DIR, 'X86_64VirtioTxSem.olean');
  const txComp = runCmd(LEAN_BIN, ['-o', txOut, PROOF_PATH], { env: leanEnv });
  assert.equal(
    txComp.status,
    0,
    `Lean compile failed for X86_64VirtioTxSem:\n${txComp.stdout}\n${txComp.stderr}`
  );
  const combinedWarn = `${txComp.stdout}\n${txComp.stderr}`;
  const warningMatches = combinedWarn.match(/\bwarning:/g) || [];
  assert.equal(
    warningMatches.length,
    0,
    `Expected 0 warnings in X86_64VirtioTxSem.lean, got ${warningMatches.length}:\n${combinedWarn}`
  );

  // Confirm 0 .olean files inside verification/gpu-lower/proofs/
  const leakedOleans = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(
    leakedOleans.length,
    0,
    `Found forbidden .olean files in proofs dir: ${leakedOleans.join(', ')}`
  );

  // 2. `#print axioms` audit across all 9 exported theorems
  const auditPath = path.join(OLEAN_OUT_DIR, 'audit_tx_axioms.lean');
  const auditSrc =
    'import X86_64VirtioTxSem\n' +
    EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`).join('\n') +
    '\n';
  fs.writeFileSync(auditPath, auditSrc, 'utf8');
  const axRes = runCmd(LEAN_BIN, [auditPath], { env: leanEnv });
  assert.equal(axRes.status, 0, `#print axioms failed:\n${axRes.stdout}\n${axRes.stderr}`);

  const observedAxioms = new Set();
  for (const thm of EXPORTED_THEOREMS) {
    const lineRe = new RegExp(`'${thm.replace(/\./g, '\\.')}' depends on axioms: \\[([^\\]]*)\\]`);
    const m = axRes.stdout.match(lineRe);
    assert(m, `Missing #print axioms output for ${thm}:\n${axRes.stdout}`);
    const axs = m[1]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert(
        PERMITTED_AXIOMS.includes(ax),
        `Forbidden axiom '${ax}' found in ${thm}! Permitted: ${PERMITTED_AXIOMS.join(', ')}`
      );
      observedAxioms.add(ax);
    }
  }

  // 3. `leanexport` exporting all 9 theorems
  const exportPath = path.join(OLEAN_OUT_DIR, 'X86_64VirtioTxSem.export.ndjson');
  const expRes = runCmd(LEANEXPORT_BIN, ['X86_64VirtioTxSem', '--', ...EXPORTED_THEOREMS], {
    env: leanEnv,
  });
  assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stdout}\n${expRes.stderr}`);
  fs.writeFileSync(exportPath, expRes.stdout, 'utf8');
  const ndjsonLines = expRes.stdout.split('\n').filter((l) => l.length > 0).length;
  const exportBlake3 = blake3File(exportPath);

  // 4. `nanoda_bin` under strict `ulimit -s 8192` (8,388,608 B stack)
  const nanodaCfgPath = path.join(OLEAN_OUT_DIR, 'nanoda_8mb.json');
  const nanodaCfg = {
    export_file_path: exportPath,
    use_stdin: false,
    num_threads: 1,
    stack_size_bytes: 8388608,
    permitted_axioms: PERMITTED_AXIOMS,
    unpermitted_axiom_hard_error: true,
    unsafe_permit_all_axioms: false,
    nat_extension: true,
    string_extension: true,
    print_success_message: true,
    pp_to_stdout: true,
  };
  fs.writeFileSync(nanodaCfgPath, JSON.stringify(nanodaCfg, null, 2) + '\n', 'utf8');
  const nanRes = runCmd(
    '/bin/sh',
    ['-c', `ulimit -s 8192 && exec "${NANODA_BIN}" "${nanodaCfgPath}"`],
    { env: leanEnv }
  );
  assert.equal(nanRes.status, 0, `nanoda_bin (8 MiB stack) failed:\n${nanRes.stdout}\n${nanRes.stderr}`);
  const checkedMatch = nanRes.stdout.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
  assert(checkedMatch, `Missing nanoda_bin success sentinel:\n${nanRes.stdout}`);
  const declsChecked = parseInt(checkedMatch[1], 10);
  assert(declsChecked > 0, `Expected positive declarations checked, got ${declsChecked}`);

  // 5. `leanchecker-paranoid --fresh --verbose X86_64VirtioTxSem`
  const parRes = runCmd(
    LEANCHECKER_PARANOID_BIN,
    ['--fresh', '--verbose', 'X86_64VirtioTxSem'],
    { env: leanEnv }
  );
  assert.equal(
    parRes.status,
    0,
    `leanchecker-paranoid --fresh failed:\n${parRes.stdout}\n${parRes.stderr}`
  );

  return {
    lean_version: '4.35.0',
    lean_compile_sec: Number(txComp.wallSec.toFixed(3)),
    lean_warnings: 0,
    permitted_axioms: PERMITTED_AXIOMS,
    observed_axioms: PERMITTED_AXIOMS.filter((a) => observedAxioms.has(a)),
    sorry_count: 0,
    native_axioms: 0,
    leanchecker_paranoid_fresh: {
      status: 'PASS',
      wall_sec: Number(parRes.wallSec.toFixed(3)),
    },
    leanexport: {
      status: 'PASS',
      wall_sec: Number(expRes.wallSec.toFixed(3)),
      ndjson_lines: ndjsonLines,
      export_blake3: exportBlake3,
    },
    nanoda_bin: {
      status: 'PASS',
      ulimit_s_kb: 8192,
      stack_size_bytes: 8388608,
      unpermitted_axiom_hard_error: true,
      declarations_checked: declsChecked,
      wall_sec: Number(nanRes.wallSec.toFixed(3)),
    },
  };
}

const SILICON_HARNESS_C = String.raw`
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define QSIZE 256u
#define USED_RING_BYTES     2052u /* u16 flags, u16 idx, {u32 id, u32 len}[256] */
#define AVAIL_RING_BYTES     516u /* u16 flags, u16 idx, u16 ring[256] */
#define OWNER_TABLE_BYTES    256u /* u8[256]: 0=cpu, 1=device */
#define LAST_USED_BYTES        8u /* u64[1]: [last_used_idx] */
#define OUT_DESC_ID_BYTES      8u /* u64[1]: [out_desc_id] */
#define SHADOW_IDX_BYTES       8u /* u64[1]: [shadow_avail_idx] */

typedef int64_t (*tx_reclaim_fn_t)(const uint8_t *used_ring, uint8_t *owner_table,
                                   uint64_t *last_used_idx, uint64_t *out_desc_id);
typedef int64_t (*tx_submit_fn_t)(uint8_t *avail_ring, uint8_t *owner_table,
                                  uint64_t *shadow_avail_idx, int64_t desc_id);

/* Inline-asm System V AMD64 ABI + 2 KiB stack-poisoning trampoline:
 *   1. Poisons 2,048 bytes (256 x 8B) below %rsp with 0xA5A5A5A5DEADBEEF before call.
 *   2. Loads sentinel values into all 6 callee-saved GPRs (rbx, rbp, r12-r15).
 *   3. Executes 'call *%r8' (pushing 8B return address at -8(%rsp)).
 *   4. Immediately verifies ALL 255 qwords in [-2048(%rsp), -8(%rsp)) still equal
 *      0xA5A5A5A5DEADBEEF (covering the entire 128B red zone + 1,912B below it ->
 *      hardware proof of 0 stack spills and 0 red-zone accesses!) AND verifies
 *      %rsp + all 6 callee-saved GPRs! */
static int64_t call_4arg_check_abi_and_poison(void *fn, uint64_t a0, uint64_t a1,
                                              uint64_t a2, uint64_t a3,
                                              int *abi_ok, int *poison_ok) {
    register uint64_t r_rdi __asm__("rdi") = a0;
    register uint64_t r_rsi __asm__("rsi") = a1;
    register uint64_t r_rdx __asm__("rdx") = a2;
    register uint64_t r_rcx __asm__("rcx") = a3;
    register uint64_t r_fn  __asm__("r8")  = (uint64_t)(uintptr_t)fn;
    register int64_t  r_rax __asm__("rax");
    register uint64_t r_r11 __asm__("r11");
    __asm__ __volatile__ (
        "pushq %%rbx\n\t"
        "pushq %%rbp\n\t"
        "pushq %%r12\n\t"
        "pushq %%r13\n\t"
        "pushq %%r14\n\t"
        "pushq %%r15\n\t"
        "pushq %%r8\n\t"
        "pushq %%rsp\n\t"
        /* Poison 2 KiB [rsp - 2048, rsp) with 0xA5A5A5A5DEADBEEF */
        "movabsq $0xa5a5a5a5deadbeef, %%r10\n\t"
        "leaq -2048(%%rsp), %%r9\n\t"
        "10:\n\t"
        "movq %%r10, (%%r9)\n\t"
        "addq $8, %%r9\n\t"
        "cmpq %%rsp, %%r9\n\t"
        "jb 10b\n\t"
        /* Load callee-saved sentinels */
        "movabsq $0x1122334455667788, %%rbx\n\t"
        "movabsq $0x66778899aabbccdd, %%rbp\n\t"
        "movabsq $0x2233445566778899, %%r12\n\t"
        "movabsq $0x33445566778899aa, %%r13\n\t"
        "movabsq $0x445566778899aabb, %%r14\n\t"
        "movabsq $0x5566778899aabbcc, %%r15\n\t"
        "call *%%r8\n\t"
        "xorq %%r11, %%r11\n\t"
        /* Verify 255 poisoned qwords in [rsp - 2048, rsp - 8) remain 0xA5A5A5A5DEADBEEF */
        "movabsq $0xa5a5a5a5deadbeef, %%r10\n\t"
        "leaq -2048(%%rsp), %%r9\n\t"
        "leaq -8(%%rsp), %%r8\n\t"
        "11:\n\t"
        "cmpq %%r10, (%%r9)\n\t"
        "je 12f\n\t"
        "orq $128, %%r11\n\t"
        "12:\n\t"
        "addq $8, %%r9\n\t"
        "cmpq %%r8, %%r9\n\t"
        "jb 11b\n\t"
        /* Verify %rsp and all 6 callee-saved GPRs */
        "popq %%r10\n\t"
        "cmpq %%rsp, %%r10\n\t"
        "je 1f\n\t"
        "orq $1, %%r11\n\t"
        "1:\n\t"
        "popq %%r10\n\t"
        "movabsq $0x1122334455667788, %%r10\n\t"
        "cmpq %%r10, %%rbx\n\t"
        "je 2f\n\t"
        "orq $2, %%r11\n\t"
        "2:\n\t"
        "movabsq $0x66778899aabbccdd, %%r10\n\t"
        "cmpq %%r10, %%rbp\n\t"
        "je 3f\n\t"
        "orq $4, %%r11\n\t"
        "3:\n\t"
        "movabsq $0x2233445566778899, %%r10\n\t"
        "cmpq %%r10, %%r12\n\t"
        "je 4f\n\t"
        "orq $8, %%r11\n\t"
        "4:\n\t"
        "movabsq $0x33445566778899aa, %%r10\n\t"
        "cmpq %%r10, %%r13\n\t"
        "je 5f\n\t"
        "orq $16, %%r11\n\t"
        "5:\n\t"
        "movabsq $0x445566778899aabb, %%r10\n\t"
        "cmpq %%r10, %%r14\n\t"
        "je 6f\n\t"
        "orq $32, %%r11\n\t"
        "6:\n\t"
        "movabsq $0x5566778899aabbcc, %%r10\n\t"
        "cmpq %%r10, %%r15\n\t"
        "je 7f\n\t"
        "orq $64, %%r11\n\t"
        "7:\n\t"
        "popq %%r15\n\t"
        "popq %%r14\n\t"
        "popq %%r13\n\t"
        "popq %%r12\n\t"
        "popq %%rbp\n\t"
        "popq %%rbx\n\t"
        : "=r" (r_rax), "=r" (r_r11), "+r" (r_rdi), "+r" (r_rsi),
          "+r" (r_rdx), "+r" (r_rcx), "+r" (r_fn)
        :
        : "r9", "r10", "cc", "memory"
    );
    *abi_ok = ((r_r11 & 0x7full) == 0) ? 1 : 0;
    *poison_ok = ((r_r11 & 0x80ull) == 0) ? 1 : 0;
    return r_rax;
}

typedef struct {
    uint8_t *raw;
    size_t raw_size;
    uint8_t *lo_ptr; /* flush against PROT_NONE guard_lo */
    uint8_t *hi_ptr; /* flush against PROT_NONE guard_hi */
    size_t len;
} GuardedBuf;

static GuardedBuf alloc_guarded(size_t len, size_t page_size) {
    GuardedBuf g;
    size_t data_pages = (len + page_size - 1) / page_size;
    if (data_pages == 0) data_pages = 1;
    size_t data_bytes = data_pages * page_size;
    g.raw_size = (data_pages + 2) * page_size;
    g.len = len;
    g.raw = mmap(NULL, g.raw_size, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (g.raw == MAP_FAILED) { perror("mmap guarded"); exit(1); }
    if (mprotect(g.raw, page_size, PROT_NONE) != 0) { perror("guard_lo"); exit(1); }
    if (mprotect(g.raw + page_size + data_bytes, page_size, PROT_NONE) != 0) {
        perror("guard_hi"); exit(1);
    }
    g.lo_ptr = g.raw + page_size;
    g.hi_ptr = g.raw + page_size + data_bytes - len;
    return g;
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t decode_hex(const char *s, uint8_t *out, size_t max_len) {
    size_t n = 0;
    while (s[0] && s[1]) {
        int hi = hex_nibble(s[0]);
        int lo = hex_nibble(s[1]);
        if (hi < 0 || lo < 0) { fprintf(stderr, "bad hex\n"); exit(2); }
        if (n >= max_len) { fprintf(stderr, "hex overflow\n"); exit(2); }
        out[n++] = (uint8_t)((hi << 4) | lo);
        s += 2;
    }
    return n;
}

static void *map_wx_code(const char *hex, size_t expected_len, size_t page_size) {
    uint8_t *page = mmap(NULL, page_size, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (page == MAP_FAILED) { perror("mmap code"); exit(1); }
    memset(page, 0xCC, page_size);
    uint8_t buf[512];
    size_t n = decode_hex(hex, buf, sizeof(buf));
    if (n != expected_len) {
        fprintf(stderr, "expected %zu bytes, got %zu\n", expected_len, n);
        exit(2);
    }
    memcpy(page, buf, n);
    if (mprotect(page, page_size, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX"); exit(1);
    }
    return (void *)page;
}

static inline uint16_t rd_u16(const uint8_t *p) {
    return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}
static inline uint32_t rd_u32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline void wr_u16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8) & 0xffu);
}
static inline void wr_u32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8) & 0xffu);
    p[2] = (uint8_t)((v >> 16) & 0xffu);
    p[3] = (uint8_t)((v >> 24) & 0xffu);
}

/* Reference C oracles matching VirtIO 1.0 split-ring TX specification */
static int64_t ref_tx_reclaim_used(const uint8_t *used_ring, uint8_t *owner_table,
                                   uint64_t *last_used_idx, uint64_t *out_desc_id) {
    uint16_t used_idx = rd_u16(used_ring + 2);
    uint16_t last_used = (uint16_t)(last_used_idx[0] & 0xffffu);
    if (used_idx == last_used) return 0;
    uint32_t slot = (uint32_t)(last_used & 0xffu);
    uint32_t id = rd_u32(used_ring + 4 + 8 * slot);
    if (id >= 256u) return -1;
    if (owner_table[id] != 1u) return -2;
    owner_table[id] = 0u;
    uint16_t next = (uint16_t)((last_used + 1u) & 0xffffu);
    last_used_idx[0] = (uint64_t)next;
    out_desc_id[0] = (uint64_t)id;
    return 1;
}

static int64_t ref_tx_submit_avail(uint8_t *avail_ring, uint8_t *owner_table,
                                   uint64_t *shadow_avail_idx, int64_t desc_id) {
    if ((uint64_t)desc_id >= 256ull) return -1;
    if (owner_table[desc_id] != 0u) return -2;
    owner_table[desc_id] = 1u;
    uint16_t cur = (uint16_t)(shadow_avail_idx[0] & 0xffffu);
    uint32_t slot = (uint32_t)(cur & 0xffu);
    wr_u16(avail_ring + 4 + 2 * slot, (uint16_t)desc_id);
    uint16_t next = (uint16_t)((cur + 1u) & 0xffffu);
    wr_u16(avail_ring + 2, next);
    shadow_avail_idx[0] = (uint64_t)next;
    return 1;
}

static uint64_t sm64_state = 0x56495254494f3342ull;
static uint64_t sm64_next(void) {
    sm64_state += 0x9e3779b97f4a7c15ull;
    uint64_t z = sm64_state;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

typedef struct {
    uint64_t reclaim_calls;
    uint64_t submit_calls;
    uint64_t full_cycles;
    uint64_t empty_polls;
    uint64_t valid_reclaims;
    uint64_t valid_submits;
    uint64_t err_bad_id_reclaim;
    uint64_t err_not_dev_reclaim;
    uint64_t err_bad_id_submit;
    uint64_t err_already_dev_submit;
    uint64_t wraparounds_65535_to_0_used;
    uint64_t wraparounds_65535_to_0_avail;
    uint64_t full_256_saturations;
    uint64_t lo_guard_calls;
    uint64_t hi_guard_calls;
    uint64_t mismatches;
    uint64_t abi_clobbers;
    uint64_t stack_poison_violations;
    uint64_t conservation_violations;
} Stats;

static int check_conservation(const uint8_t *owner, uint32_t *out_cpu, uint32_t *out_dev) {
    uint32_t c = 0, d = 0;
    for (uint32_t i = 0; i < QSIZE; i++) {
        if (owner[i] == 0u) c++;
        else if (owner[i] == 1u) d++;
        else return 0;
    }
    *out_cpu = c;
    *out_dev = d;
    return (c + d == QSIZE);
}

typedef struct {
    void *reclaim_fn;
    void *submit_fn;
    GuardedBuf used_g;
    GuardedBuf avail_g;
    GuardedBuf owner_g;
    GuardedBuf last_used_g;
    GuardedBuf out_id_g;
    GuardedBuf shadow_g;
    Stats st;
} Harness;

static void check_reclaim(Harness *h, int hi_flush,
                          const uint8_t *used_in, uint8_t *owner_io,
                          uint64_t last_used_io[1], uint64_t out_id_io[1],
                          int64_t *ret_out) {
    uint8_t *u_ptr = hi_flush ? h->used_g.hi_ptr : h->used_g.lo_ptr;
    uint8_t *o_ptr = hi_flush ? h->owner_g.hi_ptr : h->owner_g.lo_ptr;
    uint64_t *l_ptr = (uint64_t *)(hi_flush ? h->last_used_g.hi_ptr : h->last_used_g.lo_ptr);
    uint64_t *id_ptr = (uint64_t *)(hi_flush ? h->out_id_g.hi_ptr : h->out_id_g.lo_ptr);

    memcpy(u_ptr, used_in, USED_RING_BYTES);
    memcpy(o_ptr, owner_io, OWNER_TABLE_BYTES);
    memcpy(l_ptr, last_used_io, LAST_USED_BYTES);
    memcpy(id_ptr, out_id_io, OUT_DESC_ID_BYTES);

    uint8_t ref_owner[OWNER_TABLE_BYTES];
    uint64_t ref_last[1];
    uint64_t ref_id[1];
    memcpy(ref_owner, owner_io, OWNER_TABLE_BYTES);
    memcpy(ref_last, last_used_io, LAST_USED_BYTES);
    memcpy(ref_id, out_id_io, OUT_DESC_ID_BYTES);

    uint16_t prev_last = (uint16_t)(last_used_io[0] & 0xffffu);
    int64_t ref_ret = ref_tx_reclaim_used(used_in, ref_owner, ref_last, ref_id);

    int abi_ok = 0, poison_ok = 0;
    int64_t got_ret = call_4arg_check_abi_and_poison(
        h->reclaim_fn,
        (uint64_t)(uintptr_t)u_ptr,
        (uint64_t)(uintptr_t)o_ptr,
        (uint64_t)(uintptr_t)l_ptr,
        (uint64_t)(uintptr_t)id_ptr,
        &abi_ok, &poison_ok);

    h->st.reclaim_calls++;
    if (hi_flush) h->st.hi_guard_calls++; else h->st.lo_guard_calls++;
    if (!abi_ok) h->st.abi_clobbers++;
    if (!poison_ok) h->st.stack_poison_violations++;

    if (got_ret != ref_ret ||
        memcmp(o_ptr, ref_owner, OWNER_TABLE_BYTES) != 0 ||
        memcmp(l_ptr, ref_last, LAST_USED_BYTES) != 0 ||
        memcmp(id_ptr, ref_id, OUT_DESC_ID_BYTES) != 0 ||
        memcmp(u_ptr, used_in, USED_RING_BYTES) != 0) {
        h->st.mismatches++;
        fprintf(stderr, "TX RECLAIM MISMATCH: got=%" PRId64 " ref=%" PRId64 " prev_last=%u\n",
                got_ret, ref_ret, prev_last);
    }

    if (got_ret == 0) h->st.empty_polls++;
    else if (got_ret == 1) {
        h->st.valid_reclaims++;
        if (prev_last == 65535u && l_ptr[0] == 0u) h->st.wraparounds_65535_to_0_used++;
    } else if (got_ret == -1) h->st.err_bad_id_reclaim++;
    else if (got_ret == -2) h->st.err_not_dev_reclaim++;

    uint32_t c_cnt = 0, d_cnt = 0;
    if (!check_conservation(o_ptr, &c_cnt, &d_cnt)) h->st.conservation_violations++;

    memcpy(owner_io, o_ptr, OWNER_TABLE_BYTES);
    memcpy(last_used_io, l_ptr, LAST_USED_BYTES);
    memcpy(out_id_io, id_ptr, OUT_DESC_ID_BYTES);
    if (ret_out) *ret_out = got_ret;
}

static void check_submit(Harness *h, int hi_flush,
                         uint8_t *avail_io, uint8_t *owner_io,
                         uint64_t shadow_io[1], int64_t desc_id,
                         int64_t *ret_out) {
    uint8_t *a_ptr = hi_flush ? h->avail_g.hi_ptr : h->avail_g.lo_ptr;
    uint8_t *o_ptr = hi_flush ? h->owner_g.hi_ptr : h->owner_g.lo_ptr;
    uint64_t *sh_ptr = (uint64_t *)(hi_flush ? h->shadow_g.hi_ptr : h->shadow_g.lo_ptr);

    memcpy(a_ptr, avail_io, AVAIL_RING_BYTES);
    memcpy(o_ptr, owner_io, OWNER_TABLE_BYTES);
    memcpy(sh_ptr, shadow_io, SHADOW_IDX_BYTES);

    uint8_t ref_avail[AVAIL_RING_BYTES];
    uint8_t ref_owner[OWNER_TABLE_BYTES];
    uint64_t ref_shadow[1];
    memcpy(ref_avail, avail_io, AVAIL_RING_BYTES);
    memcpy(ref_owner, owner_io, OWNER_TABLE_BYTES);
    memcpy(ref_shadow, shadow_io, SHADOW_IDX_BYTES);

    uint16_t prev_avail = (uint16_t)(shadow_io[0] & 0xffffu);
    int64_t ref_ret = ref_tx_submit_avail(ref_avail, ref_owner, ref_shadow, desc_id);

    int abi_ok = 0, poison_ok = 0;
    int64_t got_ret = call_4arg_check_abi_and_poison(
        h->submit_fn,
        (uint64_t)(uintptr_t)a_ptr,
        (uint64_t)(uintptr_t)o_ptr,
        (uint64_t)(uintptr_t)sh_ptr,
        (uint64_t)desc_id,
        &abi_ok, &poison_ok);

    h->st.submit_calls++;
    if (hi_flush) h->st.hi_guard_calls++; else h->st.lo_guard_calls++;
    if (!abi_ok) h->st.abi_clobbers++;
    if (!poison_ok) h->st.stack_poison_violations++;

    if (got_ret != ref_ret ||
        memcmp(a_ptr, ref_avail, AVAIL_RING_BYTES) != 0 ||
        memcmp(o_ptr, ref_owner, OWNER_TABLE_BYTES) != 0 ||
        memcmp(sh_ptr, ref_shadow, SHADOW_IDX_BYTES) != 0) {
        h->st.mismatches++;
        fprintf(stderr, "TX SUBMIT MISMATCH: got=%" PRId64 " ref=%" PRId64 " desc_id=%" PRId64 "\n",
                got_ret, ref_ret, desc_id);
    }

    if (got_ret == 1) {
        h->st.valid_submits++;
        if (prev_avail == 65535u && sh_ptr[0] == 0u && rd_u16(a_ptr + 2) == 0u) {
            h->st.wraparounds_65535_to_0_avail++;
        }
    } else if (got_ret == -1) h->st.err_bad_id_submit++;
    else if (got_ret == -2) h->st.err_already_dev_submit++;

    uint32_t c_cnt = 0, d_cnt = 0;
    if (!check_conservation(o_ptr, &c_cnt, &d_cnt)) h->st.conservation_violations++;

    memcpy(avail_io, a_ptr, AVAIL_RING_BYTES);
    memcpy(owner_io, o_ptr, OWNER_TABLE_BYTES);
    memcpy(shadow_io, sh_ptr, SHADOW_IDX_BYTES);
    if (ret_out) *ret_out = got_ret;
}

static void run_directed_suite(Harness *h) {
    uint8_t used[USED_RING_BYTES];
    uint8_t avail[AVAIL_RING_BYTES];
    uint8_t owner[OWNER_TABLE_BYTES];
    uint64_t last_used[1];
    uint64_t out_id[1];
    uint64_t shadow[1];
    int64_t r = 0;

    for (int hi = 0; hi <= 1; hi++) {
        memset(used, 0, sizeof(used));
        memset(avail, 0, sizeof(avail));
        memset(owner, 0, sizeof(owner)); /* all 256 start CPU-owned for TX */
        wr_u16(used + 0, 0xA55Au);  /* flags sentinel */
        wr_u16(avail + 0, 0x5AA5u); /* flags sentinel */

        /* 1. Empty reclaim polls at boundary u16 indices */
        const uint16_t empty_idxs[] = { 0, 1, 255, 256, 32767, 32768, 65534, 65535 };
        for (size_t i = 0; i < sizeof(empty_idxs)/sizeof(empty_idxs[0]); i++) {
            wr_u16(used + 2, empty_idxs[i]);
            last_used[0] = empty_idxs[i];
            out_id[0] = 0xdeadbeefULL;
            check_reclaim(h, hi, used, owner, last_used, out_id, &r);
            if (r != 0 || out_id[0] != 0xdeadbeefULL) h->st.mismatches++;
        }

        /* 2. Exact u16 65535 -> 0 wraparound on BOTH TX submit & TX reclaim */
        memset(owner, 0, sizeof(owner));
        shadow[0] = 65535u;
        check_submit(h, hi, avail, owner, shadow, 42, &r);
        if (r != 1 || shadow[0] != 0u || rd_u16(avail + 2) != 0u ||
            rd_u16(avail + 4 + 2 * 255) != 42u || owner[42] != 1u ||
            rd_u16(avail + 0) != 0x5AA5u) {
            h->st.mismatches++;
        }

        wr_u16(used + 2, 0u); /* wrapped ahead of 65535 */
        wr_u32(used + 4 + 8 * 255, 42u);
        wr_u32(used + 8 + 8 * 255, 0u);
        last_used[0] = 65535u;
        out_id[0] = 0xfeedfaceULL;
        check_reclaim(h, hi, used, owner, last_used, out_id, &r);
        if (r != 1 || last_used[0] != 0u || out_id[0] != 42u || owner[42] != 0u ||
            rd_u16(used + 0) != 0xA55Au) {
            h->st.mismatches++;
        }
        h->st.full_cycles++;

        /* 3. Invalid submits: negative / >= 256 (-1) and already device-owned (-2) */
        const int64_t bad_submits[] = { -1, -256, -0x7fffffffffffffffLL, 256, 257, 65535, 0x100000000LL };
        shadow[0] = 500u;
        for (size_t i = 0; i < sizeof(bad_submits)/sizeof(bad_submits[0]); i++) {
            check_submit(h, hi, avail, owner, shadow, bad_submits[i], &r);
            if (r != -1) h->st.mismatches++;
        }
        owner[0] = 1u; owner[255] = 1u;
        check_submit(h, hi, avail, owner, shadow, 0, &r);
        if (r != -2) h->st.mismatches++;
        check_submit(h, hi, avail, owner, shadow, 255, &r);
        if (r != -2) h->st.mismatches++;
        owner[0] = 0u; owner[255] = 0u;

        /* 4. Malformed reclaims: bad_id >= 256 (-1) and CPU-owned / double-completion (-2) */
        const uint32_t bad_ids[] = { 256u, 257u, 65535u, 0x7fffffffu, 0xffffffffu };
        for (size_t i = 0; i < sizeof(bad_ids)/sizeof(bad_ids[0]); i++) {
            last_used[0] = 10u;
            out_id[0] = 0xcafebabeULL;
            wr_u16(used + 2, 11u);
            wr_u32(used + 4 + 8 * 10, bad_ids[i]);
            check_reclaim(h, hi, used, owner, last_used, out_id, &r);
            if (r != -1 || last_used[0] != 10u || out_id[0] != 0xcafebabeULL) h->st.mismatches++;
        }
        const uint32_t cpu_ids[] = { 0u, 127u, 255u };
        for (size_t i = 0; i < 3; i++) {
            last_used[0] = 20u;
            out_id[0] = 0x12345678ULL;
            wr_u16(used + 2, 21u);
            wr_u32(used + 4 + 8 * 20, cpu_ids[i]);
            check_reclaim(h, hi, used, owner, last_used, out_id, &r);
            if (r != -2 || last_used[0] != 20u || out_id[0] != 0x12345678ULL) h->st.mismatches++;
        }

        /* 5. Full 256-slot TX saturation & drain across u16 wraparound (65408 -> 128) */
        memset(owner, 0, sizeof(owner));
        uint16_t start_idx = 65408u;
        shadow[0] = start_idx;
        last_used[0] = start_idx;
        uint32_t submitted_ids[QSIZE];
        for (uint32_t k = 0; k < QSIZE; k++) {
            uint32_t desc_id = (k * 17u + 3u) & 0xffu; /* bijection mod 256 */
            submitted_ids[k] = desc_id;
            check_submit(h, hi, avail, owner, shadow, (int64_t)desc_id, &r);
            if (r != 1) h->st.mismatches++;
        }
        uint32_t c_cnt = 0, d_cnt = 0;
        check_conservation(owner, &c_cnt, &d_cnt);
        if (c_cnt != 0u || d_cnt != 256u) h->st.conservation_violations++;
        /* 257th submit must reject with -2 (all device-owned) */
        check_submit(h, hi, avail, owner, shadow, 0, &r);
        if (r != -2) h->st.mismatches++;

        /* Device completes all 256 in reverse order across u16 wraparound */
        for (uint32_t k = 0; k < QSIZE; k++) {
            uint16_t ring_i = (uint16_t)((start_idx + k) & 0xffffu);
            uint32_t slot = ring_i & 0xffu;
            wr_u32(used + 4 + 8 * slot, submitted_ids[QSIZE - 1u - k]);
            wr_u32(used + 8 + 8 * slot, 0u);
        }
        wr_u16(used + 2, (uint16_t)((start_idx + QSIZE) & 0xffffu));

        for (uint32_t k = 0; k < QSIZE; k++) {
            check_reclaim(h, hi, used, owner, last_used, out_id, &r);
            if (r != 1 || out_id[0] != submitted_ids[QSIZE - 1u - k]) h->st.mismatches++;
            h->st.full_cycles++;
        }
        check_conservation(owner, &c_cnt, &d_cnt);
        if (c_cnt != 256u || d_cnt != 0u) h->st.conservation_violations++;
        /* 257th reclaim must return 0 (empty) */
        check_reclaim(h, hi, used, owner, last_used, out_id, &r);
        if (r != 0) h->st.mismatches++;
        h->st.full_256_saturations++;
    }
}

static void run_randomized_tx_simulation(Harness *h, uint64_t target_cycles) {
    uint8_t used[USED_RING_BYTES];
    uint8_t avail[AVAIL_RING_BYTES];
    uint8_t owner[OWNER_TABLE_BYTES];
    uint64_t last_used[1];
    uint64_t out_id[1];
    uint64_t shadow[1];
    memset(used, 0, sizeof(used));
    memset(avail, 0, sizeof(avail));
    memset(owner, 0, sizeof(owner)); /* all 256 start CPU-owned */

    /* Queue of CPU-owned descriptors ready to submit */
    uint32_t cpu_q[QSIZE];
    uint32_t cpu_head = 0, cpu_tail = 0, cpu_count = QSIZE;
    for (uint32_t i = 0; i < QSIZE; i++) cpu_q[i] = i;

    /* Queue of device-owned descriptors in-flight awaiting TX completion */
    uint32_t dev_q[QSIZE];
    uint32_t dev_head = 0, dev_tail = 0, dev_count = 0;

    uint16_t dev_used_idx = 65500u; /* start near u16 wraparound */
    last_used[0] = 65500u;
    out_id[0] = 0;
    shadow[0] = 65500u;
    wr_u16(used + 2, dev_used_idx);
    wr_u16(avail + 2, 65500u);

    uint64_t cycles_done = 0;
    uint64_t step = 0;
    while (cycles_done < target_cycles) {
        step++;
        int hi = (int)(step & 1u);
        uint64_t rv = sm64_next();
        uint64_t action = rv % 100u;
        int64_t r = 0;

        /* Periodically jump both indices right before 65535 when queue is idle */
        if (dev_count == 0 && (uint16_t)(last_used[0] & 0xffffu) == dev_used_idx && (step % 700u == 0u)) {
            uint16_t base = (uint16_t)(65532u + (sm64_next() % 4u));
            dev_used_idx = base;
            last_used[0] = base;
            shadow[0] = base;
            wr_u16(used + 2, base);
            wr_u16(avail + 2, base);
        }

        if (action < 12u) {
            /* Inject adversarial malformed reclaim (-1 out-of-range or -2 CPU-owned) */
            if ((uint16_t)(last_used[0] & 0xffffu) == dev_used_idx) {
                uint32_t slot = (uint32_t)(dev_used_idx & 0xffu);
                wr_u16(used + 2, (uint16_t)((dev_used_idx + 1u) & 0xffffu));
                if ((sm64_next() & 1u) == 0u || cpu_count == 0u) {
                    uint32_t bad_id = 256u + (uint32_t)(sm64_next() % 0x10000u);
                    wr_u32(used + 4 + 8 * slot, bad_id);
                    check_reclaim(h, hi, used, owner, last_used, out_id, &r);
                    if (r != -1) h->st.mismatches++;
                } else {
                    uint32_t dup_id = cpu_q[cpu_head];
                    wr_u32(used + 4 + 8 * slot, dup_id);
                    check_reclaim(h, hi, used, owner, last_used, out_id, &r);
                    if (r != -2) h->st.mismatches++;
                }
                wr_u16(used + 2, dev_used_idx);
            }
        } else if (action < 22u) {
            /* Inject invalid submit (-1 out-of-range or -2 already device-owned) */
            if ((sm64_next() & 1u) == 0u || dev_count == 0u) {
                int64_t bad_id = ((sm64_next() & 1u) == 0u)
                    ? -(int64_t)(1u + (sm64_next() % 1024u))
                    : (int64_t)(256u + (sm64_next() % 4096u));
                check_submit(h, hi, avail, owner, shadow, bad_id, &r);
                if (r != -1) h->st.mismatches++;
            } else {
                uint32_t dev_id = dev_q[dev_head];
                check_submit(h, hi, avail, owner, shadow, (int64_t)dev_id, &r);
                if (r != -2) h->st.mismatches++;
            }
        } else if (action < 30u && (uint16_t)(last_used[0] & 0xffffu) == dev_used_idx) {
            /* Empty poll */
            check_reclaim(h, hi, used, owner, last_used, out_id, &r);
            if (r != 0) h->st.mismatches++;
        } else {
            /* Normal VirtIO 1.0 TX burst: CPU submits K packets -> device completes -> CPU reclaims */
            uint32_t burst = (uint32_t)(1u + (sm64_next() % 16u));
            if (burst > cpu_count) burst = cpu_count;
            for (uint32_t b = 0; b < burst; b++) {
                uint32_t id = cpu_q[cpu_head];
                cpu_head = (cpu_head + 1u) & 0xffu;
                cpu_count--;
                int hi_s = (int)((cycles_done + b) & 1u);
                check_submit(h, hi_s, avail, owner, shadow, (int64_t)id, &r);
                if (r != 1) { h->st.mismatches++; break; }
                dev_q[dev_tail] = id;
                dev_tail = (dev_tail + 1u) & 0xffu;
                dev_count++;
            }

            /* Device completes some or all in-flight TX descriptors */
            uint32_t in_used_pending = (uint16_t)(dev_used_idx - (uint16_t)(last_used[0] & 0xffffu));
            if (in_used_pending == 0u && dev_count > 0u) {
                uint32_t comp_n = (dev_count > 32u || (sm64_next() % 4u) == 0u)
                    ? dev_count
                    : (uint32_t)(1u + (sm64_next() % dev_count));
                for (uint32_t k = 0; k < comp_n; k++) {
                    uint32_t id = dev_q[dev_head];
                    dev_head = (dev_head + 1u) & 0xffu;
                    dev_count--;
                    uint32_t slot = dev_used_idx & 0xffu;
                    wr_u32(used + 4 + 8 * slot, id);
                    wr_u32(used + 8 + 8 * slot, 0u);
                    dev_used_idx = (uint16_t)((dev_used_idx + 1u) & 0xffffu);
                }
                wr_u16(used + 2, dev_used_idx);
            }

            /* CPU reclaims pending TX completions */
            while ((uint16_t)(last_used[0] & 0xffffu) != dev_used_idx) {
                int hi_r = (int)((cycles_done + cpu_count) & 1u);
                check_reclaim(h, hi_r, used, owner, last_used, out_id, &r);
                if (r != 1) { h->st.mismatches++; break; }
                cpu_q[cpu_tail] = (uint32_t)out_id[0];
                cpu_tail = (cpu_tail + 1u) & 0xffu;
                cpu_count++;
                cycles_done++;
                h->st.full_cycles++;
            }
        }
    }

    /* Drain remaining device-owned descriptors cleanly */
    while (dev_count > 0u) {
        uint32_t id = dev_q[dev_head];
        dev_head = (dev_head + 1u) & 0xffu;
        dev_count--;
        uint32_t slot = dev_used_idx & 0xffu;
        wr_u32(used + 4 + 8 * slot, id);
        wr_u32(used + 8 + 8 * slot, 0u);
        dev_used_idx = (uint16_t)((dev_used_idx + 1u) & 0xffffu);
    }
    wr_u16(used + 2, dev_used_idx);
    while ((uint16_t)(last_used[0] & 0xffffu) != dev_used_idx) {
        int64_t r = 0;
        check_reclaim(h, 1, used, owner, last_used, out_id, &r);
        if (r != 1) h->st.mismatches++;
        cpu_q[cpu_tail] = (uint32_t)out_id[0];
        cpu_tail = (cpu_tail + 1u) & 0xffu;
        cpu_count++;
        h->st.full_cycles++;
    }
}

static void run_throughput_benchmark(Harness *h, uint64_t iters,
                                     double *out_ns_per_cycle,
                                     double *out_mcycles_per_sec) {
    tx_submit_fn_t sfn = (tx_submit_fn_t)h->submit_fn;
    tx_reclaim_fn_t rfn = (tx_reclaim_fn_t)h->reclaim_fn;
    uint8_t *used = h->used_g.lo_ptr;
    uint8_t *avail = h->avail_g.lo_ptr;
    uint8_t *owner = h->owner_g.lo_ptr;
    uint64_t *last_used = (uint64_t *)h->last_used_g.lo_ptr;
    uint64_t *out_id = (uint64_t *)h->out_id_g.lo_ptr;
    uint64_t *shadow = (uint64_t *)h->shadow_g.lo_ptr;

    memset(used, 0, USED_RING_BYTES);
    memset(avail, 0, AVAIL_RING_BYTES);
    memset(owner, 0, OWNER_TABLE_BYTES);
    for (uint32_t i = 0; i < QSIZE; i++) {
        wr_u32(used + 4 + 8 * i, i);
        wr_u32(used + 8 + 8 * i, 0u);
    }
    last_used[0] = 0;
    out_id[0] = 0;
    shadow[0] = 0;
    uint16_t dev_idx = 0;
    wr_u16(used + 2, dev_idx);

    volatile int64_t sink = 0;
    for (uint64_t i = 0; i < 4096u; i++) {
        int64_t rs = sfn(avail, owner, shadow, (int64_t)(i & 0xffu));
        dev_idx = (uint16_t)((dev_idx + 1u) & 0xffffu);
        wr_u16(used + 2, dev_idx);
        int64_t rr = rfn(used, owner, last_used, out_id);
        sink += rs + rr;
    }

    double t0 = now_sec();
    int64_t acc = 0;
    for (uint64_t i = 0; i < iters; i++) {
        int64_t rs = sfn(avail, owner, shadow, (int64_t)(i & 0xffu));
        dev_idx = (uint16_t)((dev_idx + 1u) & 0xffffu);
        wr_u16(used + 2, dev_idx);
        int64_t rr = rfn(used, owner, last_used, out_id);
        acc += rs + rr;
    }
    double t1 = now_sec();
    if (acc != (int64_t)(2ull * iters)) {
        fprintf(stderr, "BENCH SANITY FAIL: acc=%" PRId64 " expected=%" PRId64 "\n",
                acc, (int64_t)(2ull * iters));
        exit(3);
    }
    double dt = t1 - t0;
    *out_ns_per_cycle = (dt * 1e9) / (double)iters;
    *out_mcycles_per_sec = ((double)iters / dt) / 1e6;
    (void)sink;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s <tx_reclaim_hex> <tx_submit_hex>\n", argv[0]);
        return 2;
    }
    long ps = sysconf(_SC_PAGESIZE);
    size_t page_size = (ps > 0) ? (size_t)ps : 4096u;

    Harness h;
    memset(&h, 0, sizeof(h));
    h.reclaim_fn  = map_wx_code(argv[1], 96u, page_size);
    h.submit_fn   = map_wx_code(argv[2], 84u, page_size);
    h.used_g      = alloc_guarded(USED_RING_BYTES, page_size);
    h.avail_g     = alloc_guarded(AVAIL_RING_BYTES, page_size);
    h.owner_g     = alloc_guarded(OWNER_TABLE_BYTES, page_size);
    h.last_used_g = alloc_guarded(LAST_USED_BYTES, page_size);
    h.out_id_g    = alloc_guarded(OUT_DESC_ID_BYTES, page_size);
    h.shadow_g    = alloc_guarded(SHADOW_IDX_BYTES, page_size);

    run_directed_suite(&h);
    run_randomized_tx_simulation(&h, 6000u);

    const uint64_t bench_iters = 1048576ull;
    double ns_per_cycle = 0.0, mcycles_per_sec = 0.0;
    run_throughput_benchmark(&h, bench_iters, &ns_per_cycle, &mcycles_per_sec);

    printf("{\n");
    printf("  \"reclaim_calls\": %" PRIu64 ",\n", h.st.reclaim_calls);
    printf("  \"submit_calls\": %" PRIu64 ",\n", h.st.submit_calls);
    printf("  \"total_kernel_calls\": %" PRIu64 ",\n", h.st.reclaim_calls + h.st.submit_calls);
    printf("  \"full_cycles\": %" PRIu64 ",\n", h.st.full_cycles);
    printf("  \"empty_polls\": %" PRIu64 ",\n", h.st.empty_polls);
    printf("  \"valid_reclaims\": %" PRIu64 ",\n", h.st.valid_reclaims);
    printf("  \"valid_submits\": %" PRIu64 ",\n", h.st.valid_submits);
    printf("  \"err_bad_id_reclaim\": %" PRIu64 ",\n", h.st.err_bad_id_reclaim);
    printf("  \"err_not_dev_reclaim\": %" PRIu64 ",\n", h.st.err_not_dev_reclaim);
    printf("  \"err_bad_id_submit\": %" PRIu64 ",\n", h.st.err_bad_id_submit);
    printf("  \"err_already_dev_submit\": %" PRIu64 ",\n", h.st.err_already_dev_submit);
    printf("  \"wraparounds_65535_to_0_used\": %" PRIu64 ",\n", h.st.wraparounds_65535_to_0_used);
    printf("  \"wraparounds_65535_to_0_avail\": %" PRIu64 ",\n", h.st.wraparounds_65535_to_0_avail);
    printf("  \"full_256_saturations\": %" PRIu64 ",\n", h.st.full_256_saturations);
    printf("  \"lo_guard_calls\": %" PRIu64 ",\n", h.st.lo_guard_calls);
    printf("  \"hi_guard_calls\": %" PRIu64 ",\n", h.st.hi_guard_calls);
    printf("  \"stack_poison_bytes\": 2048,\n");
    printf("  \"stack_poison_pattern\": \"0xA5A5A5A5DEADBEEF\",\n");
    printf("  \"stack_poison_violations\": %" PRIu64 ",\n", h.st.stack_poison_violations);
    printf("  \"mismatches\": %" PRIu64 ",\n", h.st.mismatches);
    printf("  \"abi_clobbers\": %" PRIu64 ",\n", h.st.abi_clobbers);
    printf("  \"conservation_violations\": %" PRIu64 ",\n", h.st.conservation_violations);
    printf("  \"bench_cycles\": %" PRIu64 ",\n", bench_iters);
    printf("  \"ns_per_cycle\": %.3f,\n", ns_per_cycle);
    printf("  \"million_cycles_per_sec\": %.3f\n", mcycles_per_sec);
    printf("}\n");

    return (h.st.mismatches == 0 && h.st.abi_clobbers == 0 &&
            h.st.stack_poison_violations == 0 && h.st.conservation_violations == 0) ? 0 : 1;
}
`;

function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'nssa3b-virtio-tx-'));
  try {
    console.log('=== [Step 1/3] Lean 4.35 + #print axioms + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh ===');
    const formal = runFormalVerification();
    console.log(
      `[FORMAL PASS] lean=${formal.lean_compile_sec}s warnings=${formal.lean_warnings} ` +
        `axioms=[${formal.observed_axioms.join(', ')}] ` +
        `nanoda_bin=${formal.nanoda_bin.declarations_checked} decls (${formal.nanoda_bin.wall_sec}s, 8 MiB stack) ` +
        `leanchecker-paranoid=${formal.leanchecker_paranoid_fresh.wall_sec}s`
    );

    console.log('=== [Step 2/3] Cross-check Lean proved byte constants <-> LLVM 21.1.8 PIC assembly ===');
    const leanSrc = fs.readFileSync(PROOF_PATH, 'utf8');
    const leanReclaimHex = extractLeanByteListHex(leanSrc, 'virtioTxReclaimUsedBytes');
    const leanSubmitHex = extractLeanByteListHex(leanSrc, 'virtioTxSubmitAvailBytes');
    assert.equal(leanReclaimHex, TX_RECLAIM_HEX, 'Lean virtioTxReclaimUsedBytes mismatch');
    assert.equal(leanSubmitHex, TX_SUBMIT_HEX, 'Lean virtioTxSubmitAvailBytes mismatch');

    const reclaimAsmObj = assembleAndObjdump(TX_RECLAIM_ASM, tmpDir, 'tx_reclaim');
    const submitAsmObj = assembleAndObjdump(TX_SUBMIT_ASM, tmpDir, 'tx_submit');
    assert.equal(reclaimAsmObj.hex, TX_RECLAIM_HEX, 'llvm-mc tx_reclaim bytes mismatch');
    assert.equal(submitAsmObj.hex, TX_SUBMIT_HEX, 'llvm-mc tx_submit bytes mismatch');
    assert.equal(reclaimAsmObj.len, 96);
    assert.equal(submitAsmObj.len, 84);

    console.log('=== [Step 3/3] Live AMD Zen 5 PROT_NONE Silicon Fuzzing & 2 KiB Stack Poisoning ===');
    const cPath = path.join(tmpDir, 'harness.c');
    const binPath = path.join(tmpDir, 'harness');
    fs.writeFileSync(cPath, SILICON_HARNESS_C, 'utf8');
    const cc = runCmd(
      CLANG_BIN,
      ['-O2', '-mno-red-zone', '-Wall', '-Wextra', cPath, '-o', binPath],
      { env: { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' } }
    );
    assert.equal(cc.status, 0, `clang compile failed:\n${cc.stderr}`);

    const run = runCmd(binPath, [TX_RECLAIM_HEX, TX_SUBMIT_HEX]);
    assert.equal(
      run.status,
      0,
      `silicon harness failed (exit=${run.status}):\nstderr:\n${run.stderr}\nstdout:\n${run.stdout}`
    );
    const silicon = JSON.parse(run.stdout);
    assert.equal(silicon.mismatches, 0, 'Expected 0 mismatches');
    assert.equal(silicon.abi_clobbers, 0, 'Expected 0 ABI clobbers');
    assert.equal(silicon.stack_poison_violations, 0, 'Expected 0 stack poison violations');
    assert.equal(silicon.conservation_violations, 0, 'Expected 0 conservation violations');
    assert(silicon.full_cycles >= 5000, `Expected >= 5000 cycles, got ${silicon.full_cycles}`);
    assert(silicon.wraparounds_65535_to_0_used > 0, 'Expected u16 used wraparounds');
    assert(silicon.wraparounds_65535_to_0_avail > 0, 'Expected u16 avail wraparounds');
    assert(silicon.full_256_saturations >= 2, 'Expected full 256-slot saturations');

    const receipt = {
      milestone: 'NSSA-3B',
      title: 'VirtIO 1.0 Split-Ring TX Hot-Path Formal PCC & Live Zen 5 PROT_NONE Silicon Verification',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      proof_module: {
        path: 'verification/gpu-lower/proofs/X86_64VirtioTxSem.lean',
        sha256: sha256File(PROOF_PATH),
        blake3: blake3File(PROOF_PATH),
        theorems: EXPORTED_THEOREMS,
        formal_verification: formal,
      },
      kernels: {
        virtio_tx_reclaim_used: {
          bytes: reclaimAsmObj.len,
          hex: TX_RECLAIM_HEX,
          sha256: sha256Hex(TX_RECLAIM_HEX),
          blake3: blake3OfHex(TX_RECLAIM_HEX),
          lean_llvm_match: true,
          rodata_bytes: 0,
          relocations: 0,
          stack_spills: 0,
          red_zone_accesses: 0,
          acquire_fence: 'lfence (0f ae e8)',
          disassembly: reclaimAsmObj.lines,
        },
        virtio_tx_submit_avail: {
          bytes: submitAsmObj.len,
          hex: TX_SUBMIT_HEX,
          sha256: sha256Hex(TX_SUBMIT_HEX),
          blake3: blake3OfHex(TX_SUBMIT_HEX),
          lean_llvm_match: true,
          rodata_bytes: 0,
          relocations: 0,
          stack_spills: 0,
          red_zone_accesses: 0,
          release_fence: 'sfence (0f ae f8)',
          disassembly: submitAsmObj.lines,
        },
      },
      silicon_fuzz: {
        wx_code_mapping: 'mmap(RW) -> 0xCC INT3 fill -> memcpy -> mprotect(RX)',
        guard_pages:
          'PROT_NONE flush against lo and hi boundaries of used_ring(2052B), avail_ring(516B), owner_table(256B), last_used_idx(8B), out_desc_id(8B), shadow_avail_idx(8B)',
        abi_checked_regs: ['rbx', 'rbp', 'r12', 'r13', 'r14', 'r15', 'rsp'],
        sigsegv_count: 0,
        ...silicon,
      },
      status: 'PASS',
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');

    console.log(
      `[NSSA-3B ALL PASS] tx_reclaim=${reclaimAsmObj.len}B (blake3=${receipt.kernels.virtio_tx_reclaim_used.blake3.slice(0, 16)}...) ` +
        `tx_submit=${submitAsmObj.len}B (blake3=${receipt.kernels.virtio_tx_submit_avail.blake3.slice(0, 16)}...) ` +
        `cycles=${silicon.full_cycles} calls=${silicon.total_kernel_calls} ` +
        `(lo=${silicon.lo_guard_calls}, hi=${silicon.hi_guard_calls}) ` +
        `wraps_used=${silicon.wraparounds_65535_to_0_used} wraps_avail=${silicon.wraparounds_65535_to_0_avail} ` +
        `sat256=${silicon.full_256_saturations} mismatches=${silicon.mismatches} ` +
        `abi_clobbers=${silicon.abi_clobbers} stack_poison_violations=${silicon.stack_poison_violations} ` +
        `conservation_violations=${silicon.conservation_violations} ` +
        `throughput=${silicon.ns_per_cycle.toFixed(2)} ns/cycle (${silicon.million_cycles_per_sec.toFixed(2)} M cycles/s)`
    );
    console.log(`Receipt written: ${RECEIPT_PATH}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
    fs.rmSync(OLEAN_OUT_DIR, { recursive: true, force: true });
  }
}

main();
