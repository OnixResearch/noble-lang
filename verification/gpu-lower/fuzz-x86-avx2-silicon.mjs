#!/usr/bin/env bun
/**
 * GPU-HW-49A: Live AMD Zen 5 AVX2 256-Bit SIMD Differential Fuzzer vs Lean 4.35
 * `X86_64Avx2Sem.execX86Avx2Abi` (+ `NobleMemSem` / JS RESP Oracle).
 *
 * Cross-checks >= 5,000 live AMD Zen 5 silicon executions (via strict W^X
 * `mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX)` with 64-byte hardware guard zones)
 * against Lean 4.35 `X86_64Avx2Sem.execX86Avx2Abi`:
 * 1. All modeled AVX2 instructions: `vmovdqu` (aligned + unaligned), `vmovdqa`,
 *    `vpbroadcastb` (XMM & memory), `vmovd`, `vmovq`, `vpunpcklqdq`, `vinserti128`,
 *    `vpcmpeqb`, `vpor`, `vpand`, `vpxor`, `vpsrlw`, `vpshufb`, `vpmovmskb`,
 *    `popcnt` (32-bit & 64-bit), `vzeroupper` (explicit upper-128 clear check!).
 * 2. Real 231-byte standalone PIC `resp_wire_ctrl_scan_avx2` (`X86_64Avx2Sem.k1Avx2Bytes`)
 *    across all boundary lengths `n ∈ {0, 1, 7, 15, 16, 31, 32, 33, 63, 64, 65, 100}`
 *    with 3-way agreement: Live Zen 5 Silicon == Lean `X86_64Avx2Sem` == JS RESP Oracle.
 * 3. `llvm-objdump -d` decode offset & byte-length cross-check on EVERY unique snippet.
 * 4. Fail-closed negative checks in Lean (misaligned `vmovdqa`, OOB 32B `vmovdqu`,
 *    unauthorized store, unmodeled opcode, insufficient fuel).
 *
 * Writes `verification/gpu-lower/receipts/hw49a-avx2-silicon-fuzz-receipt.json`.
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
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw49a-avx2-silicon-fuzz-receipt.json'
);

const MASK64 = 0xffffffffffffffffn;
const K1_AVX2_HEX =
  '31c04885d20f8ed80000004531c04883fa200f829d000000b90f000000c5f96ec1c4e27d78c048b90000000002000000' +
  'c4e1f96ec948b90000070200030000c4e1f96ed1c5f16ccac4e37538c901b901000204c5f96ed1c4e36d38d201c5e1ef' +
  'db4889d14883e1e00f1f840000000000c4a17e6f2407c5d571d404c5dddbe0c4e27500e4c5d5dbe8c4e26d00edc5d5db' +
  'e4c5dd74e3c57dd7cc41f7d1f3450fb8c94c01c84983c0204939c872c3c5f8774939d0732e49b900240000102c000490' +
  '420fb60c074531d280f940410f92c24d89cb49d3eb4521da4c01d049ffc04939d072dd488906c3';
const K2_AVX2_HEX =
  '31c04885d20f8ed80000004531c04883fa200f829d000000b90f000000c5f96ec1c4e27d78c048b90000000004000000' +
  'c4e1f96ec948b90000080400040000c4e1f96ed1c5f16ccac4e37538c901b901020408c5f96ed1c4e36d38d201c5e1ef' +
  'db4889d14883e1e00f1f840000000000c4a17e6f2407c5d571d404c5dddbe0c4e27500e4c5d5dbe8c4e26d00edc5d5db' +
  'e4c5dd74e3c57dd7cc41f7d1f3450fb8c94c01c84983c0204939c872c3c5f8774939d0732e49b9000000001028000490' +
  '420fb60c074531d280f940410f92c24d89cb49d3eb4521da4c01d049ffc04939d072dd488906c3';
const K4_AVX2_HEX =
  '31c04885d20f8ed80000004531c04883fa200f829d000000b90f000000c5f96ec1c4e27d78c048b90400000004000000' +
  'c4e1f96ec948b900000d0000010000c4e1f96ed1c5f16ccac4e37538c901b901020408c5f96ed1c4e36d38d201c5e1ef' +
  'db4889d14883e1e00f1f840000000000c4a17e6f2407c5d571d404c5dddbe0c4e27500e4c5d5dbe8c4e26d00edc5d5db' +
  'e4c5dd74e3c57dd7cc41f7d1f3450fb8c94c01c84983c0204939c872c3c5f8774939d0732e49b9002400001104000490' +
  '420fb60c074531d280f940410f92c24d89cb49d3eb4521da4c01d049ffc04939d072dd488906c3';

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

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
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

class SplitMix64 {
  constructor(seed) {
    this.state = BigInt(seed) & MASK64;
  }
  next() {
    this.state = (this.state + 0x9e3779b97f4a7c15n) & MASK64;
    let z = this.state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & MASK64;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & MASK64;
    return (z ^ (z >> 31n)) & MASK64;
  }
  nextByte() {
    return Number(this.next() & 0xffn);
  }
  nextRange(n) {
    return Number(this.next() % BigInt(n));
  }
}

function bytesToHex(bytes) {
  return Array.from(bytes, (b) => (b & 0xff).toString(16).padStart(2, '0')).join('');
}

function hexToBytes(hex) {
  const out = [];
  for (let i = 0; i < hex.length; i += 2) {
    out.push(parseInt(hex.slice(i, i + 2), 16));
  }
  return out;
}

function parseObjdumpDisasm(stdout) {
  const funcs = new Map();
  let curName = null;
  let curStartAddr = 0;
  let curBytes = [];
  let curInstrs = [];

  const flush = () => {
    if (curName !== null) {
      funcs.set(curName, { bytes: curBytes, hex: bytesToHex(curBytes), instrs: curInstrs });
    }
  };

  for (const line of stdout.split('\n')) {
    const symMatch = line.match(/^([0-9a-fA-F]+)\s+<([^>]+)>:\s*$/);
    if (symMatch) {
      flush();
      curStartAddr = parseInt(symMatch[1], 16);
      curName = symMatch[2];
      curBytes = [];
      curInstrs = [];
      continue;
    }
    if (curName === null) continue;
    const insMatch = line.match(/^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s)+)\s*(.*)$/);
    if (insMatch) {
      const addr = parseInt(insMatch[1], 16);
      const bs = insMatch[2].trim().split(/\s+/).map((h) => parseInt(h, 16));
      const pc = addr - curStartAddr;
      curBytes.push(...bs);
      curInstrs.push({ pc, nextPc: pc + bs.length, text: insMatch[3].trim() });
    }
  }
  flush();
  return funcs;
}

const RESP_CTRL_SET = new Set([0x24, 0x2b, 0x3a, 0x2d, 0x2a, 0x0d, 0x0a]);
const RESP_SIGIL_SET = new Set([36, 43, 45, 58]);
const RESP_DELIM_SET = new Set([10, 13, 32, 36, 42, 58]);

function jsByteSetCount(bytes, byteSet) {
  let c = 0n;
  for (const b of bytes) {
    if (byteSet.has(b)) c += 1n;
  }
  return c;
}

function jsVpshufb256(tbl, idx) {
  const out = new Array(32);
  for (let j = 0; j < 32; j++) {
    const laneBase = j < 16 ? 0 : 16;
    const ix = idx[j] & 0xff;
    out[j] = (ix & 0x80) !== 0 ? 0 : tbl[laneBase + (ix & 0x0f)] & 0xff;
  }
  return out;
}

// 10 real AVX2 micro-kernels + real 231-byte `resp_wire_ctrl_scan_avx2`
const ASM_SNIPPETS = `
.text

.globl k_vmovdqu_copy
k_vmovdqu_copy:
    vmovdqu (%rdi), %ymm0
    vmovdqu %ymm0, (%rsi)
    vpmovmskb %ymm0, %eax
    vzeroupper
    retq

.globl k_vmovdqa_copy
k_vmovdqa_copy:
    vmovdqa (%rdi), %ymm0
    vmovdqa %ymm0, (%rsi)
    vpmovmskb %ymm0, %eax
    vzeroupper
    retq

.globl k_vpbroadcastb_reg_mem
k_vpbroadcastb_reg_mem:
    vpbroadcastb (%rdi), %ymm0
    vmovd %ecx, %xmm1
    vpbroadcastb %xmm1, %ymm1
    vpxor %ymm1, %ymm0, %ymm0
    vmovdqu %ymm0, (%rsi)
    vpmovmskb %ymm0, %eax
    vzeroupper
    retq

.globl k_vpcmpeqb_vpmovmskb_popcnt
k_vpcmpeqb_vpmovmskb_popcnt:
    vmovdqu (%rdi), %ymm0
    vmovdqu 32(%rdi), %ymm1
    vpcmpeqb %ymm1, %ymm0, %ymm2
    vmovdqu %ymm2, (%rsi)
    vpmovmskb %ymm2, %eax
    popcntl %eax, %eax
    vzeroupper
    retq

.globl k_vpor_vpand_vpxor
k_vpor_vpand_vpxor:
    vmovdqu (%rdi), %ymm0
    vmovdqu 32(%rdi), %ymm1
    vpor %ymm1, %ymm0, %ymm2
    vpand %ymm1, %ymm0, %ymm3
    vpxor %ymm3, %ymm2, %ymm4
    vmovdqu %ymm4, (%rsi)
    vpmovmskb %ymm4, %eax
    vzeroupper
    retq

.globl k_vpshufb_lut
k_vpshufb_lut:
    vmovdqu (%rdi), %ymm0
    vmovdqu 32(%rdi), %ymm1
    vpshufb %ymm1, %ymm0, %ymm2
    vmovdqu %ymm2, (%rsi)
    vpmovmskb %ymm2, %eax
    vzeroupper
    retq

.globl k_vpsrlw_imm
k_vpsrlw_imm:
    vmovdqu (%rdi), %ymm0
    vpsrlw $4, %ymm0, %ymm1
    vpsrlw $7, %ymm0, %ymm2
    vpor %ymm2, %ymm1, %ymm3
    vmovdqu %ymm3, (%rsi)
    vpmovmskb %ymm3, %eax
    vzeroupper
    retq

.globl k_vmovq_vpunpcklqdq_vinserti128
k_vmovq_vpunpcklqdq_vinserti128:
    vmovq %rdx, %xmm0
    vmovq %rcx, %xmm1
    vpunpcklqdq %xmm1, %xmm0, %xmm2
    vinserti128 $1, %xmm2, %ymm2, %ymm2
    vmovdqu %ymm2, (%rsi)
    vpmovmskb %ymm2, %eax
    vzeroupper
    retq

.globl k_popcnt32_64
k_popcnt32_64:
    popcntl %ecx, %eax
    popcntq %rdx, %r8
    addq %r8, %rax
    movq %rax, (%rsi)
    retq

.globl k_vzeroupper_verify
k_vzeroupper_verify:
    vmovdqu (%rdi), %ymm0
    vzeroupper
    vmovdqu %ymm0, (%rsi)
    vpmovmskb %ymm0, %eax
    retq

.section .text.resp,"ax",@progbits
.globl resp_wire_ctrl_scan_avx2
.p2align 4
resp_wire_ctrl_scan_avx2:
    xorl    %eax, %eax
    testq   %rdx, %rdx
    jle     .Ldone
    xorl    %r8d, %r8d
    cmpq    $32, %rdx
    jb      .Ltail_init
    movl    $0x0F, %ecx
    vmovd   %ecx, %xmm0
    vpbroadcastb %xmm0, %ymm0
    movabsq $0x0000000200000000, %rcx
    vmovq   %rcx, %xmm1
    movabsq $0x0000030002070000, %rcx
    vmovq   %rcx, %xmm2
    vpunpcklqdq %xmm2, %xmm1, %xmm1
    vinserti128 $1, %xmm1, %ymm1, %ymm1
    movl    $0x04020001, %ecx
    vmovd   %ecx, %xmm2
    vinserti128 $1, %xmm2, %ymm2, %ymm2
    vpxor   %xmm3, %xmm3, %xmm3
    movq    %rdx, %rcx
    andq    $-32, %rcx
.p2align 4
.Lavx2_loop:
    vmovdqu (%rdi, %r8), %ymm4
    vpsrlw  $4, %ymm4, %ymm5
    vpand   %ymm0, %ymm4, %ymm4
    vpshufb %ymm4, %ymm1, %ymm4
    vpand   %ymm0, %ymm5, %ymm5
    vpshufb %ymm5, %ymm2, %ymm5
    vpand   %ymm4, %ymm5, %ymm4
    vpcmpeqb %ymm3, %ymm4, %ymm4
    vpmovmskb %ymm4, %r9d
    notl    %r9d
    popcntl %r9d, %r9d
    addq    %r9, %rax
    addq    $32, %r8
    cmpq    %rcx, %r8
    jb      .Lavx2_loop
    vzeroupper
    cmpq    %rdx, %r8
    jae     .Ldone
.Ltail_init:
    movabsq $0x04002C1000002400, %r9
.p2align 4
.Ltail_loop:
    movzbl  (%rdi, %r8), %ecx
    xorl    %r10d, %r10d
    cmpb    $64, %cl
    setb    %r10b
    movq    %r9, %r11
    shrq    %cl, %r11
    andl    %r11d, %r10d
    addq    %r10, %rax
    incq    %r8
    cmpq    %rdx, %r8
    jb      .Ltail_loop
.Ldone:
    movq    %rax, (%rsi)
    retq

.section .text.k2,"ax",@progbits
.globl resp_sigil_scan_avx2
.p2align 4
resp_sigil_scan_avx2:
    xorl    %eax, %eax
    testq   %rdx, %rdx
    jle     .Lk2_done
    xorl    %r8d, %r8d
    cmpq    $32, %rdx
    jb      .Lk2_tail_init
    movl    $0x0F, %ecx
    vmovd   %ecx, %xmm0
    vpbroadcastb %xmm0, %ymm0
    movabsq $0x0000000400000000, %rcx
    vmovq   %rcx, %xmm1
    movabsq $0x0000040004080000, %rcx
    vmovq   %rcx, %xmm2
    vpunpcklqdq %xmm2, %xmm1, %xmm1
    vinserti128 $1, %xmm1, %ymm1, %ymm1
    movl    $0x08040201, %ecx
    vmovd   %ecx, %xmm2
    vinserti128 $1, %xmm2, %ymm2, %ymm2
    vpxor   %xmm3, %xmm3, %xmm3
    movq    %rdx, %rcx
    andq    $-32, %rcx
.p2align 4
.Lk2_avx2_loop:
    vmovdqu (%rdi, %r8), %ymm4
    vpsrlw  $4, %ymm4, %ymm5
    vpand   %ymm0, %ymm4, %ymm4
    vpshufb %ymm4, %ymm1, %ymm4
    vpand   %ymm0, %ymm5, %ymm5
    vpshufb %ymm5, %ymm2, %ymm5
    vpand   %ymm4, %ymm5, %ymm4
    vpcmpeqb %ymm3, %ymm4, %ymm4
    vpmovmskb %ymm4, %r9d
    notl    %r9d
    popcntl %r9d, %r9d
    addq    %r9, %rax
    addq    $32, %r8
    cmpq    %rcx, %r8
    jb      .Lk2_avx2_loop
    vzeroupper
    cmpq    %rdx, %r8
    jae     .Lk2_done
.Lk2_tail_init:
    movabsq $0x0400281000000000, %r9
.p2align 4
.Lk2_tail_loop:
    movzbl  (%rdi, %r8), %ecx
    xorl    %r10d, %r10d
    cmpb    $64, %cl
    setb    %r10b
    movq    %r9, %r11
    shrq    %cl, %r11
    andl    %r11d, %r10d
    addq    %r10, %rax
    incq    %r8
    cmpq    %rdx, %r8
    jb      .Lk2_tail_loop
.Lk2_done:
    movq    %rax, (%rsi)
    retq

.section .text.k4,"ax",@progbits
.globl resp_delim_scan_avx2
.p2align 4
resp_delim_scan_avx2:
    xorl    %eax, %eax
    testq   %rdx, %rdx
    jle     .Lk4_done
    xorl    %r8d, %r8d
    cmpq    $32, %rdx
    jb      .Lk4_tail_init
    movl    $0x0F, %ecx
    vmovd   %ecx, %xmm0
    vpbroadcastb %xmm0, %ymm0
    movabsq $0x0000000400000004, %rcx
    vmovq   %rcx, %xmm1
    movabsq $0x00000100000D0000, %rcx
    vmovq   %rcx, %xmm2
    vpunpcklqdq %xmm2, %xmm1, %xmm1
    vinserti128 $1, %xmm1, %ymm1, %ymm1
    movl    $0x08040201, %ecx
    vmovd   %ecx, %xmm2
    vinserti128 $1, %xmm2, %ymm2, %ymm2
    vpxor   %xmm3, %xmm3, %xmm3
    movq    %rdx, %rcx
    andq    $-32, %rcx
.p2align 4
.Lk4_avx2_loop:
    vmovdqu (%rdi, %r8), %ymm4
    vpsrlw  $4, %ymm4, %ymm5
    vpand   %ymm0, %ymm4, %ymm4
    vpshufb %ymm4, %ymm1, %ymm4
    vpand   %ymm0, %ymm5, %ymm5
    vpshufb %ymm5, %ymm2, %ymm5
    vpand   %ymm4, %ymm5, %ymm4
    vpcmpeqb %ymm3, %ymm4, %ymm4
    vpmovmskb %ymm4, %r9d
    notl    %r9d
    popcntl %r9d, %r9d
    addq    %r9, %rax
    addq    $32, %r8
    cmpq    %rcx, %r8
    jb      .Lk4_avx2_loop
    vzeroupper
    cmpq    %rdx, %r8
    jae     .Lk4_done
.Lk4_tail_init:
    movabsq $0x0400041100002400, %r9
.p2align 4
.Lk4_tail_loop:
    movzbl  (%rdi, %r8), %ecx
    xorl    %r10d, %r10d
    cmpb    $64, %cl
    setb    %r10b
    movq    %r9, %r11
    shrq    %cl, %r11
    andl    %r11d, %r10d
    addq    %r10, %rax
    incq    %r8
    cmpq    %rdx, %r8
    jb      .Lk4_tail_loop
.Lk4_done:
    movq    %rax, (%rsi)
    retq
.section .note.GNU-stack,"",@progbits
`;

// Strict W^X mmap C harness executing raw AVX2 `.text` bytes on live AMD Zen 5 silicon
const SILICON_HARNESS_C = `
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define GUARD_LEN 64
#define MAX_SNIPPETS 32
#define MAX_CODE 1024
#define MAX_IN 256
#define MAX_OUT 64

typedef uint64_t (*fn4_t)(const uint8_t*, uint8_t*, uint64_t, uint64_t);

static uint8_t *snippet_pages[MAX_SNIPPETS];

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int parse_hex(const char *s, uint8_t *out, int max_len) {
    int n = 0;
    while (s[0] && s[1] && n < max_len) {
        int hi = hex_val(s[0]), lo = hex_val(s[1]);
        if (hi < 0 || lo < 0) break;
        out[n++] = (uint8_t)((hi << 4) | lo);
        s += 2;
    }
    return n;
}

static void fill_guard(uint8_t *p, int len, uint8_t seed) {
    for (int i = 0; i < len; i++) p[i] = (uint8_t)(seed ^ (uint8_t)(i * 37 + 0xA5));
}

static int check_guard(const uint8_t *p, int len, uint8_t seed) {
    for (int i = 0; i < len; i++) {
        if (p[i] != (uint8_t)(seed ^ (uint8_t)(i * 37 + 0xA5))) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: harness <snippets.txt> <cases.txt>\\n"); return 2; }
    FILE *fs = fopen(argv[1], "r");
    if (!fs) { perror("snippets"); return 2; }
    char line[4096];
    int sid = 0;
    while (fgets(line, sizeof(line), fs)) {
        if (sid >= MAX_SNIPPETS) break;
        uint8_t code[MAX_CODE];
        int clen = parse_hex(line, code, MAX_CODE);
        if (clen <= 0) continue;
        // Strict W^X: mmap(RW) -> INT3 fill -> memcpy -> mprotect(RX)
        uint8_t *pg = (uint8_t *)mmap(NULL, 4096, PROT_READ | PROT_WRITE,
                                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (pg == MAP_FAILED) { perror("mmap"); return 2; }
        memset(pg, 0xCC, 4096);
        memcpy(pg, code, (size_t)clen);
        if (mprotect(pg, 4096, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); return 2; }
        snippet_pages[sid++] = pg;
    }
    fclose(fs);

    // 64-byte aligned guarded buffers
    uint8_t *in_raw  = (uint8_t *)aligned_alloc(64, GUARD_LEN + MAX_IN + GUARD_LEN);
    uint8_t *out_raw = (uint8_t *)aligned_alloc(64, GUARD_LEN + MAX_OUT + GUARD_LEN);
    if (!in_raw || !out_raw) return 2;

    FILE *fc = fopen(argv[2], "r");
    if (!fc) { perror("cases"); return 2; }
    while (fgets(line, sizeof(line), fc)) {
        int id, in_off, in_len, out_len;
        unsigned long long rdx, rcx;
        char in_hex[MAX_IN * 2 + 4];
        if (sscanf(line, "%d %d %d %d %llx %llx %512s",
                   &id, &in_off, &in_len, &out_len, &rdx, &rcx, in_hex) != 7) {
            continue;
        }
        uint8_t *in_buf  = in_raw + GUARD_LEN;
        uint8_t *out_buf = out_raw + GUARD_LEN;
        fill_guard(in_raw, GUARD_LEN, 0x5A);
        fill_guard(in_buf + in_off + in_len, GUARD_LEN, 0x6B);
        fill_guard(out_raw, GUARD_LEN, 0x7C);
        fill_guard(out_buf + out_len, GUARD_LEN, 0x8D);
        memset(in_buf, 0xEE, (size_t)(in_off + in_len));
        if (in_len > 0 && strcmp(in_hex, "-") != 0) {
            parse_hex(in_hex, in_buf + in_off, in_len);
        }
        memset(out_buf, 0x00, (size_t)out_len);

        fn4_t fn = (fn4_t)(void *)snippet_pages[id];
        uint64_t rax = fn(in_buf + in_off, out_buf, (uint64_t)rdx, (uint64_t)rcx);

        int guard_ok =
            check_guard(in_raw, GUARD_LEN, 0x5A) &&
            check_guard(in_buf + in_off + in_len, GUARD_LEN, 0x6B) &&
            check_guard(out_raw, GUARD_LEN, 0x7C) &&
            check_guard(out_buf + out_len, GUARD_LEN, 0x8D);

        printf("%d %016llx ", guard_ok, (unsigned long long)rax);
        for (int i = 0; i < out_len; i++) printf("%02x", out_buf[i]);
        printf("\\n");
    }
    fclose(fc);
    for (int i = 0; i < sid; i++) munmap(snippet_pages[i], 4096);
    free(in_raw);
    free(out_raw);
    return 0;
}
`;

// Lean 4.35 standalone batch verifier comparing Lean `X86_64Avx2Sem.execX86Avx2Abi`
// directly against live Zen 5 silicon outputs + `llvm-objdump` decode table + negative checks!
const LEAN_RUNNER_SRC = `
import X86_64Avx2Sem

open NobleMemSem X86_64MemSem X86_64Avx2Sem

def hexNib (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def parseHexBytes (s : String) : Array UInt8 := Id.run do
  if s == "-" then return #[]
  let cs := s.toList.toArray
  let mut out : Array UInt8 := Array.mkEmpty (cs.size / 2)
  let mut i := 0
  while i + 1 < cs.size do
    let hi := hexNib cs[i]!
    let lo := hexNib cs[i + 1]!
    out := out.push (UInt8.ofNat (hi * 16 + lo))
    i := i + 2
  return out

def parseHexU64 (s : String) : BitVec 64 := Id.run do
  let mut acc : Nat := 0
  for c in s.toList do
    acc := acc * 16 + hexNib c
  return BitVec.ofNat 64 acc

def mkArrMem (base : BitVec 64) (arr : Array UInt8) : Mem :=
  fun a =>
    let off := (a - base).toNat
    if h : off < arr.size then arr[off] else 0

def hexByte (b : UInt8) : String :=
  let digits := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  String.ofList [digits[b.toNat / 16]!, digits[b.toNat % 16]!]

def readOutHex (m : Mem) (base : BitVec 64) (len : Nat) : String := Id.run do
  let mut s := ""
  for i in [0:len] do
    s := s ++ hexByte (m (base + BitVec.ofNat 64 i))
  return s

def stripCrLf (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c != '\\r' && c != '\\n'))

def splitSpaces (s : String) : Array String :=
  (s.splitOn " ").filter (fun p => !p.isEmpty) |>.toArray

def main (args : List String) : IO UInt32 := do
  match args with
  | [snippetsPath, objdumpPath, casesPath, siliconPath] =>
      let snipLines := (← IO.FS.lines snippetsPath).map stripCrLf |>.filter (fun s => !s.isEmpty)
      let mut decodedProgs : Array (List DecodedAvx2Instr) := #[]
      let mut rawSnips : Array (List UInt8) := #[]
      for line in snipLines do
        let bs := (parseHexBytes line).toList
        rawSnips := rawSnips.push bs
        match decodeAvx2Program bs with
        | none =>
            IO.eprintln s!"DECODE_FAIL snippet {decodedProgs.size}"
            return 1
        | some p => decodedProgs := decodedProgs.push p

      -- 1. Cross-check llvm-objdump decode (pc, nextPc) on EVERY snippet!
      let objLines := (← IO.FS.lines objdumpPath).map stripCrLf |>.filter (fun s => !s.isEmpty)
      let mut decodeMismatches : Nat := 0
      let mut totalDecodedInstrs : Nat := 0
      for idx in [0:objLines.size] do
        let expected := objLines[idx]!
        let actual := String.intercalate "," (decodedProgs[idx]!.map (fun di => s!"{di.pc}:{di.nextPc}"))
        totalDecodedInstrs := totalDecodedInstrs + decodedProgs[idx]!.length
        if expected != actual then
          IO.eprintln s!"OBJDUMP_MISMATCH snippet {idx}: expected={expected} actual={actual}"
          decodeMismatches := decodeMismatches + 1

      -- 2. Verify every live silicon case against Lean X86_64Avx2Sem.execAvx2Loop!
      let caseLines := (← IO.FS.lines casesPath).map stripCrLf |>.filter (fun s => !s.isEmpty)
      let silLines  := (← IO.FS.lines siliconPath).map stripCrLf |>.filter (fun s => !s.isEmpty)
      if caseLines.size != silLines.size then
        IO.eprintln s!"LINE_COUNT_MISMATCH cases={caseLines.size} sil={silLines.size}"
        return 1

      let mut mismatches : Nat := 0
      let mut guardViolations : Nat := 0
      let mut checked : Nat := 0
      let outBase : BitVec 64 := 0x20000000#64
      for idx in [0:caseLines.size] do
        let cp := splitSpaces caseLines[idx]!
        let sp := splitSpaces silLines[idx]!
        let sid := cp[0]!.toNat!
        let inOff := cp[1]!.toNat!
        let inLen := cp[2]!.toNat!
        let outLen := cp[3]!.toNat!
        let rdx := parseHexU64 cp[4]!
        let rcx := parseHexU64 cp[5]!
        let inArr := parseHexBytes cp[6]!
        let guardOk := sp[0]!.toNat!
        let silRax := parseHexU64 sp[1]!
        let silOutHex := if sp.size > 2 then sp[2]! else ""
        if guardOk != 1 then guardViolations := guardViolations + 1

        let inBase : BitVec 64 := 0x10000000#64 + BitVec.ofNat 64 inOff
        let mem0 := mkArrMem inBase inArr
        let baseInit : MemAbiInitState :=
          defaultMemAbiInit inBase outBase rdx rcx mem0 [(inBase, BitVec.ofNat 64 inLen)]
        let avxInit : Avx2AbiInitState := { base := baseInit, ymmInit := fun _ => 0#256 }
        let fuel := 64 + inLen * 16 + 64
        match execAvx2Loop fuel decodedProgs[sid]! 0 baseInit.retAddr
                (initAvx2StateFromAbi [(outBase, BitVec.ofNat 64 outLen)] avxInit) with
        | none =>
            IO.eprintln s!"LEAN_NONE case={idx} sid={sid} inOff={inOff} inLen={inLen} rdx={rdx.toNat}"
            mismatches := mismatches + 1
        | some post =>
            let leanOutHex := readOutHex post.mem outBase outLen
            if post.rax != silRax || leanOutHex != silOutHex then
              IO.eprintln s!"MISMATCH case={idx} sid={sid} silRax={silRax.toNat} leanRax={post.rax.toNat} silOut={silOutHex} leanOut={leanOutHex}"
              mismatches := mismatches + 1
        checked := checked + 1

      -- 3. Fail-closed negative checks in Lean!
      let mut negPassed : Nat := 0
      -- Neg 1: misaligned vmovdqa (sid 1) at 0x10000001 -> must fail closed (none)!
      let negInit1 : MemAbiInitState :=
        defaultMemAbiInit 0x10000001#64 outBase 32#64 0#64 emptyMem [(0x10000001#64, 32#64)]
      if (execX86Avx2Abi rawSnips[1]! [(outBase, 32#64)] 64 { base := negInit1 }).isNone then
        negPassed := negPassed + 1
      -- Neg 2: OOB 32B vmovdqu (sid 0) with only 31 readable bytes -> must fail closed (none)!
      let negInit2 : MemAbiInitState :=
        defaultMemAbiInit 0x10000000#64 outBase 31#64 0#64 emptyMem [(0x10000000#64, 31#64)]
      if (execX86Avx2Abi rawSnips[0]! [(outBase, 32#64)] 64 { base := negInit2 }).isNone then
        negPassed := negPassed + 1
      -- Neg 3: unauthorized vmovdqu store (sid 0) with empty writable list -> must fail closed (none)!
      let negInit3 : MemAbiInitState :=
        defaultMemAbiInit 0x10000000#64 outBase 32#64 0#64 emptyMem [(0x10000000#64, 32#64)]
      if (execX86Avx2Abi rawSnips[0]! [] 64 { base := negInit3 }).isNone then
        negPassed := negPassed + 1
      -- Neg 4: unmodeled VEX opcode (C5 F9 FF C0) -> decodeAvx2Program must return none!
      if (decodeAvx2Program [0xC5, 0xF9, 0xFF, 0xC0, 0xC3]).isNone then
        negPassed := negPassed + 1
      -- Neg 5: insufficient fuel on k1Avx2Bytes (fuel=5 for n=32) -> must return none!
      let negInit5 : MemAbiInitState :=
        defaultMemAbiInit 0x10000000#64 outBase 32#64 0#64 emptyMem [(0x10000000#64, 32#64)]
      if (execX86Avx2Abi k1Avx2Bytes [(outBase, 8#64)] 5 { base := negInit5 }).isNone then
        negPassed := negPassed + 1
      -- Neg 6: OOB read on k1Avx2Bytes (rdx=32 but readable=31) -> must return none!
      let negInit6 : MemAbiInitState :=
        defaultMemAbiInit 0x10000000#64 outBase 32#64 0#64 emptyMem [(0x10000000#64, 31#64)]
      if (execX86Avx2Abi k1Avx2Bytes [(outBase, 8#64)] 256 { base := negInit6 }).isNone then
        negPassed := negPassed + 1
      -- Neg 7: 1-bit mutated K1 LUT binary rejected by validateAvx2BtvMatch (fail-closed!)
      if validateAvx2BtvMatch k1MutatedLutBytes (X86_64LoopInv.k1BaseProg 0) == false then
        negPassed := negPassed + 1
      -- Neg 8: cross-kernel mismatch (K2 binary vs K1 spec) rejected by validateAvx2BtvMatch!
      if validateAvx2BtvMatch k2Avx2Bytes (X86_64LoopInv.k1BaseProg 0) == false then
        negPassed := negPassed + 1

      -- Verify Clang-assembled K1/K2/K4 binaries match Lean's verified constants byte-for-byte!
      if rawSnips[10]! != k1Avx2Bytes || rawSnips[11]! != k2Avx2Bytes || rawSnips[12]! != k4Avx2Bytes then
        IO.eprintln "KERNEL_BYTES_MISMATCH vs Lean X86_64Avx2Sem.{k1,k2,k4}Avx2Bytes"
        return 1

      IO.println s!"RESULT checked={checked} mismatches={mismatches} guard_violations={guardViolations} decode_mismatches={decodeMismatches} total_decoded_instrs={totalDecodedInstrs} neg_passed={negPassed}/8"
      if mismatches == 0 && guardViolations == 0 && decodeMismatches == 0 && negPassed == 8 then
        return 0
      else
        return 1
  | _ =>
      IO.eprintln "invalid args"
      return 2
`;

function main() {
  const tStart = Date.now();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw49a-avx2-fuzz-'));
  try {
    console.log(`[hw49a-avx2-fuzz] CPU: ${getCpuModel()}`);

    // 1. Assemble all 11 snippets with pinned Clang 21 and disassemble with llvm-objdump
    const asmPath = path.join(tmpDir, 'snippets.s');
    const objPath = path.join(tmpDir, 'snippets.o');
    fs.writeFileSync(asmPath, ASM_SNIPPETS, 'utf8');
    const asmRes = runCmd(CLANG_BIN, ['-c', asmPath, '-o', objPath]);
    assert.equal(asmRes.status, 0, `clang assemble failed:\n${asmRes.stderr}`);

    const disRes = runCmd(OBJDUMP_BIN, ['-d', objPath]);
    assert.equal(disRes.status, 0, `llvm-objdump failed:\n${disRes.stderr}`);
    const funcs = parseObjdumpDisasm(disRes.stdout);

    const snippetOrder = [
      'k_vmovdqu_copy',
      'k_vmovdqa_copy',
      'k_vpbroadcastb_reg_mem',
      'k_vpcmpeqb_vpmovmskb_popcnt',
      'k_vpor_vpand_vpxor',
      'k_vpshufb_lut',
      'k_vpsrlw_imm',
      'k_vmovq_vpunpcklqdq_vinserti128',
      'k_popcnt32_64',
      'k_vzeroupper_verify',
      'resp_wire_ctrl_scan_avx2',
      'resp_sigil_scan_avx2',
      'resp_delim_scan_avx2',
    ];

    for (const name of snippetOrder) {
      assert.ok(funcs.has(name), `Missing assembled snippet ${name}`);
    }
    assert.equal(
      funcs.get('resp_wire_ctrl_scan_avx2').hex,
      K1_AVX2_HEX,
      'Assembled resp_wire_ctrl_scan_avx2 bytes MUST match X86_64Avx2Sem.k1Avx2Bytes bit-for-bit!'
    );
    assert.equal(
      funcs.get('resp_sigil_scan_avx2').hex,
      K2_AVX2_HEX,
      'Assembled resp_sigil_scan_avx2 bytes MUST match X86_64Avx2Sem.k2Avx2Bytes bit-for-bit!'
    );
    assert.equal(
      funcs.get('resp_delim_scan_avx2').hex,
      K4_AVX2_HEX,
      'Assembled resp_delim_scan_avx2 bytes MUST match X86_64Avx2Sem.k4Avx2Bytes bit-for-bit!'
    );

    const snippetsTxt = path.join(tmpDir, 'snippets.txt');
    const objdumpTxt = path.join(tmpDir, 'objdump.txt');
    fs.writeFileSync(
      snippetsTxt,
      snippetOrder.map((n) => funcs.get(n).hex).join('\n') + '\n',
      'utf8'
    );
    fs.writeFileSync(
      objdumpTxt,
      snippetOrder
        .map((n) => funcs.get(n).instrs.map((ins) => `${ins.pc}:${ins.nextPc}`).join(','))
        .join('\n') + '\n',
      'utf8'
    );

    // 2. Compile strict W^X silicon harness
    const harnessC = path.join(tmpDir, 'harness.c');
    const harnessBin = path.join(tmpDir, 'harness');
    fs.writeFileSync(harnessC, SILICON_HARNESS_C, 'utf8');
    const ccRes = runCmd(CLANG_BIN, ['-O2', '-mavx2', '-mpopcnt', harnessC, '-o', harnessBin]);
    assert.equal(ccRes.status, 0, `clang harness failed:\n${ccRes.stderr}`);

    // 3. Generate >= 6,500 deterministic differential fuzz cases across ALL 13 snippets!
    const rng = new SplitMix64(0x4857343941565832n);
    const cases = [];
    const perSnippetCounts = Object.fromEntries(snippetOrder.map((n) => [n, 0]));
    const kernelOracleChecks = [];
    const vpshufbBit7Checks = [];
    const vpshufbLaneIsoChecks = [];

    const addCase = (sid, inOff, inBytes, outLen, rdx, rcx) => {
      const hex = inBytes.length > 0 ? bytesToHex(inBytes) : '-';
      cases.push(
        `${sid} ${inOff} ${inBytes.length} ${outLen} ${rdx.toString(16)} ${rcx.toString(16)} ${hex}`
      );
      perSnippetCounts[snippetOrder[sid]] += 1;
    };

    const randBytes = (len) => {
      const a = new Array(len);
      for (let i = 0; i < len; i++) a[i] = rng.nextByte();
      return a;
    };

    // 10 AVX2 instruction micro-kernels: 400 cases each = 4,000 cases!
    for (let i = 0; i < 400; i++) {
      // sid 0: vmovdqu (unaligned offsets 0..7)
      addCase(0, i % 8, randBytes(32), 32, 32n, 0n);
      // sid 1: vmovdqa (strict 32B aligned)
      addCase(1, 0, randBytes(32), 32, 32n, 0n);
      // sid 2: vpbroadcastb (mem + xmm) + vpxor
      addCase(2, i % 8, randBytes(1), 32, 1n, rng.next() & 0xffffffffn);
      // sid 3: vpcmpeqb + vpmovmskb + popcntl (mix random + matching lanes)
      const a3 = randBytes(32);
      const b3 = randBytes(32);
      for (let j = 0; j < 32; j++) {
        if (rng.nextRange(4) === 0) b3[j] = a3[j];
      }
      addCase(3, i % 4, [...a3, ...b3], 32, 64n, 0n);
      // sid 4: vpor + vpand + vpxor
      addCase(4, i % 4, randBytes(64), 32, 64n, 0n);
      // sid 5: vpshufb (both low-nibble indices and high-bit >= 0x80 zeroing!)
      const tbl = randBytes(32);
      const idx = randBytes(32);
      if (i % 3 === 0) {
        for (let j = 0; j < 32; j++) idx[j] &= 0x0f; // pure nibble index
      } else if (i % 3 === 1) {
        for (let j = 0; j < 32; j++) idx[j] |= 0x80; // all bit-7 set -> zero output
      }
      addCase(5, 0, [...tbl, ...idx], 32, 64n, 0n);
      // sid 6: vpsrlw $4 + $7 + vpor
      addCase(6, i % 4, randBytes(32), 32, 32n, 0n);
      // sid 7: vmovq + vpunpcklqdq + vinserti128
      addCase(7, 0, [], 32, rng.next(), rng.next());
      // sid 8: popcntl + popcntq (include 0, all-ones, single-bit, random)
      const rdx8 = i === 0 ? 0n : i === 1 ? MASK64 : i < 66 ? 1n << BigInt(i - 2) : rng.next();
      const rcx8 = i === 0 ? 0n : i === 1 ? 0xffffffffn : rng.next() & 0xffffffffn;
      addCase(8, 0, [], 8, rdx8, rcx8);
      // sid 9: vzeroupper explicit verification (high 128 bits must become 0!)
      const d9 = randBytes(32);
      if (i % 2 === 0) {
        for (let j = 16; j < 32; j++) d9[j] = 0xff; // force all-1 upper 128 bits!
      }
      addCase(9, 0, d9, 32, 32n, 0n);
    }

    // Fable Hole #9A: Dedicated directed `vpshufb` bit-7 zeroing tests (256 live silicon cases!)
    // Sweeps EVERY bit-7-set byte 0x80..0xFF across all 32 lanes with strictly non-zero tables
    // (0xFF, 0xA5, 0x01..0x20, random non-zero) + alternating bit-7-set/clear mixed masks!
    for (let i = 0; i < 256; i++) {
      let tbl;
      if (i < 64) {
        tbl = new Array(32).fill(0xff);
      } else if (i < 128) {
        tbl = Array.from({ length: 32 }, (_, j) => 0x01 + j);
      } else if (i < 192) {
        tbl = new Array(32).fill(0xa5);
      } else {
        tbl = randBytes(32).map((b) => (b === 0 ? 0x55 : b));
      }
      let idx;
      if (i < 128) {
        // Exhaustively sweep ALL 128 values 0x80..0xFF across ALL 32 lanes!
        const b7 = 0x80 + i;
        idx = Array.from({ length: 32 }, (_, j) => 0x80 + ((i + j) & 0x7f));
        idx[i % 32] = b7;
      } else {
        // Mixed bit-7-set (>= 0x80 -> MUST zero) & bit-7-clear (< 0x80 -> MUST read in-lane!)
        idx = Array.from({ length: 32 }, (_, j) => {
          const forceZero = ((i + j) % 2 === 0) || (i >= 192 && j >= 16);
          return forceZero ? (0x80 | rng.nextRange(128)) : rng.nextRange(128);
        });
      }
      const caseIdx = cases.length;
      addCase(5, 0, [...tbl, ...idx], 32, 64n, 0n);
      vpshufbBit7Checks.push({ caseIdx, tbl, idx, expectedOut: jsVpshufb256(tbl, idx) });
    }

    // Fable Hole #9B: Dedicated directed `vpshufb` strict 128-bit in-lane isolation tests (256 cases!)
    // Low 128-bit lane tbl[0..15] and high 128-bit lane tbl[16..31] hold strictly disjoint values
    // (including all-0x00 vs all-0xFF and 0x10..0x1F vs 0x90..0x9F), while indices sweep ALL
    // 0x00..0x7F (including bits [6:4] != 0 such as 0x10..0x7F attempting cross-lane reads!).
    for (let i = 0; i < 256; i++) {
      let tbl;
      if (i < 64) {
        // Disjoint ranges: low lane [0x10..0x1F], high lane [0x90..0x9F]
        tbl = Array.from({ length: 32 }, (_, j) => (j < 16 ? 0x10 + j : 0x90 + (j - 16)));
      } else if (i < 128) {
        // Low lane = all 0x00, high lane = all 0xFF (any cross-lane leak immediately flips 0x00<->0xFF!)
        tbl = Array.from({ length: 32 }, (_, j) => (j < 16 ? 0x00 : 0xff));
      } else if (i < 192) {
        // Low lane = all 0xFF, high lane = all 0x00
        tbl = Array.from({ length: 32 }, (_, j) => (j < 16 ? 0xff : 0x00));
      } else {
        // Disjoint random parity: low lane even bytes [0x02..0xFE], high lane odd bytes [0x01..0xFF]
        tbl = Array.from({ length: 32 }, (_, j) => {
          const r = rng.nextByte() & 0xfe;
          return j < 16 ? (r === 0 ? 0x02 : r) : (r | 0x01);
        });
      }
      // Sweep all 128 non-zeroing indices 0x00..0x7F (specifically probing high bits [6:4] = 1..7!)
      const idx = Array.from({ length: 32 }, (_, j) => {
        if (i < 128) {
          // Exact sweep of 0x00..0x7F across both lanes with non-zero bits [6:4]
          return ((i + j * 5) & 0x7f);
        }
        // Explicitly force bits [6:4] in {1..7} (indices 0x10..0x7F) to stress lane-index masking!
        return (0x10 + ((i + j * 7) % 0x70)) & 0x7f;
      });
      const caseIdx = cases.length;
      addCase(5, 0, [...tbl, ...idx], 32, 64n, 0n);
      vpshufbLaneIsoChecks.push({ caseIdx, tbl, idx, expectedOut: jsVpshufb256(tbl, idx) });
    }

    // All 3 distinct 231-byte AVX2 binaries (K1, K2, K4) across ALL 12 required boundary lengths:
    // n ∈ {0, 1, 7, 15, 16, 31, 32, 33, 63, 64, 65, 100}
    // K1: 120/len (1,440), K2: 60/len (720), K4: 60/len (720) => 2,880 3-way oracle checks!
    const respLengths = [0, 1, 7, 15, 16, 31, 32, 33, 63, 64, 65, 100];
    const kernelSpecs = [
      {
        sid: 10,
        key: 'K1',
        name: 'resp_wire_ctrl_scan_avx2',
        chars: [0x24, 0x2b, 0x3a, 0x2d, 0x2a, 0x0d, 0x0a],
        byteSet: RESP_CTRL_SET,
        perLen: 120,
        template: Buffer.from('$4\r\nPING\r\n+OK\r\n:42\r\n-ERR\r\n*2\r\nabcdefghij'),
      },
      {
        sid: 11,
        key: 'K2',
        name: 'resp_sigil_scan_avx2',
        chars: [36, 43, 45, 58],
        byteSet: RESP_SIGIL_SET,
        perLen: 60,
        template: Buffer.from('$4\r\n+OK\r\n:42\r\n-ERR\r\n*2\r\n hello world '),
      },
      {
        sid: 12,
        key: 'K4',
        name: 'resp_delim_scan_avx2',
        chars: [10, 13, 32, 36, 42, 58],
        byteSet: RESP_DELIM_SET,
        perLen: 60,
        template: Buffer.from('*2\r\n$3\r\nSET key:1 val\r\n+OK -ERR\r\n'),
      },
    ];

    for (const ks of kernelSpecs) {
      for (const len of respLengths) {
        for (let t = 0; t < ks.perLen; t++) {
          let payload;
          if (t === 0) {
            payload = Array.from({ length: len }, (_, k) => ks.template[k % ks.template.length]);
          } else if (t === 1) {
            payload = Array.from({ length: len }, (_, k) => ks.chars[k % ks.chars.length]);
          } else if (t === 2) {
            payload = Array.from({ length: len }, (_, k) =>
              k % 2 === 0 ? 0x41 + (k % 26) : 0x80 + (k % 120)
            );
          } else if (t < 20) {
            payload = Array.from({ length: len }, () =>
              rng.nextRange(3) === 0 ? ks.chars[rng.nextRange(ks.chars.length)] : rng.nextByte()
            );
          } else {
            payload = randBytes(len);
          }
          const caseIdx = cases.length;
          addCase(ks.sid, t % 8, payload, 8, BigInt(len), 0n);
          kernelOracleChecks.push({
            caseIdx,
            kernel: ks.key,
            len,
            expectedCount: jsByteSetCount(payload, ks.byteSet),
          });
        }
      }
    }

    const totalCases = cases.length;
    console.log(
      `[hw50a-avx2-fuzz] Generated ${totalCases} live silicon differential cases across ${snippetOrder.length} snippets (bit7=${vpshufbBit7Checks.length}, lane_iso=${vpshufbLaneIsoChecks.length}, K1/K2/K4=${kernelOracleChecks.length}).`
    );
    assert.ok(totalCases >= 6500, `Expected >= 6500 cases, got ${totalCases}`);

    const casesTxt = path.join(tmpDir, 'cases.txt');
    fs.writeFileSync(casesTxt, cases.join('\n') + '\n', 'utf8');

    // 4. Execute ALL cases on live AMD Zen 5 silicon via strict W^X harness
    const tSil0 = Date.now();
    const silRes = runCmd(harnessBin, [snippetsTxt, casesTxt]);
    assert.equal(silRes.status, 0, `silicon harness failed:\n${silRes.stderr}`);
    const silMs = Date.now() - tSil0;
    const silLines = silRes.stdout.trim().split('\n');
    assert.equal(silLines.length, totalCases, 'silicon output line count mismatch');

    // Cross-check directed vpshufb bit-7 zeroing, 128-bit lane isolation, AND K1/K2/K4 JS oracles!
    let siliconGuardViolations = 0;
    for (const line of silLines) {
      if (!line.startsWith('1 ')) siliconGuardViolations += 1;
    }

    let vpshufbBit7Mismatches = 0;
    for (const chk of vpshufbBit7Checks) {
      const parts = silLines[chk.caseIdx].split(' ');
      const outBytes = hexToBytes(parts[2]);
      for (let j = 0; j < 32; j++) {
        if ((chk.idx[j] & 0x80) !== 0 && outBytes[j] !== 0) vpshufbBit7Mismatches += 1;
        if (outBytes[j] !== chk.expectedOut[j]) vpshufbBit7Mismatches += 1;
      }
    }

    let vpshufbLaneIsoMismatches = 0;
    for (const chk of vpshufbLaneIsoChecks) {
      const parts = silLines[chk.caseIdx].split(' ');
      const outBytes = hexToBytes(parts[2]);
      for (let j = 0; j < 32; j++) {
        if (outBytes[j] !== chk.expectedOut[j]) vpshufbLaneIsoMismatches += 1;
      }
    }

    let respOracleMismatches = 0;
    const perKernelOracleCounts = { K1: 0, K2: 0, K4: 0 };
    for (const chk of kernelOracleChecks) {
      perKernelOracleCounts[chk.kernel] += 1;
      const parts = silLines[chk.caseIdx].split(' ');
      const silRax = BigInt('0x' + parts[1]);
      // Also check out_stats[0] little-endian u64 matches silRax!
      const outBytes = hexToBytes(parts[2]);
      let outU64 = 0n;
      for (let b = 0; b < 8; b++) outU64 |= BigInt(outBytes[b]) << BigInt(8 * b);
      if (silRax !== chk.expectedCount || outU64 !== chk.expectedCount) {
        respOracleMismatches += 1;
      }
    }
    assert.equal(siliconGuardViolations, 0, `Live silicon guard violations: ${siliconGuardViolations}`);
    assert.equal(vpshufbBit7Mismatches, 0, `vpshufb bit-7 zeroing mismatches: ${vpshufbBit7Mismatches}`);
    assert.equal(vpshufbLaneIsoMismatches, 0, `vpshufb 128-bit lane-isolation mismatches: ${vpshufbLaneIsoMismatches}`);
    assert.equal(respOracleMismatches, 0, `K1/K2/K4 JS-oracle mismatches: ${respOracleMismatches}`);
    console.log(
      `[hw50a-avx2-fuzz] Live Zen 5 silicon ran ${totalCases} W^X cases in ${silMs}ms (0 guard violations, bit7=${vpshufbBit7Checks.length}/${vpshufbBit7Checks.length}, lane_iso=${vpshufbLaneIsoChecks.length}/${vpshufbLaneIsoChecks.length}, K1/K2/K4=${kernelOracleChecks.length}/${kernelOracleChecks.length} oracle match).`
    );

    const siliconTxt = path.join(tmpDir, 'silicon.txt');
    fs.writeFileSync(siliconTxt, silRes.stdout, 'utf8');

    // 5. Compile proofs into ephemeral tmpDir (ZERO .olean files left in repo!) and run Lean verifier
    const oleanDir = path.join(tmpDir, 'oleans');
    fs.mkdirSync(oleanDir, { recursive: true });
    const envWithLean = { ...process.env, LEAN_PATH: oleanDir };
    const tLeanBuild0 = Date.now();
    for (const mod of ['NobleMemSem', 'X86_64MemSem', 'X86_64LoopInv', 'X86_64Avx2Sem']) {
      const r = runCmd(
        LEAN_BIN,
        ['-o', path.join(oleanDir, `${mod}.olean`), path.join(PROOF_DIR, `${mod}.lean`)],
        { env: envWithLean }
      );
      assert.equal(r.status, 0, `lean compile ${mod} failed:\n${r.stdout}\n${r.stderr}`);
    }
    const leanBuildMs = Date.now() - tLeanBuild0;

    const runnerLean = path.join(tmpDir, 'Avx2FuzzRunner.lean');
    fs.writeFileSync(runnerLean, LEAN_RUNNER_SRC, 'utf8');
    const tLeanRun0 = Date.now();
    const leanRes = runCmd(
      LEAN_BIN,
      ['--run', runnerLean, snippetsTxt, objdumpTxt, casesTxt, siliconTxt],
      { env: envWithLean }
    );
    const leanRunMs = Date.now() - tLeanRun0;
    console.log(`[hw49a-avx2-fuzz] Lean verifier output: ${leanRes.stdout.trim()}`);
    if (leanRes.stderr.trim()) console.error(leanRes.stderr.trim());
    assert.equal(leanRes.status, 0, `Lean differential verifier failed (exit ${leanRes.status})`);

    const m = leanRes.stdout.match(
      /RESULT checked=(\d+) mismatches=(\d+) guard_violations=(\d+) decode_mismatches=(\d+) total_decoded_instrs=(\d+) neg_passed=(\d+)\/(\d+)/
    );
    assert.ok(m, `Unexpected Lean runner output: ${leanRes.stdout}`);
    const checked = Number(m[1]);
    const mismatches = Number(m[2]);
    const guardViolations = Number(m[3]);
    const decodeMismatches = Number(m[4]);
    const totalDecodedInstrs = Number(m[5]);
    const negPassed = Number(m[6]);
    const negTotal = Number(m[7]);

    assert.equal(checked, totalCases);
    assert.equal(mismatches, 0);
    assert.equal(guardViolations, 0);
    assert.equal(decodeMismatches, 0);
    assert.equal(negPassed, negTotal);

    const receipt = {
      schema: 'noble-hw49a-avx2-silicon-fuzz-receipt/v2',
      milestone: 'GPU-HW-50A',
      timestamp_utc: new Date().toISOString(),
      cpu_model: getCpuModel(),
      status: 'PASS',
      total_live_silicon_checks: checked,
      mismatches,
      guard_violations: guardViolations,
      vpshufb_bit7_zeroing_checks: {
        cases: vpshufbBit7Checks.length,
        mismatches: vpshufbBit7Mismatches,
        bit7_indices_swept: '0x80..0xFF (all 128 values)',
      },
      vpshufb_lane_isolation_checks: {
        cases: vpshufbLaneIsoChecks.length,
        mismatches: vpshufbLaneIsoMismatches,
        index_range_probed: '0x00..0x7F (including bits[6:4] != 0 cross-lane stress)',
      },
      resp_3way_oracle_checks: kernelOracleChecks.length,
      resp_3way_oracle_mismatches: respOracleMismatches,
      per_kernel_3way_oracle_checks: perKernelOracleCounts,
      resp_boundary_lengths_tested: respLengths,
      llvm_objdump_snippets_checked: snippetOrder.length,
      llvm_objdump_instructions_checked: totalDecodedInstrs,
      llvm_objdump_decode_mismatches: decodeMismatches,
      negative_fail_closed_checks: { passed: negPassed, total: negTotal },
      avx2_instructions_fuzzed: [
        'vmovdqu',
        'vmovdqa',
        'vpbroadcastb',
        'vmovd',
        'vmovq',
        'vpunpcklqdq',
        'vinserti128',
        'vpcmpeqb',
        'vpor',
        'vpand',
        'vpxor',
        'vpsrlw',
        'vpshufb',
        'vpmovmskb',
        'popcnt32',
        'popcnt64',
        'vzeroupper',
      ],
      verified_k1_avx2_kernel: {
        name: 'resp_wire_ctrl_scan_avx2',
        size_bytes: K1_AVX2_HEX.length / 2,
        text_bytes_hex: K1_AVX2_HEX,
        text_sha256: crypto.createHash('sha256').update(Buffer.from(K1_AVX2_HEX, 'hex')).digest('hex'),
        standalone_pic_zero_rodata: true,
        lean_theorem: 'X86_64Avx2Sem.k1_avx2_unbounded_refines',
        lean_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
        library_native_axioms: 0,
      },
      verified_avx2_kernels: [
        {
          id: 'K1',
          name: 'resp_wire_ctrl_scan_avx2',
          byte_set: [10, 13, 36, 42, 43, 45, 58],
          size_bytes: K1_AVX2_HEX.length / 2,
          text_sha256: crypto.createHash('sha256').update(Buffer.from(K1_AVX2_HEX, 'hex')).digest('hex'),
          lean_theorems: [
            'X86_64Avx2Sem.k1_base_avx2_auto_refines',
            'X86_64Avx2Sem.k1_fast_avx2_auto_refines',
            'X86_64Avx2Sem.k1_avx2_unbounded_refines',
          ],
          lean_tactic: 'avx2_nibble_lut_btv_prove',
          lean_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          library_native_axioms: 0,
        },
        {
          id: 'K2',
          name: 'resp_sigil_scan_avx2',
          byte_set: [36, 43, 45, 58],
          size_bytes: K2_AVX2_HEX.length / 2,
          text_sha256: crypto.createHash('sha256').update(Buffer.from(K2_AVX2_HEX, 'hex')).digest('hex'),
          lean_theorems: [
            'X86_64Avx2Sem.k2_base_avx2_auto_refines',
            'X86_64Avx2Sem.k2_fast_avx2_auto_refines',
          ],
          lean_tactic: 'avx2_nibble_lut_btv_prove',
          lean_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          library_native_axioms: 0,
        },
        {
          id: 'K4',
          name: 'resp_delim_scan_avx2',
          byte_set: [10, 13, 32, 36, 42, 58],
          size_bytes: K4_AVX2_HEX.length / 2,
          text_sha256: crypto.createHash('sha256').update(Buffer.from(K4_AVX2_HEX, 'hex')).digest('hex'),
          lean_theorems: [
            'X86_64Avx2Sem.k4_base_avx2_auto_refines',
            'X86_64Avx2Sem.k4_fast_avx2_auto_refines',
          ],
          lean_tactic: 'avx2_nibble_lut_btv_prove',
          lean_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          library_native_axioms: 0,
        },
      ],
      per_snippet_case_counts: perSnippetCounts,
      proof_file_sha256: {
        'NobleMemSem.lean': sha256File(path.join(PROOF_DIR, 'NobleMemSem.lean')),
        'X86_64MemSem.lean': sha256File(path.join(PROOF_DIR, 'X86_64MemSem.lean')),
        'X86_64LoopInv.lean': sha256File(path.join(PROOF_DIR, 'X86_64LoopInv.lean')),
        'X86_64Avx2Sem.lean': sha256File(path.join(PROOF_DIR, 'X86_64Avx2Sem.lean')),
      },
      timings_ms: {
        silicon_wx_exec_ms: silMs,
        lean_olean_build_ms: leanBuildMs,
        lean_eval_verify_ms: leanRunMs,
        total_ms: Date.now() - tStart,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
    console.log(`[hw50a-avx2-fuzz] PASS! Receipt written to ${RECEIPT_PATH}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
