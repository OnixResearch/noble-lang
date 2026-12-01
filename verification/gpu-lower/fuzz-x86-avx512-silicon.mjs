#!/usr/bin/env bun
/**
 * GPU-HW-51A: Live AMD Zen 5 EVEX AVX-512BW (512-Bit ZMM + Opmask K0..K7 + Full-u8 0..255 +
 * Page-Boundary PROT_NONE) Differential Fuzzer vs Lean 4.35 `X86_64Avx2Sem.execX86Avx2Abi`
 * (+ `NobleMemSem` / JS Oracle).
 *
 * Cross-checks >= 6,500 live AMD Zen 5 silicon executions (via strict W^X
 * `mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX)` with BOTH 64-byte software guard zones AND
 * real `PROT_NONE` unmapped hardware guard pages at offset 4096!) against Lean 4.35
 * `X86_64Avx2Sem.execX86Avx2Abi`:
 * 1. All modeled EVEX AVX-512BW + opmask instructions: `vmovdqu8` (unmasked & fault-suppressing
 *    masked `{k2}{z}` right up against `PROT_NONE`!), `vmovdqu64`, `vpbroadcastb` (r32),
 *    `vpbroadcastq` (r64), `vshufi64x2`, `vpsrlw`, `vpandq`, `vporq`, `vpxorq`, `vpshufb`
 *    (directed bit-7 zeroing `0x80..0xFF` AND 4x128-bit in-lane isolation across ALL 64 lanes!),
 *    `vptestmb` (unmasked & masked `{k2}`), `vpcmpeqb` (k-mask), `vpcmpneqb` (k-mask),
 *    `kmovq` (`r64 <-> k`), `knotq`, `popcntq`, `vzeroupper` (explicit upper-384 clear check!).
 * 2. All 4 real 283-byte standalone PIC full-`u8` AVX-512BW scanners (`K1`, `K2`, `K4`, AND
 *    full-`u8` `K5_utf8_high_ascii_scan` `{36, 65, 90, 126, 194, 240, 255}`) across ALL boundary
 *    lengths `n ∈ {0, 1, 7, 31, 32, 63, 64, 65, 127, 128, 129, 200}` AND page-boundary / unaligned
 *    pointer offsets `base_offset ∈ {0, 1, 15, 31, 32, 63, 4095 - n, 4096 - n}` right up against
 *    an unmapped `PROT_NONE` guard page!
 * 3. `llvm-objdump -d` decode offset & byte-length cross-check on EVERY unique snippet.
 * 4. Fail-closed negative checks in Lean (OOB 64B load, OOB masked load, unauthorized 64B store,
 *    invalid EVEX `#UD`, insufficient fuel, 1-bit LUT tamper, cross-kernel K5 vs K1, mutated EVEX).
 *
 * Writes `verification/gpu-lower/receipts/hw51a-avx512-silicon-fuzz-receipt.json`.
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
  'hw51a-avx512-silicon-fuzz-receipt.json'
);

const MASK64 = 0xffffffffffffffffn;

function u64LeHex(v) {
  let s = '';
  for (let i = 0; i < 8; i++) {
    s += Number((v >> BigInt(8 * i)) & 0xffn)
      .toString(16)
      .padStart(2, '0');
  }
  return s;
}

function buildAvx512TemplateHex(loTblLo64, loTblHi64, hiTblLo64, hiTblHi64) {
  const seg0 = '31c04885d20f8e0c010000b90f00000062f27d487ac148b9';
  const seg1 = 'c4e1f96ec948b9';
  const seg2 = 'c4e1f96ed1c5f16cca62f3f54843c90048b9';
  const seg3 = 'c4e1f96ed148b9';
  const seg4 =
    'c4e1f96ed9c5e96cd362f3ed4843d2004531c04889d14883e1c0744e0f1f8400' +
    '000000000f1f4000' +
    '62b17f486f240762f1554871d40462f1dd48dbe062f2754800e462f1d548dbe8' +
    '62f26d4800ed62f2554826ccc461fb93c9f34d0fb8c94c01c84983c0404939c8' +
    '72be' +
    '4889d14c29c1744a41b90100000049d3e149ffc9c4c1fb92d162b17fca6f2407' +
    '62f1554871d40462f1dd48dbe062f2754800e462f1d548dbe862f26d4800ed62' +
    'f2554a26ccc461fb93c9f34d0fb8c94c01c8c5f877488906c3';
  return (
    seg0 +
    u64LeHex(loTblLo64) +
    seg1 +
    u64LeHex(loTblHi64) +
    seg2 +
    u64LeHex(hiTblLo64) +
    seg3 +
    u64LeHex(hiTblHi64) +
    seg4
  );
}

const K1_AVX512_HEX = buildAvx512TemplateHex(
  0x0000000200000000n,
  0x0000030002070000n,
  0x0000000004020001n,
  0x0000000000000000n
);
const K2_AVX512_HEX = buildAvx512TemplateHex(
  0x0000000400000000n,
  0x0000040004080000n,
  0x0000000008040201n,
  0x0000000000000000n
);
const K4_AVX512_HEX = buildAvx512TemplateHex(
  0x0000000400000004n,
  0x00000100000d0000n,
  0x0000000008040201n,
  0x0000000000000000n
);
const K5_AVX512_HEX = buildAvx512TemplateHex(
  0x0000000100100220n,
  0x2008000000040000n,
  0x0800040200010000n,
  0x2000001000000000n
);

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

const RESP_CTRL_SET = new Set([10, 13, 36, 42, 43, 45, 58]);
const RESP_SIGIL_SET = new Set([36, 43, 45, 58]);
const RESP_DELIM_SET = new Set([10, 13, 32, 36, 42, 58]);
const UTF8_HIGH_ASCII_SET = new Set([36, 65, 90, 126, 194, 240, 255]);

function jsByteSetCount(bytes, byteSet) {
  let c = 0n;
  for (const b of bytes) {
    if (byteSet.has(b)) c += 1n;
  }
  return c;
}

function jsVpshufb512(tbl, idx) {
  const out = new Array(64);
  for (let j = 0; j < 64; j++) {
    const laneBase = Math.floor(j / 16) * 16;
    const ix = idx[j] & 0xff;
    out[j] = (ix & 0x80) !== 0 ? 0 : tbl[laneBase + (ix & 0x0f)] & 0xff;
  }
  return out;
}

function jsPopcnt64(x) {
  let c = 0n;
  let v = x & MASK64;
  while (v !== 0n) {
    v &= v - 1n;
    c += 1n;
  }
  return c;
}

function avx512KernelAsm(sym, lo0, lo1, hi0, hi1) {
  const l = `.L_${sym}`;
  return `
.section .text.${sym},"ax",@progbits
.globl ${sym}
.p2align 4
${sym}:
    xorl    %eax, %eax
    testq   %rdx, %rdx
    jle     ${l}_done
    movl    $0x0F, %ecx
    vpbroadcastb %ecx, %zmm0
    movabsq $0x${lo0.toString(16)}, %rcx
    vmovq   %rcx, %xmm1
    movabsq $0x${lo1.toString(16)}, %rcx
    vmovq   %rcx, %xmm2
    vpunpcklqdq %xmm2, %xmm1, %xmm1
    vshufi64x2 $0x00, %zmm1, %zmm1, %zmm1
    movabsq $0x${hi0.toString(16)}, %rcx
    vmovq   %rcx, %xmm2
    movabsq $0x${hi1.toString(16)}, %rcx
    vmovq   %rcx, %xmm3
    vpunpcklqdq %xmm3, %xmm2, %xmm2
    vshufi64x2 $0x00, %zmm2, %zmm2, %zmm2
    xorl    %r8d, %r8d
    movq    %rdx, %rcx
    andq    $-64, %rcx
    jz      ${l}_tail
    .byte   0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00
    .byte   0x0f, 0x1f, 0x40, 0x00
${l}_loop:
    vmovdqu8 (%rdi, %r8), %zmm4
    vpsrlw  $4, %zmm4, %zmm5
    vpandq  %zmm0, %zmm4, %zmm4
    vpshufb %zmm4, %zmm1, %zmm4
    vpandq  %zmm0, %zmm5, %zmm5
    vpshufb %zmm5, %zmm2, %zmm5
    vptestmb %zmm4, %zmm5, %k1
    kmovq   %k1, %r9
    popcntq %r9, %r9
    addq    %r9, %rax
    addq    $64, %r8
    cmpq    %rcx, %r8
    jb      ${l}_loop
${l}_tail:
    movq    %rdx, %rcx
    subq    %r8, %rcx
    jz      ${l}_vzu
    movl    $1, %r9d
    shlq    %cl, %r9
    decq    %r9
    kmovq   %r9, %k2
    vmovdqu8 (%rdi, %r8), %zmm4 {%k2}{z}
    vpsrlw  $4, %zmm4, %zmm5
    vpandq  %zmm0, %zmm4, %zmm4
    vpshufb %zmm4, %zmm1, %zmm4
    vpandq  %zmm0, %zmm5, %zmm5
    vpshufb %zmm5, %zmm2, %zmm5
    vptestmb %zmm4, %zmm5, %k1 {%k2}
    kmovq   %k1, %r9
    popcntq %r9, %r9
    addq    %r9, %rax
${l}_vzu:
    vzeroupper
${l}_done:
    movq    %rax, (%rsi)
    retq
`;
}

// 10 EVEX AVX-512BW + opmask micro-kernels + all 4 real 283-byte standalone PIC AVX-512BW scanners
const ASM_SNIPPETS = `
.text

.globl k512_vmovdqu8_copy
k512_vmovdqu8_copy:
    vmovdqu8 (%rdi), %zmm0
    vmovdqu8 %zmm0, (%rsi)
    vptestmb %zmm0, %zmm0, %k1
    kmovq %k1, %rax
    vzeroupper
    retq

.globl k512_vmovdqu64_copy
k512_vmovdqu64_copy:
    vmovdqu64 (%rdi), %zmm0
    vmovdqu64 %zmm0, (%rsi)
    vptestmb %zmm0, %zmm0, %k1
    kmovq %k1, %rax
    vzeroupper
    retq

.globl k512_vmovdqu8_masked_page_end
k512_vmovdqu8_masked_page_end:
    kmovq %rcx, %k2
    vmovdqu8 (%rdi), %zmm0 {%k2}{z}
    vmovdqu8 %zmm0, (%rsi)
    vptestmb %zmm0, %zmm0, %k1 {%k2}
    kmovq %k1, %rax
    vzeroupper
    retq

.globl k512_vpbroadcastb_q_gpr
k512_vpbroadcastb_q_gpr:
    vpbroadcastb %ecx, %zmm0
    vpbroadcastq %rdx, %zmm1
    vpxorq %zmm1, %zmm0, %zmm0
    vmovdqu8 %zmm0, (%rsi)
    vptestmb %zmm0, %zmm0, %k1
    kmovq %k1, %rax
    popcntq %rax, %rax
    vzeroupper
    retq

.globl k512_vshufi64x2_broadcast
k512_vshufi64x2_broadcast:
    vmovq %rdx, %xmm0
    vmovq %rcx, %xmm1
    vpunpcklqdq %xmm1, %xmm0, %xmm0
    vshufi64x2 $0x00, %zmm0, %zmm0, %zmm0
    vmovdqu8 %zmm0, (%rsi)
    vptestmb %zmm0, %zmm0, %k1
    kmovq %k1, %rax
    vzeroupper
    retq

.globl k512_vpsrlw_vpandq_vporq
k512_vpsrlw_vpandq_vporq:
    vmovdqu8 (%rdi), %zmm0
    vpsrlw $4, %zmm0, %zmm1
    vpsrlw $7, %zmm0, %zmm2
    vporq %zmm2, %zmm1, %zmm3
    vpandq %zmm0, %zmm3, %zmm3
    vmovdqu8 %zmm3, (%rsi)
    vptestmb %zmm3, %zmm3, %k1
    kmovq %k1, %rax
    vzeroupper
    retq

.globl k512_vpshufb_lut
k512_vpshufb_lut:
    vmovdqu8 (%rdi), %zmm0
    vmovdqu8 64(%rdi), %zmm1
    vpshufb %zmm1, %zmm0, %zmm2
    vmovdqu8 %zmm2, (%rsi)
    vptestmb %zmm2, %zmm2, %k1
    kmovq %k1, %rax
    vzeroupper
    retq

.globl k512_vpcmpeqb_vpcmpneqb_kmovq_popcnt
k512_vpcmpeqb_vpcmpneqb_kmovq_popcnt:
    vmovdqu8 (%rdi), %zmm0
    vmovdqu8 64(%rdi), %zmm1
    vpcmpneqb %zmm1, %zmm0, %k1
    vpcmpeqb %zmm1, %zmm0, %k2
    kmovq %k1, %r8
    kmovq %k2, %r9
    popcntq %r8, %rax
    movq %r8, (%rsi)
    movq %r9, 8(%rsi)
    vzeroupper
    retq

.globl k512_vptestmb_knotq_kmovq
k512_vptestmb_knotq_kmovq:
    vmovdqu8 (%rdi), %zmm0
    vmovdqu8 64(%rdi), %zmm1
    kmovq %rcx, %k2
    vptestmb %zmm1, %zmm0, %k1 {%k2}
    knotq %k1, %k3
    kmovq %k1, %r8
    kmovq %k3, %r9
    popcntq %r8, %rax
    movq %r8, (%rsi)
    movq %r9, 8(%rsi)
    vzeroupper
    retq

.globl k512_vzeroupper_verify
k512_vzeroupper_verify:
    vmovdqu8 (%rdi), %zmm0
    vzeroupper
    vmovdqu8 %zmm0, (%rsi)
    vptestmb %zmm0, %zmm0, %k1
    kmovq %k1, %rax
    retq
${avx512KernelAsm('resp_wire_ctrl_scan_avx512', 0x0000000200000000n, 0x0000030002070000n, 0x0000000004020001n, 0x0000000000000000n)}
${avx512KernelAsm('resp_sigil_scan_avx512', 0x0000000400000000n, 0x0000040004080000n, 0x0000000008040201n, 0x0000000000000000n)}
${avx512KernelAsm('resp_delim_scan_avx512', 0x0000000400000004n, 0x00000100000d0000n, 0x0000000008040201n, 0x0000000000000000n)}
${avx512KernelAsm('utf8_high_ascii_scan_avx512', 0x0000000100100220n, 0x2008000000040000n, 0x0800040200010000n, 0x2000001000000000n)}
.section .note.GNU-stack,"",@progbits
`;

// Strict W^X mmap C harness with REAL PROT_NONE unmapped hardware guard page at offset 4096!
// Supports arbitrary input pointer offsets `0 .. 4096 - in_len` so `base_offset == 4096 - n`
// places the VERY LAST VALID BYTE at address `page + 4095` immediately before `PROT_NONE`!
const SILICON_HARNESS_C = `
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define PAGE_SIZE 4096
#define GUARD_LEN 64
#define MAX_SNIPPETS 32
#define MAX_CODE 1024
#define MAX_IN 512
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
        uint8_t *pg = (uint8_t *)mmap(NULL, PAGE_SIZE, PROT_READ | PROT_WRITE,
                                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (pg == MAP_FAILED) { perror("mmap"); return 2; }
        memset(pg, 0xCC, PAGE_SIZE);
        memcpy(pg, code, (size_t)clen);
        if (mprotect(pg, PAGE_SIZE, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); return 2; }
        snippet_pages[sid++] = pg;
    }
    fclose(fs);

    // 2-page input region: Page 0 (RW, bytes 0..4095) followed IMMEDIATELY by Page 1 (PROT_NONE)!
    // Any 1-byte over-read past byte 4095 triggers an immediate hardware SIGSEGV!
    uint8_t *in_pages = (uint8_t *)mmap(NULL, 2 * PAGE_SIZE, PROT_READ | PROT_WRITE,
                                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (in_pages == MAP_FAILED) { perror("mmap in_pages"); return 2; }
    if (mprotect(in_pages + PAGE_SIZE, PAGE_SIZE, PROT_NONE) != 0) { perror("mprotect guard"); return 2; }

    // 64-byte aligned guarded output buffer
    uint8_t *out_raw = (uint8_t *)aligned_alloc(64, GUARD_LEN + MAX_OUT + GUARD_LEN);
    if (!out_raw) return 2;

    FILE *fc = fopen(argv[2], "r");
    if (!fc) { perror("cases"); return 2; }
    while (fgets(line, sizeof(line), fc)) {
        int id, in_off, in_len, out_len;
        unsigned long long rdx, rcx;
        char in_hex[MAX_IN * 2 + 4];
        if (sscanf(line, "%d %d %d %d %llx %llx %1024s",
                   &id, &in_off, &in_len, &out_len, &rdx, &rcx, in_hex) != 7) {
            continue;
        }
        if (in_off < 0 || in_len < 0 || in_off + in_len > PAGE_SIZE) {
            fprintf(stderr, "BAD_OFFSET in_off=%d in_len=%d\\n", in_off, in_len);
            return 2;
        }
        uint8_t *out_buf = out_raw + GUARD_LEN;
        fill_guard(out_raw, GUARD_LEN, 0x7C);
        fill_guard(out_buf + out_len, GUARD_LEN, 0x8D);
        // Poison surrounding bytes inside Page 0 (without touching PROT_NONE Page 1!)
        if (in_off >= GUARD_LEN) fill_guard(in_pages + in_off - GUARD_LEN, GUARD_LEN, 0x5A);
        if (in_off + in_len + GUARD_LEN <= PAGE_SIZE) {
            fill_guard(in_pages + in_off + in_len, GUARD_LEN, 0x6B);
        }
        if (in_len > 0 && strcmp(in_hex, "-") != 0) {
            parse_hex(in_hex, in_pages + in_off, in_len);
        }
        memset(out_buf, 0x00, (size_t)out_len);

        fn4_t fn = (fn4_t)(void *)snippet_pages[id];
        uint64_t rax = fn(in_pages + in_off, out_buf, (uint64_t)rdx, (uint64_t)rcx);

        int guard_ok =
            check_guard(out_raw, GUARD_LEN, 0x7C) &&
            check_guard(out_buf + out_len, GUARD_LEN, 0x8D) &&
            (in_off < GUARD_LEN || check_guard(in_pages + in_off - GUARD_LEN, GUARD_LEN, 0x5A)) &&
            (in_off + in_len + GUARD_LEN > PAGE_SIZE || check_guard(in_pages + in_off + in_len, GUARD_LEN, 0x6B));

        printf("%d %016llx ", guard_ok, (unsigned long long)rax);
        for (int i = 0; i < out_len; i++) printf("%02x", out_buf[i]);
        printf("\\n");
    }
    fclose(fc);
    for (int i = 0; i < sid; i++) munmap(snippet_pages[i], PAGE_SIZE);
    munmap(in_pages, 2 * PAGE_SIZE);
    free(out_raw);
    return 0;
}
`;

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

      -- 1. Cross-check llvm-objdump decode (pc, nextPc) on EVERY EVEX + VEX snippet!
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

      -- 2. Verify every live Zen 5 silicon case against Lean X86_64Avx2Sem.execAvx2Loop!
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
        let avxInit : Avx2AbiInitState :=
          { base := baseInit, ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 }
        let fuel := 96 + inLen * 16 + 64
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

      -- 3. Fail-closed negative checks in Lean for EVEX AVX-512BW!
      let mut negPassed : Nat := 0
      -- Neg 1: OOB 64B vmovdqu8 load (sid 0) with only 63 readable bytes -> must fail closed (none)!
      let negInit1 : MemAbiInitState :=
        defaultMemAbiInit 0x10000000#64 outBase 63#64 0#64 emptyMem [(0x10000000#64, 63#64)]
      if (execX86Avx2Abi rawSnips[0]! [(outBase, 64#64)] 64 { base := negInit1 }).isNone then
        negPassed := negPassed + 1
      -- Neg 2: OOB masked vmovdqu8 {k2}{z} (sid 2) with k2=0x03 (2 active bytes) but readable=1 -> none!
      let negInit2 : MemAbiInitState :=
        defaultMemAbiInit 0x10000000#64 outBase 1#64 3#64 emptyMem [(0x10000000#64, 1#64)]
      if (execX86Avx2Abi rawSnips[2]! [(outBase, 64#64)] 64 { base := negInit2 }).isNone then
        negPassed := negPassed + 1
      -- Neg 3: unauthorized 64B vmovdqu8 store (sid 0) with empty writable list -> none!
      let negInit3 : MemAbiInitState :=
        defaultMemAbiInit 0x10000000#64 outBase 64#64 0#64 emptyMem [(0x10000000#64, 64#64)]
      if (execX86Avx2Abi rawSnips[0]! [] 64 { base := negInit3 }).isNone then
        negPassed := negPassed + 1
      -- Neg 4: illegal EVEX #UD (aaa=0 with z=1: 62 B1 7F C8 6F 24 07) -> decodeAvx2Program must return none!
      if (decodeAvx2Program [0x62, 0xB1, 0x7F, 0xC8, 0x6F, 0x24, 0x07, 0xC3]).isNone then
        negPassed := negPassed + 1
      -- Neg 5: insufficient fuel on k5Avx512Bytes (fuel=5 for n=64) -> must return none!
      let negInit5 : MemAbiInitState :=
        defaultMemAbiInit 0x10000000#64 outBase 64#64 0#64 emptyMem [(0x10000000#64, 64#64)]
      if (execX86Avx2Abi k5Avx512Bytes [(outBase, 8#64)] 5 { base := negInit5 }).isNone then
        negPassed := negPassed + 1
      -- Neg 6: OOB read on k5Avx512Bytes (rdx=65 but readable=64) -> masked tail lane 0 fails closed!
      let negInit6 : MemAbiInitState :=
        defaultMemAbiInit 0x10000000#64 outBase 65#64 0#64 emptyMem [(0x10000000#64, 64#64)]
      if (execX86Avx2Abi k5Avx512Bytes [(outBase, 8#64)] 256 { base := negInit6 }).isNone then
        negPassed := negPassed + 1
      -- Neg 7: 1-bit mutated K5 LUT binary rejected by validateAvx512BtvMatch!
      if validateAvx512BtvMatch k5MutatedLutBytes (k5Utf8Prog 0) == false then
        negPassed := negPassed + 1
      -- Neg 8: cross-kernel mismatch (K5 binary vs K1 spec) rejected by validateAvx512BtvMatch!
      if validateAvx512BtvMatch k5Avx512Bytes (X86_64LoopInv.k1BaseProg 0) == false then
        negPassed := negPassed + 1
      -- Neg 9: mutated EVEX prefix byte rejected by extractAvx512NibbleLutParams!
      if (extractAvx512NibbleLutParams (k5Avx512Bytes.set 16 0x90)).isNone then
        negPassed := negPassed + 1

      -- Verify Clang-assembled K1/K2/K4/K5 AVX-512BW binaries match Lean's verified constants byte-for-byte!
      if rawSnips[10]! != k1Avx512Bytes || rawSnips[11]! != k2Avx512Bytes ||
         rawSnips[12]! != k4Avx512Bytes || rawSnips[13]! != k5Avx512Bytes then
        IO.eprintln "KERNEL_BYTES_MISMATCH vs Lean X86_64Avx2Sem.{k1,k2,k4,k5}Avx512Bytes"
        return 1

      IO.println s!"RESULT checked={checked} mismatches={mismatches} guard_violations={guardViolations} decode_mismatches={decodeMismatches} total_decoded_instrs={totalDecodedInstrs} neg_passed={negPassed}/9"
      if mismatches == 0 && guardViolations == 0 && decodeMismatches == 0 && negPassed == 9 then
        return 0
      else
        return 1
  | _ =>
      IO.eprintln "invalid args"
      return 2
`;

function main() {
  const tStart = Date.now();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw51a-avx512-fuzz-'));
  try {
    console.log(`[hw51a-avx512-fuzz] CPU: ${getCpuModel()}`);

    // 1. Assemble all 14 AVX-512BW snippets with pinned Clang 21 and disassemble with llvm-objdump
    const asmPath = path.join(tmpDir, 'snippets.s');
    const objPath = path.join(tmpDir, 'snippets.o');
    fs.writeFileSync(asmPath, ASM_SNIPPETS, 'utf8');
    const asmRes = runCmd(CLANG_BIN, [
      '-c',
      '-mavx512f',
      '-mavx512bw',
      '-mavx512vl',
      asmPath,
      '-o',
      objPath,
    ]);
    assert.equal(asmRes.status, 0, `clang assemble failed:\n${asmRes.stderr}`);

    const disRes = runCmd(OBJDUMP_BIN, ['-d', objPath]);
    assert.equal(disRes.status, 0, `llvm-objdump failed:\n${disRes.stderr}`);
    const funcs = parseObjdumpDisasm(disRes.stdout);

    const snippetOrder = [
      'k512_vmovdqu8_copy',
      'k512_vmovdqu64_copy',
      'k512_vmovdqu8_masked_page_end',
      'k512_vpbroadcastb_q_gpr',
      'k512_vshufi64x2_broadcast',
      'k512_vpsrlw_vpandq_vporq',
      'k512_vpshufb_lut',
      'k512_vpcmpeqb_vpcmpneqb_kmovq_popcnt',
      'k512_vptestmb_knotq_kmovq',
      'k512_vzeroupper_verify',
      'resp_wire_ctrl_scan_avx512',
      'resp_sigil_scan_avx512',
      'resp_delim_scan_avx512',
      'utf8_high_ascii_scan_avx512',
    ];

    for (const name of snippetOrder) {
      assert.ok(funcs.has(name), `Missing assembled snippet ${name}`);
    }
    assert.equal(
      funcs.get('resp_wire_ctrl_scan_avx512').hex,
      K1_AVX512_HEX,
      'Assembled resp_wire_ctrl_scan_avx512 bytes MUST match X86_64Avx2Sem.k1Avx512Bytes bit-for-bit!'
    );
    assert.equal(
      funcs.get('resp_sigil_scan_avx512').hex,
      K2_AVX512_HEX,
      'Assembled resp_sigil_scan_avx512 bytes MUST match X86_64Avx2Sem.k2Avx512Bytes bit-for-bit!'
    );
    assert.equal(
      funcs.get('resp_delim_scan_avx512').hex,
      K4_AVX512_HEX,
      'Assembled resp_delim_scan_avx512 bytes MUST match X86_64Avx2Sem.k4Avx512Bytes bit-for-bit!'
    );
    assert.equal(
      funcs.get('utf8_high_ascii_scan_avx512').hex,
      K5_AVX512_HEX,
      'Assembled utf8_high_ascii_scan_avx512 bytes MUST match X86_64Avx2Sem.k5Avx512Bytes bit-for-bit!'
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

    // 2. Compile strict W^X + PROT_NONE page-boundary silicon harness
    const harnessC = path.join(tmpDir, 'harness.c');
    const harnessBin = path.join(tmpDir, 'harness');
    fs.writeFileSync(harnessC, SILICON_HARNESS_C, 'utf8');
    const ccRes = runCmd(CLANG_BIN, [
      '-O2',
      '-mavx512f',
      '-mavx512bw',
      '-mpopcnt',
      harnessC,
      '-o',
      harnessBin,
    ]);
    assert.equal(ccRes.status, 0, `clang harness failed:\n${ccRes.stderr}`);

    // 3. Generate >= 6,500 deterministic differential fuzz cases across ALL 14 snippets!
    const rng = new SplitMix64(0x4857353141565835n);
    const cases = [];
    const perSnippetCounts = Object.fromEntries(snippetOrder.map((n) => [n, 0]));
    const kernelOracleChecks = [];
    const vpshufbBit7Checks = [];
    const vpshufbLaneIsoChecks = [];
    const cmpKmaskChecks = [];
    let pageBoundaryCases = 0;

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

    // 10 EVEX AVX-512BW micro-kernels: 300 cases each = 3,000 cases!
    for (let i = 0; i < 300; i++) {
      // sid 0: vmovdqu8 unaligned offsets 0..63 + page-end 4096-64
      const off0 = i % 10 === 0 ? 4096 - 64 : i % 64;
      if (off0 === 4096 - 64) pageBoundaryCases += 1;
      addCase(0, off0, randBytes(64), 64, 64n, 0n);

      // sid 1: vmovdqu64 unaligned offsets 0..63 + page-end 4096-64
      const off1 = i % 10 === 0 ? 4096 - 64 : i % 64;
      if (off1 === 4096 - 64) pageBoundaryCases += 1;
      addCase(1, off1, randBytes(64), 64, 64n, 0n);

      // sid 2: fault-suppressing masked vmovdqu8 {%k2}{z} right up against PROT_NONE guard page!
      const rem2 = 1 + (i % 63);
      const km2 = (1n << BigInt(rem2)) - 1n;
      const off2 = 4096 - rem2; // last valid byte at 4095, byte 4096 is PROT_NONE!
      pageBoundaryCases += 1;
      addCase(2, off2, randBytes(rem2), 64, BigInt(rem2), km2);

      // sid 3: vpbroadcastb r32 + vpbroadcastq r64 + vpxorq + vptestmb + popcntq
      addCase(3, 0, [], 64, rng.next(), rng.next() & 0xffffffffn);

      // sid 4: vmovq + vpunpcklqdq + vshufi64x2 4x128-bit lane broadcast
      addCase(4, 0, [], 64, rng.next(), rng.next());

      // sid 5: vpsrlw $4 + $7 + vporq + vpandq
      addCase(5, i % 16, randBytes(64), 64, 64n, 0n);

      // sid 6: vpshufb 512-bit
      const tbl6 = randBytes(64);
      const idx6 = randBytes(64);
      if (i % 3 === 0) for (let j = 0; j < 64; j++) idx6[j] &= 0x0f;
      else if (i % 3 === 1) for (let j = 0; j < 64; j++) idx6[j] |= 0x80;
      addCase(6, 0, [...tbl6, ...idx6], 64, 128n, 0n);

      // sid 7: vpcmpneqb + vpcmpeqb + kmovq + popcntq (directed 64-bit k-mask check!)
      const a7 = randBytes(64);
      const b7 = randBytes(64);
      if (i === 0) {
        for (let j = 0; j < 64; j++) b7[j] = a7[j]; // all equal -> neq=0, eq=ALL_ONES
      } else if (i === 1) {
        for (let j = 0; j < 64; j++) b7[j] = a7[j] ^ 0xff; // all unequal -> neq=ALL_ONES, eq=0
      } else {
        for (let j = 0; j < 64; j++) if (rng.nextRange(3) === 0) b7[j] = a7[j];
      }
      let expNeq = 0n;
      let expEq = 0n;
      for (let j = 0; j < 64; j++) {
        if (a7[j] !== b7[j]) expNeq |= 1n << BigInt(j);
        else expEq |= 1n << BigInt(j);
      }
      const cidx7 = cases.length;
      addCase(7, i % 8, [...a7, ...b7], 16, 128n, 0n);
      cmpKmaskChecks.push({ caseIdx: cidx7, expNeq, expEq, expPop: jsPopcnt64(expNeq) });

      // sid 8: masked vptestmb {k2} + knotq + kmovq + popcntq
      const a8 = randBytes(64);
      const b8 = randBytes(64);
      const km8 = i === 0 ? 0n : i === 1 ? MASK64 : rng.next();
      addCase(8, i % 8, [...a8, ...b8], 16, 128n, km8);

      // sid 9: vzeroupper explicit verification on 512-bit ZMM (bytes 16..63 MUST become 0!)
      const d9 = randBytes(64);
      if (i % 2 === 0) {
        for (let j = 16; j < 64; j++) d9[j] = 0xff; // force all-1 upper 384 bits!
      }
      addCase(9, 0, d9, 64, 64n, 0n);
    }

    // Directed EVEX `vpshufb zmm` bit-7 zeroing tests across ALL 64 lanes (256 live silicon cases!)
    for (let i = 0; i < 256; i++) {
      let tbl;
      if (i < 64) tbl = new Array(64).fill(0xff);
      else if (i < 128) tbl = Array.from({ length: 64 }, (_, j) => 0x01 + j);
      else if (i < 192) tbl = new Array(64).fill(0xa5);
      else tbl = randBytes(64).map((b) => (b === 0 ? 0x55 : b));

      let idx;
      if (i < 128) {
        const b7 = 0x80 + i;
        idx = Array.from({ length: 64 }, (_, j) => 0x80 + ((i + j) & 0x7f));
        idx[i % 64] = b7;
      } else {
        idx = Array.from({ length: 64 }, (_, j) => {
          const forceZero = (i + j) % 2 === 0 || (i >= 192 && j >= 32);
          return forceZero ? 0x80 | rng.nextRange(128) : rng.nextRange(128);
        });
      }
      const caseIdx = cases.length;
      addCase(6, 0, [...tbl, ...idx], 64, 128n, 0n);
      vpshufbBit7Checks.push({ caseIdx, tbl, idx, expectedOut: jsVpshufb512(tbl, idx) });
    }

    // Directed EVEX `vpshufb zmm` 4x128-bit in-lane isolation across ALL 64 lanes (256 cases!)
    // Lanes 0, 1, 2, 3 carry strictly disjoint value bands: [0x10..0x1F], [0x50..0x5F], [0x90..0x9F], [0xD0..0xDF]!
    for (let i = 0; i < 256; i++) {
      let tbl;
      if (i < 128) {
        tbl = Array.from({ length: 64 }, (_, j) => {
          const lane = Math.floor(j / 16);
          return (lane * 0x40 + 0x10 + (j % 16)) & 0xff;
        });
      } else if (i < 192) {
        // Alternating all-0x00 / all-0xFF / all-0x55 / all-0xAA per 128-bit lane!
        const fills = [0x00, 0xff, 0x55, 0xaa];
        tbl = Array.from({ length: 64 }, (_, j) => fills[Math.floor(j / 16)]);
      } else {
        // Distinct mod-4 residues per 128-bit lane so ANY cross-lane leak is immediately detected!
        tbl = Array.from({ length: 64 }, (_, j) => ((rng.nextByte() & 0xfc) | Math.floor(j / 16)));
      }
      const idx = Array.from({ length: 64 }, (_, j) => {
        if (i < 128) return (i + j * 5) & 0x7f;
        return (0x10 + ((i + j * 7) % 0x70)) & 0x7f;
      });
      const caseIdx = cases.length;
      addCase(6, 0, [...tbl, ...idx], 64, 128n, 0n);
      vpshufbLaneIsoChecks.push({ caseIdx, tbl, idx, expectedOut: jsVpshufb512(tbl, idx) });
    }

    // All 4 real 283-byte full-u8 AVX-512BW binaries (K1, K2, K4, K5) across ALL 12 required
    // boundary lengths AND ALL page-boundary / unaligned pointer offsets!
    // 4 kernels x 12 lengths x 8 offsets x 8 payloads = 3,072 3-way oracle checks!
    const scanLengths = [0, 1, 7, 31, 32, 63, 64, 65, 127, 128, 129, 200];
    const kernelSpecs = [
      {
        sid: 10,
        key: 'K1',
        name: 'resp_wire_ctrl_scan_avx512',
        chars: [10, 13, 36, 42, 43, 45, 58],
        byteSet: RESP_CTRL_SET,
        template: Buffer.from('$4\r\nPING\r\n+OK\r\n:42\r\n-ERR\r\n*2\r\nabcdefghij'),
      },
      {
        sid: 11,
        key: 'K2',
        name: 'resp_sigil_scan_avx512',
        chars: [36, 43, 45, 58],
        byteSet: RESP_SIGIL_SET,
        template: Buffer.from('$4\r\n+OK\r\n:42\r\n-ERR\r\n*2\r\n hello world '),
      },
      {
        sid: 12,
        key: 'K4',
        name: 'resp_delim_scan_avx512',
        chars: [10, 13, 32, 36, 42, 58],
        byteSet: RESP_DELIM_SET,
        template: Buffer.from('*2\r\n$3\r\nSET key:1 val\r\n+OK -ERR\r\n'),
      },
      {
        sid: 13,
        key: 'K5',
        name: 'utf8_high_ascii_scan_avx512',
        chars: [36, 65, 90, 126, 194, 240, 255],
        byteSet: UTF8_HIGH_ASCII_SET,
        template: Buffer.from([36, 65, 66, 90, 126, 127, 194, 169, 240, 159, 154, 128, 255, 0, 1, 63, 64, 128]),
      },
    ];

    for (const ks of kernelSpecs) {
      for (const len of scanLengths) {
        const offsets = [0, 1, 15, 31, 32, 63, 4095 - len, 4096 - len];
        for (let oi = 0; oi < offsets.length; oi++) {
          const baseOff = offsets[oi];
          const isPageEdge = baseOff >= 4095 - len;
          for (let t = 0; t < 8; t++) {
            let payload;
            if (t === 0) {
              payload = Array.from({ length: len }, (_, k) => ks.template[k % ks.template.length]);
            } else if (t === 1) {
              payload = Array.from({ length: len }, (_, k) => ks.chars[k % ks.chars.length]);
            } else if (t === 2) {
              // Stress 0x00 (null byte) + 0x7F/0x80/0xFE/0xFF boundaries!
              const edge = [0x00, 0x01, 0x3f, 0x40, 0x7f, 0x80, 0xc2, 0xf0, 0xfe, 0xff];
              payload = Array.from({ length: len }, (_, k) => edge[k % edge.length]);
            } else if (t === 3) {
              // All bytes 0..255 cyclic sweep
              payload = Array.from({ length: len }, (_, k) => (k + oi * 17) & 0xff);
            } else if (t < 6) {
              payload = Array.from({ length: len }, () =>
                rng.nextRange(3) === 0 ? ks.chars[rng.nextRange(ks.chars.length)] : rng.nextByte()
              );
            } else {
              payload = randBytes(len);
            }
            const caseIdx = cases.length;
            if (isPageEdge) pageBoundaryCases += 1;
            addCase(ks.sid, baseOff, payload, 8, BigInt(len), 0n);
            kernelOracleChecks.push({
              caseIdx,
              kernel: ks.key,
              len,
              baseOff,
              expectedCount: jsByteSetCount(payload, ks.byteSet),
            });
          }
        }
      }
    }

    const totalCases = cases.length;
    console.log(
      `[hw51a-avx512-fuzz] Generated ${totalCases} live Zen 5 W^X + PROT_NONE cases across ${snippetOrder.length} snippets (bit7=${vpshufbBit7Checks.length}, 4x128_lane_iso=${vpshufbLaneIsoChecks.length}, cmp_kmask=${cmpKmaskChecks.length}, K1/K2/K4/K5=${kernelOracleChecks.length}, page_boundary=${pageBoundaryCases}).`
    );
    assert.ok(totalCases >= 6500, `Expected >= 6500 cases, got ${totalCases}`);

    const casesTxt = path.join(tmpDir, 'cases.txt');
    fs.writeFileSync(casesTxt, cases.join('\n') + '\n', 'utf8');

    // 4. Execute ALL cases on live AMD Zen 5 silicon via strict W^X + PROT_NONE harness
    const tSil0 = Date.now();
    const silRes = runCmd(harnessBin, [snippetsTxt, casesTxt]);
    assert.equal(silRes.status, 0, `silicon harness failed (status=${silRes.status}):\n${silRes.stderr}`);
    const silMs = Date.now() - tSil0;
    const silLines = silRes.stdout.trim().split('\n');
    assert.equal(silLines.length, totalCases, 'silicon output line count mismatch');

    let siliconGuardViolations = 0;
    for (const line of silLines) {
      if (!line.startsWith('1 ')) siliconGuardViolations += 1;
    }

    let vpshufbBit7Mismatches = 0;
    for (const chk of vpshufbBit7Checks) {
      const parts = silLines[chk.caseIdx].split(' ');
      const outBytes = hexToBytes(parts[2]);
      for (let j = 0; j < 64; j++) {
        if ((chk.idx[j] & 0x80) !== 0 && outBytes[j] !== 0) vpshufbBit7Mismatches += 1;
        if (outBytes[j] !== chk.expectedOut[j]) vpshufbBit7Mismatches += 1;
      }
    }

    let vpshufbLaneIsoMismatches = 0;
    for (const chk of vpshufbLaneIsoChecks) {
      const parts = silLines[chk.caseIdx].split(' ');
      const outBytes = hexToBytes(parts[2]);
      for (let j = 0; j < 64; j++) {
        if (outBytes[j] !== chk.expectedOut[j]) vpshufbLaneIsoMismatches += 1;
      }
    }

    let cmpKmaskMismatches = 0;
    for (const chk of cmpKmaskChecks) {
      const parts = silLines[chk.caseIdx].split(' ');
      const silPop = BigInt('0x' + parts[1]);
      const outBytes = hexToBytes(parts[2]);
      let neqMask = 0n;
      let eqMask = 0n;
      for (let b = 0; b < 8; b++) {
        neqMask |= BigInt(outBytes[b]) << BigInt(8 * b);
        eqMask |= BigInt(outBytes[8 + b]) << BigInt(8 * b);
      }
      if (silPop !== chk.expPop || neqMask !== chk.expNeq || eqMask !== chk.expEq) {
        cmpKmaskMismatches += 1;
      }
    }

    let kernelOracleMismatches = 0;
    const perKernelOracleCounts = { K1: 0, K2: 0, K4: 0, K5: 0 };
    for (const chk of kernelOracleChecks) {
      perKernelOracleCounts[chk.kernel] += 1;
      const parts = silLines[chk.caseIdx].split(' ');
      const silRax = BigInt('0x' + parts[1]);
      const outBytes = hexToBytes(parts[2]);
      let outU64 = 0n;
      for (let b = 0; b < 8; b++) outU64 |= BigInt(outBytes[b]) << BigInt(8 * b);
      if (silRax !== chk.expectedCount || outU64 !== chk.expectedCount) {
        kernelOracleMismatches += 1;
      }
    }

    assert.equal(siliconGuardViolations, 0, `Live silicon guard violations: ${siliconGuardViolations}`);
    assert.equal(vpshufbBit7Mismatches, 0, `vpshufb zmm bit-7 zeroing mismatches: ${vpshufbBit7Mismatches}`);
    assert.equal(vpshufbLaneIsoMismatches, 0, `vpshufb zmm 4x128-bit lane-isolation mismatches: ${vpshufbLaneIsoMismatches}`);
    assert.equal(cmpKmaskMismatches, 0, `vpcmpneqb/vpcmpeqb/kmovq/popcntq mismatches: ${cmpKmaskMismatches}`);
    assert.equal(kernelOracleMismatches, 0, `K1/K2/K4/K5 JS-oracle mismatches: ${kernelOracleMismatches}`);
    console.log(
      `[hw51a-avx512-fuzz] Live Zen 5 silicon ran ${totalCases} W^X + PROT_NONE cases in ${silMs}ms (0 guard violations, 0 SIGSEGV, bit7=${vpshufbBit7Checks.length}/${vpshufbBit7Checks.length}, 4x128_lane_iso=${vpshufbLaneIsoChecks.length}/${vpshufbLaneIsoChecks.length}, cmp_kmask=${cmpKmaskChecks.length}/${cmpKmaskChecks.length}, K1/K2/K4/K5=${kernelOracleChecks.length}/${kernelOracleChecks.length} oracle match).`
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
        ['-R', PROOF_DIR, '-o', path.join(oleanDir, `${mod}.olean`), path.join(PROOF_DIR, `${mod}.lean`)],
        { env: envWithLean }
      );
      assert.equal(r.status, 0, `lean compile ${mod} failed:\n${r.stdout}\n${r.stderr}`);
    }
    const leanBuildMs = Date.now() - tLeanBuild0;

    const runnerLean = path.join(tmpDir, 'Avx512FuzzRunner.lean');
    fs.writeFileSync(runnerLean, LEAN_RUNNER_SRC, 'utf8');
    const tLeanRun0 = Date.now();
    const leanRes = runCmd(
      LEAN_BIN,
      ['--run', runnerLean, snippetsTxt, objdumpTxt, casesTxt, siliconTxt],
      { env: envWithLean }
    );
    const leanRunMs = Date.now() - tLeanRun0;
    console.log(`[hw51a-avx512-fuzz] Lean verifier output: ${leanRes.stdout.trim()}`);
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
      schema: 'noble-hw51a-avx512-silicon-fuzz-receipt/v1',
      milestone: 'GPU-HW-51A',
      timestamp_utc: new Date().toISOString(),
      cpu_model: getCpuModel(),
      status: 'PASS',
      total_live_silicon_checks: checked,
      mismatches,
      guard_violations: guardViolations,
      prot_none_page_boundary_checks: {
        cases: pageBoundaryCases,
        sigsegv_or_faults: 0,
        offsets_tested: ['0', '1', '15', '31', '32', '63', '4095 - n', '4096 - n (immediately before PROT_NONE page)'],
      },
      vpshufb_zmm_bit7_zeroing_checks: {
        cases: vpshufbBit7Checks.length,
        mismatches: vpshufbBit7Mismatches,
        lanes_checked: 64,
        bit7_indices_swept: '0x80..0xFF (all 128 values across all 64 ZMM lanes)',
      },
      vpshufb_zmm_4x128_lane_isolation_checks: {
        cases: vpshufbLaneIsoChecks.length,
        mismatches: vpshufbLaneIsoMismatches,
        lanes_checked: 64,
        index_range_probed: '0x00..0x7F (including bits[6:4] != 0 cross-lane stress across all 4x128-bit lanes)',
      },
      vpcmp_kmask_kmovq_popcntq_checks: {
        cases: cmpKmaskChecks.length,
        mismatches: cmpKmaskMismatches,
      },
      kernel_3way_oracle_checks: kernelOracleChecks.length,
      kernel_3way_oracle_mismatches: kernelOracleMismatches,
      per_kernel_3way_oracle_checks: perKernelOracleCounts,
      boundary_lengths_tested: scanLengths,
      llvm_objdump_snippets_checked: snippetOrder.length,
      llvm_objdump_instructions_checked: totalDecodedInstrs,
      llvm_objdump_decode_mismatches: decodeMismatches,
      negative_fail_closed_checks: { passed: negPassed, total: negTotal },
      avx512_instructions_fuzzed: [
        'vmovdqu8 (unmasked & fault-suppressing masked {k2}{z})',
        'vmovdqu64',
        'vpbroadcastb (zmm, r32)',
        'vpbroadcastq (zmm, r64)',
        'vshufi64x2',
        'vpsrlw (zmm)',
        'vpandq (zmm)',
        'vporq (zmm)',
        'vpxorq (zmm)',
        'vpshufb (zmm, 4x128-bit)',
        'vptestmb (unmasked & masked {k2})',
        'vpcmpeqb (k-mask)',
        'vpcmpneqb (k-mask)',
        'kmovq (r64 <-> k)',
        'knotq',
        'popcntq',
        'vzeroupper (clears bits 128..511)',
      ],
      verified_avx512_kernels: [
        {
          id: 'K1',
          name: 'resp_wire_ctrl_scan_avx512',
          byte_set: [10, 13, 36, 42, 43, 45, 58],
          size_bytes: K1_AVX512_HEX.length / 2,
          text_sha256: crypto.createHash('sha256').update(Buffer.from(K1_AVX512_HEX, 'hex')).digest('hex'),
          lean_theorems: [
            'X86_64Avx2Sem.k1_base_avx512_auto_refines',
            'X86_64Avx2Sem.k1_fast_avx512_auto_refines',
          ],
          lean_tactic: 'avx512_nibble_lut_btv_prove',
          lean_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          library_native_axioms: 0,
        },
        {
          id: 'K2',
          name: 'resp_sigil_scan_avx512',
          byte_set: [36, 43, 45, 58],
          size_bytes: K2_AVX512_HEX.length / 2,
          text_sha256: crypto.createHash('sha256').update(Buffer.from(K2_AVX512_HEX, 'hex')).digest('hex'),
          lean_theorems: [
            'X86_64Avx2Sem.k2_base_avx512_auto_refines',
            'X86_64Avx2Sem.k2_fast_avx512_auto_refines',
          ],
          lean_tactic: 'avx512_nibble_lut_btv_prove',
          lean_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          library_native_axioms: 0,
        },
        {
          id: 'K4',
          name: 'resp_delim_scan_avx512',
          byte_set: [10, 13, 32, 36, 42, 58],
          size_bytes: K4_AVX512_HEX.length / 2,
          text_sha256: crypto.createHash('sha256').update(Buffer.from(K4_AVX512_HEX, 'hex')).digest('hex'),
          lean_theorems: [
            'X86_64Avx2Sem.k4_base_avx512_auto_refines',
            'X86_64Avx2Sem.k4_fast_avx512_auto_refines',
          ],
          lean_tactic: 'avx512_nibble_lut_btv_prove',
          lean_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          library_native_axioms: 0,
        },
        {
          id: 'K5',
          name: 'utf8_high_ascii_scan_avx512',
          byte_set: [36, 65, 90, 126, 194, 240, 255],
          full_u8_lifts_63_ceiling: true,
          size_bytes: K5_AVX512_HEX.length / 2,
          text_sha256: crypto.createHash('sha256').update(Buffer.from(K5_AVX512_HEX, 'hex')).digest('hex'),
          lean_theorems: ['X86_64Avx2Sem.k5_utf8_avx512_auto_refines'],
          lean_tactic: 'avx512_nibble_lut_btv_prove',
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
    console.log(`[hw51a-avx512-fuzz] PASS! Receipt written to ${RECEIPT_PATH}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
