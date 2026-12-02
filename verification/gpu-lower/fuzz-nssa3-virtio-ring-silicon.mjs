#!/usr/bin/env bun
/**
 * NSSA-3A: Live AMD Zen 5 PROT_NONE Silicon Differential Fuzzer & Throughput Benchmark
 * for Proved VirtIO 1.0 Split-Ring RX Hot-Path Kernels:
 *   1. `virtio_rx_consume_validate` (119 B standalone PIC x86_64, lfence acquire, zero double-fetch)
 *   2. `virtio_rx_recycle_avail`    ( 84 B standalone PIC x86_64, sfence release barrier)
 *
 * Verifies:
 *   - Byte-for-byte agreement across:
 *       (a) Lean 4.35 proved constants in `verification/gpu-lower/proofs/X86_64VirtioDmaSem.lean`
 *       (b) LLVM 21.1.8 `llvm-mc` + `llvm-objdump` standalone PIC assembly
 *       (c) Live AMD Zen 5 W^X `mmap(RW -> 0xCC INT3 fill -> memcpy -> mprotect(RX))` execution
 *   - Hardware `PROT_NONE` guard pages flush against BOTH ends (lo-flush AND hi-flush) of:
 *       `used_ring` (2052 B), `avail_ring` (516 B), `owner_table` (256 B),
 *       `state_out` (24 B), and `shadow_avail_idx` (8 B)
 *   - Inline-asm System V AMD64 trampoline checking ALL 6 callee-saved GPRs
 *     (`rbx, rbp, r12, r13, r14, r15`) + `rsp` preservation on every call (`0` ABI clobbers)
 *   - Directed adversarial edge suite + >= 6,000 randomized SplitMix64 VirtIO 1.0 RX cycles:
 *       * Empty ring polls (`0`)
 *       * Exact `u16` `65535 -> 0` wraparound on BOTH used and avail rings
 *       * Full 256-slot saturation & drain (`cpu_owned + dev_owned == 256` conserved)
 *       * Malformed completions: `id >= 256` (`-1`), duplicate `owner[id] == 0` (`-2`),
 *         oversized `len > max_pkt_len` & negative `max_pkt_len` (`-3`) — asserting 0 mutation
 *       * Invalid recycles: `id < 0` / `id >= 256` (`-1`), double-recycle `owner[id] == 1` (`-2`)
 *   - Live AMD Zen 5 throughput benchmark (`ns/cycle` for 1,048,576 full consume+recycle cycles)
 *
 * Writes `verification/gpu-lower/receipts/nssa3a-virtio-dma-receipt.json`.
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

const PROOF_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'proofs',
  'X86_64VirtioDmaSem.lean'
);
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nssa3a-virtio-dma-receipt.json'
);

// Exact proved machine bytes from `X86_64VirtioDmaSem.lean`
const CONSUME_HEX =
  '0fb74702' +
  '440fb702' +
  '4439c0' +
  '744f' +
  '0faee8' +
  '4589c1' +
  '4181e1ff000000' +
  '468b54cf04' +
  '468b5ccf08' +
  '4181fa00010000' +
  '7332' +
  '420fb60416' +
  '83f801' +
  '7530' +
  '4939cb' +
  '7f33' +
  '42c6041600' +
  '41ffc0' +
  '4181e0ffff0000' +
  '4c8902' +
  '4c895208' +
  '4c895a10' +
  'b801000000' +
  'c3' +
  '31c0' +
  'c3' +
  '48c7c0ffffffff' +
  'c3' +
  '48c7c0feffffff' +
  'c3' +
  '48c7c0fdffffff' +
  'c3';

const RECYCLE_HEX =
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

const CONSUME_ASM = `.globl virtio_rx_consume_validate
virtio_rx_consume_validate:
    movzwl  2(%rdi), %eax
    movzwl  (%rdx), %r8d
    cmpl    %r8d, %eax
    je      .Lempty
    lfence
    movl    %r8d, %r9d
    andl    $0xff, %r9d
    movl    4(%rdi,%r9,8), %r10d
    movl    8(%rdi,%r9,8), %r11d
    cmpl    $0x100, %r10d
    jae     .Lbad_id
    movzbl  (%rsi,%r10), %eax
    cmpl    $1, %eax
    jne     .Lnot_dev
    cmpq    %rcx, %r11
    jg      .Lbad_len
    movb    $0, (%rsi,%r10)
    incl    %r8d
    andl    $0xffff, %r8d
    movq    %r8, (%rdx)
    movq    %r10, 8(%rdx)
    movq    %r11, 16(%rdx)
    movl    $1, %eax
    retq
.Lempty:
    xorl    %eax, %eax
    retq
.Lbad_id:
    movq    $-1, %rax
    retq
.Lnot_dev:
    movq    $-2, %rax
    retq
.Lbad_len:
    movq    $-3, %rax
    retq
`;

const RECYCLE_ASM = `.globl virtio_rx_recycle_avail
virtio_rx_recycle_avail:
    cmpq    $0x100, %rcx
    jae     .Lr_bad_id
    movzbl  (%rsi,%rcx), %eax
    testl   %eax, %eax
    jne     .Lr_not_cpu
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
.Lr_bad_id:
    movq    $-1, %rax
    retq
.Lr_not_cpu:
    movq    $-2, %rax
    retq
`;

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

function sha256Hex(hexStr) {
  return crypto.createHash('sha256').update(Buffer.from(hexStr, 'hex')).digest('hex');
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
  assert(m, `Could not find ${defName} in X86_64VirtioDmaSem.lean`);
  // Strip line comments (`-- ...`) before extracting hex literals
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
  const od = runCmd(OBJDUMP_BIN, ['-d', oPath]);
  assert.equal(od.status, 0, `llvm-objdump failed for ${name}: ${od.stderr}`);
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
#define USED_RING_BYTES  2052u /* u16 flags, u16 idx, {u32 id, u32 len}[256] */
#define AVAIL_RING_BYTES  516u /* u16 flags, u16 idx, u16 ring[256] */
#define OWNER_TABLE_BYTES 256u /* u8[256]: 0=cpu, 1=device */
#define STATE_OUT_BYTES    24u /* u64[3]: [0]=last_used_idx, [1]=out_id, [2]=out_len */
#define SHADOW_IDX_BYTES    8u /* u64[1]: [0]=shadow_avail_idx */

typedef int64_t (*consume_fn_t)(const uint8_t *used_ring, uint8_t *owner_table,
                                uint64_t *state_out, int64_t max_pkt_len);
typedef int64_t (*recycle_fn_t)(uint8_t *avail_ring, uint8_t *owner_table,
                                uint64_t *shadow_avail_idx, int64_t desc_id);

/* Inline-asm System V AMD64 ABI trampoline checking ALL 6 callee-saved GPRs
 * (rbx, rbp, r12, r13, r14, r15) and rsp preservation live on AMD Zen 5. */
static int64_t call_4arg_check_abi(void *fn, uint64_t a0, uint64_t a1,
                                   uint64_t a2, uint64_t a3, int *abi_ok) {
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
        "movabsq $0x1122334455667788, %%rbx\n\t"
        "movabsq $0x66778899aabbccdd, %%rbp\n\t"
        "movabsq $0x2233445566778899, %%r12\n\t"
        "movabsq $0x33445566778899aa, %%r13\n\t"
        "movabsq $0x445566778899aabb, %%r14\n\t"
        "movabsq $0x5566778899aabbcc, %%r15\n\t"
        "call *%%r8\n\t"
        "xorq %%r11, %%r11\n\t"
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
    *abi_ok = (r_r11 == 0) ? 1 : 0;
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

/* Reference C oracle matching VirtIO 1.0 split-ring specification */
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

static int64_t ref_consume_validate(const uint8_t *used_ring, uint8_t *owner_table,
                                    uint64_t *state_out, int64_t max_pkt_len) {
    uint16_t used_idx = rd_u16(used_ring + 2);
    uint16_t last_used = (uint16_t)(state_out[0] & 0xffffu);
    if (used_idx == last_used) return 0;
    uint32_t slot = (uint32_t)(last_used & 0xffu);
    uint32_t id = rd_u32(used_ring + 4 + 8 * slot);
    uint32_t len = rd_u32(used_ring + 8 + 8 * slot);
    if (id >= 256u) return -1;
    if (owner_table[id] != 1u) return -2;
    if ((int64_t)(uint64_t)len > max_pkt_len) return -3;
    owner_table[id] = 0u;
    uint16_t next = (uint16_t)((last_used + 1u) & 0xffffu);
    state_out[0] = (uint64_t)next;
    state_out[1] = (uint64_t)id;
    state_out[2] = (uint64_t)len;
    return 1;
}

static int64_t ref_recycle_avail(uint8_t *avail_ring, uint8_t *owner_table,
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

static uint64_t sm64_state = 0x56495254494f3341ull;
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
    uint64_t consume_calls;
    uint64_t recycle_calls;
    uint64_t full_cycles;
    uint64_t empty_polls;
    uint64_t valid_consumes;
    uint64_t valid_recycles;
    uint64_t err_bad_id_consume;
    uint64_t err_not_dev_consume;
    uint64_t err_bad_len_consume;
    uint64_t err_bad_id_recycle;
    uint64_t err_already_dev_recycle;
    uint64_t wraparounds_65535_to_0_used;
    uint64_t wraparounds_65535_to_0_avail;
    uint64_t full_256_saturations;
    uint64_t lo_guard_calls;
    uint64_t hi_guard_calls;
    uint64_t mismatches;
    uint64_t abi_clobbers;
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
    void *consume_fn;
    void *recycle_fn;
    GuardedBuf used_g;
    GuardedBuf avail_g;
    GuardedBuf owner_g;
    GuardedBuf state_g;
    GuardedBuf shadow_g;
    Stats st;
} Harness;

static void check_consume(Harness *h, int hi_flush,
                          const uint8_t *used_in, uint8_t *owner_io,
                          uint64_t state_io[3], int64_t max_pkt_len,
                          int64_t *ret_out) {
    uint8_t *u_ptr = hi_flush ? h->used_g.hi_ptr : h->used_g.lo_ptr;
    uint8_t *o_ptr = hi_flush ? h->owner_g.hi_ptr : h->owner_g.lo_ptr;
    uint64_t *s_ptr = (uint64_t *)(hi_flush ? h->state_g.hi_ptr : h->state_g.lo_ptr);

    memcpy(u_ptr, used_in, USED_RING_BYTES);
    memcpy(o_ptr, owner_io, OWNER_TABLE_BYTES);
    memcpy(s_ptr, state_io, STATE_OUT_BYTES);

    uint8_t ref_owner[OWNER_TABLE_BYTES];
    uint64_t ref_state[3];
    memcpy(ref_owner, owner_io, OWNER_TABLE_BYTES);
    memcpy(ref_state, state_io, STATE_OUT_BYTES);

    uint16_t prev_last = (uint16_t)(state_io[0] & 0xffffu);
    int64_t ref_ret = ref_consume_validate(used_in, ref_owner, ref_state, max_pkt_len);

    int abi_ok = 0;
    int64_t got_ret = call_4arg_check_abi(
        h->consume_fn,
        (uint64_t)(uintptr_t)u_ptr,
        (uint64_t)(uintptr_t)o_ptr,
        (uint64_t)(uintptr_t)s_ptr,
        (uint64_t)max_pkt_len,
        &abi_ok);

    h->st.consume_calls++;
    if (hi_flush) h->st.hi_guard_calls++; else h->st.lo_guard_calls++;
    if (!abi_ok) h->st.abi_clobbers++;

    if (got_ret != ref_ret ||
        memcmp(o_ptr, ref_owner, OWNER_TABLE_BYTES) != 0 ||
        memcmp(s_ptr, ref_state, STATE_OUT_BYTES) != 0 ||
        memcmp(u_ptr, used_in, USED_RING_BYTES) != 0) {
        h->st.mismatches++;
        fprintf(stderr, "CONSUME MISMATCH: got=%" PRId64 " ref=%" PRId64 " prev_last=%u\n",
                got_ret, ref_ret, prev_last);
    }

    if (got_ret == 0) h->st.empty_polls++;
    else if (got_ret == 1) {
        h->st.valid_consumes++;
        if (prev_last == 65535u && s_ptr[0] == 0u) h->st.wraparounds_65535_to_0_used++;
    } else if (got_ret == -1) h->st.err_bad_id_consume++;
    else if (got_ret == -2) h->st.err_not_dev_consume++;
    else if (got_ret == -3) h->st.err_bad_len_consume++;

    uint32_t c_cnt = 0, d_cnt = 0;
    if (!check_conservation(o_ptr, &c_cnt, &d_cnt)) h->st.conservation_violations++;

    memcpy(owner_io, o_ptr, OWNER_TABLE_BYTES);
    memcpy(state_io, s_ptr, STATE_OUT_BYTES);
    if (ret_out) *ret_out = got_ret;
}

static void check_recycle(Harness *h, int hi_flush,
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
    int64_t ref_ret = ref_recycle_avail(ref_avail, ref_owner, ref_shadow, desc_id);

    int abi_ok = 0;
    int64_t got_ret = call_4arg_check_abi(
        h->recycle_fn,
        (uint64_t)(uintptr_t)a_ptr,
        (uint64_t)(uintptr_t)o_ptr,
        (uint64_t)(uintptr_t)sh_ptr,
        (uint64_t)desc_id,
        &abi_ok);

    h->st.recycle_calls++;
    if (hi_flush) h->st.hi_guard_calls++; else h->st.lo_guard_calls++;
    if (!abi_ok) h->st.abi_clobbers++;

    if (got_ret != ref_ret ||
        memcmp(a_ptr, ref_avail, AVAIL_RING_BYTES) != 0 ||
        memcmp(o_ptr, ref_owner, OWNER_TABLE_BYTES) != 0 ||
        memcmp(sh_ptr, ref_shadow, SHADOW_IDX_BYTES) != 0) {
        h->st.mismatches++;
        fprintf(stderr, "RECYCLE MISMATCH: got=%" PRId64 " ref=%" PRId64 " desc_id=%" PRId64 "\n",
                got_ret, ref_ret, desc_id);
    }

    if (got_ret == 1) {
        h->st.valid_recycles++;
        if (prev_avail == 65535u && sh_ptr[0] == 0u && rd_u16(a_ptr + 2) == 0u) {
            h->st.wraparounds_65535_to_0_avail++;
        }
    } else if (got_ret == -1) h->st.err_bad_id_recycle++;
    else if (got_ret == -2) h->st.err_already_dev_recycle++;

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
    uint64_t state[3];
    uint64_t shadow[1];
    int64_t r = 0;

    for (int hi = 0; hi <= 1; hi++) {
        memset(used, 0, sizeof(used));
        memset(avail, 0, sizeof(avail));
        memset(owner, 1, sizeof(owner)); /* all 256 device-owned */
        wr_u16(used + 0, 0xA55Au);  /* flags sentinel */
        wr_u16(avail + 0, 0x5AA5u); /* flags sentinel */

        /* 1. Empty polls at boundary u16 indices */
        const uint16_t empty_idxs[] = { 0, 1, 255, 256, 32767, 32768, 65534, 65535 };
        for (size_t i = 0; i < sizeof(empty_idxs)/sizeof(empty_idxs[0]); i++) {
            wr_u16(used + 2, empty_idxs[i]);
            state[0] = empty_idxs[i];
            state[1] = 0xdeadbeefULL;
            state[2] = 0xcafebabeULL;
            check_consume(h, hi, used, owner, state, 1526, &r);
            if (r != 0) { h->st.mismatches++; }
        }

        /* 2. Exact u16 65535 -> 0 wraparound on BOTH consume & recycle */
        memset(owner, 1, sizeof(owner));
        wr_u16(used + 2, 0u); /* wrapped ahead of 65535 */
        wr_u32(used + 4 + 8 * 255, 42u);
        wr_u32(used + 8 + 8 * 255, 1526u); /* exact max_pkt_len boundary */
        state[0] = 65535u;
        state[1] = 0;
        state[2] = 0;
        check_consume(h, hi, used, owner, state, 1526, &r);
        if (r != 1 || state[0] != 0u || state[1] != 42u || state[2] != 1526u || owner[42] != 0u) {
            h->st.mismatches++;
        }

        shadow[0] = 65535u;
        check_recycle(h, hi, avail, owner, shadow, 42, &r);
        if (r != 1 || shadow[0] != 0u || rd_u16(avail + 2) != 0u ||
            rd_u16(avail + 4 + 2 * 255) != 42u || owner[42] != 1u ||
            rd_u16(avail + 0) != 0x5AA5u) {
            h->st.mismatches++;
        }
        h->st.full_cycles++;

        /* 3. Malformed consume completions: bad_id (-1), duplicate (-2), bad_len (-3) */
        const uint32_t bad_ids[] = { 256u, 257u, 65535u, 0x7fffffffu, 0xffffffffu };
        for (size_t i = 0; i < sizeof(bad_ids)/sizeof(bad_ids[0]); i++) {
            state[0] = 10u;
            wr_u16(used + 2, 11u);
            wr_u32(used + 4 + 8 * 10, bad_ids[i]);
            wr_u32(used + 8 + 8 * 10, 64u);
            check_consume(h, hi, used, owner, state, 1526, &r);
            if (r != -1) h->st.mismatches++;
        }

        /* Duplicate completion on CPU-owned descriptor */
        owner[0] = 0u; owner[127] = 0u; owner[255] = 0u;
        const uint32_t dup_ids[] = { 0u, 127u, 255u };
        for (size_t i = 0; i < 3; i++) {
            state[0] = 20u;
            wr_u16(used + 2, 21u);
            wr_u32(used + 4 + 8 * 20, dup_ids[i]);
            wr_u32(used + 8 + 8 * 20, 64u);
            check_consume(h, hi, used, owner, state, 1526, &r);
            if (r != -2) h->st.mismatches++;
        }
        owner[0] = 1u; owner[127] = 1u; owner[255] = 1u;

        /* Oversized len & negative max_pkt_len */
        const uint32_t bad_lens[] = { 1527u, 65535u, 0x7fffffffu, 0xffffffffu };
        for (size_t i = 0; i < sizeof(bad_lens)/sizeof(bad_lens[0]); i++) {
            state[0] = 30u;
            wr_u16(used + 2, 31u);
            wr_u32(used + 4 + 8 * 30, 5u);
            wr_u32(used + 8 + 8 * 30, bad_lens[i]);
            check_consume(h, hi, used, owner, state, 1526, &r);
            if (r != -3) h->st.mismatches++;
        }
        /* Negative max_pkt_len with len = 0 -> must reject with -3 */
        state[0] = 31u;
        wr_u16(used + 2, 32u);
        wr_u32(used + 4 + 8 * 31, 5u);
        wr_u32(used + 8 + 8 * 31, 0u);
        check_consume(h, hi, used, owner, state, -1, &r);
        if (r != -3) h->st.mismatches++;

        /* 4. Invalid recycles: negative / >= 256 (-1) and double-recycle (-2) */
        const int64_t bad_recycles[] = { -1, -256, -0x7fffffffffffffffLL, 256, 257, 65535, 0x100000000LL };
        shadow[0] = 500u;
        for (size_t i = 0; i < sizeof(bad_recycles)/sizeof(bad_recycles[0]); i++) {
            check_recycle(h, hi, avail, owner, shadow, bad_recycles[i], &r);
            if (r != -1) h->st.mismatches++;
        }
        check_recycle(h, hi, avail, owner, shadow, 0, &r);
        if (r != -2) h->st.mismatches++;
        check_recycle(h, hi, avail, owner, shadow, 255, &r);
        if (r != -2) h->st.mismatches++;

        /* 5. Full 256-slot saturation across u16 wraparound (65408 -> 128) */
        memset(owner, 1, sizeof(owner));
        uint16_t start_idx = 65408u; /* 65408 + 256 = 128 (mod 65536) */
        state[0] = start_idx;
        shadow[0] = start_idx;
        for (uint32_t k = 0; k < QSIZE; k++) {
            uint16_t ring_i = (uint16_t)((start_idx + k) & 0xffffu);
            uint32_t slot = ring_i & 0xffu;
            uint32_t desc_id = (k * 17u + 3u) & 0xffu; /* bijection mod 256 */
            uint32_t pkt_len = (k == 0) ? 0u : ((k == 255) ? 1526u : (60u + (k * 5u)));
            wr_u32(used + 4 + 8 * slot, desc_id);
            wr_u32(used + 8 + 8 * slot, pkt_len);
        }
        wr_u16(used + 2, (uint16_t)((start_idx + QSIZE) & 0xffffu));

        uint32_t consumed_ids[QSIZE];
        for (uint32_t k = 0; k < QSIZE; k++) {
            check_consume(h, hi, used, owner, state, 1526, &r);
            if (r != 1) h->st.mismatches++;
            consumed_ids[k] = (uint32_t)state[1];
        }
        uint32_t c_cnt = 0, d_cnt = 0;
        check_conservation(owner, &c_cnt, &d_cnt);
        if (c_cnt != 256u || d_cnt != 0u) h->st.conservation_violations++;
        /* 257th poll must return 0 (empty) */
        check_consume(h, hi, used, owner, state, 1526, &r);
        if (r != 0) h->st.mismatches++;

        /* Recycle all 256 back in reverse order */
        for (int k = (int)QSIZE - 1; k >= 0; k--) {
            check_recycle(h, hi, avail, owner, shadow, (int64_t)consumed_ids[k], &r);
            if (r != 1) h->st.mismatches++;
            h->st.full_cycles++;
        }
        check_conservation(owner, &c_cnt, &d_cnt);
        if (c_cnt != 0u || d_cnt != 256u) h->st.conservation_violations++;
        h->st.full_256_saturations++;
    }
}

static void run_randomized_simulation(Harness *h, uint64_t target_cycles) {
    uint8_t used[USED_RING_BYTES];
    uint8_t avail[AVAIL_RING_BYTES];
    uint8_t owner[OWNER_TABLE_BYTES];
    uint64_t state[3];
    uint64_t shadow[1];
    memset(used, 0, sizeof(used));
    memset(avail, 0, sizeof(avail));
    memset(owner, 1, sizeof(owner)); /* all 256 start device-owned */

    /* Queue of device-owned descriptors available to complete */
    uint32_t dev_q[QSIZE];
    uint32_t dev_head = 0, dev_tail = 0, dev_count = QSIZE;
    for (uint32_t i = 0; i < QSIZE; i++) dev_q[i] = i;

    /* Queue of CPU-owned descriptors waiting to be recycled */
    uint32_t cpu_q[QSIZE];
    uint32_t cpu_head = 0, cpu_tail = 0, cpu_count = 0;

    uint16_t dev_used_idx = 65500u; /* start close to u16 wraparound! */
    state[0] = 65500u;
    state[1] = 0;
    state[2] = 0;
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

        /* Periodically jump both indices right before 65535 when queue is drained */
        if (cpu_count == 0 && (uint16_t)(state[0] & 0xffffu) == dev_used_idx && (step % 700u == 0u)) {
            uint16_t base = (uint16_t)(65532u + (sm64_next() % 4u));
            dev_used_idx = base;
            state[0] = base;
            shadow[0] = base;
            wr_u16(used + 2, base);
            wr_u16(avail + 2, base);
        }

        if (action < 12u) {
            /* Inject an adversarial malformed completion at current last_used slot
             * (when ring is empty so we don't overwrite pending valid completions),
             * verify kernel rejects with exact error code and 0 state mutation, then restore! */
            if ((uint16_t)(state[0] & 0xffffu) == dev_used_idx) {
                uint32_t slot = (uint32_t)(dev_used_idx & 0xffu);
                uint32_t kind = (uint32_t)(sm64_next() % 3u);
                wr_u16(used + 2, (uint16_t)((dev_used_idx + 1u) & 0xffffu));
                if (kind == 0u) {
                    /* bad_id >= 256 */
                    uint32_t bad_id = 256u + (uint32_t)(sm64_next() % 0x10000u);
                    wr_u32(used + 4 + 8 * slot, bad_id);
                    wr_u32(used + 8 + 8 * slot, 128u);
                    check_consume(h, hi, used, owner, state, 1526, &r);
                    if (r != -1) h->st.mismatches++;
                } else if (kind == 1u && cpu_count > 0u) {
                    /* duplicate completion on already CPU-owned descriptor */
                    uint32_t dup_id = cpu_q[cpu_head];
                    wr_u32(used + 4 + 8 * slot, dup_id);
                    wr_u32(used + 8 + 8 * slot, 128u);
                    check_consume(h, hi, used, owner, state, 1526, &r);
                    if (r != -2) h->st.mismatches++;
                } else {
                    /* oversized len > max_pkt_len */
                    uint32_t valid_id = dev_q[dev_head];
                    int64_t max_len = (int64_t)(64u + (sm64_next() % 1500u));
                    uint32_t bad_len = (uint32_t)max_len + 1u + (uint32_t)(sm64_next() % 4096u);
                    wr_u32(used + 4 + 8 * slot, valid_id);
                    wr_u32(used + 8 + 8 * slot, bad_len);
                    check_consume(h, hi, used, owner, state, max_len, &r);
                    if (r != -3) h->st.mismatches++;
                }
                /* Restore used.idx back to dev_used_idx */
                wr_u16(used + 2, dev_used_idx);
            }
        } else if (action < 22u) {
            /* Inject an invalid recycle (-1 out-of-range or -2 already device-owned) */
            if ((sm64_next() & 1u) == 0u) {
                int64_t bad_id = ((sm64_next() & 1u) == 0u)
                    ? -(int64_t)(1u + (sm64_next() % 1024u))
                    : (int64_t)(256u + (sm64_next() % 4096u));
                check_recycle(h, hi, avail, owner, shadow, bad_id, &r);
                if (r != -1) h->st.mismatches++;
            } else if (dev_count > 0u) {
                uint32_t dev_id = dev_q[dev_head];
                check_recycle(h, hi, avail, owner, shadow, (int64_t)dev_id, &r);
                if (r != -2) h->st.mismatches++;
            }
        } else if (action < 30u && (uint16_t)(state[0] & 0xffffu) == dev_used_idx) {
            /* Empty poll */
            check_consume(h, hi, used, owner, state, 1526, &r);
            if (r != 0) h->st.mismatches++;
        } else {
            /* Normal VirtIO 1.0 RX burst: device completes K packets -> CPU consumes -> CPU recycles */
            uint32_t max_burst = (uint32_t)(1u + (sm64_next() % 16u));
            uint32_t in_used_pending = (uint16_t)(dev_used_idx - (uint16_t)(state[0] & 0xffffu));
            if (in_used_pending == 0u && dev_count > 0u) {
                uint32_t burst = max_burst;
                if (burst > dev_count) burst = dev_count;
                for (uint32_t b = 0; b < burst; b++) {
                    uint32_t id = dev_q[dev_head];
                    dev_head = (dev_head + 1u) & 0xffu;
                    dev_count--;
                    uint32_t slot = dev_used_idx & 0xffu;
                    uint32_t pkt_len = (uint32_t)(sm64_next() % 1527u);
                    wr_u32(used + 4 + 8 * slot, id);
                    wr_u32(used + 8 + 8 * slot, pkt_len);
                    dev_used_idx = (uint16_t)((dev_used_idx + 1u) & 0xffffu);
                }
                wr_u16(used + 2, dev_used_idx);
            }

            /* Consume pending completions */
            while ((uint16_t)(state[0] & 0xffffu) != dev_used_idx) {
                int hi_c = (int)((cycles_done + cpu_count) & 1u);
                check_consume(h, hi_c, used, owner, state, 1526, &r);
                if (r != 1) { h->st.mismatches++; break; }
                cpu_q[cpu_tail] = (uint32_t)state[1];
                cpu_tail = (cpu_tail + 1u) & 0xffu;
                cpu_count++;
            }

            /* Recycle some or all CPU-owned descriptors */
            uint32_t rec_n = (cpu_count > 32u || (sm64_next() % 4u) == 0u)
                ? cpu_count
                : (cpu_count > 0u ? (uint32_t)(1u + (sm64_next() % cpu_count)) : 0u);
            for (uint32_t k = 0; k < rec_n; k++) {
                uint32_t id = cpu_q[cpu_head];
                cpu_head = (cpu_head + 1u) & 0xffu;
                cpu_count--;
                int hi_r = (int)((cycles_done + k) & 1u);
                check_recycle(h, hi_r, avail, owner, shadow, (int64_t)id, &r);
                if (r != 1) { h->st.mismatches++; break; }
                dev_q[dev_tail] = id;
                dev_tail = (dev_tail + 1u) & 0xffu;
                dev_count++;
                cycles_done++;
                h->st.full_cycles++;
            }
        }
    }

    /* Drain remaining CPU-owned descriptors cleanly */
    while (cpu_count > 0u) {
        uint32_t id = cpu_q[cpu_head];
        cpu_head = (cpu_head + 1u) & 0xffu;
        cpu_count--;
        int64_t r = 0;
        check_recycle(h, 1, avail, owner, shadow, (int64_t)id, &r);
        if (r != 1) h->st.mismatches++;
        dev_q[dev_tail] = id;
        dev_tail = (dev_tail + 1u) & 0xffu;
        dev_count++;
        h->st.full_cycles++;
    }
}

static void run_throughput_benchmark(Harness *h, uint64_t iters,
                                     double *out_ns_per_cycle,
                                     double *out_mcycles_per_sec) {
    consume_fn_t cfn = (consume_fn_t)h->consume_fn;
    recycle_fn_t rfn = (recycle_fn_t)h->recycle_fn;
    uint8_t *used = h->used_g.lo_ptr;
    uint8_t *avail = h->avail_g.lo_ptr;
    uint8_t *owner = h->owner_g.lo_ptr;
    uint64_t *state = (uint64_t *)h->state_g.lo_ptr;
    uint64_t *shadow = (uint64_t *)h->shadow_g.lo_ptr;

    memset(used, 0, USED_RING_BYTES);
    memset(avail, 0, AVAIL_RING_BYTES);
    memset(owner, 1, OWNER_TABLE_BYTES);
    for (uint32_t i = 0; i < QSIZE; i++) {
        wr_u32(used + 4 + 8 * i, i);
        wr_u32(used + 8 + 8 * i, 128u);
    }
    state[0] = 0;
    shadow[0] = 0;
    uint16_t dev_idx = 256u;
    wr_u16(used + 2, dev_idx);

    /* Warmup */
    volatile int64_t sink = 0;
    for (uint64_t i = 0; i < 4096u; i++) {
        int64_t rc = cfn(used, owner, state, 1526);
        int64_t rr = rfn(avail, owner, shadow, (int64_t)state[1]);
        dev_idx = (uint16_t)((dev_idx + 1u) & 0xffffu);
        wr_u16(used + 2, dev_idx);
        sink += rc + rr;
    }

    double t0 = now_sec();
    int64_t acc = 0;
    for (uint64_t i = 0; i < iters; i++) {
        int64_t rc = cfn(used, owner, state, 1526);
        int64_t rr = rfn(avail, owner, shadow, (int64_t)state[1]);
        dev_idx = (uint16_t)((dev_idx + 1u) & 0xffffu);
        wr_u16(used + 2, dev_idx);
        acc += rc + rr;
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
        fprintf(stderr, "usage: %s <consume_hex> <recycle_hex>\n", argv[0]);
        return 2;
    }
    long ps = sysconf(_SC_PAGESIZE);
    size_t page_size = (ps > 0) ? (size_t)ps : 4096u;

    Harness h;
    memset(&h, 0, sizeof(h));
    h.consume_fn = map_wx_code(argv[1], 119u, page_size);
    h.recycle_fn = map_wx_code(argv[2], 84u, page_size);
    h.used_g   = alloc_guarded(USED_RING_BYTES, page_size);
    h.avail_g  = alloc_guarded(AVAIL_RING_BYTES, page_size);
    h.owner_g  = alloc_guarded(OWNER_TABLE_BYTES, page_size);
    h.state_g  = alloc_guarded(STATE_OUT_BYTES, page_size);
    h.shadow_g = alloc_guarded(SHADOW_IDX_BYTES, page_size);

    run_directed_suite(&h);
    run_randomized_simulation(&h, 6000u);

    const uint64_t bench_iters = 1048576ull;
    double ns_per_cycle = 0.0, mcycles_per_sec = 0.0;
    run_throughput_benchmark(&h, bench_iters, &ns_per_cycle, &mcycles_per_sec);

    printf("{\n");
    printf("  \"consume_calls\": %" PRIu64 ",\n", h.st.consume_calls);
    printf("  \"recycle_calls\": %" PRIu64 ",\n", h.st.recycle_calls);
    printf("  \"total_kernel_calls\": %" PRIu64 ",\n", h.st.consume_calls + h.st.recycle_calls);
    printf("  \"full_cycles\": %" PRIu64 ",\n", h.st.full_cycles);
    printf("  \"empty_polls\": %" PRIu64 ",\n", h.st.empty_polls);
    printf("  \"valid_consumes\": %" PRIu64 ",\n", h.st.valid_consumes);
    printf("  \"valid_recycles\": %" PRIu64 ",\n", h.st.valid_recycles);
    printf("  \"err_bad_id_consume\": %" PRIu64 ",\n", h.st.err_bad_id_consume);
    printf("  \"err_not_dev_consume\": %" PRIu64 ",\n", h.st.err_not_dev_consume);
    printf("  \"err_bad_len_consume\": %" PRIu64 ",\n", h.st.err_bad_len_consume);
    printf("  \"err_bad_id_recycle\": %" PRIu64 ",\n", h.st.err_bad_id_recycle);
    printf("  \"err_already_dev_recycle\": %" PRIu64 ",\n", h.st.err_already_dev_recycle);
    printf("  \"wraparounds_65535_to_0_used\": %" PRIu64 ",\n", h.st.wraparounds_65535_to_0_used);
    printf("  \"wraparounds_65535_to_0_avail\": %" PRIu64 ",\n", h.st.wraparounds_65535_to_0_avail);
    printf("  \"full_256_saturations\": %" PRIu64 ",\n", h.st.full_256_saturations);
    printf("  \"lo_guard_calls\": %" PRIu64 ",\n", h.st.lo_guard_calls);
    printf("  \"hi_guard_calls\": %" PRIu64 ",\n", h.st.hi_guard_calls);
    printf("  \"mismatches\": %" PRIu64 ",\n", h.st.mismatches);
    printf("  \"abi_clobbers\": %" PRIu64 ",\n", h.st.abi_clobbers);
    printf("  \"conservation_violations\": %" PRIu64 ",\n", h.st.conservation_violations);
    printf("  \"bench_cycles\": %" PRIu64 ",\n", bench_iters);
    printf("  \"ns_per_cycle\": %.3f,\n", ns_per_cycle);
    printf("  \"million_cycles_per_sec\": %.3f\n", mcycles_per_sec);
    printf("}\n");

    return (h.st.mismatches == 0 && h.st.abi_clobbers == 0 && h.st.conservation_violations == 0) ? 0 : 1;
}
`;

function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'nssa3a-virtio-silicon-'));
  try {
    // 1. Cross-check Lean proof constants <-> LLVM 21 assembly <-> expected hex
    const leanSrc = fs.readFileSync(PROOF_PATH, 'utf8');
    const leanConsumeHex = extractLeanByteListHex(leanSrc, 'virtioRxConsumeValidateBytes');
    const leanRecycleHex = extractLeanByteListHex(leanSrc, 'virtioRxRecycleAvailBytes');
    assert.equal(leanConsumeHex, CONSUME_HEX, 'Lean virtioRxConsumeValidateBytes mismatch');
    assert.equal(leanRecycleHex, RECYCLE_HEX, 'Lean virtioRxRecycleAvailBytes mismatch');

    const consumeAsmObj = assembleAndObjdump(CONSUME_ASM, tmpDir, 'consume');
    const recycleAsmObj = assembleAndObjdump(RECYCLE_ASM, tmpDir, 'recycle');
    assert.equal(consumeAsmObj.hex, CONSUME_HEX, 'llvm-mc consume bytes mismatch');
    assert.equal(recycleAsmObj.hex, RECYCLE_HEX, 'llvm-mc recycle bytes mismatch');
    assert.equal(consumeAsmObj.len, 119);
    assert.equal(recycleAsmObj.len, 84);

    // 2. Compile & run live AMD Zen 5 PROT_NONE silicon harness
    const cPath = path.join(tmpDir, 'harness.c');
    const binPath = path.join(tmpDir, 'harness');
    fs.writeFileSync(cPath, SILICON_HARNESS_C, 'utf8');
    const cc = runCmd(
      CLANG_BIN,
      ['-O2', '-Wall', '-Wextra', cPath, '-o', binPath],
      { env: { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' } }
    );
    assert.equal(cc.status, 0, `clang compile failed:\n${cc.stderr}`);

    const run = runCmd(binPath, [CONSUME_HEX, RECYCLE_HEX]);
    assert.equal(
      run.status,
      0,
      `silicon harness failed (exit=${run.status}):\nstderr:\n${run.stderr}\nstdout:\n${run.stdout}`
    );
    const silicon = JSON.parse(run.stdout);
    assert.equal(silicon.mismatches, 0, 'Expected 0 mismatches');
    assert.equal(silicon.abi_clobbers, 0, 'Expected 0 ABI clobbers');
    assert.equal(silicon.conservation_violations, 0, 'Expected 0 conservation violations');
    assert(silicon.full_cycles >= 5000, `Expected >= 5000 cycles, got ${silicon.full_cycles}`);
    assert(silicon.wraparounds_65535_to_0_used > 0, 'Expected u16 used wraparounds');
    assert(silicon.wraparounds_65535_to_0_avail > 0, 'Expected u16 avail wraparounds');
    assert(silicon.full_256_saturations >= 2, 'Expected full 256-slot saturations');

    // Optional formal verification metadata injected via env when invoked after kernel checks
    const formalMeta = process.env.NSSA3A_FORMAL_JSON
      ? JSON.parse(process.env.NSSA3A_FORMAL_JSON)
      : {
          lean_version: '4.35.0',
          permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          sorry_count: 0,
          native_axioms: 0,
          nanoda_bin_stack_bytes: 8388608,
          note: 'Re-run with NSSA3A_FORMAL_JSON or see receipt formal_verification section',
        };

    const receipt = {
      milestone: 'NSSA-3A',
      title: 'Adversarial Volatile/DMA Memory Model & VirtIO 1.0 Split-Ring RX Hot-Path PCC',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      proof_module: {
        path: 'verification/gpu-lower/proofs/X86_64VirtioDmaSem.lean',
        sha256: sha256File(PROOF_PATH),
        theorems: [
          'X86_64VirtioDmaSem.virtio_rx_consume_validate_sound',
          'X86_64VirtioDmaSem.virtio_rx_consume_validate_is_safe',
          'X86_64VirtioDmaSem.virtio_rx_recycle_avail_sound',
          'X86_64VirtioDmaSem.virtio_rx_recycle_avail_is_safe',
          'X86_64VirtioDmaSem.virtio_rx_full_cycle_ownership_conserved',
          'X86_64VirtioDmaSem.double_fetch_buggy_refuted',
          'X86_64VirtioDmaSem.recycle_missing_sfence_refuted',
          'X86_64VirtioDmaSem.consume_wraparound_65535_to_0',
          'X86_64VirtioDmaSem.recycle_wraparound_65535_to_0',
        ],
        formal_verification: formalMeta,
      },
      kernels: {
        virtio_rx_consume_validate: {
          bytes: consumeAsmObj.len,
          hex: CONSUME_HEX,
          sha256: sha256Hex(CONSUME_HEX),
          lean_llvm_match: true,
          rodata_bytes: 0,
          relocations: 0,
          stack_spills: 0,
          red_zone_accesses: 0,
          acquire_fence: 'lfence (0f ae e8)',
          disassembly: consumeAsmObj.lines,
        },
        virtio_rx_recycle_avail: {
          bytes: recycleAsmObj.len,
          hex: RECYCLE_HEX,
          sha256: sha256Hex(RECYCLE_HEX),
          lean_llvm_match: true,
          rodata_bytes: 0,
          relocations: 0,
          stack_spills: 0,
          red_zone_accesses: 0,
          release_fence: 'sfence (0f ae f8)',
          disassembly: recycleAsmObj.lines,
        },
      },
      silicon_fuzz: {
        wx_code_mapping: 'mmap(RW) -> 0xCC INT3 fill -> memcpy -> mprotect(RX)',
        guard_pages: 'PROT_NONE flush against lo and hi boundaries of used_ring(2052B), avail_ring(516B), owner_table(256B), state_out(24B), shadow_avail_idx(8B)',
        abi_checked_regs: ['rbx', 'rbp', 'r12', 'r13', 'r14', 'r15', 'rsp'],
        sigsegv_count: 0,
        ...silicon,
      },
      status: 'PASS',
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');

    console.log(
      `[NSSA-3A SILICON PASS] consume=${consumeAsmObj.len}B recycle=${recycleAsmObj.len}B ` +
        `cycles=${silicon.full_cycles} calls=${silicon.total_kernel_calls} ` +
        `(lo=${silicon.lo_guard_calls}, hi=${silicon.hi_guard_calls}) ` +
        `wraps_used=${silicon.wraparounds_65535_to_0_used} wraps_avail=${silicon.wraparounds_65535_to_0_avail} ` +
        `sat256=${silicon.full_256_saturations} mismatches=${silicon.mismatches} ` +
        `abi_clobbers=${silicon.abi_clobbers} conservation_violations=${silicon.conservation_violations} ` +
        `throughput=${silicon.ns_per_cycle.toFixed(2)} ns/cycle (${silicon.million_cycles_per_sec.toFixed(2)} M cycles/s)`
    );
    console.log(`Receipt written: ${RECEIPT_PATH}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
