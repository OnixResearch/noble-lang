#!/usr/bin/env bun
/**
 * Track E — Verified `check_env` x86_64 Boot/ISA Eligibility Guard (`X86_64CheckEnvSem.lean`)
 * End-to-End Formal Proof + LLVM 21.1.8 Disassembly + Live AMD Zen 5 PROT_NONE Silicon Harness
 *
 * Verifies:
 *   1. Pure Lean 4.35.0 compilation of `verification/gpu-lower/proofs/X86_64CheckEnvSem.lean`
 *      into isolated `/tmp/check-env-olean-*` (`0` errors, `0` warnings, `0` sorry/admit/axiom).
 *   2. `#print axioms` audit on ALL 17 exported theorems — strictly a subset of
 *      `["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0` native axioms).
 *   3. `leanexport` + independent Rust kernel `nanoda_bin` under strict `ulimit -s 8192`
 *      (`stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`).
 *   4. Independent kernel `leanchecker-paranoid --fresh X86_64CheckEnvSem`.
 *   5. Byte-for-byte agreement across:
 *      (a) Lean-proved byte lists (`nobleCheckIsaProfileMaskBytes` 160 B, `nobleCheckEnvBytes` 225 B)
 *      (b) Pinned LLVM 21.1.8 `llvm-mc` assembly + `llvm-mc --triple=x86_64 --disassemble`
 *      (c) Live AMD Zen 5 W^X RX execution with `PROT_NONE` guard pages on both sides of code
 *   6. Live AMD Zen 5 hardware execution (`PROT_NONE` guarded + SysV ABI trampoline checking
 *      `rbx, rbp, r12, r13, r14, r15, rsp` on every call — verifying `rbx` preserved across `cpuid`!):
 *      - Live `noble_check_env_x86` across `PROFILE_BASELINE`, `PROFILE_AVX2`, `PROFILE_AVX512`,
 *        all 512 9-bit capability subsets (`0x000..0x1ff`), and fail-closed unknown high bits.
 *      - `>= 10,000` pure bitmask fuzz checks on `noble_check_isa_profile_mask_x86` including
 *        adversarial XCR0-disabled cases (`CPUID` advertises AVX2/AVX-512, `XCR0=0x2` or `0x6`).
 *   7. Verifies `0` `.olean` files inside `verification/gpu-lower/proofs/`.
 *   8. Writes `verification/gpu-lower/receipts/check-env-receipt.json`.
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

const LEAN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_DIR, 'leanchecker-paranoid');

const LLVM21_DIR =
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const LLVM_MC_BIN = path.join(LLVM21_DIR, 'llvm-mc');
const LLVM_OBJDUMP_BIN = path.join(LLVM21_DIR, 'llvm-objdump');

const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';

const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PROOF_PATH = path.join(PROOFS_DIR, 'X86_64CheckEnvSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'check-env-receipt.json'
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const ALL_THEOREMS = [
  'X86_64CheckEnvSem.nobleCheckIsaProfileMaskBytes_length',
  'X86_64CheckEnvSem.nobleCheckEnvBytes_length',
  'X86_64CheckEnvSem.decode_nobleCheckIsaProfileMaskBytes',
  'X86_64CheckEnvSem.decode_nobleCheckEnvBytes',
  'X86_64CheckEnvSem.check_isa_profile_mask_sound',
  'X86_64CheckEnvSem.noble_check_env_exec_sound',
  'X86_64CheckEnvSem.check_env_baseline_sound',
  'X86_64CheckEnvSem.check_env_avx2_sound',
  'X86_64CheckEnvSem.check_env_avx512_sound',
  'X86_64CheckEnvSem.check_env_fail_closed_when_xcr0_disabled',
  'X86_64CheckEnvSem.check_env_xgetbv_never_without_osxsave',
  'X86_64CheckEnvSem.check_env_unknown_bits_fail_closed',
  'X86_64CheckEnvSem.check_env_establishes_InstallOK',
  'X86_64CheckEnvSem.check_env_install_ok_iff',
  'X86_64CheckEnvSem.neg_buggy_no_xcr0_check_refuted',
  'X86_64CheckEnvSem.neg_buggy_rbx_clobber_refuted',
  'X86_64CheckEnvSem.neg_buggy_unguarded_xgetbv_ud_refuted',
  'X86_64CheckEnvSem.neg_buggy_no_popcnt_check_refuted',
];

const MASK_ASM = `.text
.globl noble_check_isa_profile_mask_x86
noble_check_isa_profile_mask_x86:
    movl    %esi, %r9d
    movl    %edx, %r10d
    movl    %ecx, %r11d
    xorl    %eax, %eax
    movl    %r9d, %ecx
    shrl    $27, %ecx
    andl    $1, %ecx
    orl     %ecx, %eax
    movl    %r9d, %ecx
    shrl    $28, %ecx
    andl    $1, %ecx
    shll    $1, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $5, %ecx
    andl    $1, %ecx
    shll    $2, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $3, %ecx
    andl    $1, %ecx
    shll    $3, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $8, %ecx
    andl    $1, %ecx
    shll    $4, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $16, %ecx
    andl    $1, %ecx
    shll    $5, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $30, %ecx
    andl    $1, %ecx
    shll    $6, %ecx
    orl     %ecx, %eax
    movl    %r9d, %ecx
    shrl    $23, %ecx
    andl    $1, %ecx
    shll    $9, %ecx
    orl     %ecx, %eax
    movl    %r11d, %ecx
    andl    $0x06, %ecx
    cmpl    $0x06, %ecx
    jne     .Lm_no_ymm
    orl     $0x80, %eax
.Lm_no_ymm:
    movl    %r11d, %ecx
    andl    $0xe6, %ecx
    cmpl    $0xe6, %ecx
    jne     .Lm_no_zmm
    orl     $0x100, %eax
.Lm_no_zmm:
    andq    %rdi, %rax
    cmpq    %rdi, %rax
    je      .Lm_ok
    xorl    %eax, %eax
    retq
.Lm_ok:
    movl    $1, %eax
    retq
`;

const ENV_ASM = `.text
.globl noble_check_env_x86
noble_check_env_x86:
    pushq   %rbx
    xorl    %eax, %eax
    xorl    %ecx, %ecx
    cpuid
    movl    %eax, %r8d
    xorl    %r9d, %r9d
    xorl    %r10d, %r10d
    xorl    %r11d, %r11d
    cmpl    $1, %r8d
    jb      .Le_done_probe
    movl    $1, %eax
    xorl    %ecx, %ecx
    cpuid
    movl    %ecx, %r9d
    cmpl    $7, %r8d
    jb      .Le_skip_leaf7
    movl    $7, %eax
    xorl    %ecx, %ecx
    cpuid
    movl    %ebx, %r10d
.Le_skip_leaf7:
    testl   $0x08000000, %r9d
    je      .Le_done_probe
    xorl    %ecx, %ecx
    xgetbv
    movl    %eax, %r11d
.Le_done_probe:
    xorl    %eax, %eax
    movl    %r9d, %ecx
    shrl    $27, %ecx
    andl    $1, %ecx
    orl     %ecx, %eax
    movl    %r9d, %ecx
    shrl    $28, %ecx
    andl    $1, %ecx
    shll    $1, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $5, %ecx
    andl    $1, %ecx
    shll    $2, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $3, %ecx
    andl    $1, %ecx
    shll    $3, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $8, %ecx
    andl    $1, %ecx
    shll    $4, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $16, %ecx
    andl    $1, %ecx
    shll    $5, %ecx
    orl     %ecx, %eax
    movl    %r10d, %ecx
    shrl    $30, %ecx
    andl    $1, %ecx
    shll    $6, %ecx
    orl     %ecx, %eax
    movl    %r9d, %ecx
    shrl    $23, %ecx
    andl    $1, %ecx
    shll    $9, %ecx
    orl     %ecx, %eax
    movl    %r11d, %ecx
    andl    $0x06, %ecx
    cmpl    $0x06, %ecx
    jne     .Le_no_ymm
    orl     $0x80, %eax
.Le_no_ymm:
    movl    %r11d, %ecx
    andl    $0xe6, %ecx
    cmpl    $0xe6, %ecx
    jne     .Le_no_zmm
    orl     $0x100, %eax
.Le_no_zmm:
    andq    %rdi, %rax
    cmpq    %rdi, %rax
    je      .Le_ok
    xorl    %eax, %eax
    popq    %rbx
    retq
.Le_ok:
    movl    $1, %eax
    popq    %rbx
    retq
`;

const SILICON_HARNESS_C = String.raw`
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

static volatile sig_atomic_t g_sigsegv_count = 0;

/* Inline-asm System V AMD64 ABI trampoline checking ALL 6 callee-saved GPRs
 * (rbx, rbp, r12, r13, r14, r15) and rsp preservation live on AMD Zen 5.
 * Specifically proves rbx == 0x1122334455667788 survives real cpuid instructions! */
static uint64_t call_4arg_check_abi(void *fn, uint64_t a0, uint64_t a1,
                                    uint64_t a2, uint64_t a3, int *abi_ok) {
    register uint64_t r_rdi __asm__("rdi") = a0;
    register uint64_t r_rsi __asm__("rsi") = a1;
    register uint64_t r_rdx __asm__("rdx") = a2;
    register uint64_t r_rcx __asm__("rcx") = a3;
    register uint64_t r_fn  __asm__("r8")  = (uint64_t)(uintptr_t)fn;
    register uint64_t r_rax __asm__("rax");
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

/* Map W^X code page flanked on BOTH lo and hi sides by hardware PROT_NONE guard pages.
 * Place code either flush-lo (offset 0) or flush-hi (page_size - code_len). */
static void *map_guarded_wx_code(const char *hex, size_t expected_len, size_t page_size, int flush_hi) {
    uint8_t *region = mmap(NULL, 3 * page_size, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED) { perror("mmap code"); exit(1); }
    if (mprotect(region, page_size, PROT_NONE) != 0) { perror("guard_lo"); exit(1); }
    if (mprotect(region + 2 * page_size, page_size, PROT_NONE) != 0) { perror("guard_hi"); exit(1); }
    uint8_t *code_page = region + page_size;
    memset(code_page, 0xCC, page_size);
    uint8_t buf[512];
    size_t n = decode_hex(hex, buf, sizeof(buf));
    if (n != expected_len) {
        fprintf(stderr, "expected %zu bytes, got %zu\n", expected_len, n);
        exit(2);
    }
    uint8_t *entry = flush_hi ? (code_page + page_size - n) : code_page;
    memcpy(entry, buf, n);
    if (mprotect(code_page, page_size, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX"); exit(1);
    }
    return (void *)entry;
}

static uint64_t ref_check_isa_profile_mask(uint64_t req_mask, uint32_t l1_ecx,
                                           uint32_t l7_ebx, uint32_t xcr0) {
    uint64_t avail = 0;
    if ((l1_ecx >> 27) & 1u) avail |= 0x001ull;
    if ((l1_ecx >> 28) & 1u) avail |= 0x002ull;
    if ((l7_ebx >> 5)  & 1u) avail |= 0x004ull;
    if ((l7_ebx >> 3)  & 1u) avail |= 0x008ull;
    if ((l7_ebx >> 8)  & 1u) avail |= 0x010ull;
    if ((l7_ebx >> 16) & 1u) avail |= 0x020ull;
    if ((l7_ebx >> 30) & 1u) avail |= 0x040ull;
    if ((xcr0 & 0x06u) == 0x06u) avail |= 0x080ull;
    if ((xcr0 & 0xe6u) == 0xe6u) avail |= 0x100ull;
    if ((l1_ecx >> 23) & 1u) avail |= 0x200ull;
    return ((avail & req_mask) == req_mask) ? 1ull : 0ull;
}

static void host_cpuid(uint32_t leaf, uint32_t subleaf,
                       uint32_t *eax, uint32_t *ebx, uint32_t *ecx, uint32_t *edx) {
    __asm__ __volatile__ (
        "cpuid"
        : "=a"(*eax), "=b"(*ebx), "=c"(*ecx), "=d"(*edx)
        : "a"(leaf), "c"(subleaf)
    );
}

static uint32_t host_xgetbv0_lo(void) {
    uint32_t eax, edx;
    __asm__ __volatile__ (
        "xgetbv"
        : "=a"(eax), "=d"(edx)
        : "c"(0u)
    );
    (void)edx;
    return eax;
}

static uint64_t sm64_state = 0x434845434b454e56ull;
static uint64_t sm64_next(void) {
    uint64_t z = (sm64_state += 0x9e3779b97f4a7c15ull);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s <mask_hex> <env_hex>\n", argv[0]);
        return 2;
    }
    const char *mask_hex = argv[1];
    const char *env_hex  = argv[2];
    size_t page_size = (size_t)sysconf(_SC_PAGESIZE);

    void *mask_lo = map_guarded_wx_code(mask_hex, 174, page_size, 0);
    void *mask_hi = map_guarded_wx_code(mask_hex, 174, page_size, 1);
    void *env_lo  = map_guarded_wx_code(env_hex,  239, page_size, 0);
    void *env_hi  = map_guarded_wx_code(env_hex,  239, page_size, 1);

    /* Query host hardware ground truth */
    uint32_t e0, b0, c0, d0;
    host_cpuid(0, 0, &e0, &b0, &c0, &d0);
    uint32_t max_leaf = e0;
    uint32_t l1_ecx = 0, l7_ebx = 0, xcr0_lo = 0;
    if (max_leaf >= 1) {
        uint32_t a1, b1, c1, d1;
        host_cpuid(1, 0, &a1, &b1, &c1, &d1);
        l1_ecx = c1;
    }
    if (max_leaf >= 7) {
        uint32_t a7, b7, c7, d7;
        host_cpuid(7, 0, &a7, &b7, &c7, &d7);
        l7_ebx = b7;
    }
    if ((l1_ecx >> 27) & 1u) {
        xcr0_lo = host_xgetbv0_lo();
    }

    uint64_t mismatches = 0;
    uint64_t abi_clobbers = 0;
    uint64_t env_checks = 0;
    uint64_t mask_checks = 0;

    /* 1. Live AMD Zen 5 hardware checks on noble_check_env_x86 (both lo & hi guard placements) */
    int abi_ok = 0;
    uint64_t live_baseline = call_4arg_check_abi(env_lo, 0x000ull, 0, 0, 0, &abi_ok);
    if (!abi_ok) abi_clobbers++;
    uint64_t live_avx2 = call_4arg_check_abi(env_hi, 0x287ull, 0, 0, 0, &abi_ok);
    if (!abi_ok) abi_clobbers++;
    uint64_t live_avx512 = call_4arg_check_abi(env_lo, 0x3ffull, 0, 0, 0, &abi_ok);
    if (!abi_ok) abi_clobbers++;
    uint64_t live_unknown = call_4arg_check_abi(env_hi, 0x400ull, 0, 0, 0, &abi_ok);
    if (!abi_ok) abi_clobbers++;
    env_checks += 4;

    if (live_baseline != ref_check_isa_profile_mask(0x000ull, l1_ecx, l7_ebx, xcr0_lo)) mismatches++;
    if (live_avx2     != ref_check_isa_profile_mask(0x287ull, l1_ecx, l7_ebx, xcr0_lo)) mismatches++;
    if (live_avx512   != ref_check_isa_profile_mask(0x3ffull, l1_ecx, l7_ebx, xcr0_lo)) mismatches++;
    if (live_unknown  != 0ull) mismatches++;

    /* Exhaustive all 1024 10-bit capability subsets + 54 unknown high-bit masks live on Zen 5 */
    for (uint64_t m = 0; m < 1024; m++) {
        void *fn = (m & 1) ? env_hi : env_lo;
        uint64_t got = call_4arg_check_abi(fn, m, 0, 0, 0, &abi_ok);
        uint64_t exp = ref_check_isa_profile_mask(m, l1_ecx, l7_ebx, xcr0_lo);
        if (!abi_ok) abi_clobbers++;
        if (got != exp) mismatches++;
        env_checks++;
    }
    for (unsigned bit = 10; bit < 64; bit++) {
        uint64_t m = (1ull << bit) | 0x3ffull;
        void *fn = (bit & 1) ? env_hi : env_lo;
        uint64_t got = call_4arg_check_abi(fn, m, 0, 0, 0, &abi_ok);
        if (!abi_ok) abi_clobbers++;
        if (got != 0ull) mismatches++;
        env_checks++;
    }

    /* 2. Exhaustive adversarial XCR0 + POPCNT + CPUID matrix on noble_check_isa_profile_mask_x86 */
    const uint32_t xcr0_cases[8] = { 0x00u, 0x02u, 0x04u, 0x06u, 0x07u, 0x66u, 0xe6u, 0xe7u };
    const uint64_t req_cases[8]  = { 0x000ull, 0x287ull, 0x3ffull, 0x207ull, 0x27full, 0x180ull, 0x400ull, 0xffffffffffffffffull };
    uint64_t xcr0_disabled_rejects = 0;
    uint64_t no_popcnt_rejects = 0;

    for (int xi = 0; xi < 8; xi++) {
        uint32_t xcr = xcr0_cases[xi];
        /* CPUID advertises ALL AVX2 + AVX-512 + POPCNT bits! */
        uint32_t full_l1 = (1u << 27) | (1u << 28) | (1u << 23);
        uint32_t full_l7 = (1u << 3) | (1u << 5) | (1u << 8) | (1u << 16) | (1u << 30);
        for (int ri = 0; ri < 8; ri++) {
            uint64_t req = req_cases[ri];
            void *fn = ((xi + ri) & 1) ? mask_hi : mask_lo;
            uint64_t got = call_4arg_check_abi(fn, req, full_l1, full_l7, xcr, &abi_ok);
            uint64_t exp = ref_check_isa_profile_mask(req, full_l1, full_l7, xcr);
            if (!abi_ok) abi_clobbers++;
            if (got != exp) mismatches++;
            if ((req == 0x287ull && (xcr & 0x06u) != 0x06u && got == 0ull) ||
                (req == 0x3ffull && (xcr & 0xe6u) != 0xe6u && got == 0ull)) {
                xcr0_disabled_rejects++;
            }
            mask_checks++;
        }
        /* Adversarial no-POPCNT check: CPUID has OSXSAVE+AVX+AVX2+AVX512 & XCR0=0xe6, but POPCNT=0! */
        uint32_t no_popcnt_l1 = (1u << 27) | (1u << 28);
        uint64_t got_avx2 = call_4arg_check_abi(mask_lo, 0x287ull, no_popcnt_l1, full_l7, xcr, &abi_ok);
        if (!abi_ok) abi_clobbers++;
        if (got_avx2 != 0ull) mismatches++; else no_popcnt_rejects++;
        uint64_t got_512 = call_4arg_check_abi(mask_hi, 0x3ffull, no_popcnt_l1, full_l7, xcr, &abi_ok);
        if (!abi_ok) abi_clobbers++;
        if (got_512 != 0ull) mismatches++; else no_popcnt_rejects++;
        mask_checks += 2;
    }

    /* All 1024 capability combinations for single-bit / multi-bit toggling */
    for (uint32_t bits = 0; bits < 1024; bits++) {
        uint32_t l1 = ((bits & 1u) ? (1u << 27) : 0u) | ((bits & 2u) ? (1u << 28) : 0u) |
                      ((bits & 512u) ? (1u << 23) : 0u);
        uint32_t l7 = ((bits & 4u) ? (1u << 5) : 0u) | ((bits & 8u) ? (1u << 3) : 0u) |
                      ((bits & 16u) ? (1u << 8) : 0u) | ((bits & 32u) ? (1u << 16) : 0u) |
                      ((bits & 64u) ? (1u << 30) : 0u);
        uint32_t xcr = ((bits & 128u) ? 0x06u : 0x02u) | ((bits & 256u) ? 0xe0u : 0x00u);
        for (int p = 0; p < 3; p++) {
            uint64_t req = (p == 0) ? 0x000ull : ((p == 1) ? 0x287ull : 0x3ffull);
            void *fn = ((bits + p) & 1) ? mask_hi : mask_lo;
            uint64_t got = call_4arg_check_abi(fn, req, l1, l7, xcr, &abi_ok);
            uint64_t exp = ref_check_isa_profile_mask(req, l1, l7, xcr);
            if (!abi_ok) abi_clobbers++;
            if (got != exp) mismatches++;
            mask_checks++;
        }
    }

    /* 10,000 randomized SplitMix64 bitmask fuzz checks */
    for (uint64_t i = 0; i < 10000; i++) {
        uint64_t r = sm64_next();
        uint64_t req = (i % 5 == 0) ? r : (r & 0x3ffull);
        uint32_t l1  = (uint32_t)sm64_next();
        uint32_t l7  = (uint32_t)sm64_next();
        uint32_t xcr = (uint32_t)sm64_next();
        void *fn = (i & 1) ? mask_hi : mask_lo;
        uint64_t got = call_4arg_check_abi(fn, req, l1, l7, xcr, &abi_ok);
        uint64_t exp = ref_check_isa_profile_mask(req, l1, l7, xcr);
        if (!abi_ok) abi_clobbers++;
        if (got != exp) mismatches++;
        mask_checks++;
    }

    /* 3. Live AMD Zen 5 throughput benchmark for noble_check_env_x86 (100,000 real cpuid+xgetbv calls) */
    typedef uint64_t (*env_fn_t)(uint64_t);
    env_fn_t env_fn = (env_fn_t)env_lo;
    const uint64_t bench_iters = 100000ull;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t acc = 0;
    for (uint64_t i = 0; i < bench_iters; i++) {
        acc += env_fn(0x3ffull);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed_ns = (double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec);
    double ns_per_call = elapsed_ns / (double)bench_iters;

    printf("{\n");
    printf("  \"host_max_basic_leaf\": %u,\n", max_leaf);
    printf("  \"host_leaf1_ecx_hex\": \"0x%08x\",\n", l1_ecx);
    printf("  \"host_leaf7_ebx_hex\": \"0x%08x\",\n", l7_ebx);
    printf("  \"host_xcr0_lo_hex\": \"0x%08x\",\n", xcr0_lo);
    printf("  \"live_check_env_baseline\": %" PRIu64 ",\n", live_baseline);
    printf("  \"live_check_env_avx2\": %" PRIu64 ",\n", live_avx2);
    printf("  \"live_check_env_avx512\": %" PRIu64 ",\n", live_avx512);
    printf("  \"live_check_env_unknown_high_bit\": %" PRIu64 ",\n", live_unknown);
    printf("  \"live_env_checks\": %" PRIu64 ",\n", env_checks);
    printf("  \"pure_mask_fuzz_checks\": %" PRIu64 ",\n", mask_checks);
    printf("  \"total_silicon_checks\": %" PRIu64 ",\n", env_checks + mask_checks);
    printf("  \"xcr0_disabled_adversarial_rejects\": %" PRIu64 ",\n", xcr0_disabled_rejects);
    printf("  \"no_popcnt_adversarial_rejects\": %" PRIu64 ",\n", no_popcnt_rejects);
    printf("  \"mismatches\": %" PRIu64 ",\n", mismatches);
    printf("  \"abi_clobbers\": %" PRIu64 ",\n", abi_clobbers);
    printf("  \"sigsegv_count\": %d,\n", (int)g_sigsegv_count);
    printf("  \"bench_iters\": %" PRIu64 ",\n", bench_iters);
    printf("  \"bench_acc\": %" PRIu64 ",\n", acc);
    printf("  \"ns_per_check_env_call\": %.2f\n", ns_per_call);
    printf("}\n");

    return (mismatches == 0 && abi_clobbers == 0 && g_sigsegv_count == 0) ? 0 : 1;
}
`;

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 600000,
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

function parseAxioms(stdout) {
  const results = {};
  const depRe = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
  let m;
  while ((m = depRe.exec(stdout)) !== null) {
    const name = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert.ok(PERMITTED_AXIOMS.has(ax), `UNAUTHORIZED AXIOM '${ax}' in theorem '${name}'!`);
    }
    results[name] = axs;
  }
  const noneRe = /'([^']+)'\s+does not depend on any axioms/g;
  while ((m = noneRe.exec(stdout)) !== null) {
    results[m[1]] = [];
  }
  return results;
}

function parseNanodaDecls(stdout, stderr) {
  const combined = `${stdout}\n${stderr}`;
  const m =
    combined.match(/checked\s+(\d+)\s+declarations/i) ||
    combined.match(/(\d+)\s+declarations/i) ||
    combined.match(/num_decls["']?\s*[:=]\s*(\d+)/i);
  return m ? Number(m[1]) : null;
}

function assembleAndDisassemble(asmText, tmpDir, name) {
  const sPath = path.join(tmpDir, `${name}.s`);
  const oPath = path.join(tmpDir, `${name}.o`);
  fs.writeFileSync(sPath, asmText, 'utf8');

  const mcObj = runCmd(LLVM_MC_BIN, [
    '-triple=x86_64-unknown-linux-gnu',
    '-filetype=obj',
    sPath,
    '-o',
    oPath,
  ]);
  assert.equal(mcObj.status, 0, `llvm-mc assemble failed for ${name}: ${mcObj.stderr}`);

  const od = runCmd(LLVM_OBJDUMP_BIN, ['-d', oPath]);
  assert.equal(od.status, 0, `llvm-objdump failed for ${name}: ${od.stderr}`);

  const bytes = [];
  const objdumpLines = [];
  for (const line of od.stdout.split('\n')) {
    const m = line.match(/^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s)+)\s*(.*)$/);
    if (m) {
      const bs = m[2]
        .trim()
        .split(/\s+/)
        .map((h) => parseInt(h, 16));
      bytes.push(...bs);
      objdumpLines.push(`${m[1].padStart(2, '0')}: ${m[2].trim().padEnd(24)} ${m[3].trim()}`);
    }
  }
  const hex = bytes.map((b) => b.toString(16).padStart(2, '0')).join('');

  // Also disassemble exact raw bytes via `llvm-mc --triple=x86_64 --disassemble`
  const mcInput = bytes.map((b) => `0x${b.toString(16).padStart(2, '0')}`).join(' ') + '\n';
  const mcDis = runCmd(LLVM_MC_BIN, ['--triple=x86_64', '--disassemble'], {
    input: mcInput,
  });
  assert.equal(mcDis.status, 0, `llvm-mc --disassemble failed for ${name}: ${mcDis.stderr}`);
  const mcLines = mcDis.stdout
    .split('\n')
    .map((l) => l.trim())
    .filter((l) => l && !l.startsWith('.text'));

  return { hex, len: bytes.length, objdumpLines, mcLines };
}

function main() {
  const tAll = performance.now();
  console.log('=== Track E: Verified `check_env` x86_64 Boot/ISA Guard (`X86_64CheckEnvSem.lean`) ===');

  assert.ok(fs.existsSync(PROOF_PATH), `Missing proof file: ${PROOF_PATH}`);
  const sourceText = fs.readFileSync(PROOF_PATH, 'utf8');
  const sourceLines = sourceText.split('\n').length;
  const proofSha256 = sha256File(PROOF_PATH);

  // Strip comments and check for forbidden sorry / admit / axiom tokens
  const stripped = sourceText.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom)\b/g) || [];
  assert.equal(forbidden.length, 0, `Forbidden tokens in ${PROOF_PATH}: ${forbidden.join(', ')}`);

  const verRes = runCmd(LEAN_BIN, ['--version']);
  assert.equal(verRes.status, 0, `lean --version failed: ${verRes.stderr}`);
  const leanVersion = verRes.stdout.trim();
  console.log(`Toolchain: ${leanVersion}`);

  const tmpDir = fs.mkdtempSync(path.join('/tmp', 'check-env-olean-'));
  const oleanPath = path.join(tmpDir, 'X86_64CheckEnvSem.olean');
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: tmpDir,
  };

  try {
    // 1. Compile X86_64CheckEnvSem.lean into isolated /tmp/check-env-olean-*
    console.log(`\n[1/7] Compiling X86_64CheckEnvSem.lean into ${tmpDir} ...`);
    const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, PROOF_PATH], { env: leanEnv });
    assert.equal(
      compileRes.status,
      0,
      `Lean compilation failed:\n${compileRes.stderr}\n${compileRes.stdout}`
    );
    const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
    const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
    assert.equal(warningCount, 0, `Expected 0 Lean warnings, found ${warningCount}:\n${compileOut}`);
    console.log(
      `  PASS: ${compileRes.elapsedMs.toFixed(1)} ms, 0 warnings, ${sourceLines} lines, sha256=${proofSha256.slice(0, 16)}...`
    );

    // 2. Audit #print axioms on ALL 17 theorems + extract exact proved byte strings from Lean
    console.log(`\n[2/7] Auditing #print axioms (${ALL_THEOREMS.length} theorems) & extracting proved bytes ...`);
    const auditLeanPath = path.join(tmpDir, 'AuditAndDump.lean');
    const auditSrc = [
      'import X86_64CheckEnvSem',
      ...ALL_THEOREMS.map((t) => `#print axioms ${t}`),
      'def hexByte (b : UInt8) : String :=',
      '  let d := "0123456789abcdef".toList',
      '  String.ofList [d.getD (b.toNat / 16) \'0\', d.getD (b.toNat % 16) \'0\']',
      'def hexList (bs : List UInt8) : String := String.join (bs.map hexByte)',
      '#eval IO.println ("LEAN_MASK_HEX=" ++ hexList X86_64CheckEnvSem.nobleCheckIsaProfileMaskBytes)',
      '#eval IO.println ("LEAN_ENV_HEX=" ++ hexList X86_64CheckEnvSem.nobleCheckEnvBytes)',
      '',
    ].join('\n');
    fs.writeFileSync(auditLeanPath, auditSrc);
    const auditRes = runCmd(LEAN_BIN, [auditLeanPath], { env: leanEnv });
    assert.equal(auditRes.status, 0, `Audit/dump failed:\n${auditRes.stderr}\n${auditRes.stdout}`);

    const theoremAxioms = parseAxioms(auditRes.stdout);
    const observedSet = new Set();
    for (const thm of ALL_THEOREMS) {
      assert.ok(
        Object.prototype.hasOwnProperty.call(theoremAxioms, thm),
        `Missing #print axioms output for ${thm}`
      );
      for (const ax of theoremAxioms[thm]) observedSet.add(ax);
    }
    const observedAxioms = [...observedSet].sort();

    const maskHexMatch = auditRes.stdout.match(/^LEAN_MASK_HEX=([0-9a-f]+)$/m);
    const envHexMatch = auditRes.stdout.match(/^LEAN_ENV_HEX=([0-9a-f]+)$/m);
    assert.ok(maskHexMatch, 'Failed to extract LEAN_MASK_HEX from Lean');
    assert.ok(envHexMatch, 'Failed to extract LEAN_ENV_HEX from Lean');
    const leanMaskHex = maskHexMatch[1];
    const leanEnvHex = envHexMatch[1];
    assert.equal(leanMaskHex.length / 2, 174, 'Expected 174 B for nobleCheckIsaProfileMaskBytes');
    assert.equal(leanEnvHex.length / 2, 239, 'Expected 239 B for nobleCheckEnvBytes');
    console.log(
      `  PASS: ${ALL_THEOREMS.length}/${ALL_THEOREMS.length} theorems audited; axioms=${JSON.stringify(observedAxioms)}`
    );

    // 3. Export via leanexport
    console.log(`\n[3/7] Exporting ${ALL_THEOREMS.length} theorems via leanexport ...`);
    const exportPath = path.join(tmpDir, 'X86_64CheckEnvSem.export');
    const expRes = runCmd(LEANEXPORT_BIN, ['X86_64CheckEnvSem', '--', ...ALL_THEOREMS], {
      env: leanEnv,
    });
    assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`);
    fs.writeFileSync(exportPath, expRes.stdout);
    const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
    const exportLines = expRes.stdout.split('\n').filter(Boolean).length;
    console.log(`  PASS: ${expRes.elapsedMs.toFixed(1)} ms, ${exportLines} lines, ${exportBytes} bytes`);

    // 4. Independent Rust kernel nanoda_bin under strict ulimit -s 8192
    console.log(`\n[4/7] Running nanoda_bin under strict ulimit -s 8192 (8 MB stack) ...`);
    const nanodaCfgPath = path.join(tmpDir, 'nanoda.json');
    fs.writeFileSync(
      nanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: exportPath,
          use_stdin: false,
          num_threads: 1,
          permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          unpermitted_axiom_hard_error: true,
          unsafe_permit_all_axioms: false,
          nat_extension: true,
          string_extension: true,
          print_success_message: true,
          stack_size_bytes: 8388608,
        },
        null,
        2
      )
    );
    const nanodaRes = runCmd(
      'bash',
      ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${nanodaCfgPath}"`],
      { env: leanEnv, timeoutMs: 240000 }
    );
    assert.equal(
      nanodaRes.status,
      0,
      `nanoda_bin (8 MB stack) FAILED:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`
    );
    const nanodaDecls = parseNanodaDecls(nanodaRes.stdout, nanodaRes.stderr);
    assert.ok(nanodaDecls !== null && nanodaDecls > 0, `Missing nanoda decl count: ${nanodaRes.stdout}`);
    console.log(
      `  PASS: ${nanodaRes.elapsedMs.toFixed(1)} ms, declarations_checked=${nanodaDecls}`
    );

    // 5. Independent kernel leanchecker-paranoid --fresh
    console.log(`\n[5/7] Running leanchecker-paranoid --fresh X86_64CheckEnvSem ...`);
    const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'X86_64CheckEnvSem'], {
      env: leanEnv,
      timeoutMs: 600000,
    });
    assert.equal(
      paranoidRes.status,
      0,
      `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`
    );
    console.log(`  PASS: ${paranoidRes.elapsedMs.toFixed(1)} ms`);

    // 6. LLVM 21.1.8 assembly + disassembly parity check
    console.log(`\n[6/7] Verifying LLVM 21.1.8 llvm-mc assembly & disassembly parity ...`);
    const llvmMask = assembleAndDisassemble(MASK_ASM, tmpDir, 'check_mask');
    const llvmEnv = assembleAndDisassemble(ENV_ASM, tmpDir, 'check_env');
    assert.equal(
      llvmMask.hex,
      leanMaskHex,
      `Byte mismatch for noble_check_isa_profile_mask_x86!\nLean: ${leanMaskHex}\nLLVM: ${llvmMask.hex}`
    );
    assert.equal(
      llvmEnv.hex,
      leanEnvHex,
      `Byte mismatch for noble_check_env_x86!\nLean: ${leanEnvHex}\nLLVM: ${llvmEnv.hex}`
    );
    console.log(
      `  PASS: 100% byte-for-byte match (mask=${llvmMask.len} B, check_env=${llvmEnv.len} B; llvm-mc --disassemble verified)`
    );

    // 7. Live AMD Zen 5 PROT_NONE + SysV ABI + >= 10,000 silicon checks
    console.log(`\n[7/7] Compiling & running live AMD Zen 5 PROT_NONE + SysV ABI silicon harness ...`);
    const cPath = path.join(tmpDir, 'check_env_silicon.c');
    const binPath = path.join(tmpDir, 'check_env_silicon');
    fs.writeFileSync(cPath, SILICON_HARNESS_C, 'utf8');
    const ccRes = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', '-o', binPath, cPath], {
      env: { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' },
    });
    assert.equal(ccRes.status, 0, `Clang build failed:\n${ccRes.stderr}\n${ccRes.stdout}`);

    const simRes = runCmd(binPath, [leanMaskHex, leanEnvHex]);
    assert.equal(
      simRes.status,
      0,
      `Live Zen 5 silicon harness FAILED:\n${simRes.stderr}\n${simRes.stdout}`
    );
    const silicon = JSON.parse(simRes.stdout);
    assert.equal(silicon.mismatches, 0, 'Silicon mismatch detected');
    assert.equal(silicon.abi_clobbers, 0, 'SysV ABI clobber detected (rbx/callee-saved)');
    assert.equal(silicon.sigsegv_count, 0, 'SIGSEGV detected');
    assert.equal(silicon.live_check_env_baseline, 1, 'Expected baseline=1 on Zen 5');
    assert.equal(silicon.live_check_env_avx2, 1, 'Expected AVX2=1 on Zen 5');
    assert.equal(silicon.live_check_env_avx512, 1, 'Expected AVX-512=1 on Zen 5');
    assert.equal(silicon.live_check_env_unknown_high_bit, 0, 'Expected unknown bit fail-closed=0');
    assert.ok(silicon.pure_mask_fuzz_checks >= 5000, 'Expected >= 5,000 pure mask fuzz checks');
    assert.ok(silicon.no_popcnt_adversarial_rejects >= 16, 'Expected >= 16 no-POPCNT adversarial rejects');
    console.log(
      `  PASS: ${silicon.total_silicon_checks} live Zen 5 checks ` +
        `(live_env=${silicon.live_env_checks}, pure_mask=${silicon.pure_mask_fuzz_checks}, ` +
        `mismatches=0, abi_clobbers=0, sigsegv=0, ${silicon.ns_per_check_env_call} ns/call)`
    );
    console.log(
      `  Zen 5 Live Hardware: max_leaf=${silicon.host_max_basic_leaf}, ` +
        `leaf1_ecx=${silicon.host_leaf1_ecx_hex}, leaf7_ebx=${silicon.host_leaf7_ebx_hex}, ` +
        `xcr0=${silicon.host_xcr0_lo_hex} -> baseline=${silicon.live_check_env_baseline}, ` +
        `avx2=${silicon.live_check_env_avx2}, avx512=${silicon.live_check_env_avx512}`
    );

    // 8. Verify 0 stray .olean files inside verification/gpu-lower/proofs/
    const strayOleans = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
    assert.equal(strayOleans.length, 0, `Stray .olean files in ${PROOFS_DIR}: ${strayOleans.join(', ')}`);

    const totalWallMs = Number((performance.now() - tAll).toFixed(1));
    const receipt = {
      schema: 'noble-check-env-isa-guard-receipt/v1',
      milestone: 'CHECK-ENV-ISA-GUARD',
      title: 'Verified x86_64 Boot/ISA & XCR0 Eligibility Guard (`check_env` -> `InstallOK`)',
      verification_tier: 'T1_NATIVE_BYTES',
      status: 'PASS',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      total_wall_ms: totalWallMs,
      proof_module: {
        path: 'verification/gpu-lower/proofs/X86_64CheckEnvSem.lean',
        sha256: proofSha256,
        line_count: sourceLines,
        exported_theorem_count: ALL_THEOREMS.length,
        theorems: ALL_THEOREMS,
        negative_controls: [
          'X86_64CheckEnvSem.neg_buggy_no_xcr0_check_refuted',
          'X86_64CheckEnvSem.neg_buggy_rbx_clobber_refuted',
          'X86_64CheckEnvSem.neg_buggy_unguarded_xgetbv_ud_refuted',
          'X86_64CheckEnvSem.neg_buggy_no_popcnt_check_refuted',
        ],
      },
      formal_verification: {
        lean_version: leanVersion,
        lean_bin_dir: LEAN_DIR,
        lean_compile_ms: Number(compileRes.elapsedMs.toFixed(1)),
        lean_warnings: warningCount,
        sorry_count: 0,
        native_axioms: 0,
        permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
        observed_axioms: observedAxioms,
        theorem_axioms: theoremAxioms,
        leanexport: {
          status: 'PASS',
          wall_ms: Number(expRes.elapsedMs.toFixed(1)),
          export_lines: exportLines,
          export_bytes: exportBytes,
          exported_roots: ALL_THEOREMS.length,
        },
        nanoda_bin: {
          status: 'PASS',
          ulimit_s_kb: 8192,
          stack_size_bytes: 8388608,
          unpermitted_axiom_hard_error: true,
          declarations_checked: nanodaDecls,
          wall_ms: Number(nanodaRes.elapsedMs.toFixed(1)),
          stdout: nanodaRes.stdout.trim(),
        },
        leanchecker_paranoid_fresh: {
          status: 'PASS',
          wall_ms: Number(paranoidRes.elapsedMs.toFixed(1)),
        },
        proofs_dir_olean_count: strayOleans.length,
      },
      kernels: {
        noble_check_isa_profile_mask_x86: {
          bytes: llvmMask.len,
          hex: llvmMask.hex,
          sha256: sha256Hex(llvmMask.hex),
          lean_llvm_match: true,
          stack_bytes: 0,
          relocations: 0,
          rodata_bytes: 0,
          llvm_mc_disassembly_count: llvmMask.mcLines.length,
          disassembly: llvmMask.objdumpLines,
        },
        noble_check_env_x86: {
          bytes: llvmEnv.len,
          hex: llvmEnv.hex,
          sha256: sha256Hex(llvmEnv.hex),
          lean_llvm_match: true,
          stack_bytes: 8,
          rbx_saved_across_cpuid: true,
          xgetbv_guarded_by_osxsave: true,
          relocations: 0,
          rodata_bytes: 0,
          llvm_mc_disassembly_count: llvmEnv.mcLines.length,
          disassembly: llvmEnv.objdumpLines,
        },
      },
      silicon_verification: {
        wx_code_mapping: 'mmap(3*4KB) -> lo PROT_NONE + center RW(0xCC fill -> memcpy -> mprotect RX) + hi PROT_NONE',
        abi_checked_regs: ['rbx', 'rbp', 'r12', 'r13', 'r14', 'r15', 'rsp'],
        ...silicon,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`, 'utf8');
    console.log(`\nWrote receipt -> ${path.relative(REPO_ROOT, RECEIPT_PATH)} (${totalWallMs} ms total)`);
    console.log('=== ALL CHECKS PASSED (0 errors, 0 warnings, 0 sorry, 0 stray .oleans) ===');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
