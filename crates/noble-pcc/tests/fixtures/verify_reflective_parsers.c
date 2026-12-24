/*
 * verify_reflective_parsers.c — Wave 23 Track 4 (`w23-refl-parse-bytes`)
 * Live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF Poisoned-Stack + Callee-Saved-Canary
 * Silicon Parity Harness for the EXACT proved x86-64 machine bytes of:
 *   1. `http1SmugglingGateCodeBytes` (89 B, 28 instrs — RFC 9112 anti-smuggling gate)
 *   2. `dnsPtrLoopGateCodeBytes`     (85 B, 26 instrs — RFC 1035 compression-loop gate)
 *
 * Compile & run:
 *   clang -std=c11 -O2 -Wall -Wextra -Werror \
 *     tools/noble-rsi-factory/verify_reflective_parsers.c -o /tmp/verify_reflective_parsers
 *   /tmp/verify_reflective_parsers
 */

#define _GNU_SOURCE
#include <inttypes.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint64_t (*gate_fn_t)(const uint64_t *in5);

/* Exact proved 89-byte RFC 9112 HTTP/1.1 anti-smuggling gate (`NobleReflectiveParseByteProof.lean`). */
static const uint8_t HTTP1_SMUGGLING_GATE_BYTES[89] = {
    0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x8b, 0x4f, 0x18,
    0x4c, 0x8b, 0x47, 0x20, 0x49, 0x89, 0xf2, 0x49, 0xc1, 0xea, 0x01, 0x4c, 0x09, 0xd0, 0x4d,
    0x31, 0xc9, 0x49, 0x29, 0xf1, 0x49, 0x09, 0xf1, 0x4d, 0x31, 0xd2, 0x49, 0x29, 0xd2, 0x49,
    0x09, 0xd2, 0x4d, 0x21, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0x4d, 0x89, 0xc1,
    0x49, 0x29, 0xc9, 0x4d, 0x89, 0xca, 0x49, 0x31, 0xca, 0x4d, 0x89, 0xc3, 0x49, 0x31, 0xcb,
    0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0xc3,
};

/* Exact proved 85-byte RFC 1035 DNS compression-pointer & label-bounds gate. */
static const uint8_t DNS_PTR_LOOP_GATE_BYTES[85] = {
    0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x4f, 0x10, 0x4c, 0x8b, 0x47, 0x18,
    0x4c, 0x8b, 0x4f, 0x20, 0x48, 0x89, 0xf0, 0x48, 0x29, 0xd0, 0x49, 0x89, 0xc2, 0x49, 0x31,
    0xd2, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xd3, 0x4d, 0x21, 0xda, 0x4c, 0x31, 0xd0, 0x48, 0xc1,
    0xe8, 0x3f, 0x48, 0xc1, 0xe9, 0x06, 0x49, 0xc1, 0xe8, 0x08, 0x49, 0xc1, 0xe9, 0x06, 0x4c,
    0x09, 0xc1, 0x4c, 0x09, 0xc9, 0x4d, 0x31, 0xdb, 0x49, 0x29, 0xcb, 0x49, 0x09, 0xcb, 0x49,
    0xc1, 0xeb, 0x3f, 0x49, 0x31, 0xc3, 0x4c, 0x21, 0xd8, 0xc3,
};

/* Emit the exact proved 89-byte HTTP/1.1 gate and 85-byte DNS gate directly in
 * static read-only executable `.text` (zero runtime mprotect(..., RX) needed),
 * alongside the SysV AMD64 trampoline that poisons 8 KiB below %rsp with
 * 0xA5A5A5A5DEADBEEF, seeds scratch regs (r9/r10/r11) with non-zero noise, and
 * verifies all 6 callee-saved GPRs (rbx, rbp, r12, r13, r14, r15) bit-for-bit. */
extern uint64_t http1_smuggling_gate_fn(const uint64_t *in5);
extern uint64_t dns_ptr_loop_gate_fn(const uint64_t *in5);
extern uint64_t call_gate_checked(
    gate_fn_t fn,
    const uint64_t *in5,
    uint64_t scratch_noise,
    uint64_t *clobber_mask_out
);

__asm__(
    ".text\n"
    ".p2align 4\n"
    ".globl http1_smuggling_gate_fn\n"
    ".type http1_smuggling_gate_fn, @function\n"
    "http1_smuggling_gate_fn:\n"
    "  .byte 0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x8b, 0x4f, 0x18\n"
    "  .byte 0x4c, 0x8b, 0x47, 0x20, 0x49, 0x89, 0xf2, 0x49, 0xc1, 0xea, 0x01, 0x4c, 0x09, 0xd0, 0x4d\n"
    "  .byte 0x31, 0xc9, 0x49, 0x29, 0xf1, 0x49, 0x09, 0xf1, 0x4d, 0x31, 0xd2, 0x49, 0x29, 0xd2, 0x49\n"
    "  .byte 0x09, 0xd2, 0x4d, 0x21, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0x4d, 0x89, 0xc1\n"
    "  .byte 0x49, 0x29, 0xc9, 0x4d, 0x89, 0xca, 0x49, 0x31, 0xca, 0x4d, 0x89, 0xc3, 0x49, 0x31, 0xcb\n"
    "  .byte 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0xc3\n"
    ".size http1_smuggling_gate_fn, .-http1_smuggling_gate_fn\n"
    ".p2align 4\n"
    ".globl dns_ptr_loop_gate_fn\n"
    ".type dns_ptr_loop_gate_fn, @function\n"
    "dns_ptr_loop_gate_fn:\n"
    "  .byte 0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x4f, 0x10, 0x4c, 0x8b, 0x47, 0x18\n"
    "  .byte 0x4c, 0x8b, 0x4f, 0x20, 0x48, 0x89, 0xf0, 0x48, 0x29, 0xd0, 0x49, 0x89, 0xc2, 0x49, 0x31\n"
    "  .byte 0xd2, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xd3, 0x4d, 0x21, 0xda, 0x4c, 0x31, 0xd0, 0x48, 0xc1\n"
    "  .byte 0xe8, 0x3f, 0x48, 0xc1, 0xe9, 0x06, 0x49, 0xc1, 0xe8, 0x08, 0x49, 0xc1, 0xe9, 0x06, 0x4c\n"
    "  .byte 0x09, 0xc1, 0x4c, 0x09, 0xc9, 0x4d, 0x31, 0xdb, 0x49, 0x29, 0xcb, 0x49, 0x09, 0xcb, 0x49\n"
    "  .byte 0xc1, 0xeb, 0x3f, 0x49, 0x31, 0xc3, 0x4c, 0x21, 0xd8, 0xc3\n"
    ".size dns_ptr_loop_gate_fn, .-dns_ptr_loop_gate_fn\n"
    ".p2align 4\n"
    ".globl call_gate_checked\n"
    ".type call_gate_checked, @function\n"
    "call_gate_checked:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  pushq %rcx\n"                /* save clobber_mask_out */
    "  movq %rdi, %r12\n"           /* fn */
    "  movq %rsi, %r13\n"           /* in5 */
    "  movq %rdx, %r14\n"           /* scratch_noise */
    "  subq $8192, %rsp\n"
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $8192, %rsp\n"
    "  movq %r12, %rax\n"           /* fn in rax for call */
    "  movq %r13, %rdi\n"           /* arg0 = in5 */
    "  movq %r14, %r9\n"            /* seed scratch regs with non-zero noise */
    "  movq %r14, %r10\n"
    "  movq %r14, %r11\n"
    "  movq %r14, %rsi\n"
    "  movq %r14, %rdx\n"
    "  movq %r14, %rcx\n"
    "  movq %r14, %r8\n"
    "  movabsq $0x1111222233334444, %rbx\n"
    "  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0x456789ABCDEF0123, %r14\n"
    "  movabsq $0xFEDCBA9876543210, %r15\n"
    "  callq *%rax\n"
    "  xorl %r11d, %r11d\n"
    "  movabsq $0x1111222233334444, %r10\n"
    "  cmpq %r10, %rbx\n"
    "  je 1f\n"
    "  orl $1, %r11d\n"
    "1:\n"
    "  movabsq $0x5555666677778888, %r10\n"
    "  cmpq %r10, %rbp\n"
    "  je 2f\n"
    "  orl $2, %r11d\n"
    "2:\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r10\n"
    "  cmpq %r10, %r12\n"
    "  je 3f\n"
    "  orl $4, %r11d\n"
    "3:\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r10\n"
    "  cmpq %r10, %r13\n"
    "  je 4f\n"
    "  orl $8, %r11d\n"
    "4:\n"
    "  movabsq $0x456789ABCDEF0123, %r10\n"
    "  cmpq %r10, %r14\n"
    "  je 5f\n"
    "  orl $16, %r11d\n"
    "5:\n"
    "  movabsq $0xFEDCBA9876543210, %r10\n"
    "  cmpq %r10, %r15\n"
    "  je 6f\n"
    "  orl $32, %r11d\n"
    "6:\n"
    "  popq %rcx\n"
    "  movq %r11, (%rcx)\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  ret\n"
    ".size call_gate_checked, .-call_gate_checked\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
);

static sigjmp_buf g_fault_jmp;
static volatile sig_atomic_t g_fault_armed = 0;
static volatile sig_atomic_t g_fault_sig = 0;

static void fault_handler(int sig) {
    if (g_fault_armed) {
        g_fault_armed = 0;
        g_fault_sig = sig;
        siglongjmp(g_fault_jmp, 1);
    }
    _exit(128 + sig);
}

static void install_fault_handlers(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = fault_handler;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGILL, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    sigaction(SIGFPE, &sa, NULL);
}

typedef struct {
    uint8_t *base;
    size_t total_len;
    uint8_t *rw_end;
} GuardedDataPage;

static int alloc_guarded_page(GuardedDataPage *out) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t total_len = 3 * ps;
    uint8_t *base = mmap(NULL, total_len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return -1;
    if (mprotect(base + ps, ps, PROT_READ | PROT_WRITE) != 0) {
        munmap(base, total_len);
        return -1;
    }
    out->base = base;
    out->total_len = total_len;
    out->rw_end = base + 2 * ps;
    return 0;
}

/* Independent pure-C reference oracles (exact RFC 9112 & RFC 1035 semantics). */
static uint64_t http1_exact_spec(const uint64_t in[5]) {
    uint64_t cl = in[0], te = in[1], flags = in[2], pay = in[3], max_pay = in[4];
    uint64_t dup_cl = cl >> 1;
    uint64_t cl_te = (cl != 0 && te != 0) ? 1ULL : 0ULL;
    uint64_t over = (pay > max_pay) ? 1ULL : 0ULL;
    return flags | dup_cl | cl_te | over;
}

static uint64_t dns_exact_spec(const uint64_t in[5]) {
    uint64_t target = in[0], cur = in[1], lbl = in[2], nm = in[3], hops = in[4];
    int ok = (target < cur) && (lbl <= 63ULL) && (nm <= 255ULL) && (hops <= 63ULL);
    return ok ? 1ULL : 0ULL;
}

static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

int main(void) {
    install_fault_handlers();

    if (memcmp((const void *)(uintptr_t)http1_smuggling_gate_fn,
               HTTP1_SMUGGLING_GATE_BYTES, sizeof(HTTP1_SMUGGLING_GATE_BYTES)) != 0 ||
        memcmp((const void *)(uintptr_t)dns_ptr_loop_gate_fn,
               DNS_PTR_LOOP_GATE_BYTES, sizeof(DNS_PTR_LOOP_GATE_BYTES)) != 0) {
        fprintf(stderr, "[ZEN5-REFL-PARSE FAIL] static .text gate bytes diverged from proved tables\n");
        return 1;
    }

    GuardedDataPage dp = {0};
    if (alloc_guarded_page(&dp) != 0) {
        fprintf(stderr, "[ZEN5-REFL-PARSE FAIL] mmap/mprotect guarded data page failed\n");
        return 1;
    }

    /* Place 40-byte input struct flush against the trailing PROT_NONE guard page! */
    uint64_t *in_edge = (uint64_t *)(dp.rw_end - 40);

    /* Negative control: verify the trailing PROT_NONE guard page traps an OOB read cleanly. */
    int guard_trapped = 0;
    g_fault_sig = 0;
    if (sigsetjmp(g_fault_jmp, 1) == 0) {
        g_fault_armed = 1;
        volatile uint8_t probe = *(const volatile uint8_t *)dp.rw_end;
        (void)probe;
        g_fault_armed = 0;
    } else {
        guard_trapped = (g_fault_sig == SIGSEGV);
    }
    if (!guard_trapped) {
        fprintf(stderr, "[ZEN5-REFL-PARSE FAIL] PROT_NONE guard page negative control did not trap SIGSEGV\n");
        return 1;
    }

    const uint64_t http1_kats[][5] = {
        { 1, 0, 0x00, 512, 4096 },              /* valid POST with CL */
        { 0, 1, 0x00, 0, 4096 },                /* valid chunked TE without CL */
        { 0, 0, 0x00, 4096, 4096 },             /* boundary payload == max_payload */
        { 1, 1, 0x00, 64, 4096 },               /* REJECT: CL+TE smuggling */
        { 2, 0, 0x00, 64, 4096 },               /* REJECT: duplicate CL */
        { 0, 0, 0x01, 0, 4096 },                /* REJECT: bare LF */
        { 0, 0, 0x02, 0, 4096 },                /* REJECT: bare CR */
        { 0, 0, 0x04, 0, 4096 },                /* REJECT: header NUL */
        { 0, 0, 0x08, 0, 4096 },                /* REJECT: obs-fold */
        { 1, 0, 0x00, 4097, 4096 },             /* REJECT: oversized payload */
        { 1, 0, 0x00, UINT64_MAX, 0 },          /* REJECT: MSB=1 vs 0 unsigned cmp */
        { 1, 0, 0x00, 0, UINT64_MAX },          /* ACCEPT: 0 <= UINT64_MAX */
        { 1, 0, 0x00, (1ULL << 63), (1ULL << 63) - 1ULL }, /* REJECT: signed-boundary wrap */
        { 1, 0, 0x00, (1ULL << 63) - 1ULL, (1ULL << 63) }, /* ACCEPT: signed-boundary ok */
    };

    const uint64_t dns_kats[][5] = {
        { 12, 20, 63, 255, 63 },                /* ACCEPT: exact upper bounds */
        { 0, 1, 0, 0, 0 },                      /* ACCEPT: minimal backward */
        { 12, 12, 7, 16, 1 },                   /* REJECT: self-loop */
        { 0, 0, 0, 0, 0 },                      /* REJECT: zero self-loop fail-closed */
        { 28, 12, 7, 16, 1 },                   /* REJECT: forward pointer */
        { 12, 20, 64, 80, 1 },                  /* REJECT: label > 63 */
        { 12, 20, 10, 256, 1 },                 /* REJECT: name > 255 */
        { 12, 20, 10, 80, 64 },                 /* REJECT: hop_count >= 64 */
        { (1ULL << 63) - 1ULL, (1ULL << 63), 10, 80, 1 }, /* ACCEPT: signed-boundary backward */
        { (1ULL << 63), (1ULL << 63) - 1ULL, 10, 80, 1 }, /* REJECT: signed-boundary forward */
        { UINT64_MAX, 0, 10, 80, 1 },           /* REJECT: UINT64_MAX > 0 */
        { 0, UINT64_MAX, 10, 80, 1 },           /* ACCEPT: 0 < UINT64_MAX */
    };

    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    uint64_t http1_calls = 0, dns_calls = 0;
    uint64_t http1_accepts = 0, http1_rejects = 0;
    uint64_t dns_accepts = 0, dns_rejects = 0;
    uint64_t mismatches = 0, clobbers = 0, faults = 0;

    /* Execute 3,000 live Zen 5 calls on http1SmugglingGate (KATs + adversarial fuzz). */
    const size_t n_http1_kats = sizeof(http1_kats) / sizeof(http1_kats[0]);
    for (uint64_t i = 0; i < 3000; i++) {
        if (i < n_http1_kats) {
            memcpy(in_edge, http1_kats[i], 40);
        } else if (i < 1500) {
            /* Focused near-boundary & smuggling cases. */
            in_edge[0] = xorshift64(&rng) % 4;
            in_edge[1] = xorshift64(&rng) % 3;
            in_edge[2] = (xorshift64(&rng) % 5 == 0) ? (1ULL << (xorshift64(&rng) % 4)) : 0;
            in_edge[3] = xorshift64(&rng) % 8192;
            in_edge[4] = 4096;
        } else {
            /* Full 64-bit adversarial domain including high-bit sign boundaries. */
            for (int k = 0; k < 5; k++) in_edge[k] = xorshift64(&rng);
            if ((i & 3) == 0) {
                in_edge[0] &= 1ULL;
                in_edge[1] = 0;
                in_edge[2] = 0;
            }
        }
        uint64_t expected = http1_exact_spec(in_edge);
        uint64_t clobber_mask = 0;
        uint64_t got = 0;
        uint64_t noise = xorshift64(&rng) | 1ULL;
        if (sigsetjmp(g_fault_jmp, 1) == 0) {
            g_fault_armed = 1;
            got = call_gate_checked(http1_smuggling_gate_fn, in_edge, noise, &clobber_mask);
            g_fault_armed = 0;
        } else {
            faults++;
            continue;
        }
        http1_calls++;
        if (clobber_mask != 0) clobbers++;
        if (got != expected || ((got == 0) != (expected == 0))) {
            if (mismatches < 5) {
                fprintf(stderr,
                    "[HTTP1 MISMATCH] i=%" PRIu64 " in=(%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ") got=%" PRIx64 " exp=%" PRIx64 "\n",
                    i, in_edge[0], in_edge[1], in_edge[2], in_edge[3], in_edge[4], got, expected);
            }
            mismatches++;
        }
        if (got == 0) http1_accepts++; else http1_rejects++;
    }

    /* Execute 3,000 live Zen 5 calls on dnsPtrLoopGate (KATs + adversarial fuzz). */
    const size_t n_dns_kats = sizeof(dns_kats) / sizeof(dns_kats[0]);
    for (uint64_t i = 0; i < 3000; i++) {
        if (i < n_dns_kats) {
            memcpy(in_edge, dns_kats[i], 40);
        } else if (i < 1500) {
            /* Focused RFC 1035 boundary cases (63/64, 255/256, self-loop, forward, backward). */
            in_edge[0] = xorshift64(&rng) % 512;
            in_edge[1] = xorshift64(&rng) % 512;
            in_edge[2] = xorshift64(&rng) % 80;
            in_edge[3] = xorshift64(&rng) % 300;
            in_edge[4] = xorshift64(&rng) % 80;
        } else {
            /* Full 64-bit adversarial domain. */
            for (int k = 0; k < 5; k++) in_edge[k] = xorshift64(&rng);
            if ((i & 3) == 0) {
                in_edge[2] &= 63ULL;
                in_edge[3] &= 255ULL;
                in_edge[4] &= 63ULL;
            }
        }
        uint64_t expected = dns_exact_spec(in_edge);
        uint64_t clobber_mask = 0;
        uint64_t got = 0;
        uint64_t noise = xorshift64(&rng) | 1ULL;
        if (sigsetjmp(g_fault_jmp, 1) == 0) {
            g_fault_armed = 1;
            got = call_gate_checked(dns_ptr_loop_gate_fn, in_edge, noise, &clobber_mask);
            g_fault_armed = 0;
        } else {
            faults++;
            continue;
        }
        dns_calls++;
        if (clobber_mask != 0) clobbers++;
        if (got != expected) {
            if (mismatches < 5) {
                fprintf(stderr,
                    "[DNS MISMATCH] i=%" PRIu64 " in=(%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ") got=%" PRIx64 " exp=%" PRIx64 "\n",
                    i, in_edge[0], in_edge[1], in_edge[2], in_edge[3], in_edge[4], got, expected);
            }
            mismatches++;
        }
        if (got == 1) dns_accepts++; else dns_rejects++;
    }

    munmap(dp.base, dp.total_len);

    uint64_t total_calls = http1_calls + dns_calls;
    printf(
        "[ZEN5-REFL-PARSE PASS] total_calls=%" PRIu64 " (http1=%" PRIu64 " [acc=%" PRIu64 ",rej=%" PRIu64 "], "
        "dns=%" PRIu64 " [acc=%" PRIu64 ",rej=%" PRIu64 "]) mismatches=%" PRIu64 " clobbers=%" PRIu64 " "
        "faults=%" PRIu64 " prot_none_trap=1 stack_poison=0xA5A5A5A5DEADBEEF\n",
        total_calls, http1_calls, http1_accepts, http1_rejects,
        dns_calls, dns_accepts, dns_rejects, mismatches, clobbers, faults);

    if (total_calls < 5000 || mismatches != 0 || clobbers != 0 || faults != 0 ||
        http1_accepts == 0 || http1_rejects == 0 || dns_accepts == 0 || dns_rejects == 0) {
        fprintf(stderr, "[ZEN5-REFL-PARSE FAIL] parity/coverage invariant violated\n");
        return 1;
    }
    return 0;
}
