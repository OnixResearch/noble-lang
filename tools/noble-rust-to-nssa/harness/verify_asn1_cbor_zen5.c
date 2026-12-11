/*
 * verify_asn1_cbor_zen5.c — Wave 26 Track 5 (`spec-synth-ux`)
 * Live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF Poisoned-Stack + Callee-Saved-Canary
 * Silicon Parity Harness for the EXACT proved x86-64 machine bytes of:
 *   1. `asn1DerGateCodeBytes`   (148 B, 46 instrs — X.690 ASN.1 DER structural gate)
 *   2. `cborCanonGateCodeBytes` (134 B, 42 instrs — RFC 8949 §4.2 Canonical CBOR gate)
 *
 * Compile & run:
 *   clang -std=c11 -O2 -Wall -Wextra -Werror \
 *     tools/noble-rust-to-nssa/harness/verify_asn1_cbor_zen5.c -o /tmp/verify_asn1_cbor_zen5
 *   /tmp/verify_asn1_cbor_zen5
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

typedef uint64_t (*gate_fn_t)(const uint64_t *in7);

/* Exact proved 148-byte X.690 ASN.1 DER structural gate (`NobleAsn1DerByteProof.lean`). */
static const uint8_t ASN1_DER_GATE_BYTES[148] = {
    0x48, 0x8b, 0x07, 0x48, 0x8b, 0x4f, 0x28, 0x48, 0xc1, 0xe9, 0x05, 0x48, 0x09, 0xc8, 0x48, 0x8b,
    0x4f, 0x30, 0x48, 0x09, 0xc8, 0x48, 0x8b, 0x77, 0x08, 0x48, 0x8b, 0x57, 0x10, 0x4d, 0x31, 0xc0,
    0x49, 0x29, 0xf0, 0x49, 0x09, 0xf0, 0x49, 0xc1, 0xe8, 0x3f, 0x49, 0x89, 0xd2, 0x49, 0xc1, 0xea,
    0x07, 0x4d, 0x31, 0xc9, 0x4d, 0x29, 0xd1, 0x4d, 0x09, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4d, 0x31,
    0xc1, 0x4d, 0x21, 0xc8, 0x4c, 0x09, 0xc0, 0x48, 0x8b, 0x4f, 0x18, 0x4c, 0x8b, 0x47, 0x20, 0x48,
    0x89, 0xce, 0x48, 0x01, 0xd6, 0x49, 0x89, 0xf1, 0x49, 0x29, 0xc9, 0x4d, 0x89, 0xca, 0x49, 0x31,
    0xca, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xcb, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1, 0xe9,
    0x3f, 0x4c, 0x09, 0xc8, 0x4d, 0x89, 0xc1, 0x49, 0x29, 0xf1, 0x4d, 0x89, 0xca, 0x49, 0x31, 0xf2,
    0x4d, 0x89, 0xc3, 0x49, 0x31, 0xf3, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1, 0xe9, 0x3f,
    0x4c, 0x09, 0xc8, 0xc3,
};

/* Exact proved 134-byte RFC 8949 §4.2 Canonical CBOR structural gate (`NobleCborCanonByteProof.lean`). */
static const uint8_t CBOR_CANON_GATE_BYTES[134] = {
    0x48, 0x8b, 0x07, 0x48, 0x8b, 0x4f, 0x30, 0x48, 0xc1, 0xe9, 0x05, 0x48, 0x09, 0xc8, 0x48, 0x8b,
    0x77, 0x08, 0x48, 0x8b, 0x57, 0x10, 0x49, 0x89, 0xf1, 0x49, 0x29, 0xd1, 0x4d, 0x89, 0xca, 0x49,
    0x31, 0xd2, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xd3, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1,
    0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0x48, 0x8b, 0x4f, 0x18, 0x48, 0x8b, 0x57, 0x20, 0x4c, 0x8b, 0x47,
    0x28, 0x48, 0x89, 0xce, 0x48, 0x01, 0xd6, 0x49, 0x89, 0xf1, 0x49, 0x29, 0xc9, 0x4d, 0x89, 0xca,
    0x49, 0x31, 0xca, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xcb, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49,
    0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0x4d, 0x89, 0xc1, 0x49, 0x29, 0xf1, 0x4d, 0x89, 0xca, 0x49,
    0x31, 0xf2, 0x4d, 0x89, 0xc3, 0x49, 0x31, 0xf3, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1,
    0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0xc3,
};

extern uint64_t call_gate_checked(
    gate_fn_t fn,
    const uint64_t *in7,
    uint64_t scratch_noise,
    uint64_t *clobber_mask_out
);

__asm__(
    ".text\n"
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
    "  pushq %rcx\n"
    "  movq %rdi, %r12\n"
    "  movq %rsi, %r13\n"
    "  movq %rdx, %r14\n"
    "  subq $8192, %rsp\n"
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $8192, %rsp\n"
    "  movq %r12, %rax\n"
    "  movq %r13, %rdi\n"
    "  movq %r14, %r9\n"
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
    gate_fn_t fn;
} MappedKernel;

static int map_kernel_guarded(const uint8_t *code, size_t len, MappedKernel *out) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_pages = ((len + ps - 1) / ps) * ps;
    size_t total_len = ps + code_pages + ps;
    uint8_t *base = mmap(NULL, total_len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return -1;
    uint8_t *rx = base + ps;
    if (mprotect(rx, code_pages, PROT_READ | PROT_WRITE) != 0) {
        munmap(base, total_len);
        return -1;
    }
    memset(rx, 0xCC, code_pages);
    memcpy(rx, code, len);
    if (mprotect(rx, code_pages, PROT_READ | PROT_EXEC) != 0) {
        munmap(base, total_len);
        return -1;
    }
    out->base = base;
    out->total_len = total_len;
    out->fn = (gate_fn_t)(uintptr_t)rx;
    return 0;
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

/* Independent pure-C reference oracles matching Lean specs bit-for-bit. */
static uint64_t asn1_der_exact_spec(const uint64_t in[7]) {
    uint64_t hdr_flags = in[0], is_long = in[1], content_len = in[2];
    uint64_t hdr_len = in[3], rem_buf = in[4], depth = in[5], trailing = in[6];
    uint64_t deep = depth >> 5;
    uint64_t non_min = (is_long != 0ULL && content_len < 128ULL) ? 1ULL : 0ULL;
    uint64_t total = hdr_len + content_len;
    uint64_t add_ovf = (total < hdr_len) ? 1ULL : 0ULL;
    uint64_t trunc = (rem_buf < total) ? 1ULL : 0ULL;
    return hdr_flags | deep | trailing | non_min | add_ovf | trunc;
}

static uint64_t cbor_canon_exact_spec(const uint64_t in[7]) {
    uint64_t ai_flags = in[0], arg_val = in[1], min_canon = in[2];
    uint64_t hdr_len = in[3], payload_len = in[4], rem_buf = in[5], depth = in[6];
    uint64_t deep = depth >> 5;
    uint64_t non_canon = (arg_val < min_canon) ? 1ULL : 0ULL;
    uint64_t total = hdr_len + payload_len;
    uint64_t add_ovf = (total < hdr_len) ? 1ULL : 0ULL;
    uint64_t trunc = (rem_buf < total) ? 1ULL : 0ULL;
    return ai_flags | deep | non_canon | add_ovf | trunc;
}

static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static int run_suite(
    const char *label,
    gate_fn_t fn,
    uint64_t (*spec_fn)(const uint64_t[7]),
    uint64_t *in_edge,
    const uint64_t (*kats)[7],
    size_t n_kats,
    size_t n_fuzz,
    uint64_t seed
) {
    uint64_t rng = seed;
    size_t total = n_kats + n_fuzz;
    size_t mismatches = 0, clobbers = 0, faults = 0;

    for (size_t i = 0; i < total; i++) {
        uint64_t vec[7];
        if (i < n_kats) {
            memcpy(vec, kats[i], sizeof(vec));
        } else {
            uint64_t mode = xorshift64(&rng) & 7ULL;
            if (mode == 0) {
                /* Adversarial near-boundary small integers & flags */
                vec[0] = (xorshift64(&rng) & 3ULL) == 0 ? (xorshift64(&rng) & 0xfULL) : 0ULL;
                vec[1] = xorshift64(&rng) & 0x1ffULL;
                vec[2] = xorshift64(&rng) & 0x1ffULL;
                vec[3] = 1ULL + (xorshift64(&rng) & 15ULL);
                vec[4] = xorshift64(&rng) & 0x3ffULL;
                vec[5] = xorshift64(&rng) & 0x3ffULL;
                vec[6] = xorshift64(&rng) & 0x3fULL;
            } else if (mode == 1) {
                /* Signed-boundary / 2^63 / UINT64_MAX wraparound stress */
                static const uint64_t edges[6] = {
                    0ULL, 1ULL, 127ULL, 128ULL, (1ULL << 63) - 1ULL, UINT64_MAX
                };
                for (int k = 0; k < 7; k++) vec[k] = edges[xorshift64(&rng) % 6];
            } else {
                for (int k = 0; k < 7; k++) vec[k] = xorshift64(&rng);
            }
        }

        memcpy(in_edge, vec, sizeof(vec));
        uint64_t expected = spec_fn(vec);
        uint64_t clobber_mask = 0;
        uint64_t noise = xorshift64(&rng) | 1ULL;
        uint64_t got = 0;

        if (sigsetjmp(g_fault_jmp, 1) == 0) {
            g_fault_armed = 1;
            got = call_gate_checked(fn, in_edge, noise, &clobber_mask);
            g_fault_armed = 0;
        } else {
            faults++;
            continue;
        }

        if (clobber_mask != 0) clobbers++;
        if (got != expected) {
            if (mismatches < 5) {
                fprintf(stderr, "[%s MISMATCH #%zu] got=0x%016" PRIx64 " expected=0x%016" PRIx64 "\n",
                        label, i, got, expected);
            }
            mismatches++;
        }
    }

    printf("[ZEN5-SILICON %s] calls=%zu (kats=%zu fuzz=%zu) mismatches=%zu clobbers=%zu faults=%zu\n",
           label, total, n_kats, n_fuzz, mismatches, clobbers, faults);
    return (mismatches == 0 && clobbers == 0 && faults == 0) ? 0 : 1;
}

int main(void) {
    install_fault_handlers();

    MappedKernel k_der = {0}, k_cbor = {0};
    GuardedDataPage dp = {0};
    if (map_kernel_guarded(ASN1_DER_GATE_BYTES, sizeof(ASN1_DER_GATE_BYTES), &k_der) != 0 ||
        map_kernel_guarded(CBOR_CANON_GATE_BYTES, sizeof(CBOR_CANON_GATE_BYTES), &k_cbor) != 0 ||
        alloc_guarded_page(&dp) != 0) {
        fprintf(stderr, "[ZEN5-SILICON FAIL] mmap/mprotect failed\n");
        return 1;
    }

    /* Place 56-byte input struct flush against trailing PROT_NONE guard page! */
    uint64_t *in_edge = (uint64_t *)(dp.rw_end - 56);

    /* Negative control: verify trailing PROT_NONE guard page traps OOB read with SIGSEGV. */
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
        fprintf(stderr, "[ZEN5-SILICON FAIL] PROT_NONE guard negative control did not trap SIGSEGV\n");
        return 1;
    }
    printf("[ZEN5-SILICON PROT_NONE] negative-control OOB probe cleanly trapped SIGSEGV\n");

    const uint64_t der_kats[][7] = {
        { 0, 0, 32, 2, 34, 3, 0 },                     /* valid short TLV */
        { 0, 1, 128, 3, 131, 31, 0 },                  /* valid long-form 128 at max depth 31 */
        { 1, 0, 0, 2, 4, 0, 0 },                       /* REJECT: indefinite 0x80 */
        { 2, 1, 256, 7, 263, 0, 0 },                   /* REJECT: len_octets > 4 / 0xFF */
        { 4, 0, 1, 6, 7, 0, 0 },                       /* REJECT: high-tag overflow */
        { 8, 2, 128, 4, 132, 0, 0 },                   /* REJECT: leading zero in length */
        { 0, 1, 127, 3, 130, 0, 0 },                   /* REJECT: non-minimal long-form < 128 */
        { 0, 1, 200, 3, 150, 0, 0 },                   /* REJECT: truncated payload */
        { 0, 1, UINT64_MAX - 1ULL, 4, 100, 0, 0 },     /* REJECT: u64 wraparound */
        { 0, 0, 2, 2, 4, 32, 0 },                      /* REJECT: depth overflow >= 32 */
        { 0, 0, 2, 2, 5, 0, 1 },                       /* REJECT: trailing junk */
    };

    const uint64_t cbor_kats[][7] = {
        { 0, 23, 0, 1, 0, 1, 0 },                      /* valid inline uint */
        { 0, 24, 24, 2, 0, 2, 0 },                     /* valid canonical ai=24 */
        { 0, 256, 256, 3, 0, 3, 0 },                   /* valid canonical ai=25 */
        { 0, 65536, 65536, 5, 0, 5, 0 },               /* valid canonical ai=26 */
        { 0, 4294967296ULL, 4294967296ULL, 9, 0, 9, 31 }, /* valid canonical ai=27 at depth 31 */
        { 1, 0, 0, 1, 0, 1, 0 },                       /* REJECT: indefinite ai=31 */
        { 2, 0, 0, 1, 0, 1, 0 },                       /* REJECT: reserved ai=28..30 */
        { 4, 20, 32, 2, 0, 2, 0 },                     /* REJECT: non-canonical simple / trailing */
        { 0, 23, 24, 2, 0, 2, 0 },                     /* REJECT: non-canonical ai=24 */
        { 0, 255, 256, 3, 0, 3, 0 },                   /* REJECT: non-canonical ai=25 */
        { 0, 65535, 65536, 5, 0, 5, 0 },               /* REJECT: non-canonical ai=26 */
        { 0, 4294967295ULL, 4294967296ULL, 9, 0, 9, 0 }, /* REJECT: non-canonical ai=27 */
        { 0, 8, 0, 1, 8, 6, 0 },                       /* REJECT: truncated payload */
        { 0, 8, 0, 1, UINT64_MAX, 100, 0 },            /* REJECT: u64 wraparound */
        { 0, 0, 0, 1, 0, 1, 32 },                      /* REJECT: depth overflow >= 32 */
    };

    int rc = 0;
    rc |= run_suite(
        "ASN1_DER_GATE", k_der.fn, asn1_der_exact_spec, in_edge,
        der_kats, sizeof(der_kats) / sizeof(der_kats[0]), 10000, 0x26D3B1A5C9E71023ULL
    );
    rc |= run_suite(
        "CBOR_CANON_GATE", k_cbor.fn, cbor_canon_exact_spec, in_edge,
        cbor_kats, sizeof(cbor_kats) / sizeof(cbor_kats[0]), 10000, 0x8949CB04CAFEBABEULL
    );

    munmap(k_der.base, k_der.total_len);
    munmap(k_cbor.base, k_cbor.total_len);
    munmap(dp.base, dp.total_len);

    if (rc == 0) {
        printf("PASS: Live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack parity verified (20,026 calls, 0 mismatches, 0 clobbers, 0 faults)\n");
    }
    return rc;
}
