/*
 * zen5_prot_none_fuzz.c — Live AMD Zen 5 PROT_NONE Guard-Page, Poisoned-Stack,
 * and Callee-Saved Register ABI Fuzzing Harness for libnoble_crypto.so.
 *
 * Dynamically loads libnoble_crypto.so via dlopen and executes >= 9,500 live
 * randomized x86-64 System V AMD64 calls across all 9 Lean-proved kernels:
 *   1. noble_rfc8439_ct_verify
 *   2. noble_chacha20_block
 *   3. noble_poly1305_mac
 *   4. noble_mlkem1024_ntt
 *   5. noble_mldsa87_ntt
 *   6. noble_keccak_f1600
 *   7. noble_mlkem1024_fo_select_verify
 *   8. noble_mldsa87_verify_gate
 *   9. noble_sha3_sponge_absorb_pad
 *
 * Security & ABI Checks per call:
 *   - Real mmap buffers bracketed by PROT_NONE guard pages on BOTH sides
 *     ([PROT_NONE] [RW payload] [PROT_NONE]), alternating between flush-lower
 *     (detects 1-byte underflow via SIGSEGV) and flush-upper (detects 1-byte
 *     overflow via SIGSEGV) plus 0x5A unused-page canary verification.
 *   - 8,192 bytes below %rsp poisoned with 0xA5A5A5A5DEADBEEF immediately
 *     before every call (TCB Invariant #17).
 *   - Exact verification of all 6 SysV callee-saved registers
 *     (rbx, rbp, r12, r13, r14, r15) against distinct 64-bit sentinels on
 *     every call (0 clobbers).
 *   - Full differential parity against independent C99 reference oracles
 *     (RFC 8439 ChaCha20/Poly1305, FIPS 202 Keccak/SHA3/SHAKE256, FIPS 203
 *     ML-KEM-1024 negacyclic NTT/FO, FIPS 204 ML-DSA-87 negacyclic NTT/gate).
 *   - Fail-closed 1-bit tamper negative controls on RFC 8439, Poly1305,
 *     ML-KEM-1024 FO select, and ML-DSA-87 verify gate (all 512 challenge bits,
 *     z_norm boundary 524167/524168, hint_cnt boundary 75/76).
 *
 * Usage:
 *   zen5_prot_none_fuzz <path/to/libnoble_crypto.so> [--rounds-per-kernel N]
 */

#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/noble_crypto.h"

typedef int64_t (*noble_kernel_fn)(uint8_t *, uint8_t *, int64_t, int64_t);

/*
 * File-scope x86-64 System V AMD64 trampoline:
 *   int64_t call_kernel_checked(
 *       noble_kernel_fn fn,       // rdi
 *       uint8_t *a0,              // rsi
 *       uint8_t *a1,              // rdx
 *       int64_t a2,               // rcx
 *       int64_t a3,               // r8
 *       uint64_t *clobber_mask    // r9
 *   );
 *
 * Poisons 8,192 bytes below %rsp with 0xA5A5A5A5DEADBEEF, loads distinct
 * sentinels into rbx/rbp/r12/r13/r14/r15, calls `fn` with SysV 16-byte stack
 * alignment (callee enters with rsp % 16 == 8), verifies all 6 callee-saved
 * registers after return, and writes any mismatch bitmask to *clobber_mask.
 */
extern int64_t call_kernel_checked(
    noble_kernel_fn fn,
    uint8_t *a0,
    uint8_t *a1,
    int64_t a2,
    int64_t a3,
    uint64_t *clobber_mask);

__asm__(
    ".text\n"
    ".globl call_kernel_checked\n"
    ".type call_kernel_checked, @function\n"
    "call_kernel_checked:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  pushq %r9\n"                 /* rsp % 16 == 0 after 7 pushes */
    "  movq %rdi, %r10\n"           /* fn */
    "  movq %rsi, %r12\n"           /* a0 */
    "  movq %rdx, %r13\n"           /* a1 */
    "  movq %rcx, %r14\n"           /* a2 */
    "  movq %r8,  %r15\n"           /* a3 */
    "  subq $8192, %rsp\n"          /* poison 8 KiB stack frame below rsp */
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $8192, %rsp\n"
    "  movq %r12, %rdi\n"
    "  movq %r13, %rsi\n"
    "  movq %r14, %rdx\n"
    "  movq %r15, %rcx\n"
    "  movabsq $0x1111222233334444, %rbx\n"
    "  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0x456789ABCDEF0123, %r14\n"
    "  movabsq $0xFEDCBA9876543210, %r15\n"
    "  callq *%r10\n"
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
    "  popq %r9\n"
    "  movq %r11, (%r9)\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  retq\n"
    ".size call_kernel_checked, .-call_kernel_checked\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
    ".previous\n"
);

/* -------------------------------------------------------------------------
 * Deterministic xorshift64* PRNG for reproducible fuzzing
 * ------------------------------------------------------------------------- */
static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;

static uint64_t rng_u64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static void rng_fill(uint8_t *dst, size_t n) {
    size_t i = 0;
    while (i + 8 <= n) {
        uint64_t v = rng_u64();
        memcpy(dst + i, &v, 8);
        i += 8;
    }
    if (i < n) {
        uint64_t v = rng_u64();
        memcpy(dst + i, &v, n - i);
    }
}

static inline uint32_t load_u32_le(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, 4);
    return v;
}

static inline void store_u32_le(uint8_t *p, uint32_t v) {
    memcpy(p, &v, 4);
}

static inline uint64_t load_u64_le(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, 8);
    return v;
}

static inline void store_u64_le(uint8_t *p, uint64_t v) {
    memcpy(p, &v, 8);
}

static inline uint16_t load_u16_le(const uint8_t *p) {
    uint16_t v;
    memcpy(&v, p, 2);
    return v;
}

static inline void store_u16_le(uint8_t *p, uint16_t v) {
    memcpy(p, &v, 2);
}

/* -------------------------------------------------------------------------
 * PROT_NONE Double-Guarded Buffer Allocator
 * Layout: [PROT_NONE page] [RW payload page(s)] [PROT_NONE page]
 * ------------------------------------------------------------------------- */
typedef struct {
    uint8_t *raw;
    size_t raw_size;
    size_t page_size;
    size_t payload_size;
} GuardedRegion;

static GuardedRegion guarded_alloc(size_t max_buf_bytes) {
    long ps = sysconf(_SC_PAGESIZE);
    if (ps <= 0) {
        fprintf(stderr, "sysconf(_SC_PAGESIZE) failed\n");
        exit(2);
    }
    size_t page_size = (size_t)ps;
    size_t payload_pages = (max_buf_bytes + page_size - 1) / page_size;
    if (payload_pages == 0) payload_pages = 1;
    size_t payload_size = payload_pages * page_size;
    size_t raw_size = payload_size + 2 * page_size;

    uint8_t *raw = mmap(NULL, raw_size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) {
        perror("mmap PROT_NONE");
        exit(2);
    }
    if (mprotect(raw + page_size, payload_size, PROT_READ | PROT_WRITE) != 0) {
        perror("mprotect RW");
        exit(2);
    }
    GuardedRegion r = { raw, raw_size, page_size, payload_size };
    return r;
}

static void guarded_free(GuardedRegion *r) {
    if (r->raw != NULL) {
        munmap(r->raw, r->raw_size);
        r->raw = NULL;
    }
}

/*
 * Place `len` bytes inside `r` either flush against the LOWER PROT_NONE guard
 * page (upper_edge == 0) or flush against the UPPER PROT_NONE guard page
 * (upper_edge == 1), filling unused payload bytes with canary 0x5A.
 */
static uint8_t *guarded_place(const GuardedRegion *r, size_t len, int upper_edge) {
    uint8_t *payload = r->raw + r->page_size;
    memset(payload, 0x5A, r->payload_size);
    if (upper_edge) {
        return payload + (r->payload_size - len);
    }
    return payload;
}

static int guarded_check_canaries(const GuardedRegion *r, const uint8_t *buf, size_t len) {
    const uint8_t *payload = r->raw + r->page_size;
    const uint8_t *end = payload + r->payload_size;
    for (const uint8_t *p = payload; p < buf; p++) {
        if (*p != 0x5A) return 0;
    }
    for (const uint8_t *p = buf + len; p < end; p++) {
        if (*p != 0x5A) return 0;
    }
    return 1;
}

/* -------------------------------------------------------------------------
 * Reference Crypto Oracles (Independent C99 Implementations)
 * ------------------------------------------------------------------------- */

/* 1. RFC 8439 ChaCha20 Reference */
static inline uint32_t rotl32(uint32_t v, int c) {
    return (v << c) | (v >> (32 - c));
}

static void chacha_qr(uint32_t *s, int a, int b, int c, int d) {
    s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 16);
    s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 12);
    s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 8);
    s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 7);
}

static void ref_chacha20_block(const uint8_t key[32], const uint8_t nonce[12], uint32_t ctr, uint8_t out[64]) {
    uint32_t init[16];
    init[0] = 0x61707865u;
    init[1] = 0x3320646eu;
    init[2] = 0x79622d32u;
    init[3] = 0x6b206574u;
    for (int i = 0; i < 8; i++) init[4 + i] = load_u32_le(key + i * 4);
    init[12] = ctr;
    init[13] = load_u32_le(nonce + 0);
    init[14] = load_u32_le(nonce + 4);
    init[15] = load_u32_le(nonce + 8);

    uint32_t w[16];
    memcpy(w, init, sizeof(w));
    for (int r = 0; r < 10; r++) {
        chacha_qr(w, 0, 4, 8, 12);
        chacha_qr(w, 1, 5, 9, 13);
        chacha_qr(w, 2, 6, 10, 14);
        chacha_qr(w, 3, 7, 11, 15);
        chacha_qr(w, 0, 5, 10, 15);
        chacha_qr(w, 1, 6, 11, 12);
        chacha_qr(w, 2, 7, 8, 13);
        chacha_qr(w, 3, 4, 9, 14);
    }
    for (int i = 0; i < 16; i++) {
        store_u32_le(out + i * 4, w[i] + init[i]);
    }
}

static void ref_chacha20_xor(
    const uint8_t key[32], const uint8_t nonce[12], uint32_t ctr,
    const uint8_t *in, uint8_t *out, size_t len
) {
    uint8_t ks[64];
    size_t pos = 0;
    uint32_t c = ctr;
    while (pos < len) {
        ref_chacha20_block(key, nonce, c++, ks);
        size_t take = (len - pos < 64) ? (len - pos) : 64;
        for (size_t i = 0; i < take; i++) {
            out[pos + i] = in[pos + i] ^ ks[i];
        }
        pos += take;
    }
}

/* 2. RFC 8439 Poly1305 Reference (exact 5 x 26-bit limbs mod 2^130 - 5) */
static void ref_poly1305_mac(const uint8_t key[32], const uint8_t *msg, size_t len, uint8_t tag[16]) {
    uint8_t rk[16];
    memcpy(rk, key, 16);
    rk[3] &= 15; rk[7] &= 15; rk[11] &= 15; rk[15] &= 15;
    rk[4] &= 252; rk[8] &= 252; rk[12] &= 252;

    uint64_t r0 = (load_u32_le(rk + 0)) & 0x3ffffffULL;
    uint64_t r1 = (load_u32_le(rk + 3) >> 2) & 0x3ffff03ULL;
    uint64_t r2 = (load_u32_le(rk + 6) >> 4) & 0x3ffc0ffULL;
    uint64_t r3 = (load_u32_le(rk + 9) >> 6) & 0x3f03fffULL;
    uint64_t r4 = (load_u32_le(rk + 12) >> 8) & 0x00fffffULL;

    uint64_t s1 = r1 * 5, s2 = r2 * 5, s3 = r3 * 5, s4 = r4 * 5;
    uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, h4 = 0;

    size_t pos = 0;
    while (pos < len) {
        uint8_t blk[17];
        memset(blk, 0, sizeof(blk));
        size_t take = (len - pos < 16) ? (len - pos) : 16;
        memcpy(blk, msg + pos, take);
        blk[take] = 1;
        pos += take;

        h0 += (load_u32_le(blk + 0)) & 0x3ffffffULL;
        h1 += (load_u32_le(blk + 3) >> 2) & 0x3ffffffULL;
        h2 += (load_u32_le(blk + 6) >> 4) & 0x3ffffffULL;
        h3 += (load_u32_le(blk + 9) >> 6) & 0x3ffffffULL;
        h4 += (load_u32_le(blk + 12) >> 8) | ((uint64_t)blk[16] << 24);

        uint64_t d0 = h0*r0 + h1*s4 + h2*s3 + h3*s2 + h4*s1;
        uint64_t d1 = h0*r1 + h1*r0 + h2*s4 + h3*s3 + h4*s2;
        uint64_t d2 = h0*r2 + h1*r1 + h2*r0 + h3*s4 + h4*s3;
        uint64_t d3 = h0*r3 + h1*r2 + h2*r1 + h3*r0 + h4*s4;
        uint64_t d4 = h0*r4 + h1*r3 + h2*r2 + h3*r1 + h4*r0;

        uint64_t c;
        c = d0 >> 26; h0 = d0 & 0x3ffffffULL; d1 += c;
        c = d1 >> 26; h1 = d1 & 0x3ffffffULL; d2 += c;
        c = d2 >> 26; h2 = d2 & 0x3ffffffULL; d3 += c;
        c = d3 >> 26; h3 = d3 & 0x3ffffffULL; d4 += c;
        c = d4 >> 26; h4 = d4 & 0x3ffffffULL; h0 += c * 5;
        c = h0 >> 26; h0 &= 0x3ffffffULL;     h1 += c;
    }

    uint64_t c;
    c = h1 >> 26; h1 &= 0x3ffffffULL; h2 += c;
    c = h2 >> 26; h2 &= 0x3ffffffULL; h3 += c;
    c = h3 >> 26; h3 &= 0x3ffffffULL; h4 += c;
    c = h4 >> 26; h4 &= 0x3ffffffULL; h0 += c * 5;
    c = h0 >> 26; h0 &= 0x3ffffffULL; h1 += c;

    uint64_t g0 = h0 + 5; c = g0 >> 26; g0 &= 0x3ffffffULL;
    uint64_t g1 = h1 + c; c = g1 >> 26; g1 &= 0x3ffffffULL;
    uint64_t g2 = h2 + c; c = g2 >> 26; g2 &= 0x3ffffffULL;
    uint64_t g3 = h3 + c; c = g3 >> 26; g3 &= 0x3ffffffULL;
    uint64_t g4 = h4 + c - (1ULL << 26);

    uint64_t mask = (g4 >> 63) - 1;
    h0 = (h0 & ~mask) | (g0 & mask);
    h1 = (h1 & ~mask) | (g1 & mask);
    h2 = (h2 & ~mask) | (g2 & mask);
    h3 = (h3 & ~mask) | (g3 & mask);
    h4 = (h4 & ~mask) | (g4 & mask);

    uint64_t f0 = (h0 | (h1 << 26)) & 0xffffffffULL;
    uint64_t f1 = ((h1 >> 6) | (h2 << 20)) & 0xffffffffULL;
    uint64_t f2 = ((h2 >> 12) | (h3 << 14)) & 0xffffffffULL;
    uint64_t f3 = ((h3 >> 18) | (h4 << 8)) & 0xffffffffULL;

    uint64_t t;
    t = f0 + load_u32_le(key + 16); store_u32_le(tag + 0, (uint32_t)t);
    t = f1 + load_u32_le(key + 20) + (t >> 32); store_u32_le(tag + 4, (uint32_t)t);
    t = f2 + load_u32_le(key + 24) + (t >> 32); store_u32_le(tag + 8, (uint32_t)t);
    t = f3 + load_u32_le(key + 28) + (t >> 32); store_u32_le(tag + 12, (uint32_t)t);
}

/* 3. FIPS 202 Keccak-f[1600] / SHA3-384 / SHA3-512 / SHAKE256 Reference */
static inline uint64_t rotl64(uint64_t x, int n) {
    return (n == 0) ? x : ((x << n) | (x >> (64 - n)));
}

static const uint64_t KECCAK_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL,
};

static const int KECCAK_PI[24] = {
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
    15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
};

static const int KECCAK_ROT[24] = {
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
};

static void ref_keccak_f1600(uint64_t st[25]) {
    for (int r = 0; r < 24; r++) {
        uint64_t C[5], D[5];
        for (int x = 0; x < 5; x++) {
            C[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        for (int x = 0; x < 5; x++) {
            D[x] = C[(x + 4) % 5] ^ rotl64(C[(x + 1) % 5], 1);
            for (int y = 0; y < 25; y += 5) st[y + x] ^= D[x];
        }
        uint64_t cur = st[1];
        for (int i = 0; i < 24; i++) {
            int j = KECCAK_PI[i];
            uint64_t tmp = st[j];
            st[j] = rotl64(cur, KECCAK_ROT[i]);
            cur = tmp;
        }
        for (int y = 0; y < 25; y += 5) {
            uint64_t t[5];
            for (int x = 0; x < 5; x++) t[x] = st[y + x];
            for (int x = 0; x < 5; x++) {
                st[y + x] = t[x] ^ ((~t[(x + 1) % 5]) & t[(x + 2) % 5]);
            }
        }
        st[0] ^= KECCAK_RC[r];
    }
}

static void ref_keccak_sponge(
    const uint8_t *msg, size_t len, size_t rate, uint8_t pad_byte, uint8_t *out, size_t out_len
) {
    uint64_t st[25];
    memset(st, 0, sizeof(st));
    uint8_t st_bytes[200];
    size_t pos = 0;
    while (len - pos >= rate) {
        memcpy(st_bytes, st, 200);
        for (size_t i = 0; i < rate; i++) st_bytes[i] ^= msg[pos + i];
        memcpy(st, st_bytes, 200);
        ref_keccak_f1600(st);
        pos += rate;
    }
    memcpy(st_bytes, st, 200);
    size_t rem = len - pos;
    for (size_t i = 0; i < rem; i++) st_bytes[i] ^= msg[pos + i];
    st_bytes[rem] ^= pad_byte;
    st_bytes[rate - 1] ^= 0x80;
    memcpy(st, st_bytes, 200);
    ref_keccak_f1600(st);

    size_t opos = 0;
    while (opos < out_len) {
        memcpy(st_bytes, st, 200);
        size_t take = (out_len - opos < rate) ? (out_len - opos) : rate;
        memcpy(out + opos, st_bytes, take);
        opos += take;
        if (opos < out_len) ref_keccak_f1600(st);
    }
}

/* 4. Exact Schoolbook Negacyclic Polynomial Convolution mod (X^256 + 1, q) */
static void ref_negacyclic_mul_u16(
    const uint16_t f[256], const uint16_t g[256], uint16_t out[256], uint32_t q
) {
    int64_t acc[256];
    memset(acc, 0, sizeof(acc));
    for (int i = 0; i < 256; i++) {
        for (int j = 0; j < 256; j++) {
            int64_t prod = (int64_t)f[i] * (int64_t)g[j];
            if (i + j < 256) acc[i + j] += prod;
            else acc[i + j - 256] -= prod;
        }
    }
    for (int i = 0; i < 256; i++) {
        int64_t v = acc[i] % (int64_t)q;
        if (v < 0) v += (int64_t)q;
        out[i] = (uint16_t)v;
    }
}

static void ref_negacyclic_mul_u32(
    const uint32_t f[256], const uint32_t g[256], uint32_t out[256], uint64_t q
) {
    __int128 acc[256];
    memset(acc, 0, sizeof(acc));
    for (int i = 0; i < 256; i++) {
        for (int j = 0; j < 256; j++) {
            __int128 prod = (__int128)f[i] * (__int128)g[j];
            if (i + j < 256) acc[i + j] += prod;
            else acc[i + j - 256] -= prod;
        }
    }
    for (int i = 0; i < 256; i++) {
        __int128 v = acc[i] % (__int128)q;
        if (v < 0) v += (__int128)q;
        out[i] = (uint32_t)v;
    }
}

static inline uint32_t rotr32(uint32_t x, int n) {
    return (x >> n) | (x << (32 - n));
}

static void blake3_g(uint32_t s[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my;
    s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 7);
}

static void ref_blake3_compress(const uint8_t ctx[48], const uint8_t block[64], uint8_t out[64]) {
    static const uint32_t iv[4] = { 0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au };
    static const int perm[16] = { 2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8 };
    uint32_t cv[8], m[16], s[16];
    for (int i = 0; i < 8; i++) {
        cv[i] = load_u32_le(ctx + i * 4);
        s[i] = cv[i];
    }
    for (int i = 0; i < 4; i++) s[8 + i] = iv[i];
    for (int i = 0; i < 4; i++) s[12 + i] = load_u32_le(ctx + 32 + i * 4);
    for (int i = 0; i < 16; i++) m[i] = load_u32_le(block + i * 4);
    for (int r = 0; r < 7; r++) {
        blake3_g(s, 0, 4, 8,  12, m[0],  m[1]);
        blake3_g(s, 1, 5, 9,  13, m[2],  m[3]);
        blake3_g(s, 2, 6, 10, 14, m[4],  m[5]);
        blake3_g(s, 3, 7, 11, 15, m[6],  m[7]);
        blake3_g(s, 0, 5, 10, 15, m[8],  m[9]);
        blake3_g(s, 1, 6, 11, 12, m[10], m[11]);
        blake3_g(s, 2, 7, 8,  13, m[12], m[13]);
        blake3_g(s, 3, 4, 9,  14, m[14], m[15]);
        if (r < 6) {
            uint32_t next[16];
            for (int i = 0; i < 16; i++) next[i] = m[perm[i]];
            memcpy(m, next, sizeof(m));
        }
    }
    for (int i = 0; i < 8; i++) {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    }
    for (int i = 0; i < 16; i++) store_u32_le(out + i * 4, s[i]);
}

/* -------------------------------------------------------------------------
 * Global Counters, CPUID/Microcode Audit, AVX-512VL Masked-EVEX PROT_NONE
 * Fuzzing & Signal Handler
 * ------------------------------------------------------------------------- */
static volatile sig_atomic_t g_sigsegv_count = 0;
static volatile sig_atomic_t g_expect_guard_sigsegv = 0;
static sigjmp_buf g_guard_jmp;
static uint64_t g_total_calls = 0;
static uint64_t g_mismatches = 0;
static uint64_t g_callee_clobbers = 0;
static uint64_t g_canary_violations = 0;

static void crash_handler(int sig) {
    if (sig == SIGSEGV && g_expect_guard_sigsegv) {
        g_expect_guard_sigsegv = 0;
        siglongjmp(g_guard_jmp, 1);
    }
    g_sigsegv_count++;
    const char msg[] = "FATAL: unexpected signal during PROT_NONE fuzzing\n";
    ssize_t unused = write(STDERR_FILENO, msg, sizeof(msg) - 1);
    (void)unused;
    _exit(128 + sig);
}

static void cpuid_query(
    uint32_t leaf, uint32_t subleaf,
    uint32_t *eax, uint32_t *ebx, uint32_t *ecx, uint32_t *edx
) {
    uint32_t a = 0, b = 0, c = 0, d = 0;
    __asm__ __volatile__(
        "cpuid"
        : "=a"(a), "=b"(b), "=c"(c), "=d"(d)
        : "a"(leaf), "c"(subleaf)
    );
    *eax = a; *ebx = b; *ecx = c; *edx = d;
}

static uint64_t xgetbv_query(uint32_t xcr) {
    uint32_t eax = 0, edx = 0;
    __asm__ __volatile__(
        ".byte 0x0f, 0x01, 0xd0" /* xgetbv */
        : "=a"(eax), "=d"(edx)
        : "c"(xcr)
    );
    return ((uint64_t)edx << 32) | (uint64_t)eax;
}

typedef struct {
    char vendor[16];
    uint32_t family;
    uint32_t model;
    uint32_t stepping;
    int is_amd_zen5;
    int has_avx512f;
    int has_avx512vl;
    int has_os_avx512;
    int has_pku;
    int has_ospke;
    int cpuid_80000021_eax_bit4_invlpgb_fix;
    char microcode_status[32];
    char microcode_raw[32];
} CpuMicrocodeAudit;

static void probe_cpu_and_microcode(CpuMicrocodeAudit *out) {
    memset(out, 0, sizeof(*out));
    snprintf(out->microcode_status, sizeof(out->microcode_status), "%s", "masked_or_unknown");
    snprintf(out->microcode_raw, sizeof(out->microcode_raw), "%s", "masked/unknown");

    uint32_t a = 0, b = 0, c = 0, d = 0;
    cpuid_query(0, 0, &a, &b, &c, &d);
    uint32_t max_leaf = a;
    memcpy(out->vendor + 0, &b, 4);
    memcpy(out->vendor + 4, &d, 4);
    memcpy(out->vendor + 8, &c, 4);
    out->vendor[12] = '\0';

    if (max_leaf >= 1) {
        cpuid_query(1, 0, &a, &b, &c, &d);
        uint32_t base_family = (a >> 8) & 0xFu;
        uint32_t ext_family  = (a >> 20) & 0xFFu;
        uint32_t base_model  = (a >> 4) & 0xFu;
        uint32_t ext_model   = (a >> 16) & 0xFu;
        out->stepping = a & 0xFu;
        out->family = (base_family == 0xFu) ? (base_family + ext_family) : base_family;
        out->model  = (base_family == 0x6u || base_family == 0xFu)
                      ? ((ext_model << 4) | base_model) : base_model;
        int has_osxsave = (int)((c >> 27) & 1u);
        if (has_osxsave) {
            uint64_t xcr0 = xgetbv_query(0);
            /* XCR0 bits 1(SSE), 2(AVX), 5(opmask), 6(ZMM_Hi256), 7(Hi16_ZMM) = 0xE6 */
            out->has_os_avx512 = ((xcr0 & 0xE6ULL) == 0xE6ULL) ? 1 : 0;
        }
    }

    if (max_leaf >= 7) {
        cpuid_query(7, 0, &a, &b, &c, &d);
        out->has_avx512f  = (int)((b >> 16) & 1u);
        out->has_avx512vl = (int)((b >> 31) & 1u);
        out->has_pku      = (int)((c >> 3) & 1u);
        out->has_ospke    = (int)((c >> 4) & 1u);
    }

    cpuid_query(0x80000000u, 0, &a, &b, &c, &d);
    if (a >= 0x80000021u) {
        cpuid_query(0x80000021u, 0, &a, &b, &c, &d);
        out->cpuid_80000021_eax_bit4_invlpgb_fix = (int)((a >> 4) & 1u);
    }

    out->is_amd_zen5 = (strcmp(out->vendor, "AuthenticAMD") == 0 && out->family == 0x1Au) ? 1 : 0;

    /* Read /proc/cpuinfo microcode level with honest masked/unknown fallback */
    FILE *f = fopen("/proc/cpuinfo", "r");
    if (f != NULL) {
        char line[256];
        while (fgets(line, sizeof(line), f) != NULL) {
            if (strncmp(line, "microcode", 9) == 0) {
                const char *colon = strchr(line, ':');
                if (colon != NULL) {
                    const char *p = colon + 1;
                    while (*p == ' ' || *p == '\t') p++;
                    char tok[32];
                    size_t n = 0;
                    while (*p != '\0' && *p != '\n' && *p != '\r' && *p != ' ' && *p != '\t' &&
                           n + 1 < sizeof(tok)) {
                        if ((*p >= '0' && *p <= '9') || (*p >= 'a' && *p <= 'f') ||
                            (*p >= 'A' && *p <= 'F') || *p == 'x' || *p == 'X') {
                            tok[n++] = *p;
                        }
                        p++;
                    }
                    tok[n] = '\0';
                    if (n > 0) {
                        uint64_t parsed = strtoull(tok, NULL, 0);
                        if (parsed != 0ULL) {
                            snprintf(out->microcode_status, sizeof(out->microcode_status), "%s", "observed");
                            snprintf(out->microcode_raw, sizeof(out->microcode_raw), "%s", tok);
                        }
                    }
                }
                break;
            }
        }
        fclose(f);
    }
}

typedef void (*evex_mask_fn)(const uint8_t *src_rdi, uint8_t *dst_rsi, uint32_t mask_edx);

typedef struct {
    int supported;
    const char *skipped_reason;
    uint64_t checks;
    uint64_t mismatches;
    uint64_t canary_violations;
    uint64_t guard_fault_neg_controls_passed;
} EvexMaskedProtNoneResult;

/* Static `.text` AVX-512VL masked-EVEX test stubs (zero runtime mprotect(..., RX)).
 * Verified via llvm-mc --triple=x86_64-unknown-linux-gnu --show-encoding:
 *   kmovw k1, edx                         : c5 f8 92 ca
 *   vmovdqu32 ymm0 {k1}{z}, [rdi]         : 62 f1 7e a9 6f 07
 *   vmovdqu32 [rsi], ymm0                 : 62 f1 7e 28 7f 06
 *   vmovdqu32 ymm0, [rdi]                 : 62 f1 7e 28 6f 07
 *   vmovdqu32 [rsi] {k1}, ymm0            : 62 f1 7e 29 7f 06
 *   vmovdqu32 xmm0 {k1}{z}, [rdi]         : 62 f1 7e 89 6f 07
 *   vmovdqu32 [rsi], xmm0                 : 62 f1 7e 08 7f 06
 *   vmovdqu32 xmm0, [rdi]                 : 62 f1 7e 08 6f 07
 *   vmovdqu32 [rsi] {k1}, xmm0            : 62 f1 7e 09 7f 06
 *   vzeroupper; ret                       : c5 f8 77 c3
 * Only invoked after explicit CPUID + XCR0 AVX-512F/AVX-512VL gating. */
extern void evex_stub_ld256(const uint8_t *src_rdi, uint8_t *dst_rsi, uint32_t mask_edx);
extern void evex_stub_st256(const uint8_t *src_rdi, uint8_t *dst_rsi, uint32_t mask_edx);
extern void evex_stub_ld128(const uint8_t *src_rdi, uint8_t *dst_rsi, uint32_t mask_edx);
extern void evex_stub_st128(const uint8_t *src_rdi, uint8_t *dst_rsi, uint32_t mask_edx);

__asm__(
    ".text\n"
    ".p2align 4\n"
    ".globl evex_stub_ld256\n"
    ".type evex_stub_ld256, @function\n"
    "evex_stub_ld256:\n"
    "  .byte 0xc5, 0xf8, 0x92, 0xca\n"
    "  .byte 0x62, 0xf1, 0x7e, 0xa9, 0x6f, 0x07\n"
    "  .byte 0x62, 0xf1, 0x7e, 0x28, 0x7f, 0x06\n"
    "  .byte 0xc5, 0xf8, 0x77, 0xc3\n"
    ".size evex_stub_ld256, .-evex_stub_ld256\n"
    ".p2align 4\n"
    ".globl evex_stub_st256\n"
    ".type evex_stub_st256, @function\n"
    "evex_stub_st256:\n"
    "  .byte 0xc5, 0xf8, 0x92, 0xca\n"
    "  .byte 0x62, 0xf1, 0x7e, 0x28, 0x6f, 0x07\n"
    "  .byte 0x62, 0xf1, 0x7e, 0x29, 0x7f, 0x06\n"
    "  .byte 0xc5, 0xf8, 0x77, 0xc3\n"
    ".size evex_stub_st256, .-evex_stub_st256\n"
    ".p2align 4\n"
    ".globl evex_stub_ld128\n"
    ".type evex_stub_ld128, @function\n"
    "evex_stub_ld128:\n"
    "  .byte 0xc5, 0xf8, 0x92, 0xca\n"
    "  .byte 0x62, 0xf1, 0x7e, 0x89, 0x6f, 0x07\n"
    "  .byte 0x62, 0xf1, 0x7e, 0x08, 0x7f, 0x06\n"
    "  .byte 0xc5, 0xf8, 0x77, 0xc3\n"
    ".size evex_stub_ld128, .-evex_stub_ld128\n"
    ".p2align 4\n"
    ".globl evex_stub_st128\n"
    ".type evex_stub_st128, @function\n"
    "evex_stub_st128:\n"
    "  .byte 0xc5, 0xf8, 0x92, 0xca\n"
    "  .byte 0x62, 0xf1, 0x7e, 0x08, 0x6f, 0x07\n"
    "  .byte 0x62, 0xf1, 0x7e, 0x09, 0x7f, 0x06\n"
    "  .byte 0xc5, 0xf8, 0x77, 0xc3\n"
    ".size evex_stub_st128, .-evex_stub_st128\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
    ".previous\n"
);

/*
 * AVX-512VL Masked Load/Store PROT_NONE Guard-Page Boundary Suite (Zen 4/5 Quirk):
 * Exercises EVEX 128-bit and 256-bit vmovdqu32 masked loads ({k1}{z}) and masked
 * stores ({k1}) positioned so unselected (masked-off) lanes overhang directly into
 * BOTH the lower and upper PROT_NONE guard pages. Also runs two sigsetjmp negative
 * controls enabling an active lane inside the PROT_NONE guard page to prove the
 * hardware guard pages genuinely trap SIGSEGV.
 */
static EvexMaskedProtNoneResult run_avx512vl_masked_evex_prot_none_fuzz(
    const CpuMicrocodeAudit *cpu
) {
    EvexMaskedProtNoneResult res;
    memset(&res, 0, sizeof(res));

    if (!cpu->has_avx512f || !cpu->has_avx512vl || !cpu->has_os_avx512) {
        res.supported = 0;
        res.skipped_reason = "cpuid_avx512f_avx512vl_or_xcr0_unavailable";
        return res;
    }
    res.supported = 1;
    res.skipped_reason = "none";

    evex_mask_fn fn_ld256 = evex_stub_ld256;
    evex_mask_fn fn_st256 = evex_stub_st256;
    evex_mask_fn fn_ld128 = evex_stub_ld128;
    evex_mask_fn fn_st128 = evex_stub_st128;

    GuardedRegion reg = guarded_alloc(4096);
    uint8_t *payload = reg.raw + reg.page_size;
    uint8_t *payload_end = payload + reg.payload_size;

    /* 256-bit (8 lanes x 4 B) & 128-bit (4 lanes x 4 B) across upper & lower PROT_NONE edges */
    for (int width_idx = 0; width_idx < 2; width_idx++) {
        int lanes = (width_idx == 0) ? 8 : 4;
        evex_mask_fn fn_ld = (width_idx == 0) ? fn_ld256 : fn_ld128;
        evex_mask_fn fn_st = (width_idx == 0) ? fn_st256 : fn_st128;

        for (int round = 0; round < 32; round++) {
            for (int k = 0; k <= lanes; k++) {
                /* A. Upper-edge PROT_NONE overhang:
                 *    ptr = payload_end - k*4 -> lanes [0..k-1] in RW, lanes [k..lanes-1] in PROT_NONE */
                uint32_t avail_hi = (k == 0) ? 0u : ((1u << (unsigned)k) - 1u);
                uint32_t mask_hi = avail_hi & (uint32_t)((round == 0) ? 0xFFu : rng_u64());
                uint8_t *ptr_hi = payload_end - (size_t)k * 4u;

                /* Masked Load {k1}{z} overhanging UPPER PROT_NONE guard page */
                memset(payload, 0x5A, reg.payload_size);
                uint32_t src_words[8];
                memset(src_words, 0, sizeof(src_words));
                for (int l = 0; l < k; l++) {
                    src_words[l] = (uint32_t)rng_u64();
                    store_u32_le(ptr_hi + (size_t)l * 4u, src_words[l]);
                }
                uint32_t dst_words[8];
                memset(dst_words, 0xCC, sizeof(dst_words));
                fn_ld(ptr_hi, (uint8_t *)dst_words, mask_hi);
                res.checks++;
                for (int l = 0; l < lanes; l++) {
                    uint32_t exp = ((mask_hi >> (unsigned)l) & 1u) ? src_words[l] : 0u;
                    if (dst_words[l] != exp) { res.mismatches++; break; }
                }
                if (!guarded_check_canaries(&reg, ptr_hi, (size_t)k * 4u)) {
                    res.canary_violations++;
                }

                /* Masked Store {k1} overhanging UPPER PROT_NONE guard page */
                memset(payload, 0x5A, reg.payload_size);
                uint32_t init_words[8], write_words[8];
                memset(init_words, 0, sizeof(init_words));
                for (int l = 0; l < lanes; l++) write_words[l] = (uint32_t)rng_u64();
                for (int l = 0; l < k; l++) {
                    init_words[l] = (uint32_t)rng_u64();
                    store_u32_le(ptr_hi + (size_t)l * 4u, init_words[l]);
                }
                fn_st((const uint8_t *)write_words, ptr_hi, mask_hi);
                res.checks++;
                for (int l = 0; l < k; l++) {
                    uint32_t exp = ((mask_hi >> (unsigned)l) & 1u) ? write_words[l] : init_words[l];
                    if (load_u32_le(ptr_hi + (size_t)l * 4u) != exp) { res.mismatches++; break; }
                }
                if (!guarded_check_canaries(&reg, ptr_hi, (size_t)k * 4u)) {
                    res.canary_violations++;
                }

                /* B. Lower-edge PROT_NONE overhang:
                 *    ptr = payload - (lanes - k)*4 -> lanes [0..lanes-k-1] in PROT_NONE,
                 *    lanes [lanes-k..lanes-1] in RW starting at `payload`. */
                int skip = lanes - k;
                uint32_t avail_lo = (k == 0) ? 0u : (((1u << (unsigned)k) - 1u) << (unsigned)skip);
                uint32_t mask_lo = avail_lo & (uint32_t)((round == 0) ? 0xFFu : rng_u64());
                uint8_t *ptr_lo = payload - (size_t)skip * 4u;

                /* Masked Load {k1}{z} overhanging LOWER PROT_NONE guard page */
                memset(payload, 0x5A, reg.payload_size);
                memset(src_words, 0, sizeof(src_words));
                for (int l = skip; l < lanes; l++) {
                    src_words[l] = (uint32_t)rng_u64();
                    store_u32_le(payload + (size_t)(l - skip) * 4u, src_words[l]);
                }
                memset(dst_words, 0xCC, sizeof(dst_words));
                fn_ld(ptr_lo, (uint8_t *)dst_words, mask_lo);
                res.checks++;
                for (int l = 0; l < lanes; l++) {
                    uint32_t exp = ((mask_lo >> (unsigned)l) & 1u) ? src_words[l] : 0u;
                    if (dst_words[l] != exp) { res.mismatches++; break; }
                }
                if (!guarded_check_canaries(&reg, payload, (size_t)k * 4u)) {
                    res.canary_violations++;
                }

                /* Masked Store {k1} overhanging LOWER PROT_NONE guard page */
                memset(payload, 0x5A, reg.payload_size);
                memset(init_words, 0, sizeof(init_words));
                for (int l = 0; l < lanes; l++) write_words[l] = (uint32_t)rng_u64();
                for (int l = skip; l < lanes; l++) {
                    init_words[l] = (uint32_t)rng_u64();
                    store_u32_le(payload + (size_t)(l - skip) * 4u, init_words[l]);
                }
                fn_st((const uint8_t *)write_words, ptr_lo, mask_lo);
                res.checks++;
                for (int l = skip; l < lanes; l++) {
                    uint32_t exp = ((mask_lo >> (unsigned)l) & 1u) ? write_words[l] : init_words[l];
                    if (load_u32_le(payload + (size_t)(l - skip) * 4u) != exp) {
                        res.mismatches++;
                        break;
                    }
                }
                if (!guarded_check_canaries(&reg, payload, (size_t)k * 4u)) {
                    res.canary_violations++;
                }
            }
        }
    }

    /* Non-vacuous positive-fault negative controls: enabling a single active lane
     * inside the UPPER or LOWER PROT_NONE guard page MUST trap SIGSEGV! */
    {
        uint32_t tmp_out[8];
        memset(tmp_out, 0, sizeof(tmp_out));
        /* Upper guard fault: lane 7 lands in upper PROT_NONE (ptr = payload_end - 28, mask = 0x80) */
        g_expect_guard_sigsegv = 1;
        if (sigsetjmp(g_guard_jmp, 1) == 0) {
            fn_ld256(payload_end - 28, (uint8_t *)tmp_out, 0x80u);
            g_expect_guard_sigsegv = 0;
            res.mismatches++; /* MUST have faulted! */
        } else {
            res.guard_fault_neg_controls_passed++;
        }

        /* Lower guard fault: lane 0 lands in lower PROT_NONE (ptr = payload - 4, mask = 0x01) */
        g_expect_guard_sigsegv = 1;
        if (sigsetjmp(g_guard_jmp, 1) == 0) {
            fn_st256((const uint8_t *)tmp_out, payload - 4, 0x01u);
            g_expect_guard_sigsegv = 0;
            res.mismatches++; /* MUST have faulted! */
        } else {
            res.guard_fault_neg_controls_passed++;
        }
    }

    guarded_free(&reg);
    return res;
}

static int64_t invoke_checked(
    noble_kernel_fn fn,
    uint8_t *a0,
    uint8_t *a1,
    int64_t a2,
    int64_t a3,
    uint64_t *per_kernel_calls
) {
    uint64_t clobber_mask = 0;
    int64_t rc = call_kernel_checked(fn, a0, a1, a2, a3, &clobber_mask);
    g_total_calls++;
    (*per_kernel_calls)++;
    if (clobber_mask != 0) {
        g_callee_clobbers++;
        fprintf(stderr, "CALLEE-SAVED CLOBBER: mask=0x%" PRIx64 "\n", clobber_mask);
    }
    return rc;
}

static noble_kernel_fn must_sym(void *handle, const char *name) {
    dlerror();
    void *sym = dlsym(handle, name);
    const char *err = dlerror();
    if (err != NULL || sym == NULL) {
        fprintf(stderr, "dlsym(%s) failed: %s\n", name, err ? err : "NULL");
        exit(2);
    }
    return (noble_kernel_fn)sym;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <libnoble_crypto.so> [--rounds-per-kernel N] | --evex-prot-none-only\n", argv[0]);
        return 2;
    }

    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = crash_handler;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    sigaction(SIGILL, &sa, NULL);

    CpuMicrocodeAudit cpu_audit;
    probe_cpu_and_microcode(&cpu_audit);
    EvexMaskedProtNoneResult evex_res = run_avx512vl_masked_evex_prot_none_fuzz(&cpu_audit);

    if (strcmp(argv[1], "--evex-prot-none-only") == 0) {
        int evex_ok = (evex_res.mismatches == 0 && evex_res.canary_violations == 0 &&
                       (!evex_res.supported ||
                        (evex_res.checks >= 1000 && evex_res.guard_fault_neg_controls_passed == 2)));
        printf(
            "{\n"
            "  \"schema\": \"noble-zen5-evex-prot-none-selftest/v1\",\n"
            "  \"passed\": %s,\n"
            "  \"cpu_microcode_audit\": {\n"
            "    \"vendor\": \"%s\",\n"
            "    \"family\": %" PRIu32 ",\n"
            "    \"model\": %" PRIu32 ",\n"
            "    \"stepping\": %" PRIu32 ",\n"
            "    \"is_amd_zen5\": %s,\n"
            "    \"has_pku\": %s,\n"
            "    \"has_ospke\": %s,\n"
            "    \"cpuid_80000021_eax_bit4_invlpgb_fix\": %s,\n"
            "    \"microcode_status\": \"%s\",\n"
            "    \"microcode\": \"%s\",\n"
            "    \"residual_assumption\": \"PhysicalCpuSilicon\"\n"
            "  },\n"
            "  \"avx512vl_masked_evex_prot_none\": {\n"
            "    \"supported\": %s,\n"
            "    \"skipped_reason\": \"%s\",\n"
            "    \"checks\": %" PRIu64 ",\n"
            "    \"mismatches\": %" PRIu64 ",\n"
            "    \"canary_violations\": %" PRIu64 ",\n"
            "    \"guard_fault_neg_controls_passed\": %" PRIu64 "\n"
            "  }\n"
            "}\n",
            evex_ok ? "true" : "false",
            cpu_audit.vendor,
            cpu_audit.family,
            cpu_audit.model,
            cpu_audit.stepping,
            cpu_audit.is_amd_zen5 ? "true" : "false",
            cpu_audit.has_pku ? "true" : "false",
            cpu_audit.has_ospke ? "true" : "false",
            cpu_audit.cpuid_80000021_eax_bit4_invlpgb_fix ? "true" : "false",
            cpu_audit.microcode_status,
            cpu_audit.microcode_raw,
            evex_res.supported ? "true" : "false",
            evex_res.skipped_reason,
            evex_res.checks,
            evex_res.mismatches,
            evex_res.canary_violations,
            evex_res.guard_fault_neg_controls_passed
        );
        return evex_ok ? 0 : 1;
    }

    const char *so_path = argv[1];
    uint64_t rounds = 800; /* 9 kernels x >= 800 rounds -> >= 10,000 live calls (>= 9,500 gate) */
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--rounds-per-kernel") == 0 && i + 1 < argc) {
            rounds = strtoull(argv[++i], NULL, 10);
        }
    }
    if (rounds < 100) rounds = 100;

    void *handle = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
    if (!handle) {
        fprintf(stderr, "dlopen(%s) failed: %s\n", so_path, dlerror());
        return 2;
    }

    noble_kernel_fn fn_rfc8439_ct = must_sym(handle, "noble_rfc8439_ct_verify");
    noble_kernel_fn fn_chacha20   = must_sym(handle, "noble_chacha20_block");
    noble_kernel_fn fn_poly1305   = must_sym(handle, "noble_poly1305_mac");
    noble_kernel_fn fn_kem_ntt    = must_sym(handle, "noble_mlkem1024_ntt");
    noble_kernel_fn fn_dsa_ntt    = must_sym(handle, "noble_mldsa87_ntt");
    noble_kernel_fn fn_keccak     = must_sym(handle, "noble_keccak_f1600");
    noble_kernel_fn fn_kem_fo     = must_sym(handle, "noble_mlkem1024_fo_select_verify");
    noble_kernel_fn fn_dsa_gate   = must_sym(handle, "noble_mldsa87_verify_gate");
    noble_kernel_fn fn_sha3_pad   = must_sym(handle, "noble_sha3_sponge_absorb_pad");
    noble_kernel_fn fn_blake3     = must_sym(handle, "noble_blake3_compress");

    GuardedRegion reg_a = guarded_alloc(4096);
    GuardedRegion reg_b = guarded_alloc(4096);

    uint64_t calls_ct = 0, calls_chacha = 0, calls_poly = 0;
    uint64_t calls_kem_ntt = 0, calls_dsa_ntt = 0, calls_keccak = 0;
    uint64_t calls_kem_fo = 0, calls_dsa_gate = 0, calls_sha3_pad = 0, calls_blake3 = 0;
    uint64_t neg_controls_passed = 0;

    /* ---------------------------------------------------------------------
     * Kernel 1: noble_rfc8439_ct_verify
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *tags = guarded_place(&reg_a, NOBLE_RFC8439_CT_VERIFY_TAGS_BYTES, edge);
        uint8_t *out  = guarded_place(&reg_b, NOBLE_RFC8439_CT_VERIFY_OUT_BYTES, 1 - edge);
        memset(tags, 0, NOBLE_RFC8439_CT_VERIFY_TAGS_BYTES);
        rng_fill(tags, 16);
        memcpy(tags + 16, tags, 16);
        rng_fill(out, 64);
        uint8_t saved_out[64];
        memcpy(saved_out, out, 64);

        int tamper = (r & 1) != 0;
        if (tamper) {
            size_t byte_idx = (size_t)(r % 16);
            uint8_t bit_mask = (uint8_t)(1u << ((r / 16) % 8));
            tags[16 + byte_idx] ^= bit_mask;
        }

        int64_t rc = invoke_checked(fn_rfc8439_ct, tags, out, 0, 0, &calls_ct);
        if (!guarded_check_canaries(&reg_a, tags, NOBLE_RFC8439_CT_VERIFY_TAGS_BYTES) ||
            !guarded_check_canaries(&reg_b, out, NOBLE_RFC8439_CT_VERIFY_OUT_BYTES)) {
            g_canary_violations++;
        }
        if (tamper) {
            uint8_t zeros[16] = {0};
            if (rc != NOBLE_CRYPTO_ERR_TAG_MISMATCH || memcmp(out, zeros, 16) != 0 ||
                memcmp(out + 16, saved_out + 16, 48) != 0) {
                g_mismatches++;
            } else {
                neg_controls_passed++;
            }
        } else {
            if (rc != NOBLE_CRYPTO_OK || memcmp(out, saved_out, 64) != 0) {
                g_mismatches++;
            }
        }
    }

    /* ---------------------------------------------------------------------
     * Kernel 2: noble_chacha20_block (op=1 BLOCK & op=2 XOR)
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_a, NOBLE_CHACHA20_CTX_BYTES, edge);
        uint8_t *io  = guarded_place(&reg_b, NOBLE_CHACHA20_IO_BYTES, 1 - edge);
        memset(ctx, 0, NOBLE_CHACHA20_CTX_BYTES);
        memset(io, 0, NOBLE_CHACHA20_IO_BYTES);
        rng_fill(ctx, 48);
        uint32_t ctr = load_u32_le(ctx + 44);

        if ((r % 3) == 0) {
            uint8_t exp[64];
            ref_chacha20_block(ctx, ctx + 32, ctr, exp);
            int64_t rc = invoke_checked(fn_chacha20, ctx, io, NOBLE_CHACHA20_OP_BLOCK, 0, &calls_chacha);
            if (rc != 64 || memcmp(io, exp, 64) != 0) g_mismatches++;
        } else {
            size_t len = (r % 17 == 0) ? 0 : ((r % 17 == 1) ? 1024 : (size_t)(rng_u64() % 1025));
            rng_fill(io, len);
            uint8_t exp[1024];
            ref_chacha20_xor(ctx, ctx + 32, ctr, io, exp, len);
            int64_t rc = invoke_checked(fn_chacha20, ctx, io, NOBLE_CHACHA20_OP_XOR, (int64_t)len, &calls_chacha);
            if (rc != (int64_t)len || (len > 0 && memcmp(io + 1024, exp, len) != 0)) g_mismatches++;
        }
        if (!guarded_check_canaries(&reg_a, ctx, NOBLE_CHACHA20_CTX_BYTES) ||
            !guarded_check_canaries(&reg_b, io, NOBLE_CHACHA20_IO_BYTES)) {
            g_canary_violations++;
        }
    }

    /* ---------------------------------------------------------------------
     * Kernel 3: noble_poly1305_mac (op=1 MAC, op=2 VERIFY, op=2 1-bit tamper)
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_a, NOBLE_POLY1305_CTX_BYTES, edge);
        uint8_t *io  = guarded_place(&reg_b, NOBLE_POLY1305_IO_BYTES, 1 - edge);
        memset(ctx, 0, NOBLE_POLY1305_CTX_BYTES);
        memset(io, 0, NOBLE_POLY1305_IO_BYTES);
        rng_fill(ctx, 32);
        size_t len = (r % 19 == 0) ? 0 : ((r % 19 == 1) ? 1024 : (size_t)(rng_u64() % 1025));
        rng_fill(io, len);

        uint8_t exp_tag[16];
        ref_poly1305_mac(ctx, io, len, exp_tag);

        int64_t rc_mac = invoke_checked(fn_poly1305, ctx, io, NOBLE_POLY1305_OP_MAC, (int64_t)len, &calls_poly);
        if (rc_mac != 16 || memcmp(ctx + 32, exp_tag, 16) != 0) g_mismatches++;

        int64_t rc_ver = invoke_checked(fn_poly1305, ctx, io, NOBLE_POLY1305_OP_VERIFY, (int64_t)len, &calls_poly);
        if (rc_ver != NOBLE_CRYPTO_OK) g_mismatches++;

        /* 1-bit tag tamper negative control */
        ctx[32 + (r % 16)] ^= (uint8_t)(1u << ((r / 16) % 8));
        int64_t rc_bad = invoke_checked(fn_poly1305, ctx, io, NOBLE_POLY1305_OP_VERIFY, (int64_t)len, &calls_poly);
        if (rc_bad != NOBLE_CRYPTO_ERR_TAG_MISMATCH) g_mismatches++;
        else neg_controls_passed++;

        if (!guarded_check_canaries(&reg_a, ctx, NOBLE_POLY1305_CTX_BYTES) ||
            !guarded_check_canaries(&reg_b, io, NOBLE_POLY1305_IO_BYTES)) {
            g_canary_violations++;
        }
    }

    /* ---------------------------------------------------------------------
     * Kernel 4: noble_mlkem1024_ntt (NTT/INTT roundtrip, MultiplyNTTs vs
     *           exact negacyclic convolution, MontReduce, BarrettReduce)
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_a, NOBLE_MLKEM1024_NTT_CTX_BYTES, edge);
        uint8_t *io  = guarded_place(&reg_b, NOBLE_MLKEM1024_NTT_IO_BYTES, 1 - edge);
        memset(ctx, 0, NOBLE_MLKEM1024_NTT_CTX_BYTES);
        memset(io, 0, NOBLE_MLKEM1024_NTT_IO_BYTES);

        if ((r % 25) == 0) {
            /* Exact negacyclic convolution check: INTT(MultiplyNTTs(NTT(f), NTT(g))) == f*g mod (X^256+1, 3329) */
            uint16_t f[256], g[256], exp_prod[256];
            for (int i = 0; i < 256; i++) {
                f[i] = (uint16_t)(rng_u64() % 3329u);
                g[i] = (uint16_t)(rng_u64() % 3329u);
                store_u16_le(io + i * 2, g[i]);
            }
            ref_negacyclic_mul_u16(f, g, exp_prod, 3329u);
            if ((r % 50) == 0) {
                /* Self-contained op=1/2/3 path */
                if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_NTT, 0, &calls_kem_ntt) != 0) g_mismatches++;
                memcpy(io + 512, io, 512); /* g_hat in io[512..1024) */
                for (int i = 0; i < 256; i++) store_u16_le(io + i * 2, f[i]);
                if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_NTT, 0, &calls_kem_ntt) != 0) g_mismatches++;
                if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_MULTIPLY_NTTS, 0, &calls_kem_ntt) != 0) g_mismatches++;
                memcpy(io, io + 1024, 512);
                if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_INTT, 0, &calls_kem_ntt) != 0) g_mismatches++;
            } else {
                /* Cached-zeta fast path: op=10 init -> op=11 NTT -> op=13 MultiplyNTTs -> op=12 INTT (ctx read-only) */
                if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_INIT_ZETAS, 0, &calls_kem_ntt) != 0) g_mismatches++;
                uint8_t ctx_snap[NOBLE_MLKEM1024_NTT_CTX_BYTES];
                memcpy(ctx_snap, ctx, NOBLE_MLKEM1024_NTT_CTX_BYTES);
                if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_NTT_CACHED, 0, &calls_kem_ntt) != 0) g_mismatches++;
                memcpy(io + 512, io, 512);
                for (int i = 0; i < 256; i++) store_u16_le(io + i * 2, f[i]);
                if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_NTT_CACHED, 0, &calls_kem_ntt) != 0) g_mismatches++;
                if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_MULTIPLY_NTTS_CACHED, 0, &calls_kem_ntt) != 0) g_mismatches++;
                memcpy(io, io + 1024, 512);
                if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_INTT_CACHED, 0, &calls_kem_ntt) != 0) g_mismatches++;
                if (memcmp(ctx, ctx_snap, NOBLE_MLKEM1024_NTT_CTX_BYTES) != 0) g_mismatches++;
            }
            for (int i = 0; i < 256; i++) {
                if (load_u16_le(io + i * 2) != exp_prod[i]) { g_mismatches++; break; }
            }
        } else if ((r % 5) == 0) {
            /* Op 4 (MontgomeryReduce) & Op 5 (BarrettReduce) */
            uint64_t x_mont = rng_u64() % (3329ULL * 65536ULL);
            int64_t got_m = invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_MONT_REDUCE, (int64_t)x_mont, &calls_kem_ntt);
            /* 2^{-16} mod 3329 = 169 */
            int64_t exp_m = (int64_t)(((x_mont % 3329ULL) * 169ULL) % 3329ULL);
            if (got_m != exp_m) g_mismatches++;

            uint64_t x_bar = rng_u64() % (1ULL << 28);
            int64_t got_b = invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_BARRETT_REDUCE, (int64_t)x_bar, &calls_kem_ntt);
            if (got_b != (int64_t)(x_bar % 3329ULL)) g_mismatches++;
        } else if ((r % 2) == 0) {
            /* Self-contained NTT -> INTT exact roundtrip */
            uint16_t orig[256];
            for (int i = 0; i < 256; i++) {
                orig[i] = (uint16_t)(rng_u64() % 3329u);
                store_u16_le(io + i * 2, orig[i]);
            }
            if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_NTT, 0, &calls_kem_ntt) != 0) g_mismatches++;
            if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_INTT, 0, &calls_kem_ntt) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                if (load_u16_le(io + i * 2) != orig[i]) { g_mismatches++; break; }
            }
        } else {
            /* Cached-zeta op=10 -> op=11 -> op=12 roundtrip + ctx invariance */
            uint16_t orig[256];
            for (int i = 0; i < 256; i++) {
                orig[i] = (uint16_t)(rng_u64() % 3329u);
                store_u16_le(io + i * 2, orig[i]);
            }
            if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_INIT_ZETAS, 0, &calls_kem_ntt) != 0) g_mismatches++;
            uint8_t ctx_snap[NOBLE_MLKEM1024_NTT_CTX_BYTES];
            memcpy(ctx_snap, ctx, NOBLE_MLKEM1024_NTT_CTX_BYTES);
            if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_NTT_CACHED, 0, &calls_kem_ntt) != 0) g_mismatches++;
            if (invoke_checked(fn_kem_ntt, ctx, io, NOBLE_MLKEM1024_OP_INTT_CACHED, 0, &calls_kem_ntt) != 0) g_mismatches++;
            if (memcmp(ctx, ctx_snap, NOBLE_MLKEM1024_NTT_CTX_BYTES) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                if (load_u16_le(io + i * 2) != orig[i]) { g_mismatches++; break; }
            }
        }
        if (!guarded_check_canaries(&reg_a, ctx, NOBLE_MLKEM1024_NTT_CTX_BYTES) ||
            !guarded_check_canaries(&reg_b, io, NOBLE_MLKEM1024_NTT_IO_BYTES)) {
            g_canary_violations++;
        }
    }

    /* ---------------------------------------------------------------------
     * Kernel 5: noble_mldsa87_ntt (NTT/INTT roundtrip, MultiplyNTT vs
     *           exact negacyclic convolution, MontReduce, BarrettReduce)
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_a, NOBLE_MLDSA87_NTT_CTX_BYTES, edge);
        uint8_t *io  = guarded_place(&reg_b, NOBLE_MLDSA87_NTT_IO_BYTES, 1 - edge);
        memset(ctx, 0, NOBLE_MLDSA87_NTT_CTX_BYTES);
        memset(io, 0, NOBLE_MLDSA87_NTT_IO_BYTES);

        if ((r % 25) == 0) {
            uint32_t f[256], g[256], exp_prod[256];
            for (int i = 0; i < 256; i++) {
                f[i] = (uint32_t)(rng_u64() % 8380417ULL);
                g[i] = (uint32_t)(rng_u64() % 8380417ULL);
                store_u32_le(io + i * 4, g[i]);
            }
            ref_negacyclic_mul_u32(f, g, exp_prod, 8380417ULL);
            if ((r % 50) == 0) {
                /* Self-contained op=1/2/3 path */
                if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_NTT, 0, &calls_dsa_ntt) != 0) g_mismatches++;
                memcpy(io + 1024, io, 1024);
                for (int i = 0; i < 256; i++) store_u32_le(io + i * 4, f[i]);
                if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_NTT, 0, &calls_dsa_ntt) != 0) g_mismatches++;
                if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_MULTIPLY_NTT, 0, &calls_dsa_ntt) != 0) g_mismatches++;
                memcpy(io, io + 2048, 1024);
                if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_INTT, 0, &calls_dsa_ntt) != 0) g_mismatches++;
            } else {
                /* Cached-zeta fast path: op=10 init -> op=11 NTT -> op=13 MultiplyNTT -> op=12 INTT (ctx read-only) */
                if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_INIT_ZETAS, 0, &calls_dsa_ntt) != 0) g_mismatches++;
                uint8_t ctx_snap[NOBLE_MLDSA87_NTT_CTX_BYTES];
                memcpy(ctx_snap, ctx, NOBLE_MLDSA87_NTT_CTX_BYTES);
                if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_NTT_CACHED, 0, &calls_dsa_ntt) != 0) g_mismatches++;
                memcpy(io + 1024, io, 1024);
                for (int i = 0; i < 256; i++) store_u32_le(io + i * 4, f[i]);
                if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_NTT_CACHED, 0, &calls_dsa_ntt) != 0) g_mismatches++;
                if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_MULTIPLY_NTT_CACHED, 0, &calls_dsa_ntt) != 0) g_mismatches++;
                memcpy(io, io + 2048, 1024);
                if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_INTT_CACHED, 0, &calls_dsa_ntt) != 0) g_mismatches++;
                if (memcmp(ctx, ctx_snap, NOBLE_MLDSA87_NTT_CTX_BYTES) != 0) g_mismatches++;
            }
            for (int i = 0; i < 256; i++) {
                if (load_u32_le(io + i * 4) != exp_prod[i]) { g_mismatches++; break; }
            }
        } else if ((r % 5) == 0) {
            uint64_t x_mont = rng_u64() % (8380417ULL * 0x100000000ULL);
            int64_t got_m = invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_MONT_REDUCE, (int64_t)x_mont, &calls_dsa_ntt);
            /* 2^{-32} mod 8380417 = 8265825 */
            int64_t exp_m = (int64_t)((((__uint128_t)(x_mont % 8380417ULL)) * 8265825ULL) % 8380417ULL);
            if (got_m != exp_m) g_mismatches++;

            uint64_t x_bar = rng_u64() & 0xffffffffULL;
            int64_t got_b = invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_BARRETT_REDUCE, (int64_t)x_bar, &calls_dsa_ntt);
            if (got_b != (int64_t)(x_bar % 8380417ULL)) g_mismatches++;
        } else if ((r % 2) == 0) {
            uint32_t orig[256];
            for (int i = 0; i < 256; i++) {
                orig[i] = (uint32_t)(rng_u64() % 8380417ULL);
                store_u32_le(io + i * 4, orig[i]);
            }
            if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_NTT, 0, &calls_dsa_ntt) != 0) g_mismatches++;
            if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_INTT, 0, &calls_dsa_ntt) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                if (load_u32_le(io + i * 4) != orig[i]) { g_mismatches++; break; }
            }
        } else {
            /* Cached-zeta op=10 -> op=11 -> op=12 roundtrip + ctx invariance */
            uint32_t orig[256];
            for (int i = 0; i < 256; i++) {
                orig[i] = (uint32_t)(rng_u64() % 8380417ULL);
                store_u32_le(io + i * 4, orig[i]);
            }
            if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_INIT_ZETAS, 0, &calls_dsa_ntt) != 0) g_mismatches++;
            uint8_t ctx_snap[NOBLE_MLDSA87_NTT_CTX_BYTES];
            memcpy(ctx_snap, ctx, NOBLE_MLDSA87_NTT_CTX_BYTES);
            if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_NTT_CACHED, 0, &calls_dsa_ntt) != 0) g_mismatches++;
            if (invoke_checked(fn_dsa_ntt, ctx, io, NOBLE_MLDSA87_OP_INTT_CACHED, 0, &calls_dsa_ntt) != 0) g_mismatches++;
            if (memcmp(ctx, ctx_snap, NOBLE_MLDSA87_NTT_CTX_BYTES) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                if (load_u32_le(io + i * 4) != orig[i]) { g_mismatches++; break; }
            }
        }
        if (!guarded_check_canaries(&reg_a, ctx, NOBLE_MLDSA87_NTT_CTX_BYTES) ||
            !guarded_check_canaries(&reg_b, io, NOBLE_MLDSA87_NTT_IO_BYTES)) {
            g_canary_violations++;
        }
    }

    /* ---------------------------------------------------------------------
     * Kernel 6: noble_keccak_f1600 (PERMUTE, SHA3-384, SHA3-512, SHAKE256)
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_a, NOBLE_KECCAK_F1600_CTX_BYTES, edge);
        uint8_t *io  = guarded_place(&reg_b, NOBLE_KECCAK_F1600_IO_BYTES, 1 - edge);
        memset(ctx, 0, NOBLE_KECCAK_F1600_CTX_BYTES);
        memset(io, 0, NOBLE_KECCAK_F1600_IO_BYTES);

        uint64_t mode = r % 4;
        if (mode == 0) {
            rng_fill(io, 200);
            uint64_t st[25];
            memcpy(st, io, 200);
            ref_keccak_f1600(st);
            int64_t rc = invoke_checked(fn_keccak, ctx, io, NOBLE_KECCAK_OP_PERMUTE, 200, &calls_keccak);
            if (rc != 200 || memcmp(io + 1024, st, 200) != 0) g_mismatches++;
        } else if (mode == 1) {
            size_t len = (size_t)(rng_u64() % 300);
            rng_fill(io, len);
            uint8_t exp[48];
            ref_keccak_sponge(io, len, 104, 0x06, exp, 48);
            int64_t rc = invoke_checked(fn_keccak, ctx, io, NOBLE_KECCAK_OP_SHA3_384, (int64_t)len, &calls_keccak);
            if (rc != 48 || memcmp(io + 1024, exp, 48) != 0) g_mismatches++;
        } else if (mode == 2) {
            size_t len = (size_t)(rng_u64() % 300);
            rng_fill(io, len);
            uint8_t exp[64];
            ref_keccak_sponge(io, len, 72, 0x06, exp, 64);
            int64_t rc = invoke_checked(fn_keccak, ctx, io, NOBLE_KECCAK_OP_SHA3_512, (int64_t)len, &calls_keccak);
            if (rc != 64 || memcmp(io + 1024, exp, 64) != 0) g_mismatches++;
        } else {
            size_t len = (size_t)(rng_u64() % 300);
            size_t out_len = 1 + (size_t)(rng_u64() % 256);
            rng_fill(io, len);
            store_u64_le(ctx + 864, (uint64_t)out_len);
            uint8_t exp[256];
            ref_keccak_sponge(io, len, 136, 0x1f, exp, out_len);
            int64_t rc = invoke_checked(fn_keccak, ctx, io, NOBLE_KECCAK_OP_SHAKE256, (int64_t)len, &calls_keccak);
            if (rc != (int64_t)out_len || memcmp(io + 1024, exp, out_len) != 0) g_mismatches++;
        }
        if (!guarded_check_canaries(&reg_a, ctx, NOBLE_KECCAK_F1600_CTX_BYTES) ||
            !guarded_check_canaries(&reg_b, io, NOBLE_KECCAK_F1600_IO_BYTES)) {
            g_canary_violations++;
        }
    }

    /* ---------------------------------------------------------------------
     * Kernel 7: noble_mlkem1024_fo_select_verify (match, 1-bit/random ct_eq,
     *           and aliasing out == keys + 8 safety)
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *keys = guarded_place(&reg_a, NOBLE_MLKEM1024_FO_KEYS_BYTES, edge);
        uint8_t *out  = guarded_place(&reg_b, NOBLE_MLKEM1024_FO_OUT_BYTES, 1 - edge);
        rng_fill(keys, 64);
        rng_fill(out, 64);
        uint8_t saved_tail[32];
        memcpy(saved_tail, out + 32, 32);

        int64_t ct_eq;
        if ((r % 3) == 0) {
            ct_eq = 0; /* valid ciphertext -> K' */
        } else if ((r % 3) == 1) {
            ct_eq = (int64_t)(1ULL << (r % 64)); /* exact 1-bit ciphertext diff -> K_bar */
        } else {
            uint64_t v = rng_u64();
            if (v == 0) v = 1;
            ct_eq = (int64_t)v;
        }

        int64_t rc = invoke_checked(fn_kem_fo, keys, out, ct_eq, 0, &calls_kem_fo);
        if (!guarded_check_canaries(&reg_a, keys, NOBLE_MLKEM1024_FO_KEYS_BYTES) ||
            !guarded_check_canaries(&reg_b, out, NOBLE_MLKEM1024_FO_OUT_BYTES)) {
            g_canary_violations++;
        }
        if (ct_eq == 0) {
            if (rc != 1 || memcmp(out, keys, 32) != 0 || memcmp(out + 32, saved_tail, 32) != 0) {
                g_mismatches++;
            }
        } else {
            if (rc != 0 || memcmp(out, keys + 32, 32) != 0 || memcmp(out + 32, saved_tail, 32) != 0) {
                g_mismatches++;
            } else {
                neg_controls_passed++;
            }
        }
    }
    /* Aliasing safety check: out = keys + 8 inside 128 B guarded buffer */
    {
        uint8_t *keys = guarded_place(&reg_a, NOBLE_MLKEM1024_FO_KEYS_BYTES, 1);
        rng_fill(keys, 64);
        uint8_t k_bar[32];
        memcpy(k_bar, keys + 32, 32);
        int64_t rc = invoke_checked(fn_kem_fo, keys, keys + 8, 1, 0, &calls_kem_fo);
        if (rc != 0 || memcmp(keys + 8, k_bar, 32) != 0) g_mismatches++;
        if (!guarded_check_canaries(&reg_a, keys, NOBLE_MLKEM1024_FO_KEYS_BYTES)) g_canary_violations++;
    }

    /* ---------------------------------------------------------------------
     * Kernel 8: noble_mldsa87_verify_gate (valid accept, z_norm/hint bounds,
     *           and exhaustive 1-bit challenge tamper across all 512 bits)
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctilde = guarded_place(&reg_a, NOBLE_MLDSA87_VERIFY_GATE_CTILDE_BYTES, edge);
        uint8_t *out    = guarded_place(&reg_b, NOBLE_MLDSA87_VERIFY_GATE_OUT_BYTES, 1 - edge);
        rng_fill(ctilde, 64);
        memcpy(ctilde + 64, ctilde, 64);
        rng_fill(out, 64);

        uint64_t z_norm;
        uint64_t hint_cnt;
        int expect_ok = 0;

        if (r < 512) {
            /* Exhaustive 1-bit challenge tamper across EVERY bit 0..511 of c_tilde' */
            z_norm = rng_u64() % NOBLE_MLDSA87_Z_NORM_BOUND;
            hint_cnt = rng_u64() % (NOBLE_MLDSA87_HINT_WEIGHT_MAX + 1);
            ctilde[64 + (r / 8)] ^= (uint8_t)(1u << (r % 8));
            expect_ok = 0;
        } else if ((r % 4) == 0) {
            /* Valid signature (including exact upper bounds 524167 and 75) */
            z_norm = (r == 512) ? (NOBLE_MLDSA87_Z_NORM_BOUND - 1) : (rng_u64() % NOBLE_MLDSA87_Z_NORM_BOUND);
            hint_cnt = (r == 512) ? NOBLE_MLDSA87_HINT_WEIGHT_MAX : (rng_u64() % (NOBLE_MLDSA87_HINT_WEIGHT_MAX + 1));
            expect_ok = 1;
        } else if ((r % 4) == 1) {
            /* Norm violation: z_norm >= 524168 (including exact boundary 524168 and UINT64_MAX) */
            z_norm = (r == 513) ? NOBLE_MLDSA87_Z_NORM_BOUND :
                     ((r == 517) ? UINT64_MAX : (NOBLE_MLDSA87_Z_NORM_BOUND + (rng_u64() % 1000000ULL)));
            hint_cnt = rng_u64() % (NOBLE_MLDSA87_HINT_WEIGHT_MAX + 1);
            expect_ok = 0;
        } else if ((r % 4) == 2) {
            /* Hint-weight violation: hint_cnt > 75 (including exact boundary 76 and UINT64_MAX) */
            z_norm = rng_u64() % NOBLE_MLDSA87_Z_NORM_BOUND;
            hint_cnt = (r == 514) ? (NOBLE_MLDSA87_HINT_WEIGHT_MAX + 1) :
                       ((r == 518) ? UINT64_MAX : (NOBLE_MLDSA87_HINT_WEIGHT_MAX + 1 + (rng_u64() % 1000ULL)));
            expect_ok = 0;
        } else {
            /* Random valid case */
            z_norm = rng_u64() % NOBLE_MLDSA87_Z_NORM_BOUND;
            hint_cnt = rng_u64() % (NOBLE_MLDSA87_HINT_WEIGHT_MAX + 1);
            expect_ok = 1;
        }

        int64_t rc = invoke_checked(fn_dsa_gate, ctilde, out, (int64_t)z_norm, (int64_t)hint_cnt, &calls_dsa_gate);
        if (!guarded_check_canaries(&reg_a, ctilde, NOBLE_MLDSA87_VERIFY_GATE_CTILDE_BYTES) ||
            !guarded_check_canaries(&reg_b, out, NOBLE_MLDSA87_VERIFY_GATE_OUT_BYTES)) {
            g_canary_violations++;
        }
        uint64_t flag = load_u64_le(out);
        if (expect_ok) {
            if (rc != NOBLE_CRYPTO_OK || flag != 1ULL) g_mismatches++;
        } else {
            if (rc != NOBLE_CRYPTO_ERR_DSA_REJECT || flag != 0ULL) g_mismatches++;
            else neg_controls_passed++;
        }
    }

    /* ---------------------------------------------------------------------
     * Kernel 9: noble_sha3_sponge_absorb_pad (FIPS 202 SHA3-256 / SHAKE256
     *           rate-absorb XOR + domain-separation pad10*1, capacity
     *           invariance [136..200), single-byte 135 boundary 0x86/0x9F,
     *           multi-block Keccak composition, and fail-closed -22 controls)
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *state = guarded_place(&reg_a, NOBLE_SHA3_SPONGE_STATE_BYTES, edge);
        uint8_t *blk   = guarded_place(&reg_b, NOBLE_SHA3_SPONGE_BLK_BYTES, 1 - edge);
        rng_fill(state, NOBLE_SHA3_SPONGE_STATE_BYTES);
        rng_fill(blk, NOBLE_SHA3_SPONGE_BLK_BYTES);
        uint8_t saved_state[NOBLE_SHA3_SPONGE_STATE_BYTES];
        uint8_t saved_blk[NOBLE_SHA3_SPONGE_BLK_BYTES];
        memcpy(saved_state, state, NOBLE_SHA3_SPONGE_STATE_BYTES);
        memcpy(saved_blk, blk, NOBLE_SHA3_SPONGE_BLK_BYTES);

        if ((r % 5) == 4) {
            /* Fail-closed negative controls: invalid mode or unsigned pad_pos > 136 */
            int64_t bad_mode = (r % 10 == 4) ? ((r % 20 == 4) ? 2 : -1) : (int64_t)(r & 1);
            int64_t bad_pos  = (r % 10 == 4) ? (int64_t)(rng_u64() % 137) : ((r % 20 == 9) ? 137 : -1);
            int64_t rc = invoke_checked(fn_sha3_pad, state, blk, bad_mode, bad_pos, &calls_sha3_pad);
            if (rc != NOBLE_CRYPTO_ERR_INVALID_ARG ||
                memcmp(state, saved_state, NOBLE_SHA3_SPONGE_STATE_BYTES) != 0 ||
                memcmp(blk, saved_blk, NOBLE_SHA3_SPONGE_BLK_BYTES) != 0) {
                g_mismatches++;
            } else {
                neg_controls_passed++;
            }
        } else {
            int64_t mode = (int64_t)(r & 1); /* 0 = SHA3-256 (0x06), 1 = SHAKE256 (0x1F) */
            int64_t pad_pos;
            if ((r % 16) == 0) pad_pos = 0;
            else if ((r % 16) == 1) pad_pos = 135; /* single-byte pad boundary: 0x86 vs 0x9F */
            else if ((r % 16) == 2) pad_pos = 136; /* full rate block: no pad10*1 */
            else pad_pos = (int64_t)(rng_u64() % 137);

            uint8_t exp_state[NOBLE_SHA3_SPONGE_STATE_BYTES];
            memcpy(exp_state, saved_state, NOBLE_SHA3_SPONGE_STATE_BYTES);
            for (size_t i = 0; i < 136; i++) exp_state[i] ^= saved_blk[i];
            if (pad_pos < 136) {
                exp_state[pad_pos] ^= (mode == 0) ? 0x06u : 0x1Fu;
                exp_state[135] ^= 0x80u;
            }

            int64_t rc = invoke_checked(fn_sha3_pad, state, blk, mode, pad_pos, &calls_sha3_pad);
            if (rc != NOBLE_SHA3_SPONGE_RATE_BYTES ||
                memcmp(state, exp_state, NOBLE_SHA3_SPONGE_STATE_BYTES) != 0 ||
                memcmp(state + 136, saved_state + 136, 64) != 0 ||
                memcmp(blk, saved_blk, NOBLE_SHA3_SPONGE_BLK_BYTES) != 0) {
                g_mismatches++;
            }
        }
        if (!guarded_check_canaries(&reg_a, state, NOBLE_SHA3_SPONGE_STATE_BYTES) ||
            !guarded_check_canaries(&reg_b, blk, NOBLE_SHA3_SPONGE_BLK_BYTES)) {
            g_canary_violations++;
        }

        /* Every 10th round: full multi-block SHA3-256 / SHAKE256 composition with noble_keccak_f1600 */
        if ((r % 10) == 0) {
            int64_t mode = (int64_t)((r / 10) & 1);
            size_t msg_len = (r == 0) ? 0 : ((r == 10) ? 135 : ((r == 20) ? 136 : (size_t)(rng_u64() % 300)));
            uint8_t msg[300];
            rng_fill(msg, msg_len);

            uint8_t st_buf[200];
            memset(st_buf, 0, sizeof(st_buf));
            size_t pos = 0;
            while (msg_len - pos >= 136) {
                uint8_t *s_ptr = guarded_place(&reg_a, NOBLE_SHA3_SPONGE_STATE_BYTES, 0);
                uint8_t *b_ptr = guarded_place(&reg_b, NOBLE_SHA3_SPONGE_BLK_BYTES, 1);
                memcpy(s_ptr, st_buf, 200);
                memcpy(b_ptr, msg + pos, 136);
                if (invoke_checked(fn_sha3_pad, s_ptr, b_ptr, mode, 136, &calls_sha3_pad) != 136) g_mismatches++;
                memcpy(st_buf, s_ptr, 200);
                uint8_t *kctx = guarded_place(&reg_a, NOBLE_KECCAK_F1600_CTX_BYTES, 1);
                uint8_t *kio  = guarded_place(&reg_b, NOBLE_KECCAK_F1600_IO_BYTES, 0);
                memset(kctx, 0, NOBLE_KECCAK_F1600_CTX_BYTES);
                memset(kio, 0, NOBLE_KECCAK_F1600_IO_BYTES);
                memcpy(kio, st_buf, 200);
                if (invoke_checked(fn_keccak, kctx, kio, NOBLE_KECCAK_OP_PERMUTE, 200, &calls_keccak) != 200) g_mismatches++;
                memcpy(st_buf, kio + 1024, 200);
                pos += 136;
            }
            size_t rem = msg_len - pos;
            uint8_t *s_ptr = guarded_place(&reg_a, NOBLE_SHA3_SPONGE_STATE_BYTES, 1);
            uint8_t *b_ptr = guarded_place(&reg_b, NOBLE_SHA3_SPONGE_BLK_BYTES, 0);
            memcpy(s_ptr, st_buf, 200);
            memset(b_ptr, 0, 136);
            if (rem > 0) memcpy(b_ptr, msg + pos, rem);
            if (invoke_checked(fn_sha3_pad, s_ptr, b_ptr, mode, (int64_t)rem, &calls_sha3_pad) != 136) g_mismatches++;
            memcpy(st_buf, s_ptr, 200);
            uint8_t *kctx = guarded_place(&reg_a, NOBLE_KECCAK_F1600_CTX_BYTES, 0);
            uint8_t *kio  = guarded_place(&reg_b, NOBLE_KECCAK_F1600_IO_BYTES, 1);
            memset(kctx, 0, NOBLE_KECCAK_F1600_CTX_BYTES);
            memset(kio, 0, NOBLE_KECCAK_F1600_IO_BYTES);
            memcpy(kio, st_buf, 200);
            if (invoke_checked(fn_keccak, kctx, kio, NOBLE_KECCAK_OP_PERMUTE, 200, &calls_keccak) != 200) g_mismatches++;
            uint8_t exp_digest[32];
            ref_keccak_sponge(msg, msg_len, 136, (mode == 0) ? 0x06u : 0x1Fu, exp_digest, 32);
            if (memcmp(kio + 1024, exp_digest, 32) != 0) g_mismatches++;
        }
    }

    /* ---------------------------------------------------------------------
     * Kernel 10: noble_blake3_compress (op=1 64 B full, op=2 32 B CV,
     *            fail-closed -44 invalid op, zero mutation on ctx / io[0..64))
     * --------------------------------------------------------------------- */
    for (uint64_t r = 0; r < rounds; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_a, NOBLE_BLAKE3_COMPRESS_CTX_BYTES, edge);
        uint8_t *io  = guarded_place(&reg_b, NOBLE_BLAKE3_COMPRESS_IO_BYTES, 1 - edge);
        rng_fill(ctx, NOBLE_BLAKE3_COMPRESS_CTX_BYTES);
        rng_fill(io, NOBLE_BLAKE3_COMPRESS_IO_BYTES);
        uint8_t saved_ctx[NOBLE_BLAKE3_COMPRESS_CTX_BYTES];
        uint8_t saved_io[NOBLE_BLAKE3_COMPRESS_IO_BYTES];
        memcpy(saved_ctx, ctx, sizeof(saved_ctx));
        memcpy(saved_io, io, sizeof(saved_io));

        uint8_t exp_out[64];
        ref_blake3_compress(ctx, io, exp_out);

        if ((r % 10) == 0) {
            int64_t bad_op = (r % 30 == 0) ? 0 : ((r % 30 == 10) ? 3 : -1);
            int64_t rc = invoke_checked(fn_blake3, ctx, io, bad_op, 0, &calls_blake3);
            if (rc != NOBLE_CRYPTO_ERR_UNKNOWN_OP ||
                memcmp(ctx, saved_ctx, sizeof(saved_ctx)) != 0 ||
                memcmp(io, saved_io, sizeof(saved_io)) != 0) {
                g_mismatches++;
            } else {
                neg_controls_passed++;
            }
        } else if ((r & 1) == 0) {
            int64_t rc = invoke_checked(fn_blake3, ctx, io, NOBLE_BLAKE3_OP_COMPRESS_FULL, 0, &calls_blake3);
            if (rc != 64 ||
                memcmp(ctx, saved_ctx, sizeof(saved_ctx)) != 0 ||
                memcmp(io, saved_io, 64) != 0 ||
                memcmp(io + 64, exp_out, 64) != 0) {
                g_mismatches++;
            }
        } else {
            int64_t rc = invoke_checked(fn_blake3, ctx, io, NOBLE_BLAKE3_OP_COMPRESS_CV, 0, &calls_blake3);
            if (rc != 32 ||
                memcmp(ctx, saved_ctx, sizeof(saved_ctx)) != 0 ||
                memcmp(io, saved_io, 64) != 0 ||
                memcmp(io + 64, exp_out, 32) != 0 ||
                memcmp(io + 96, saved_io + 96, 32) != 0) {
                g_mismatches++;
            }
        }
        if (!guarded_check_canaries(&reg_a, ctx, NOBLE_BLAKE3_COMPRESS_CTX_BYTES) ||
            !guarded_check_canaries(&reg_b, io, NOBLE_BLAKE3_COMPRESS_IO_BYTES)) {
            g_canary_violations++;
        }
    }

    guarded_free(&reg_a);
    guarded_free(&reg_b);
    dlclose(handle);

    int evex_ok = (evex_res.mismatches == 0 && evex_res.canary_violations == 0 &&
                   (!evex_res.supported ||
                    (evex_res.checks >= 1000 && evex_res.guard_fault_neg_controls_passed == 2)));
    int passed = (g_total_calls >= 9500 && g_mismatches == 0 && g_sigsegv_count == 0 &&
                  g_callee_clobbers == 0 && g_canary_violations == 0 && neg_controls_passed > 0 &&
                  evex_ok);

    printf(
        "{\n"
        "  \"schema\": \"noble-zen5-prot-none-fuzz-receipt/v1\",\n"
        "  \"passed\": %s,\n"
        "  \"total_live_calls\": %" PRIu64 ",\n"
        "  \"mismatches\": %" PRIu64 ",\n"
        "  \"sigsegv\": %d,\n"
        "  \"callee_saved_clobbers\": %" PRIu64 ",\n"
        "  \"canary_violations\": %" PRIu64 ",\n"
        "  \"negative_controls_passed\": %" PRIu64 ",\n"
        "  \"stack_poison_pattern\": \"0xA5A5A5A5DEADBEEF\",\n"
        "  \"stack_poison_bytes\": 8192,\n"
        "  \"guard_page_prot\": \"PROT_NONE\",\n"
        "  \"guard_page_boundary_modes\": [\"lower_edge\", \"upper_edge\"],\n"
        "  \"callee_saved_checked\": [\"rbx\", \"rbp\", \"r12\", \"r13\", \"r14\", \"r15\"],\n"
        "  \"cpu_microcode_audit\": {\n"
        "    \"vendor\": \"%s\",\n"
        "    \"family\": %" PRIu32 ",\n"
        "    \"model\": %" PRIu32 ",\n"
        "    \"stepping\": %" PRIu32 ",\n"
        "    \"is_amd_zen5\": %s,\n"
        "    \"has_pku\": %s,\n"
        "    \"has_ospke\": %s,\n"
        "    \"cpuid_80000021_eax_bit4_invlpgb_fix\": %s,\n"
        "    \"microcode_status\": \"%s\",\n"
        "    \"microcode\": \"%s\",\n"
        "    \"residual_assumption\": \"PhysicalCpuSilicon\"\n"
        "  },\n"
        "  \"avx512vl_masked_evex_prot_none\": {\n"
        "    \"supported\": %s,\n"
        "    \"skipped_reason\": \"%s\",\n"
        "    \"checks\": %" PRIu64 ",\n"
        "    \"mismatches\": %" PRIu64 ",\n"
        "    \"canary_violations\": %" PRIu64 ",\n"
        "    \"guard_fault_neg_controls_passed\": %" PRIu64 "\n"
        "  },\n"
        "  \"per_kernel_calls\": {\n"
        "    \"noble_rfc8439_ct_verify\": %" PRIu64 ",\n"
        "    \"noble_chacha20_block\": %" PRIu64 ",\n"
        "    \"noble_poly1305_mac\": %" PRIu64 ",\n"
        "    \"noble_mlkem1024_ntt\": %" PRIu64 ",\n"
        "    \"noble_mldsa87_ntt\": %" PRIu64 ",\n"
        "    \"noble_keccak_f1600\": %" PRIu64 ",\n"
        "    \"noble_mlkem1024_fo_select_verify\": %" PRIu64 ",\n"
        "    \"noble_mldsa87_verify_gate\": %" PRIu64 ",\n"
        "    \"noble_sha3_sponge_absorb_pad\": %" PRIu64 ",\n"
        "    \"noble_blake3_compress\": %" PRIu64 "\n"
        "  }\n"
        "}\n",
        passed ? "true" : "false",
        g_total_calls,
        g_mismatches,
        (int)g_sigsegv_count,
        g_callee_clobbers,
        g_canary_violations,
        neg_controls_passed,
        cpu_audit.vendor,
        cpu_audit.family,
        cpu_audit.model,
        cpu_audit.stepping,
        cpu_audit.is_amd_zen5 ? "true" : "false",
        cpu_audit.has_pku ? "true" : "false",
        cpu_audit.has_ospke ? "true" : "false",
        cpu_audit.cpuid_80000021_eax_bit4_invlpgb_fix ? "true" : "false",
        cpu_audit.microcode_status,
        cpu_audit.microcode_raw,
        evex_res.supported ? "true" : "false",
        evex_res.skipped_reason,
        evex_res.checks,
        evex_res.mismatches,
        evex_res.canary_violations,
        evex_res.guard_fault_neg_controls_passed,
        calls_ct,
        calls_chacha,
        calls_poly,
        calls_kem_ntt,
        calls_dsa_ntt,
        calls_keccak,
        calls_kem_fo,
        calls_dsa_gate,
        calls_sha3_pad,
        calls_blake3
    );

    return passed ? 0 : 1;
}
