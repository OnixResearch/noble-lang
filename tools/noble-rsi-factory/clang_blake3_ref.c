/*
 * clang_blake3_ref.c — Reference C BLAKE3 7-round compression kernel compiled with
 * `NIX_ENFORCE_NO_NATIVE=0 clang -O3 -march=native` for honest Zen 5 Pareto benchmarking
 * inside `tools/noble-rsi-factory/` (strictly out-of-TCB).
 *
 * Exact System V AMD64 4-arg ABI parity with `noble_blake3_compress`:
 *   int64_t clang_blake3_compress_o3_native(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len)
 */

#include <stddef.h>
#include <stdint.h>
#include <string.h>

static inline uint32_t b3_rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static inline void b3_g(
    uint32_t s[16],
    size_t a,
    size_t b,
    size_t c,
    size_t d,
    uint32_t mx,
    uint32_t my
) {
    s[a] = s[a] + s[b] + mx;
    s[d] = b3_rotr32(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];
    s[b] = b3_rotr32(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my;
    s[d] = b3_rotr32(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];
    s[b] = b3_rotr32(s[b] ^ s[c], 7u);
}

static const uint8_t B3_MSG_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

__attribute__((noinline))
int64_t clang_blake3_compress_o3_native(
    uint8_t *ctx,
    uint8_t *io,
    int64_t op,
    int64_t len
) {
    (void)len;
    if (op != 1 && op != 2) {
        return -44;
    }
    uint32_t cv[8];
    uint32_t m[16];
    uint32_t s[16];
    uint32_t t0, t1, blen, flags;
    memcpy(cv, ctx, 32);
    memcpy(&t0, ctx + 32, 4);
    memcpy(&t1, ctx + 36, 4);
    memcpy(&blen, ctx + 40, 4);
    memcpy(&flags, ctx + 44, 4);
    memcpy(m, io, 64);

    for (int i = 0; i < 8; i++) {
        s[i] = cv[i];
    }
    s[8]  = 0x6A09E667u;
    s[9]  = 0xBB67AE85u;
    s[10] = 0x3C6EF372u;
    s[11] = 0xA54FF53Au;
    s[12] = t0;
    s[13] = t1;
    s[14] = blen;
    s[15] = flags;

    for (int r = 0; r < 7; r++) {
        b3_g(s, 0, 4,  8, 12, m[0],  m[1]);
        b3_g(s, 1, 5,  9, 13, m[2],  m[3]);
        b3_g(s, 2, 6, 10, 14, m[4],  m[5]);
        b3_g(s, 3, 7, 11, 15, m[6],  m[7]);
        b3_g(s, 0, 5, 10, 15, m[8],  m[9]);
        b3_g(s, 1, 6, 11, 12, m[10], m[11]);
        b3_g(s, 2, 7,  8, 13, m[12], m[13]);
        b3_g(s, 3, 4,  9, 14, m[14], m[15]);
        if (r < 6) {
            uint32_t p[16];
            for (int i = 0; i < 16; i++) {
                p[i] = m[B3_MSG_PERM[i]];
            }
            memcpy(m, p, 64);
        }
    }

    for (int i = 0; i < 8; i++) {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    }

    if (op == 1) {
        memcpy(io + 64, s, 64);
        return 64;
    }
    memcpy(io + 64, s, 32);
    return 32;
}
