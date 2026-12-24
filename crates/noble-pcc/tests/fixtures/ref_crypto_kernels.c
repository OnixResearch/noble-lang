/*
 * ref_crypto_kernels.c — Apples-to-apples C99 Reference Implementations for
 * Benchmarking libnoble_crypto.so on AMD Zen 5.
 *
 * Compiled twice into separate shared objects:
 *   1. libref_crypto_o2.so        (clang -std=c99 -O2 -fPIC -shared -Wall -Wextra -Werror)
 *   2. libref_crypto_o3_native.so (NIX_ENFORCE_NO_NATIVE=0 clang -std=c99 -O3 -march=native -fPIC -shared -Wall -Wextra -Werror)
 *
 * Every function implements the exact same 4-arg System V AMD64 ABI as its
 * Lean-proved counterpart in libnoble_crypto.so (tools/noble-crypto-so/include/noble_crypto.h)
 * and is checked for bit-for-bit output equivalence before timing.
 */

#include "ref_crypto_kernels.h"
#include "../noble-crypto-so/include/noble_crypto.h"

#include <stddef.h>
#include <string.h>

static inline uint16_t load_u16_le(const uint8_t *p) {
    uint16_t v;
    memcpy(&v, p, 2);
    return v;
}

static inline void store_u16_le(uint8_t *p, uint16_t v) {
    memcpy(p, &v, 2);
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

/* -------------------------------------------------------------------------
 * 1. RFC 8439 Constant-Time 128-bit Tag Verify & Plaintext Wipe
 * ------------------------------------------------------------------------- */
int64_t ref_rfc8439_ct_verify(uint8_t *restrict tags, uint8_t *restrict out, int64_t op, int64_t arg) {
    (void)op;
    (void)arg;
    uint64_t a0 = load_u64_le(tags + 0);
    uint64_t a1 = load_u64_le(tags + 8);
    uint64_t b0 = load_u64_le(tags + 16);
    uint64_t b1 = load_u64_le(tags + 24);
    uint64_t diff = (a0 ^ b0) | (a1 ^ b1);
    /* Branchless mask: all-1s if diff == 0, all-0s if diff != 0 */
    uint64_t nz = (diff | (0ULL - diff)) >> 63;
    uint64_t keep_mask = nz - 1ULL;
    uint64_t p0 = load_u64_le(out + 0) & keep_mask;
    uint64_t p1 = load_u64_le(out + 8) & keep_mask;
    store_u64_le(out + 0, p0);
    store_u64_le(out + 8, p1);
    return nz ? NOBLE_CRYPTO_ERR_TAG_MISMATCH : NOBLE_CRYPTO_OK;
}

/* -------------------------------------------------------------------------
 * 2. RFC 8439 ChaCha20 Block (§2.3.2) & Keystream XOR (§2.4.2)
 * ------------------------------------------------------------------------- */
static inline uint32_t rotl32(uint32_t v, int c) {
    return (v << c) | (v >> (32 - c));
}

static inline void chacha_qr(uint32_t *s, int a, int b, int c, int d) {
    s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 16);
    s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 12);
    s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 8);
    s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 7);
}

static void chacha20_core(const uint8_t key[32], const uint8_t nonce[12], uint32_t ctr, uint8_t out[64]) {
    uint32_t init[16];
    init[0] = 0x61707865u;
    init[1] = 0x3320646eu;
    init[2] = 0x79622d32u;
    init[3] = 0x6b206574u;
    for (int i = 0; i < 8; i++) {
        init[4 + i] = load_u32_le(key + (size_t)i * 4u);
    }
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
        store_u32_le(out + (size_t)i * 4u, w[i] + init[i]);
    }
}

int64_t ref_chacha20_block(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t len) {
    uint32_t ctr = load_u32_le(ctx + 44);
    if (op == NOBLE_CHACHA20_OP_BLOCK) {
        chacha20_core(ctx, ctx + 32, ctr, io);
        return 64;
    }
    if (op == NOBLE_CHACHA20_OP_XOR) {
        if (len < 0 || len > 1024) {
            return NOBLE_CRYPTO_ERR_BAD_LEN;
        }
        uint8_t ks[64];
        size_t pos = 0;
        size_t total = (size_t)len;
        uint32_t c = ctr;
        while (pos < total) {
            chacha20_core(ctx, ctx + 32, c++, ks);
            size_t take = (total - pos < 64u) ? (total - pos) : 64u;
            for (size_t i = 0; i < take; i++) {
                io[1024u + pos + i] = io[pos + i] ^ ks[i];
            }
            pos += take;
        }
        return len;
    }
    return NOBLE_CRYPTO_ERR_UNKNOWN_OP;
}

/* -------------------------------------------------------------------------
 * 3. RFC 8439 Poly1305 130-bit MAC & Constant-Time Verify (5 x 26-bit limbs)
 * ------------------------------------------------------------------------- */
static void poly1305_compute(const uint8_t key[32], const uint8_t *msg, size_t len, uint8_t tag[16]) {
    uint8_t rk[16];
    memcpy(rk, key, 16);
    rk[3] &= 15u; rk[7] &= 15u; rk[11] &= 15u; rk[15] &= 15u;
    rk[4] &= 252u; rk[8] &= 252u; rk[12] &= 252u;

    uint64_t r0 = (load_u32_le(rk + 0)) & 0x3ffffffULL;
    uint64_t r1 = (load_u32_le(rk + 3) >> 2) & 0x3ffff03ULL;
    uint64_t r2 = (load_u32_le(rk + 6) >> 4) & 0x3ffc0ffULL;
    uint64_t r3 = (load_u32_le(rk + 9) >> 6) & 0x3f03fffULL;
    uint64_t r4 = (load_u32_le(rk + 12) >> 8) & 0x00fffffULL;

    uint64_t s1 = r1 * 5ULL, s2 = r2 * 5ULL, s3 = r3 * 5ULL, s4 = r4 * 5ULL;
    uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, h4 = 0;

    size_t pos = 0;
    while (pos < len) {
        uint8_t blk[17];
        memset(blk, 0, sizeof(blk));
        size_t take = (len - pos < 16u) ? (len - pos) : 16u;
        memcpy(blk, msg + pos, take);
        blk[take] = 1u;
        pos += take;

        h0 += (load_u32_le(blk + 0)) & 0x3ffffffULL;
        h1 += (load_u32_le(blk + 3) >> 2) & 0x3ffffffULL;
        h2 += (load_u32_le(blk + 6) >> 4) & 0x3ffffffULL;
        h3 += (load_u32_le(blk + 9) >> 6) & 0x3ffffffULL;
        h4 += (load_u32_le(blk + 12) >> 8) | ((uint64_t)blk[16] << 24);

        uint64_t d0 = h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1;
        uint64_t d1 = h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2;
        uint64_t d2 = h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3;
        uint64_t d3 = h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4;
        uint64_t d4 = h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0;

        uint64_t c;
        c = d0 >> 26; h0 = d0 & 0x3ffffffULL; d1 += c;
        c = d1 >> 26; h1 = d1 & 0x3ffffffULL; d2 += c;
        c = d2 >> 26; h2 = d2 & 0x3ffffffULL; d3 += c;
        c = d3 >> 26; h3 = d3 & 0x3ffffffULL; d4 += c;
        c = d4 >> 26; h4 = d4 & 0x3ffffffULL; h0 += c * 5ULL;
        c = h0 >> 26; h0 &= 0x3ffffffULL;     h1 += c;
    }

    uint64_t c;
    c = h1 >> 26; h1 &= 0x3ffffffULL; h2 += c;
    c = h2 >> 26; h2 &= 0x3ffffffULL; h3 += c;
    c = h3 >> 26; h3 &= 0x3ffffffULL; h4 += c;
    c = h4 >> 26; h4 &= 0x3ffffffULL; h0 += c * 5ULL;
    c = h0 >> 26; h0 &= 0x3ffffffULL; h1 += c;

    uint64_t g0 = h0 + 5ULL; c = g0 >> 26; g0 &= 0x3ffffffULL;
    uint64_t g1 = h1 + c;    c = g1 >> 26; g1 &= 0x3ffffffULL;
    uint64_t g2 = h2 + c;    c = g2 >> 26; g2 &= 0x3ffffffULL;
    uint64_t g3 = h3 + c;    c = g3 >> 26; g3 &= 0x3ffffffULL;
    uint64_t g4 = h4 + c - (1ULL << 26);

    uint64_t mask = (g4 >> 63) - 1ULL;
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
    t = f0 + load_u32_le(key + 16);              store_u32_le(tag + 0, (uint32_t)t);
    t = f1 + load_u32_le(key + 20) + (t >> 32);  store_u32_le(tag + 4, (uint32_t)t);
    t = f2 + load_u32_le(key + 24) + (t >> 32);  store_u32_le(tag + 8, (uint32_t)t);
    t = f3 + load_u32_le(key + 28) + (t >> 32);  store_u32_le(tag + 12, (uint32_t)t);
}

int64_t ref_poly1305_mac(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t len) {
    if (op != NOBLE_POLY1305_OP_MAC && op != NOBLE_POLY1305_OP_VERIFY) {
        return NOBLE_CRYPTO_ERR_UNKNOWN_OP;
    }
    if (len < 0 || len > 1024) {
        return NOBLE_CRYPTO_ERR_BAD_LEN;
    }
    uint8_t tag[16];
    poly1305_compute(ctx, io, (size_t)len, tag);
    if (op == NOBLE_POLY1305_OP_MAC) {
        memcpy(ctx + 32, tag, 16);
        return 16;
    }
    uint64_t d0 = load_u64_le(tag + 0) ^ load_u64_le(ctx + 32);
    uint64_t d1 = load_u64_le(tag + 8) ^ load_u64_le(ctx + 40);
    return ((d0 | d1) == 0ULL) ? NOBLE_CRYPTO_OK : NOBLE_CRYPTO_ERR_TAG_MISMATCH;
}

/* -------------------------------------------------------------------------
 * 4. NIST FIPS 203 ML-KEM-1024 Forward NTT (Algorithm 9, q = 3329, n = 256)
 *    Idiomatic C99 with precomputed bit-reversed zeta table:
 *      MLKEM_ZETAS[k] = 17^{BitRev7(k)} mod 3329
 * ------------------------------------------------------------------------- */
static const uint16_t MLKEM_ZETAS[128] = {
       1, 1729, 2580, 3289, 2642,  630, 1897,  848,
    1062, 1919,  193,  797, 2786, 3260,  569, 1746,
     296, 2447, 1339, 1476, 3046,   56, 2240, 1333,
    1426, 2094,  535, 2882, 2393, 2879, 1974,  821,
     289,  331, 3253, 1756, 1197, 2304, 2277, 2055,
     650, 1977, 2513,  632, 2865,   33, 1320, 1915,
    2319, 1435,  807,  452, 1438, 2868, 1534, 2402,
    2647, 2617, 1481,  648, 2474, 3110, 1227,  910,
      17, 2761,  583, 2649, 1637,  723, 2288, 1100,
    1409, 2662, 3281,  233,  756, 2156, 3015, 3050,
    1703, 1651, 2789, 1789, 1847,  952, 1461, 2687,
     939, 2308, 2437, 2388,  733, 2337,  268,  641,
    1584, 2298, 2037, 3220,  375, 2549, 2090, 1645,
    1063,  319, 2773,  757, 2099,  561, 2466, 2594,
    2804, 1092,  403, 1026, 1143, 2150, 2775,  886,
    1722, 1212, 1874, 1029, 2110, 2935,  885, 2154
};

static inline uint16_t mlkem_barrett_reduce(uint32_t x) {
    /* floor(2^32 / 3329) = 1290167, exact for x < 2^28 */
    uint32_t t = (uint32_t)(((uint64_t)x * 1290167ULL) >> 32);
    uint32_t r = x - t * 3329u;
    if (r >= 3329u) {
        r -= 3329u;
    }
    return (uint16_t)r;
}

int64_t ref_mlkem1024_ntt(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t arg) {
    (void)ctx;
    if (op == NOBLE_MLKEM1024_OP_NTT) {
        uint16_t f[256];
        for (size_t i = 0; i < 256u; i++) {
            f[i] = load_u16_le(io + i * 2u);
        }
        size_t zi = 1u;
        for (size_t len = 128u; len >= 2u; len >>= 1) {
            for (size_t start = 0; start < 256u; start += 2u * len) {
                uint32_t zeta = MLKEM_ZETAS[zi++];
                for (size_t j = start; j < start + len; j++) {
                    uint32_t t = mlkem_barrett_reduce(zeta * (uint32_t)f[j + len]);
                    uint32_t fj = f[j];
                    uint32_t d = fj + 3329u - t;
                    if (d >= 3329u) d -= 3329u;
                    uint32_t s = fj + t;
                    if (s >= 3329u) s -= 3329u;
                    f[j + len] = (uint16_t)d;
                    f[j] = (uint16_t)s;
                }
            }
        }
        for (size_t i = 0; i < 256u; i++) {
            store_u16_le(io + i * 2u, f[i]);
        }
        return NOBLE_CRYPTO_OK;
    }
    if (op == NOBLE_MLKEM1024_OP_BARRETT_REDUCE) {
        return (int64_t)mlkem_barrett_reduce((uint32_t)arg);
    }
    return NOBLE_CRYPTO_ERR_UNKNOWN_OP;
}

/* -------------------------------------------------------------------------
 * 5. NIST FIPS 204 ML-DSA-87 Forward NTT (Algorithm 41, q = 8380417, n = 256)
 *    Idiomatic C99 with precomputed Montgomery bit-reversed zeta table:
 *      MLDSA_ZETAS_MONT[k] = (1753^{BitRev8(k)} * 2^32) mod 8380417
 * ------------------------------------------------------------------------- */
static uint32_t g_mldsa_zetas_mont[256];
static int g_mldsa_zetas_ready = 0;

static inline uint32_t mldsa_mont_reduce(uint64_t a) {
    /* Unsigned Montgomery R = 2^32, (-q)^{-1} mod 2^32 = 4236238847 */
    uint64_t m = (a * 4236238847ULL) & 0xffffffffULL;
    uint64_t t = (a + m * 8380417ULL) >> 32;
    if (t >= 8380417ULL) {
        t -= 8380417ULL;
    }
    return (uint32_t)t;
}

static void mldsa_init_zetas_once(void) {
    if (g_mldsa_zetas_ready) {
        return;
    }
    uint32_t pow_r[256];
    uint64_t pw = 4193792ULL; /* 2^32 mod 8380417 */
    for (size_t m = 0; m < 256u; m++) {
        pow_r[m] = (uint32_t)pw;
        pw = mldsa_mont_reduce(pw * 2091667ULL); /* 1753 * 2^32 mod 8380417 */
    }
    for (size_t k = 0; k < 256u; k++) {
        size_t br = ((k & 1u) << 7) | ((k & 2u) << 5) | ((k & 4u) << 3) | ((k & 8u) << 1)
                  | ((k & 16u) >> 1) | ((k & 32u) >> 3) | ((k & 64u) >> 5) | ((k & 128u) >> 7);
        g_mldsa_zetas_mont[k] = pow_r[br];
    }
    g_mldsa_zetas_ready = 1;
}

int64_t ref_mldsa87_ntt(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t arg) {
    (void)ctx;
    if (op == NOBLE_MLDSA87_OP_NTT) {
        mldsa_init_zetas_once();
        uint32_t f[256];
        for (size_t i = 0; i < 256u; i++) {
            f[i] = load_u32_le(io + i * 4u);
        }
        size_t zi = 1u;
        for (size_t len = 128u; len >= 1u; len >>= 1) {
            for (size_t start = 0; start < 256u; start += 2u * len) {
                uint64_t zeta_m = g_mldsa_zetas_mont[zi++];
                for (size_t j = start; j < start + len; j++) {
                    uint32_t t = mldsa_mont_reduce(zeta_m * (uint64_t)f[j + len]);
                    uint32_t fj = f[j];
                    uint32_t d = fj + 8380417u - t;
                    if (d >= 8380417u) d -= 8380417u;
                    uint32_t s = fj + t;
                    if (s >= 8380417u) s -= 8380417u;
                    f[j + len] = d;
                    f[j] = s;
                }
            }
        }
        for (size_t i = 0; i < 256u; i++) {
            store_u32_le(io + i * 4u, f[i]);
        }
        return NOBLE_CRYPTO_OK;
    }
    if (op == NOBLE_MLDSA87_OP_MONT_REDUCE) {
        return (int64_t)mldsa_mont_reduce((uint64_t)arg);
    }
    return NOBLE_CRYPTO_ERR_UNKNOWN_OP;
}

/* -------------------------------------------------------------------------
 * 6. NIST FIPS 202 Keccak-f[1600] 24-Round Permutation
 * ------------------------------------------------------------------------- */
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

static void keccak_f1600_permute(uint64_t st[25]) {
    for (int r = 0; r < 24; r++) {
        uint64_t C[5], D[5];
        for (int x = 0; x < 5; x++) {
            C[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        for (int x = 0; x < 5; x++) {
            D[x] = C[(x + 4) % 5] ^ rotl64(C[(x + 1) % 5], 1);
            for (int y = 0; y < 25; y += 5) {
                st[y + x] ^= D[x];
            }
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

int64_t ref_keccak_f1600(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t len) {
    (void)ctx;
    (void)len;
    if (op == NOBLE_KECCAK_OP_PERMUTE) {
        uint64_t st[25];
        memcpy(st, io, 200);
        keccak_f1600_permute(st);
        memcpy(io + 1024, st, 200);
        return 200;
    }
    return NOBLE_CRYPTO_ERR_UNKNOWN_OP;
}

/* -------------------------------------------------------------------------
 * 7. NIST FIPS 202 SHA3-256 / SHAKE256 Sponge Rate-Absorb XOR & pad10*1
 * ------------------------------------------------------------------------- */
int64_t ref_sha3_sponge_absorb_pad(uint8_t *restrict state, uint8_t *restrict blk, int64_t mode, int64_t pad_pos) {
    if ((mode != NOBLE_SHA3_SPONGE_MODE_SHA3_256 && mode != NOBLE_SHA3_SPONGE_MODE_SHAKE256) ||
        (uint64_t)pad_pos > 136ULL) {
        return NOBLE_CRYPTO_ERR_INVALID_ARG;
    }
    for (size_t lane = 0; lane < 17u; lane++) {
        uint64_t s = load_u64_le(state + lane * 8u);
        uint64_t b = load_u64_le(blk + lane * 8u);
        store_u64_le(state + lane * 8u, s ^ b);
    }
    if (pad_pos < 136) {
        state[pad_pos] ^= (mode == NOBLE_SHA3_SPONGE_MODE_SHA3_256) ? 0x06u : 0x1Fu;
        state[135] ^= 0x80u;
    }
    return NOBLE_SHA3_SPONGE_RATE_BYTES;
}
