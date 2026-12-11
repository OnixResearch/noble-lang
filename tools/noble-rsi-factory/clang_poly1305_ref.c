/*
 * clang_poly1305_ref.c — Honest idiomatic C99 RFC 8439 Poly1305 (radix-2^26) compiled
 * with `NIX_ENFORCE_NO_NATIVE=0 clang -O3 -march=native` for AMD Zen 5 Pareto benchmarking
 * and differential verification inside `tools/noble-rsi-factory/` (strictly out-of-TCB).
 *
 * Exact System V AMD64 4-arg ABI parity with `noble_poly1305_mac`:
 *   int64_t clang_poly1305_mac_o3_native(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len)
 *   - op != 1 && op != 2       -> -44 (zero mutation)
 *   - len < 0 || len > 1024    -> -1  (zero mutation)
 *   - op == 1                  -> writes 16-byte tag to ctx[32..47], returns 16
 *   - op == 2                  -> CT compares tag against ctx[32..47], returns 0 or -33
 */

#include <stddef.h>
#include <stdint.h>
#include <string.h>

static inline uint32_t load_le32(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, 4);
    return v;
}

static inline void store_le32(uint8_t *p, uint32_t v) {
    memcpy(p, &v, 4);
}

static void poly1305_compute_tag(
    const uint8_t key[32],
    const uint8_t *msg,
    size_t len,
    uint8_t out[16]
) {
    /* Clamp r per RFC 8439 §2.5 and split into five 26-bit limbs. */
    uint32_t t0 = load_le32(key + 0);
    uint32_t t1 = load_le32(key + 4);
    uint32_t t2 = load_le32(key + 8);
    uint32_t t3 = load_le32(key + 12);

    uint32_t r0 =  t0                        & 0x03ffffffu;
    uint32_t r1 = ((t0 >> 26) | (t1 <<  6))  & 0x03ffff03u;
    uint32_t r2 = ((t1 >> 20) | (t2 << 12))  & 0x03ffc0ffu;
    uint32_t r3 = ((t2 >> 14) | (t3 << 18))  & 0x03f03fffu;
    uint32_t r4 = (t3 >> 8)                  & 0x000fffffu;

    uint32_t s1 = r1 * 5u;
    uint32_t s2 = r2 * 5u;
    uint32_t s3 = r3 * 5u;
    uint32_t s4 = r4 * 5u;

    uint32_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, h4 = 0;

    size_t off = 0;
    while (off < len) {
        uint8_t blk[16];
        size_t take = len - off;
        uint32_t hibit;
        if (take >= 16) {
            memcpy(blk, msg + off, 16);
            off += 16;
            hibit = 1u << 24;
        } else {
            memset(blk, 0, sizeof(blk));
            memcpy(blk, msg + off, take);
            blk[take] = 0x01u;
            off += take;
            hibit = 0u;
        }

        uint32_t b0 = load_le32(blk + 0);
        uint32_t b1 = load_le32(blk + 4);
        uint32_t b2 = load_le32(blk + 8);
        uint32_t b3 = load_le32(blk + 12);

        h0 +=  b0                        & 0x03ffffffu;
        h1 += ((b0 >> 26) | (b1 <<  6))  & 0x03ffffffu;
        h2 += ((b1 >> 20) | (b2 << 12))  & 0x03ffffffu;
        h3 += ((b2 >> 14) | (b3 << 18))  & 0x03ffffffu;
        h4 += (b3 >> 8) | hibit;

        uint64_t d0 = (uint64_t)h0 * r0 + (uint64_t)h1 * s4 + (uint64_t)h2 * s3 + (uint64_t)h3 * s2 + (uint64_t)h4 * s1;
        uint64_t d1 = (uint64_t)h0 * r1 + (uint64_t)h1 * r0 + (uint64_t)h2 * s4 + (uint64_t)h3 * s3 + (uint64_t)h4 * s2;
        uint64_t d2 = (uint64_t)h0 * r2 + (uint64_t)h1 * r1 + (uint64_t)h2 * r0 + (uint64_t)h3 * s4 + (uint64_t)h4 * s3;
        uint64_t d3 = (uint64_t)h0 * r3 + (uint64_t)h1 * r2 + (uint64_t)h2 * r1 + (uint64_t)h3 * r0 + (uint64_t)h4 * s4;
        uint64_t d4 = (uint64_t)h0 * r4 + (uint64_t)h1 * r3 + (uint64_t)h2 * r2 + (uint64_t)h3 * r1 + (uint64_t)h4 * r0;

        uint32_t c;
        c = (uint32_t)(d0 >> 26); h0 = (uint32_t)d0 & 0x03ffffffu; d1 += c;
        c = (uint32_t)(d1 >> 26); h1 = (uint32_t)d1 & 0x03ffffffu; d2 += c;
        c = (uint32_t)(d2 >> 26); h2 = (uint32_t)d2 & 0x03ffffffu; d3 += c;
        c = (uint32_t)(d3 >> 26); h3 = (uint32_t)d3 & 0x03ffffffu; d4 += c;
        c = (uint32_t)(d4 >> 26); h4 = (uint32_t)d4 & 0x03ffffffu; h0 += c * 5u;
        c = h0 >> 26;             h0 &= 0x03ffffffu;               h1 += c;
    }

    /* Full carry chain & conditional subtraction of p = 2^130 - 5. */
    uint32_t c;
    c = h1 >> 26; h1 &= 0x03ffffffu; h2 += c;
    c = h2 >> 26; h2 &= 0x03ffffffu; h3 += c;
    c = h3 >> 26; h3 &= 0x03ffffffu; h4 += c;
    c = h4 >> 26; h4 &= 0x03ffffffu; h0 += c * 5u;
    c = h0 >> 26; h0 &= 0x03ffffffu; h1 += c;

    uint32_t g0 = h0 + 5u; c = g0 >> 26; g0 &= 0x03ffffffu;
    uint32_t g1 = h1 + c;  c = g1 >> 26; g1 &= 0x03ffffffu;
    uint32_t g2 = h2 + c;  c = g2 >> 26; g2 &= 0x03ffffffu;
    uint32_t g3 = h3 + c;  c = g3 >> 26; g3 &= 0x03ffffffu;
    uint32_t g4 = h4 + c - (1u << 26);

    uint32_t mask = (g4 >> 31) - 1u;
    g0 &= mask; g1 &= mask; g2 &= mask; g3 &= mask; g4 &= mask;
    mask = ~mask;
    h0 = (h0 & mask) | g0;
    h1 = (h1 & mask) | g1;
    h2 = (h2 & mask) | g2;
    h3 = (h3 & mask) | g3;
    h4 = (h4 & mask) | g4;

    uint64_t f0 = ((uint64_t)h0 | ((uint64_t)h1 << 26)) & 0xffffffffULL;
    uint64_t f1 = (((uint64_t)h1 >> 6)  | ((uint64_t)h2 << 20)) & 0xffffffffULL;
    uint64_t f2 = (((uint64_t)h2 >> 12) | ((uint64_t)h3 << 14)) & 0xffffffffULL;
    uint64_t f3 = (((uint64_t)h3 >> 18) | ((uint64_t)h4 <<  8)) & 0xffffffffULL;

    f0 += (uint64_t)load_le32(key + 16);
    f1 += (uint64_t)load_le32(key + 20) + (f0 >> 32);
    f2 += (uint64_t)load_le32(key + 24) + (f1 >> 32);
    f3 += (uint64_t)load_le32(key + 28) + (f2 >> 32);

    store_le32(out + 0,  (uint32_t)f0);
    store_le32(out + 4,  (uint32_t)f1);
    store_le32(out + 8,  (uint32_t)f2);
    store_le32(out + 12, (uint32_t)f3);
}

__attribute__((noinline))
int64_t clang_poly1305_mac_o3_native(
    uint8_t *ctx,
    uint8_t *io,
    int64_t op,
    int64_t len
) {
    if (op != 1 && op != 2) {
        return -44;
    }
    if (len < 0 || len > 1024) {
        return -1;
    }
    uint8_t tag[16];
    poly1305_compute_tag(ctx, io, (size_t)len, tag);
    if (op == 1) {
        memcpy(ctx + 32, tag, 16);
        return 16;
    }
    uint8_t diff = 0;
    for (int i = 0; i < 16; i++) {
        diff |= (uint8_t)(tag[i] ^ ctx[32 + i]);
    }
    return diff == 0 ? 0 : -33;
}
