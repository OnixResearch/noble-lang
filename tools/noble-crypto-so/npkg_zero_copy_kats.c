/*
 * npkg_zero_copy_kats.c — Live AMD Zen 5 14-Kernel KAT & Fail-Closed Tamper Suite
 * executing directly from libnoble_crypto.npkg via zero-copy mmap (noble_npkg.h).
 *
 * ZERO dlopen, ZERO libdl, ZERO ld-linux.so involvement.
 * Build:
 *   clang -std=c99 -O2 -Wall -Wextra -Werror -Itools/noble-pack/include \
 *         tools/noble-crypto-so/npkg_zero_copy_kats.c -o npkg_zero_copy_kats
 *
 * Usage:
 *   npkg_zero_copy_kats <libnoble_crypto.npkg> [--tamper-tmp-dir <DIR>]
 */

#include "noble_npkg.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t (*noble_kernel_fn_t)(uint8_t *a, uint8_t *b, int64_t c, int64_t d);

static bool hex_to_bytes(const char *hex, uint8_t *out, size_t out_len) {
    if (strlen(hex) != out_len * 2) return false;
    for (size_t i = 0; i < out_len; ++i) {
        unsigned hi, lo;
        char c0 = hex[i * 2];
        char c1 = hex[i * 2 + 1];
        if (c0 >= '0' && c0 <= '9') hi = (unsigned)(c0 - '0');
        else if (c0 >= 'a' && c0 <= 'f') hi = (unsigned)(c0 - 'a' + 10);
        else if (c0 >= 'A' && c0 <= 'F') hi = (unsigned)(c0 - 'A' + 10);
        else return false;
        if (c1 >= '0' && c1 <= '9') lo = (unsigned)(c1 - '0');
        else if (c1 >= 'a' && c1 <= 'f') lo = (unsigned)(c1 - 'a' + 10);
        else if (c1 >= 'A' && c1 <= 'F') lo = (unsigned)(c1 - 'A' + 10);
        else return false;
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return true;
}

static uint16_t rd_u16_le(const uint8_t *p) {
    return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}

static void wr_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
}

static uint32_t rd_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static void wr_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static uint64_t rd_u64_le(const uint8_t *p) {
    return (uint64_t)rd_u32_le(p) | ((uint64_t)rd_u32_le(p + 4) << 32);
}

static void wr_u64_le(uint8_t *p, uint64_t v) {
    wr_u32_le(p, (uint32_t)(v & 0xFFFFFFFFu));
    wr_u32_le(p + 4, (uint32_t)(v >> 32));
}

static noble_kernel_fn_t lookup_kernel(const noble_npkg_t *pkg, const char *name) {
    void *raw = noble_npkg_lookup(pkg, name);
    if (!raw) {
        fprintf(stderr, "missing .npkg symbol: %s\n", name);
        return NULL;
    }
    noble_kernel_fn_t fn = NULL;
    memcpy(&fn, &raw, sizeof(fn));
    return fn;
}

static bool run_all_14_kernel_kats(const noble_npkg_t *pkg) {
    noble_kernel_fn_t fn_ct_verify = lookup_kernel(pkg, "noble_rfc8439_ct_verify");
    noble_kernel_fn_t fn_chacha20  = lookup_kernel(pkg, "noble_chacha20_block");
    noble_kernel_fn_t fn_poly1305  = lookup_kernel(pkg, "noble_poly1305_mac");
    noble_kernel_fn_t fn_mlkem_ntt = lookup_kernel(pkg, "noble_mlkem1024_ntt");
    noble_kernel_fn_t fn_mldsa_ntt = lookup_kernel(pkg, "noble_mldsa87_ntt");
    noble_kernel_fn_t fn_keccak    = lookup_kernel(pkg, "noble_keccak_f1600");
    noble_kernel_fn_t fn_fo_select = lookup_kernel(pkg, "noble_mlkem1024_fo_select_verify");
    noble_kernel_fn_t fn_dsa_gate  = lookup_kernel(pkg, "noble_mldsa87_verify_gate");
    noble_kernel_fn_t fn_sha3_pad  = lookup_kernel(pkg, "noble_sha3_sponge_absorb_pad");
    noble_kernel_fn_t fn_aead_seal = lookup_kernel(pkg, "noble_aead_chacha20_poly1305_seal");
    noble_kernel_fn_t fn_aead_open = lookup_kernel(pkg, "noble_aead_chacha20_poly1305_open");
    noble_kernel_fn_t fn_kem_pipe  = lookup_kernel(pkg, "noble_mlkem1024_core_pipeline");
    noble_kernel_fn_t fn_dsa_pipe  = lookup_kernel(pkg, "noble_mldsa87_verify_pipeline");
    noble_kernel_fn_t fn_blake3    = lookup_kernel(pkg, "noble_blake3_compress");

    if (!fn_ct_verify || !fn_chacha20 || !fn_poly1305 || !fn_mlkem_ntt ||
        !fn_mldsa_ntt || !fn_keccak || !fn_fo_select || !fn_dsa_gate || !fn_sha3_pad ||
        !fn_aead_seal || !fn_aead_open || !fn_kem_pipe || !fn_dsa_pipe || !fn_blake3) {
        return false;
    }

    /* 1. noble_rfc8439_ct_verify */
    {
        uint8_t tags[64] = {0};
        uint8_t out[64] = {0};
        for (size_t i = 0; i < 16; ++i) {
            tags[i] = (uint8_t)(i + 1);
            tags[16 + i] = (uint8_t)(i + 1);
            out[i] = 0xa5u;
        }
        if (fn_ct_verify(tags, out, 0, 0) != 0 || out[0] != 0xa5u) {
            fprintf(stderr, "KAT 1 (noble_rfc8439_ct_verify match) failed\n");
            return false;
        }
        tags[16] ^= 0x01u;
        if (fn_ct_verify(tags, out, 0, 0) != -33) {
            fprintf(stderr, "KAT 1 (noble_rfc8439_ct_verify mismatch rc) failed\n");
            return false;
        }
        for (size_t i = 0; i < 16; ++i) {
            if (out[i] != 0u) {
                fprintf(stderr, "KAT 1 (noble_rfc8439_ct_verify wipe) failed\n");
                return false;
            }
        }
    }

    /* 2. noble_chacha20_block (RFC 8439 §2.3.2) */
    {
        uint8_t ctx[256] = {0};
        uint8_t io[2048] = {0};
        for (size_t i = 0; i < 32; ++i) ctx[i] = (uint8_t)i;
        uint8_t nonce[12];
        hex_to_bytes("000000090000004a00000000", nonce, 12);
        memcpy(ctx + 32, nonce, 12);
        wr_u32_le(ctx + 44, 1u);
        if (fn_chacha20(ctx, io, 1, 0) != 64) {
            fprintf(stderr, "KAT 2 (noble_chacha20_block rc) failed\n");
            return false;
        }
        uint8_t exp[64];
        hex_to_bytes(
            "10f1e7e4d13b5915500fdd1fa32071c4"
            "c7d1f4c733c068030422aa9ac3d46c4e"
            "d2826446079faa0914c2d705d98b02a2"
            "b5129cd1de164eb9cbd083e8a2503c4e",
            exp, 64);
        if (memcmp(io, exp, 64) != 0) {
            fprintf(stderr, "KAT 2 (noble_chacha20_block RFC 8439 §2.3.2) mismatch\n");
            return false;
        }
    }

    /* 3. noble_poly1305_mac (RFC 8439 §2.5.2 + op=2 CT verify) */
    {
        uint8_t ctx[128] = {0};
        uint8_t io[1024] = {0};
        hex_to_bytes("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b", ctx, 32);
        const char *msg = "Cryptographic Forum Research Group";
        size_t mlen = strlen(msg);
        memcpy(io, msg, mlen);
        if (fn_poly1305(ctx, io, 1, (int64_t)mlen) != 16) {
            fprintf(stderr, "KAT 3 (noble_poly1305_mac rc) failed\n");
            return false;
        }
        uint8_t exp_tag[16];
        hex_to_bytes("a8061dc1305136c6c22b8baf0c0127a9", exp_tag, 16);
        if (memcmp(ctx + 32, exp_tag, 16) != 0) {
            fprintf(stderr, "KAT 3 (noble_poly1305_mac RFC 8439 §2.5.2) mismatch\n");
            return false;
        }
        if (fn_poly1305(ctx, io, 2, (int64_t)mlen) != 0) {
            fprintf(stderr, "KAT 3 (noble_poly1305_mac verify) failed\n");
            return false;
        }
        ctx[32] ^= 0x01u;
        if (fn_poly1305(ctx, io, 2, (int64_t)mlen) != -33) {
            fprintf(stderr, "KAT 3 (noble_poly1305_mac tamper reject) failed\n");
            return false;
        }
    }

    /* 4. noble_mlkem1024_ntt (FIPS 203 NTT -> INTT + cached-zeta op=10..12) */
    {
        uint8_t ctx[1024] = {0};
        uint8_t io[2048] = {0};
        uint16_t orig[256];
        for (size_t i = 0; i < 256; ++i) {
            orig[i] = (uint16_t)((i * 13u + 7u) % 3329u);
            wr_u16_le(io + i * 2, orig[i]);
        }
        if (fn_mlkem_ntt(ctx, io, 1, 0) != 0) return false;
        uint8_t ntt_self[512];
        memcpy(ntt_self, io, 512);
        if (fn_mlkem_ntt(ctx, io, 2, 0) != 0) return false;
        for (size_t i = 0; i < 256; ++i) {
            if (rd_u16_le(io + i * 2) != orig[i]) {
                fprintf(stderr, "KAT 4 (noble_mlkem1024_ntt roundtrip) mismatch\n");
                return false;
            }
        }
        memset(ctx, 0, sizeof(ctx));
        if (fn_mlkem_ntt(ctx, io, 10, 0) != 0) return false;
        uint8_t ctx_snap[1024];
        memcpy(ctx_snap, ctx, sizeof(ctx));
        if (fn_mlkem_ntt(ctx, io, 11, 0) != 0) return false;
        if (memcmp(io, ntt_self, 512) != 0 || memcmp(ctx, ctx_snap, sizeof(ctx)) != 0) {
            fprintf(stderr, "KAT 4 (noble_mlkem1024_ntt cached op=11) mismatch\n");
            return false;
        }
        if (fn_mlkem_ntt(ctx, io, 12, 0) != 0 || memcmp(ctx, ctx_snap, sizeof(ctx)) != 0) return false;
        for (size_t i = 0; i < 256; ++i) {
            if (rd_u16_le(io + i * 2) != orig[i]) {
                fprintf(stderr, "KAT 4 (noble_mlkem1024_ntt cached op=12) mismatch\n");
                return false;
            }
        }
    }

    /* 5. noble_mldsa87_ntt (FIPS 204 NTT -> INTT + cached-zeta op=10..12) */
    {
        uint8_t ctx[2048] = {0};
        uint8_t io[4096] = {0};
        uint32_t orig[256];
        for (size_t i = 0; i < 256; ++i) {
            orig[i] = (uint32_t)((i * 1009u + 42u) % 8380417u);
            wr_u32_le(io + i * 4, orig[i]);
        }
        if (fn_mldsa_ntt(ctx, io, 1, 0) != 0) return false;
        uint8_t ntt_self[1024];
        memcpy(ntt_self, io, 1024);
        if (fn_mldsa_ntt(ctx, io, 2, 0) != 0) return false;
        for (size_t i = 0; i < 256; ++i) {
            if (rd_u32_le(io + i * 4) != orig[i]) {
                fprintf(stderr, "KAT 5 (noble_mldsa87_ntt roundtrip) mismatch\n");
                return false;
            }
        }
        memset(ctx, 0, sizeof(ctx));
        if (fn_mldsa_ntt(ctx, io, 10, 0) != 0) return false;
        uint8_t ctx_snap[2048];
        memcpy(ctx_snap, ctx, sizeof(ctx));
        if (fn_mldsa_ntt(ctx, io, 11, 0) != 0) return false;
        if (memcmp(io, ntt_self, 1024) != 0 || memcmp(ctx, ctx_snap, sizeof(ctx)) != 0) {
            fprintf(stderr, "KAT 5 (noble_mldsa87_ntt cached op=11) mismatch\n");
            return false;
        }
        if (fn_mldsa_ntt(ctx, io, 12, 0) != 0 || memcmp(ctx, ctx_snap, sizeof(ctx)) != 0) return false;
        for (size_t i = 0; i < 256; ++i) {
            if (rd_u32_le(io + i * 4) != orig[i]) {
                fprintf(stderr, "KAT 5 (noble_mldsa87_ntt cached op=12) mismatch\n");
                return false;
            }
        }
    }

    /* 6. noble_keccak_f1600 (FIPS 202 SHA3-384(""), SHA3-512(""), SHAKE256("abc", 32B)) */
    {
        uint8_t ctx[1024] = {0};
        uint8_t io[2048] = {0};
        uint8_t exp48[48], exp64[64], exp32[32];
        hex_to_bytes(
            "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2ac3713831264adb47fb6bd1e058d5f004",
            exp48, 48);
        if (fn_keccak(ctx, io, 2, 0) != 48 || memcmp(io + 1024, exp48, 48) != 0) {
            fprintf(stderr, "KAT 6 (SHA3-384) mismatch\n");
            return false;
        }
        memset(ctx, 0, sizeof(ctx));
        memset(io, 0, sizeof(io));
        hex_to_bytes(
            "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26",
            exp64, 64);
        if (fn_keccak(ctx, io, 3, 0) != 64 || memcmp(io + 1024, exp64, 64) != 0) {
            fprintf(stderr, "KAT 6 (SHA3-512) mismatch\n");
            return false;
        }
        memset(ctx, 0, sizeof(ctx));
        memset(io, 0, sizeof(io));
        memcpy(io, "abc", 3);
        wr_u64_le(ctx + 864, 32ULL);
        hex_to_bytes("483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739", exp32, 32);
        if (fn_keccak(ctx, io, 4, 3) != 32 || memcmp(io + 1024, exp32, 32) != 0) {
            fprintf(stderr, "KAT 6 (SHAKE256('abc', 32)) mismatch\n");
            return false;
        }
    }

    /* 7. noble_mlkem1024_fo_select_verify (FIPS 203 Alg. 18) */
    {
        uint8_t keys[128] = {0};
        uint8_t out[64] = {0};
        uint8_t k_prime[32], k_bar[32];
        hex_to_bytes("1111111111111111222222222222222233333333333333334444444444444444", k_prime, 32);
        hex_to_bytes("bebafecaefbeadde67452301cefaedfe10325476efcdab895a5a5a5aa5a5a5a5", k_bar, 32);
        memcpy(keys, k_prime, 32);
        memcpy(keys + 32, k_bar, 32);
        if (fn_fo_select(keys, out, 0, 0) != 1 || memcmp(out, k_prime, 32) != 0) {
            fprintf(stderr, "KAT 7 (FO select match) failed\n");
            return false;
        }
        if (fn_fo_select(keys, out, 1, 0) != 0 || memcmp(out, k_bar, 32) != 0) {
            fprintf(stderr, "KAT 7 (FO select implicit reject) failed\n");
            return false;
        }
    }

    /* 8. noble_mldsa87_verify_gate (FIPS 204 Alg. 8) */
    {
        uint8_t ctilde[128] = {0};
        uint8_t out[64] = {0};
        for (size_t i = 0; i < 64; ++i) {
            ctilde[i] = (uint8_t)((i * 19u + 5u) & 0xFFu);
            ctilde[64 + i] = ctilde[i];
        }
        if (fn_dsa_gate(ctilde, out, 524167, 75) != 0 || rd_u64_le(out) != 1ULL) {
            fprintf(stderr, "KAT 8 (DSA verify gate boundary accept) failed\n");
            return false;
        }
        if (fn_dsa_gate(ctilde, out, 524168, 75) != -55 || rd_u64_le(out) != 0ULL) {
            fprintf(stderr, "KAT 8 (DSA verify gate norm reject) failed\n");
            return false;
        }
        if (fn_dsa_gate(ctilde, out, 524167, 76) != -55 || rd_u64_le(out) != 0ULL) {
            fprintf(stderr, "KAT 8 (DSA verify gate hint reject) failed\n");
            return false;
        }
        ctilde[64 + 63] ^= 0x80u;
        if (fn_dsa_gate(ctilde, out, 0, 0) != -55 || rd_u64_le(out) != 0ULL) {
            fprintf(stderr, "KAT 8 (DSA verify gate challenge tamper) failed\n");
            return false;
        }
    }

    /* 9. noble_sha3_sponge_absorb_pad (FIPS 202 SHA3-256 + SHAKE256 composed with keccak) */
    {
        uint8_t state[200] = {0};
        uint8_t blk[136] = {0};
        uint8_t kctx[1024] = {0};
        uint8_t kio[2048] = {0};
        uint8_t exp[32];

        /* SHA3-256("") */
        if (fn_sha3_pad(state, blk, 0, 0) != 136) return false;
        memcpy(kio, state, 200);
        if (fn_keccak(kctx, kio, 1, 200) != 200) return false;
        hex_to_bytes("a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a", exp, 32);
        if (memcmp(kio + 1024, exp, 32) != 0) {
            fprintf(stderr, "KAT 9 (SHA3-256('')) mismatch\n");
            return false;
        }

        /* SHA3-256("abc") */
        memset(state, 0, sizeof(state));
        memset(blk, 0, sizeof(blk));
        memcpy(blk, "abc", 3);
        if (fn_sha3_pad(state, blk, 0, 3) != 136) return false;
        memset(kctx, 0, sizeof(kctx));
        memset(kio, 0, sizeof(kio));
        memcpy(kio, state, 200);
        if (fn_keccak(kctx, kio, 1, 200) != 200) return false;
        hex_to_bytes("3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532", exp, 32);
        if (memcmp(kio + 1024, exp, 32) != 0) {
            fprintf(stderr, "KAT 9 (SHA3-256('abc')) mismatch\n");
            return false;
        }

        /* SHAKE256("", 32) */
        memset(state, 0, sizeof(state));
        memset(blk, 0, sizeof(blk));
        if (fn_sha3_pad(state, blk, 1, 0) != 136) return false;
        memset(kctx, 0, sizeof(kctx));
        memset(kio, 0, sizeof(kio));
        memcpy(kio, state, 200);
        if (fn_keccak(kctx, kio, 1, 200) != 200) return false;
        hex_to_bytes("46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f", exp, 32);
        if (memcmp(kio + 1024, exp, 32) != 0) {
            fprintf(stderr, "KAT 9 (SHAKE256('', 32)) mismatch\n");
            return false;
        }

        /* Boundary pad_pos=135 (0x86 SHA3 vs 0x9F SHAKE) + capacity untouched + -22 fail-closed */
        memset(state, 0, sizeof(state));
        memset(blk, 0, sizeof(blk));
        for (size_t i = 136; i < 200; ++i) state[i] = (uint8_t)((i ^ 0x5au) & 0xFFu);
        uint8_t cap_before[64];
        memcpy(cap_before, state + 136, 64);
        if (fn_sha3_pad(state, blk, 0, 135) != 136 || state[135] != 0x86u ||
            memcmp(state + 136, cap_before, 64) != 0) {
            fprintf(stderr, "KAT 9 (pad_pos=135 SHA3) failed\n");
            return false;
        }
        memset(state, 0, 136);
        if (fn_sha3_pad(state, blk, 1, 135) != 136 || state[135] != 0x9fu ||
            memcmp(state + 136, cap_before, 64) != 0) {
            fprintf(stderr, "KAT 9 (pad_pos=135 SHAKE) failed\n");
            return false;
        }
        uint8_t snap[200];
        memcpy(snap, state, 200);
        if (fn_sha3_pad(state, blk, 2, 0) != -22 ||
            fn_sha3_pad(state, blk, 0, 137) != -22 ||
            memcmp(state, snap, 200) != 0) {
            fprintf(stderr, "KAT 9 (fail-closed -22) failed\n");
            return false;
        }
    }

    /* 10 & 11. noble_aead_chacha20_poly1305_seal + open (RFC 8439 §2.8.2 Sunscreen + 64 KiB streaming + tamper wipe) */
    {
        uint8_t ctx[512] = {0};
        uint8_t io[256] = {0};
        uint8_t aad[12], pt[114], exp_ct[114], exp_tag[16];
        hex_to_bytes("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f", ctx, 32);
        hex_to_bytes("070000004041424344454647", ctx + 32, 12);
        hex_to_bytes("50515253c0c1c2c3c4c5c6c7", aad, 12);
        const char *sunscreen =
            "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
        memcpy(pt, sunscreen, 114);
        hex_to_bytes(
            "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6"
            "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36"
            "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc"
            "3ff4def08e4b7a9de576d26586cec64b6116",
            exp_ct, 114);
        hex_to_bytes("1ae10b594f09e26a7e902ecbd0600691", exp_tag, 16);

        memcpy(io, aad, 12);
        memcpy(io + 12, pt, 114);
        if (fn_aead_seal(ctx, io, 12, 114) != 114 ||
            memcmp(io + 12, exp_ct, 114) != 0 ||
            memcmp(ctx + 48, exp_tag, 16) != 0) {
            fprintf(stderr, "KAT 10 (AEAD seal RFC 8439 §2.8.2 Sunscreen) failed\n");
            return false;
        }
        if (fn_aead_open(ctx, io, 12, 114) != 114 ||
            memcmp(io + 12, pt, 114) != 0) {
            fprintf(stderr, "KAT 11 (AEAD open RFC 8439 §2.8.2 Sunscreen) failed\n");
            return false;
        }
        /* 1-bit tamper -> -33 + full zero-wipe */
        memcpy(io + 12, exp_ct, 114);
        io[12 + 57] ^= 0x01u;
        if (fn_aead_open(ctx, io, 12, 114) != -33) {
            fprintf(stderr, "KAT 11 (AEAD open tamper rc) failed\n");
            return false;
        }
        for (size_t i = 0; i < 114; ++i) {
            if (io[12 + i] != 0u) {
                fprintf(stderr, "KAT 11 (AEAD open tamper zero-wipe) failed\n");
                return false;
            }
        }
        /* Multi-KiB streaming roundtrip (65,536 B > 1,024 B old cap!) + bad-len -1 */
        const size_t stream_aad = 37;
        const size_t stream_pt = 65536;
        uint8_t *big_io = (uint8_t *)malloc(stream_aad + stream_pt);
        uint8_t *big_orig = (uint8_t *)malloc(stream_pt);
        if (!big_io || !big_orig) { free(big_io); free(big_orig); return false; }
        for (size_t i = 0; i < stream_aad; ++i) big_io[i] = (uint8_t)(i * 7u + 3u);
        for (size_t i = 0; i < stream_pt; ++i) {
            big_orig[i] = (uint8_t)((i * 31u + 17u) & 0xFFu);
            big_io[stream_aad + i] = big_orig[i];
        }
        bool stream_ok =
            (fn_aead_seal(ctx, big_io, (int64_t)stream_aad, (int64_t)stream_pt) == (int64_t)stream_pt) &&
            (memcmp(big_io + stream_aad, big_orig, stream_pt) != 0) &&
            (fn_aead_open(ctx, big_io, (int64_t)stream_aad, (int64_t)stream_pt) == (int64_t)stream_pt) &&
            (memcmp(big_io + stream_aad, big_orig, stream_pt) == 0);
        if (stream_ok) {
            /* Tamper last byte of 64 KiB ciphertext -> verify ALL 65,536 bytes wiped to 0 */
            fn_aead_seal(ctx, big_io, (int64_t)stream_aad, (int64_t)stream_pt);
            big_io[stream_aad + stream_pt - 1] ^= 0x80u;
            if (fn_aead_open(ctx, big_io, (int64_t)stream_aad, (int64_t)stream_pt) != -33) {
                stream_ok = false;
            } else {
                for (size_t i = 0; i < stream_pt; ++i) {
                    if (big_io[stream_aad + i] != 0u) { stream_ok = false; break; }
                }
            }
        }
        free(big_io);
        free(big_orig);
        if (!stream_ok) {
            fprintf(stderr, "KAT 10/11 (AEAD 64 KiB streaming roundtrip/tamper-wipe) failed\n");
            return false;
        }
        if (fn_aead_seal(ctx, io, (int64_t)(1ULL << 61), 0) != -1 ||
            fn_aead_open(ctx, io, 0, (int64_t)(1ULL << 61)) != -1) {
            fprintf(stderr, "KAT 10/11 (AEAD pre-wrap bad-len -1) failed\n");
            return false;
        }
    }

    /* 12. noble_mlkem1024_core_pipeline (NTT + Mul + INTT + +e mod 3329 + CT cmp + FO select) */
    {
        uint8_t ctx[2048] = {0};
        uint8_t io[2048] = {0};
        uint8_t k_prime[32], k_bar[32];
        hex_to_bytes("1111111111111111222222222222222233333333333333334444444444444444", k_prime, 32);
        hex_to_bytes("bebafecaefbeadde67452301cefaedfe10325476efcdab895a5a5a5aa5a5a5a5", k_bar, 32);
        memcpy(ctx + 1024, k_prime, 32);
        memcpy(ctx + 1056, k_bar, 32);
        for (size_t i = 0; i < 256; ++i) {
            uint16_t f = (i == 0) ? 1u : 0u;
            uint16_t g = (uint16_t)((i * 13u + 5u) % 3329u);
            uint16_t e = (uint16_t)((i * 7u + 11u) % 3329u);
            uint16_t h = (uint16_t)((g + e) % 3329u);
            wr_u16_le(io + i * 2, f);
            wr_u16_le(io + 512 + i * 2, g);
            wr_u16_le(ctx + 1280 + i * 2, e);
            wr_u16_le(io + 1536 + i * 2, h);
        }
        if (fn_kem_pipe(ctx, io, 1, 0) != 1 ||
            memcmp(ctx + 1152, k_prime, 32) != 0 ||
            memcmp(io + 1024, io + 1536, 512) != 0) {
            fprintf(stderr, "KAT 12 (ML-KEM-1024 core pipeline accept) failed\n");
            return false;
        }
        /* Restore f, g and tamper expected h by 1 bit -> implicit reject (0, K_bar) */
        for (size_t i = 0; i < 256; ++i) {
            wr_u16_le(io + i * 2, (i == 0) ? 1u : 0u);
            wr_u16_le(io + 512 + i * 2, (uint16_t)((i * 13u + 5u) % 3329u));
        }
        io[1536 + 200] ^= 0x01u;
        if (fn_kem_pipe(ctx, io, 1, 0) != 0 || memcmp(ctx + 1152, k_bar, 32) != 0) {
            fprintf(stderr, "KAT 12 (ML-KEM-1024 core pipeline implicit reject) failed\n");
            return false;
        }
        if (fn_kem_pipe(ctx, io, 99, 0) != -44) {
            fprintf(stderr, "KAT 12 (ML-KEM-1024 core pipeline bad op -44) failed\n");
            return false;
        }
    }

    /* 13. noble_mldsa87_verify_pipeline (NTT + Mul + INTT + -t1_2d mod q + verify gate) */
    {
        uint8_t ctx[4096] = {0};
        uint8_t io[4096] = {0};
        for (size_t i = 0; i < 64; ++i) {
            ctx[2048 + i] = (uint8_t)((i * 23u + 7u) & 0xFFu);
            ctx[2112 + i] = ctx[2048 + i];
        }
        for (size_t i = 0; i < 256; ++i) {
            uint32_t a = (i == 0) ? 1u : 0u;
            uint32_t z = (uint32_t)((i * 4099u + 123u) % 8380417u);
            uint32_t t = (uint32_t)((i * 7919u + 456u) % 8380417u);
            wr_u32_le(io + i * 4, a);
            wr_u32_le(io + 1024 + i * 4, z);
            wr_u32_le(ctx + 2240 + i * 4, t);
        }
        if (fn_dsa_pipe(ctx, io, 524167, 75) != 0 || rd_u64_le(ctx + 2176) != 1ULL) {
            fprintf(stderr, "KAT 13 (ML-DSA-87 verify pipeline accept) failed\n");
            return false;
        }
        for (size_t i = 0; i < 256; ++i) {
            uint32_t z = (uint32_t)((i * 4099u + 123u) % 8380417u);
            uint32_t t = (uint32_t)((i * 7919u + 456u) % 8380417u);
            uint32_t exp_w = (z + 8380417u - t) % 8380417u;
            if (rd_u32_le(io + 2048 + i * 4) != exp_w) {
                fprintf(stderr, "KAT 13 (ML-DSA-87 verify pipeline poly sub) mismatch at %zu\n", i);
                return false;
            }
        }
        /* Norm reject (524168) -> -55, flag=0 */
        for (size_t i = 0; i < 256; ++i) {
            wr_u32_le(io + i * 4, (i == 0) ? 1u : 0u);
            wr_u32_le(io + 1024 + i * 4, (uint32_t)((i * 4099u + 123u) % 8380417u));
        }
        if (fn_dsa_pipe(ctx, io, 524168, 75) != -55 || rd_u64_le(ctx + 2176) != 0ULL) {
            fprintf(stderr, "KAT 13 (ML-DSA-87 verify pipeline norm reject) failed\n");
            return false;
        }
        /* Challenge tamper -> -55, flag=0 */
        ctx[2112 + 31] ^= 0x01u;
        for (size_t i = 0; i < 256; ++i) {
            wr_u32_le(io + i * 4, (i == 0) ? 1u : 0u);
            wr_u32_le(io + 1024 + i * 4, (uint32_t)((i * 4099u + 123u) % 8380417u));
        }
        if (fn_dsa_pipe(ctx, io, 0, 0) != -55 || rd_u64_le(ctx + 2176) != 0ULL) {
            fprintf(stderr, "KAT 13 (ML-DSA-87 verify pipeline challenge reject) failed\n");
            return false;
        }
    }

    /* 14. noble_blake3_compress (Official BLAKE3 empty, 64-byte block, multi-chunk + fail-closed -44) */
    {
        static const uint32_t b3_iv[8] = {
            0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
            0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
        };
        uint8_t ctx[128] = {0};
        uint8_t io[128] = {0};
        uint8_t exp[64];

        /* 14a. Official BLAKE3 empty-input vector (cv=IV, counter=0, block_len=0, flags=11) */
        for (size_t i = 0; i < 8; ++i) wr_u32_le(ctx + i * 4, b3_iv[i]);
        wr_u64_le(ctx + 32, 0ULL);
        wr_u32_le(ctx + 40, 0u);
        wr_u32_le(ctx + 44, 11u);
        hex_to_bytes(
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
            "e00f03e7b69af26b7faaf09fcd333050338ddfe085b8cc869ca98b206c08243a",
            exp, 64);
        if (fn_blake3(ctx, io, 1, 0) != 64 || memcmp(io + 64, exp, 64) != 0) {
            fprintf(stderr, "KAT 14 (BLAKE3 empty op=1 full 64B) mismatch\n");
            return false;
        }
        memset(io + 64, 0xCC, 64);
        if (fn_blake3(ctx, io, 2, 0) != 32 || memcmp(io + 64, exp, 32) != 0) {
            fprintf(stderr, "KAT 14 (BLAKE3 empty op=2 CV 32B) mismatch\n");
            return false;
        }
        for (size_t i = 96; i < 128; ++i) {
            if (io[i] != 0xCCu) {
                fprintf(stderr, "KAT 14 (BLAKE3 empty op=2 clobbered io[96..128)) failed\n");
                return false;
            }
        }

        /* 14b. Official BLAKE3 64-byte block vector (0x00..0x3f, counter=0, block_len=64, flags=11) */
        memset(io, 0, sizeof(io));
        for (size_t i = 0; i < 64; ++i) io[i] = (uint8_t)i;
        wr_u64_le(ctx + 32, 0ULL);
        wr_u32_le(ctx + 40, 64u);
        wr_u32_le(ctx + 44, 11u);
        hex_to_bytes(
            "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"
            "fc9cc56cb831ffe33ea8e7e1d1df09b26efd2767670066aa82d023b1dfe8ab1b",
            exp, 64);
        if (fn_blake3(ctx, io, 1, 0) != 64 || memcmp(io + 64, exp, 64) != 0) {
            fprintf(stderr, "KAT 14 (BLAKE3 64B block op=1) mismatch\n");
            return false;
        }

        /* 14c. Multi-chunk non-IV CV + 64-bit counter + flags=5 (CHUNK_START | PARENT) */
        static const uint32_t mc_cv[8] = {
            0x11223344u, 0x55667788u, 0x99aabbccu, 0xddeeff00u,
            0x0f1e2d3cu, 0x4b5a6978u, 0x8796a5b4u, 0xc3d2e1f0u
        };
        for (size_t i = 0; i < 8; ++i) wr_u32_le(ctx + i * 4, mc_cv[i]);
        wr_u64_le(ctx + 32, 0x0102030405060708ULL);
        wr_u32_le(ctx + 40, 64u);
        wr_u32_le(ctx + 44, 5u);
        for (size_t i = 0; i < 16; ++i) {
            uint32_t w = (uint32_t)(i + 1u) * 0x01010101u;
            wr_u32_le(io + i * 4, w);
        }
        memset(io + 64, 0, 64);
        hex_to_bytes(
            "b1b4d831cdd68905f19d3123f6f6085f59c289a599c9eea8072c6025504a234b"
            "2956ab8bb02bfcc40846581e5ebbd2d24980a65457fb45b963566bca05b620d2",
            exp, 64);
        if (fn_blake3(ctx, io, 1, 0) != 64 || memcmp(io + 64, exp, 64) != 0) {
            fprintf(stderr, "KAT 14 (BLAKE3 multi-chunk op=1) mismatch\n");
            return false;
        }

        /* 14d. Fail-closed invalid op -> -44 with ZERO memory mutation */
        uint8_t ctx_snap[128], io_snap[128];
        memcpy(ctx_snap, ctx, sizeof(ctx));
        memcpy(io_snap, io, sizeof(io));
        if (fn_blake3(ctx, io, 0, 0) != -44 ||
            fn_blake3(ctx, io, 3, 0) != -44 ||
            fn_blake3(ctx, io, -1, 0) != -44 ||
            memcmp(ctx, ctx_snap, sizeof(ctx)) != 0 ||
            memcmp(io, io_snap, sizeof(io)) != 0) {
            fprintf(stderr, "KAT 14 (BLAKE3 invalid op fail-closed -44) failed\n");
            return false;
        }
    }

    return true;
}

static bool run_tamper_control(const uint8_t *raw, size_t len, size_t flip_off,
                               const char *tmp_dir, const char *label,
                               unsigned open_flags, const char *expected_err) {
    char path[1024];
    int n = snprintf(path, sizeof(path), "%s/kat_tamper_%s.npkg", tmp_dir, label);
    if (n <= 0 || (size_t)n >= sizeof(path)) return false;

    uint8_t *mut = (uint8_t *)malloc(len);
    if (!mut) return false;
    memcpy(mut, raw, len);
    mut[flip_off] ^= 0x01u;

    FILE *f = fopen(path, "wb");
    if (!f) { free(mut); return false; }
    bool wrote = (fwrite(mut, 1, len, f) == len);
    if (fclose(f) != 0) wrote = false;
    free(mut);
    if (!wrote) return false;

    uint64_t before = noble_npkg_exec_mmap_count();
    noble_npkg_t pkg;
    const char *err = NULL;
    bool ok = noble_npkg_open_unadmitted_ex(path, open_flags, &pkg, &err);
    uint64_t after = noble_npkg_exec_mmap_count();
    remove(path);

    if (ok) {
        noble_npkg_close(&pkg);
        fprintf(stderr, "FAIL: tampered %s was admitted!\n", label);
        return false;
    }
    if (pkg.exec_map != NULL || after != before) {
        fprintf(stderr, "FAIL: tampered %s called PROT_EXEC mmap!\n", label);
        return false;
    }
    if (err == NULL || strcmp(err, expected_err) != 0) {
        fprintf(stderr, "FAIL: tampered %s expected %s got %s\n",
                label, expected_err, err ? err : "(null)");
        return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <libnoble_crypto.npkg> [--tamper-tmp-dir <DIR>]\n", argv[0]);
        return 2;
    }
    const char *npkg_path = argv[1];
    const char *tamper_tmp_dir = NULL;
    for (int i = 2; i < argc; ++i) {
        if (strcmp(argv[i], "--tamper-tmp-dir") == 0 && i + 1 < argc) {
            tamper_tmp_dir = argv[++i];
        }
    }

    if (!noble_npkg_blake3_self_test()) {
        fprintf(stderr, "noble_npkg_blake3_self_test failed\n");
        return 1;
    }

    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_open_unadmitted(npkg_path, &pkg, &err)) {
        fprintf(stderr, "noble_npkg_open_unadmitted(%s) failed: %s\n", npkg_path, err ? err : "(null)");
        return 1;
    }
    if (pkg.sym_count != 14u) {
        fprintf(stderr, "expected 14 symbols in %s, got %zu\n", npkg_path, pkg.sym_count);
        noble_npkg_close(&pkg);
        return 1;
    }

    bool kats_ok = run_all_14_kernel_kats(&pkg);
    noble_npkg_header_t hdr = pkg.header;
    noble_npkg_close(&pkg);
    if (!kats_ok) {
        return 1;
    }

    /* Also exercise fast single-pread PIC open mode */
    if (!noble_npkg_open_unadmitted_ex(npkg_path, NOBLE_NPKG_OPEN_FAST_PIC, &pkg, &err)) {
        fprintf(stderr, "noble_npkg_open_unadmitted_ex(FAST_PIC) failed: %s\n", err ? err : "(null)");
        return 1;
    }
    bool fast_ok = run_all_14_kernel_kats(&pkg);
    noble_npkg_close(&pkg);
    if (!fast_ok) {
        return 1;
    }

    int tamper_checked = 0;
    uint64_t mmaps_before_tamper = noble_npkg_exec_mmap_count();
    if (tamper_tmp_dir != NULL) {
        FILE *f = fopen(npkg_path, "rb");
        if (!f) return 1;
        fseek(f, 0, SEEK_END);
        long fsz = ftell(f);
        rewind(f);
        if (fsz <= 0 || (uint64_t)fsz != hdr.total_file_len) { fclose(f); return 1; }
        uint8_t *raw = (uint8_t *)malloc((size_t)fsz);
        if (!raw) { fclose(f); return 1; }
        bool rd_ok = (fread(raw, 1, (size_t)fsz, f) == (size_t)fsz);
        fclose(f);
        if (!rd_ok) { free(raw); return 1; }

        bool ok = true;
        ok &= run_tamper_control(raw, (size_t)fsz, 24u, tamper_tmp_dir, "header",
                                 NOBLE_NPKG_OPEN_FULL, "E_NPKG_HEADER_HASH_MISMATCH");
        tamper_checked++;
        ok &= run_tamper_control(raw, (size_t)fsz, (size_t)hdr.exec_text_off, tamper_tmp_dir, "exec_text_full",
                                 NOBLE_NPKG_OPEN_FULL, "E_NPKG_EXEC_TEXT_HASH_MISMATCH");
        tamper_checked++;
        ok &= run_tamper_control(raw, (size_t)fsz, (size_t)hdr.exec_text_off, tamper_tmp_dir, "exec_text_fast",
                                 NOBLE_NPKG_OPEN_FAST_PIC, "E_NPKG_EXEC_TEXT_HASH_MISMATCH");
        tamper_checked++;
        ok &= run_tamper_control(raw, (size_t)fsz, (size_t)(hdr.metadata_off + hdr.metadata_len), tamper_tmp_dir, "padding",
                                 NOBLE_NPKG_OPEN_FULL, "E_NPKG_PADDING_TAMPER");
        tamper_checked++;
        if (hdr.witness_len > 0) {
            ok &= run_tamper_control(raw, (size_t)fsz, (size_t)hdr.witness_off, tamper_tmp_dir, "witness",
                                     NOBLE_NPKG_OPEN_FULL, "E_NPKG_WITNESS_HASH_MISMATCH");
            tamper_checked++;
        }
        if (hdr.approval_len > 0) {
            ok &= run_tamper_control(raw, (size_t)fsz, (size_t)hdr.approval_off, tamper_tmp_dir, "approval",
                                     NOBLE_NPKG_OPEN_FULL, "E_NPKG_APPROVAL_HASH_MISMATCH");
            tamper_checked++;
        }
        free(raw);
        if (!ok) return 1;
    }
    uint64_t tamper_mmaps = noble_npkg_exec_mmap_count() - mmaps_before_tamper;
    if (tamper_mmaps != 0) {
        fprintf(stderr, "FAIL: tamper suite caused %llu PROT_EXEC mmaps\n", (unsigned long long)tamper_mmaps);
        return 1;
    }

    printf("{\"passed\":true,\"kernels_verified\":14,\"zero_copy_mmap\":true,\"dlopen_used\":false,"
           "\"fast_pic_verified\":true,\"tamper_controls_checked\":%d,\"tamper_mmap_prot_exec_calls\":%llu}\n",
           tamper_checked, (unsigned long long)tamper_mmaps);
    return 0;
}
