/*
 * test_stage0_parity.c - Standalone ISO C89 Parity & Negative-Control Harness
 *
 * Verifies 100% parity of nld1_stage0_check.c against:
 *   1. Official BLAKE3-256 KATs & NobleBlake3FastByteProof.lean vectors
 *   2. NIST FIPS 202 SHA3-384 / SHA3-512 / SHAKE256 KATs
 *   3. NIST SP 800-208 LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5 / H10, and
 *      2-level HSS roundtrips + tamper / OOB / typecode negative controls
 *   4. ALL 24 noble-verify-core vectors in tests/npkg-conformance-v1/conformance_vectors.json
 *      (exact accept/reject + error-class parity), plus LMS/HSS .npkg v1/v2
 *      signing messages and ELF64 PT_LOAD W^X / PT_GNU_STACK rejection
 *   5. NLD1 binary Merkle-delta valid bundles + 22 adversarial negative controls
 *      (1-bit tamper, base closure mismatch, trailing/truncated, forged axioms
 *      sorryAx / Lean.ofReduceBool / Lean.trustCompiler, smuggled Const refs,
 *      expr/name/level DAG cycles, Def declaration cycles, duplicate decls,
 *      SEG_STR #digits collision, overlong varint, non-canonical NatLit,
 *      unpinned num_nested != 0, bad magic/version/flags)
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "nld1_stage0_check.h"

static int g_checks_passed = 0;
static int g_checks_failed = 0;

static void check_cond(int cond, const char *label) {
    if (cond) {
        g_checks_passed++;
    } else {
        g_checks_failed++;
        fprintf(stderr, "[FAIL] %s\n", label);
    }
}

static void check_eq_int(int got, int want, const char *label) {
    if (got == want) {
        g_checks_passed++;
    } else {
        g_checks_failed++;
        fprintf(stderr, "[FAIL] %s: got %d (%s), want %d (%s)\n",
                label, got, s0_err_str(got), want, s0_err_str(want));
    }
}

static void check_bytes_eq(const s0_u8 *got, const s0_u8 *want, s0_usize len, const char *label) {
    if (memcmp(got, want, (size_t)len) == 0) {
        g_checks_passed++;
    } else {
        s0_usize i;
        g_checks_failed++;
        fprintf(stderr, "[FAIL] %s: byte mismatch\n  got : ", label);
        for (i = 0u; i < len && i < 32u; i++) {
            fprintf(stderr, "%02x", (unsigned int)got[i]);
        }
        fprintf(stderr, "\n  want: ");
        for (i = 0u; i < len && i < 32u; i++) {
            fprintf(stderr, "%02x", (unsigned int)want[i]);
        }
        fprintf(stderr, "\n");
    }
}

/* =========================================================================
 * Suite 1: BLAKE3-256 KATs (matching blake3_core.rs & Lean proofs)
 * ========================================================================= */

static void test_blake3_kats(void) {
    static const s0_u32 iv[8] = {
        0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
        0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
    };
    static const s0_u8 kat_empty[64] = {
        0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc,
        0xc9, 0x49, 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca,
        0xe4, 0x1f, 0x32, 0x62, 0xe0, 0x0f, 0x03, 0xe7, 0xb6, 0x9a, 0xf2, 0x6b, 0x7f, 0xaa,
        0xf0, 0x9f, 0xcd, 0x33, 0x30, 0x50, 0x33, 0x8d, 0xdf, 0xe0, 0x85, 0xb8, 0xcc, 0x86,
        0x9c, 0xa9, 0x8b, 0x20, 0x6c, 0x08, 0x24, 0x3a
    };
    static const s0_u8 kat_64b[64] = {
        0x4e, 0xed, 0x71, 0x41, 0xea, 0x4a, 0x5c, 0xd4, 0xb7, 0x88, 0x60, 0x6b, 0xd2, 0x3f,
        0x46, 0xe2, 0x12, 0xaf, 0x9c, 0xac, 0xeb, 0xac, 0xdc, 0x7d, 0x1f, 0x4c, 0x6d, 0xc7,
        0xf2, 0x51, 0x1b, 0x98, 0xfc, 0x9c, 0xc5, 0x6c, 0xb8, 0x31, 0xff, 0xe3, 0x3e, 0xa8,
        0xe7, 0xe1, 0xd1, 0xdf, 0x09, 0xb2, 0x6e, 0xfd, 0x27, 0x67, 0x67, 0x00, 0x66, 0xaa,
        0x82, 0xd0, 0x23, 0xb1, 0xdf, 0xe8, 0xab, 0x1b
    };
    static const s0_u32 kat_mc_cv[8] = {
        0x11223344u, 0x55667788u, 0x99aabbccu, 0xddeeff00u,
        0x0f1e2d3cu, 0x4b5a6978u, 0x8796a5b4u, 0xc3d2e1f0u
    };
    static const s0_u32 kat_mc_block[16] = {
        0x01010101u, 0x02020202u, 0x03030303u, 0x04040404u,
        0x05050505u, 0x06060606u, 0x07070707u, 0x08080808u,
        0x09090909u, 0x0a0a0a0au, 0x0b0b0b0bu, 0x0c0c0c0cu,
        0x0d0d0d0du, 0x0e0e0e0eu, 0x0f0f0f0fu, 0x10101010u
    };
    static const s0_u8 kat_mc[64] = {
        0xb1, 0xb4, 0xd8, 0x31, 0xcd, 0xd6, 0x89, 0x05, 0xf1, 0x9d, 0x31, 0x23, 0xf6, 0xf6,
        0x08, 0x5f, 0x59, 0xc2, 0x89, 0xa5, 0x99, 0xc9, 0xee, 0xa8, 0x07, 0x2c, 0x60, 0x25,
        0x50, 0x4a, 0x23, 0x4b, 0x29, 0x56, 0xab, 0x8b, 0xb0, 0x2b, 0xfc, 0xc4, 0x08, 0x46,
        0x58, 0x1e, 0x5e, 0xbb, 0xd2, 0xd2, 0x49, 0x80, 0xa6, 0x54, 0x57, 0xfb, 0x45, 0xb9,
        0x63, 0x56, 0x6b, 0xca, 0x05, 0xb6, 0x20, 0xd2
    };
    static const s0_u8 expected_one[32] = {
        0x2d, 0x3a, 0xde, 0xdf, 0xf1, 0x1b, 0x61, 0xf1, 0x4c, 0x88, 0x6e, 0x35, 0xaf, 0xa0,
        0x36, 0x73, 0x6d, 0xcd, 0x87, 0xa7, 0x4d, 0x27, 0xb5, 0xc1, 0x51, 0x02, 0x25, 0xd0,
        0xf5, 0x92, 0xe2, 0x13
    };
    static const s0_u8 expected_2048[32] = {
        0xe7, 0x76, 0xb6, 0x02, 0x8c, 0x7c, 0xd2, 0x2a, 0x4d, 0x0b, 0xa1, 0x82, 0xa8, 0xbf,
        0x62, 0x20, 0x5d, 0x2e, 0xf5, 0x76, 0x46, 0x7e, 0x83, 0x8e, 0xd6, 0xf2, 0x52, 0x9b,
        0x85, 0xfb, 0xa2, 0x4a
    };
    s0_u32 zero_words[16];
    s0_u32 words64[16];
    s0_u8 seq64[64];
    s0_u8 out64[64];
    s0_u8 out32[32];
    s0_u8 out32_b[32];
    s0_u8 one_zero[1];
    s0_u8 v2048[2048];
    s0_u8 v3073[3073];
    s0_u64 cnt;
    s0_blake3_ctx ctx;
    s0_usize i;

    memset(zero_words, 0, sizeof(zero_words));
    cnt.lo = 0u;
    cnt.hi = 0u;
    s0_blake3_compress_bytes(iv, zero_words, cnt, 0u,
                             S0_BLAKE3_CHUNK_START | S0_BLAKE3_CHUNK_END | S0_BLAKE3_ROOT, out64);
    check_bytes_eq(out64, kat_empty, 64u, "blake3_kat_empty_compress64");

    s0_blake3_256((const s0_u8 *)"", 0u, out32);
    check_bytes_eq(out32, kat_empty, 32u, "blake3_kat_empty_hash32");

    for (i = 0u; i < 64u; i++) {
        seq64[i] = (s0_u8)i;
    }
    for (i = 0u; i < 16u; i++) {
        words64[i] = ((s0_u32)seq64[i * 4u])
                   | ((s0_u32)seq64[i * 4u + 1u] << 8)
                   | ((s0_u32)seq64[i * 4u + 2u] << 16)
                   | ((s0_u32)seq64[i * 4u + 3u] << 24);
    }
    s0_blake3_compress_bytes(iv, words64, cnt, 64u, 11u, out64);
    check_bytes_eq(out64, kat_64b, 64u, "blake3_kat_64b_compress64");

    s0_blake3_256(seq64, 64u, out32);
    check_bytes_eq(out32, kat_64b, 32u, "blake3_kat_64b_hash32");

    cnt.lo = 0x05060708u;
    cnt.hi = 0x01020304u;
    s0_blake3_compress_bytes(kat_mc_cv, kat_mc_block, cnt, 64u, 5u, out64);
    check_bytes_eq(out64, kat_mc, 64u, "blake3_kat_multichunk_compress64");

    one_zero[0] = 0u;
    s0_blake3_256(one_zero, 1u, out32);
    check_bytes_eq(out32, expected_one, 32u, "blake3_kat_1byte_zero");

    for (i = 0u; i < 2048u; i++) {
        v2048[i] = (s0_u8)(i % 251u);
    }
    s0_blake3_256(v2048, 2048u, out32);
    check_bytes_eq(out32, expected_2048, 32u, "blake3_kat_2048b_multichunk");

    for (i = 0u; i < 3073u; i++) {
        v3073[i] = (s0_u8)(i % 251u);
    }
    s0_blake3_256(v3073, 3073u, out32);
    s0_blake3_init(&ctx);
    s0_blake3_update(&ctx, v3073, 17u);
    s0_blake3_update(&ctx, v3073 + 17u, 1007u);
    s0_blake3_update(&ctx, v3073 + 1024u, 1025u);
    s0_blake3_update(&ctx, v3073 + 2049u, 3073u - 2049u);
    s0_blake3_final(&ctx, out32_b);
    check_bytes_eq(out32_b, out32, 32u, "blake3_kat_3073b_streaming_parity");

    s0_blake3_domain_framed((const s0_u8 *)"dom/v1", 6u, (const s0_u8 *)"abc", 3u, out32);
    s0_blake3_domain_framed((const s0_u8 *)"dom/v2", 6u, (const s0_u8 *)"abc", 3u, out32_b);
    check_cond(s0_ct_eq_32(out32, out32) == 1, "blake3_ct_eq_self");
    check_cond(s0_ct_eq_32(out32, out32_b) == 0, "blake3_domain_separation");
}

/* =========================================================================
 * Suite 2: FIPS 202 SHA3-384 / SHA3-512 / SHAKE256 KATs
 * ========================================================================= */

static void test_fips202_kats(void) {
    static const s0_u8 expected_sha3_384_abc[48] = {
        0xec, 0x01, 0x49, 0x82, 0x88, 0x51, 0x6f, 0xc9, 0x26, 0x45, 0x9f, 0x58,
        0xe2, 0xc6, 0xad, 0x8d, 0xf9, 0xb4, 0x73, 0xcb, 0x0f, 0xc0, 0x8c, 0x25,
        0x96, 0xda, 0x7c, 0xf0, 0xe4, 0x9b, 0xe4, 0xb2, 0x98, 0xd8, 0x8c, 0xea,
        0x92, 0x7a, 0xc7, 0xf5, 0x39, 0xf1, 0xed, 0xf2, 0x28, 0x37, 0x6d, 0x25
    };
    static const s0_u8 expected_sha3_512_abc[64] = {
        0xb7, 0x51, 0x85, 0x0b, 0x1a, 0x57, 0x16, 0x8a, 0x56, 0x93, 0xcd, 0x92,
        0x4b, 0x6b, 0x09, 0x6e, 0x08, 0xf6, 0x21, 0x82, 0x74, 0x44, 0xf7, 0x0d,
        0x88, 0x4f, 0x5d, 0x02, 0x40, 0xd2, 0x71, 0x2e, 0x10, 0xe1, 0x16, 0xe9,
        0x19, 0x2a, 0xf3, 0xc9, 0x1a, 0x7e, 0xc5, 0x76, 0x47, 0xe3, 0x93, 0x40,
        0x57, 0x34, 0x0b, 0x4c, 0xf4, 0x08, 0xd5, 0xa5, 0x65, 0x92, 0xf8, 0x27,
        0x4e, 0xec, 0x53, 0xf0
    };
    static const s0_u8 expected_shake256_empty[32] = {
        0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13, 0x23, 0x3b, 0x3f, 0xeb,
        0x74, 0x3e, 0xeb, 0x24, 0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
        0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f
    };
    s0_u8 out48[48];
    s0_u8 out64[64];
    s0_u8 out32[32];
    s0_u8 xof_in[300];
    s0_u8 xof_out1[200];
    s0_u8 xof_out2[200];
    s0_u8 ra[32];
    s0_u8 rb[32];

    s0_sha3_384((const s0_u8 *)"abc", 3u, out48);
    check_bytes_eq(out48, expected_sha3_384_abc, 48u, "fips202_sha3_384_abc");

    s0_sha3_512((const s0_u8 *)"abc", 3u, out64);
    check_bytes_eq(out64, expected_sha3_512_abc, 64u, "fips202_sha3_512_abc");

    s0_shake256_32((const s0_u8 *)"", 0u, out32);
    check_bytes_eq(out32, expected_shake256_empty, 32u, "fips202_shake256_empty");

    memset(xof_in, 0x42, sizeof(xof_in));
    s0_shake256(xof_in, 300u, xof_out1, 200u);
    s0_shake256(xof_in, 300u, xof_out2, 200u);
    check_bytes_eq(xof_out1, xof_out2, 200u, "fips202_shake256_xof_deterministic");
    check_cond(s0_keccak_sponge(0u, 0x1fu, (const s0_u8 *)"x", 1u, out32, 32u) == 0,
               "fips202_reject_rate_0");
    check_cond(s0_keccak_sponge(200u, 0x1fu, (const s0_u8 *)"x", 1u, out32, 32u) == 0,
               "fips202_reject_rate_200");

    memset(ra, 0xab, 32u);
    memcpy(rb, ra, 32u);
    check_cond(s0_ct_eq_32(ra, rb) == 1, "ct_root_eq_equal");
    rb[0] ^= 0x01u;
    check_cond(s0_ct_eq_32(ra, rb) == 0, "ct_root_eq_flip_first");
    memcpy(rb, ra, 32u);
    rb[31] ^= 0x80u;
    check_cond(s0_ct_eq_32(ra, rb) == 0, "ct_root_eq_flip_last");
}

/* =========================================================================
 * Suite 3: SP 800-208 LMS H5 / H10 & 2-Level HSS Sign/Verify + Negatives
 * ========================================================================= */

static void test_write_u32_be(s0_u8 out[4], s0_u32 v) {
    out[0] = (s0_u8)((v >> 24) & 0xffu);
    out[1] = (s0_u8)((v >> 16) & 0xffu);
    out[2] = (s0_u8)((v >> 8) & 0xffu);
    out[3] = (s0_u8)(v & 0xffu);
}

static void test_write_u16_be(s0_u8 out[2], s0_u16 v) {
    out[0] = (s0_u8)((v >> 8) & 0xffu);
    out[1] = (s0_u8)(v & 0xffu);
}

static void test_write_u32_le(s0_u8 out[4], s0_u32 v) {
    out[0] = (s0_u8)(v & 0xffu);
    out[1] = (s0_u8)((v >> 8) & 0xffu);
    out[2] = (s0_u8)((v >> 16) & 0xffu);
    out[3] = (s0_u8)((v >> 24) & 0xffu);
}

static void test_write_u16_le(s0_u8 out[2], s0_u16 v) {
    out[0] = (s0_u8)(v & 0xffu);
    out[1] = (s0_u8)((v >> 8) & 0xffu);
}

static void test_write_u64_le_u32(s0_u8 out[8], s0_u32 lo, s0_u32 hi) {
    test_write_u32_le(out, lo);
    test_write_u32_le(out + 4u, hi);
}

static s0_u32 test_read_u32_le(const s0_u8 *b, s0_usize off) {
    return ((s0_u32)b[off])
         | ((s0_u32)b[off + 1u] << 8)
         | ((s0_u32)b[off + 2u] << 16)
         | ((s0_u32)b[off + 3u] << 24);
}

static void test_lmots_secret_x(const s0_u8 tree_i[16], s0_u32 q, s0_u16 i,
                                const s0_u8 seed[32], s0_u8 out[32]) {
    s0_u8 sbuf[55];
    memcpy(sbuf, tree_i, 16u);
    test_write_u32_be(sbuf + 16u, q);
    test_write_u16_be(sbuf + 20u, i);
    sbuf[22] = 0xffu;
    memcpy(sbuf + 23u, seed, 32u);
    s0_shake256_32(sbuf, 55u, out);
}

/* Deterministic test-only sparse LMS tree builder for a single active leaf `leaf_q`. */
static s0_u8 g_tree_nodes[2048][32];

static void test_build_lms_tree(
    s0_u32 height,
    const s0_u8 tree_i[16],
    const s0_u8 seed[32],
    s0_u32 leaf_q,
    s0_u8 out_pk[S0_LMS_PUBKEY_BYTES]
) {
    s0_u32 max_leaves = (height == 5u) ? S0_LMS_H5_MAX_LEAVES : S0_LMS_H10_MAX_LEAVES;
    s0_u32 lms_type = (height == 5u) ? S0_LMS_SHAKE_M32_H5 : S0_LMS_SHAKE_M32_H10;
    s0_u32 q;
    s0_u32 r;

    for (q = 0u; q < max_leaves; q++) {
        s0_u8 kc[32];
        if (q == leaf_q) {
            s0_u8 q_be[4];
            s0_u8 zs[S0_LMOTS_P][32];
            unsigned int i;
            test_write_u32_be(q_be, q);
            for (i = 0u; i < S0_LMOTS_P; i++) {
                s0_u8 tmp[32];
                s0_u8 next[32];
                unsigned int j;
                test_lmots_secret_x(tree_i, q, (s0_u16)i, seed, tmp);
                for (j = 0u; j < 255u; j++) {
                    s0_lmots_chain_step(tree_i, q_be, (s0_u16)i, (s0_u8)j, tmp, next);
                    memcpy(tmp, next, 32u);
                }
                memcpy(zs[i], tmp, 32u);
            }
            s0_lmots_derive_kc(tree_i, q_be, (const s0_u8 (*)[32])zs, kc);
        } else {
            s0_u8 tag[52];
            memcpy(tag, tree_i, 16u);
            test_write_u32_be(tag + 16u, q);
            memcpy(tag + 20u, seed, 32u);
            s0_shake256_32(tag, 52u, kc);
        }
        s0_lms_leaf_hash(tree_i, max_leaves, q, kc, g_tree_nodes[max_leaves + q]);
    }
    for (r = max_leaves - 1u; r >= 1u; r--) {
        s0_lms_internal_hash(tree_i, r, g_tree_nodes[2u * r], g_tree_nodes[2u * r + 1u],
                             g_tree_nodes[r]);
    }

    test_write_u32_be(out_pk, lms_type);
    test_write_u32_be(out_pk + 4u, S0_LMOTS_SHAKE_N32_W8);
    memcpy(out_pk + 8u, tree_i, 16u);
    memcpy(out_pk + 24u, g_tree_nodes[1], 32u);
}

/* Full height-5 LMS tree builder matching TestLmsH5::from_seed (all 32 leaves). */
static void test_build_full_lms_h5_tree(
    const s0_u8 tree_i[16],
    const s0_u8 seed[32],
    s0_u8 out_pk[S0_LMS_PUBKEY_BYTES]
) {
    s0_u32 q;
    s0_u32 r;
    for (q = 0u; q < S0_LMS_H5_MAX_LEAVES; q++) {
        s0_u8 q_be[4];
        s0_u8 zs[S0_LMOTS_P][32];
        s0_u8 kc[32];
        unsigned int i;
        test_write_u32_be(q_be, q);
        for (i = 0u; i < S0_LMOTS_P; i++) {
            s0_u8 tmp[32];
            s0_u8 next[32];
            unsigned int j;
            test_lmots_secret_x(tree_i, q, (s0_u16)i, seed, tmp);
            for (j = 0u; j < 255u; j++) {
                s0_lmots_chain_step(tree_i, q_be, (s0_u16)i, (s0_u8)j, tmp, next);
                memcpy(tmp, next, 32u);
            }
            memcpy(zs[i], tmp, 32u);
        }
        s0_lmots_derive_kc(tree_i, q_be, (const s0_u8 (*)[32])zs, kc);
        s0_lms_leaf_hash(tree_i, S0_LMS_H5_MAX_LEAVES, q, kc, g_tree_nodes[S0_LMS_H5_MAX_LEAVES + q]);
    }
    for (r = S0_LMS_H5_MAX_LEAVES - 1u; r >= 1u; r--) {
        s0_lms_internal_hash(tree_i, r, g_tree_nodes[2u * r], g_tree_nodes[2u * r + 1u],
                             g_tree_nodes[r]);
    }
    test_write_u32_be(out_pk, S0_LMS_SHAKE_M32_H5);
    test_write_u32_be(out_pk + 4u, S0_LMOTS_SHAKE_N32_W8);
    memcpy(out_pk + 8u, tree_i, 16u);
    memcpy(out_pk + 24u, g_tree_nodes[1], 32u);
}

static void test_lms_sign(
    s0_u32 height,
    const s0_u8 tree_i[16],
    const s0_u8 seed[32],
    s0_u32 q,
    const s0_u8 nonce_c[32],
    const s0_u8 *msg,
    s0_usize msg_len,
    s0_u8 *out_sig
) {
    s0_u32 max_leaves = (height == 5u) ? S0_LMS_H5_MAX_LEAVES : S0_LMS_H10_MAX_LEAVES;
    s0_u32 lms_type = (height == 5u) ? S0_LMS_SHAKE_M32_H5 : S0_LMS_SHAKE_M32_H10;
    s0_u8 q_be[4];
    s0_u8 q_in[54u + S0_LMS_MAX_MSG_BYTES];
    s0_u8 q_hash[32];
    s0_u8 q_cksm[S0_LMOTS_P];
    s0_u32 node;
    unsigned int i;
    unsigned int lvl;

    test_write_u32_be(q_be, q);
    memcpy(q_in, tree_i, 16u);
    memcpy(q_in + 16u, q_be, 4u);
    q_in[20] = 0x81u;
    q_in[21] = 0x81u;
    memcpy(q_in + 22u, nonce_c, 32u);
    if (msg_len > 0u) {
        memcpy(q_in + 54u, msg, (size_t)msg_len);
    }
    s0_shake256_32(q_in, 54u + msg_len, q_hash);
    s0_lmots_q_with_cksm(q_hash, q_cksm);

    test_write_u32_be(out_sig, q);
    test_write_u32_be(out_sig + 4u, S0_LMOTS_SHAKE_N32_W8);
    memcpy(out_sig + 8u, nonce_c, 32u);

    for (i = 0u; i < S0_LMOTS_P; i++) {
        s0_u8 tmp[32];
        s0_u8 next[32];
        unsigned int j;
        test_lmots_secret_x(tree_i, q, (s0_u16)i, seed, tmp);
        for (j = 0u; j < (unsigned int)q_cksm[i]; j++) {
            s0_lmots_chain_step(tree_i, q_be, (s0_u16)i, (s0_u8)j, tmp, next);
            memcpy(tmp, next, 32u);
        }
        memcpy(out_sig + 40u + i * 32u, tmp, 32u);
    }
    test_write_u32_be(out_sig + 1128u, lms_type);

    node = max_leaves + q;
    for (lvl = 0u; lvl < height; lvl++) {
        s0_u32 sib = node ^ 1u;
        memcpy(out_sig + S0_LMS_SIG_PREFIX_BYTES + lvl * 32u, g_tree_nodes[sib], 32u);
        node >>= 1u;
    }
}

static void test_lms_and_hss(void) {
    s0_u8 zeros32[32];
    s0_u8 ffs32[32];
    s0_u8 ck[S0_LMOTS_P];
    s0_u8 tree_i0[16];
    s0_u8 seed0[32];
    s0_u8 nonce0[32];
    s0_u8 tree_i1[16];
    s0_u8 seed1[32];
    s0_u8 nonce1[32];
    s0_u8 pk_h5[S0_LMS_PUBKEY_BYTES];
    s0_u8 sig_h5[S0_LMS_H5_SIG_BYTES];
    s0_u8 pk_h10[S0_LMS_PUBKEY_BYTES];
    s0_u8 sig_h10[S0_LMS_H10_SIG_BYTES];
    s0_u8 child_pk[S0_LMS_PUBKEY_BYTES];
    s0_u8 hss_pk[S0_HSS_PUBKEY_BYTES];
    s0_u8 hss_sig[S0_HSS_L2_H5_SIG_BYTES];
    s0_u8 bad_sig[S0_LMS_H5_SIG_BYTES];
    s0_u8 msg[32];
    s0_u8 big_msg[S0_LMS_MAX_MSG_BYTES + 1u];
    s0_lms_sig_hdr hdr;
    s0_hss_l2_verified hss_ver;
    int rc;

    memset(zeros32, 0x00, 32u);
    memset(ffs32, 0xff, 32u);
    s0_lmots_q_with_cksm(zeros32, ck);
    check_cond(ck[32] == 0x1fu && ck[33] == 0xe0u, "lmots_cksm_max_8160");
    s0_lmots_q_with_cksm(ffs32, ck);
    check_cond(ck[32] == 0x00u && ck[33] == 0x00u, "lmots_cksm_min_0");

    memset(tree_i0, 0x12, 16u);
    memset(seed0, 0x34, 32u);
    memset(nonce0, 0x56, 32u);
    memset(tree_i1, 0x78, 16u);
    memset(seed1, 0x9a, 32u);
    memset(nonce1, 0xbc, 32u);
    memcpy(msg, "noble-stage0-lms-test-message-01", 32u);

    /* H5 single-level roundtrip */
    test_build_lms_tree(5u, tree_i0, seed0, 3u, pk_h5);
    test_lms_sign(5u, tree_i0, seed0, 3u, nonce0, msg, 32u, sig_h5);
    rc = s0_verify_lms_wire(pk_h5, S0_LMS_PUBKEY_BYTES, sig_h5, S0_LMS_H5_SIG_BYTES,
                            msg, 32u, &hdr);
    check_eq_int(rc, S0_OK, "lms_h5_valid");
    check_cond(hdr.height == 5u && hdr.q == 3u, "lms_h5_hdr_fields");

    /* Negative controls on H5 */
    msg[0] ^= 0x01u;
    rc = s0_verify_lms_wire(pk_h5, S0_LMS_PUBKEY_BYTES, sig_h5, S0_LMS_H5_SIG_BYTES, msg, 32u, 0);
    check_eq_int(rc, S0_ERR_LMS_ROOT_MISMATCH, "lms_h5_tampered_msg");
    msg[0] ^= 0x01u;

    memcpy(bad_sig, sig_h5, S0_LMS_H5_SIG_BYTES);
    bad_sig[100] ^= 0x04u;
    rc = s0_verify_lms_wire(pk_h5, S0_LMS_PUBKEY_BYTES, bad_sig, S0_LMS_H5_SIG_BYTES, msg, 32u, 0);
    check_eq_int(rc, S0_ERR_LMS_ROOT_MISMATCH, "lms_h5_tampered_y");

    memcpy(bad_sig, sig_h5, S0_LMS_H5_SIG_BYTES);
    bad_sig[S0_LMS_SIG_PREFIX_BYTES + 10u] ^= 0x80u;
    rc = s0_verify_lms_wire(pk_h5, S0_LMS_PUBKEY_BYTES, bad_sig, S0_LMS_H5_SIG_BYTES, msg, 32u, 0);
    check_eq_int(rc, S0_ERR_LMS_ROOT_MISMATCH, "lms_h5_tampered_path");

    memcpy(bad_sig, sig_h5, S0_LMS_H5_SIG_BYTES);
    test_write_u32_be(bad_sig, 32u);
    rc = s0_verify_lms_wire(pk_h5, S0_LMS_PUBKEY_BYTES, bad_sig, S0_LMS_H5_SIG_BYTES, msg, 32u, 0);
    check_eq_int(rc, S0_ERR_LMS_OOB_LEAF, "lms_h5_oob_leaf");

    memset(big_msg, 0xaa, sizeof(big_msg));
    rc = s0_verify_lms_wire(pk_h5, S0_LMS_PUBKEY_BYTES, sig_h5, S0_LMS_H5_SIG_BYTES,
                            big_msg, sizeof(big_msg), 0);
    check_eq_int(rc, S0_ERR_LMS_MSG_TOO_LONG, "lms_h5_msg_too_long");

    /* H10 single-level roundtrip */
    test_build_lms_tree(10u, tree_i1, seed1, 517u, pk_h10);
    test_lms_sign(10u, tree_i1, seed1, 517u, nonce1, msg, 32u, sig_h10);
    rc = s0_verify_lms_wire(pk_h10, S0_LMS_PUBKEY_BYTES, sig_h10, S0_LMS_H10_SIG_BYTES,
                            msg, 32u, &hdr);
    check_eq_int(rc, S0_OK, "lms_h10_valid");
    check_cond(hdr.height == 10u && hdr.q == 517u, "lms_h10_hdr_fields");

    /* 2-level HSS H5 roundtrip */
    test_build_lms_tree(5u, tree_i1, seed1, 9u, child_pk);
    test_lms_sign(5u, tree_i1, seed1, 9u, nonce1, msg, 32u,
                  hss_sig + 4u + S0_LMS_H5_SIG_BYTES + S0_LMS_PUBKEY_BYTES);

    test_build_lms_tree(5u, tree_i0, seed0, 3u, pk_h5);
    test_write_u32_be(hss_pk, S0_HSS_L2_LEVELS);
    memcpy(hss_pk + 4u, pk_h5, S0_LMS_PUBKEY_BYTES);
    test_write_u32_be(hss_sig, S0_HSS_L2_NSP);
    test_lms_sign(5u, tree_i0, seed0, 3u, nonce0, child_pk, S0_LMS_PUBKEY_BYTES, hss_sig + 4u);
    memcpy(hss_sig + 4u + S0_LMS_H5_SIG_BYTES, child_pk, S0_LMS_PUBKEY_BYTES);

    rc = s0_verify_hss_l2_wire(hss_pk, S0_HSS_PUBKEY_BYTES, hss_sig, S0_HSS_L2_H5_SIG_BYTES,
                               msg, 32u, &hss_ver);
    check_eq_int(rc, S0_OK, "hss_l2_h5_valid");
    check_cond(hss_ver.height == 5u && hss_ver.level0_q == 3u && hss_ver.level1_q == 9u,
               "hss_l2_h5_leaf_indices");

    /* HSS negative: flip 1 bit in signed child_pk */
    hss_sig[4u + S0_LMS_H5_SIG_BYTES + 24u] ^= 0x01u;
    rc = s0_verify_hss_l2_wire(hss_pk, S0_HSS_PUBKEY_BYTES, hss_sig, S0_HSS_L2_H5_SIG_BYTES,
                               msg, 32u, 0);
    check_eq_int(rc, S0_ERR_LMS_ROOT_MISMATCH, "hss_l2_h5_tampered_child_pk");
    hss_sig[4u + S0_LMS_H5_SIG_BYTES + 24u] ^= 0x01u;

    /* HSS negative: bad nsp */
    test_write_u32_be(hss_sig, 2u);
    rc = s0_verify_hss_l2_wire(hss_pk, S0_HSS_PUBKEY_BYTES, hss_sig, S0_HSS_L2_H5_SIG_BYTES,
                               msg, 32u, 0);
    check_eq_int(rc, S0_ERR_HSS_BAD_NSP, "hss_l2_h5_bad_nsp");
}

/* =========================================================================
 * Suite 4: ALL Committed .npkg Conformance Fixtures (24/24 noble-verify-core
 *          parity) + LMS/HSS .npkg Auth + ELF64 W^X Rejection
 * ========================================================================= */

static s0_u8 g_json_buf[128u * 1024u];
static s0_u8 g_npkg_buf[64u * 1024u];

static int read_file_into(const char *path, s0_u8 *buf, s0_usize cap, s0_usize *out_len) {
    FILE *fp = fopen(path, "rb");
    s0_usize total = 0u;
    s0_usize n;
    if (fp == 0) {
        return 0;
    }
    while (total < cap) {
        n = (s0_usize)fread(buf + total, 1u, cap - total, fp);
        total += n;
        if (n == 0u) {
            break;
        }
    }
    fclose(fp);
    *out_len = total;
    return 1;
}

/* Minimal JSON slice scanner for conformance_vectors.json (zero malloc). */
static const char *skip_ws(const char *p, const char *end) {
    while (p < end && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) {
        p++;
    }
    return p;
}

static const char *skip_json_value(const char *p, const char *end) {
    int depth = 0;
    int in_str = 0;
    p = skip_ws(p, end);
    if (p >= end) {
        return end;
    }
    if (*p == '"') {
        p++;
        while (p < end) {
            if (*p == '\\' && p + 1 < end) {
                p += 2;
            } else if (*p == '"') {
                return p + 1;
            } else {
                p++;
            }
        }
        return end;
    }
    if (*p == '{' || *p == '[') {
        while (p < end) {
            if (in_str) {
                if (*p == '\\' && p + 1 < end) {
                    p += 2;
                    continue;
                }
                if (*p == '"') {
                    in_str = 0;
                }
                p++;
                continue;
            }
            if (*p == '"') {
                in_str = 1;
            } else if (*p == '{' || *p == '[') {
                depth++;
            } else if (*p == '}' || *p == ']') {
                depth--;
                if (depth == 0) {
                    return p + 1;
                }
            }
            p++;
        }
        return end;
    }
    while (p < end && *p != ',' && *p != '}' && *p != ']'
           && *p != ' ' && *p != '\t' && *p != '\r' && *p != '\n') {
        p++;
    }
    return p;
}

static int json_obj_find_field(const char *obj_start, const char *obj_end, const char *key,
                               const char **val_start, const char **val_end) {
    const char *p = skip_ws(obj_start, obj_end);
    size_t klen = strlen(key);
    if (p >= obj_end || *p != '{') {
        return 0;
    }
    p++;
    while (p < obj_end) {
        const char *ks;
        const char *ke;
        const char *vs;
        const char *ve;
        p = skip_ws(p, obj_end);
        if (p >= obj_end || *p == '}') {
            break;
        }
        if (*p != '"') {
            return 0;
        }
        ks = p + 1;
        ke = skip_json_value(p, obj_end) - 1;
        p = skip_ws(ke + 1, obj_end);
        if (p >= obj_end || *p != ':') {
            return 0;
        }
        vs = skip_ws(p + 1, obj_end);
        ve = skip_json_value(vs, obj_end);
        if ((size_t)(ke - ks) == klen && memcmp(ks, key, klen) == 0) {
            *val_start = vs;
            *val_end = ve;
            return 1;
        }
        p = skip_ws(ve, obj_end);
        if (p < obj_end && *p == ',') {
            p++;
        }
    }
    return 0;
}

static int json_copy_str(const char *vs, const char *ve, char *out, size_t cap) {
    size_t len;
    if (ve - vs < 2 || *vs != '"' || *(ve - 1) != '"') {
        return 0;
    }
    len = (size_t)((ve - vs) - 2);
    if (len + 1 > cap) {
        return 0;
    }
    memcpy(out, vs + 1, len);
    out[len] = '\0';
    return 1;
}

static s0_usize json_parse_usize(const char *vs, const char *ve) {
    s0_usize acc = 0u;
    const char *p = vs;
    while (p < ve && *p >= '0' && *p <= '9') {
        acc = acc * 10u + (s0_usize)(*p - '0');
        p++;
    }
    return acc;
}

static int json_arr_contains_str(const char *as, const char *ae, const char *needle) {
    const char *p = skip_ws(as, ae);
    size_t nlen = strlen(needle);
    if (p >= ae || *p != '[') {
        return 0;
    }
    p++;
    while (p < ae) {
        const char *vs;
        const char *ve;
        p = skip_ws(p, ae);
        if (p >= ae || *p == ']') {
            break;
        }
        vs = p;
        ve = skip_json_value(vs, ae);
        if (ve - vs >= 2 && *vs == '"' && *(ve - 1) == '"'
            && (size_t)((ve - vs) - 2) == nlen && memcmp(vs + 1, needle, nlen) == 0) {
            return 1;
        }
        p = skip_ws(ve, ae);
        if (p < ae && *p == ',') {
            p++;
        }
    }
    return 0;
}

static void rehash_outer_payload_and_header(s0_u8 *buf) {
    s0_usize pay_off = (s0_usize)test_read_u32_le(buf, 176u);
    s0_usize pay_len = (s0_usize)test_read_u32_le(buf, 184u);
    s0_u8 pay_b3[32];
    s0_u8 hdr_b3[32];
    s0_blake3_256(buf + pay_off, pay_len, pay_b3);
    memcpy(buf + 112u, pay_b3, 32u);
    memcpy(buf + 320u, pay_b3, 32u);
    s0_blake3_256(buf, S0_NPKG_HEADER_HASH_COVERED, hdr_b3);
    memcpy(buf + 480u, hdr_b3, 32u);
}

static int error_matches_conformance_class(int rc, const char *cls) {
    if (strcmp(cls, "section_hash_mismatch") == 0) { return rc == S0_ERR_NPKG_SECTION_HASH_MISMATCH; }
    if (strcmp(cls, "header_hash_mismatch") == 0) { return rc == S0_ERR_NPKG_HEADER_HASH_MISMATCH; }
    if (strcmp(cls, "slice_hash_mismatch") == 0) { return rc == S0_ERR_NPKG_SLICE_HASH_MISMATCH; }
    if (strcmp(cls, "pin_artifact_mismatch") == 0) { return rc == S0_ERR_NPKG_ARTIFACT_HASH_MISMATCH; }
    if (strcmp(cls, "pin_spec_id_mismatch") == 0) { return rc == S0_ERR_NPKG_SPEC_ID_MISMATCH; }
    if (strcmp(cls, "too_short") == 0) { return rc == S0_ERR_NPKG_TOO_SHORT; }
    if (strcmp(cls, "length_mismatch") == 0) { return rc == S0_ERR_NPKG_LENGTH_MISMATCH; }
    if (strcmp(cls, "bad_magic") == 0) { return rc == S0_ERR_NPKG_BAD_MAGIC; }
    if (strcmp(cls, "padding_tamper") == 0) { return rc == S0_ERR_NPKG_PADDING_TAMPER; }
    if (strcmp(cls, "duplicate_isa_profile") == 0) { return rc == S0_ERR_NPKG_DUPLICATE_ISA_PROFILE; }
    if (strcmp(cls, "overlap") == 0) { return rc == S0_ERR_NPKG_OVERLAP; }
    if (strcmp(cls, "unaligned_section") == 0) { return rc == S0_ERR_NPKG_UNALIGNED; }
    if (strcmp(cls, "invalid_fat") == 0) { return rc == S0_ERR_NPKG_INVALID_FAT; }
    if (strcmp(cls, "flag_mismatch") == 0) { return rc == S0_ERR_NPKG_FLAG_MISMATCH; }
    if (strcmp(cls, "nonzero_reserved") == 0) { return rc == S0_ERR_NPKG_NONZERO_RESERVED; }
    return 0;
}

static void test_npkg_conformance_suite(const char *suite_dir) {
    char json_path[512];
    s0_usize json_len = 0u;
    const char *root_s;
    const char *root_e;
    const char *vecs_s;
    const char *vecs_e;
    const char *p;
    int executed = 0;
    int positive_passed = 0;
    int negative_passed = 0;

    sprintf(json_path, "%s/conformance_vectors.json", suite_dir);
    if (!read_file_into(json_path, g_json_buf, sizeof(g_json_buf) - 1u, &json_len)) {
        g_checks_failed++;
        fprintf(stderr, "[FAIL] cannot open %s\n", json_path);
        return;
    }
    g_json_buf[json_len] = '\0';
    root_s = (const char *)g_json_buf;
    root_e = root_s + json_len;

    if (!json_obj_find_field(root_s, root_e, "vectors", &vecs_s, &vecs_e)) {
        g_checks_failed++;
        fprintf(stderr, "[FAIL] missing vectors array in conformance_vectors.json\n");
        return;
    }

    p = skip_ws(vecs_s, vecs_e);
    if (p < vecs_e && *p == '[') {
        p++;
    }
    while (p < vecs_e) {
        const char *vs;
        const char *ve;
        const char *fs;
        const char *fe;
        char id[128];
        char npkg_rel[256];
        char npkg_path[512];
        char err_cls[128];
        int expected_accept = 0;
        s0_usize npkg_len = 0u;
        s0_npkg_auth auth;
        s0_npkg_view view;
        int rc;

        p = skip_ws(p, vecs_e);
        if (p >= vecs_e || *p == ']') {
            break;
        }
        vs = p;
        ve = skip_json_value(vs, vecs_e);
        p = skip_ws(ve, vecs_e);
        if (p < vecs_e && *p == ',') {
            p++;
        }

        if (!json_obj_find_field(vs, ve, "applicable_verifiers", &fs, &fe)
            || !json_arr_contains_str(fs, fe, "noble-verify-core")) {
            continue;
        }
        executed++;

        id[0] = '\0';
        if (json_obj_find_field(vs, ve, "id", &fs, &fe)) {
            json_copy_str(fs, fe, id, sizeof(id));
        }
        if (!json_obj_find_field(vs, ve, "npkg_file", &fs, &fe)
            || !json_copy_str(fs, fe, npkg_rel, sizeof(npkg_rel))) {
            g_checks_failed++;
            fprintf(stderr, "[FAIL] %s: missing npkg_file\n", id);
            continue;
        }
        sprintf(npkg_path, "%s/%s", suite_dir, npkg_rel);
        if (!read_file_into(npkg_path, g_npkg_buf, sizeof(g_npkg_buf), &npkg_len)) {
            g_checks_failed++;
            fprintf(stderr, "[FAIL] %s: cannot read %s\n", id, npkg_path);
            continue;
        }

        /* Apply mutation if non-null */
        if (json_obj_find_field(vs, ve, "mutation", &fs, &fe) && *fs == '{') {
            const char *ks;
            const char *ke;
            char kind[64];
            kind[0] = '\0';
            if (json_obj_find_field(fs, fe, "kind", &ks, &ke)) {
                json_copy_str(ks, ke, kind, sizeof(kind));
            }
            if (strcmp(kind, "xor_byte") == 0) {
                s0_usize off = 0u;
                s0_u8 mask = 0u;
                if (json_obj_find_field(fs, fe, "offset", &ks, &ke)) { off = json_parse_usize(ks, ke); }
                if (json_obj_find_field(fs, fe, "mask", &ks, &ke)) { mask = (s0_u8)json_parse_usize(ks, ke); }
                g_npkg_buf[off] ^= mask;
            } else if (strcmp(kind, "xor_byte_rehash_outer_payload") == 0) {
                s0_usize off = 0u;
                s0_u8 mask = 0u;
                if (json_obj_find_field(fs, fe, "offset", &ks, &ke)) { off = json_parse_usize(ks, ke); }
                if (json_obj_find_field(fs, fe, "mask", &ks, &ke)) { mask = (s0_u8)json_parse_usize(ks, ke); }
                g_npkg_buf[off] ^= mask;
                rehash_outer_payload_and_header(g_npkg_buf);
            } else if (strcmp(kind, "truncate") == 0) {
                if (json_obj_find_field(fs, fe, "len", &ks, &ke)) { npkg_len = json_parse_usize(ks, ke); }
            } else if (strcmp(kind, "append_hex") == 0) {
                char hex[512];
                s0_u8 extra[256];
                s0_usize elen = 0u;
                if (json_obj_find_field(fs, fe, "bytes_hex", &ks, &ke)
                    && json_copy_str(ks, ke, hex, sizeof(hex))) {
                    (void)s0_hex_decode(hex, (s0_usize)strlen(hex), extra, sizeof(extra), &elen);
                    memcpy(g_npkg_buf + npkg_len, extra, (size_t)elen);
                    npkg_len += elen;
                }
            } else if (strcmp(kind, "overwrite_hex") == 0) {
                s0_usize off = 0u;
                char hex[512];
                s0_u8 patch[256];
                s0_usize plen = 0u;
                if (json_obj_find_field(fs, fe, "offset", &ks, &ke)) { off = json_parse_usize(ks, ke); }
                if (json_obj_find_field(fs, fe, "bytes_hex", &ks, &ke)
                    && json_copy_str(ks, ke, hex, sizeof(hex))) {
                    (void)s0_hex_decode(hex, (s0_usize)strlen(hex), patch, sizeof(patch), &plen);
                    memcpy(g_npkg_buf + off, patch, (size_t)plen);
                }
            } else if (strcmp(kind, "xor_header_rehash") == 0) {
                s0_usize off = 0u;
                s0_u8 mask = 0u;
                s0_u8 hdr_b3[32];
                if (json_obj_find_field(fs, fe, "offset", &ks, &ke)) { off = json_parse_usize(ks, ke); }
                if (json_obj_find_field(fs, fe, "mask", &ks, &ke)) { mask = (s0_u8)json_parse_usize(ks, ke); }
                g_npkg_buf[off] ^= mask;
                s0_blake3_256(g_npkg_buf, S0_NPKG_HEADER_HASH_COVERED, hdr_b3);
                memcpy(g_npkg_buf + 480u, hdr_b3, 32u);
            } else if (strcmp(kind, "overwrite_hex_rehash_outer_payload") == 0) {
                s0_usize off = 0u;
                char hex[512];
                s0_u8 patch[256];
                s0_usize plen = 0u;
                if (json_obj_find_field(fs, fe, "offset", &ks, &ke)) { off = json_parse_usize(ks, ke); }
                if (json_obj_find_field(fs, fe, "bytes_hex", &ks, &ke)
                    && json_copy_str(ks, ke, hex, sizeof(hex))) {
                    (void)s0_hex_decode(hex, (s0_usize)strlen(hex), patch, sizeof(patch), &plen);
                    memcpy(g_npkg_buf + off, patch, (size_t)plen);
                    rehash_outer_payload_and_header(g_npkg_buf);
                }
            }
        }

        if (json_obj_find_field(vs, ve, "expected_accept", &fs, &fe)) {
            expected_accept = (*fs == 't') ? 1 : 0;
        }
        err_cls[0] = '\0';
        if (json_obj_find_field(vs, ve, "expected_error_class", &fs, &fe) && *fs == '"') {
            json_copy_str(fs, fe, err_cls, sizeof(err_cls));
        }

        memset(&auth, 0, sizeof(auth));
        auth.mode = S0_NPKG_AUTH_STRUCTURAL_ONLY;
        auth.check_elf_wx = 1;
        if (json_obj_find_field(vs, ve, "verify_core_pin", &fs, &fe) && *fs == '{') {
            const char *ps;
            const char *pe;
            char hex64[65];
            auth.mode = S0_NPKG_AUTH_KEYLESS_PIN;
            if (json_obj_find_field(fs, fe, "spec_id", &ps, &pe)
                && json_copy_str(ps, pe, hex64, sizeof(hex64))) {
                (void)s0_hex_decode_32(hex64, auth.expected_spec_id);
            }
            if (json_obj_find_field(fs, fe, "exec_text_blake3", &ps, &pe)
                && json_copy_str(ps, pe, hex64, sizeof(hex64))) {
                (void)s0_hex_decode_32(hex64, auth.expected_exec_text_blake3);
            }
            if (json_obj_find_field(fs, fe, "artifact_blake3", &ps, &pe)
                && json_copy_str(ps, pe, hex64, sizeof(hex64))) {
                (void)s0_hex_decode_32(hex64, auth.expected_artifact_blake3);
                auth.check_artifact_blake3 = 1;
            }
        }

        rc = s0_verify_npkg_container(g_npkg_buf, npkg_len, &auth, &view);
        if (expected_accept) {
            check_eq_int(rc, S0_OK, id);
            if (rc == S0_OK) {
                positive_passed++;
            }
        } else {
            if (rc != S0_OK && error_matches_conformance_class(rc, err_cls)) {
                g_checks_passed++;
                negative_passed++;
            } else {
                g_checks_failed++;
                fprintf(stderr, "[FAIL] %s: got rc=%d (%s), expected error class `%s`\n",
                        id, rc, s0_err_str(rc), err_cls);
            }
        }
    }

    check_cond(executed == 24, "npkg_conformance_executed_24_vectors");
    check_cond(positive_passed == 5, "npkg_conformance_5_positive");
    check_cond(negative_passed == 19, "npkg_conformance_19_negative");

    /* Live SP 800-208 LMS v1/v2 & HSS v1/v2 authentication on v1_single_isa.npkg + ELF64 W^X test */
    {
        char fix_path[512];
        s0_usize flen = 0u;
        s0_npkg_view view;
        s0_npkg_auth auth;
        s0_u8 msg_v1[S0_NPKG_LMS_MSG_V1_LEN];
        s0_u8 msg_v2[S0_NPKG_LMS_MSG_V2_LEN];
        s0_u8 tree_i[16];
        s0_u8 seed[32];
        s0_u8 nonce[32];
        s0_u8 pk[S0_LMS_PUBKEY_BYTES];
        s0_u8 sig_v1[S0_LMS_H5_SIG_BYTES];
        s0_u8 sig_v2[S0_LMS_H5_SIG_BYTES];
        s0_u8 hdr_b3[32];
        s0_usize pay_off;
        s0_usize e_phoff;
        s0_u32 flags;
        int rc;

        sprintf(fix_path, "%s/fixtures/v1_single_isa.npkg", suite_dir);
        check_cond(read_file_into(fix_path, g_npkg_buf, sizeof(g_npkg_buf), &flen),
                   "read_v1_single_isa_for_lms_and_wx");
        rc = s0_verify_npkg_structural(g_npkg_buf, flen, 1, &view);
        check_eq_int(rc, S0_OK, "v1_single_isa_structural_with_wx");

        memset(tree_i, 0x22, 16u);
        memset(seed, 0x44, 32u);
        memset(nonce, 0x66, 32u);
        test_build_lms_tree(5u, tree_i, seed, 5u, pk);

        s0_npkg_lms_signing_msg_v1(&view, msg_v1);
        s0_npkg_lms_signing_msg_v2(&view, msg_v2);
        test_lms_sign(5u, tree_i, seed, 5u, nonce, msg_v1, S0_NPKG_LMS_MSG_V1_LEN, sig_v1);
        test_lms_sign(5u, tree_i, seed, 5u, nonce, msg_v2, S0_NPKG_LMS_MSG_V2_LEN, sig_v2);

        memset(&auth, 0, sizeof(auth));
        auth.mode = S0_NPKG_AUTH_LMS_V1;
        auth.pk_bytes = pk;
        auth.pk_len = S0_LMS_PUBKEY_BYTES;
        auth.sig_bytes = sig_v1;
        auth.sig_len = S0_LMS_H5_SIG_BYTES;
        auth.check_elf_wx = 1;
        check_eq_int(s0_verify_npkg_container(g_npkg_buf, flen, &auth, 0), S0_OK,
                     "npkg_v1_lms_v1_valid");

        auth.mode = S0_NPKG_AUTH_LMS_V2;
        auth.sig_bytes = sig_v2;
        check_eq_int(s0_verify_npkg_container(g_npkg_buf, flen, &auth, 0), S0_OK,
                     "npkg_v1_lms_v2_valid");

        /* Mutating elf_kind (ELF_DYN -> ELF_EXEC) with resealed header MUST break LMS v2 sig! */
        flags = test_read_u32_le(g_npkg_buf, 12u);
        flags = (flags & ~S0_NPKG_FLAG_ELF_DYN) | S0_NPKG_FLAG_ELF_EXEC;
        test_write_u32_le(g_npkg_buf + 12u, flags);
        s0_blake3_256(g_npkg_buf, S0_NPKG_HEADER_HASH_COVERED, hdr_b3);
        memcpy(g_npkg_buf + 480u, hdr_b3, 32u);
        check_eq_int(s0_verify_npkg_container(g_npkg_buf, flen, &auth, 0),
                     S0_ERR_NPKG_LMS_SIGNATURE_INVALID,
                     "npkg_v1_lms_v2_rejects_elf_kind_tamper");

        /* Reload fixture and set PF_W | PF_X on first PT_LOAD -> S0_ERR_ELF_WX_VIOLATION */
        check_cond(read_file_into(fix_path, g_npkg_buf, sizeof(g_npkg_buf), &flen),
                   "reload_v1_single_isa_for_wx");
        pay_off = (s0_usize)test_read_u32_le(g_npkg_buf, 176u);
        e_phoff = (s0_usize)test_read_u32_le(g_npkg_buf, pay_off + 32u);
        /* Set PF_R | PF_W | PF_X (7) on PHDR[0] (PT_LOAD) and reseal outer hashes */
        test_write_u32_le(g_npkg_buf + pay_off + e_phoff + 4u, 7u);
        rehash_outer_payload_and_header(g_npkg_buf);
        check_eq_int(s0_verify_npkg_structural(g_npkg_buf, flen, 1, 0),
                     S0_ERR_ELF_WX_VIOLATION,
                     "npkg_elf64_wx_pt_load_rejected");
    }
}

/* =========================================================================
 * Suite 5: NLD1 Binary Merkle-Delta Positive & 22 Adversarial Negative Controls
 * ========================================================================= */

static s0_nld1_arena g_test_arena;

typedef struct {
    s0_u8    buf[8192];
    s0_usize len;
} nld1_builder;

static void nb_init(nld1_builder *b) {
    memset(b->buf, 0, S0_NLD1_HEADER_BYTES);
    b->buf[0] = 'N';
    b->buf[1] = 'L';
    b->buf[2] = 'D';
    b->buf[3] = '1';
    b->buf[4] = 1u;
    b->buf[5] = 0u;
    b->len = S0_NLD1_HEADER_BYTES;
}

static void nb_u8(nld1_builder *b, s0_u8 v) {
    b->buf[b->len++] = v;
}

static void nb_var_u32(nld1_builder *b, s0_u32 v) {
    for (;;) {
        s0_u8 byte = (s0_u8)(v & 0x7fu);
        v >>= 7u;
        if (v != 0u) {
            nb_u8(b, (s0_u8)(byte | 0x80u));
        } else {
            nb_u8(b, byte);
            break;
        }
    }
}

static void nb_str(nld1_builder *b, const char *s) {
    s0_usize n = (s0_usize)strlen(s);
    nb_var_u32(b, (s0_u32)n);
    memcpy(b->buf + b->len, s, (size_t)n);
    b->len += n;
}

static void nb_finish(
    nld1_builder *b,
    const s0_u8 base_hash[32],
    s0_u32 base_decls,
    s0_u32 delta_decls,
    s0_u32 n_str,
    s0_u32 n_name,
    s0_u32 n_lvl,
    s0_u32 n_expr
) {
    memcpy(b->buf + 8u, base_hash, 32u);
    test_write_u32_le(b->buf + 40u, base_decls);
    test_write_u32_le(b->buf + 44u, delta_decls);
    test_write_u32_le(b->buf + 48u, n_str);
    test_write_u32_le(b->buf + 52u, n_name);
    test_write_u32_le(b->buf + 56u, n_lvl);
    test_write_u32_le(b->buf + 60u, n_expr);
    (void)s0_nld1_seal_digest(b->buf, b->len, 0);
}

/* Real Lean 4.35.0 NLD1 export (58 decls, 16 thms, 4653 bytes) */
static const s0_u8 k_real_lean435_cic_nld1[4653] = {
    0x4eu, 0x4cu, 0x44u, 0x31u, 0x01u, 0x00u, 0x00u, 0x00u, 0xb2u, 0x3cu, 0x28u, 0x40u, 0xb9u, 0x9cu, 0x97u, 0xd9u,
    0xfeu, 0x80u, 0x98u, 0x36u, 0x8du, 0x8cu, 0x5au, 0xf4u, 0xc2u, 0x32u, 0xe3u, 0x19u, 0x26u, 0x21u, 0xdbu, 0x40u,
    0xb1u, 0x0bu, 0x6au, 0xb1u, 0xe1u, 0xc7u, 0xa8u, 0xd6u, 0x01u, 0x00u, 0x00u, 0x00u, 0x3au, 0x00u, 0x00u, 0x00u,
    0x55u, 0x00u, 0x00u, 0x00u, 0x80u, 0x00u, 0x00u, 0x00u, 0x05u, 0x00u, 0x00u, 0x00u, 0x72u, 0x02u, 0x00u, 0x00u,
    0x22u, 0x20u, 0xe3u, 0x6bu, 0x14u, 0x87u, 0xd5u, 0x22u, 0xf7u, 0x7bu, 0x88u, 0xacu, 0xa9u, 0xaeu, 0x0au, 0xbfu,
    0xd2u, 0x84u, 0x0au, 0xdeu, 0x09u, 0xc6u, 0xacu, 0xd2u, 0xd6u, 0xe8u, 0xd4u, 0x60u, 0xe3u, 0x1eu, 0xa5u, 0xbcu,
    0x06u, 0x69u, 0x64u, 0x50u, 0x6fu, 0x6cu, 0x79u, 0x01u, 0x75u, 0x02u, 0xceu, 0xb1u, 0x01u, 0x78u, 0x07u, 0x70u,
    0x72u, 0x6fu, 0x70u, 0x5fu, 0x69u, 0x64u, 0x01u, 0x70u, 0x02u, 0x45u, 0x71u, 0x04u, 0x72u, 0x65u, 0x66u, 0x6cu,
    0x03u, 0x75u, 0x5fu, 0x31u, 0x01u, 0x61u, 0x03u, 0x72u, 0x65u, 0x63u, 0x02u, 0x5fu, 0x40u, 0x09u, 0x5fu, 0x69u,
    0x6eu, 0x74u, 0x65u, 0x72u, 0x6eu, 0x61u, 0x6cu, 0x04u, 0x5fu, 0x68u, 0x79u, 0x67u, 0x06u, 0x6du, 0x6fu, 0x74u,
    0x69u, 0x76u, 0x65u, 0x01u, 0x74u, 0x0cu, 0x66u, 0x75u, 0x6eu, 0x5fu, 0x65u, 0x74u, 0x61u, 0x5fu, 0x74u, 0x65u,
    0x73u, 0x74u, 0x02u, 0xceu, 0xb2u, 0x01u, 0x66u, 0x0du, 0x6cu, 0x65u, 0x74u, 0x5fu, 0x62u, 0x65u, 0x74u, 0x61u,
    0x5fu, 0x7au, 0x65u, 0x74u, 0x61u, 0x01u, 0x68u, 0x01u, 0x79u, 0x03u, 0x4eu, 0x61u, 0x74u, 0x04u, 0x7au, 0x65u,
    0x72u, 0x6fu, 0x04u, 0x73u, 0x75u, 0x63u, 0x63u, 0x01u, 0x6eu, 0x04u, 0x6eu, 0x5fu, 0x69u, 0x68u, 0x05u, 0x6du,
    0x79u, 0x41u, 0x64u, 0x64u, 0x01u, 0x62u, 0x0eu, 0x53u, 0x74u, 0x61u, 0x67u, 0x65u, 0x30u, 0x43u, 0x69u, 0x63u,
    0x53u, 0x75u, 0x69u, 0x74u, 0x65u, 0x07u, 0x5fu, 0x68u, 0x79u, 0x67u, 0x43u, 0x74u, 0x78u, 0x02u, 0x69u, 0x68u,
    0x0du, 0x61u, 0x64u, 0x64u, 0x5fu, 0x74u, 0x77u, 0x6fu, 0x5fu, 0x74u, 0x68u, 0x72u, 0x65u, 0x65u, 0x05u, 0x4fu,
    0x66u, 0x4eu, 0x61u, 0x74u, 0x02u, 0x6du, 0x6bu, 0x04u, 0x49u, 0x6eu, 0x69u, 0x74u, 0x07u, 0x50u, 0x72u, 0x65u,
    0x6cu, 0x75u, 0x64u, 0x65u, 0x05u, 0x6fu, 0x66u, 0x4eu, 0x61u, 0x74u, 0x04u, 0x73u, 0x65u, 0x6cu, 0x66u, 0x0cu,
    0x69u, 0x6eu, 0x73u, 0x74u, 0x4fu, 0x66u, 0x4eu, 0x61u, 0x74u, 0x4eu, 0x61u, 0x74u, 0x0bu, 0x6eu, 0x61u, 0x74u,
    0x5fu, 0x6cu, 0x69u, 0x74u, 0x5fu, 0x61u, 0x64u, 0x64u, 0x01u, 0x32u, 0x01u, 0x33u, 0x01u, 0x35u, 0x0bu, 0x65u,
    0x71u, 0x5fu, 0x6bu, 0x5fu, 0x72u, 0x65u, 0x64u, 0x75u, 0x63u, 0x65u, 0x10u, 0x70u, 0x72u, 0x6fu, 0x6fu, 0x66u,
    0x5fu, 0x69u, 0x72u, 0x72u, 0x65u, 0x6cu, 0x5fu, 0x74u, 0x65u, 0x73u, 0x74u, 0x02u, 0x68u, 0x31u, 0x02u, 0x68u,
    0x32u, 0x06u, 0x4du, 0x79u, 0x50u, 0x61u, 0x69u, 0x72u, 0x03u, 0x66u, 0x73u, 0x74u, 0x03u, 0x73u, 0x6eu, 0x64u,
    0x10u, 0x70u, 0x61u, 0x69u, 0x72u, 0x5fu, 0x70u, 0x72u, 0x6fu, 0x6au, 0x5fu, 0x72u, 0x65u, 0x64u, 0x75u, 0x63u,
    0x65u, 0x0du, 0x70u, 0x61u, 0x69u, 0x72u, 0x5fu, 0x65u, 0x74u, 0x61u, 0x5fu, 0x74u, 0x65u, 0x73u, 0x74u, 0x08u,
    0x50u, 0x72u, 0x6fu, 0x70u, 0x50u, 0x61u, 0x69u, 0x72u, 0x04u, 0x6cu, 0x65u, 0x66u, 0x74u, 0x05u, 0x72u, 0x69u,
    0x67u, 0x68u, 0x74u, 0x0du, 0x70u, 0x72u, 0x6fu, 0x70u, 0x70u, 0x61u, 0x69u, 0x72u, 0x5fu, 0x70u, 0x72u, 0x6fu,
    0x6au, 0x04u, 0x51u, 0x75u, 0x6fu, 0x74u, 0x01u, 0x72u, 0x04u, 0x6cu, 0x69u, 0x66u, 0x74u, 0x01u, 0x76u, 0x03u,
    0x69u, 0x6eu, 0x64u, 0x01u, 0x71u, 0x0eu, 0x71u, 0x75u, 0x6fu, 0x74u, 0x5fu, 0x6cu, 0x69u, 0x66u, 0x74u, 0x5fu,
    0x62u, 0x65u, 0x74u, 0x61u, 0x03u, 0x49u, 0x66u, 0x66u, 0x05u, 0x69u, 0x6eu, 0x74u, 0x72u, 0x6fu, 0x02u, 0x6du,
    0x70u, 0x03u, 0x6du, 0x70u, 0x72u, 0x07u, 0x70u, 0x72u, 0x6fu, 0x70u, 0x65u, 0x78u, 0x74u, 0x0bu, 0x70u, 0x72u,
    0x6fu, 0x70u, 0x65u, 0x78u, 0x74u, 0x5fu, 0x75u, 0x73u, 0x65u, 0x05u, 0x73u, 0x6fu, 0x75u, 0x6eu, 0x64u, 0x0eu,
    0x71u, 0x75u, 0x6fu, 0x74u, 0x5fu, 0x73u, 0x6fu, 0x75u, 0x6eu, 0x64u, 0x5fu, 0x75u, 0x73u, 0x65u, 0x08u, 0x4eu,
    0x6fu, 0x6eu, 0x65u, 0x6du, 0x70u, 0x74u, 0x79u, 0x03u, 0x76u, 0x61u, 0x6cu, 0x09u, 0x43u, 0x6cu, 0x61u, 0x73u,
    0x73u, 0x69u, 0x63u, 0x61u, 0x6cu, 0x06u, 0x63u, 0x68u, 0x6fu, 0x69u, 0x63u, 0x65u, 0x0au, 0x63u, 0x68u, 0x6fu,
    0x69u, 0x63u, 0x65u, 0x5fu, 0x75u, 0x73u, 0x65u, 0x04u, 0x45u, 0x76u, 0x65u, 0x6eu, 0x03u, 0x4fu, 0x64u, 0x64u,
    0x08u, 0x6du, 0x6fu, 0x74u, 0x69u, 0x76u, 0x65u, 0x5fu, 0x31u, 0x08u, 0x6du, 0x6fu, 0x74u, 0x69u, 0x76u, 0x65u,
    0x5fu, 0x32u, 0x04u, 0x61u, 0x5fu, 0x69u, 0x68u, 0x08u, 0x65u, 0x76u, 0x65u, 0x6eu, 0x5fu, 0x74u, 0x77u, 0x6fu,
    0x01u, 0x31u, 0x01u, 0x30u, 0x01u, 0x00u, 0x00u, 0x01u, 0x00u, 0x01u, 0x01u, 0x00u, 0x02u, 0x01u, 0x00u, 0x03u,
    0x01u, 0x00u, 0x04u, 0x01u, 0x00u, 0x05u, 0x01u, 0x00u, 0x06u, 0x01u, 0x07u, 0x07u, 0x01u, 0x00u, 0x08u, 0x01u,
    0x00u, 0x09u, 0x01u, 0x07u, 0x0au, 0x01u, 0x0au, 0x0bu, 0x01u, 0x0cu, 0x0cu, 0x01u, 0x0du, 0x0du, 0x02u, 0x0eu,
    0x00u, 0x01u, 0x00u, 0x0eu, 0x01u, 0x00u, 0x0fu, 0x01u, 0x00u, 0x07u, 0x01u, 0x00u, 0x10u, 0x01u, 0x00u, 0x11u,
    0x01u, 0x00u, 0x12u, 0x01u, 0x00u, 0x13u, 0x01u, 0x00u, 0x14u, 0x01u, 0x00u, 0x15u, 0x01u, 0x00u, 0x16u, 0x01u,
    0x19u, 0x17u, 0x01u, 0x19u, 0x18u, 0x01u, 0x00u, 0x19u, 0x01u, 0x19u, 0x0au, 0x01u, 0x00u, 0x17u, 0x01u, 0x00u,
    0x18u, 0x01u, 0x00u, 0x1au, 0x01u, 0x00u, 0x1bu, 0x01u, 0x00u, 0x1cu, 0x01u, 0x04u, 0x0bu, 0x01u, 0x23u, 0x1du,
    0x02u, 0x24u, 0xfau, 0xecu, 0xf6u, 0xd8u, 0x04u, 0x01u, 0x25u, 0x1eu, 0x01u, 0x26u, 0x0du, 0x02u, 0x27u, 0x07u,
    0x02u, 0x27u, 0x0du, 0x01u, 0x00u, 0x1fu, 0x01u, 0x00u, 0x20u, 0x01u, 0x00u, 0x21u, 0x01u, 0x2cu, 0x22u, 0x01u,
    0x23u, 0x23u, 0x01u, 0x2eu, 0x24u, 0x02u, 0x2fu, 0x87u, 0xe3u, 0x9bu, 0xe5u, 0x06u, 0x01u, 0x30u, 0x1eu, 0x01u,
    0x31u, 0x0du, 0x02u, 0x32u, 0x03u, 0x01u, 0x00u, 0x25u, 0x01u, 0x2cu, 0x0au, 0x01u, 0x00u, 0x22u, 0x01u, 0x2cu,
    0x25u, 0x01u, 0x00u, 0x26u, 0x01u, 0x00u, 0x27u, 0x01u, 0x00u, 0x28u, 0x01u, 0x00u, 0x2cu, 0x02u, 0x24u, 0x89u,
    0xcbu, 0xd0u, 0xc2u, 0x0au, 0x01u, 0x3cu, 0x1eu, 0x01u, 0x3du, 0x0du, 0x02u, 0x3eu, 0x0eu, 0x02u, 0x3eu, 0x10u,
    0x01u, 0x00u, 0x2du, 0x01u, 0x00u, 0x2eu, 0x01u, 0x00u, 0x2fu, 0x01u, 0x00u, 0x30u, 0x01u, 0x44u, 0x22u, 0x01u,
    0x00u, 0x31u, 0x01u, 0x00u, 0x32u, 0x01u, 0x44u, 0x0au, 0x01u, 0x44u, 0x31u, 0x01u, 0x00u, 0x33u, 0x01u, 0x44u,
    0x32u, 0x01u, 0x00u, 0x34u, 0x01u, 0x00u, 0x35u, 0x01u, 0x4du, 0x22u, 0x01u, 0x00u, 0x36u, 0x01u, 0x00u, 0x37u,
    0x01u, 0x4du, 0x0au, 0x01u, 0x4du, 0x36u, 0x01u, 0x00u, 0x38u, 0x01u, 0x00u, 0x39u, 0x01u, 0x00u, 0x3au, 0x01u,
    0x54u, 0x22u, 0x01u, 0x54u, 0x3bu, 0x01u, 0x00u, 0x3cu, 0x01u, 0x54u, 0x3du, 0x01u, 0x00u, 0x3eu, 0x01u, 0x00u,
    0x3fu, 0x02u, 0x24u, 0xfeu, 0xb9u, 0xffu, 0x8eu, 0x08u, 0x01u, 0x5cu, 0x1eu, 0x01u, 0x5du, 0x0du, 0x02u, 0x5eu,
    0x1cu, 0x02u, 0x5eu, 0x1eu, 0x01u, 0x00u, 0x40u, 0x01u, 0x61u, 0x41u, 0x01u, 0x00u, 0x42u, 0x01u, 0x00u, 0x43u,
    0x01u, 0x61u, 0x0au, 0x01u, 0x00u, 0x41u, 0x01u, 0x00u, 0x44u, 0x01u, 0x00u, 0x45u, 0x01u, 0x54u, 0x46u, 0x01u,
    0x00u, 0x47u, 0x01u, 0x00u, 0x48u, 0x01u, 0x6bu, 0x41u, 0x01u, 0x00u, 0x49u, 0x01u, 0x6bu, 0x0au, 0x01u, 0x00u,
    0x4au, 0x01u, 0x6fu, 0x4bu, 0x01u, 0x00u, 0x4cu, 0x01u, 0x00u, 0x4du, 0x01u, 0x72u, 0x17u, 0x01u, 0x72u, 0x18u,
    0x01u, 0x00u, 0x4eu, 0x01u, 0x75u, 0x18u, 0x01u, 0x75u, 0x0au, 0x01u, 0x00u, 0x4fu, 0x01u, 0x00u, 0x50u, 0x01u,
    0x00u, 0x51u, 0x01u, 0x7au, 0x0bu, 0x01u, 0x7bu, 0x0cu, 0x01u, 0x7cu, 0x0du, 0x02u, 0x7du, 0x00u, 0x01u, 0x72u,
    0x0au, 0x01u, 0x00u, 0x52u, 0x04u, 0x02u, 0x04u, 0x09u, 0x01u, 0x00u, 0x01u, 0x01u, 0x04u, 0x58u, 0x01u, 0x01u,
    0x00u, 0x00u, 0x00u, 0x01u, 0x05u, 0x04u, 0x00u, 0x01u, 0x02u, 0x05u, 0x03u, 0x00u, 0x00u, 0x03u, 0x04u, 0x04u,
    0x00u, 0x01u, 0x01u, 0x04u, 0x03u, 0x00u, 0x00u, 0x05u, 0x01u, 0x00u, 0x05u, 0x06u, 0x00u, 0x07u, 0x03u, 0x04u,
    0x06u, 0x00u, 0x07u, 0x05u, 0x01u, 0x02u, 0x02u, 0x07u, 0x01u, 0x02u, 0x03u, 0x0bu, 0x02u, 0x03u, 0x0cu, 0x01u,
    0x03u, 0x0du, 0x01u, 0x05u, 0x0au, 0x00u, 0x01u, 0x0eu, 0x05u, 0x03u, 0x01u, 0x0au, 0x0fu, 0x00u, 0x02u, 0x03u,
    0x0bu, 0x11u, 0x03u, 0x12u, 0x02u, 0x03u, 0x13u, 0x01u, 0x05u, 0x11u, 0x00u, 0x14u, 0x00u, 0x05u, 0x0fu, 0x00u,
    0x02u, 0x15u, 0x03u, 0x01u, 0x02u, 0x02u, 0x08u, 0x01u, 0x02u, 0x03u, 0x18u, 0x11u, 0x03u, 0x19u, 0x02u, 0x03u,
    0x17u, 0x1au, 0x00u, 0x03u, 0x00u, 0x04u, 0x03u, 0x0bu, 0x1du, 0x03u, 0x1eu, 0x1cu, 0x03u, 0x1fu, 0x01u, 0x03u,
    0x1cu, 0x02u, 0x03u, 0x21u, 0x01u, 0x05u, 0x11u, 0x00u, 0x20u, 0x22u, 0x05u, 0x0fu, 0x01u, 0x1cu, 0x23u, 0x05u,
    0x12u, 0x00u, 0x1bu, 0x24u, 0x05u, 0x10u, 0x01u, 0x16u, 0x25u, 0x05u, 0x0fu, 0x01u, 0x01u, 0x26u, 0x05u, 0x03u,
    0x01u, 0x0au, 0x27u, 0x04u, 0x12u, 0x00u, 0x1bu, 0x01u, 0x04u, 0x10u, 0x00u, 0x16u, 0x29u, 0x04u, 0x0fu, 0x00u,
    0x01u, 0x2au, 0x04u, 0x03u, 0x01u, 0x0au, 0x2bu, 0x05u, 0x0fu, 0x00u, 0x02u, 0x07u, 0x05u, 0x0fu, 0x00u, 0x01u,
    0x2du, 0x05u, 0x03u, 0x01u, 0x0au, 0x2eu, 0x01u, 0x03u, 0x05u, 0x0fu, 0x00u, 0x02u, 0x02u, 0x02u, 0x07u, 0x01u,
    0x03u, 0x05u, 0x04u, 0x00u, 0x11u, 0x11u, 0x03u, 0x32u, 0x33u, 0x03u, 0x02u, 0x01u, 0x04u, 0x04u, 0x00u, 0x11u,
    0x35u, 0x03u, 0x34u, 0x36u, 0x03u, 0x37u, 0x01u, 0x05u, 0x15u, 0x00u, 0x31u, 0x38u, 0x05u, 0x14u, 0x00u, 0x30u,
    0x39u, 0x05u, 0x03u, 0x00u, 0x30u, 0x3au, 0x02u, 0x08u, 0x01u, 0x03u, 0x03u, 0x3cu, 0x33u, 0x03u, 0x3du, 0x01u,
    0x04u, 0x15u, 0x00u, 0x31u, 0x3eu, 0x04u, 0x14u, 0x00u, 0x30u, 0x3fu, 0x04u, 0x03u, 0x00u, 0x30u, 0x40u, 0x05u,
    0x0fu, 0x00u, 0x02u, 0x11u, 0x04u, 0x04u, 0x00u, 0x02u, 0x01u, 0x06u, 0x18u, 0x00u, 0x11u, 0x17u, 0x01u, 0x06u,
    0x15u, 0x00u, 0x42u, 0x43u, 0x44u, 0x04u, 0x17u, 0x00u, 0x01u, 0x45u, 0x04u, 0x06u, 0x00u, 0x07u, 0x46u, 0x02u,
    0x19u, 0x00u, 0x05u, 0x1cu, 0x00u, 0x48u, 0x48u, 0x05u, 0x11u, 0x00u, 0x48u, 0x00u, 0x02u, 0x1au, 0x00u, 0x03u,
    0x01u, 0x4bu, 0x03u, 0x11u, 0x01u, 0x02u, 0x1bu, 0x00u, 0x03u, 0x4eu, 0x02u, 0x03u, 0x1cu, 0x4fu, 0x05u, 0x20u,
    0x00u, 0x4du, 0x50u, 0x05u, 0x1cu, 0x00u, 0x48u, 0x51u, 0x03u, 0x1cu, 0x01u, 0x05u, 0x11u, 0x00u, 0x48u, 0x53u,
    0x05u, 0x1fu, 0x00u, 0x52u, 0x54u, 0x05u, 0x1eu, 0x00u, 0x4cu, 0x55u, 0x05u, 0x10u, 0x01u, 0x4au, 0x56u, 0x04u,
    0x1fu, 0x00u, 0x52u, 0x02u, 0x04u, 0x1eu, 0x00u, 0x4cu, 0x58u, 0x04u, 0x10u, 0x00u, 0x4au, 0x59u, 0x02u, 0x1du,
    0x01u, 0x01u, 0x03u, 0x5bu, 0x1cu, 0x03u, 0x5cu, 0x11u, 0x03u, 0x5du, 0x02u, 0x03u, 0x5eu, 0x01u, 0x03u, 0x35u,
    0x5fu, 0x04u, 0x1cu, 0x00u, 0x48u, 0x60u, 0x04u, 0x1fu, 0x00u, 0x52u, 0x61u, 0x04u, 0x1eu, 0x00u, 0x4cu, 0x62u,
    0x04u, 0x10u, 0x00u, 0x4au, 0x63u, 0x05u, 0x0au, 0x00u, 0x48u, 0x49u, 0x02u, 0x1du, 0x01u, 0x03u, 0x04u, 0x28u,
    0x00u, 0x48u, 0x48u, 0x03u, 0x66u, 0x67u, 0x03u, 0x68u, 0x02u, 0x03u, 0x4eu, 0x01u, 0x04u, 0x2au, 0x00u, 0x48u,
    0x6au, 0x04u, 0x29u, 0x00u, 0x48u, 0x6bu, 0x03u, 0x69u, 0x6cu, 0x03u, 0x6du, 0x01u, 0x04u, 0x22u, 0x00u, 0x48u,
    0x6eu, 0x04u, 0x0au, 0x00u, 0x48u, 0x6fu, 0x03u, 0x32u, 0x48u, 0x02u, 0x21u, 0x00u, 0x03u, 0x4eu, 0x4bu, 0x03u,
    0x4eu, 0x73u, 0x03u, 0x72u, 0x74u, 0x03u, 0x4eu, 0x74u, 0x03u, 0x75u, 0x76u, 0x03u, 0x71u, 0x77u, 0x03u, 0x4eu,
    0x76u, 0x03u, 0x4eu, 0x79u, 0x03u, 0x78u, 0x7au, 0x03u, 0x3cu, 0x48u, 0x03u, 0x7cu, 0x77u, 0x01u, 0x04u, 0x02u,
    0x2cu, 0x01u, 0x01u, 0x03u, 0x7fu, 0x11u, 0x03u, 0x80u, 0x01u, 0x02u, 0x05u, 0x34u, 0x00u, 0x02u, 0x81u, 0x01u,
    0x05u, 0x33u, 0x01u, 0x48u, 0x82u, 0x01u, 0x05u, 0x03u, 0x01u, 0x7eu, 0x83u, 0x01u, 0x03u, 0x7fu, 0x02u, 0x03u,
    0x85u, 0x01u, 0x01u, 0x05u, 0x11u, 0x00u, 0x86u, 0x01u, 0x0au, 0x02u, 0x2du, 0x01u, 0x01u, 0x03u, 0x88u, 0x01u,
    0x1cu, 0x03u, 0x89u, 0x01u, 0x11u, 0x03u, 0x8au, 0x01u, 0x01u, 0x03u, 0x02u, 0x8bu, 0x01u, 0x05u, 0x34u, 0x00u,
    0x11u, 0x8cu, 0x01u, 0x03u, 0x7fu, 0x1cu, 0x03u, 0x8eu, 0x01u, 0x11u, 0x05u, 0x11u, 0x00u, 0x8fu, 0x01u, 0x4du,
    0x05u, 0x36u, 0x00u, 0x8du, 0x01u, 0x90u, 0x01u, 0x05u, 0x10u, 0x01u, 0x87u, 0x01u, 0x91u, 0x01u, 0x05u, 0x33u,
    0x01u, 0x48u, 0x92u, 0x01u, 0x05u, 0x03u, 0x01u, 0x7eu, 0x93u, 0x01u, 0x04u, 0x34u, 0x00u, 0x1cu, 0x35u, 0x04u,
    0x36u, 0x00u, 0x8du, 0x01u, 0x95u, 0x01u, 0x04u, 0x10u, 0x00u, 0x87u, 0x01u, 0x96u, 0x01u, 0x04u, 0x33u, 0x00u,
    0x48u, 0x97u, 0x01u, 0x04u, 0x03u, 0x00u, 0x7eu, 0x98u, 0x01u, 0x05u, 0x33u, 0x00u, 0x48u, 0x7eu, 0x05u, 0x03u,
    0x00u, 0x7eu, 0x9au, 0x01u, 0x05u, 0x38u, 0x03u, 0x86u, 0x01u, 0x11u, 0x05u, 0x33u, 0x00u, 0x48u, 0x9cu, 0x01u,
    0x05u, 0x03u, 0x01u, 0x7eu, 0x9du, 0x01u, 0x09u, 0x2cu, 0x00u, 0x01u, 0x04u, 0x38u, 0x03u, 0x86u, 0x01u, 0x9fu,
    0x01u, 0x04u, 0x33u, 0x00u, 0x48u, 0xa0u, 0x01u, 0x04u, 0x03u, 0x00u, 0x7eu, 0xa1u, 0x01u, 0x02u, 0x2cu, 0x01u,
    0x00u, 0x03u, 0xa3u, 0x01u, 0x48u, 0x03u, 0xa4u, 0x01u, 0x01u, 0x05u, 0x1cu, 0x00u, 0x48u, 0xa5u, 0x01u, 0x02u,
    0x2du, 0x01u, 0x00u, 0x03u, 0xa7u, 0x01u, 0x48u, 0x03u, 0xa8u, 0x01u, 0x01u, 0x03u, 0xa9u, 0x01u, 0x01u, 0x04u,
    0x1cu, 0x00u, 0x48u, 0xaau, 0x01u, 0x02u, 0x37u, 0x01u, 0x00u, 0x03u, 0xacu, 0x01u, 0x48u, 0x07u, 0x29u, 0x03u,
    0xadu, 0x01u, 0xaeu, 0x01u, 0x02u, 0x39u, 0x00u, 0x03u, 0xb0u, 0x01u, 0xaeu, 0x01u, 0x03u, 0xafu, 0x01u, 0xb1u,
    0x01u, 0x03u, 0x72u, 0xb2u, 0x01u, 0x07u, 0x2au, 0x03u, 0xadu, 0x01u, 0xb4u, 0x01u, 0x03u, 0xb0u, 0x01u, 0xb4u,
    0x01u, 0x03u, 0xb5u, 0x01u, 0xb6u, 0x01u, 0x03u, 0xb3u, 0x01u, 0xb7u, 0x01u, 0x03u, 0x71u, 0xb8u, 0x01u, 0x07u,
    0x2bu, 0x03u, 0xadu, 0x01u, 0xbau, 0x01u, 0x03u, 0xb0u, 0x01u, 0xbau, 0x01u, 0x03u, 0xbbu, 0x01u, 0xbcu, 0x01u,
    0x03u, 0xb9u, 0x01u, 0xbdu, 0x01u, 0x03u, 0x7cu, 0xbdu, 0x01u, 0x03u, 0x71u, 0x01u, 0x03u, 0xc0u, 0x01u, 0x01u,
    0x02u, 0x0bu, 0x02u, 0x03u, 0x03u, 0x03u, 0xc2u, 0x01u, 0x48u, 0x03u, 0xc3u, 0x01u, 0x02u, 0x03u, 0x71u, 0x11u,
    0x03u, 0xc5u, 0x01u, 0x01u, 0x04u, 0x40u, 0x00u, 0xc6u, 0x01u, 0x48u, 0x04u, 0x3fu, 0x00u, 0x48u, 0xc7u, 0x01u,
    0x03u, 0xc4u, 0x01u, 0xc8u, 0x01u, 0x03u, 0xc9u, 0x01u, 0x02u, 0x03u, 0xcau, 0x01u, 0x02u, 0x03u, 0xcbu, 0x01u,
    0x01u, 0x03u, 0x71u, 0xccu, 0x01u, 0x03u, 0xcdu, 0x01u, 0x02u, 0x05u, 0x17u, 0x00u, 0xc1u, 0x01u, 0xceu, 0x01u,
    0x05u, 0x0au, 0x00u, 0x48u, 0xcfu, 0x01u, 0x03u, 0x7cu, 0x02u, 0x04u, 0x17u, 0x00u, 0xc1u, 0x01u, 0xd1u, 0x01u,
    0x04u, 0x0au, 0x00u, 0x48u, 0xd2u, 0x01u, 0x02u, 0x07u, 0x01u, 0x00u, 0x03u, 0xd4u, 0x01u, 0x11u, 0x03u, 0xd5u,
    0x01u, 0x02u, 0x03u, 0xd6u, 0x01u, 0x01u, 0x05u, 0x43u, 0x00u, 0x02u, 0xd7u, 0x01u, 0x05u, 0x42u, 0x00u, 0x01u,
    0xd8u, 0x01u, 0x05u, 0x06u, 0x00u, 0x07u, 0xd9u, 0x01u, 0x02u, 0x08u, 0x01u, 0x00u, 0x03u, 0xdbu, 0x01u, 0x11u,
    0x03u, 0xdcu, 0x01u, 0x02u, 0x04u, 0x43u, 0x00u, 0x02u, 0xddu, 0x01u, 0x04u, 0x42u, 0x00u, 0x01u, 0xdeu, 0x01u,
    0x04u, 0x06u, 0x00u, 0x07u, 0xdfu, 0x01u, 0x02u, 0x44u, 0x00u, 0x03u, 0xe1u, 0x01u, 0x1cu, 0x03u, 0xe2u, 0x01u,
    0x11u, 0x05u, 0x47u, 0x00u, 0x02u, 0xe3u, 0x01u, 0x05u, 0x46u, 0x00u, 0x02u, 0xe4u, 0x01u, 0x05u, 0x14u, 0x01u,
    0x30u, 0xe5u, 0x01u, 0x05u, 0x03u, 0x01u, 0x30u, 0xe6u, 0x01u, 0x03u, 0xe1u, 0x01u, 0x02u, 0x03u, 0xe8u, 0x01u,
    0x01u, 0x05u, 0x11u, 0x00u, 0xe9u, 0x01u, 0x00u, 0x02u, 0x45u, 0x00u, 0x03u, 0xebu, 0x01u, 0x1du, 0x03u, 0xecu,
    0x01u, 0x1cu, 0x03u, 0xedu, 0x01u, 0x02u, 0x03u, 0xeeu, 0x01u, 0x01u, 0x03u, 0x11u, 0xefu, 0x01u, 0x05u, 0x47u,
    0x00u, 0x11u, 0xf0u, 0x01u, 0x05u, 0x46u, 0x00u, 0x11u, 0xf1u, 0x01u, 0x05u, 0x11u, 0x00u, 0xe3u, 0x01u, 0x4du,
    0x05u, 0x36u, 0x00u, 0xf2u, 0x01u, 0xf3u, 0x01u, 0x05u, 0x10u, 0x01u, 0xeau, 0x01u, 0xf4u, 0x01u, 0x05u, 0x14u,
    0x01u, 0x30u, 0xf5u, 0x01u, 0x05u, 0x03u, 0x01u, 0x30u, 0xf6u, 0x01u, 0x03u, 0x11u, 0x02u, 0x03u, 0xf8u, 0x01u,
    0x01u, 0x04u, 0x47u, 0x00u, 0x1cu, 0xf9u, 0x01u, 0x04u, 0x46u, 0x00u, 0x1cu, 0xfau, 0x01u, 0x04u, 0x36u, 0x00u,
    0xf2u, 0x01u, 0xfbu, 0x01u, 0x04u, 0x10u, 0x00u, 0xeau, 0x01u, 0xfcu, 0x01u, 0x04u, 0x14u, 0x00u, 0x30u, 0xfdu,
    0x01u, 0x04u, 0x03u, 0x00u, 0x30u, 0xfeu, 0x01u, 0x05u, 0x14u, 0x00u, 0x30u, 0x30u, 0x05u, 0x03u, 0x00u, 0x30u,
    0x80u, 0x02u, 0x05u, 0x38u, 0x00u, 0xe9u, 0x01u, 0x11u, 0x05u, 0x14u, 0x01u, 0x30u, 0x82u, 0x02u, 0x05u, 0x03u,
    0x01u, 0x30u, 0x83u, 0x02u, 0x09u, 0x44u, 0x00u, 0x01u, 0x04u, 0x38u, 0x00u, 0xe9u, 0x01u, 0x85u, 0x02u, 0x04u,
    0x14u, 0x00u, 0x30u, 0x86u, 0x02u, 0x04u, 0x03u, 0x00u, 0x30u, 0x87u, 0x02u, 0x02u, 0x49u, 0x00u, 0x03u, 0x89u,
    0x02u, 0x48u, 0x03u, 0x8au, 0x02u, 0x48u, 0x03u, 0xebu, 0x01u, 0x48u, 0x03u, 0x8cu, 0x02u, 0x48u, 0x03u, 0x8du,
    0x02u, 0x02u, 0x03u, 0x8eu, 0x02u, 0x01u, 0x03u, 0x8bu, 0x02u, 0x8fu, 0x02u, 0x03u, 0x71u, 0x90u, 0x02u, 0x03u,
    0x91u, 0x02u, 0x02u, 0x05u, 0x22u, 0x00u, 0x48u, 0x92u, 0x02u, 0x05u, 0x0au, 0x00u, 0x48u, 0x93u, 0x02u, 0x04u,
    0x22u, 0x00u, 0x48u, 0xd1u, 0x01u, 0x04u, 0x0au, 0x00u, 0x48u, 0x95u, 0x02u, 0x05u, 0x38u, 0x00u, 0xe9u, 0x01u,
    0x02u, 0x05u, 0x14u, 0x01u, 0x30u, 0x97u, 0x02u, 0x05u, 0x03u, 0x01u, 0x30u, 0x98u, 0x02u, 0x09u, 0x44u, 0x01u,
    0x01u, 0x04u, 0x38u, 0x00u, 0xe9u, 0x01u, 0x9au, 0x02u, 0x04u, 0x14u, 0x00u, 0x30u, 0x9bu, 0x02u, 0x04u, 0x03u,
    0x00u, 0x30u, 0x9cu, 0x02u, 0x03u, 0xe1u, 0x01u, 0x48u, 0x03u, 0x9eu, 0x02u, 0x48u, 0x03u, 0x32u, 0x9fu, 0x02u,
    0x03u, 0x8bu, 0x02u, 0x01u, 0x03u, 0x8du, 0x02u, 0xa1u, 0x02u, 0x02u, 0x4bu, 0x00u, 0x03u, 0xa3u, 0x02u, 0x48u,
    0x03u, 0xa4u, 0x02u, 0x48u, 0x03u, 0xa5u, 0x02u, 0x01u, 0x03u, 0xa2u, 0x02u, 0xa6u, 0x02u, 0x03u, 0xa0u, 0x02u,
    0xa7u, 0x02u, 0x03u, 0xa8u, 0x02u, 0x01u, 0x05u, 0x06u, 0x00u, 0x9fu, 0x02u, 0xa9u, 0x02u, 0x03u, 0x3cu, 0x9fu,
    0x02u, 0x03u, 0xabu, 0x02u, 0x01u, 0x04u, 0x06u, 0x00u, 0x9fu, 0x02u, 0xacu, 0x02u, 0x02u, 0x4du, 0x00u, 0x03u,
    0xaeu, 0x02u, 0x1cu, 0x03u, 0xafu, 0x02u, 0x11u, 0x05u, 0x50u, 0x00u, 0x02u, 0xb0u, 0x02u, 0x05u, 0x4fu, 0x00u,
    0x02u, 0xb1u, 0x02u, 0x05u, 0x22u, 0x01u, 0x07u, 0xb2u, 0x02u, 0x05u, 0x0au, 0x01u, 0x07u, 0xb3u, 0x02u, 0x03u,
    0xaeu, 0x02u, 0x02u, 0x03u, 0xb5u, 0x02u, 0x01u, 0x05u, 0x11u, 0x00u, 0xb6u, 0x02u, 0x00u, 0x02u, 0x4eu, 0x00u,
    0x03u, 0xb8u, 0x02u, 0x1du, 0x03u, 0xb9u, 0x02u, 0x1cu, 0x03u, 0xbau, 0x02u, 0x02u, 0x03u, 0xbbu, 0x02u, 0x01u,
    0x03u, 0x11u, 0xbcu, 0x02u, 0x05u, 0x50u, 0x00u, 0x11u, 0xbdu, 0x02u, 0x05u, 0x4fu, 0x00u, 0x11u, 0xbeu, 0x02u,
    0x05u, 0x11u, 0x00u, 0xb0u, 0x02u, 0x4du, 0x05u, 0x36u, 0x00u, 0xbfu, 0x02u, 0xc0u, 0x02u, 0x05u, 0x10u, 0x01u,
    0xb7u, 0x02u, 0xc1u, 0x02u, 0x05u, 0x22u, 0x01u, 0x07u, 0xc2u, 0x02u, 0x05u, 0x0au, 0x01u, 0x07u, 0xc3u, 0x02u,
    0x04u, 0x36u, 0x00u, 0xbfu, 0x02u, 0xfbu, 0x01u, 0x04u, 0x10u, 0x00u, 0xb7u, 0x02u, 0xc5u, 0x02u, 0x04u, 0x22u,
    0x00u, 0x07u, 0xc6u, 0x02u, 0x04u, 0x0au, 0x00u, 0x07u, 0xc7u, 0x02u, 0x05u, 0x22u, 0x00u, 0x07u, 0x07u, 0x05u,
    0x0au, 0x00u, 0x07u, 0xc9u, 0x02u, 0x05u, 0x38u, 0x00u, 0xb6u, 0x02u, 0x11u, 0x05u, 0x22u, 0x01u, 0x07u, 0xcbu,
    0x02u, 0x05u, 0x0au, 0x01u, 0x07u, 0xccu, 0x02u, 0x09u, 0x4du, 0x00u, 0x01u, 0x04u, 0x38u, 0x00u, 0xb6u, 0x02u,
    0xceu, 0x02u, 0x04u, 0x22u, 0x00u, 0x07u, 0xcfu, 0x02u, 0x04u, 0x0au, 0x00u, 0x07u, 0xd0u, 0x02u, 0x02u, 0x52u,
    0x00u, 0x03u, 0xd2u, 0x02u, 0x11u, 0x03u, 0xd3u, 0x02u, 0x02u, 0x03u, 0xd4u, 0x02u, 0x01u, 0x04u, 0x17u, 0x00u,
    0xb6u, 0x02u, 0xd5u, 0x02u, 0x04u, 0x22u, 0x00u, 0x07u, 0xd6u, 0x02u, 0x04u, 0x0au, 0x00u, 0x07u, 0xd7u, 0x02u,
    0x05u, 0x55u, 0x00u, 0x2eu, 0x00u, 0x05u, 0x03u, 0x01u, 0x00u, 0xd9u, 0x02u, 0x02u, 0x54u, 0x01u, 0x01u, 0x03u,
    0xdbu, 0x02u, 0x11u, 0x03u, 0xdcu, 0x02u, 0x02u, 0x05u, 0x0au, 0x00u, 0x02u, 0xddu, 0x02u, 0x05u, 0x55u, 0x00u,
    0x2eu, 0xdeu, 0x02u, 0x05u, 0x03u, 0x01u, 0x00u, 0xdfu, 0x02u, 0x01u, 0x05u, 0x05u, 0x0au, 0x00u, 0x11u, 0x02u,
    0x03u, 0x1du, 0x02u, 0x03u, 0xe3u, 0x02u, 0x01u, 0x02u, 0x07u, 0x01u, 0x05u, 0x03u, 0xe5u, 0x02u, 0x1du, 0x03u,
    0x1cu, 0x11u, 0x03u, 0xe6u, 0x02u, 0xe7u, 0x02u, 0x03u, 0xe8u, 0x02u, 0x21u, 0x05u, 0x0au, 0x00u, 0xe4u, 0x02u,
    0xe9u, 0x02u, 0x05u, 0x22u, 0x00u, 0x1du, 0xeau, 0x02u, 0x05u, 0x0au, 0x00u, 0x1cu, 0xebu, 0x02u, 0x03u, 0xdbu,
    0x02u, 0x1du, 0x03u, 0xedu, 0x02u, 0x1cu, 0x05u, 0x0au, 0x00u, 0xeeu, 0x02u, 0x1cu, 0x05u, 0x0au, 0x00u, 0xecu,
    0x02u, 0xefu, 0x02u, 0x05u, 0x15u, 0x00u, 0xe2u, 0x02u, 0xf0u, 0x02u, 0x05u, 0x14u, 0x01u, 0xe1u, 0x02u, 0xf1u,
    0x02u, 0x05u, 0x55u, 0x01u, 0x2eu, 0xf2u, 0x02u, 0x05u, 0x03u, 0x01u, 0x00u, 0xf3u, 0x02u, 0x03u, 0xdbu, 0x02u,
    0x02u, 0x03u, 0xf5u, 0x02u, 0x01u, 0x05u, 0x0au, 0x00u, 0xf6u, 0x02u, 0x07u, 0x02u, 0x56u, 0x01u, 0x01u, 0x03u,
    0xf8u, 0x02u, 0x1cu, 0x03u, 0xf9u, 0x02u, 0x11u, 0x03u, 0xfau, 0x02u, 0x01u, 0x03u, 0x02u, 0xfbu, 0x02u, 0x05u,
    0x0au, 0x00u, 0x11u, 0xfcu, 0x02u, 0x03u, 0xdbu, 0x02u, 0x1cu, 0x03u, 0xfeu, 0x02u, 0x11u, 0x05u, 0x5au, 0x00u,
    0xffu, 0x02u, 0x4du, 0x05u, 0x36u, 0x00u, 0xfdu, 0x02u, 0x80u, 0x03u, 0x05u, 0x14u, 0x01u, 0xf7u, 0x02u, 0x81u,
    0x03u, 0x05u, 0x55u, 0x01u, 0x2eu, 0x82u, 0x03u, 0x05u, 0x03u, 0x01u, 0x00u, 0x83u, 0x03u, 0x02u, 0x57u, 0x02u,
    0x03u, 0x03u, 0x03u, 0x85u, 0x03u, 0x48u, 0x03u, 0x71u, 0x02u, 0x03u, 0x87u, 0x03u, 0x01u, 0x04u, 0x18u, 0x00u,
    0x48u, 0x88u, 0x03u, 0x04u, 0x04u, 0x00u, 0x48u, 0x89u, 0x03u, 0x03u, 0x86u, 0x03u, 0x8au, 0x03u, 0x03u, 0x8bu,
    0x03u, 0x48u, 0x04u, 0x04u, 0x00u, 0x48u, 0x01u, 0x03u, 0x8cu, 0x03u, 0x8du, 0x03u, 0x04u, 0x17u, 0x00u, 0x88u,
    0x03u, 0x01u, 0x04u, 0x60u, 0x00u, 0x48u, 0x8fu, 0x03u, 0x04u, 0x5fu, 0x00u, 0x48u, 0x90u, 0x03u, 0x03u, 0x8eu,
    0x03u, 0x91u, 0x03u, 0x02u, 0x56u, 0x01u, 0x03u, 0x03u, 0x93u, 0x03u, 0x48u, 0x03u, 0x94u, 0x03u, 0x8au, 0x03u,
    0x03u, 0x95u, 0x03u, 0x01u, 0x03u, 0x92u, 0x03u, 0x96u, 0x03u, 0x03u, 0x71u, 0x97u, 0x03u, 0x03u, 0x98u, 0x03u,
    0x01u, 0x05u, 0x0au, 0x00u, 0x48u, 0x99u, 0x03u, 0x03u, 0x7cu, 0x01u, 0x04u, 0x0au, 0x00u, 0x48u, 0x9bu, 0x03u,
    0x05u, 0x0fu, 0x00u, 0x02u, 0x1cu, 0x02u, 0x61u, 0x00u, 0x03u, 0x9eu, 0x03u, 0x1cu, 0x03u, 0x9fu, 0x03u, 0x11u,
    0x05u, 0x64u, 0x00u, 0x9du, 0x03u, 0xa0u, 0x03u, 0x05u, 0x63u, 0x00u, 0x31u, 0xa1u, 0x03u, 0x05u, 0x22u, 0x01u,
    0x07u, 0xa2u, 0x03u, 0x05u, 0x0au, 0x01u, 0x07u, 0xa3u, 0x03u, 0x03u, 0x9eu, 0x03u, 0x02u, 0x03u, 0xa5u, 0x03u,
    0x01u, 0x05u, 0x11u, 0x00u, 0xa6u, 0x03u, 0x00u, 0x05u, 0x0fu, 0x00u, 0x11u, 0x1du, 0x02u, 0x62u, 0x00u, 0x03u,
    0xa9u, 0x03u, 0x1du, 0x03u, 0xaau, 0x03u, 0x1cu, 0x03u, 0xabu, 0x03u, 0x02u, 0x03u, 0xacu, 0x03u, 0x01u, 0x03u,
    0x11u, 0xadu, 0x03u, 0x05u, 0x64u, 0x00u, 0xa8u, 0x03u, 0xaeu, 0x03u, 0x05u, 0x63u, 0x00u, 0x33u, 0xafu, 0x03u,
    0x05u, 0x11u, 0x00u, 0xa0u, 0x03u, 0x4du, 0x05u, 0x66u, 0x00u, 0xb0u, 0x03u, 0xb1u, 0x03u, 0x05u, 0x10u, 0x01u,
    0xa7u, 0x03u, 0xb2u, 0x03u, 0x05u, 0x22u, 0x01u, 0x07u, 0xb3u, 0x03u, 0x05u, 0x0au, 0x01u, 0x07u, 0xb4u, 0x03u,
    0x05u, 0x0fu, 0x00u, 0x1cu, 0x1cu, 0x00u, 0x05u, 0x05u, 0x0fu, 0x00u, 0x1cu, 0xb7u, 0x03u, 0x04u, 0x64u, 0x00u,
    0xb8u, 0x03u, 0xf9u, 0x01u, 0x04u, 0x63u, 0x00u, 0xb6u, 0x03u, 0xb9u, 0x03u, 0x04u, 0x66u, 0x00u, 0xb0u, 0x03u,
    0xbau, 0x03u, 0x04u, 0x10u, 0x00u, 0xa7u, 0x03u, 0xbbu, 0x03u, 0x04u, 0x22u, 0x00u, 0x07u, 0xbcu, 0x03u, 0x04u,
    0x0au, 0x00u, 0x07u, 0xbdu, 0x03u, 0x03u, 0x32u, 0x07u, 0x03u, 0xbfu, 0x03u, 0x11u, 0x03u, 0xc0u, 0x03u, 0x02u,
    0x05u, 0x0fu, 0x00u, 0xa6u, 0x03u, 0xc1u, 0x03u, 0x05u, 0x22u, 0x01u, 0x07u, 0xc2u, 0x03u, 0x05u, 0x0au, 0x01u,
    0x07u, 0xc3u, 0x03u, 0x02u, 0x67u, 0x00u, 0x03u, 0xc5u, 0x03u, 0x11u, 0x03u, 0xc6u, 0x03u, 0x02u, 0x03u, 0xc7u,
    0x03u, 0x01u, 0x04u, 0x17u, 0x00u, 0xa6u, 0x03u, 0xc8u, 0x03u, 0x04u, 0x22u, 0x00u, 0x07u, 0xc9u, 0x03u, 0x04u,
    0x0au, 0x00u, 0x07u, 0xcau, 0x03u, 0x02u, 0x07u, 0x01u, 0x01u, 0x03u, 0xccu, 0x03u, 0xeeu, 0x02u, 0x03u, 0xf8u,
    0x02u, 0x1du, 0x03u, 0xceu, 0x03u, 0x1cu, 0x03u, 0xcfu, 0x03u, 0x11u, 0x03u, 0xcdu, 0x03u, 0xd0u, 0x03u, 0x03u,
    0xcfu, 0x03u, 0x02u, 0x03u, 0xd1u, 0x03u, 0xd2u, 0x03u, 0x05u, 0x0fu, 0x00u, 0xf9u, 0x01u, 0xd3u, 0x03u, 0x05u,
    0x22u, 0x01u, 0x11u, 0xd4u, 0x03u, 0x05u, 0x0au, 0x01u, 0x02u, 0xd5u, 0x03u, 0x05u, 0x55u, 0x01u, 0x2eu, 0xd6u,
    0x03u, 0x05u, 0x03u, 0x01u, 0x00u, 0xd7u, 0x03u, 0x02u, 0x54u, 0x01u, 0x03u, 0x03u, 0xd9u, 0x03u, 0x48u, 0x03u,
    0xdau, 0x03u, 0x8au, 0x03u, 0x03u, 0x32u, 0xdbu, 0x03u, 0x03u, 0xdcu, 0x03u, 0x96u, 0x03u, 0x03u, 0xddu, 0x03u,
    0x96u, 0x03u, 0x05u, 0x0au, 0x00u, 0x48u, 0xdeu, 0x03u, 0x02u, 0x69u, 0x01u, 0x03u, 0x03u, 0xe0u, 0x03u, 0x48u,
    0x03u, 0xe1u, 0x03u, 0x8au, 0x03u, 0x03u, 0xe2u, 0x03u, 0x01u, 0x03u, 0xe3u, 0x03u, 0x01u, 0x03u, 0xe4u, 0x03u,
    0x9bu, 0x03u, 0x04u, 0x0au, 0x00u, 0x48u, 0xe5u, 0x03u, 0x02u, 0x6bu, 0x01u, 0x01u, 0x03u, 0xe7u, 0x03u, 0x02u,
    0x05u, 0x6du, 0x00u, 0x01u, 0xe8u, 0x03u, 0x05u, 0x03u, 0x01u, 0x00u, 0xe9u, 0x03u, 0x03u, 0xe7u, 0x03u, 0x01u,
    0x05u, 0x11u, 0x00u, 0xebu, 0x03u, 0x07u, 0x02u, 0x6cu, 0x01u, 0x01u, 0x03u, 0xedu, 0x03u, 0x11u, 0x03u, 0xeeu,
    0x03u, 0x01u, 0x03u, 0x02u, 0xefu, 0x03u, 0x05u, 0x6du, 0x00u, 0x02u, 0xf0u, 0x03u, 0x03u, 0xe7u, 0x03u, 0x11u,
    0x05u, 0x11u, 0x00u, 0xf2u, 0x03u, 0x4du, 0x05u, 0x66u, 0x00u, 0xf1u, 0x03u, 0xf3u, 0x03u, 0x05u, 0x10u, 0x01u,
    0xecu, 0x03u, 0xf4u, 0x03u, 0x05u, 0x03u, 0x01u, 0x00u, 0xf5u, 0x03u, 0x04u, 0x66u, 0x00u, 0xf1u, 0x03u, 0x36u,
    0x04u, 0x10u, 0x00u, 0xecu, 0x03u, 0xf7u, 0x03u, 0x04u, 0x03u, 0x00u, 0x00u, 0xf8u, 0x03u, 0x05u, 0x03u, 0x00u,
    0x00u, 0x07u, 0x05u, 0x0fu, 0x00u, 0xebu, 0x03u, 0x02u, 0x05u, 0x03u, 0x01u, 0x00u, 0xfbu, 0x03u, 0x02u, 0x6bu,
    0x01u, 0x03u, 0x03u, 0xfdu, 0x03u, 0x01u, 0x03u, 0xfdu, 0x03u, 0x02u, 0x05u, 0x17u, 0x00u, 0xfeu, 0x03u, 0xffu,
    0x03u, 0x05u, 0x03u, 0x00u, 0x30u, 0x80u, 0x04u, 0x02u, 0x6cu, 0x01u, 0x03u, 0x03u, 0x82u, 0x04u, 0x02u, 0x02u,
    0x70u, 0x01u, 0x03u, 0x03u, 0x84u, 0x04u, 0x02u, 0x03u, 0x85u, 0x04u, 0x01u, 0x03u, 0x83u, 0x04u, 0x86u, 0x04u,
    0x04u, 0x17u, 0x00u, 0xfeu, 0x03u, 0x87u, 0x04u, 0x04u, 0x03u, 0x00u, 0x30u, 0x88u, 0x04u, 0x02u, 0x72u, 0x00u,
    0x03u, 0x8au, 0x04u, 0x4bu, 0x02u, 0x75u, 0x00u, 0x03u, 0x8cu, 0x04u, 0x01u, 0x03u, 0x8au, 0x04u, 0x4fu, 0x05u,
    0x0fu, 0x00u, 0x8du, 0x04u, 0x8eu, 0x04u, 0x05u, 0x1cu, 0x01u, 0x48u, 0x8fu, 0x04u, 0x03u, 0x8au, 0x04u, 0x01u,
    0x03u, 0x8cu, 0x04u, 0x4fu, 0x05u, 0x0fu, 0x00u, 0x91u, 0x04u, 0x92u, 0x04u, 0x05u, 0x1cu, 0x01u, 0x48u, 0x93u,
    0x04u, 0x05u, 0x11u, 0x00u, 0x91u, 0x04u, 0x07u, 0x05u, 0x0fu, 0x00u, 0x48u, 0x95u, 0x04u, 0x05u, 0x11u, 0x00u,
    0x8du, 0x04u, 0x07u, 0x05u, 0x0fu, 0x00u, 0x48u, 0x97u, 0x04u, 0x03u, 0x02u, 0x4bu, 0x02u, 0x73u, 0x00u, 0x03u,
    0x99u, 0x04u, 0x9au, 0x04u, 0x03u, 0x4eu, 0x11u, 0x03u, 0xb7u, 0x03u, 0x9cu, 0x04u, 0x02u, 0x74u, 0x00u, 0x03u,
    0x9eu, 0x04u, 0x11u, 0x03u, 0x9fu, 0x04u, 0x02u, 0x03u, 0x9du, 0x04u, 0xa0u, 0x04u, 0x05u, 0x7eu, 0x00u, 0x22u,
    0xa1u, 0x04u, 0x05u, 0x0fu, 0x00u, 0x8du, 0x04u, 0xa2u, 0x04u, 0x05u, 0x1cu, 0x01u, 0x48u, 0xa3u, 0x04u, 0x03u,
    0xb7u, 0x03u, 0x02u, 0x03u, 0xa5u, 0x04u, 0x01u, 0x02u, 0x76u, 0x00u, 0x03u, 0xa7u, 0x04u, 0x11u, 0x03u, 0xa8u,
    0x04u, 0x02u, 0x03u, 0x9du, 0x04u, 0xa9u, 0x04u, 0x05u, 0x7eu, 0x00u, 0xa6u, 0x04u, 0xaau, 0x04u, 0x05u, 0x0fu,
    0x00u, 0x91u, 0x04u, 0xabu, 0x04u, 0x05u, 0x1cu, 0x01u, 0x48u, 0xacu, 0x04u, 0x05u, 0x11u, 0x00u, 0x8du, 0x04u,
    0xa6u, 0x04u, 0x05u, 0x0fu, 0x01u, 0x48u, 0xaeu, 0x04u, 0x05u, 0x1fu, 0x00u, 0xadu, 0x04u, 0xafu, 0x04u, 0x05u,
    0x1fu, 0x00u, 0xa4u, 0x04u, 0xb0u, 0x04u, 0x05u, 0x1eu, 0x00u, 0x9bu, 0x04u, 0xb1u, 0x04u, 0x05u, 0x79u, 0x01u,
    0x98u, 0x04u, 0xb2u, 0x04u, 0x05u, 0x78u, 0x01u, 0x96u, 0x04u, 0xb3u, 0x04u, 0x02u, 0x7fu, 0x00u, 0x00u, 0x06u,
    0x03u, 0xb5u, 0x04u, 0xb6u, 0x04u, 0x03u, 0xb7u, 0x04u, 0xb7u, 0x03u, 0x03u, 0xb8u, 0x04u, 0x1du, 0x03u, 0xb9u,
    0x04u, 0x1cu, 0x03u, 0xbau, 0x04u, 0x11u, 0x03u, 0xbbu, 0x04u, 0x02u, 0x03u, 0xbcu, 0x04u, 0x01u, 0x03u, 0xf9u,
    0x01u, 0xbdu, 0x04u, 0x04u, 0x0fu, 0x00u, 0x91u, 0x04u, 0xbeu, 0x04u, 0x04u, 0x1cu, 0x01u, 0x48u, 0xbfu, 0x04u,
    0x04u, 0x1fu, 0x00u, 0xadu, 0x04u, 0xc0u, 0x04u, 0x04u, 0x1fu, 0x00u, 0xa4u, 0x04u, 0xc1u, 0x04u, 0x04u, 0x1eu,
    0x00u, 0x9bu, 0x04u, 0xc2u, 0x04u, 0x04u, 0x79u, 0x00u, 0x98u, 0x04u, 0xc3u, 0x04u, 0x04u, 0x78u, 0x00u, 0x96u,
    0x04u, 0xc4u, 0x04u, 0x03u, 0xb6u, 0x04u, 0x02u, 0x03u, 0xc6u, 0x04u, 0x01u, 0x05u, 0x11u, 0x00u, 0x91u, 0x04u,
    0xc7u, 0x04u, 0x05u, 0x0fu, 0x01u, 0x48u, 0xc8u, 0x04u, 0x05u, 0x1fu, 0x00u, 0xadu, 0x04u, 0xc9u, 0x04u, 0x05u,
    0x1fu, 0x00u, 0xa4u, 0x04u, 0xcau, 0x04u, 0x05u, 0x1eu, 0x00u, 0x9bu, 0x04u, 0xcbu, 0x04u, 0x05u, 0x79u, 0x01u,
    0x98u, 0x04u, 0xccu, 0x04u, 0x05u, 0x78u, 0x01u, 0x96u, 0x04u, 0xcdu, 0x04u, 0x04u, 0x1fu, 0x00u, 0xadu, 0x04u,
    0x11u, 0x04u, 0x1fu, 0x00u, 0xa4u, 0x04u, 0xcfu, 0x04u, 0x04u, 0x1eu, 0x00u, 0x9bu, 0x04u, 0xd0u, 0x04u, 0x04u,
    0x79u, 0x00u, 0x98u, 0x04u, 0xd1u, 0x04u, 0x04u, 0x78u, 0x00u, 0x96u, 0x04u, 0xd2u, 0x04u, 0x02u, 0x77u, 0x00u,
    0x03u, 0xd4u, 0x04u, 0xb6u, 0x04u, 0x03u, 0xd5u, 0x04u, 0xb7u, 0x03u, 0x03u, 0xd6u, 0x04u, 0x1du, 0x03u, 0xd7u,
    0x04u, 0x1cu, 0x03u, 0xd8u, 0x04u, 0x11u, 0x03u, 0xd9u, 0x04u, 0x02u, 0x03u, 0xdau, 0x04u, 0x01u, 0x03u, 0x22u,
    0xdbu, 0x04u, 0x04u, 0x0fu, 0x00u, 0x8du, 0x04u, 0xdcu, 0x04u, 0x04u, 0x1cu, 0x01u, 0x48u, 0xddu, 0x04u, 0x04u,
    0x1fu, 0x00u, 0xadu, 0x04u, 0xdeu, 0x04u, 0x04u, 0x1fu, 0x00u, 0xa4u, 0x04u, 0xdfu, 0x04u, 0x04u, 0x1eu, 0x00u,
    0x9bu, 0x04u, 0xe0u, 0x04u, 0x04u, 0x79u, 0x00u, 0x98u, 0x04u, 0xe1u, 0x04u, 0x04u, 0x78u, 0x00u, 0x96u, 0x04u,
    0xe2u, 0x04u, 0x05u, 0x0fu, 0x00u, 0x48u, 0x07u, 0x03u, 0x8au, 0x04u, 0x74u, 0x07u, 0x53u, 0x03u, 0xadu, 0x01u,
    0xe6u, 0x04u, 0x03u, 0xb0u, 0x01u, 0xe6u, 0x04u, 0x03u, 0xe7u, 0x04u, 0xe8u, 0x04u, 0x03u, 0x9eu, 0x04u, 0xe9u,
    0x04u, 0x07u, 0x54u, 0x03u, 0xadu, 0x01u, 0xebu, 0x04u, 0x03u, 0xb0u, 0x01u, 0xebu, 0x04u, 0x03u, 0xecu, 0x04u,
    0xedu, 0x04u, 0x03u, 0xa7u, 0x04u, 0xeeu, 0x04u, 0x03u, 0xefu, 0x04u, 0x9au, 0x04u, 0x03u, 0xeau, 0x04u, 0xf0u,
    0x04u, 0x01u, 0x01u, 0x01u, 0x02u, 0x04u, 0x06u, 0x02u, 0x01u, 0x02u, 0x05u, 0x00u, 0x08u, 0x09u, 0x06u, 0x08u,
    0x01u, 0x09u, 0x10u, 0x07u, 0x00u, 0x02u, 0x00u, 0x07u, 0x0bu, 0x02u, 0x02u, 0x09u, 0x28u, 0x01u, 0x07u, 0x02u,
    0x01u, 0x01u, 0x01u, 0x01u, 0x01u, 0x08u, 0x00u, 0x2cu, 0x05u, 0x07u, 0x01u, 0x09u, 0x2fu, 0x02u, 0x01u, 0x01u,
    0x07u, 0x01u, 0x08u, 0x00u, 0x00u, 0x02u, 0x13u, 0x00u, 0x3bu, 0x41u, 0x02u, 0x16u, 0x00u, 0x08u, 0x47u, 0x06u,
    0x1au, 0x00u, 0x48u, 0x19u, 0x00u, 0x00u, 0x00u, 0x06u, 0x1bu, 0x00u, 0x49u, 0x19u, 0x01u, 0x00u, 0x01u, 0x07u,
    0x1du, 0x01u, 0x02u, 0x57u, 0x01u, 0x19u, 0x00u, 0x00u, 0x01u, 0x02u, 0x00u, 0x02u, 0x1au, 0x00u, 0x5au, 0x1bu,
    0x01u, 0x64u, 0x05u, 0x19u, 0x00u, 0x30u, 0x00u, 0x00u, 0x01u, 0x19u, 0x02u, 0x1au, 0x1bu, 0x01u, 0x00u, 0x01u,
    0x21u, 0x00u, 0x65u, 0x70u, 0x02u, 0x01u, 0x02u, 0x2bu, 0x00u, 0x7bu, 0x7du, 0x06u, 0x2du, 0x01u, 0x02u, 0x84u,
    0x01u, 0x2cu, 0x00u, 0x02u, 0x01u, 0x07u, 0x35u, 0x02u, 0x09u, 0x02u, 0x94u, 0x01u, 0x01u, 0x2cu, 0x02u, 0x00u,
    0x01u, 0x01u, 0x00u, 0x01u, 0x2du, 0x01u, 0x99u, 0x01u, 0x05u, 0x2cu, 0x01u, 0x02u, 0x9bu, 0x01u, 0x02u, 0x00u,
    0x01u, 0x2cu, 0x01u, 0x2du, 0x00u, 0x00u, 0x01u, 0x37u, 0x01u, 0x02u, 0x9eu, 0x01u, 0xa2u, 0x01u, 0x01u, 0x01u,
    0x39u, 0x00u, 0xa6u, 0x01u, 0xabu, 0x01u, 0x02u, 0x01u, 0x02u, 0x3au, 0x00u, 0xbeu, 0x01u, 0xbfu, 0x01u, 0x02u,
    0x3bu, 0x00u, 0xd0u, 0x01u, 0xd3u, 0x01u, 0x02u, 0x41u, 0x00u, 0xdau, 0x01u, 0xe0u, 0x01u, 0x06u, 0x45u, 0x00u,
    0xe7u, 0x01u, 0x44u, 0x00u, 0x02u, 0x02u, 0x07u, 0x48u, 0x01u, 0x02u, 0xf7u, 0x01u, 0x01u, 0x44u, 0x02u, 0x00u,
    0x01u, 0x01u, 0x00u, 0x01u, 0x45u, 0x02u, 0xffu, 0x01u, 0x05u, 0x44u, 0x00u, 0x81u, 0x02u, 0x02u, 0x00u, 0x01u,
    0x44u, 0x01u, 0x45u, 0x00u, 0x00u, 0x01u, 0x49u, 0x00u, 0x84u, 0x02u, 0x88u, 0x02u, 0x01u, 0x02u, 0x4au, 0x00u,
    0x94u, 0x02u, 0x96u, 0x02u, 0x01u, 0x4bu, 0x00u, 0x99u, 0x02u, 0x9du, 0x02u, 0x01u, 0x02u, 0x4cu, 0x00u, 0xaau,
    0x02u, 0xadu, 0x02u, 0x06u, 0x4eu, 0x00u, 0xb4u, 0x02u, 0x4du, 0x00u, 0x02u, 0x02u, 0x07u, 0x51u, 0x01u, 0x02u,
    0xc4u, 0x02u, 0x01u, 0x4du, 0x02u, 0x00u, 0x01u, 0x01u, 0x00u, 0x01u, 0x4eu, 0x02u, 0xc8u, 0x02u, 0x05u, 0x4du,
    0x00u, 0xcau, 0x02u, 0x02u, 0x00u, 0x01u, 0x4du, 0x01u, 0x4eu, 0x00u, 0x00u, 0x02u, 0x52u, 0x00u, 0xcdu, 0x02u,
    0xd1u, 0x02u, 0x02u, 0x53u, 0x00u, 0xcdu, 0x02u, 0xd8u, 0x02u, 0x04u, 0x54u, 0x01u, 0x02u, 0xdau, 0x02u, 0x00u,
    0x04u, 0x56u, 0x01u, 0x02u, 0xe0u, 0x02u, 0x01u, 0x04u, 0x57u, 0x02u, 0x02u, 0x58u, 0xf4u, 0x02u, 0x02u, 0x04u,
    0x59u, 0x01u, 0x02u, 0x84u, 0x03u, 0x03u, 0x02u, 0x5bu, 0x00u, 0x9au, 0x03u, 0x9cu, 0x03u, 0x06u, 0x62u, 0x00u,
    0xa4u, 0x03u, 0x61u, 0x00u, 0x02u, 0x02u, 0x07u, 0x65u, 0x01u, 0x02u, 0xb5u, 0x03u, 0x01u, 0x61u, 0x02u, 0x00u,
    0x01u, 0x01u, 0x00u, 0x01u, 0x62u, 0x02u, 0xbeu, 0x03u, 0x05u, 0x61u, 0x00u, 0xcau, 0x02u, 0x02u, 0x00u, 0x01u,
    0x61u, 0x01u, 0x62u, 0x00u, 0x00u, 0x00u, 0x67u, 0x00u, 0xc4u, 0x03u, 0x02u, 0x68u, 0x00u, 0xc4u, 0x03u, 0xcbu,
    0x03u, 0x00u, 0x69u, 0x01u, 0x02u, 0xd8u, 0x03u, 0x02u, 0x6au, 0x00u, 0xdfu, 0x03u, 0xe6u, 0x03u, 0x06u, 0x6cu,
    0x01u, 0x02u, 0xeau, 0x03u, 0x6bu, 0x00u, 0x01u, 0x01u, 0x07u, 0x6eu, 0x01u, 0x02u, 0xf6u, 0x03u, 0x01u, 0x6bu,
    0x01u, 0x00u, 0x01u, 0x01u, 0x00u, 0x01u, 0x6cu, 0x01u, 0xf9u, 0x03u, 0x05u, 0x6bu, 0x01u, 0x02u, 0xfau, 0x03u,
    0x01u, 0x00u, 0x01u, 0x6bu, 0x01u, 0x6cu, 0x00u, 0x00u, 0x00u, 0x70u, 0x01u, 0x02u, 0xfcu, 0x03u, 0x02u, 0x71u,
    0x00u, 0x81u, 0x04u, 0x89u, 0x04u, 0x06u, 0x73u, 0x00u, 0x8bu, 0x04u, 0x72u, 0x00u, 0x00u, 0x00u, 0x06u, 0x74u,
    0x00u, 0x90u, 0x04u, 0x72u, 0x01u, 0x00u, 0x02u, 0x06u, 0x76u, 0x00u, 0x94u, 0x04u, 0x75u, 0x00u, 0x00u, 0x02u,
    0x07u, 0x77u, 0x00u, 0xb4u, 0x04u, 0x02u, 0x72u, 0x75u, 0x00u, 0x01u, 0x02u, 0x03u, 0x00u, 0x01u, 0x76u, 0x02u,
    0xc5u, 0x04u, 0x07u, 0x7fu, 0x00u, 0xceu, 0x04u, 0x02u, 0x72u, 0x75u, 0x00u, 0x01u, 0x02u, 0x03u, 0x00u, 0x02u,
    0x73u, 0x00u, 0xd3u, 0x04u, 0x74u, 0x02u, 0xe3u, 0x04u, 0x05u, 0x72u, 0x00u, 0xe4u, 0x04u, 0x00u, 0x01u, 0x02u,
    0x72u, 0x75u, 0x02u, 0x73u, 0x74u, 0x01u, 0x00u, 0x05u, 0x75u, 0x00u, 0xe4u, 0x04u, 0x00u, 0x01u, 0x02u, 0x72u,
    0x75u, 0x01u, 0x76u, 0x01u, 0x00u, 0x02u, 0x80u, 0x01u, 0x00u, 0xe5u, 0x04u, 0xf1u, 0x04u
};

/* Build a rich valid NLD1 delta containing all 3 canonical Lean 4.35 permitted axioms
 * (propext, Classical.choice, Quot.sound) + 6 Defs + 16 Thms + Ind/Ctor/Rec/Quot,
 * stamped with the requested base_hash and base_decl_count = 42. */
static void build_valid_nld1(nld1_builder *b, const s0_u8 base_hash[32]) {
    memcpy(b->buf, k_real_lean435_cic_nld1, sizeof(k_real_lean435_cic_nld1));
    b->len = (s0_usize)sizeof(k_real_lean435_cic_nld1);
    memcpy(b->buf + 8u, base_hash, 32u);
    test_write_u32_le(b->buf + 40u, 42u);
    (void)s0_nld1_seal_digest(b->buf, b->len, 0);
}

static void build_single_axiom_nld1(nld1_builder *b, const s0_u8 base_hash[32],
                                    const char *seg1, const char *seg2) {
    nb_init(b);
    if (seg2 == 0) {
        nb_str(b, seg1);
        nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 0u);
        nb_u8(b, S0_NLD1_EXPR_SORT); nb_var_u32(b, 0u);
        nb_u8(b, S0_NLD1_DECL_AXIOM); nb_var_u32(b, 1u); nb_var_u32(b, 0u); nb_var_u32(b, 0u);
        nb_finish(b, base_hash, 1u, 1u, 1u, 1u, 0u, 1u);
    } else {
        nb_str(b, seg1);
        nb_str(b, seg2);
        nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 0u);
        nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 1u); nb_var_u32(b, 1u);
        nb_u8(b, S0_NLD1_EXPR_SORT); nb_var_u32(b, 0u);
        nb_u8(b, S0_NLD1_DECL_AXIOM); nb_var_u32(b, 2u); nb_var_u32(b, 0u); nb_var_u32(b, 0u);
        nb_finish(b, base_hash, 1u, 1u, 2u, 2u, 0u, 1u);
    }
}

static void test_nld1_suite(void) {
    nld1_builder b;
    s0_u8 base_hash[32];
    s0_nld1_policy pol;
    s0_nld1_summary sum;
    int rc;

    s0_blake3_256((const s0_u8 *)"stage0-pinned-base-closure-v1", 29u, base_hash);
    memset(&pol, 0, sizeof(pol));
    pol.pin_base_closure = 1;
    memcpy(pol.expected_base_closure_blake3, base_hash, 32u);
    pol.pin_base_decl_count = 1;
    pol.expected_base_decl_count = 42u;
    pol.reject_unpinned_nested = 1;

    /* Positive: rich valid NLD1 with all 3 permitted axioms */
    build_valid_nld1(&b, base_hash);
    rc = s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, &sum);
    check_eq_int(rc, S0_OK, "nld1_valid_rich_delta");
    check_cond(sum.axiom_count == 3u && sum.def_count == 6u && sum.thm_count == 16u
               && sum.cic_report.checked_decls == 58u,
               "nld1_valid_counts");

    /* Neg 1: 1-bit flip in payload */
    b.buf[b.len - 1u] ^= 0x01u;
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_PAYLOAD_HASH_MISMATCH, "nld1_neg_1bit_payload");
    b.buf[b.len - 1u] ^= 0x01u;

    /* Neg 2: 1-bit flip in header prefix */
    b.buf[12] ^= 0x80u;
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_PAYLOAD_HASH_MISMATCH, "nld1_neg_1bit_header");
    b.buf[12] ^= 0x80u;

    /* Neg 3: wrong pinned base_closure_blake3 */
    pol.expected_base_closure_blake3[0] ^= 0x01u;
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_BASE_CLOSURE_MISMATCH, "nld1_neg_base_hash_mismatch");
    pol.expected_base_closure_blake3[0] ^= 0x01u;

    /* Neg 4: wrong pinned base_decl_count */
    pol.expected_base_decl_count = 43u;
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_BASE_CLOSURE_MISMATCH, "nld1_neg_base_decl_count_mismatch");
    pol.expected_base_decl_count = 42u;

    /* Neg 5: trailing garbage byte with resealed digest */
    b.buf[b.len] = 0x00u;
    (void)s0_nld1_seal_digest(b.buf, b.len + 1u, 0);
    check_eq_int(s0_verify_nld1(b.buf, b.len + 1u, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_TRAILING_BYTES, "nld1_neg_trailing_byte");

    /* Neg 6: truncated payload with resealed digest */
    build_valid_nld1(&b, base_hash);
    (void)s0_nld1_seal_digest(b.buf, b.len - 1u, 0);
    check_eq_int(s0_verify_nld1(b.buf, b.len - 1u, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_TRUNCATED, "nld1_neg_truncated_payload");

    /* Neg 7..10: forged axioms */
    pol.pin_base_decl_count = 0;
    build_single_axiom_nld1(&b, base_hash, "sorryAx", 0);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_forged_sorryAx");

    build_single_axiom_nld1(&b, base_hash, "Lean", "ofReduceBool");
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_forged_ofReduceBool");

    build_single_axiom_nld1(&b, base_hash, "Lean", "trustCompiler");
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_forged_trustCompiler");

    build_single_axiom_nld1(&b, base_hash, "Evil", "Backdoor");
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_forged_custom_axiom");

    /* Neg 11: smuggled sorryAx Const inside Thm value */
    nb_init(&b);
    nb_str(&b, "sorryAx");
    nb_str(&b, "FakeThm");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: sorryAx */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); /* 2: FakeThm */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* Const sorryAx */
    nb_u8(&b, S0_NLD1_DECL_THM); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_finish(&b, base_hash, 1u, 1u, 2u, 2u, 0u, 2u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_smuggled_sorryAx_const");

    /* Neg 12: smuggled Lean.ofReduceBool Const inside Def value */
    nb_init(&b);
    nb_str(&b, "Lean");
    nb_str(&b, "ofReduceBool");
    nb_str(&b, "FakeDef");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: Lean */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 2: Lean.ofReduceBool */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); /* 3: FakeDef */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_u8(&b, 0u);
    nb_finish(&b, base_hash, 1u, 1u, 3u, 3u, 0u, 2u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_smuggled_ofReduceBool_const");

    /* Neg 13: cyclic expr_table (App at index 0 referencing 0) */
    nb_init(&b);
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_finish(&b, base_hash, 0u, 0u, 0u, 0u, 0u, 1u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_INVALID_INDEX, "nld1_neg_cyclic_expr_dag");

    /* Neg 14: cyclic name_table (parent == i) */
    nb_init(&b);
    nb_str(&b, "Loop");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);
    nb_finish(&b, base_hash, 0u, 0u, 1u, 1u, 0u, 0u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_INVALID_INDEX, "nld1_neg_cyclic_name_dag");

    /* Neg 15: cyclic level_table (Succ(1) at index 1) */
    nb_init(&b);
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 1u);
    nb_finish(&b, base_hash, 0u, 0u, 0u, 0u, 1u, 0u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_INVALID_INDEX, "nld1_neg_cyclic_level_dag");

    /* Neg 16: cyclic delta Def declarations (DefA -> DefB -> DefA) */
    nb_init(&b);
    nb_str(&b, "DefA");
    nb_str(&b, "DefB");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: DefA */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); /* 2: DefB */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                     /* 0: Sort 0 */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); /* 1: Const DefB */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 2: Const DefA */
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_u8(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); nb_u8(&b, 0u);
    nb_finish(&b, base_hash, 0u, 2u, 2u, 2u, 0u, 3u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_DECL_CYCLE, "nld1_neg_mutual_def_cycle");

    /* Neg 17: duplicate declaration display name via two distinct name_table indices */
    nb_init(&b);
    nb_str(&b, "Dup");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: Dup */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 2: Dup (alias) */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_u8(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_u8(&b, 0u);
    nb_finish(&b, base_hash, 0u, 2u, 1u, 2u, 0u, 1u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_DUPLICATE_DECL, "nld1_neg_duplicate_decl_collision");

    /* Neg 18: illegal SEG_STR "#123" colliding with SEG_NUM */
    nb_init(&b);
    nb_str(&b, "#123");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_finish(&b, base_hash, 0u, 0u, 1u, 1u, 0u, 0u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_INVALID_UTF8, "nld1_neg_seg_str_hash_digits");

    /* Neg 19: overlong non-canonical LEB128 varint (0x80 0x00 for 0) */
    nb_init(&b);
    nb_u8(&b, 0x80u); nb_u8(&b, 0x00u); /* overlong slen=0 */
    nb_finish(&b, base_hash, 0u, 0u, 1u, 0u, 0u, 0u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_INVALID_TAG, "nld1_neg_overlong_varint");

    /* Neg 20: non-canonical NatLit "00" */
    nb_init(&b);
    nb_str(&b, "00");
    nb_u8(&b, S0_NLD1_EXPR_NAT_LIT); nb_var_u32(&b, 0u);
    nb_finish(&b, base_hash, 0u, 0u, 1u, 0u, 0u, 1u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_INVALID_NAT_LIT, "nld1_neg_noncanonical_natlit");

    /* Neg 21: unpinned num_nested != 0 inductive */
    nb_init(&b);
    nb_str(&b, "NestedInd");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u);
    nb_u8(&b, 0u);
    nb_var_u32(&b, 1u); /* num_nested = 1 -> MUST FAIL */
    nb_finish(&b, base_hash, 0u, 1u, 1u, 1u, 0u, 1u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_UNPINNED_NESTED, "nld1_neg_unpinned_nested");

    /* Neg 22: bad magic, unsupported version, non-zero flags */
    build_valid_nld1(&b, base_hash);
    b.buf[0] = 'X';
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_BAD_MAGIC, "nld1_neg_bad_magic");
    b.buf[0] = 'N';
    b.buf[4] = 2u;
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_UNSUPPORTED_VERSION, "nld1_neg_bad_version");
    b.buf[4] = 1u;
    b.buf[6] = 1u;
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_INVALID_FLAGS, "nld1_neg_nonzero_flags");

    /* Neg 23 (P1-1): forged `axiom propext : False` MUST be rejected! */
    nb_init(&b);
    nb_str(&b, "False");
    nb_str(&b, "propext");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: False */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); /* 2: propext */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 0: Const False */
    nb_u8(&b, S0_NLD1_DECL_AXIOM); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_finish(&b, base_hash, 1u, 1u, 2u, 2u, 0u, 1u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_forged_propext_false");

    /* Neg 24 (P1-1): forged `axiom propext : Sort 0` / `Classical.choice : False` / `Quot.sound : False` */
    build_single_axiom_nld1(&b, base_hash, "propext", 0);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_forged_propext_sort0");
    build_single_axiom_nld1(&b, base_hash, "Classical", "choice");
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_forged_classical_choice");
    build_single_axiom_nld1(&b, base_hash, "Quot", "sound");
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "nld1_neg_forged_quot_sound");

    /* Neg 25 (P1-1): DAG cycle-check alias bypass — self-cycle via aliased name_table entry! */
    nb_init(&b);
    nb_str(&b, "AliasSelf");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: AliasSelf */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 2: AliasSelf (alias) */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                     /* 0: Sort 0 */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); /* 1: Const(alias 2) */
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_u8(&b, 0u);
    nb_finish(&b, base_hash, 0u, 1u, 1u, 2u, 0u, 2u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_DECL_CYCLE, "nld1_neg_alias_self_def_cycle");

    /* Neg 26 (P1-1): DAG cycle-check alias bypass — mutual Def/Thm cycle via aliased dotted name_table entries! */
    nb_init(&b);
    nb_str(&b, "Mod");
    nb_str(&b, "DefA");
    nb_str(&b, "ThmB");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: Mod */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 2: Mod.DefA */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); /* 3: Mod.ThmB */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 4: Mod (alias) */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 4u); nb_var_u32(&b, 1u); /* 5: Mod.DefA (alias) */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 4u); nb_var_u32(&b, 2u); /* 6: Mod.ThmB (alias) */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                     /* 0: Sort 0 */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 6u); nb_var_u32(&b, 0u); /* 1: Const(alias Mod.ThmB) */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 5u); nb_var_u32(&b, 0u); /* 2: Const(alias Mod.DefA) */
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_u8(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_THM); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_finish(&b, base_hash, 0u, 2u, 3u, 6u, 0u, 3u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_DECL_CYCLE, "nld1_neg_alias_mutual_def_thm_cycle");
}

/* =========================================================================
 * Suite 6: Hardened ELF64 W^X, DEV_CI_LMS_PUBKEY_BLAKE3, riscv64 & .npkg v3
 * ========================================================================= */

static void build_min_elf64(
    s0_u8 *buf,
    s0_usize total_len,
    s0_u16 e_type,
    s0_u16 e_machine,
    s0_u32 e_entry_lo,
    int include_gnu_stack,
    s0_u32 gnu_stack_flags,
    int extra_phdr_type,
    int inject_dt_textrel,
    int inject_df_textrel,
    s0_u32 load1_paddr
) {
    s0_u16 phnum = 2u; /* PT_LOAD(RX) + PT_DYNAMIC */
    s0_usize ph_idx = 0u;
    s0_usize dyn_off = 384u;
    memset(buf, 0, (size_t)total_len);
    if (include_gnu_stack) { phnum++; }
    if (extra_phdr_type != 0) { phnum++; }

    buf[0] = 0x7fu; buf[1] = 'E'; buf[2] = 'L'; buf[3] = 'F';
    buf[4] = 2u; /* ELFCLASS64 */
    buf[5] = 1u; /* ELFDATA2LSB */
    buf[6] = 1u; /* EV_CURRENT */
    test_write_u16_le(buf + 16u, e_type);
    test_write_u16_le(buf + 18u, e_machine);
    test_write_u32_le(buf + 20u, 1u);
    test_write_u64_le_u32(buf + 24u, e_entry_lo, 0u);
    test_write_u64_le_u32(buf + 32u, 64u, 0u); /* e_phoff */
    test_write_u16_le(buf + 52u, 64u); /* e_ehsize */
    test_write_u16_le(buf + 54u, 56u); /* e_phentsize */
    test_write_u16_le(buf + 56u, phnum);

    /* PHDR 0: PT_LOAD (PF_R, vaddr=0x0, paddr=0x0, filesz=0x1b0, memsz=0x1b0) */
    {
        s0_usize o = 64u + ph_idx * 56u;
        test_write_u32_le(buf + o, 1u);
        test_write_u32_le(buf + o + 4u, 4u); /* PF_R */
        test_write_u64_le_u32(buf + o + 8u, 0u, 0u);
        test_write_u64_le_u32(buf + o + 16u, 0u, 0u);
        test_write_u64_le_u32(buf + o + 24u, 0u, 0u);
        test_write_u64_le_u32(buf + o + 32u, 0x1b0u, 0u);
        test_write_u64_le_u32(buf + o + 40u, 0x1b0u, 0u);
        test_write_u64_le_u32(buf + o + 48u, 0x1000u, 0u);
        ph_idx++;
    }
    /* PHDR 1: PT_LOAD (PF_R|PF_X, vaddr=0x1000, paddr=load1_paddr, filesz=16, memsz=16) */
    {
        s0_usize o = 64u + ph_idx * 56u;
        test_write_u32_le(buf + o, 1u);
        test_write_u32_le(buf + o + 4u, 5u); /* PF_R | PF_X */
        test_write_u64_le_u32(buf + o + 8u, 0x1c0u, 0u);
        test_write_u64_le_u32(buf + o + 16u, 0x1000u, 0u);
        test_write_u64_le_u32(buf + o + 24u, load1_paddr, 0u);
        test_write_u64_le_u32(buf + o + 32u, 16u, 0u);
        test_write_u64_le_u32(buf + o + 40u, 16u, 0u);
        test_write_u64_le_u32(buf + o + 48u, 0x1000u, 0u);
        ph_idx++;
    }
    /* Optional PT_GNU_STACK */
    if (include_gnu_stack) {
        s0_usize o = 64u + ph_idx * 56u;
        test_write_u32_le(buf + o, 0x6474e551u);
        test_write_u32_le(buf + o + 4u, gnu_stack_flags);
        ph_idx++;
    }
    /* Optional extra PHDR: PT_DYNAMIC (2), PT_INTERP (3), or PT_TLS (7) */
    if (extra_phdr_type != 0) {
        s0_usize o = 64u + ph_idx * 56u;
        test_write_u32_le(buf + o, (s0_u32)extra_phdr_type);
        test_write_u32_le(buf + o + 4u, 4u);
        if (extra_phdr_type == 2) {
            test_write_u64_le_u32(buf + o + 8u, (s0_u32)dyn_off, 0u);
            test_write_u64_le_u32(buf + o + 16u, (s0_u32)dyn_off, 0u);
            test_write_u64_le_u32(buf + o + 24u, (s0_u32)dyn_off, 0u);
            test_write_u64_le_u32(buf + o + 32u, 32u, 0u);
            test_write_u64_le_u32(buf + o + 40u, 32u, 0u);
            if (inject_dt_textrel) {
                test_write_u64_le_u32(buf + dyn_off, 22u, 0u); /* DT_TEXTREL */
                test_write_u64_le_u32(buf + dyn_off + 8u, 0u, 0u);
            } else if (inject_df_textrel) {
                test_write_u64_le_u32(buf + dyn_off, 30u, 0u); /* DT_FLAGS */
                test_write_u64_le_u32(buf + dyn_off + 8u, 4u, 0u); /* DF_TEXTREL */
            } else {
                test_write_u64_le_u32(buf + dyn_off, 11u, 0u); /* DT_SYMENT */
                test_write_u64_le_u32(buf + dyn_off + 8u, 24u, 0u);
            }
            /* DT_NULL at dyn_off + 16 */
        }
        ph_idx++;
    }
}

static void build_simple_thm_nld1(
    nld1_builder *b,
    const s0_u8 base_hash[32],
    const char *mod_seg,
    const char *thm_seg
) {
    /* Well-typed CIC theorem: `mod_seg.thm_seg : ∀ (p : Prop), p → p := λ (p : Prop) (h : p), h` */
    nb_init(b);
    nb_str(b, mod_seg);
    nb_str(b, thm_seg);
    nb_str(b, "p");
    nb_str(b, "h");
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 0u); /* 1: mod_seg */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 1u); nb_var_u32(b, 1u); /* 2: mod_seg.thm_seg */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 2u); /* 3: p */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 3u); /* 4: h */
    nb_u8(b, S0_NLD1_EXPR_SORT); nb_var_u32(b, 0u);                     /* 0: Sort 0 (Prop) */
    nb_u8(b, S0_NLD1_EXPR_BVAR); nb_var_u32(b, 0u);                     /* 1: BVar 0 */
    nb_u8(b, S0_NLD1_EXPR_BVAR); nb_var_u32(b, 1u);                     /* 2: BVar 1 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 4u); nb_u8(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 2u); /* 3: p -> p */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 3u); nb_u8(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 3u); /* 4: ∀ p:Prop, p -> p */
    nb_u8(b, S0_NLD1_EXPR_LAM); nb_var_u32(b, 4u); nb_u8(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 1u);    /* 5: λ h:p, h */
    nb_u8(b, S0_NLD1_EXPR_LAM); nb_var_u32(b, 3u); nb_u8(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 5u);    /* 6: λ p h, h */
    nb_u8(b, S0_NLD1_DECL_THM); nb_var_u32(b, 2u); nb_var_u32(b, 0u); nb_var_u32(b, 4u); nb_var_u32(b, 6u);
    nb_finish(b, base_hash, 10u, 1u, 4u, 4u, 0u, 7u);
}

static void reseal_npkg_v3(s0_u8 *buf) {
    s0_u8 ext_b3[32];
    s0_u8 hdr_b3[32];
    s0_npkg_v3_ext_header_blake3(buf + S0_NPKG_HEADER_SIZE, ext_b3);
    memcpy(buf + 448u, ext_b3, 32u);
    s0_blake3_256(buf, S0_NPKG_HEADER_HASH_COVERED, hdr_b3);
    memcpy(buf + 480u, hdr_b3, 32u);
}

static s0_usize build_fat_v3_x86_and_rv64(
    s0_u8 *out,
    const s0_u8 base_hash[32],
    const nld1_builder *nld_x86,
    const nld1_builder *nld_rv64,
    s0_u16 rv_elf_machine,
    s0_u32 rv_sym_size,
    const char *root_rv_override
) {
    static const s0_u8 magic_v3[8] = { 'N', 'P', 'K', 'G', 3u, 0u, 0u, 0u };
    static const s0_u8 nfat_magic[8] = { 'N', 'F', 'A', 'T', 1u, 0u, 0u, 0u };
    static const s0_u8 nptb_magic[8] = { 'N', 'P', 'T', 'B', 1u, 0u, 0u, 0u };
    s0_u8 elf_x86[512];
    s0_u8 elf_rv64[512];
    s0_usize symtab_off = 576u;
    s0_usize symtab_len = 2u * S0_NPKG_SYMTAB_ENTRY_SIZE; /* 256 */
    s0_usize meta_off = 832u;
    const char *meta_str = "{\"schema\":\"npkg-metadata/v3\"}";
    s0_usize meta_len = (s0_usize)strlen(meta_str);
    s0_usize exec_off = 4096u;
    s0_usize exec_len = 16u; /* 8B x86 + 8B rv64 */
    s0_usize pay_off = 8192u;
    s0_usize nfat_dir_end = S0_NFAT_HEADER_BYTES + 2u * S0_NFAT_RECORD_BYTES; /* 144 */
    s0_usize sl0_off = nfat_dir_end;
    s0_usize sl1_off = sl0_off + 512u;
    s0_usize pay_len = sl1_off + 512u;
    s0_usize pt_off = 12288u;
    s0_usize nptb_dir_end = S0_NPTB_HEADER_BYTES + 2u * S0_NPTB_ENTRY_BYTES; /* 528 */
    s0_usize nld0_off = nptb_dir_end;
    s0_usize nld1_off = (nld0_off + nld_x86->len + 7u) & ~(s0_usize)7u;
    s0_usize pt_len = (nld1_off + nld_rv64->len + 7u) & ~(s0_usize)7u;
    s0_usize total_len = pt_off + pt_len;
    s0_u8 spec_id[32], contract_id[32], abi_id[32];
    s0_u8 digest[32];
    const char *rv_root = (root_rv_override != 0) ? root_rv_override : "Noble.rv_thm";

    memset(out, 0, (size_t)total_len);
    s0_blake3_256((const s0_u8 *)"v3-spec-id", 10u, spec_id);
    s0_blake3_256((const s0_u8 *)"v3-contract-id", 14u, contract_id);
    s0_blake3_256((const s0_u8 *)"v3-abi-id", 9u, abi_id);
    (void)base_hash;

    /* Header [0..576) */
    memcpy(out, magic_v3, 8u);
    test_write_u32_le(out + 8u, S0_NPKG_VERSION_V3);
    test_write_u32_le(out + 12u,
                      S0_NPKG_FLAG_HAS_EXEC_TEXT | S0_NPKG_FLAG_ELF_DYN
                      | S0_NPKG_FLAG_FAT_MULTI_ISA | S0_NPKG_FLAG_HAS_PROOF_TABLE);
    memcpy(out + 16u, spec_id, 32u);
    memcpy(out + 48u, contract_id, 32u);
    memcpy(out + 80u, abi_id, 32u);
    test_write_u64_le_u32(out + 144u, (s0_u32)symtab_off, 0u);
    test_write_u32_le(out + 152u, 2u);
    test_write_u32_le(out + 156u, S0_NPKG_SYMTAB_ENTRY_SIZE);
    test_write_u64_le_u32(out + 160u, (s0_u32)meta_off, 0u);
    test_write_u64_le_u32(out + 168u, (s0_u32)meta_len, 0u);
    test_write_u64_le_u32(out + 176u, (s0_u32)pay_off, 0u);
    test_write_u64_le_u32(out + 184u, (s0_u32)pay_len, 0u);
    test_write_u64_le_u32(out + 192u, (s0_u32)exec_off, 0u);
    test_write_u64_le_u32(out + 200u, (s0_u32)exec_len, 0u);
    test_write_u64_le_u32(out + 240u, (s0_u32)total_len, 0u);

    /* Extension header [512..576) */
    test_write_u64_le_u32(out + 512u, (s0_u32)pt_off, 0u);
    test_write_u64_le_u32(out + 520u, (s0_u32)pt_len, 0u);
    test_write_u32_le(out + 528u, 2u);
    test_write_u32_le(out + 532u, S0_NPTB_ENTRY_BYTES);
    test_write_u32_le(out + 536u, S0_NPKG_V3_DEPTH_SPEC_VERIFIED);
    test_write_u32_le(out + 540u, 0u);

    /* Symtab[0]: noble_add @ x86_64-baseline (off=0, sz=8, stack=64) */
    memcpy(out + symtab_off, "noble_add", 9u);
    test_write_u32_le(out + symtab_off + 64u, 0u);
    test_write_u32_le(out + symtab_off + 68u, 8u);
    test_write_u32_le(out + symtab_off + 72u, 64u);
    memcpy(out + symtab_off + 80u, "x86_64-baseline", 15u);

    /* Symtab[1]: noble_add @ riscv64 (off=8, sz=rv_sym_size, stack=128) */
    memcpy(out + symtab_off + 128u, "noble_add", 9u);
    test_write_u32_le(out + symtab_off + 128u + 64u, 8u);
    test_write_u32_le(out + symtab_off + 128u + 68u, rv_sym_size);
    test_write_u32_le(out + symtab_off + 128u + 72u, 128u);
    memcpy(out + symtab_off + 128u + 80u, "riscv64", 7u);

    /* Metadata */
    memcpy(out + meta_off, meta_str, (size_t)meta_len);

    /* Exec text: 8B x86 + 8B rv64 (ret = 0x00008067) */
    out[exec_off + 0u] = 0x89u; out[exec_off + 1u] = 0xf8u;
    out[exec_off + 2u] = 0x01u; out[exec_off + 3u] = 0xf0u;
    out[exec_off + 4u] = 0xc3u; out[exec_off + 5u] = 0x90u;
    out[exec_off + 6u] = 0x90u; out[exec_off + 7u] = 0x90u;
    out[exec_off + 8u] = 0x33u; out[exec_off + 9u] = 0x05u;
    out[exec_off + 10u] = 0xb5u; out[exec_off + 11u] = 0x00u;
    out[exec_off + 12u] = 0x67u; out[exec_off + 13u] = 0x80u;
    out[exec_off + 14u] = 0x00u; out[exec_off + 15u] = 0x00u;

    /* NFAT payload: x86_64-baseline (isa=3) + riscv64 (isa=6) */
    build_min_elf64(elf_x86, sizeof(elf_x86), 3u, S0_ELF_EM_X86_64, 0x1000u, 1, 6u, 2, 0, 0, 0x1000u);
    build_min_elf64(elf_rv64, sizeof(elf_rv64), 3u, rv_elf_machine, 0x1000u, 1, 6u, 2, 0, 0, 0x1000u);
    memcpy(out + pay_off, nfat_magic, 8u);
    test_write_u32_le(out + pay_off + 8u, 2u);
    test_write_u32_le(out + pay_off + 12u, 0u);
    /* Slice 0: x86_64-baseline */
    test_write_u32_le(out + pay_off + 16u, S0_ISA_WIRE_X86_64_BASELINE);
    test_write_u64_le_u32(out + pay_off + 16u + 8u, (s0_u32)sl0_off, 0u);
    test_write_u64_le_u32(out + pay_off + 16u + 16u, 512u, 0u);
    s0_blake3_256(elf_x86, sizeof(elf_x86), out + pay_off + 16u + 32u);
    memcpy(out + pay_off + sl0_off, elf_x86, sizeof(elf_x86));
    /* Slice 1: riscv64 */
    test_write_u32_le(out + pay_off + 80u, S0_ISA_WIRE_RISCV64);
    test_write_u64_le_u32(out + pay_off + 80u + 8u, (s0_u32)sl1_off, 0u);
    test_write_u64_le_u32(out + pay_off + 80u + 16u, 512u, 0u);
    s0_blake3_256(elf_rv64, sizeof(elf_rv64), out + pay_off + 80u + 32u);
    memcpy(out + pay_off + sl1_off, elf_rv64, sizeof(elf_rv64));

    /* NPTB proof table */
    memcpy(out + pt_off, nptb_magic, 8u);
    test_write_u32_le(out + pt_off + 8u, 2u);
    test_write_u32_le(out + pt_off + 12u, 0u);
    /* Entry 0: x86_64-baseline */
    {
        s0_u8 *e = out + pt_off + S0_NPTB_HEADER_BYTES;
        memcpy(e + 0u, spec_id, 32u);
        memcpy(e + 32u, contract_id, 32u);
        memcpy(e + 64u, abi_id, 32u);
        s0_blake3_256(out + exec_off, 8u, e + 96u);
        s0_blake3_256(nld_x86->buf, nld_x86->len, e + 128u);
        test_write_u64_le_u32(e + 160u, (s0_u32)nld0_off, 0u);
        test_write_u64_le_u32(e + 168u, (s0_u32)nld_x86->len, 0u);
        test_write_u32_le(e + 176u, 64u);
        test_write_u32_le(e + 180u, S0_ISA_WIRE_X86_64_BASELINE);
        test_write_u32_le(e + 184u, S0_NPKG_V3_DEPTH_SPEC_VERIFIED);
        test_write_u32_le(e + 188u, 0u);
        memcpy(e + 192u, "Noble.x86_thm", 13u);
        memcpy(out + pt_off + nld0_off, nld_x86->buf, (size_t)nld_x86->len);
    }
    /* Entry 1: riscv64 */
    {
        s0_u8 *e = out + pt_off + S0_NPTB_HEADER_BYTES + S0_NPTB_ENTRY_BYTES;
        memcpy(e + 0u, spec_id, 32u);
        memcpy(e + 32u, contract_id, 32u);
        memcpy(e + 64u, abi_id, 32u);
        s0_blake3_256(out + exec_off + 8u, (s0_usize)rv_sym_size, e + 96u);
        s0_blake3_256(nld_rv64->buf, nld_rv64->len, e + 128u);
        test_write_u64_le_u32(e + 160u, (s0_u32)nld1_off, 0u);
        test_write_u64_le_u32(e + 168u, (s0_u32)nld_rv64->len, 0u);
        test_write_u32_le(e + 176u, 128u);
        test_write_u32_le(e + 180u, S0_ISA_WIRE_RISCV64);
        test_write_u32_le(e + 184u, S0_NPKG_V3_DEPTH_SPEC_VERIFIED);
        test_write_u32_le(e + 188u, 0u);
        memcpy(e + 192u, rv_root, strlen(rv_root));
        memcpy(out + pt_off + nld1_off, nld_rv64->buf, (size_t)nld_rv64->len);
    }

    /* Section digests */
    s0_blake3_256(out + symtab_off, symtab_len, out + 256u);
    s0_blake3_256(out + meta_off, meta_len, out + 288u);
    s0_blake3_256(out + pay_off, pay_len, digest);
    memcpy(out + 112u, digest, 32u);
    memcpy(out + 320u, digest, 32u);
    s0_blake3_256(out + exec_off, exec_len, out + 352u);
    s0_blake3_256((const s0_u8 *)"", 0u, out + 384u);
    s0_blake3_256((const s0_u8 *)"", 0u, out + 416u);
    s0_blake3_256(out + pt_off, pt_len, out + 544u);

    reseal_npkg_v3(out);
    return total_len;
}

static void test_hardened_elf64_v3_and_devkey(const char *suite_dir) {
    s0_u8 elf[512];
    s0_u8 base_hash[32];
    nld1_builder nld_x86;
    nld1_builder nld_rv64;
    nld1_builder nld_forged_propext;
    s0_usize v3_len;
    s0_npkg_view view;
    s0_npkg_auth auth;
    s0_nld1_policy nld_pol;
    s0_u8 dev_tree_i[16];
    s0_u8 dev_seed[32];
    s0_u8 dev_pk[S0_LMS_PUBKEY_BYTES];
    s0_u8 dev_sig_v3[S0_LMS_H5_SIG_BYTES];
    s0_u8 prod_tree_i[16];
    s0_u8 prod_seed[32];
    s0_u8 prod_pk[S0_LMS_PUBKEY_BYTES];
    s0_u8 prod_sig_v3[S0_LMS_H5_SIG_BYTES];
    s0_u8 nonce[32];
    s0_u8 msg_v3[S0_NPKG_LMS_MSG_V3_LEN];
    unsigned int i;

    (void)suite_dir;

    /* ---- Part A: Hardened ELF64 W^X / PT_GNU_STACK / PT_INTERP / PT_TLS / DT_TEXTREL / ET_EXEC / RISCV ---- */
    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_X86_64, 0x1000u, 1, 6u, 2, 0, 0, 0x1000u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_OK, "elf64_valid_et_dyn_x86_64");

    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_RISCV, 0x1000u, 1, 6u, 2, 0, 0, 0x1000u);
    check_eq_int(s0_verify_elf64_wx_for_isa(elf, sizeof(elf), S0_ELF_EM_RISCV), S0_OK, "elf64_valid_et_dyn_riscv64");
    check_eq_int(s0_verify_elf64_wx_for_isa(elf, sizeof(elf), S0_ELF_EM_X86_64), S0_ERR_ELF_BAD_MACHINE,
                 "elf64_riscv64_rejected_for_x86_64");

    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_RISCV, 0x1002u, 1, 6u, 2, 0, 0, 0x1000u);
    check_eq_int(s0_verify_elf64_wx_for_isa(elf, sizeof(elf), S0_ELF_EM_RISCV), S0_ERR_ELF_BAD_HEADER,
                 "elf64_riscv64_misaligned_entry_rejected");

    build_min_elf64(elf, sizeof(elf), 2u, S0_ELF_EM_X86_64, 0x1000u, 1, 6u, 0, 0, 0, 0x1000u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_OK, "elf64_valid_et_exec_identity_paddr");

    build_min_elf64(elf, sizeof(elf), 2u, S0_ELF_EM_X86_64, 0x1000u, 1, 6u, 0, 0, 0, 0x2000u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_ERR_ELF_PADDR_MISMATCH,
                 "elf64_neg_et_exec_paddr_neq_vaddr");

    /* Pairwise physical overlap on ET_DYN (vaddr 0x1000 disjoint from 0x0..0x1b0, but paddr=0x100 overlaps!) */
    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_X86_64, 0x1000u, 1, 6u, 0, 0, 0, 0x100u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_ERR_ELF_OVERLAP,
                 "elf64_neg_physical_paddr_overlap");

    /* Missing PT_GNU_STACK -> S0_ERR_ELF_MISSING_GNU_STACK */
    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_X86_64, 0x1000u, 0, 0u, 2, 0, 0, 0x1000u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_ERR_ELF_MISSING_GNU_STACK,
                 "elf64_neg_missing_pt_gnu_stack");

    /* Executable PT_GNU_STACK -> S0_ERR_ELF_WX_VIOLATION */
    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_X86_64, 0x1000u, 1, 7u, 2, 0, 0, 0x1000u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_ERR_ELF_WX_VIOLATION,
                 "elf64_neg_exec_pt_gnu_stack");

    /* Forbidden PT_INTERP -> S0_ERR_ELF_FORBIDDEN_PHDR */
    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_X86_64, 0x1000u, 1, 6u, 3, 0, 0, 0x1000u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_ERR_ELF_FORBIDDEN_PHDR,
                 "elf64_neg_pt_interp_forbidden");

    /* Forbidden PT_TLS -> S0_ERR_ELF_FORBIDDEN_PHDR */
    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_X86_64, 0x1000u, 1, 6u, 7, 0, 0, 0x1000u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_ERR_ELF_FORBIDDEN_PHDR,
                 "elf64_neg_pt_tls_forbidden");

    /* Forbidden DT_TEXTREL -> S0_ERR_ELF_FORBIDDEN_DYNAMIC */
    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_X86_64, 0x1000u, 1, 6u, 2, 1, 0, 0x1000u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_ERR_ELF_FORBIDDEN_DYNAMIC,
                 "elf64_neg_dt_textrel_forbidden");

    /* Forbidden DT_FLAGS with DF_TEXTREL -> S0_ERR_ELF_FORBIDDEN_DYNAMIC */
    build_min_elf64(elf, sizeof(elf), 3u, S0_ELF_EM_X86_64, 0x1000u, 1, 6u, 2, 0, 1, 0x1000u);
    check_eq_int(s0_verify_elf64_wx(elf, sizeof(elf)), S0_ERR_ELF_FORBIDDEN_DYNAMIC,
                 "elf64_neg_df_textrel_forbidden");

    /* ---- Part B: .npkg v3 + NPTB + riscv64 + Embedded NLD1 Replay + DEV_CI_LMS_PUBKEY_BLAKE3 ---- */
    s0_blake3_256((const s0_u8 *)"stage0-v3-base-closure", 22u, base_hash);
    build_simple_thm_nld1(&nld_x86, base_hash, "Noble", "x86_thm");
    build_simple_thm_nld1(&nld_rv64, base_hash, "Noble", "rv_thm");

    /* Forged NLD1 containing `axiom propext : False` + target theorem Noble.rv_thm */
    nb_init(&nld_forged_propext);
    nb_str(&nld_forged_propext, "False");
    nb_str(&nld_forged_propext, "propext");
    nb_str(&nld_forged_propext, "Noble");
    nb_str(&nld_forged_propext, "rv_thm");
    nb_u8(&nld_forged_propext, S0_NLD1_NAME_STR); nb_var_u32(&nld_forged_propext, 0u); nb_var_u32(&nld_forged_propext, 0u); /* 1: False */
    nb_u8(&nld_forged_propext, S0_NLD1_NAME_STR); nb_var_u32(&nld_forged_propext, 0u); nb_var_u32(&nld_forged_propext, 1u); /* 2: propext */
    nb_u8(&nld_forged_propext, S0_NLD1_NAME_STR); nb_var_u32(&nld_forged_propext, 0u); nb_var_u32(&nld_forged_propext, 2u); /* 3: Noble */
    nb_u8(&nld_forged_propext, S0_NLD1_NAME_STR); nb_var_u32(&nld_forged_propext, 3u); nb_var_u32(&nld_forged_propext, 3u); /* 4: Noble.rv_thm */
    nb_u8(&nld_forged_propext, S0_NLD1_EXPR_CONST); nb_var_u32(&nld_forged_propext, 1u); nb_var_u32(&nld_forged_propext, 0u); /* 0: False */
    nb_u8(&nld_forged_propext, S0_NLD1_EXPR_CONST); nb_var_u32(&nld_forged_propext, 2u); nb_var_u32(&nld_forged_propext, 0u); /* 1: propext */
    nb_u8(&nld_forged_propext, S0_NLD1_DECL_AXIOM); nb_var_u32(&nld_forged_propext, 2u); nb_var_u32(&nld_forged_propext, 0u); nb_var_u32(&nld_forged_propext, 0u);
    nb_u8(&nld_forged_propext, S0_NLD1_DECL_THM); nb_var_u32(&nld_forged_propext, 4u); nb_var_u32(&nld_forged_propext, 0u); nb_var_u32(&nld_forged_propext, 0u); nb_var_u32(&nld_forged_propext, 1u);
    nb_finish(&nld_forged_propext, base_hash, 10u, 2u, 4u, 4u, 0u, 2u);

    v3_len = build_fat_v3_x86_and_rv64(g_npkg_buf, base_hash, &nld_x86, &nld_rv64, S0_ELF_EM_RISCV, 8u, 0);
    memset(&nld_pol, 0, sizeof(nld_pol));
    nld_pol.pin_base_closure = 1;
    memcpy(nld_pol.expected_base_closure_blake3, base_hash, 32u);
    nld_pol.reject_unpinned_nested = 1;

    memset(&auth, 0, sizeof(auth));
    auth.mode = S0_NPKG_AUTH_V3_PROOF_REPLAY;
    auth.check_elf_wx = 1;
    auth.nld1_policy = &nld_pol;
    auth.nld1_arena = &g_test_arena;
    check_eq_int(s0_verify_npkg_container(g_npkg_buf, v3_len, &auth, &view), S0_OK,
                 "npkg_v3_fat_x86_riscv64_proof_replay_valid");
    check_cond(view.version == S0_NPKG_VERSION_V3 && view.fat_slice_count == 2u
               && view.replayed_nld1_count == 2u, "npkg_v3_view_fields");

    /* Exact DEV_CI_LMS_PUBKEY_BLAKE3 match & fail-closed rejection */
    for (i = 0u; i < 16u; i++) { dev_tree_i[i] = (s0_u8)((i * 11u + 3u) & 0xffu); }
    for (i = 0u; i < 32u; i++) { dev_seed[i] = (s0_u8)((i * 17u + 5u) & 0xffu); }
    memset(nonce, 0x99, 32u);
    test_build_full_lms_h5_tree(dev_tree_i, dev_seed, dev_pk);
    check_cond(s0_is_dev_ci_lms_pubkey(dev_pk, S0_LMS_PUBKEY_BYTES) == 1,
               "dev_ci_lms_pubkey_blake3_exact_match");

    s0_npkg_lms_signing_msg_v3(&view, msg_v3);
    test_lms_sign(5u, dev_tree_i, dev_seed, 0u, nonce, msg_v3, S0_NPKG_LMS_MSG_V3_LEN, dev_sig_v3);

    auth.mode = S0_NPKG_AUTH_LMS_V3;
    auth.pk_bytes = dev_pk;
    auth.pk_len = S0_LMS_PUBKEY_BYTES;
    auth.sig_bytes = dev_sig_v3;
    auth.sig_len = S0_LMS_H5_SIG_BYTES;
    auth.allow_dev_ci_key = 0;
    check_eq_int(s0_verify_npkg_container(g_npkg_buf, v3_len, &auth, 0),
                 S0_ERR_DEV_KEY_FORBIDDEN, "npkg_v3_dev_ci_key_rejected_by_default");

    auth.allow_dev_ci_key = 1;
    check_eq_int(s0_verify_npkg_container(g_npkg_buf, v3_len, &auth, 0),
                 S0_OK, "npkg_v3_dev_ci_key_allowed_with_explicit_opt_in");

    /* Non-dev production key succeeds with allow_dev_ci_key = 0 */
    memset(prod_tree_i, 0x51, 16u);
    memset(prod_seed, 0x73, 32u);
    test_build_lms_tree(5u, prod_tree_i, prod_seed, 2u, prod_pk);
    check_cond(s0_is_dev_ci_lms_pubkey(prod_pk, S0_LMS_PUBKEY_BYTES) == 0, "prod_lms_key_not_dev");
    test_lms_sign(5u, prod_tree_i, prod_seed, 2u, nonce, msg_v3, S0_NPKG_LMS_MSG_V3_LEN, prod_sig_v3);
    auth.pk_bytes = prod_pk;
    auth.sig_bytes = prod_sig_v3;
    auth.allow_dev_ci_key = 0;
    check_eq_int(s0_verify_npkg_container(g_npkg_buf, v3_len, &auth, 0),
                 S0_OK, "npkg_v3_prod_lms_v3_valid");

    /* Neg v3-1: compromised key signing embedded forged `axiom propext : False` MUST STILL FAIL! */
    v3_len = build_fat_v3_x86_and_rv64(g_npkg_buf, base_hash, &nld_x86, &nld_forged_propext,
                                       S0_ELF_EM_RISCV, 8u, 0);
    check_eq_int(s0_verify_npkg_structural(g_npkg_buf, v3_len, 1, &view), S0_OK,
                 "npkg_v3_forged_propext_structural_only");
    s0_npkg_lms_signing_msg_v3(&view, msg_v3);
    test_build_lms_tree(5u, prod_tree_i, prod_seed, 2u, prod_pk);
    test_lms_sign(5u, prod_tree_i, prod_seed, 2u, nonce, msg_v3, S0_NPKG_LMS_MSG_V3_LEN, prod_sig_v3);
    auth.mode = S0_NPKG_AUTH_LMS_V3;
    auth.pk_bytes = prod_pk;
    auth.sig_bytes = prod_sig_v3;
    check_eq_int(s0_verify_npkg_container(g_npkg_buf, v3_len, &auth, 0),
                 S0_ERR_NLD1_FORBIDDEN_AXIOM, "npkg_v3_unconditional_replay_catches_forged_propext");

    /* Neg v3-2: unverified verification_depth != 3 -> S0_ERR_NPKG_V3_UNVERIFIED_DEPTH */
    v3_len = build_fat_v3_x86_and_rv64(g_npkg_buf, base_hash, &nld_x86, &nld_rv64, S0_ELF_EM_RISCV, 8u, 0);
    test_write_u32_le(g_npkg_buf + 536u, 2u);
    reseal_npkg_v3(g_npkg_buf);
    check_eq_int(s0_verify_npkg_structural(g_npkg_buf, v3_len, 1, 0),
                 S0_ERR_NPKG_V3_UNVERIFIED_DEPTH, "npkg_v3_neg_unverified_depth");

    /* Neg v3-3: NPTB stack_bound mismatch vs symtab -> S0_ERR_NPKG_V3_BAD_PROOF_TABLE */
    v3_len = build_fat_v3_x86_and_rv64(g_npkg_buf, base_hash, &nld_x86, &nld_rv64, S0_ELF_EM_RISCV, 8u, 0);
    test_write_u32_le(g_npkg_buf + 12288u + S0_NPTB_HEADER_BYTES + 176u, 999u);
    s0_blake3_256(g_npkg_buf + 12288u, v3_len - 12288u, g_npkg_buf + 544u);
    reseal_npkg_v3(g_npkg_buf);
    check_eq_int(s0_verify_npkg_structural(g_npkg_buf, v3_len, 1, 0),
                 S0_ERR_NPKG_V3_BAD_PROOF_TABLE, "npkg_v3_neg_nptb_stack_mismatch");

    /* Neg v3-4: tampered RX symbol bytes (artifact binding mismatch) -> S0_ERR_NPKG_V3_ARTIFACT_MISMATCH */
    v3_len = build_fat_v3_x86_and_rv64(g_npkg_buf, base_hash, &nld_x86, &nld_rv64, S0_ELF_EM_RISCV, 8u, 0);
    g_npkg_buf[4096u] ^= 0xffu;
    s0_blake3_256(g_npkg_buf + 4096u, 16u, g_npkg_buf + 352u);
    reseal_npkg_v3(g_npkg_buf);
    check_eq_int(s0_verify_npkg_structural(g_npkg_buf, v3_len, 1, 0),
                 S0_ERR_NPKG_V3_ARTIFACT_MISMATCH, "npkg_v3_neg_rx_artifact_binding_mismatch");

    /* Neg v3-5: non-zero byte in NPTB trailing gap -> S0_ERR_NPKG_V3_PROOF_TAMPERED */
    {
        s0_usize pt_len_cur;
        s0_usize new_pt_len;
        s0_usize new_total;
        v3_len = build_fat_v3_x86_and_rv64(g_npkg_buf, base_hash, &nld_x86, &nld_rv64, S0_ELF_EM_RISCV, 8u, 0);
        pt_len_cur = v3_len - 12288u;
        new_pt_len = pt_len_cur + 8u;
        new_total = 12288u + new_pt_len;
        memset(g_npkg_buf + v3_len, 0, 8u);
        g_npkg_buf[v3_len + 3u] = 0x5au; /* non-zero trailing gap byte */
        test_write_u64_le_u32(g_npkg_buf + 240u, (s0_u32)new_total, 0u);
        test_write_u64_le_u32(g_npkg_buf + 520u, (s0_u32)new_pt_len, 0u);
        s0_blake3_256(g_npkg_buf + 12288u, new_pt_len, g_npkg_buf + 544u);
        reseal_npkg_v3(g_npkg_buf);
        check_eq_int(s0_verify_npkg_structural(g_npkg_buf, new_total, 1, 0),
                     S0_ERR_NPKG_V3_PROOF_TAMPERED, "npkg_v3_neg_nptb_padding_tamper");
    }

    /* Neg v3-6: riscv64 symbol size misaligned (6 bytes != multiple of 4) -> S0_ERR_NPKG_UNALIGNED */
    v3_len = build_fat_v3_x86_and_rv64(g_npkg_buf, base_hash, &nld_x86, &nld_rv64, S0_ELF_EM_RISCV, 6u, 0);
    check_eq_int(s0_verify_npkg_structural(g_npkg_buf, v3_len, 1, 0),
                 S0_ERR_NPKG_UNALIGNED, "npkg_v3_neg_riscv64_misaligned_symbol");

    /* Neg v3-7: riscv64 NFAT slice masquerading with EM_X86_64 -> S0_ERR_ELF_BAD_MACHINE */
    v3_len = build_fat_v3_x86_and_rv64(g_npkg_buf, base_hash, &nld_x86, &nld_rv64, S0_ELF_EM_X86_64, 8u, 0);
    check_eq_int(s0_verify_npkg_structural(g_npkg_buf, v3_len, 1, 0),
                 S0_ERR_ELF_BAD_MACHINE, "npkg_v3_neg_riscv64_wrong_e_machine");

    /* Neg v3-8: NPTB target_root does not match any Thm in embedded NLD1 -> S0_ERR_NPKG_V3_MISSING_PROOF */
    v3_len = build_fat_v3_x86_and_rv64(g_npkg_buf, base_hash, &nld_x86, &nld_rv64, S0_ELF_EM_RISCV, 8u, "Noble.wrong_root");
    auth.mode = S0_NPKG_AUTH_V3_PROOF_REPLAY;
    auth.nld1_policy = &nld_pol;
    auth.nld1_arena = &g_test_arena;
    check_eq_int(s0_verify_npkg_container(g_npkg_buf, v3_len, &auth, 0),
                 S0_ERR_NPKG_V3_MISSING_PROOF, "npkg_v3_neg_missing_target_root_thm");
}

/* =========================================================================
 * Suite 7: Full Stage0 CIC Typechecker (Real Lean 4.35 NLD1 + 16 Forged CIC)
 * ========================================================================= */

static void test_stage0_cic_suite(void) {
    nld1_builder b;
    s0_u8 base_hash[32];
    s0_cic_report rep;
    s0_cic_limits lim;
    s0_nld1_policy pol;
    s0_nld1_summary sum;
    int rc;

    s0_blake3_256((const s0_u8 *)"stage0-cic-suite-base", 21u, base_hash);
    memset(&pol, 0, sizeof(pol));
    pol.reject_unpinned_nested = 1;

    /* Pos 1: Real Lean 4.35.0 58-decl NLD1 export covering lambda/Pi/universes/Let/
     * Ind/Ctor/Rec/NatLit/K-like/Prop-irrel/Proj/struct-eta/Quot/propext/Classical.choice/mutual */
    rc = s0_cic_verify_nld1(k_real_lean435_cic_nld1, (s0_usize)sizeof(k_real_lean435_cic_nld1),
                            0, &g_test_arena.cic, &rep);
    check_eq_int(rc, S0_CIC_OK, "cic_pos_real_lean435_standalone");
    check_cond(rep.checked_decls == 58u && rep.checked_theorems == 16u
               && rep.checked_defs == 6u && rep.checked_axioms == 3u
               && rep.checked_quots == 4u && rep.steps_used > 0u,
               "cic_pos_real_lean435_report_counts");

    rc = s0_verify_nld1(k_real_lean435_cic_nld1, (s0_usize)sizeof(k_real_lean435_cic_nld1),
                        &pol, &g_test_arena, &sum);
    check_eq_int(rc, S0_OK, "cic_pos_real_lean435_via_verify_nld1");
    check_cond(sum.cic_report.checked_decls == 58u, "cic_pos_real_lean435_summary_cic");

    /* Neg 1: Type mismatch (∀ p:Prop, p proven by λ p:Prop, p) */
    nb_init(&b);
    nb_str(&b, "BadType"); nb_str(&b, "p");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_DECL_THM); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 3u);
    nb_finish(&b, base_hash, 1u, 1u, 2u, 2u, 0u, 4u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_TYPE_MISMATCH, "cic_neg_01_type_mismatch");

    /* Neg 2: Wrong universe level (Thm with type Sort 1 = Type 0, not Prop) */
    nb_init(&b);
    nb_str(&b, "ThmNotProp");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_THM); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_finish(&b, base_hash, 1u, 1u, 1u, 1u, 1u, 2u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_THEOREM_NOT_PROP, "cic_neg_02_wrong_universe_thm_not_prop");

    /* Neg 3: Ill-typed App (Prop applied to Prop) */
    nb_init(&b);
    nb_str(&b, "BadApp");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_u8(&b, 1u);
    nb_finish(&b, base_hash, 1u, 1u, 1u, 1u, 0u, 2u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_NOT_A_FUNCTION, "cic_neg_03_ill_typed_app");

    /* Neg 4: Ill-typed Lam (domain not a Sort) */
    nb_init(&b);
    nb_str(&b, "BadLam"); nb_str(&b, "x");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 2u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 4u); nb_var_u32(&b, 3u); nb_u8(&b, 1u);
    nb_finish(&b, base_hash, 1u, 1u, 2u, 2u, 0u, 5u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_NOT_A_TYPE, "cic_neg_04_ill_typed_lam_domain_not_sort");

    /* Neg 5: Prop -> Type large-elim forgery (2-ctor Prop inductive BadOr into Sort u) */
    nb_init(&b);
    nb_str(&b, "BadOr"); nb_str(&b, "inl"); nb_str(&b, "inr"); nb_str(&b, "rec");
    nb_str(&b, "u"); nb_str(&b, "m"); nb_str(&b, "t");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: BadOr */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 2: BadOr.inl */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); /* 3: BadOr.inr */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 3u); /* 4: BadOr.rec */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 4u); /* 5: u */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 5u); /* 6: m */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u); /* 7: t */
    nb_u8(&b, S0_NLD1_LVL_PARAM); nb_var_u32(&b, 5u);                    /* lvl 1: u */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                    /* 0: Prop */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);                    /* 1: Sort u */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 2: BadOr */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); /* 3: inl */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); /* 4: inr */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);                    /* 5: #0 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 1u);                    /* 6: #1 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 2u);                    /* 7: #2 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 1u); /* 8 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 5u); nb_var_u32(&b, 3u); /* 9 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 6u); nb_var_u32(&b, 4u); /* 10 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 3u);                    /* 11 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 11u); nb_var_u32(&b, 5u);/* 12 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 12u); /* 13 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 10u); nb_var_u32(&b, 13u); /* 14 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 9u); nb_var_u32(&b, 14u); /* 15 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 6u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 15u); /* 16 */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 10u); nb_var_u32(&b, 6u); /* 17 */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 9u); nb_var_u32(&b, 17u); /* 18 */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 6u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 18u); /* 19 */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 10u); nb_var_u32(&b, 5u); /* 20 */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 9u); nb_var_u32(&b, 20u); /* 21 */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 6u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 21u); /* 22 */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 2u); nb_var_u32(&b, 3u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_REC); nb_var_u32(&b, 4u); nb_var_u32(&b, 1u); nb_var_u32(&b, 5u); nb_var_u32(&b, 16u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 0u);
    nb_var_u32(&b, 2u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 19u);
    nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 22u);
    nb_finish(&b, base_hash, 1u, 4u, 7u, 7u, 1u, 23u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_ILLEGAL_PROP_ELIM, "cic_neg_05_prop_to_type_large_elim_forgery");

    /* Neg 6: sorryAx standalone CIC check */
    build_single_axiom_nld1(&b, base_hash, "sorryAx", 0);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_FORBIDDEN_AXIOM, "cic_neg_06_sorryAx");

    /* Neg 7: forged axiom propext : ∀ p:Prop, p standalone CIC check */
    nb_init(&b);
    nb_str(&b, "propext"); nb_str(&b, "p");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_DECL_AXIOM); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_finish(&b, base_hash, 1u, 1u, 2u, 2u, 0u, 3u);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_FORBIDDEN_AXIOM, "cic_neg_07_forged_propext_false");

    /* Neg 8: Step-budget / fuel exhaustion on real Lean 4.35 suite (max_steps = 50) */
    s0_cic_default_limits(&lim);
    lim.max_steps = 50u;
    pol.cic_limits = &lim;
    check_eq_int(s0_verify_nld1(k_real_lean435_cic_nld1, (s0_usize)sizeof(k_real_lean435_cic_nld1),
                                &pol, &g_test_arena, 0),
                 S0_ERR_CIC_FUEL_EXHAUSTED, "cic_neg_08_step_budget_exhausted");
    pol.cic_limits = 0;

    /* Neg 9: Malformed Proj OOB index */
    nb_init(&b);
    nb_str(&b, "Box1"); nb_str(&b, "mk"); nb_str(&b, "BadProj"); nb_str(&b, "x");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 3u);
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 4u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_PROJ); nb_var_u32(&b, 1u); nb_var_u32(&b, 5u); nb_var_u32(&b, 4u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 4u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 4u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 5u);
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 3u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u); nb_var_u32(&b, 7u); nb_u8(&b, 1u);
    nb_finish(&b, base_hash, 1u, 3u, 4u, 4u, 1u, 8u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_INVALID_PROJ, "cic_neg_09_malformed_proj_oob_index");

    /* Neg 10: Invalid BVar escape */
    nb_init(&b);
    nb_str(&b, "EscBVar");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_u8(&b, 1u);
    nb_finish(&b, base_hash, 1u, 1u, 1u, 1u, 0u, 2u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_UNBOUND_BVAR, "cic_neg_10_invalid_bvar_escape");

    /* Neg 11: Forged Rec rule RHS (swapped minor in MyBool.rec) */
    nb_init(&b);
    nb_str(&b, "MyBool"); nb_str(&b, "ff"); nb_str(&b, "tt"); nb_str(&b, "rec");
    nb_str(&b, "u"); nb_str(&b, "m"); nb_str(&b, "t");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 3u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 4u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 5u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u);
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_LVL_PARAM); nb_var_u32(&b, 5u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 2u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 3u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 5u); nb_var_u32(&b, 3u);
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 6u); nb_var_u32(&b, 4u);
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 7u); nb_var_u32(&b, 5u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 11u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 10u); nb_var_u32(&b, 12u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 9u); nb_var_u32(&b, 13u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 6u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 14u);
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 10u); nb_var_u32(&b, 6u);
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 9u); nb_var_u32(&b, 16u);
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 6u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 17u);
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 2u); nb_var_u32(&b, 3u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_REC); nb_var_u32(&b, 4u); nb_var_u32(&b, 1u); nb_var_u32(&b, 5u); nb_var_u32(&b, 15u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 0u);
    nb_var_u32(&b, 2u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 18u);
    nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 18u);
    nb_finish(&b, base_hash, 1u, 4u, 7u, 7u, 2u, 19u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_INVALID_REC, "cic_neg_11_forged_rec_rule_rhs");

    /* Neg 12: Cyclic Def (standalone CIC cycle detection) */
    nb_init(&b);
    nb_str(&b, "DefA"); nb_str(&b, "DefB");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_u8(&b, 1u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); nb_u8(&b, 1u);
    nb_finish(&b, base_hash, 1u, 2u, 2u, 2u, 0u, 3u);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_CYCLIC_DECL, "cic_neg_12_cyclic_def");

    /* Neg 13: Trailing byte with resealed digest */
    memcpy(b.buf, k_real_lean435_cic_nld1, sizeof(k_real_lean435_cic_nld1));
    b.len = (s0_usize)sizeof(k_real_lean435_cic_nld1);
    b.buf[b.len] = 0x00u;
    (void)s0_nld1_seal_digest(b.buf, b.len + 1u, 0);
    check_eq_int(s0_verify_nld1(b.buf, b.len + 1u, &pol, &g_test_arena, 0),
                 S0_ERR_NLD1_TRAILING_BYTES, "cic_neg_13_trailing_bytes");
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len + 1u, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_WIRE_INVALID, "cic_neg_13_trailing_bytes_standalone");

    /* Neg 14: Non-strictly-positive Ctor `(NegInd -> Prop) -> NegInd` */
    nb_init(&b);
    nb_str(&b, "NegInd"); nb_str(&b, "mk"); nb_str(&b, "x");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 3u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 3u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 1u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 3u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_finish(&b, base_hash, 1u, 2u, 3u, 3u, 0u, 4u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_INVALID_CTOR, "cic_neg_14_non_strictly_positive_ctor");

    /* Neg 15: Illegal Prop-structure projection of non-Prop field */
    nb_init(&b);
    nb_str(&b, "PropWrap"); nb_str(&b, "mk"); nb_str(&b, "Leak"); nb_str(&b, "x");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 3u);
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 4u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_PROJ); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 4u);
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 4u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 4u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 5u);
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 3u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u); nb_var_u32(&b, 7u); nb_u8(&b, 1u);
    nb_finish(&b, base_hash, 1u, 3u, 4u, 4u, 1u, 8u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_ILLEGAL_PROP_ELIM, "cic_neg_15_illegal_prop_struct_proj");

    /* Neg 16: Unbound universe level parameter `u` */
    nb_init(&b);
    nb_str(&b, "UnboundU"); nb_str(&b, "u");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_LVL_PARAM); nb_var_u32(&b, 2u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_u8(&b, 1u);
    nb_finish(&b, base_hash, 1u, 1u, 2u, 2u, 1u, 2u);
    check_eq_int(s0_verify_nld1(b.buf, b.len, &pol, &g_test_arena, 0),
                 S0_ERR_CIC_UNBOUND_LEVEL_PARAM, "cic_neg_16_unbound_level_param");

    /* Neg 17 (CRITICAL-2): `Def F := Bad -> False` <-> `Ind Bad | Bad.mk : F -> Bad` cycle! */
    nb_init(&b);
    nb_str(&b, "False"); nb_str(&b, "Bad"); nb_str(&b, "mk"); nb_str(&b, "F"); nb_str(&b, "x");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: False */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); /* 2: Bad */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 2u); nb_var_u32(&b, 2u); /* 3: Bad.mk */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 3u); /* 4: F */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 4u); /* 5: x */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                                           /* 0: Prop */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);                      /* 1: False */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);                      /* 2: Bad */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 4u); nb_var_u32(&b, 0u);                      /* 3: F */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 5u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 1u); /* 4: Bad -> False */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 5u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 2u); /* 5: F -> Bad */
    /* Decl 0: Ind False : Prop (0 ctors) */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    /* Decl 1: Def F : Prop := Bad -> False */
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 4u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 4u); nb_u8(&b, 1u);
    /* Decl 2: Ind Bad : Prop (ctor Bad.mk) */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 3u); nb_u8(&b, 1u); nb_var_u32(&b, 0u);
    /* Decl 3: Ctor Bad.mk : F -> Bad */
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 5u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_finish(&b, base_hash, 1u, 4u, 5u, 5u, 0u, 6u);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_CYCLIC_DECL, "cic_neg_17_critical2_bad_f_def_ind_cycle");

    /* Neg 18 (CRITICAL-3): 0-field forged `Nonempty` + `Classical.choice` proving `False`! */
    nb_init(&b);
    nb_str(&b, "False"); nb_str(&b, "Nonempty"); nb_str(&b, "intro");
    nb_str(&b, "Classical"); nb_str(&b, "choice"); nb_str(&b, "u");
    nb_str(&b, "a"); nb_str(&b, "forged_false");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: False */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); /* 2: Nonempty */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 2u); nb_var_u32(&b, 2u); /* 3: Nonempty.intro */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 3u); /* 4: Classical */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 4u); nb_var_u32(&b, 4u); /* 5: Classical.choice */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 5u); /* 6: u */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u); /* 7: a */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 7u); /* 8: forged_false */
    nb_u8(&b, S0_NLD1_LVL_PARAM); nb_var_u32(&b, 6u);                                           /* lvl 1: u */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                                           /* 0: Prop */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);                                           /* 1: Sort u */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);                                           /* 2: b0 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 1u);                                           /* 3: b1 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 4: Sort u -> Prop */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 2u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);  /* 5: Nonempty.{u} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 5u); nb_var_u32(&b, 2u);                        /* 6: Nonempty.{u} b0 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); /* 7: ∀ a : Sort u, Nonempty.{u} a (0-field forgery!) */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 6u); nb_var_u32(&b, 3u); /* 8: Nonempty.{u} a -> a */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 8u); /* 9: ∀ a : Sort u, Nonempty.{u} a -> a */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);                      /* 10: False */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);  /* 11: Nonempty.intro.{0} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 11u); nb_var_u32(&b, 10u);                      /* 12: Nonempty.intro.{0} False */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 5u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);  /* 13: Classical.choice.{0} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 13u); nb_var_u32(&b, 10u);                      /* 14: Classical.choice.{0} False */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 14u); nb_var_u32(&b, 12u);                      /* 15: proof of False! */
    /* Decl 0: Ind False : Prop */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    /* Decl 1: Ind Nonempty.{u} : Sort u -> Prop (1 ctor: Nonempty.intro) */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 2u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 4u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 3u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    /* Decl 2: Ctor Nonempty.intro.{u} : ∀ a : Sort u, Nonempty.{u} a (num_fields=0 FORGERY!) */
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 7u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);
    /* Decl 3: Axiom Classical.choice.{u} : ∀ a : Sort u, Nonempty.{u} a -> a */
    nb_u8(&b, S0_NLD1_DECL_AXIOM); nb_var_u32(&b, 5u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 9u);
    /* Decl 4: Thm forged_false : False := Classical.choice.{0} False (Nonempty.intro.{0} False) */
    nb_u8(&b, S0_NLD1_DECL_THM); nb_var_u32(&b, 8u); nb_var_u32(&b, 0u); nb_var_u32(&b, 10u); nb_var_u32(&b, 15u);
    nb_finish(&b, base_hash, 1u, 5u, 8u, 8u, 1u, 16u);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_FORBIDDEN_AXIOM, "cic_neg_18_critical3_forged_nonempty_choice_false");

    /* Neg 19 (CRITICAL-3): Forged 0-field `Ind String : Type | String.mk : String` + StrLit `"pwn"` MUST fail closed! */
    nb_init(&b);
    nb_str(&b, "String"); nb_str(&b, "mk"); nb_str(&b, "pwn"); nb_str(&b, "bad_str");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: String */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 2: String.mk */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 3u); /* 3: bad_str */
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 0u);                     /* lvl 1: 1 */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);                    /* 0: Type 0 */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 1: String */
    nb_u8(&b, S0_NLD1_EXPR_STR_LIT); nb_var_u32(&b, 2u);                 /* 2: "pwn" */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 1u);
    nb_finish(&b, base_hash, 1u, 3u, 4u, 3u, 1u, 3u);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_INVALID_IND, "cic_neg_19_critical3_forged_string_strlit");

    /* Neg 20 (CRITICAL-3): Forged 0-field `Iff` + `propext` MUST fail closed! */
    nb_init(&b);
    nb_str(&b, "Iff"); nb_str(&b, "intro"); nb_str(&b, "Eq"); nb_str(&b, "refl");
    nb_str(&b, "propext"); nb_str(&b, "u"); nb_str(&b, "a"); nb_str(&b, "b");
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: Iff */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 2: Iff.intro */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); /* 3: Eq */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 3u); nb_var_u32(&b, 3u); /* 4: Eq.refl */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 4u); /* 5: propext */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 5u); /* 6: u */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u); /* 7: a */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 7u); /* 8: b */
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 0u);                     /* lvl 1: 1 */
    nb_u8(&b, S0_NLD1_LVL_PARAM); nb_var_u32(&b, 6u);                    /* lvl 2: u */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                    /* 0: Prop */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 2u);                    /* 1: Sort u */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);                    /* 2: b0 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 1u);                    /* 3: b1 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 2u);                    /* 4: b2 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 5: Prop -> Prop */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 5u); /* 6: Prop -> Prop -> Prop */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 7: Iff */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 7u); nb_var_u32(&b, 3u); /* 8: Iff b1 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 8u); nb_var_u32(&b, 2u); /* 9: Iff b1 b0 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 9u); /* 10: ∀ b, Iff a b */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 10u); /* 11: ∀ a b, Iff a b (0-field FORGERY!) */
    /* Canonical Eq + Eq.refl */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); /* 12: α -> Prop */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 12u); /* 13: (a:α) -> α -> Prop */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 13u); /* 14: Eq type */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); /* 15: Eq.{u} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 15u); nb_var_u32(&b, 3u); /* 16: Eq.{u} α */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 16u); nb_var_u32(&b, 2u); /* 17: Eq.{u} α a */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 17u); nb_var_u32(&b, 2u); /* 18: Eq.{u} α a a */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 18u); /* 19 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 19u); /* 20: Eq.refl type */
    /* propext type: ∀ a b : Prop, Iff a b -> Eq.{1} Prop a b */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 21: Eq.{1} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 21u); nb_var_u32(&b, 0u); /* 22: Eq.{1} Prop */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 22u); nb_var_u32(&b, 4u); /* 23: Eq.{1} Prop a */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 23u); nb_var_u32(&b, 3u); /* 24: Eq.{1} Prop a b */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 9u); nb_var_u32(&b, 24u); /* 25 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 25u); /* 26 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 26u); /* 27: propext type */
    /* Decls: forged Iff + forged Iff.intro + canonical Eq + Eq.refl + propext */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 11u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 14u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 3u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 4u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 4u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 20u);
    nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_AXIOM); nb_var_u32(&b, 5u); nb_var_u32(&b, 0u); nb_var_u32(&b, 27u);
    nb_finish(&b, base_hash, 1u, 5u, 8u, 8u, 2u, 28u);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_FORBIDDEN_AXIOM, "cic_neg_20_critical3_forged_iff_propext");

    /* Neg 21 (BLOCKING-1): Zero-axiom False forgery via `String.ofByteArray`:
     *   inductive False : Prop
     *   inductive ByteArray : Type | mk : False -> ByteArray
     *   def ByteArray.IsValidUTF8 (_ : ByteArray) : Prop := False
     *   inductive String : Type | ofByteArray : (b : ByteArray) -> ByteArray.IsValidUTF8 b -> String
     *   theorem forged_false : False := Proj(String, 1, "")
     * MUST fail closed with S0_ERR_CIC_INVALID_IND! */
    nb_init(&b);
    nb_str(&b, "False");         /* 0 */
    nb_str(&b, "ByteArray");     /* 1 */
    nb_str(&b, "mk");            /* 2 */
    nb_str(&b, "IsValidUTF8");   /* 3 */
    nb_str(&b, "String");        /* 4 */
    nb_str(&b, "ofByteArray");   /* 5 */
    nb_str(&b, "forged_false");  /* 6 */
    nb_str(&b, "b");             /* 7 */
    nb_str(&b, "");              /* 8: empty StrLit */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: False */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); /* 2: ByteArray */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 2u); nb_var_u32(&b, 2u); /* 3: ByteArray.mk */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 2u); nb_var_u32(&b, 3u); /* 4: ByteArray.IsValidUTF8 */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 4u); /* 5: String */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 5u); nb_var_u32(&b, 5u); /* 6: String.ofByteArray */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u); /* 7: forged_false */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 7u); /* 8: b */
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 0u);                     /* lvl 1: 1 */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                    /* 0: Prop */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);                    /* 1: Type 0 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);                    /* 2: b0 */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 3: False */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); /* 4: ByteArray */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 4u); nb_var_u32(&b, 0u); /* 5: ByteArray.IsValidUTF8 */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 5u); nb_var_u32(&b, 0u); /* 6: String */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 4u); /* 7: False -> ByteArray */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 4u); nb_var_u32(&b, 0u); /* 8: ByteArray -> Prop */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 4u); nb_var_u32(&b, 3u);    /* 9: fun (_:ByteArray) => False */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 5u); nb_var_u32(&b, 2u); /* 10: ByteArray.IsValidUTF8 b0 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 10u); nb_var_u32(&b, 6u); /* 11: IsValidUTF8 b0 -> String */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 4u); nb_var_u32(&b, 11u); /* 12: String.ofByteArray type */
    nb_u8(&b, S0_NLD1_EXPR_STR_LIT); nb_var_u32(&b, 8u);                 /* 13: "" */
    nb_u8(&b, S0_NLD1_EXPR_PROJ); nb_var_u32(&b, 5u); nb_var_u32(&b, 1u); nb_var_u32(&b, 13u); /* 14: Proj(String, 1, "") */
    /* Decl 0: Ind False : Prop */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    /* Decl 1: Ind ByteArray : Type | ByteArray.mk */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 3u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    /* Decl 2: Ctor ByteArray.mk : False -> ByteArray */
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 7u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    /* Decl 3: Def ByteArray.IsValidUTF8 : ByteArray -> Prop := fun _ => False */
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 4u); nb_var_u32(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 9u); nb_u8(&b, 1u);
    /* Decl 4: Ind String : Type | String.ofByteArray */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 5u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 5u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    /* Decl 5: Ctor String.ofByteArray : (b : ByteArray) -> ByteArray.IsValidUTF8 b -> String */
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 6u); nb_var_u32(&b, 0u); nb_var_u32(&b, 12u);
    nb_var_u32(&b, 5u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    /* Decl 6: Thm forged_false : False := Proj(String, 1, "") */
    nb_u8(&b, S0_NLD1_DECL_THM); nb_var_u32(&b, 7u); nb_var_u32(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 14u);
    nb_finish(&b, base_hash, 1u, 7u, 9u, 8u, 1u, 15u);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_INVALID_IND, "cic_neg_21_critical3_forged_string_of_byte_array_false");

    /* Neg 22 (BLOCKING-2): Forged `def Quot` + `def Quot.mk` + `axiom Quot.sound`:
     *   def Quot.{u} (α : Sort u) (_ : α -> α -> Prop) : Sort u := α
     *   def Quot.mk.{u} (α : Sort u) (_ : α -> α -> Prop) (a : α) : Quot.{u} α r := a
     *   axiom Quot.sound.{u} : ...
     * MUST fail closed with S0_ERR_CIC_FORBIDDEN_AXIOM! */
    nb_init(&b);
    nb_str(&b, "Eq");    /* 0 */
    nb_str(&b, "refl");  /* 1 */
    nb_str(&b, "Quot");  /* 2 */
    nb_str(&b, "mk");    /* 3 */
    nb_str(&b, "sound"); /* 4 */
    nb_str(&b, "u");     /* 5 */
    nb_str(&b, "a");     /* 6 */
    nb_str(&b, "b");     /* 7 */
    nb_str(&b, "r");     /* 8 */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); /* 1: Eq */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 2: Eq.refl */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); /* 3: Quot */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 3u); nb_var_u32(&b, 3u); /* 4: Quot.mk */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 3u); nb_var_u32(&b, 4u); /* 5: Quot.sound */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 5u); /* 6: u */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u); /* 7: a */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 7u); /* 8: b */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 8u); /* 9: r */
    nb_u8(&b, S0_NLD1_LVL_PARAM); nb_var_u32(&b, 6u);                    /* lvl 1: u */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                    /* 0: Prop */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);                    /* 1: Sort u */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);                    /* 2: b0 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 1u);                    /* 3: b1 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 2u);                    /* 4: b2 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 3u);                    /* 5: b3 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 4u);                    /* 6: b4 */
    /* Canonical Eq + Eq.refl */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); /* 7: α -> Prop (under α, a) */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 7u); /* 8: α -> α -> Prop (under α) */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 8u); /* 9: Eq type */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 10: Eq.{u} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 10u); nb_var_u32(&b, 3u); /* 11: Eq.{u} α */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 11u); nb_var_u32(&b, 2u); /* 12: Eq.{u} α a */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 12u); nb_var_u32(&b, 2u); /* 13: Eq.{u} α a a */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 13u); /* 14 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 14u); /* 15: Eq.refl type */
    /* Def Quot.{u} : ∀ (α : Sort u), (α -> α -> Prop) -> Sort u := fun α _ => α */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 9u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 1u); /* 16: (α->α->Prop) -> Sort u */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 16u); /* 17: Quot type */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 9u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 3u);    /* 18: fun (_ : α->α->Prop) => α */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 18u);   /* 19: Quot val */
    /* Def Quot.mk.{u} : ∀ (α : Sort u) (r : α->α->Prop), α -> Quot.{u} α r := fun α r a => a */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 20: Quot.{u} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 20u); nb_var_u32(&b, 4u); /* 21: Quot.{u} b2 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 21u); nb_var_u32(&b, 3u); /* 22: Quot.{u} b2 b1 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 22u); /* 23: α -> Quot α r */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 9u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 23u); /* 24 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 24u); /* 25: Quot.mk type */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 2u);    /* 26: fun (a:α) => a */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 9u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 26u);   /* 27 */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 27u);   /* 28: Quot.mk val */
    /* Axiom Quot.sound.{u} : ∀ α r a b, r a b -> Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b) */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 4u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 29: Quot.mk.{u} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 4u); nb_var_u32(&b, 3u);  /* 30: r a (under α,r,a,b: r=b2,a=b1,b=b0) */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 30u); nb_var_u32(&b, 2u); /* 31: r a b */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 20u); nb_var_u32(&b, 6u); /* 32: Quot.{u} b4 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 32u); nb_var_u32(&b, 5u); /* 33: Quot.{u} b4 b3 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 29u); nb_var_u32(&b, 6u); /* 34: Quot.mk b4 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 34u); nb_var_u32(&b, 5u); /* 35: Quot.mk b4 b3 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 35u); nb_var_u32(&b, 4u); /* 36: Quot.mk b4 b3 b2 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 35u); nb_var_u32(&b, 3u); /* 37: Quot.mk b4 b3 b1 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 10u); nb_var_u32(&b, 33u); /* 38: Eq (Quot α r) */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 38u); nb_var_u32(&b, 36u); /* 39: Eq (Quot α r) (Quot.mk a) */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 39u); nb_var_u32(&b, 37u); /* 40: Eq (Quot α r) (Quot.mk a) (Quot.mk b) */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 9u); nb_u8(&b, 0u); nb_var_u32(&b, 31u); nb_var_u32(&b, 40u); /* 41 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 4u); nb_var_u32(&b, 41u);  /* 42 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 42u);  /* 43 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 9u); nb_u8(&b, 0u); nb_var_u32(&b, 8u); nb_var_u32(&b, 43u);  /* 44 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 7u); nb_u8(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 44u);  /* 45: Quot.sound type */
    /* Decls: canonical Eq + Eq.refl + forged Def Quot + forged Def Quot.mk + Axiom Quot.sound */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 9u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 2u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 15u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 17u); nb_var_u32(&b, 19u); nb_u8(&b, 1u);
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 4u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 25u); nb_var_u32(&b, 28u); nb_u8(&b, 1u);
    nb_u8(&b, S0_NLD1_DECL_AXIOM); nb_var_u32(&b, 5u); nb_var_u32(&b, 1u); nb_var_u32(&b, 6u); nb_var_u32(&b, 45u);
    nb_finish(&b, base_hash, 1u, 5u, 9u, 9u, 1u, 46u);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_ERR_CIC_FORBIDDEN_AXIOM, "cic_neg_22_critical3_forged_def_quot_sound_false");

    /* Pos (Gate Re-Review): Canonical Lean 4.35 `String.ofByteArray` chain + StrLit `"hello"`
     * MUST PASS with S0_CIC_OK (verifies `List.utf8Encode` has_value flag `0x04u` and full
     * canonical List/Array/Eq/UInt8/Char/ByteArray/IsValidUTF8/String chain end-to-end). */
    nb_init(&b);
    nb_str(&b, "Eq");          /* 0 */
    nb_str(&b, "refl");        /* 1 */
    nb_str(&b, "List");        /* 2 */
    nb_str(&b, "nil");         /* 3 */
    nb_str(&b, "cons");        /* 4 */
    nb_str(&b, "utf8Encode");  /* 5 */
    nb_str(&b, "Array");       /* 6 */
    nb_str(&b, "mk");          /* 7 */
    nb_str(&b, "UInt8");       /* 8 */
    nb_str(&b, "ofBitVec");    /* 9 */
    nb_str(&b, "Char");        /* 10 */
    nb_str(&b, "ByteArray");   /* 11 */
    nb_str(&b, "IsValidUTF8"); /* 12 */
    nb_str(&b, "intro");       /* 13 */
    nb_str(&b, "String");      /* 14 */
    nb_str(&b, "ofByteArray"); /* 15 */
    nb_str(&b, "ok_str");      /* 16 */
    nb_str(&b, "u");           /* 17 */
    nb_str(&b, "a");           /* 18 */
    nb_str(&b, "b");           /* 19 */
    nb_str(&b, "hello");       /* 20 */
    /* Names 1..20 */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u);  /* 1: Eq */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);  /* 2: Eq.refl */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);  /* 3: List */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 3u); nb_var_u32(&b, 3u);  /* 4: List.nil */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 3u); nb_var_u32(&b, 4u);  /* 5: List.cons */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 3u); nb_var_u32(&b, 5u);  /* 6: List.utf8Encode */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 6u);  /* 7: Array */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 7u); nb_var_u32(&b, 7u);  /* 8: Array.mk */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 8u);  /* 9: UInt8 */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 9u); nb_var_u32(&b, 9u);  /* 10: UInt8.ofBitVec */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 10u); /* 11: Char */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 11u); nb_var_u32(&b, 7u); /* 12: Char.mk */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 11u); /* 13: ByteArray */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 13u); nb_var_u32(&b, 7u); /* 14: ByteArray.mk */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 13u); nb_var_u32(&b, 12u); /* 15: ByteArray.IsValidUTF8 */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 15u); nb_var_u32(&b, 13u); /* 16: ByteArray.IsValidUTF8.intro */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 14u); /* 17: String */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 17u); nb_var_u32(&b, 15u); /* 18: String.ofByteArray */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 16u); /* 19: ok_str */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 17u); /* 20: u */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 18u); /* 21: a */
    nb_u8(&b, S0_NLD1_NAME_STR); nb_var_u32(&b, 0u); nb_var_u32(&b, 19u); /* 22: b */
    /* Levels 1..3 (0 is Zero) */
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 0u);                      /* lvl 1: 1 */
    nb_u8(&b, S0_NLD1_LVL_PARAM); nb_var_u32(&b, 20u);                    /* lvl 2: u */
    nb_u8(&b, S0_NLD1_LVL_SUCC); nb_var_u32(&b, 2u);                      /* lvl 3: u+1 */
    /* Expressions 0..64 */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 0u);                     /* 0: Prop */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 1u);                     /* 1: Type 0 */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 2u);                     /* 2: Sort u */
    nb_u8(&b, S0_NLD1_EXPR_SORT); nb_var_u32(&b, 3u);                     /* 3: Type u = Sort(u+1) */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 0u);                     /* 4: b0 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 1u);                     /* 5: b1 */
    nb_u8(&b, S0_NLD1_EXPR_BVAR); nb_var_u32(&b, 2u);                     /* 6: b2 */
    /* Eq & Eq.refl */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 22u); nb_u8(&b, 0u); nb_var_u32(&b, 5u); nb_var_u32(&b, 0u); /* 7: α -> Prop */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 4u); nb_var_u32(&b, 7u); /* 8 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 8u); /* 9: Eq type */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); /* 10: Eq.{u} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 10u); nb_var_u32(&b, 5u); /* 11: Eq.{u} b1 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 11u); nb_var_u32(&b, 4u); /* 12: Eq.{u} b1 b0 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 12u); nb_var_u32(&b, 4u); /* 13: Eq.{u} b1 b0 b0 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 4u); nb_var_u32(&b, 13u); /* 14 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 14u); /* 15: Eq.refl type */
    /* List, List.nil, List.cons */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 3u); /* 16: Type u -> Type u */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); /* 17: List.{u} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 17u); nb_var_u32(&b, 4u); /* 18: List.{u} b0 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 18u); /* 19: List.nil type */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 17u); nb_var_u32(&b, 5u); /* 20: List.{u} b1 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 17u); nb_var_u32(&b, 6u); /* 21: List.{u} b2 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 22u); nb_u8(&b, 0u); nb_var_u32(&b, 20u); nb_var_u32(&b, 21u); /* 22 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 4u); nb_var_u32(&b, 22u);  /* 23 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 23u);  /* 24: List.cons type */
    /* Array, Array.mk */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 7u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); /* 25: Array.{u} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 25u); nb_var_u32(&b, 5u); /* 26: Array.{u} b1 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 22u); nb_u8(&b, 0u); nb_var_u32(&b, 18u); nb_var_u32(&b, 26u); /* 27 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 3u); nb_var_u32(&b, 27u);  /* 28: Array.mk type */
    /* UInt8, UInt8.ofBitVec, Char, Char.mk */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 9u); nb_var_u32(&b, 0u);  /* 29: UInt8 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 29u); /* 30: Prop -> UInt8 */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 11u); nb_var_u32(&b, 0u); /* 31: Char */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 22u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 31u); /* 32: Prop -> Char */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 32u); /* 33: Prop -> Prop -> Char */
    /* ByteArray, ByteArray.mk : Array.{0} UInt8 -> ByteArray */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 7u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 34: Array.{0} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 34u); nb_var_u32(&b, 29u); /* 35: Array.{0} UInt8 */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 13u); nb_var_u32(&b, 0u); /* 36: ByteArray */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 35u); nb_var_u32(&b, 36u); /* 37: ByteArray.mk type */
    /* List.utf8Encode : List.{0} Char -> ByteArray := fun _ => ByteArray.mk (Array.mk.{0} UInt8 (List.nil.{0} UInt8)) */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 38: List.{0} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 38u); nb_var_u32(&b, 31u); /* 39: List.{0} Char */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 39u); nb_var_u32(&b, 36u); /* 40: List.utf8Encode type */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 4u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 41: List.nil.{0} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 41u); nb_var_u32(&b, 29u); /* 42: List.nil.{0} UInt8 */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 8u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); /* 43: Array.mk.{0} */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 43u); nb_var_u32(&b, 29u); /* 44: Array.mk.{0} UInt8 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 44u); nb_var_u32(&b, 42u); /* 45: Array.mk.{0} UInt8 (List.nil.{0} UInt8) */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 14u); nb_var_u32(&b, 0u); /* 46: ByteArray.mk */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 46u); nb_var_u32(&b, 45u); /* 47: ByteArray.mk (...) */
    nb_u8(&b, S0_NLD1_EXPR_LAM); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 39u); nb_var_u32(&b, 47u); /* 48: List.utf8Encode val */
    /* ByteArray.IsValidUTF8 & intro */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 22u); nb_u8(&b, 0u); nb_var_u32(&b, 36u); nb_var_u32(&b, 0u); /* 49: ByteArray -> Prop */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); /* 50: Eq.{1} */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 6u); nb_var_u32(&b, 0u);  /* 51: List.utf8Encode */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 15u); nb_var_u32(&b, 0u); /* 52: ByteArray.IsValidUTF8 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 51u); nb_var_u32(&b, 4u);   /* 53: List.utf8Encode b0 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 50u); nb_var_u32(&b, 36u);  /* 54: Eq.{1} ByteArray */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 54u); nb_var_u32(&b, 5u);   /* 55: Eq.{1} ByteArray b1 */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 55u); nb_var_u32(&b, 53u);  /* 56: Eq.{1} ByteArray b1 (utf8Encode b0) */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 52u); nb_var_u32(&b, 6u);   /* 57: IsValidUTF8 b2 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 56u); nb_var_u32(&b, 57u); /* 58 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 39u); nb_var_u32(&b, 58u); /* 59 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 22u); nb_u8(&b, 0u); nb_var_u32(&b, 36u); nb_var_u32(&b, 59u); /* 60: IsValidUTF8.intro type */
    /* String, String.ofByteArray, and StrLit "hello" */
    nb_u8(&b, S0_NLD1_EXPR_CONST); nb_var_u32(&b, 17u); nb_var_u32(&b, 0u); /* 61: String */
    nb_u8(&b, S0_NLD1_EXPR_APP); nb_var_u32(&b, 52u); nb_var_u32(&b, 4u);   /* 62: IsValidUTF8 b0 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 21u); nb_u8(&b, 0u); nb_var_u32(&b, 62u); nb_var_u32(&b, 61u); /* 63 */
    nb_u8(&b, S0_NLD1_EXPR_FORALL); nb_var_u32(&b, 22u); nb_u8(&b, 0u); nb_var_u32(&b, 36u); nb_var_u32(&b, 63u); /* 64: String.ofByteArray type */
    nb_u8(&b, S0_NLD1_EXPR_STR_LIT); nb_var_u32(&b, 20u);                   /* 65: "hello" */
    /* 19 declarations */
    /* 1-2: Eq, Eq.refl */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 20u); nb_var_u32(&b, 9u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 2u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 2u); nb_var_u32(&b, 1u); nb_var_u32(&b, 20u); nb_var_u32(&b, 15u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u); nb_var_u32(&b, 0u);
    /* 3-5: List, List.nil, List.cons */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 20u); nb_var_u32(&b, 16u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 3u);
    nb_var_u32(&b, 2u); nb_var_u32(&b, 4u); nb_var_u32(&b, 5u); nb_u8(&b, 1u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 4u); nb_var_u32(&b, 1u); nb_var_u32(&b, 20u); nb_var_u32(&b, 19u);
    nb_var_u32(&b, 3u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 5u); nb_var_u32(&b, 1u); nb_var_u32(&b, 20u); nb_var_u32(&b, 24u);
    nb_var_u32(&b, 3u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u);
    /* 6-7: Array, Array.mk */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 7u); nb_var_u32(&b, 1u); nb_var_u32(&b, 20u); nb_var_u32(&b, 16u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 7u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 8u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 8u); nb_var_u32(&b, 1u); nb_var_u32(&b, 20u); nb_var_u32(&b, 28u);
    nb_var_u32(&b, 7u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 1u);
    /* 8-9: UInt8, UInt8.ofBitVec */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 9u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 9u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 10u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 10u); nb_var_u32(&b, 0u); nb_var_u32(&b, 30u);
    nb_var_u32(&b, 9u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    /* 10-11: Char, Char.mk */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 11u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 11u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 12u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 12u); nb_var_u32(&b, 0u); nb_var_u32(&b, 33u);
    nb_var_u32(&b, 11u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    /* 12-13: ByteArray, ByteArray.mk */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 13u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 13u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 14u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 14u); nb_var_u32(&b, 0u); nb_var_u32(&b, 37u);
    nb_var_u32(&b, 13u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    /* 14: Def List.utf8Encode */
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 6u); nb_var_u32(&b, 0u); nb_var_u32(&b, 40u); nb_var_u32(&b, 48u); nb_u8(&b, 1u);
    /* 15-16: ByteArray.IsValidUTF8, ByteArray.IsValidUTF8.intro */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 15u); nb_var_u32(&b, 0u); nb_var_u32(&b, 49u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 15u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 16u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 16u); nb_var_u32(&b, 0u); nb_var_u32(&b, 60u);
    nb_var_u32(&b, 15u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 2u);
    /* 17-18: String, String.ofByteArray */
    nb_u8(&b, S0_NLD1_DECL_IND); nb_var_u32(&b, 17u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u);
    nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 1u); nb_var_u32(&b, 17u);
    nb_var_u32(&b, 1u); nb_var_u32(&b, 18u); nb_u8(&b, 0u); nb_var_u32(&b, 0u);
    nb_u8(&b, S0_NLD1_DECL_CTOR); nb_var_u32(&b, 18u); nb_var_u32(&b, 0u); nb_var_u32(&b, 64u);
    nb_var_u32(&b, 17u); nb_var_u32(&b, 0u); nb_var_u32(&b, 0u); nb_var_u32(&b, 2u);
    /* 19: Def ok_str : String := "hello" */
    nb_u8(&b, S0_NLD1_DECL_DEF); nb_var_u32(&b, 19u); nb_var_u32(&b, 0u); nb_var_u32(&b, 61u); nb_var_u32(&b, 65u); nb_u8(&b, 1u);
    nb_finish(&b, base_hash, 1u, 19u, 21u, 22u, 3u, 66u);
    check_eq_int(s0_cic_verify_nld1(b.buf, b.len, 0, &g_test_arena.cic, 0),
                 S0_CIC_OK, "cic_pos_canon_lean435_string_of_byte_array_strlit");
}

/* =========================================================================
 * Suite 7: O(1) Blake3ByteArrayRef Reflective Code-Binding Parity (64K/128K)
 * ========================================================================= */

static s0_u8 g_bref_code_128k[131072u];

static void build_bytearray_ref_nld1(
    nld1_builder *b,
    const s0_u8 base_hash[32],
    const char *len_str,
    const char *hex_str,
    int thm_refs_code,
    int wrong_code_type
) {
    nb_init(b);
    /* Strings 0..27 */
    nb_str(b, "Eq");                    /* 0 */
    nb_str(b, "refl");                  /* 1 */
    nb_str(b, "List");                  /* 2 */
    nb_str(b, "nil");                   /* 3 */
    nb_str(b, "cons");                  /* 4 */
    nb_str(b, "utf8Encode");            /* 5 */
    nb_str(b, "Array");                 /* 6 */
    nb_str(b, "mk");                    /* 7 */
    nb_str(b, "UInt8");                 /* 8 */
    nb_str(b, "ofBitVec");              /* 9 */
    nb_str(b, "Char");                  /* 10 */
    nb_str(b, "ByteArray");             /* 11 */
    nb_str(b, "IsValidUTF8");           /* 12 */
    nb_str(b, "intro");                 /* 13 */
    nb_str(b, "String");                /* 14 */
    nb_str(b, "ofByteArray");           /* 15 */
    nb_str(b, "Nat");                   /* 16 */
    nb_str(b, "zero");                  /* 17 */
    nb_str(b, "succ");                  /* 18 */
    nb_str(b, "NobleByteArrayReflect"); /* 19 */
    nb_str(b, "ByteArrayRef");          /* 20 */
    nb_str(b, "kernelCodeRef");         /* 21 */
    nb_str(b, "kernel_bound");          /* 22 */
    nb_str(b, "u");                     /* 23 */
    nb_str(b, "a");                     /* 24 */
    nb_str(b, "b");                     /* 25 */
    nb_str(b, len_str);                 /* 26 */
    nb_str(b, hex_str);                 /* 27 */

    /* Names 1..30 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 0u);  /* 1: Eq */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 1u);  nb_var_u32(b, 1u);  /* 2: Eq.refl */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 2u);  /* 3: List */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 3u);  nb_var_u32(b, 3u);  /* 4: List.nil */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 3u);  nb_var_u32(b, 4u);  /* 5: List.cons */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 3u);  nb_var_u32(b, 5u);  /* 6: List.utf8Encode */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 6u);  /* 7: Array */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 7u);  nb_var_u32(b, 7u);  /* 8: Array.mk */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 8u);  /* 9: UInt8 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 9u);  nb_var_u32(b, 9u);  /* 10: UInt8.ofBitVec */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 10u); /* 11: Char */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 11u); nb_var_u32(b, 7u);  /* 12: Char.mk */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 11u); /* 13: ByteArray */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 13u); nb_var_u32(b, 7u);  /* 14: ByteArray.mk */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 13u); nb_var_u32(b, 12u); /* 15: ByteArray.IsValidUTF8 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 15u); nb_var_u32(b, 13u); /* 16: ByteArray.IsValidUTF8.intro */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 14u); /* 17: String */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 17u); nb_var_u32(b, 15u); /* 18: String.ofByteArray */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 16u); /* 19: Nat */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 19u); nb_var_u32(b, 17u); /* 20: Nat.zero */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 19u); nb_var_u32(b, 18u); /* 21: Nat.succ */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 19u); /* 22: NobleByteArrayReflect */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 22u); nb_var_u32(b, 20u); /* 23: NobleByteArrayReflect.ByteArrayRef */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 23u); nb_var_u32(b, 7u);  /* 24: NobleByteArrayReflect.ByteArrayRef.mk */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 22u); nb_var_u32(b, 21u); /* 25: NobleByteArrayReflect.kernelCodeRef */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 22u); nb_var_u32(b, 22u); /* 26: NobleByteArrayReflect.kernel_bound */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 23u); /* 27: u */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 24u); /* 28: a */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u);  nb_var_u32(b, 25u); /* 29: b */

    /* Levels 1..3 */
    nb_u8(b, S0_NLD1_LVL_SUCC);  nb_var_u32(b, 0u);  /* lvl 1: 1 */
    nb_u8(b, S0_NLD1_LVL_PARAM); nb_var_u32(b, 27u); /* lvl 2: u */
    nb_u8(b, S0_NLD1_LVL_SUCC);  nb_var_u32(b, 2u);  /* lvl 3: u+1 */

    /* Exprs 0..85 */
    nb_u8(b, S0_NLD1_EXPR_SORT); nb_var_u32(b, 0u); /* 0: Prop */
    nb_u8(b, S0_NLD1_EXPR_SORT); nb_var_u32(b, 1u); /* 1: Type 0 */
    nb_u8(b, S0_NLD1_EXPR_SORT); nb_var_u32(b, 2u); /* 2: Sort u */
    nb_u8(b, S0_NLD1_EXPR_SORT); nb_var_u32(b, 3u); /* 3: Type u */
    nb_u8(b, S0_NLD1_EXPR_BVAR); nb_var_u32(b, 0u); /* 4: b0 */
    nb_u8(b, S0_NLD1_EXPR_BVAR); nb_var_u32(b, 1u); /* 5: b1 */
    nb_u8(b, S0_NLD1_EXPR_BVAR); nb_var_u32(b, 2u); /* 6: b2 */
    /* Eq & Eq.refl (7..15) */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 29u); nb_u8(b, 0u); nb_var_u32(b, 5u); nb_var_u32(b, 0u); /* 7 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 4u); nb_var_u32(b, 7u); /* 8 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 2u); nb_var_u32(b, 8u); /* 9 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 1u); nb_var_u32(b, 1u); nb_var_u32(b, 2u); /* 10 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 10u); nb_var_u32(b, 5u); /* 11 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 11u); nb_var_u32(b, 4u); /* 12 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 12u); nb_var_u32(b, 4u); /* 13 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 4u); nb_var_u32(b, 13u); /* 14 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 2u); nb_var_u32(b, 14u); /* 15 */
    /* List, List.nil, List.cons (16..24) */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 3u); nb_var_u32(b, 3u); /* 16 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 3u); nb_var_u32(b, 1u); nb_var_u32(b, 2u); /* 17 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 17u); nb_var_u32(b, 4u); /* 18 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 3u); nb_var_u32(b, 18u); /* 19 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 17u); nb_var_u32(b, 5u); /* 20 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 17u); nb_var_u32(b, 6u); /* 21 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 29u); nb_u8(b, 0u); nb_var_u32(b, 20u); nb_var_u32(b, 21u); /* 22 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 4u); nb_var_u32(b, 22u); /* 23 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 3u); nb_var_u32(b, 23u); /* 24 */
    /* Array, Array.mk (25..28) */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 7u); nb_var_u32(b, 1u); nb_var_u32(b, 2u); /* 25 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 25u); nb_var_u32(b, 5u); /* 26 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 29u); nb_u8(b, 0u); nb_var_u32(b, 18u); nb_var_u32(b, 26u); /* 27 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 3u); nb_var_u32(b, 27u); /* 28 */
    /* UInt8, Char (29..33) */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 9u); nb_var_u32(b, 0u); /* 29 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 29u); /* 30 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 11u); nb_var_u32(b, 0u); /* 31 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 29u); nb_u8(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 31u); /* 32 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 32u); /* 33 */
    /* ByteArray, List.utf8Encode (34..48) */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 7u); nb_var_u32(b, 1u); nb_var_u32(b, 0u); /* 34 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 34u); nb_var_u32(b, 29u); /* 35 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 13u); nb_var_u32(b, 0u); /* 36 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 35u); nb_var_u32(b, 36u); /* 37 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 3u); nb_var_u32(b, 1u); nb_var_u32(b, 0u); /* 38 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 38u); nb_var_u32(b, 31u); /* 39 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 39u); nb_var_u32(b, 36u); /* 40 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 4u); nb_var_u32(b, 1u); nb_var_u32(b, 0u); /* 41 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 41u); nb_var_u32(b, 29u); /* 42 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 8u); nb_var_u32(b, 1u); nb_var_u32(b, 0u); /* 43 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 43u); nb_var_u32(b, 29u); /* 44 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 44u); nb_var_u32(b, 42u); /* 45 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 14u); nb_var_u32(b, 0u); /* 46 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 46u); nb_var_u32(b, 45u); /* 47 */
    nb_u8(b, S0_NLD1_EXPR_LAM); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 39u); nb_var_u32(b, 47u); /* 48 */
    /* ByteArray.IsValidUTF8 & String (49..64) */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 29u); nb_u8(b, 0u); nb_var_u32(b, 36u); nb_var_u32(b, 0u); /* 49 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 1u); nb_var_u32(b, 1u); nb_var_u32(b, 1u); /* 50: Eq.{1} */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 6u); nb_var_u32(b, 0u); /* 51 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 15u); nb_var_u32(b, 0u); /* 52 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 51u); nb_var_u32(b, 4u); /* 53 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 50u); nb_var_u32(b, 36u); /* 54 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 54u); nb_var_u32(b, 5u); /* 55 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 55u); nb_var_u32(b, 53u); /* 56 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 52u); nb_var_u32(b, 6u); /* 57 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 56u); nb_var_u32(b, 57u); /* 58 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 39u); nb_var_u32(b, 58u); /* 59 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 29u); nb_u8(b, 0u); nb_var_u32(b, 36u); nb_var_u32(b, 59u); /* 60 */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 17u); nb_var_u32(b, 0u); /* 61: String */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 52u); nb_var_u32(b, 4u); /* 62 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 62u); nb_var_u32(b, 61u); /* 63 */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 29u); nb_u8(b, 0u); nb_var_u32(b, 36u); nb_var_u32(b, 63u); /* 64 */
    /* Nat, Nat.succ type (65..66) */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 19u); nb_var_u32(b, 0u); /* 65: Nat */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 65u); nb_var_u32(b, 65u); /* 66: Nat -> Nat */
    /* NobleByteArrayReflect.ByteArrayRef & mk : Nat -> String -> ByteArrayRef (67..74) */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 23u); nb_var_u32(b, 0u); /* 67: ByteArrayRef */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 29u); nb_u8(b, 0u); nb_var_u32(b, 61u); nb_var_u32(b, 67u); /* 68: String -> ByteArrayRef */
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 28u); nb_u8(b, 0u); nb_var_u32(b, 65u); nb_var_u32(b, 68u); /* 69: Nat -> String -> ByteArrayRef */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 24u); nb_var_u32(b, 0u); /* 70: ByteArrayRef.mk */
    nb_u8(b, S0_NLD1_EXPR_NAT_LIT); nb_var_u32(b, 26u); /* 71: NatLit(len_str) */
    nb_u8(b, S0_NLD1_EXPR_STR_LIT); nb_var_u32(b, 27u); /* 72: StrLit(hex_str) */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 70u); nb_var_u32(b, 71u); /* 73: mk len */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 73u); nb_var_u32(b, 72u); /* 74: mk len hex */
    /* Theorem expressions (75..85) */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 25u); nb_var_u32(b, 0u); /* 75: kernelCodeRef */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 2u); nb_var_u32(b, 1u); nb_var_u32(b, 1u); /* 76: Eq.refl.{1} */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 50u); nb_var_u32(b, 67u); /* 77: Eq.{1} ByteArrayRef */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 77u); nb_var_u32(b, 75u); /* 78: Eq.{1} ByteArrayRef kernelCodeRef */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 78u); nb_var_u32(b, 75u); /* 79: Eq.{1} ByteArrayRef kernelCodeRef kernelCodeRef */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 76u); nb_var_u32(b, 67u); /* 80: Eq.refl.{1} ByteArrayRef */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 80u); nb_var_u32(b, 75u); /* 81: Eq.refl.{1} ByteArrayRef kernelCodeRef */
    /* Unreferenced theorem Eq.{1} Nat 0 0 := Eq.refl.{1} Nat 0 (82..87) */
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 20u); nb_var_u32(b, 0u); /* 82: Nat.zero */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 50u); nb_var_u32(b, 65u); /* 83: Eq.{1} Nat */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 83u); nb_var_u32(b, 82u); /* 84: Eq.{1} Nat 0 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 84u); nb_var_u32(b, 82u); /* 85: Eq.{1} Nat 0 0 */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 76u); nb_var_u32(b, 65u); /* 86: Eq.refl.{1} Nat */
    nb_u8(b, S0_NLD1_EXPR_APP); nb_var_u32(b, 86u); nb_var_u32(b, 82u); /* 87: Eq.refl.{1} Nat 0 */

    /* 25 Declarations */
    /* 1-2: Eq, Eq.refl */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 1u); nb_var_u32(b, 1u); nb_var_u32(b, 27u); nb_var_u32(b, 9u);
    nb_var_u32(b, 2u); nb_var_u32(b, 1u); nb_var_u32(b, 1u); nb_var_u32(b, 1u);
    nb_var_u32(b, 1u); nb_var_u32(b, 2u); nb_u8(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 2u); nb_var_u32(b, 1u); nb_var_u32(b, 27u); nb_var_u32(b, 15u);
    nb_var_u32(b, 1u); nb_var_u32(b, 0u); nb_var_u32(b, 2u); nb_var_u32(b, 0u);
    /* 3-5: List, List.nil, List.cons */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 3u); nb_var_u32(b, 1u); nb_var_u32(b, 27u); nb_var_u32(b, 16u);
    nb_var_u32(b, 1u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 3u);
    nb_var_u32(b, 2u); nb_var_u32(b, 4u); nb_var_u32(b, 5u); nb_u8(b, 1u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 4u); nb_var_u32(b, 1u); nb_var_u32(b, 27u); nb_var_u32(b, 19u);
    nb_var_u32(b, 3u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 5u); nb_var_u32(b, 1u); nb_var_u32(b, 27u); nb_var_u32(b, 24u);
    nb_var_u32(b, 3u); nb_var_u32(b, 1u); nb_var_u32(b, 1u); nb_var_u32(b, 2u);
    /* 6-7: Array, Array.mk */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 7u); nb_var_u32(b, 1u); nb_var_u32(b, 27u); nb_var_u32(b, 16u);
    nb_var_u32(b, 1u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 7u);
    nb_var_u32(b, 1u); nb_var_u32(b, 8u); nb_u8(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 8u); nb_var_u32(b, 1u); nb_var_u32(b, 27u); nb_var_u32(b, 28u);
    nb_var_u32(b, 7u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 1u);
    /* 8-9: UInt8, UInt8.ofBitVec */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 9u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 9u);
    nb_var_u32(b, 1u); nb_var_u32(b, 10u); nb_u8(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 10u); nb_var_u32(b, 0u); nb_var_u32(b, 30u);
    nb_var_u32(b, 9u); nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    /* 10-11: Char, Char.mk */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 11u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 11u);
    nb_var_u32(b, 1u); nb_var_u32(b, 12u); nb_u8(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 12u); nb_var_u32(b, 0u); nb_var_u32(b, 33u);
    nb_var_u32(b, 11u); nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 2u);
    /* 12-13: ByteArray, ByteArray.mk */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 13u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 13u);
    nb_var_u32(b, 1u); nb_var_u32(b, 14u); nb_u8(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 14u); nb_var_u32(b, 0u); nb_var_u32(b, 37u);
    nb_var_u32(b, 13u); nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    /* 14: Def List.utf8Encode */
    nb_u8(b, S0_NLD1_DECL_DEF); nb_var_u32(b, 6u); nb_var_u32(b, 0u); nb_var_u32(b, 40u); nb_var_u32(b, 48u); nb_u8(b, 1u);
    /* 15-16: ByteArray.IsValidUTF8, intro */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 15u); nb_var_u32(b, 0u); nb_var_u32(b, 49u);
    nb_var_u32(b, 1u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 15u);
    nb_var_u32(b, 1u); nb_var_u32(b, 16u); nb_u8(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 16u); nb_var_u32(b, 0u); nb_var_u32(b, 60u);
    nb_var_u32(b, 15u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 2u);
    /* 17-18: String, String.ofByteArray */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 17u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 17u);
    nb_var_u32(b, 1u); nb_var_u32(b, 18u); nb_u8(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 18u); nb_var_u32(b, 0u); nb_var_u32(b, 64u);
    nb_var_u32(b, 17u); nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 2u);
    /* 19-21: Nat, Nat.zero, Nat.succ */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 19u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 19u);
    nb_var_u32(b, 2u); nb_var_u32(b, 20u); nb_var_u32(b, 21u); nb_u8(b, 1u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 20u); nb_var_u32(b, 0u); nb_var_u32(b, 65u);
    nb_var_u32(b, 19u); nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 21u); nb_var_u32(b, 0u); nb_var_u32(b, 66u);
    nb_var_u32(b, 19u); nb_var_u32(b, 1u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    /* 22-23: NobleByteArrayReflect.ByteArrayRef, mk */
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 23u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u); nb_var_u32(b, 23u);
    nb_var_u32(b, 1u); nb_var_u32(b, 24u); nb_u8(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_CTOR); nb_var_u32(b, 24u); nb_var_u32(b, 0u); nb_var_u32(b, 69u);
    nb_var_u32(b, 23u); nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 2u);
    /* 24: Def NobleByteArrayReflect.kernelCodeRef */
    if (wrong_code_type) {
        nb_u8(b, S0_NLD1_DECL_DEF); nb_var_u32(b, 25u); nb_var_u32(b, 0u);
        nb_var_u32(b, 61u); nb_var_u32(b, 72u); nb_u8(b, 1u);
    } else {
        nb_u8(b, S0_NLD1_DECL_DEF); nb_var_u32(b, 25u); nb_var_u32(b, 0u);
        nb_var_u32(b, 67u); nb_var_u32(b, 74u); nb_u8(b, 1u);
    }
    /* 25: Thm NobleByteArrayReflect.kernel_bound */
    if (thm_refs_code && !wrong_code_type) {
        nb_u8(b, S0_NLD1_DECL_THM); nb_var_u32(b, 26u); nb_var_u32(b, 0u);
        nb_var_u32(b, 79u); nb_var_u32(b, 81u);
    } else {
        nb_u8(b, S0_NLD1_DECL_THM); nb_var_u32(b, 26u); nb_var_u32(b, 0u);
        nb_var_u32(b, 85u); nb_var_u32(b, 87u);
    }
    nb_finish(b, base_hash, 1u, 25u, 28u, 29u, 3u, 88u);
}

static void test_stage0_bytearray_ref_suite(void) {
    static const char zero_hex[65] =
        "0000000000000000000000000000000000000000000000000000000000000000";
    nld1_builder b;
    s0_u8 base_hash[32];
    s0_u8 digest_64k[32];
    s0_u8 digest_128k[32];
    char hex_64k[65];
    char hex_128k[65];
    char upper_hex[65];
    s0_cic_report rep;
    s0_cic_report rep_128k;
    s0_cic_bytearray_ref out_ref;
    s0_usize i;
    int rc;

    memset(base_hash, 0x3cu, 32u);
    for (i = 0u; i < 131072u; i++) {
        g_bref_code_128k[i] = (s0_u8)((i * 37u + 13u) & 0xffu);
    }
    s0_blake3_256(g_bref_code_128k, 65536u, digest_64k);
    s0_hex_encode_32(digest_64k, hex_64k);
    s0_blake3_256(g_bref_code_128k, 131072u, digest_128k);
    s0_hex_encode_32(digest_128k, hex_128k);

    /* Pos 1: 64 KiB binary passes full CIC + O(1) Blake3ByteArrayRef */
    build_bytearray_ref_nld1(&b, base_hash, "65536", hex_64k, 1, 0);
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len,
        "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u,
        0, &g_test_arena.cic, &rep, &out_ref
    );
    check_eq_int(rc, S0_CIC_OK, "bref_pos_64k_full_cic_pass");
    printf("STAGE0_BREF_64K: steps_used=%u exprs=%u decls=%u\n",
           (unsigned int)rep.steps_used,
           (unsigned int)rep.exprs_allocated,
           (unsigned int)rep.checked_decls);
    check_cond(rep.steps_used < 2000u, "bref_pos_64k_o1_cic_steps_bounded");
    check_cond(out_ref.code_len.lo == 65536u && out_ref.code_len.hi == 0u, "bref_pos_64k_out_len");
    check_bytes_eq(out_ref.blake3_digest, digest_64k, 32u, "bref_pos_64k_out_digest");

    /* Neg 1: 1-bit flip at byte 0 of 64 KiB slice -> S0_ERR_CIC_CODE_DIGEST_MISMATCH */
    g_bref_code_128k[0] ^= 0x01u;
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, 0, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_DIGEST_MISMATCH, "bref_neg_64k_1bit_flip_start");
    g_bref_code_128k[0] ^= 0x01u;

    /* Neg 2: 1-bit flip at middle byte 32768 of 64 KiB slice */
    g_bref_code_128k[32768u] ^= 0x80u;
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, 0, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_DIGEST_MISMATCH, "bref_neg_64k_1bit_flip_middle");
    g_bref_code_128k[32768u] ^= 0x80u;

    /* Neg 3: 1-bit flip at final byte 65535 of 64 KiB slice */
    g_bref_code_128k[65535u] ^= 0x04u;
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, 0, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_DIGEST_MISMATCH, "bref_neg_64k_1bit_flip_end");
    g_bref_code_128k[65535u] ^= 0x04u;

    /* Neg 4: Length truncation (65535 B) & extension (65537 B) */
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65535u, 0, &g_test_arena.cic, 0, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_LEN_MISMATCH, "bref_neg_64k_truncated");
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65537u, 0, &g_test_arena.cic, 0, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_LEN_MISMATCH, "bref_neg_64k_extended");

    /* Pos 2: 128 KiB binary passes with IDENTICAL O(1) CIC step count! */
    build_bytearray_ref_nld1(&b, base_hash, "131072", hex_128k, 1, 0);
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 131072u, 0, &g_test_arena.cic, &rep_128k, &out_ref
    );
    check_eq_int(rc, S0_CIC_OK, "bref_pos_128k_full_cic_pass");
    printf("STAGE0_BREF_128K: steps_used=%u exprs=%u decls=%u\n",
           (unsigned int)rep_128k.steps_used,
           (unsigned int)rep_128k.exprs_allocated,
           (unsigned int)rep_128k.checked_decls);
    check_cond(rep_128k.steps_used == rep.steps_used, "bref_pos_128k_o1_exact_step_invariance");
    check_cond(out_ref.code_len.lo == 131072u, "bref_pos_128k_out_len");
    check_bytes_eq(out_ref.blake3_digest, digest_128k, 32u, "bref_pos_128k_out_digest");

    /* Neg 5: All-zero digest forgery rejected */
    build_bytearray_ref_nld1(&b, base_hash, "65536", zero_hex, 1, 0);
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, 0, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_ZERO_DIGEST, "bref_neg_zero_digest_rejected");

    /* Neg 6: Uppercase hex digest rejected */
    memcpy(upper_hex, hex_64k, 65u);
    for (i = 0u; i < 64u; i++) {
        if (upper_hex[i] >= 'a' && upper_hex[i] <= 'f') {
            upper_hex[i] = (char)(upper_hex[i] - 'a' + 'A');
        }
    }
    build_bytearray_ref_nld1(&b, base_hash, "65536", upper_hex, 1, 0);
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, 0, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_REF_INVALID, "bref_neg_uppercase_hex_rejected");

    /* Neg 7: Target theorem NOT referencing code_def rejected */
    build_bytearray_ref_nld1(&b, base_hash, "65536", hex_64k, 0, 0);
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, 0, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_NOT_REFERENCED, "bref_neg_unreferenced_code_def");

    /* Neg 8: Wrong type (String instead of ByteArrayRef) rejected */
    build_bytearray_ref_nld1(&b, base_hash, "65536", hex_64k, 1, 1);
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, 0, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_REF_INVALID, "bref_neg_wrong_type_expr");

    /* Neg 9: NULL and empty target_thm_name fail closed (cannot skip reachability check) */
    build_bytearray_ref_nld1(&b, base_hash, "65536", hex_64k, 0, 0);
    memset(&rep, 0xaa, sizeof(rep));
    memset(&out_ref, 0xbb, sizeof(out_ref));
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        0,
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, &rep, &out_ref
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_REF_INVALID, "bref_neg_null_target_thm_rejected");
    check_cond(rep.checked_decls == 0u && rep.steps_used == 0u && out_ref.code_len.lo == 0u,
               "bref_neg_null_target_thm_zeroes_outputs");

    memset(&rep, 0xaa, sizeof(rep));
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, &rep, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_REF_INVALID, "bref_neg_empty_target_thm_rejected");
    check_cond(rep.checked_decls == 0u && rep.steps_used == 0u,
               "bref_neg_empty_target_thm_zeroes_report");

    /* Neg 10: Failing after CIC pass (unreferenced code_def or 1-bit tamper) MUST leave out_report zeroed */
    memset(&rep, 0x55, sizeof(rep));
    memset(&out_ref, 0x66, sizeof(out_ref));
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, &rep, &out_ref
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_NOT_REFERENCED, "bref_neg_unref_with_report");
    check_cond(rep.checked_decls == 0u && rep.steps_used == 0u && rep.exprs_allocated == 0u
               && out_ref.code_len.lo == 0u,
               "bref_neg_unref_leaves_report_strictly_zeroed");

    build_bytearray_ref_nld1(&b, base_hash, "65536", hex_64k, 1, 0);
    g_bref_code_128k[17u] ^= 0x02u;
    memset(&rep, 0x77, sizeof(rep));
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, &rep, 0
    );
    g_bref_code_128k[17u] ^= 0x02u;
    check_eq_int(rc, S0_ERR_CIC_CODE_DIGEST_MISMATCH, "bref_neg_tamper_with_report");
    check_cond(rep.checked_decls == 0u && rep.steps_used == 0u && rep.exprs_allocated == 0u,
               "bref_neg_tamper_leaves_report_strictly_zeroed");

    /* Neg 11: Oversized declared_len > 16 MiB returns S0_ERR_CIC_CODE_TOO_LARGE (Rust parity) */
    build_bytearray_ref_nld1(&b, base_hash, "16777217", hex_64k, 1, 0);
    memset(&rep, 0x88, sizeof(rep));
    rc = s0_cic_verify_nld1_bytearray_ref(
        b.buf, b.len, "NobleByteArrayReflect.kernelCodeRef",
        "NobleByteArrayReflect.kernel_bound",
        g_bref_code_128k, 65536u, 0, &g_test_arena.cic, &rep, 0
    );
    check_eq_int(rc, S0_ERR_CIC_CODE_TOO_LARGE, "bref_neg_oversized_nld1_code_too_large");
    check_cond(rep.checked_decls == 0u && rep.steps_used == 0u,
               "bref_neg_oversized_zeroes_report");
    check_cond(strcmp(s0_cic_err_str(S0_ERR_CIC_CODE_TOO_LARGE),
                      "E_BYTEARRAY_REF_CODE_TOO_LARGE") == 0,
               "bref_err_str_code_too_large_parity");

    out_ref.code_len.lo = S0_CIC_BYTEARRAY_REF_MAX_CODE_BYTES + 1u;
    out_ref.code_len.hi = 0u;
    memcpy(out_ref.blake3_digest, digest_64k, 32u);
    rc = s0_cic_verify_bytearray_ref_bytes(&out_ref, g_bref_code_128k, 65536u);
    check_eq_int(rc, S0_ERR_CIC_CODE_TOO_LARGE, "bref_neg_direct_oversized_code_too_large");
}

int main(int argc, char **argv) {
    const char *suite_dir = "tests/npkg-conformance-v1";
    if (argc >= 2) {
        suite_dir = argv[1];
    }

    test_blake3_kats();
    test_fips202_kats();
    test_lms_and_hss();
    test_npkg_conformance_suite(suite_dir);
    test_nld1_suite();
    test_hardened_elf64_v3_and_devkey(suite_dir);
    test_stage0_cic_suite();
    test_stage0_bytearray_ref_suite();

    if (g_checks_failed != 0) {
        fprintf(stderr, "STAGE0_PARITY_FAILED: passed=%d failed=%d\n",
                g_checks_passed, g_checks_failed);
        return 1;
    }
    printf("STAGE0_PARITY_PASSED: passed=%d failed=0 (BLAKE3+FIPS202+LMS/HSS+DEVKEY+24/24_NPKG+V3+RISCV64+ELF64+26_NLD1+STAGE0_CIC_18/18)\n",
           g_checks_passed);
    return 0;
}
