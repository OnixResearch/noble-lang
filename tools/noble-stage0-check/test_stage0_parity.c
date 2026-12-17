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
            s0_lmots_derive_kc(tree_i, q_be, zs, kc);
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

/* Build a rich valid NLD1 delta containing all 3 permitted axioms + Def + Thm + Ind. */
static void build_valid_nld1(nld1_builder *b, const s0_u8 base_hash[32]) {
    nb_init(b);
    /* Strings (0..9):
     * 0:"propext", 1:"Classical", 2:"choice", 3:"Quot", 4:"sound",
     * 5:"MyDef", 6:"MyThm", 7:"x", 8:"42", 9:"MyInd" */
    nb_str(b, "propext");
    nb_str(b, "Classical");
    nb_str(b, "choice");
    nb_str(b, "Quot");
    nb_str(b, "sound");
    nb_str(b, "MyDef");
    nb_str(b, "MyThm");
    nb_str(b, "x");
    nb_str(b, "42");
    nb_str(b, "MyInd");

    /* Names (1..9):
     * 1: propext
     * 2: Classical
     * 3: Classical.choice
     * 4: Quot
     * 5: Quot.sound
     * 6: MyDef
     * 7: MyThm
     * 8: x
     * 9: MyInd.#0 (Str + Num segment) */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 0u); /* 1 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 1u); /* 2 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 2u); nb_var_u32(b, 2u); /* 3 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 3u); /* 4 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 4u); nb_var_u32(b, 4u); /* 5 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 5u); /* 6 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 6u); /* 7 */
    nb_u8(b, S0_NLD1_NAME_STR); nb_var_u32(b, 0u); nb_var_u32(b, 7u); /* 8 */
    nb_u8(b, S0_NLD1_NAME_NUM); nb_var_u32(b, 6u); nb_var_u32(b, 0u); /* 9: MyDef.#0 */

    /* Levels (1..2): 1: Succ(0), 2: Max(1, 0) */
    nb_u8(b, S0_NLD1_LVL_SUCC); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_LVL_MAX); nb_var_u32(b, 1u); nb_var_u32(b, 0u);

    /* Exprs (0..5):
     * 0: Sort(0)
     * 1: BVar(0)
     * 2: ForallE(x, default, 0, 1)
     * 3: Lam(x, default, 0, 1)
     * 4: Const(MyDef, [])
     * 5: NatLit("42") */
    nb_u8(b, S0_NLD1_EXPR_SORT); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_EXPR_BVAR); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_EXPR_FORALL); nb_var_u32(b, 8u); nb_u8(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    nb_u8(b, S0_NLD1_EXPR_LAM); nb_var_u32(b, 8u); nb_u8(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 1u);
    nb_u8(b, S0_NLD1_EXPR_CONST); nb_var_u32(b, 6u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_EXPR_NAT_LIT); nb_var_u32(b, 8u);

    /* Decls (6):
     * 0: Axiom propext
     * 1: Axiom Classical.choice
     * 2: Axiom Quot.sound
     * 3: Def MyDef
     * 4: Thm MyThm (references MyDef)
     * 5: Ind MyDef.#0 (num_nested = 0) */
    nb_u8(b, S0_NLD1_DECL_AXIOM); nb_var_u32(b, 1u); nb_var_u32(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_AXIOM); nb_var_u32(b, 3u); nb_var_u32(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_AXIOM); nb_var_u32(b, 5u); nb_var_u32(b, 0u); nb_var_u32(b, 0u);
    nb_u8(b, S0_NLD1_DECL_DEF); nb_var_u32(b, 6u); nb_var_u32(b, 0u); nb_var_u32(b, 0u); nb_var_u32(b, 2u); nb_u8(b, 1u);
    nb_u8(b, S0_NLD1_DECL_THM); nb_var_u32(b, 7u); nb_var_u32(b, 0u); nb_var_u32(b, 4u); nb_var_u32(b, 3u);
    nb_u8(b, S0_NLD1_DECL_IND); nb_var_u32(b, 9u); nb_var_u32(b, 0u); nb_var_u32(b, 0u);
    nb_var_u32(b, 0u); nb_var_u32(b, 0u); /* num_params, num_indices */
    nb_var_u32(b, 1u); nb_var_u32(b, 9u); /* all = [9] */
    nb_var_u32(b, 0u); /* ctors = [] */
    nb_u8(b, 0u); /* ind_flags */
    nb_var_u32(b, 0u); /* num_nested = 0 */

    nb_finish(b, base_hash, 42u, 6u, 10u, 9u, 2u, 6u);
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
    check_cond(sum.axiom_count == 3u && sum.def_count == 1u && sum.thm_count == 1u,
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

    if (g_checks_failed != 0) {
        fprintf(stderr, "STAGE0_PARITY_FAILED: passed=%d failed=%d\n",
                g_checks_passed, g_checks_failed);
        return 1;
    }
    printf("STAGE0_PARITY_PASSED: passed=%d failed=0 (BLAKE3+FIPS202+LMS/HSS+24/24_NPKG+WX+22_NLD1)\n",
           g_checks_passed);
    return 0;
}
