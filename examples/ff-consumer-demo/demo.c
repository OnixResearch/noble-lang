/*
 * demo.c — Zero-Dependency C99 Consumer Demo for Proof-Carrying libnoble_crypto.npkg
 *
 * Loads verbatim Lean-4.35-proved x86-64 machine code directly via zero-copy
 * mmap(PROT_READ | PROT_EXEC) using noble_npkg.h — ZERO dlopen, ZERO -ldl,
 * ZERO Nix/Rust/Lean runtime dependencies.
 *
 * Exercises 4 verified cryptographic pipelines directly from the 14-symbol .npkg:
 *   1. Official BLAKE3 7-round SIMD compression (empty-input KAT + CV + fail-closed -44)
 *   2. RFC 8439 §2.8.2 ChaCha20-Poly1305 AEAD Seal + Open + 1-bit tamper zero-wipe
 *   3. NIST FIPS 203 ML-KEM-1024 AVX2 NTT + poly + CT Fujisaki-Okamoto pipeline
 *   4. NIST FIPS 204 ML-DSA-87 AVX2 NTT + poly + Alg. 8 verification gate pipeline
 */

#include "noble_npkg.h"
#include "noble_crypto.h"

#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef int64_t (*noble_fn_t)(uint8_t *, uint8_t *, int64_t, int64_t);

static int hex2bin(const char *hex, uint8_t *out, size_t n) {
    if (strlen(hex) != n * 2) return 0;
    for (size_t i = 0; i < n; ++i) {
        unsigned v[2];
        for (int k = 0; k < 2; ++k) {
            char c = hex[i * 2 + (size_t)k];
            if (c >= '0' && c <= '9')      v[k] = (unsigned)(c - '0');
            else if (c >= 'a' && c <= 'f') v[k] = (unsigned)(c - 'a' + 10);
            else if (c >= 'A' && c <= 'F') v[k] = (unsigned)(c - 'A' + 10);
            else return 0;
        }
        out[i] = (uint8_t)((v[0] << 4) | v[1]);
    }
    return 1;
}

static noble_fn_t sym_fn(const noble_npkg_t *pkg, const char *name) {
    void *raw = noble_npkg_lookup(pkg, name);
    noble_fn_t fn = NULL;
    if (raw) memcpy(&fn, &raw, sizeof(fn));
    return fn;
}

static void wr16(uint8_t *p, uint16_t v) { p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); }
static void wr32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static uint32_t rd32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint64_t rd64(const uint8_t *p) {
    return (uint64_t)rd32(p) | ((uint64_t)rd32(p + 4) << 32);
}

static int check_blake3_compress(noble_fn_t blake3) {
    static const uint32_t iv[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    uint8_t ctx[NOBLE_BLAKE3_COMPRESS_CTX_BYTES] = {0};
    uint8_t io[NOBLE_BLAKE3_COMPRESS_IO_BYTES] = {0};
    uint8_t exp_hash[32];
    if (!hex2bin("af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262", exp_hash, 32)) {
        return 0;
    }
    for (size_t i = 0; i < 8; ++i) wr32(ctx + i * 4, iv[i]);
    wr32(ctx + 40, 0u);
    wr32(ctx + 44, NOBLE_BLAKE3_FLAG_CHUNK_START | NOBLE_BLAKE3_FLAG_CHUNK_END | NOBLE_BLAKE3_FLAG_ROOT);

    /* op=1 (64 B full output): verify exact official BLAKE3 empty-input digest */
    if (blake3(ctx, io, NOBLE_BLAKE3_OP_COMPRESS_FULL, 0) != 64 ||
        memcmp(io + 64, exp_hash, 32) != 0) return 0;

    /* op=2 (32 B CV): verify exact 32 B digest and zero mutation of io[96..128) */
    memset(io + 64, 0xCC, 64);
    if (blake3(ctx, io, NOBLE_BLAKE3_OP_COMPRESS_CV, 0) != 32 ||
        memcmp(io + 64, exp_hash, 32) != 0) return 0;
    for (size_t i = 96; i < 128; ++i) if (io[i] != 0xCCu) return 0;

    /* Invalid op MUST fail closed (-44) with zero memory mutation */
    uint8_t ctx_snap[NOBLE_BLAKE3_COMPRESS_CTX_BYTES];
    uint8_t io_snap[NOBLE_BLAKE3_COMPRESS_IO_BYTES];
    memcpy(ctx_snap, ctx, sizeof(ctx));
    memcpy(io_snap, io, sizeof(io));
    if (blake3(ctx, io, 99, 0) != NOBLE_CRYPTO_ERR_UNKNOWN_OP ||
        memcmp(ctx, ctx_snap, sizeof(ctx)) != 0 ||
        memcmp(io, io_snap, sizeof(io)) != 0) return 0;

    printf("[PASS] Official BLAKE3 7-Round Compression: empty-input KAT exact + CV (32 B) + invalid op reject (-44)\n");
    return 1;
}

static int check_aead_sunscreen(noble_fn_t seal, noble_fn_t open_fn) {
    uint8_t ctx[NOBLE_AEAD_CTX_BYTES] = {0}, io[256] = {0};
    uint8_t aad[12], pt[114], exp_ct[114], exp_tag[16];
    const char *msg = "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    if (!hex2bin("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f", ctx, 32) ||
        !hex2bin("070000004041424344454647", ctx + 32, 12) ||
        !hex2bin("50515253c0c1c2c3c4c5c6c7", aad, 12) ||
        !hex2bin("d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6"
                 "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36"
                 "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc"
                 "3ff4def08e4b7a9de576d26586cec64b6116", exp_ct, 114) ||
        !hex2bin("1ae10b594f09e26a7e902ecbd0600691", exp_tag, 16)) return 0;

    memcpy(pt, msg, 114);
    memcpy(io, aad, 12);
    memcpy(io + 12, pt, 114);

    if (seal(ctx, io, 12, 114) != 114 || memcmp(io + 12, exp_ct, 114) != 0 ||
        memcmp(ctx + 48, exp_tag, 16) != 0) return 0;
    if (open_fn(ctx, io, 12, 114) != 114 || memcmp(io + 12, pt, 114) != 0) return 0;

    /* 1-bit ciphertext tamper MUST fail closed (-33) and zero-wipe all 114 plaintext bytes */
    memcpy(io + 12, exp_ct, 114);
    io[12 + 57] ^= 0x01u;
    if (open_fn(ctx, io, 12, 114) != NOBLE_CRYPTO_ERR_TAG_MISMATCH) return 0;
    for (size_t i = 0; i < 114; ++i) if (io[12 + i] != 0u) return 0;
    printf("[PASS] RFC 8439 §2.8.2 AEAD ChaCha20-Poly1305: seal + open + 1-bit tamper reject (-33) & 114 B zero-wipe\n");
    return 1;
}

static int check_mlkem1024(noble_fn_t kem_pipe) {
    uint8_t ctx[NOBLE_MLKEM1024_CORE_PIPELINE_CTX_BYTES] = {0};
    uint8_t io[NOBLE_MLKEM1024_CORE_PIPELINE_IO_BYTES] = {0};
    uint8_t k_prime[32], k_bar[32];
    if (!hex2bin("1111111111111111222222222222222233333333333333334444444444444444", k_prime, 32) ||
        !hex2bin("bebafecaefbeadde67452301cefaedfe10325476efcdab895a5a5a5aa5a5a5a5", k_bar, 32)) return 0;
    memcpy(ctx + 1024, k_prime, 32);
    memcpy(ctx + 1056, k_bar, 32);
    for (size_t i = 0; i < 256; ++i) {
        uint16_t g = (uint16_t)((i * 13u + 5u) % 3329u), e = (uint16_t)((i * 7u + 11u) % 3329u);
        wr16(io + i * 2, (i == 0) ? 1u : 0u);
        wr16(io + 512 + i * 2, g);
        wr16(ctx + 1280 + i * 2, e);
        wr16(io + 1536 + i * 2, (uint16_t)((g + e) % 3329u));
    }
    if (kem_pipe(ctx, io, NOBLE_MLKEM1024_CORE_PIPELINE_OP_RUN, 0) != 1 ||
        memcmp(ctx + 1152, k_prime, 32) != 0 || memcmp(io + 1024, io + 1536, 512) != 0) return 0;

    /* 1-bit mismatch in expected ciphertext polynomial -> CT FO implicit rejection (K_bar) */
    for (size_t i = 0; i < 256; ++i) {
        wr16(io + i * 2, (i == 0) ? 1u : 0u);
        wr16(io + 512 + i * 2, (uint16_t)((i * 13u + 5u) % 3329u));
    }
    io[1536 + 200] ^= 0x01u;
    if (kem_pipe(ctx, io, NOBLE_MLKEM1024_CORE_PIPELINE_OP_RUN, 0) != 0 ||
        memcmp(ctx + 1152, k_bar, 32) != 0) return 0;
    printf("[PASS] NIST FIPS 203 ML-KEM-1024 Core Pipeline: AVX2 NTT + poly + CT FO accept (K') & implicit-reject (K_bar)\n");
    return 1;
}

static int check_mldsa87(noble_fn_t dsa_pipe) {
    uint8_t ctx[NOBLE_MLDSA87_VERIFY_PIPELINE_CTX_BYTES] = {0};
    uint8_t io[NOBLE_MLDSA87_VERIFY_PIPELINE_IO_BYTES] = {0};
    for (size_t i = 0; i < 64; ++i) ctx[2048 + i] = ctx[2112 + i] = (uint8_t)((i * 23u + 7u) & 0xFFu);
    for (size_t i = 0; i < 256; ++i) {
        uint32_t z = (uint32_t)((i * 4099u + 123u) % 8380417u), t = (uint32_t)((i * 7919u + 456u) % 8380417u);
        wr32(io + i * 4, (i == 0) ? 1u : 0u);
        wr32(io + 1024 + i * 4, z);
        wr32(ctx + 2240 + i * 4, t);
    }
    if (dsa_pipe(ctx, io, 524167, 75) != 0 || rd64(ctx + 2176) != 1ULL) return 0;
    for (size_t i = 0; i < 256; ++i) {
        uint32_t z = (uint32_t)((i * 4099u + 123u) % 8380417u), t = (uint32_t)((i * 7919u + 456u) % 8380417u);
        if (rd32(io + 2048 + i * 4) != (z + 8380417u - t) % 8380417u) return 0;
    }
    /* Out-of-bound ||z||_inf = 524168 MUST fail closed (-55, flag = 0) */
    for (size_t i = 0; i < 256; ++i) {
        wr32(io + i * 4, (i == 0) ? 1u : 0u);
        wr32(io + 1024 + i * 4, (uint32_t)((i * 4099u + 123u) % 8380417u));
    }
    if (dsa_pipe(ctx, io, NOBLE_MLDSA87_Z_NORM_BOUND, 75) != NOBLE_CRYPTO_ERR_DSA_REJECT ||
        rd64(ctx + 2176) != 0ULL) return 0;
    printf("[PASS] NIST FIPS 204 ML-DSA-87 Verify Pipeline: AVX2 NTT + poly sub + CT gate accept (0) & norm reject (-55)\n");
    return 1;
}

int main(int argc, char **argv) {
    const char *path = (argc >= 2) ? argv[1] : "lib/libnoble_crypto.npkg";
    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_open(path, &pkg, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_open(%s): %s\n", path, err ? err : "unknown error");
        return 1;
    }
    printf("[OK]   Opened %s via zero-copy mmap(PROT_READ|PROT_EXEC): %zu symbols, %zu B .text (0 dlopen, 0 -ldl)\n",
           path, pkg.sym_count, pkg.exec_map_len);

    noble_fn_t blake3 = sym_fn(&pkg, "noble_blake3_compress");
    noble_fn_t seal = sym_fn(&pkg, "noble_aead_chacha20_poly1305_seal");
    noble_fn_t open_fn = sym_fn(&pkg, "noble_aead_chacha20_poly1305_open");
    noble_fn_t kem_pipe = sym_fn(&pkg, "noble_mlkem1024_core_pipeline");
    noble_fn_t dsa_pipe = sym_fn(&pkg, "noble_mldsa87_verify_pipeline");
    int ok = blake3 && seal && open_fn && kem_pipe && dsa_pipe
          && check_blake3_compress(blake3)
          && check_aead_sunscreen(seal, open_fn)
          && check_mlkem1024(kem_pipe)
          && check_mldsa87(dsa_pipe);
    noble_npkg_close(&pkg);
    if (!ok) {
        fprintf(stderr, "[FAIL] One or more verified crypto kernel checks failed.\n");
        return 1;
    }
    printf("ALL 4 VERIFIED CRYPTO PIPELINES PASSED.\n");
    return 0;
}
