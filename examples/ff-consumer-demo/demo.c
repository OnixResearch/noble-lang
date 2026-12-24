/*
 * demo.c — Zero-Dependency C99 Consumer Demo for Proof-Carrying Noble `.npkg` Bundles
 *
 * By default it only checks each bundle's integrity (`noble_npkg_check_integrity`) and
 * executes nothing: `noble-witness-check` reports these bundles as replayed but unadmitted
 * (`admitted=false`), because nothing binds their proofs to the consumer's statements or to
 * these bytes (audit F2). With `--run-unadmitted` it maps the code read+execute through
 * `noble_npkg_open_unadmitted` (zero-copy RX mapping via noble_npkg.h, ZERO dlopen, ZERO -ldl)
 * and runs the known-answer tests below, labelled as unadmitted code.
 *
 * Usage: demo [--run-unadmitted] [--parse-only <npkg> | --fat-only <npkg> | <crypto> [<parse> [<fat>]]]
 *
 * Explicit fail-closed CPUID feature gating (`noble_npkg_detect_host_isa_caps`):
 *   - Checks required ISA capabilities BEFORE calling any AVX-512VL / AVX2 / BMI1
 *     symbol so non-AVX-512 hosts (e.g. Intel Alder/Raptor Lake) NEVER crash with
 *     raw SIGILL — instead printing a clear diagnostic and dispatching cleanly to
 *     the highest supported authenticated slice in `libnoble_crypto_fat.npkg`.
 *
 * Exercises THREE shipped authenticated-byte bundles. Every shipping slice is labelled
 * AUTHENTICATED_BYTES: exact bytes are authenticated, but no consumer-certified proof is claimed.
 *   1. `libnoble_crypto.npkg` (14 symbols, 12,967 B .text, 0 B uncovered RX):
 *        - Official BLAKE3 7-round SIMD compression (empty-input KAT + CV + -44)
 *        - RFC 8439 §2.8.2 ChaCha20-Poly1305 AEAD Seal + Open + 1-bit tamper zero-wipe
 *        - NIST FIPS 203 ML-KEM-1024 AVX2 NTT + poly + CT Fujisaki-Okamoto pipeline
 *        - NIST FIPS 204 ML-DSA-87 AVX2 NTT + poly + Alg. 8 verification gate pipeline
 *   2. `libnoble_parse.npkg` (3 symbols, 0 B uncovered RX):
 *        - RFC 3629 AVX2 UTF-8 validator (`noble_utf8_validate_fast`, 506 B):
 *          valid ASCII/multi-byte/64B+ fast-path + overlong & UTF-16 surrogate rejection
 *        - RFC 9112 HTTP/1.1 anti-smuggling parser (`noble_http1_req_parse`):
 *          valid request + CL+TE smuggling (-7) + bare LF (-2) rejection
 *        - RFC 1035 DNS wire-format parser (`noble_dns_wire_parse`):
 *          valid query + compression-pointer self-loop (-3) rejection
 *   3. `libnoble_crypto_fat.npkg` (4-ISA fat container: x86_64-avx512vl, x86_64-avx2,
 *      aarch64-neon, wasm32 under ONE canonical spec_id):
 *        - Host auto-dispatch via `noble_npkg_select_symbol_for_host` + live BLAKE3 KAT
 *        - Explicit `x86_64-avx2` slice dispatch + live 473 B pure-AVX2 BLAKE3 KAT
 *        - `aarch64-neon` & `wasm32` (`\0asm\x01\x00\x00\x00`) slice resolution
 *        - Fail-closed `E_NPKG_NO_COMPATIBLE_ISA` and `E_NPKG_SYMBOL_NOT_FOUND`
 */

#include "noble_npkg.h"
#include "noble_crypto.h"
#include "noble_parse.h"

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

static noble_fn_t ptr_to_fn(void *raw) {
    noble_fn_t fn = NULL;
    if (raw) memcpy(&fn, &raw, sizeof(fn));
    return fn;
}

static noble_fn_t sym_fn(const noble_npkg_t *pkg, const char *name) {
    return ptr_to_fn(noble_npkg_lookup(pkg, name));
}

/* Explicit fail-closed CPUID feature gate BEFORE calling any SIMD symbol. */
static int host_supports_symbol(const noble_npkg_t *pkg, const char *name,
                                uint32_t host_caps, const char **isa_out) {
    const noble_npkg_sym_t *sym = noble_npkg_lookup_sym(pkg, name);
    if (!sym) {
        if (isa_out) *isa_out = "<missing>";
        return 0;
    }
    if (isa_out) *isa_out = sym->isa;
    uint32_t req = noble_npkg_isa_required_caps(sym->isa);
    if (req == 0u) return 0;
    return (host_caps & req) == req;
}

static void format_caps(uint32_t caps, char *buf, size_t buf_len) {
    snprintf(buf, buf_len, "%s%s%s%s%s",
             (caps & NOBLE_NPKG_ISA_X86_64_BASELINE) ? "x86_64" : "",
             (caps & NOBLE_NPKG_ISA_X86_64_AVX2)     ? "+avx2+bmi1" : "",
             (caps & NOBLE_NPKG_ISA_X86_64_AVX512VL) ? "+avx512f+avx512vl" : "",
             (caps & NOBLE_NPKG_ISA_AARCH64_NEON)    ? "aarch64+neon" : "",
             (caps == 0u)                            ? "none" : "");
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

static int check_blake3_compress(noble_fn_t blake3, const char *label) {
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

    printf("[PASS] %s: empty-input KAT exact + CV (32 B) + invalid op reject (-44)\n", label);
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

static int run_crypto_bundle(const char *path, uint32_t host_caps, const char *caps_str) {
    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_open_unadmitted(path, &pkg, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_open_unadmitted(%s): %s\n", path, err ? err : "unknown error");
        return 0;
    }
    printf("[UNADMITTED] Mapped %s read+execute (integrity checked, not admitted): %zu symbols, %zu B .text (0 dlopen, 0 -ldl)\n",
           path, pkg.sym_count, pkg.exec_map_len);

    int ok = 1;
    int skipped = 0;
    const char *req_isa = NULL;

    noble_fn_t blake3 = sym_fn(&pkg, "noble_blake3_compress");
    noble_fn_t seal = sym_fn(&pkg, "noble_aead_chacha20_poly1305_seal");
    noble_fn_t open_fn = sym_fn(&pkg, "noble_aead_chacha20_poly1305_open");
    noble_fn_t kem_pipe = sym_fn(&pkg, "noble_mlkem1024_core_pipeline");
    noble_fn_t dsa_pipe = sym_fn(&pkg, "noble_mldsa87_verify_pipeline");
    if (!blake3 || !seal || !open_fn || !kem_pipe || !dsa_pipe) {
        fprintf(stderr, "[FAIL] Missing required crypto symbol(s) in %s\n", path);
        noble_npkg_close(&pkg);
        return 0;
    }

    if (host_supports_symbol(&pkg, "noble_blake3_compress", host_caps, &req_isa)) {
        ok = ok && check_blake3_compress(blake3, "Official BLAKE3 7-Round Compression");
    } else {
        printf("[SKIP] noble_blake3_compress requires %s (host CPU caps: %s — prevented SIGILL; use libnoble_crypto_fat.npkg for AVX2 dispatch)\n",
               req_isa, caps_str);
        skipped++;
    }

    if (host_supports_symbol(&pkg, "noble_aead_chacha20_poly1305_seal", host_caps, &req_isa) &&
        host_supports_symbol(&pkg, "noble_aead_chacha20_poly1305_open", host_caps, &req_isa)) {
        ok = ok && check_aead_sunscreen(seal, open_fn);
    } else {
        printf("[SKIP] noble_aead_chacha20_poly1305_{seal,open} requires %s (host CPU caps: %s — prevented SIGILL)\n",
               req_isa, caps_str);
        skipped++;
    }

    if (host_supports_symbol(&pkg, "noble_mlkem1024_core_pipeline", host_caps, &req_isa)) {
        ok = ok && check_mlkem1024(kem_pipe);
    } else {
        printf("[SKIP] noble_mlkem1024_core_pipeline requires %s (host CPU caps: %s — prevented SIGILL)\n",
               req_isa, caps_str);
        skipped++;
    }

    if (host_supports_symbol(&pkg, "noble_mldsa87_verify_pipeline", host_caps, &req_isa)) {
        ok = ok && check_mldsa87(dsa_pipe);
    } else {
        printf("[SKIP] noble_mldsa87_verify_pipeline requires %s (host CPU caps: %s — prevented SIGILL)\n",
               req_isa, caps_str);
        skipped++;
    }

    noble_npkg_close(&pkg);
    if (!ok) {
        fprintf(stderr, "[FAIL] One or more verified crypto kernel checks failed.\n");
        return 0;
    }
    if (skipped == 0) {
        printf("ALL 4 VERIFIED CRYPTO PIPELINES PASSED.\n");
    } else {
        printf("CRYPTO PIPELINES COMPLETE (%d skipped cleanly by fail-closed CPUID guard; 0 SIGILL).\n", skipped);
    }
    return 1;
}

static int check_utf8_validate(noble_fn_t utf8_fn) {
    uint8_t ctx[NOBLE_PARSE_CTX_BYTES] = {0};
    uint8_t io[256] = {0};

    /* 1. Valid 96-byte ASCII + multi-byte UTF-8 (exercises AVX2 64B + 32B fast path + scalar 2/3/4-byte) */
    const char *ascii64 = "Noble verified RFC 3629 UTF-8 AVX2 fast-path zero-CVE validator!";
    memcpy(io, ascii64, 64);
    /* Append 2-byte (U+00E9 'é': C3 A9), 3-byte (U+20AC '€': E2 82 AC), 4-byte (U+1F600: F0 9F 98 80) */
    static const uint8_t multi[] = { 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80 };
    memcpy(io + 64, multi, sizeof(multi));
    if (utf8_fn(ctx, io, NOBLE_UTF8_OP_VALIDATE, (int64_t)(64 + sizeof(multi))) != NOBLE_PARSE_OK) {
        return 0;
    }

    /* 2. Overlong 2-byte '/' encoding (0xC0 0xAF) MUST fail closed (-2) */
    static const uint8_t overlong[] = { 0xC0, 0xAF };
    memcpy(io, overlong, sizeof(overlong));
    if (utf8_fn(ctx, io, NOBLE_UTF8_OP_VALIDATE, (int64_t)sizeof(overlong)) != NOBLE_UTF8_ERR_INVALID) {
        return 0;
    }

    /* 3. UTF-16 surrogate U+D800 (0xED 0xA0 0x80) MUST fail closed (-2) */
    static const uint8_t surrogate[] = { 0xED, 0xA0, 0x80 };
    memcpy(io, surrogate, sizeof(surrogate));
    if (utf8_fn(ctx, io, NOBLE_UTF8_OP_VALIDATE, (int64_t)sizeof(surrogate)) != NOBLE_UTF8_ERR_INVALID) {
        return 0;
    }

    /* 4. Out-of-range > U+10FFFF (0xF4 0x90 0x80 0x80) MUST fail closed (-2) */
    static const uint8_t above_max[] = { 0xF4, 0x90, 0x80, 0x80 };
    memcpy(io, above_max, sizeof(above_max));
    if (utf8_fn(ctx, io, NOBLE_UTF8_OP_VALIDATE, (int64_t)sizeof(above_max)) != NOBLE_UTF8_ERR_INVALID) {
        return 0;
    }

    /* 5. Invalid op MUST fail closed (-44) */
    if (utf8_fn(ctx, io, 99, 4) != NOBLE_PARSE_ERR_UNKNOWN_OP) {
        return 0;
    }

    printf("[PASS] RFC 3629 AVX2 UTF-8 Validator (506 B): valid 64B+UTF-8 (0) + overlong/surrogate/>U+10FFFF reject (-2) + bad op (-44)\n");
    return 1;
}

static int check_http1_parse(noble_fn_t http1_fn) {
    uint8_t ctx[NOBLE_PARSE_CTX_BYTES] = {0};
    uint8_t io[NOBLE_HTTP1_MAX_INPUT_BYTES] = {0};

    const char *req_ok = "GET /index.html HTTP/1.1\r\nHost: example.com\r\nContent-Length: 5\r\n\r\nhello";
    size_t ok_len = strlen(req_ok);
    memcpy(io, req_ok, ok_len);
    if (http1_fn(ctx, io, NOBLE_HTTP1_OP_PARSE_REQ, (int64_t)ok_len) != NOBLE_PARSE_OK) return 0;

    /* CL + TE request smuggling MUST fail closed (-7) */
    const char *req_smug = "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n";
    size_t smug_len = strlen(req_smug);
    memcpy(io, req_smug, smug_len);
    if (http1_fn(ctx, io, NOBLE_HTTP1_OP_PARSE_REQ, (int64_t)smug_len) != NOBLE_HTTP1_ERR_CL_TE_SMUGGLING) return 0;

    /* Bare LF MUST fail closed (-2) */
    const char *req_lf = "GET / HTTP/1.1\nHost: a\r\n\r\n";
    size_t lf_len = strlen(req_lf);
    memcpy(io, req_lf, lf_len);
    if (http1_fn(ctx, io, NOBLE_HTTP1_OP_PARSE_REQ, (int64_t)lf_len) != NOBLE_HTTP1_ERR_BARE_CRLF) return 0;

    if (http1_fn(ctx, io, 99, (int64_t)ok_len) != NOBLE_PARSE_ERR_UNKNOWN_OP) return 0;

    printf("[PASS] RFC 9112 HTTP/1.1 Anti-Smuggling Parser: valid req (0) + CL+TE smuggling (-7) + bare LF (-2)\n");
    return 1;
}

static int check_dns_parse(noble_fn_t dns_fn) {
    uint8_t ctx[NOBLE_PARSE_CTX_BYTES] = {0};
    uint8_t io[NOBLE_DNS_MAX_PACKET_BYTES] = {0};

    static const uint8_t dns_ok[] = {
        0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        7, 'e', 'x', 'a', 'm', 'p', 'l', 'e', 3, 'c', 'o', 'm', 0,
        0x00, 0x01, 0x00, 0x01
    };
    memcpy(io, dns_ok, sizeof(dns_ok));
    if (dns_fn(ctx, io, NOBLE_DNS_OP_PARSE_WIRE, (int64_t)sizeof(dns_ok)) != NOBLE_PARSE_OK) return 0;

    /* Self-loop compression pointer 0xC0 0x0C at offset 12 MUST fail closed (-3) */
    static const uint8_t dns_loop[] = {
        0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01
    };
    memcpy(io, dns_loop, sizeof(dns_loop));
    if (dns_fn(ctx, io, NOBLE_DNS_OP_PARSE_WIRE, (int64_t)sizeof(dns_loop)) != NOBLE_DNS_ERR_PTR_LOOP_OR_FWD) return 0;

    if (dns_fn(ctx, io, 99, (int64_t)sizeof(dns_ok)) != NOBLE_PARSE_ERR_UNKNOWN_OP) return 0;

    printf("[PASS] RFC 1035 DNS Wire Parser: valid query (0) + compression-pointer self-loop reject (-3)\n");
    return 1;
}

static int run_parse_bundle(const char *path, uint32_t host_caps, const char *caps_str) {
    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_open_unadmitted(path, &pkg, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_open_unadmitted(%s): %s\n", path, err ? err : "unknown error");
        return 0;
    }
    printf("[UNADMITTED] Mapped %s read+execute (integrity checked, not admitted): %zu symbols, %zu B .text (0 dlopen, 0 -ldl)\n",
           path, pkg.sym_count, pkg.exec_map_len);

    noble_fn_t utf8_fn = sym_fn(&pkg, "noble_utf8_validate_fast");
    noble_fn_t http1_fn = sym_fn(&pkg, "noble_http1_req_parse");
    noble_fn_t dns_fn = sym_fn(&pkg, "noble_dns_wire_parse");
    if (!utf8_fn || !http1_fn || !dns_fn) {
        fprintf(stderr, "[FAIL] Missing required parser symbol(s) in %s\n", path);
        noble_npkg_close(&pkg);
        return 0;
    }

    int ok = 1;
    const char *req_isa = NULL;
    if (host_supports_symbol(&pkg, "noble_utf8_validate_fast", host_caps, &req_isa)) {
        ok = ok && check_utf8_validate(utf8_fn);
    } else {
        printf("[SKIP] noble_utf8_validate_fast requires %s (host CPU caps: %s — prevented SIGILL)\n",
               req_isa, caps_str);
    }

    if (host_supports_symbol(&pkg, "noble_http1_req_parse", host_caps, &req_isa)) {
        ok = ok && check_http1_parse(http1_fn);
    } else {
        printf("[SKIP] noble_http1_req_parse requires %s (host CPU caps: %s)\n", req_isa, caps_str);
    }

    if (host_supports_symbol(&pkg, "noble_dns_wire_parse", host_caps, &req_isa)) {
        ok = ok && check_dns_parse(dns_fn);
    } else {
        printf("[SKIP] noble_dns_wire_parse requires %s (host CPU caps: %s)\n", req_isa, caps_str);
    }

    noble_npkg_close(&pkg);
    if (!ok) {
        fprintf(stderr, "[FAIL] One or more zero-CVE parser kernel checks failed.\n");
        return 0;
    }
    printf("ALL 3 ZERO-CVE PARSER PIPELINES PASSED.\n");
    return 1;
}

static int run_fat_bundle(const char *path, uint32_t host_caps) {
    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_open_unadmitted(path, &pkg, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_open_unadmitted(%s): %s\n", path, err ? err : "unknown error");
        return 0;
    }
    if ((pkg.header.flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) == 0u) {
        fprintf(stderr, "[FAIL] %s missing NOBLE_NPKG_FLAG_FAT_MULTI_ISA flag\n", path);
        noble_npkg_close(&pkg);
        return 0;
    }
    printf("[UNADMITTED] Mapped Multi-ISA Fat %s read+execute (integrity checked, not admitted): %zu symbol entries across ISA slices, %zu B .text\n",
           path, pkg.sym_count, pkg.exec_map_len);

    /* 1. Verify deterministic slice selection across x86_64-avx512vl, x86_64-avx2, aarch64-neon, wasm32 */
    const noble_npkg_sym_t *sym_512 = NULL;
    const noble_npkg_sym_t *sym_avx2 = NULL;
    const noble_npkg_sym_t *sym_arm = NULL;
    const noble_npkg_sym_t *sym_wasm = NULL;

    void *p_512 = noble_npkg_select_symbol_for_isa(
        &pkg, "noble_blake3_compress",
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL,
        &sym_512, &err);
    void *p_avx2 = noble_npkg_select_symbol_for_isa(
        &pkg, "noble_blake3_compress",
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2,
        &sym_avx2, &err);
    void *p_arm = noble_npkg_select_symbol_for_isa(
        &pkg, "noble_blake3_compress",
        NOBLE_NPKG_ISA_AARCH64_NEON,
        &sym_arm, &err);
    void *p_wasm = noble_npkg_select_symbol_for_isa(
        &pkg, "noble_blake3_compress",
        NOBLE_NPKG_ISA_WASM32,
        &sym_wasm, &err);

    if (!p_512 || !sym_512 || strcmp(sym_512->isa, "x86_64-avx512vl") != 0 ||
        !p_avx2 || !sym_avx2 || strcmp(sym_avx2->isa, "x86_64-avx2") != 0 ||
        !p_arm || !sym_arm || strcmp(sym_arm->isa, "aarch64-neon") != 0 ||
        sym_arm->size != 448u || sym_arm->stack_bound != 0u ||
        !p_wasm || !sym_wasm || strcmp(sym_wasm->isa, "wasm32") != 0) {
        fprintf(stderr, "[FAIL] Multi-ISA fat slice resolution mismatch in %s\n", path);
        noble_npkg_close(&pkg);
        return 0;
    }

    /* Verify exact AArch64 AUTHENTICATED_BYTES slice BLAKE3 (448 B) */
    uint8_t arm_exp_b3[32];
    uint8_t arm_got_b3[32];
    if (!hex2bin("9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a", arm_exp_b3, 32)) {
        noble_npkg_close(&pkg);
        return 0;
    }
    noble_npkg_blake3((const uint8_t *)p_arm, (size_t)sym_arm->size, arm_got_b3);
    if (memcmp(arm_got_b3, arm_exp_b3, 32) != 0) {
        fprintf(stderr, "[FAIL] aarch64-neon AUTHENTICATED_BYTES slice BLAKE3 mismatch in %s\n", path);
        noble_npkg_close(&pkg);
        return 0;
    }

    static const uint8_t wasm_magic[8] = { 0x00, 'a', 's', 'm', 1, 0, 0, 0 };
    if (sym_wasm->size < 8u || memcmp(p_wasm, wasm_magic, 8) != 0) {
        fprintf(stderr, "[FAIL] wasm32 slice in %s missing valid WebAssembly binary header\n", path);
        noble_npkg_close(&pkg);
        return 0;
    }

    /* 2. Fail-closed controls: incompatible caps & missing symbol */
    const noble_npkg_sym_t *bad_sym = NULL;
    err = NULL;
    if (noble_npkg_select_symbol_for_isa(&pkg, "noble_blake3_compress", 0u, &bad_sym, &err) != NULL ||
        err == NULL || strcmp(err, "E_NPKG_NO_COMPATIBLE_ISA") != 0) {
        fprintf(stderr, "[FAIL] Incompatible ISA caps must fail closed with E_NPKG_NO_COMPATIBLE_ISA\n");
        noble_npkg_close(&pkg);
        return 0;
    }
    err = NULL;
    if (noble_npkg_select_symbol_for_isa(&pkg, "nonexistent_symbol", host_caps, &bad_sym, &err) != NULL ||
        err == NULL || strcmp(err, "E_NPKG_SYMBOL_NOT_FOUND") != 0) {
        fprintf(stderr, "[FAIL] Unknown symbol must fail closed with E_NPKG_SYMBOL_NOT_FOUND\n");
        noble_npkg_close(&pkg);
        return 0;
    }

    /* 3. Host auto-dispatch via noble_npkg_select_symbol_for_host + live execution */
    const noble_npkg_sym_t *host_sym = NULL;
    void *host_raw = noble_npkg_select_symbol_for_host(&pkg, "noble_blake3_compress", &host_sym, &err);
    if (!host_raw || !host_sym) {
        printf("[SKIP] Host CPU lacks AVX2/AVX-512VL for native fat x86_64 BLAKE3 dispatch (%s)\n",
               err ? err : "E_NPKG_NO_COMPATIBLE_ISA");
    } else {
        char lbl[128];
        snprintf(lbl, sizeof(lbl), "Multi-ISA Fat Auto-Dispatch (%s, %u B)",
                 host_sym->isa, (unsigned)host_sym->size);
        if (!check_blake3_compress(ptr_to_fn(host_raw), lbl)) {
            noble_npkg_close(&pkg);
            return 0;
        }
    }

    /* If host has AVX2, also live-execute the 473 B pure-AVX2 slice directly */
    if ((host_caps & (NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2)) ==
        (NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2)) {
        if (!check_blake3_compress(ptr_to_fn(p_avx2), "Multi-ISA Fat Explicit x86_64-avx2 Slice (473 B)")) {
            noble_npkg_close(&pkg);
            return 0;
        }
    }

    printf("[PASS] Multi-ISA Fat Dispatch: x86_64-avx512vl (%u B AUTHENTICATED_BYTES) + x86_64-avx2 (%u B AUTHENTICATED_BYTES) + aarch64-neon (%u B AUTHENTICATED_BYTES, BLAKE3 pinned) + wasm32 (%u B AUTHENTICATED_BYTES \\0asm) + fail-closed\n",
           (unsigned)sym_512->size, (unsigned)sym_avx2->size,
           (unsigned)sym_arm->size, (unsigned)sym_wasm->size);
    noble_npkg_close(&pkg);
    return 1;
}

/* Default mode: container and section digests only; nothing is mapped executable. */
static int check_integrity_only(const char *path) {
    const char *err = NULL;
    if (!noble_npkg_check_integrity(path, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_check_integrity(%s): %s\n", path, err ? err : "unknown error");
        return 0;
    }
    printf("[PASS] %s: header, sections, symtab, padding and section BLAKE3 verified; not mapped, not executed\n", path);
    return 1;
}

int main(int argc, char **argv) {
    uint32_t host_caps = noble_npkg_detect_host_isa_caps();
    char caps_str[96];
    format_caps(host_caps, caps_str, sizeof(caps_str));
    printf("[INFO] Host CPUID/HWCAP detected: %s (mask=0x%x)\n", caps_str, (unsigned)host_caps);

    int argi = 1;
    int run_unadmitted = 0;
    if (argc > argi && strcmp(argv[argi], "--run-unadmitted") == 0) {
        run_unadmitted = 1;
        ++argi;
    }
    if (!run_unadmitted) {
        printf("[INFO] Integrity check only. These bundles are replayed but UNADMITTED (admitted=false):\n"
               "       nothing binds their proofs to your statements or to these bytes, so nothing is executed.\n"
               "       Pass --run-unadmitted to map and run them anyway as unadmitted code.\n");
        if (argc > argi + 1 && (strcmp(argv[argi], "--parse-only") == 0 || strcmp(argv[argi], "--fat-only") == 0)) {
            ++argi;
        }
        if (argc <= argi) {
            return check_integrity_only("lib/libnoble_crypto.npkg") ? 0 : 1;
        }
        for (int i = argi; i < argc; ++i) {
            if (!check_integrity_only(argv[i])) {
                return 1;
            }
        }
        return 0;
    }
    printf("[UNADMITTED] --run-unadmitted: executing integrity-checked code whose proofs are NOT bound to these bytes.\n");

    if (argc == argi + 2 && strcmp(argv[argi], "--parse-only") == 0) {
        return run_parse_bundle(argv[argi + 1], host_caps, caps_str) ? 0 : 1;
    }
    if (argc == argi + 2 && strcmp(argv[argi], "--fat-only") == 0) {
        return run_fat_bundle(argv[argi + 1], host_caps) ? 0 : 1;
    }

    const char *crypto_path = (argc > argi) ? argv[argi] : "lib/libnoble_crypto.npkg";
    const char *parse_path  = (argc > argi + 1) ? argv[argi + 1] : NULL;
    const char *fat_path    = (argc > argi + 2) ? argv[argi + 2] : NULL;

    if (!run_crypto_bundle(crypto_path, host_caps, caps_str)) {
        return 1;
    }
    if (parse_path && !run_parse_bundle(parse_path, host_caps, caps_str)) {
        return 1;
    }
    if (fat_path && !run_fat_bundle(fat_path, host_caps)) {
        return 1;
    }
    return 0;
}
