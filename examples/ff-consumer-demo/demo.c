/*
 * demo.c — Zero-Dependency C99 Consumer Demo for Proof-Carrying Noble `.npkg` Bundles
 *
 * By default it only checks each bundle's integrity (`noble_npkg_check_integrity`) and
 * executes nothing: `noble-witness-check` reports these bundles as replayed but unadmitted
 * (`admitted=false`), because nothing binds their proofs to the consumer's statements or to
 * these bytes (audit F2). With `--run-unadmitted` it performs full read-only container and
 * multi-ISA symbol inspection (`noble_npkg_inspect` / `noble_npkg_select_ro_bytes_for_isa`,
 * ZERO dlopen, ZERO -ldl, ZERO raw C RX mapping) and verifies that `noble_npkg_open_unadmitted`
 * fails closed with `E_EXEC_PORT_REQUIRED`.
 *
 * Usage: demo [--run-unadmitted] [--parse-only <npkg> | --fat-only <npkg> | <crypto> [<parse> [<fat>]]]
 */

#include "noble_npkg.h"
#include "noble_crypto.h"
#include "noble_parse.h"

#include <stdint.h>
#include <stdio.h>
#include <string.h>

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

static void format_caps(uint32_t caps, char *buf, size_t buf_len) {
    snprintf(buf, buf_len, "%s%s%s%s%s",
             (caps & NOBLE_NPKG_ISA_X86_64_BASELINE) ? "x86_64" : "",
             (caps & NOBLE_NPKG_ISA_X86_64_AVX2)     ? "+avx2+bmi1" : "",
             (caps & NOBLE_NPKG_ISA_X86_64_AVX512VL) ? "+avx512f+avx512vl" : "",
             (caps & NOBLE_NPKG_ISA_AARCH64_NEON)    ? "aarch64+neon" : "",
             (caps == 0u)                            ? "none" : "");
}

static int verify_unadmitted_refused(const char *path) {
    noble_npkg_t tmp;
    const char *err = NULL;
    if (noble_npkg_open_unadmitted(path, &tmp, &err)) {
        noble_npkg_close(&tmp);
        fprintf(stderr, "[FAIL] noble_npkg_open_unadmitted(%s) unexpectedly succeeded\n", path);
        return 0;
    }
    if (err == NULL || strcmp(err, "E_EXEC_PORT_REQUIRED") != 0) {
        fprintf(stderr, "[FAIL] noble_npkg_open_unadmitted(%s) failed with %s (expected E_EXEC_PORT_REQUIRED)\n",
                path, err ? err : "(null)");
        return 0;
    }
    return 1;
}

static int run_crypto_bundle(const char *path) {
    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_inspect(path, &pkg, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_inspect(%s): %s\n", path, err ? err : "unknown error");
        return 0;
    }
    if (!verify_unadmitted_refused(path)) {
        noble_npkg_close(&pkg);
        return 0;
    }
    printf("[INSPECT] Verified %s (read-only, zero raw C RX mapping): %zu symbols, %zu B .text (0 dlopen, 0 -ldl)\n",
           path, pkg.sym_count, pkg.exec_ro_len);

    static const char *const required_syms[5] = {
        "noble_blake3_compress",
        "noble_aead_chacha20_poly1305_seal",
        "noble_aead_chacha20_poly1305_open",
        "noble_mlkem1024_core_pipeline",
        "noble_mldsa87_verify_pipeline",
    };
    for (size_t i = 0; i < 5; ++i) {
        const noble_npkg_sym_t *sym = noble_npkg_lookup_sym(&pkg, required_syms[i]);
        if (!sym || sym->size == 0u) {
            fprintf(stderr, "[FAIL] Missing required crypto symbol %s in %s\n", required_syms[i], path);
            noble_npkg_close(&pkg);
            return 0;
        }
    }
    noble_npkg_close(&pkg);
    printf("[PASS] Verified crypto bundle symbols + fail-closed E_EXEC_PORT_REQUIRED guard.\n");
    return 1;
}

static int run_parse_bundle(const char *path) {
    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_inspect(path, &pkg, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_inspect(%s): %s\n", path, err ? err : "unknown error");
        return 0;
    }
    if (!verify_unadmitted_refused(path)) {
        noble_npkg_close(&pkg);
        return 0;
    }
    printf("[INSPECT] Verified %s (read-only, zero raw C RX mapping): %zu symbols, %zu B .text (0 dlopen, 0 -ldl)\n",
           path, pkg.sym_count, pkg.exec_ro_len);

    static const char *const required_syms[3] = {
        "noble_utf8_validate_fast",
        "noble_http1_req_parse",
        "noble_dns_wire_parse",
    };
    for (size_t i = 0; i < 3; ++i) {
        const noble_npkg_sym_t *sym = noble_npkg_lookup_sym(&pkg, required_syms[i]);
        if (!sym || sym->size == 0u) {
            fprintf(stderr, "[FAIL] Missing required parser symbol %s in %s\n", required_syms[i], path);
            noble_npkg_close(&pkg);
            return 0;
        }
    }
    noble_npkg_close(&pkg);
    printf("[PASS] Verified zero-CVE parser bundle symbols + fail-closed E_EXEC_PORT_REQUIRED guard.\n");
    return 1;
}

static int run_fat_bundle(const char *path, uint32_t host_caps) {
    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_inspect(path, &pkg, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_inspect(%s): %s\n", path, err ? err : "unknown error");
        return 0;
    }
    if (!verify_unadmitted_refused(path)) {
        noble_npkg_close(&pkg);
        return 0;
    }
    if ((pkg.header.flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) == 0u) {
        fprintf(stderr, "[FAIL] %s missing NOBLE_NPKG_FLAG_FAT_MULTI_ISA flag\n", path);
        noble_npkg_close(&pkg);
        return 0;
    }
    printf("[INSPECT] Verified Multi-ISA Fat %s (read-only): %zu symbol entries across ISA slices, %zu B .text\n",
           path, pkg.sym_count, pkg.exec_ro_len);

    const noble_npkg_sym_t *sym_512 = NULL;
    const noble_npkg_sym_t *sym_avx2 = NULL;
    const noble_npkg_sym_t *sym_arm = NULL;
    const noble_npkg_sym_t *sym_wasm = NULL;

    const uint8_t *p_512 = noble_npkg_select_ro_bytes_for_isa(
        &pkg, "noble_blake3_compress",
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL,
        &sym_512, &err);
    const uint8_t *p_avx2 = noble_npkg_select_ro_bytes_for_isa(
        &pkg, "noble_blake3_compress",
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2,
        &sym_avx2, &err);
    const uint8_t *p_arm = noble_npkg_select_ro_bytes_for_isa(
        &pkg, "noble_blake3_compress",
        NOBLE_NPKG_ISA_AARCH64_NEON,
        &sym_arm, &err);
    const uint8_t *p_wasm = noble_npkg_select_ro_bytes_for_isa(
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

    uint8_t arm_exp_b3[32];
    uint8_t arm_got_b3[32];
    if (!hex2bin("9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a", arm_exp_b3, 32)) {
        noble_npkg_close(&pkg);
        return 0;
    }
    noble_npkg_blake3(p_arm, (size_t)sym_arm->size, arm_got_b3);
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

    const noble_npkg_sym_t *bad_sym = NULL;
    err = NULL;
    if (noble_npkg_select_ro_bytes_for_isa(&pkg, "noble_blake3_compress", 0u, &bad_sym, &err) != NULL ||
        err == NULL || strcmp(err, "E_NPKG_NO_COMPATIBLE_ISA") != 0) {
        fprintf(stderr, "[FAIL] Incompatible ISA caps must fail closed with E_NPKG_NO_COMPATIBLE_ISA\n");
        noble_npkg_close(&pkg);
        return 0;
    }
    err = NULL;
    if (noble_npkg_select_ro_bytes_for_isa(&pkg, "nonexistent_symbol", host_caps, &bad_sym, &err) != NULL ||
        err == NULL || strcmp(err, "E_NPKG_SYMBOL_NOT_FOUND") != 0) {
        fprintf(stderr, "[FAIL] Unknown symbol must fail closed with E_NPKG_SYMBOL_NOT_FOUND\n");
        noble_npkg_close(&pkg);
        return 0;
    }

    printf("[PASS] Multi-ISA Fat Dispatch: x86_64-avx512vl (%u B) + x86_64-avx2 (%u B) + aarch64-neon (%u B, BLAKE3 pinned) + wasm32 (%u B \\0asm) + fail-closed\n",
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
               "       Pass --run-unadmitted for read-only symbol/ISA inspection + E_EXEC_PORT_REQUIRED check.\n");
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

    if (argc == argi + 2 && strcmp(argv[argi], "--parse-only") == 0) {
        return run_parse_bundle(argv[argi + 1]) ? 0 : 1;
    }
    if (argc == argi + 2 && strcmp(argv[argi], "--fat-only") == 0) {
        return run_fat_bundle(argv[argi + 1], host_caps) ? 0 : 1;
    }

    const char *crypto_path = (argc > argi) ? argv[argi] : "lib/libnoble_crypto.npkg";
    const char *parse_path  = (argc > argi + 1) ? argv[argi + 1] : NULL;
    const char *fat_path    = (argc > argi + 2) ? argv[argi + 2] : NULL;

    if (!run_crypto_bundle(crypto_path)) {
        return 1;
    }
    if (parse_path && !run_parse_bundle(parse_path)) {
        return 1;
    }
    if (fat_path && !run_fat_bundle(fat_path, host_caps)) {
        return 1;
    }
    return 0;
}
