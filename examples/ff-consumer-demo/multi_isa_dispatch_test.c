/*
 * multi_isa_dispatch_test.c — Pure C99 Multi-ISA Fat .npkg Verification & Dispatch Test
 *
 * Compiles cleanly with ZERO -ldl, ZERO dlopen, and ZERO raw C RX mapping:
 *   cc -std=c99 -O2 -Wall -Wextra -Werror -I../../tools/noble-crypto-so/include \
 *      multi_isa_dispatch_test.c -o multi_isa_dispatch_test
 *
 * Exercises:
 *   1. Portable CPUID leaf 7 / aarch64 AT_HWCAP detection (`noble_npkg_detect_host_isa_caps`)
 *   2. Read-only BLAKE3-verified inspection of a 5-ISA fat .npkg (`noble_npkg_inspect`)
 *   3. Fail-closed refusal of unadmitted raw C RX mapping (`E_EXEC_PORT_REQUIRED`)
 *   4. Deterministic slice selection (`noble_npkg_select_ro_bytes_for_isa`) for:
 *      - x86_64-avx512vl, x86_64-avx2, x86_64-baseline, aarch64-neon, wasm32
 *   5. Exact per-slice machine-code byte verification + host auto-dispatch
 *   6. Fail-closed rejection (`E_NPKG_NO_COMPATIBLE_ISA` / `E_NPKG_SYMBOL_NOT_FOUND`)
 */

#include "noble_npkg.h"

#include <stdint.h>
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s <fat_multi_isa.npkg>\n", argv[0]);
        return 2;
    }

    noble_npkg_t unadmitted;
    const char *err = NULL;
    if (noble_npkg_open_unadmitted(argv[1], &unadmitted, &err) ||
        err == NULL || strcmp(err, "E_EXEC_PORT_REQUIRED") != 0) {
        fprintf(stderr, "[FAIL] noble_npkg_open_unadmitted must fail closed with E_EXEC_PORT_REQUIRED (got %s)\n",
                err ? err : "(null)");
        return 1;
    }

    noble_npkg_t pkg;
    err = NULL;
    if (!noble_npkg_inspect(argv[1], &pkg, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_inspect(%s): %s\n", argv[1], err ? err : "(null)");
        return 1;
    }
    if ((pkg.header.flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) == 0u || pkg.exec_map != NULL) {
        fprintf(stderr, "[FAIL] expected read-only NOBLE_NPKG_FLAG_FAT_MULTI_ISA container\n");
        noble_npkg_close(&pkg);
        return 1;
    }

    uint32_t host_caps = noble_npkg_detect_host_isa_caps();

    /* 1. Verify deterministic per-capability slice selection across all 5 profiles */
    const noble_npkg_sym_t *sym_512 = NULL;
    const noble_npkg_sym_t *sym_avx2 = NULL;
    const noble_npkg_sym_t *sym_base = NULL;
    const noble_npkg_sym_t *sym_arm = NULL;
    const noble_npkg_sym_t *sym_wasm = NULL;

    const uint8_t *p_512 = noble_npkg_select_ro_bytes_for_isa(
        &pkg, "noble_demo_tag",
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL,
        &sym_512, &err);
    const uint8_t *p_avx2 = noble_npkg_select_ro_bytes_for_isa(
        &pkg, "noble_demo_tag",
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2,
        &sym_avx2, &err);
    const uint8_t *p_base = noble_npkg_select_ro_bytes_for_isa(
        &pkg, "noble_demo_tag",
        NOBLE_NPKG_ISA_X86_64_BASELINE,
        &sym_base, &err);
    const uint8_t *p_arm = noble_npkg_select_ro_bytes_for_isa(
        &pkg, "noble_demo_tag",
        NOBLE_NPKG_ISA_AARCH64_NEON,
        &sym_arm, &err);
    const uint8_t *p_wasm = noble_npkg_select_ro_bytes_for_isa(
        &pkg, "noble_demo_tag",
        NOBLE_NPKG_ISA_WASM32,
        &sym_wasm, &err);

    if (!p_512 || !sym_512 || strcmp(sym_512->isa, "x86_64-avx512vl") != 0 ||
        !p_avx2 || !sym_avx2 || strcmp(sym_avx2->isa, "x86_64-avx2") != 0 ||
        !p_base || !sym_base || strcmp(sym_base->isa, "x86_64-baseline") != 0 ||
        !p_arm || !sym_arm || strcmp(sym_arm->isa, "aarch64-neon") != 0 ||
        !p_wasm || !sym_wasm || strcmp(sym_wasm->isa, "wasm32") != 0) {
        fprintf(stderr, "[FAIL] multi-ISA slice selection mismatch\n");
        noble_npkg_close(&pkg);
        return 1;
    }

    /* Verify exact bytes for all 5 ISA slices */
    static const uint8_t exp_512[6] = { 0xb8, 0x10, 0x05, 0x00, 0x00, 0xc3 };
    static const uint8_t exp_avx2[6] = { 0xb8, 0x02, 0x02, 0x00, 0x00, 0xc3 };
    static const uint8_t exp_base[6] = { 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3 };
    static const uint8_t exp_arm[8] = { 0x80, 0x08, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6 };
    static const uint8_t wasm_magic[8] = { 0x00, 'a', 's', 'm', 1, 0, 0, 0 };
    if (sym_512->size != 6u || memcmp(p_512, exp_512, 6) != 0 ||
        sym_avx2->size != 6u || memcmp(p_avx2, exp_avx2, 6) != 0 ||
        sym_base->size != 6u || memcmp(p_base, exp_base, 6) != 0 ||
        sym_arm->size != 8u || memcmp(p_arm, exp_arm, 8) != 0 ||
        sym_wasm->size < 8u || memcmp(p_wasm, wasm_magic, 8) != 0) {
        fprintf(stderr, "[FAIL] multi-ISA slice bytes mismatch\n");
        noble_npkg_close(&pkg);
        return 1;
    }

    /* 2. Fail-closed controls: incompatible caps & missing symbol */
    const noble_npkg_sym_t *bad_sym = NULL;
    err = NULL;
    if (noble_npkg_select_ro_bytes_for_isa(&pkg, "noble_demo_tag", 0u, &bad_sym, &err) != NULL ||
        err == NULL || strcmp(err, "E_NPKG_NO_COMPATIBLE_ISA") != 0) {
        fprintf(stderr, "[FAIL] incompatible caps must fail closed with E_NPKG_NO_COMPATIBLE_ISA\n");
        noble_npkg_close(&pkg);
        return 1;
    }
    err = NULL;
    if (noble_npkg_select_ro_bytes_for_isa(&pkg, "nonexistent_sym", host_caps, &bad_sym, &err) != NULL ||
        err == NULL || strcmp(err, "E_NPKG_SYMBOL_NOT_FOUND") != 0) {
        fprintf(stderr, "[FAIL] unknown symbol must fail closed with E_NPKG_SYMBOL_NOT_FOUND\n");
        noble_npkg_close(&pkg);
        return 1;
    }

    /* 3. Host auto-dispatch via noble_npkg_select_ro_bytes_for_host */
    const noble_npkg_sym_t *host_sym = NULL;
    const uint8_t *host_bytes = noble_npkg_select_ro_bytes_for_host(&pkg, "noble_demo_tag", &host_sym, &err);
    if (!host_bytes || !host_sym || host_sym->size == 0u) {
        fprintf(stderr, "[FAIL] noble_npkg_select_ro_bytes_for_host failed: %s\n", err ? err : "(null)");
        noble_npkg_close(&pkg);
        return 1;
    }
    uint32_t selected_tag = 0u;
    if (host_sym->size == 6u && host_bytes[0] == 0xb8u && host_bytes[5] == 0xc3u) {
        selected_tag = (uint32_t)host_bytes[1]
            | ((uint32_t)host_bytes[2] << 8)
            | ((uint32_t)host_bytes[3] << 16)
            | ((uint32_t)host_bytes[4] << 24);
    }

    printf("{\"passed\":true,\"host_caps\":%u,\"selected_host_isa\":\"%s\",\"selected_tag\":%u,"
           "\"slices_authenticated\":5,\"fail_closed_verified\":true}\n",
           host_caps, host_sym->isa, selected_tag);
    noble_npkg_close(&pkg);
    return 0;
}
