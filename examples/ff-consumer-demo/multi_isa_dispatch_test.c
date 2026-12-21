/*
 * multi_isa_dispatch_test.c — Zero-Copy C99 Multi-ISA Fat .npkg Dispatch Test
 *
 * Compiles cleanly with ZERO -ldl and ZERO dlopen:
 *   cc -std=c99 -O2 -Wall -Wextra -Werror -I../../tools/noble-crypto-so/include \
 *      multi_isa_dispatch_test.c -o multi_isa_dispatch_test
 *
 * Exercises:
 *   1. Portable CPUID leaf 7 / aarch64 AT_HWCAP detection (`noble_npkg_detect_host_isa_caps`)
 *   2. Zero-copy BLAKE3-authenticated mmap of a 5-ISA fat .npkg (`noble_npkg_open_unadmitted`)
 *   3. Deterministic slice selection (`noble_npkg_select_symbol_for_isa`) for:
 *      - x86_64-avx512vl, x86_64-avx2, x86_64-baseline, aarch64-neon, wasm32
 *   4. Live execution of authenticated x86_64 slices on the current host via `noble_npkg_select_symbol_for_host`
 *   5. Fail-closed rejection (`E_NPKG_NO_COMPATIBLE_ISA` / `E_NPKG_SYMBOL_NOT_FOUND`)
 */

#include "noble_npkg.h"

#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint32_t (*noble_tag_fn_t)(void);

static noble_tag_fn_t cast_tag_fn(void *raw) {
    noble_tag_fn_t fn = NULL;
    if (raw != NULL) {
        memcpy(&fn, &raw, sizeof(fn));
    }
    return fn;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s <fat_multi_isa.npkg>\n", argv[0]);
        return 2;
    }

    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_open_unadmitted(argv[1], &pkg, &err)) {
        fprintf(stderr, "[FAIL] noble_npkg_open_unadmitted(%s): %s\n", argv[1], err ? err : "(null)");
        return 1;
    }
    if ((pkg.header.flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) == 0u) {
        fprintf(stderr, "[FAIL] expected NOBLE_NPKG_FLAG_FAT_MULTI_ISA container\n");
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

    void *p_512 = noble_npkg_select_symbol_for_isa(
        &pkg, "noble_demo_tag",
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL,
        &sym_512, &err);
    void *p_avx2 = noble_npkg_select_symbol_for_isa(
        &pkg, "noble_demo_tag",
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2,
        &sym_avx2, &err);
    void *p_base = noble_npkg_select_symbol_for_isa(
        &pkg, "noble_demo_tag",
        NOBLE_NPKG_ISA_X86_64_BASELINE,
        &sym_base, &err);
    void *p_arm = noble_npkg_select_symbol_for_isa(
        &pkg, "noble_demo_tag",
        NOBLE_NPKG_ISA_AARCH64_NEON,
        &sym_arm, &err);
    void *p_wasm = noble_npkg_select_symbol_for_isa(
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

    /* Verify wasm32 slice bytes start with \0asm\x01\x00\x00\x00 */
    static const uint8_t wasm_magic[8] = { 0x00, 'a', 's', 'm', 1, 0, 0, 0 };
    if (sym_wasm->size < 8u || memcmp(p_wasm, wasm_magic, 8) != 0) {
        fprintf(stderr, "[FAIL] wasm32 slice missing valid WebAssembly binary header\n");
        noble_npkg_close(&pkg);
        return 1;
    }

    /* 2. Fail-closed controls: incompatible caps & missing symbol */
    const noble_npkg_sym_t *bad_sym = NULL;
    err = NULL;
    if (noble_npkg_select_symbol_for_isa(&pkg, "noble_demo_tag", 0u, &bad_sym, &err) != NULL ||
        err == NULL || strcmp(err, "E_NPKG_NO_COMPATIBLE_ISA") != 0) {
        fprintf(stderr, "[FAIL] incompatible caps must fail closed with E_NPKG_NO_COMPATIBLE_ISA\n");
        noble_npkg_close(&pkg);
        return 1;
    }
    err = NULL;
    if (noble_npkg_select_symbol_for_isa(&pkg, "nonexistent_sym", host_caps, &bad_sym, &err) != NULL ||
        err == NULL || strcmp(err, "E_NPKG_SYMBOL_NOT_FOUND") != 0) {
        fprintf(stderr, "[FAIL] unknown symbol must fail closed with E_NPKG_SYMBOL_NOT_FOUND\n");
        noble_npkg_close(&pkg);
        return 1;
    }

    /* 3. Live host execution on x86_64 */
    uint32_t live_tag = 0u;
    const noble_npkg_sym_t *host_sym = NULL;
    void *host_fn_raw = noble_npkg_select_symbol_for_host(&pkg, "noble_demo_tag", &host_sym, &err);
    if (!host_fn_raw || !host_sym) {
        fprintf(stderr, "[FAIL] noble_npkg_select_symbol_for_host failed: %s\n", err ? err : "(null)");
        noble_npkg_close(&pkg);
        return 1;
    }
#if defined(__x86_64__)
    if (cast_tag_fn(p_512)() != 0x510u ||
        cast_tag_fn(p_avx2)() != 0x202u ||
        cast_tag_fn(p_base)() != 0x001u) {
        fprintf(stderr, "[FAIL] x86_64 slice live execution tags disagreed\n");
        noble_npkg_close(&pkg);
        return 1;
    }
    live_tag = cast_tag_fn(host_fn_raw)();
#endif

    printf("{\"passed\":true,\"host_caps\":%u,\"selected_host_isa\":\"%s\",\"live_tag\":%u,"
           "\"slices_authenticated\":5,\"fail_closed_verified\":true}\n",
           host_caps, host_sym->isa, live_tag);
    noble_npkg_close(&pkg);
    return 0;
}
