/*
 * test_freestanding_npkg.c — Zero-POSIX Freestanding C99 + Bare-Metal Arena Verification
 *
 * Build modes:
 *   1. Strict freestanding object verification (ZERO POSIX, ZERO libc, ZERO mmap):
 *        clang -ffreestanding -nostdlib -std=c99 -Wall -Wextra -Werror \
 *          -DNOBLE_FREESTANDING_TEST -Itools/noble-pack/include \
 *          -target x86_64-unknown-none -c test_freestanding_npkg.c -o /dev/null
 *      (Also passes identically for -target aarch64-unknown-none and -target wasm32-unknown-unknown.)
 *
 *   2. Hosted end-to-end verification against real .npkg artifacts (ZERO mmap):
 *        cc -std=c99 -O2 -Wall -Wextra -Werror -DNOBLE_HOSTED_TEST \
 *          -Itools/noble-pack/include test_freestanding_npkg.c -o test_freestanding_npkg
 *        ./test_freestanding_npkg <libnoble_crypto.npkg> <libnoble_crypto_fat.npkg>
 */

#include "noble_npkg_core.h"
#include "noble_npkg_port_baremetal.h"

#if defined(__GNUC__) || defined(__clang__)
#define NOBLE_TEST_ALIGN_4K __attribute__((aligned(4096)))
#else
#define NOBLE_TEST_ALIGN_4K
#endif

typedef struct {
    uint64_t mark_rx_count;
    uint64_t mark_rw_count;
    size_t   last_len;
    bool     fail_mark_rx;
} test_bm_hook_state_t;

static bool test_bm_mark_rx(void *user_ctx, void *base, size_t len) {
    test_bm_hook_state_t *st = (test_bm_hook_state_t *)user_ctx;
    if (st == NULL || base == NULL || len == 0u) {
        return false;
    }
    if (st->fail_mark_rx) {
        return false;
    }
    st->mark_rx_count++;
    st->last_len = len;
    return true;
}

static bool test_bm_mark_rw(void *user_ctx, void *base, size_t len) {
    test_bm_hook_state_t *st = (test_bm_hook_state_t *)user_ctx;
    if (st == NULL || base == NULL || len == 0u) {
        return false;
    }
    st->mark_rw_count++;
    return true;
}

/*
 * Freestanding core verification entry point (callable from bare-metal kernels,
 * WASM guests, or hosted harnesses without any POSIX/libc dependency).
 * Returns 0 on success, non-zero error step code on failure.
 */
int noble_freestanding_verify_npkg_buffer(
    const uint8_t *buf,
    size_t len,
    uint8_t *arena_mem,
    size_t arena_cap,
    uint32_t host_isa_caps,
    const char *symbol_name,
    const char **err_out) {
    uint8_t b3_abc[32];
    static const uint8_t exp_abc[32] = {
        0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33,
        0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5,
        0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03,
        0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85
    };
    if (!noble_npkg_blake3_core_self_test()) {
        noble_npkg_set_err_(err_out, "E_TEST_BLAKE3_SELFTEST");
        return 1;
    }
    noble_npkg_blake3((const uint8_t *)"abc", 3u, b3_abc);
    if (noble_npkg_memcmp_ct(b3_abc, exp_abc, 32u) != 0) {
        noble_npkg_set_err_(err_out, "E_TEST_BLAKE3_KAT");
        return 2;
    }

    noble_npkg_core_view_t view;
    if (!noble_npkg_core_parse_and_verify(buf, len, &view, err_out)) {
        return 3;
    }

    noble_npkg_sym_t sliced_sym;
    if (!noble_npkg_core_select_slice(&view, symbol_name, host_isa_caps, &sliced_sym, err_out)) {
        return 4;
    }

    noble_npkg_sym_t found_sym;
    uint64_t exec_off = 0u;
    if (!noble_npkg_core_find_symbol(&view, symbol_name, host_isa_caps, &found_sym, &exec_off, err_out)) {
        return 5;
    }
    if (found_sym.offset != sliced_sym.offset || exec_off != (uint64_t)found_sym.offset) {
        noble_npkg_set_err_(err_out, "E_TEST_OFFSET_MISMATCH");
        return 6;
    }

    test_bm_hook_state_t hook_st;
    noble_npkg_memset(&hook_st, 0, sizeof(hook_st));

    noble_npkg_baremetal_arena_t arena;
    if (!noble_npkg_baremetal_arena_init(
            &arena, arena_mem, arena_cap, NOBLE_NPKG_PAGE_SIZE,
            host_isa_caps, test_bm_mark_rx, test_bm_mark_rw, &hook_st, err_out)) {
        return 7;
    }
    noble_npkg_host_port_t port = noble_npkg_make_baremetal_port(&arena);

    noble_npkg_loaded_t loaded;
    if (!noble_npkg_open_from_buffer_with_port(buf, len, &port, &loaded, err_out)) {
        return 8;
    }
    if (arena.map_rx_calls != 1u || hook_st.mark_rx_count != 1u) {
        noble_npkg_close_with_port(&loaded);
        noble_npkg_set_err_(err_out, "E_TEST_MARK_RX_COUNT");
        return 9;
    }

    noble_npkg_sym_t loaded_sym;
    void *fn_ptr = noble_npkg_loaded_lookup_for_isa(
        &loaded, symbol_name, host_isa_caps, &loaded_sym, err_out);
    if (fn_ptr == NULL || loaded_sym.offset != found_sym.offset) {
        noble_npkg_close_with_port(&loaded);
        noble_npkg_set_err_(err_out, "E_TEST_LOADED_LOOKUP");
        return 10;
    }
    if (noble_npkg_memcmp_ct(loaded.exec_base, view.exec_text_bytes, view.exec_text_len) != 0) {
        noble_npkg_close_with_port(&loaded);
        noble_npkg_set_err_(err_out, "E_TEST_EXEC_BYTES_MISMATCH");
        return 11;
    }

    noble_npkg_close_with_port(&loaded);
    if (arena.unmap_rx_calls != 1u || hook_st.mark_rw_count != 1u || arena.used != 0u) {
        noble_npkg_set_err_(err_out, "E_TEST_UNMAP_RECLAIM");
        return 12;
    }
    return 0;
}

#if defined(NOBLE_FREESTANDING_TEST) && !defined(NOBLE_HOSTED_TEST)

static NOBLE_TEST_ALIGN_4K uint8_t g_freestanding_arena[65536];

int noble_freestanding_entry(const uint8_t *npkg_buf, size_t npkg_len, uint32_t host_isa_caps) {
    const char *err = NULL;
    return noble_freestanding_verify_npkg_buffer(
        npkg_buf, npkg_len,
        g_freestanding_arena, sizeof(g_freestanding_arena),
        host_isa_caps, "noble_blake3_compress", &err);
}

#elif defined(NOBLE_HOSTED_TEST)

#include <stdio.h>
#include <stdlib.h>

static NOBLE_TEST_ALIGN_4K uint8_t g_hosted_bm_arena[131072];
static NOBLE_TEST_ALIGN_4K uint8_t g_tiny_bm_arena[4096];

static uint8_t *read_file_no_mmap(const char *path, size_t *len_out) {
    FILE *f = fopen(path, "rb");
    if (f == NULL) {
        return NULL;
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        fclose(f);
        return NULL;
    }
    long sz = ftell(f);
    if (sz <= 0) {
        fclose(f);
        return NULL;
    }
    rewind(f);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (buf == NULL) {
        fclose(f);
        return NULL;
    }
    if (fread(buf, 1u, (size_t)sz, f) != (size_t)sz) {
        free(buf);
        fclose(f);
        return NULL;
    }
    fclose(f);
    *len_out = (size_t)sz;
    return buf;
}

static bool test_1bit_tamper_rejected(const uint8_t *orig, size_t len, size_t flip_offset,
                                      uint32_t caps, const char *label) {
    if (flip_offset >= len) {
        fprintf(stderr, "[FAIL] tamper offset %zu out of range for %s (len=%zu)\n",
                flip_offset, label, len);
        return false;
    }
    uint8_t *copy = (uint8_t *)malloc(len);
    if (copy == NULL) {
        fprintf(stderr, "[FAIL] OOM allocating tamper buffer\n");
        return false;
    }
    noble_npkg_memcpy(copy, orig, len);
    copy[flip_offset] ^= 0x01u;

    test_bm_hook_state_t hook_st;
    noble_npkg_memset(&hook_st, 0, sizeof(hook_st));
    noble_npkg_baremetal_arena_t arena;
    const char *err = NULL;
    if (!noble_npkg_baremetal_arena_init(
            &arena, g_hosted_bm_arena, sizeof(g_hosted_bm_arena), NOBLE_NPKG_PAGE_SIZE,
            caps, test_bm_mark_rx, test_bm_mark_rw, &hook_st, &err)) {
        free(copy);
        fprintf(stderr, "[FAIL] arena init failed in tamper check: %s\n", err ? err : "(null)");
        return false;
    }
    noble_npkg_host_port_t port = noble_npkg_make_baremetal_port(&arena);
    noble_npkg_loaded_t loaded;
    bool admitted = noble_npkg_open_from_buffer_with_port(copy, len, &port, &loaded, &err);
    free(copy);

    if (admitted) {
        noble_npkg_close_with_port(&loaded);
        fprintf(stderr, "[FAIL] SECURITY FAILURE: 1-bit tamper at %s (off=%zu) was admitted!\n",
                label, flip_offset);
        return false;
    }
    if (arena.map_rx_calls != 0u || hook_st.mark_rx_count != 0u || arena.used != 0u) {
        fprintf(stderr, "[FAIL] SECURITY FAILURE: map_rx invoked on tampered buffer (%s)!\n", label);
        return false;
    }
    if (err == NULL) {
        fprintf(stderr, "[FAIL] tamper at %s rejected without error code\n", label);
        return false;
    }
    return true;
}

static bool test_baremetal_arena_negative_controls(const uint8_t *crypto_buf, size_t crypto_len,
                                                   uint32_t caps) {
    const char *err = NULL;
    noble_npkg_baremetal_arena_t arena;

    /* 1. Unaligned base pointer MUST fail closed with E_NPKG_ARENA_UNALIGNED */
    if (noble_npkg_baremetal_arena_init(
            &arena, g_hosted_bm_arena + 1, sizeof(g_hosted_bm_arena) - 4096u,
            NOBLE_NPKG_PAGE_SIZE, caps, test_bm_mark_rx, test_bm_mark_rw, NULL, &err) ||
        !noble_npkg_streq(err, "E_NPKG_ARENA_UNALIGNED")) {
        fprintf(stderr, "[FAIL] unaligned baremetal arena must fail closed (got %s)\n",
                err ? err : "(null)");
        return false;
    }

    /* 2. Capacity overflow (4 KiB arena vs 12,967 B .text) MUST fail closed with E_NPKG_ARENA_CAPACITY */
    test_bm_hook_state_t hook_st;
    noble_npkg_memset(&hook_st, 0, sizeof(hook_st));
    err = NULL;
    if (!noble_npkg_baremetal_arena_init(
            &arena, g_tiny_bm_arena, sizeof(g_tiny_bm_arena),
            NOBLE_NPKG_PAGE_SIZE, caps, test_bm_mark_rx, test_bm_mark_rw, &hook_st, &err)) {
        fprintf(stderr, "[FAIL] tiny arena init failed: %s\n", err ? err : "(null)");
        return false;
    }
    noble_npkg_host_port_t tiny_port = noble_npkg_make_baremetal_port(&arena);
    noble_npkg_loaded_t loaded;
    err = NULL;
    if (noble_npkg_open_from_buffer_with_port(crypto_buf, crypto_len, &tiny_port, &loaded, &err) ||
        !noble_npkg_streq(err, "E_NPKG_ARENA_CAPACITY") ||
        hook_st.mark_rx_count != 0u) {
        fprintf(stderr, "[FAIL] arena capacity overflow must fail closed (got %s)\n",
                err ? err : "(null)");
        return false;
    }

    /* 3. Failing mark_rx hook MUST fail closed with E_NPKG_MARK_RX_FAILED and leave arena.used == 0 */
    noble_npkg_memset(&hook_st, 0, sizeof(hook_st));
    hook_st.fail_mark_rx = true;
    err = NULL;
    if (!noble_npkg_baremetal_arena_init(
            &arena, g_hosted_bm_arena, sizeof(g_hosted_bm_arena),
            NOBLE_NPKG_PAGE_SIZE, caps, test_bm_mark_rx, test_bm_mark_rw, &hook_st, &err)) {
        fprintf(stderr, "[FAIL] arena init failed for mark_rx test: %s\n", err ? err : "(null)");
        return false;
    }
    noble_npkg_host_port_t fail_port = noble_npkg_make_baremetal_port(&arena);
    err = NULL;
    if (noble_npkg_open_from_buffer_with_port(crypto_buf, crypto_len, &fail_port, &loaded, &err) ||
        !noble_npkg_streq(err, "E_NPKG_MARK_RX_FAILED") ||
        arena.used != 0u || arena.map_rx_calls != 0u) {
        fprintf(stderr, "[FAIL] mark_rx failure must fail closed (got %s)\n",
                err ? err : "(null)");
        return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <libnoble_crypto.npkg> <libnoble_crypto_fat.npkg>\n", argv[0]);
        return 2;
    }

    size_t crypto_len = 0u;
    uint8_t *crypto_buf = read_file_no_mmap(argv[1], &crypto_len);
    if (crypto_buf == NULL) {
        fprintf(stderr, "[FAIL] unable to read %s\n", argv[1]);
        return 1;
    }

    size_t fat_len = 0u;
    uint8_t *fat_buf = read_file_no_mmap(argv[2], &fat_len);
    if (fat_buf == NULL) {
        free(crypto_buf);
        fprintf(stderr, "[FAIL] unable to read %s\n", argv[2]);
        return 1;
    }

    const uint32_t caps_avx512 =
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL;
    const uint32_t caps_avx2 =
        NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2;
    const char *err = NULL;

    /* 1. Verify single-ISA libnoble_crypto.npkg purely via freestanding core + baremetal arena */
    int rc = noble_freestanding_verify_npkg_buffer(
        crypto_buf, crypto_len,
        g_hosted_bm_arena, sizeof(g_hosted_bm_arena),
        caps_avx512, "noble_blake3_compress", &err);
    if (rc != 0) {
        fprintf(stderr, "[FAIL] libnoble_crypto.npkg freestanding verify failed (rc=%d, err=%s)\n",
                rc, err ? err : "(null)");
        free(crypto_buf);
        free(fat_buf);
        return 1;
    }

    noble_npkg_core_view_t crypto_view;
    if (!noble_npkg_core_parse_and_verify(crypto_buf, crypto_len, &crypto_view, &err) ||
        crypto_view.sym_count != 14u) {
        fprintf(stderr, "[FAIL] expected 14 symbols in libnoble_crypto.npkg (got %u, err=%s)\n",
                crypto_view.sym_count, err ? err : "(null)");
        free(crypto_buf);
        free(fat_buf);
        return 1;
    }

    /* 2. Verify 4-ISA fat libnoble_crypto_fat.npkg purely via freestanding core + baremetal arena */
    rc = noble_freestanding_verify_npkg_buffer(
        fat_buf, fat_len,
        g_hosted_bm_arena, sizeof(g_hosted_bm_arena),
        caps_avx512, "noble_blake3_compress", &err);
    if (rc != 0) {
        fprintf(stderr, "[FAIL] libnoble_crypto_fat.npkg freestanding verify failed (rc=%d, err=%s)\n",
                rc, err ? err : "(null)");
        free(crypto_buf);
        free(fat_buf);
        return 1;
    }

    noble_npkg_core_view_t fat_view;
    if (!noble_npkg_core_parse_and_verify(fat_buf, fat_len, &fat_view, &err) ||
        (fat_view.header.flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) == 0u) {
        fprintf(stderr, "[FAIL] expected NOBLE_NPKG_FLAG_FAT_MULTI_ISA on %s\n", argv[2]);
        free(crypto_buf);
        free(fat_buf);
        return 1;
    }

    noble_npkg_sym_t s_512, s_avx2, s_arm64, s_wasm;
    if (!noble_npkg_core_select_slice(&fat_view, "noble_blake3_compress", caps_avx512, &s_512, &err) ||
        !noble_npkg_streq(s_512.isa, "x86_64-avx512vl") ||
        !noble_npkg_core_select_slice(&fat_view, "noble_blake3_compress", caps_avx2, &s_avx2, &err) ||
        !noble_npkg_streq(s_avx2.isa, "x86_64-avx2") ||
        !noble_npkg_core_select_slice(&fat_view, "noble_blake3_compress", NOBLE_NPKG_ISA_AARCH64_NEON, &s_arm64, &err) ||
        !noble_npkg_streq(s_arm64.isa, "aarch64-neon") ||
        !noble_npkg_core_select_slice(&fat_view, "noble_blake3_compress", NOBLE_NPKG_ISA_WASM32, &s_wasm, &err) ||
        !noble_npkg_streq(s_wasm.isa, "wasm32")) {
        fprintf(stderr, "[FAIL] 4-ISA slice selection mismatch on libnoble_crypto_fat.npkg\n");
        free(crypto_buf);
        free(fat_buf);
        return 1;
    }

    /* Fail-closed ISA & symbol controls on fat container */
    noble_npkg_sym_t bad_sym;
    err = NULL;
    if (noble_npkg_core_select_slice(&fat_view, "noble_blake3_compress", 0u, &bad_sym, &err) ||
        !noble_npkg_streq(err, "E_NPKG_NO_COMPATIBLE_ISA")) {
        fprintf(stderr, "[FAIL] incompatible caps must return E_NPKG_NO_COMPATIBLE_ISA\n");
        free(crypto_buf);
        free(fat_buf);
        return 1;
    }
    err = NULL;
    if (noble_npkg_core_find_symbol(&fat_view, "nonexistent_symbol", caps_avx512, &bad_sym, NULL, &err) ||
        !noble_npkg_streq(err, "E_NPKG_SYMBOL_NOT_FOUND")) {
        fprintf(stderr, "[FAIL] unknown symbol must return E_NPKG_SYMBOL_NOT_FOUND\n");
        free(crypto_buf);
        free(fat_buf);
        return 1;
    }

    /* 3. Bare-metal arena negative controls */
    if (!test_baremetal_arena_negative_controls(crypto_buf, crypto_len, caps_avx512)) {
        free(crypto_buf);
        free(fat_buf);
        return 1;
    }

    /* 4. 1-bit tamper controls across BOTH .npkg files (header, symtab, exec_text, payload) */
    bool tamper_ok = true;
    tamper_ok = tamper_ok && test_1bit_tamper_rejected(crypto_buf, crypto_len, 24u, caps_avx512, "crypto:header");
    tamper_ok = tamper_ok && test_1bit_tamper_rejected(
        crypto_buf, crypto_len, (size_t)crypto_view.header.symtab_off + 8u, caps_avx512, "crypto:symtab");
    tamper_ok = tamper_ok && test_1bit_tamper_rejected(
        crypto_buf, crypto_len, (size_t)crypto_view.header.exec_text_off + 17u, caps_avx512, "crypto:exec_text");
    tamper_ok = tamper_ok && test_1bit_tamper_rejected(
        crypto_buf, crypto_len, (size_t)crypto_view.header.payload_off + 33u, caps_avx512, "crypto:payload");
    tamper_ok = tamper_ok && test_1bit_tamper_rejected(fat_buf, fat_len, 24u, caps_avx512, "fat:header");
    tamper_ok = tamper_ok && test_1bit_tamper_rejected(
        fat_buf, fat_len, (size_t)fat_view.header.exec_text_off + 19u, caps_avx512, "fat:exec_text");

    free(crypto_buf);
    free(fat_buf);

    if (!tamper_ok) {
        return 1;
    }

    printf("{\"passed\":true,\"zero_posix_core\":true,\"zero_mmap\":true,"
           "\"crypto_symbols\":%u,\"fat_slices_authenticated\":4,\"tamper_controls_rejected\":6,"
           "\"arena_negative_controls\":3}\n",
           crypto_view.sym_count);
    return 0;
}

#else
/* Default standalone object build exercises freestanding core + bare-metal port */
static NOBLE_TEST_ALIGN_4K uint8_t g_default_arena[65536];

int noble_freestanding_default_entry(const uint8_t *npkg_buf, size_t npkg_len, uint32_t host_isa_caps) {
    const char *err = NULL;
    return noble_freestanding_verify_npkg_buffer(
        npkg_buf, npkg_len,
        g_default_arena, sizeof(g_default_arena),
        host_isa_caps, "noble_blake3_compress", &err);
}
#endif
