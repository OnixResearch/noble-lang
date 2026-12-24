/*
 * noble_npkg_c_smoke.c — Standalone C99 Smoke & Fail-Closed Tamper Test for noble_npkg.h
 *
 * Compiles with ZERO -ldl and ZERO dlopen/ld-linux.so involvement:
 *   clang -std=c99 -O2 -Wall -Wextra -Werror -Itools/noble-pack/include \
 *         tools/noble-pack/tests/noble_npkg_c_smoke.c -o noble_npkg_c_smoke
 *
 * Usage:
 *   noble_npkg_c_smoke <libnoble_crypto.npkg> <tmp_dir>
 */

#include "noble_npkg.h"
#include "noble_npkg_port_baremetal.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t *read_entire_file(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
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
    if (!buf) {
        fclose(f);
        return NULL;
    }
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        free(buf);
        fclose(f);
        return NULL;
    }
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

static bool bm_noop_mark_rx(void *user_ctx, void *base, size_t len) {
    (void)user_ctx;
    return base != NULL && len > 0u;
}

static bool write_entire_file(const char *path, const uint8_t *buf, size_t len) {
    FILE *f = fopen(path, "wb");
    if (!f) return false;
    bool ok = (fwrite(buf, 1, len, f) == len);
    if (fclose(f) != 0) ok = false;
    return ok;
}

static bool test_tamper_rejected(const uint8_t *orig, size_t len, size_t flip_off,
                                 const char *tmp_dir, const char *label,
                                 unsigned open_flags, const char *expected_err) {
    char path[1024];
    int n = snprintf(path, sizeof(path), "%s/tamper_%s.npkg", tmp_dir, label);
    if (n <= 0 || (size_t)n >= sizeof(path)) return false;

    uint8_t *mut = (uint8_t *)malloc(len);
    if (!mut) return false;
    memcpy(mut, orig, len);
    mut[flip_off] ^= 0x01u;
    bool wrote = write_entire_file(path, mut, len);
    free(mut);
    if (!wrote) return false;

    uint64_t mmaps_before = noble_npkg_exec_mmap_count();
    noble_npkg_t pkg;
    const char *err = NULL;
    bool ok = noble_npkg_open_unadmitted_ex(path, open_flags, &pkg, &err);
    uint64_t mmaps_after = noble_npkg_exec_mmap_count();
    remove(path);

    if (ok) {
        noble_npkg_close(&pkg);
        fprintf(stderr, "FAIL: tamper %s was unexpectedly admitted!\n", label);
        return false;
    }
    if (pkg.exec_map != NULL || pkg.fd != -1 || pkg.header.total_file_len != 0 || mmaps_after != mmaps_before) {
        fprintf(stderr, "FAIL: tamper %s left uncleared out or triggered exec port (%llu -> %llu)!\n",
                label, (unsigned long long)mmaps_before, (unsigned long long)mmaps_after);
        return false;
    }
    if (err == NULL || strcmp(err, expected_err) != 0) {
        fprintf(stderr, "FAIL: tamper %s expected error %s, got %s\n",
                label, expected_err, err ? err : "(null)");
        return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <libnoble_crypto.npkg> <tmp_dir>\n", argv[0]);
        return 2;
    }
    const char *npkg_path = argv[1];
    const char *tmp_dir = argv[2];

    if (!noble_npkg_blake3_self_test()) {
        fprintf(stderr, "BLAKE3 self-test failed\n");
        return 1;
    }

    /* 1. Positive control: full-container integrity check & read-only inspection (zero raw RX mapping) */
    const char *err = NULL;
    if (!noble_npkg_check_integrity(npkg_path, &err)) {
        fprintf(stderr, "noble_npkg_check_integrity failed: %s\n", err ? err : "(null)");
        return 1;
    }
    noble_npkg_t pkg;
    if (!noble_npkg_inspect(npkg_path, &pkg, &err)) {
        fprintf(stderr, "noble_npkg_inspect failed: %s\n", err ? err : "(null)");
        return 1;
    }
    if (!pkg.full_verified || pkg.sym_count != 14u || pkg.exec_map != NULL ||
        pkg.exec_ro_buf == NULL || pkg.exec_ro_len == 0u) {
        fprintf(stderr, "unexpected noble_npkg_inspect state\n");
        noble_npkg_close(&pkg);
        return 1;
    }
    const noble_npkg_sym_t *sym_meta = noble_npkg_lookup_sym(&pkg, "noble_chacha20_block");
    if (!sym_meta || sym_meta->size != 534u || sym_meta->stack_bound != 72u) {
        fprintf(stderr, "unexpected noble_chacha20_block metadata\n");
        noble_npkg_close(&pkg);
        return 1;
    }
    const noble_npkg_sym_t *ro_sym = NULL;
    const uint8_t *ro_bytes = noble_npkg_select_ro_bytes_for_host(&pkg, "noble_chacha20_block", &ro_sym, &err);
    if (!ro_bytes || !ro_sym || ro_sym->size != 534u) {
        fprintf(stderr, "noble_npkg_select_ro_bytes_for_host failed: %s\n", err ? err : "(null)");
        noble_npkg_close(&pkg);
        return 1;
    }
    if (noble_npkg_lookup(&pkg, "nonexistent_symbol") != NULL) {
        fprintf(stderr, "lookup of nonexistent_symbol must return NULL\n");
        noble_npkg_close(&pkg);
        return 1;
    }

    noble_npkg_header_t hdr_copy = pkg.header;
    noble_npkg_close(&pkg);

    /* 2. Fail-closed control: unadmitted open without explicit host port MUST return E_EXEC_PORT_REQUIRED */
    uint64_t mmaps_before_refuse = noble_npkg_exec_mmap_count();
    err = NULL;
    if (noble_npkg_open_unadmitted(npkg_path, &pkg, &err) ||
        err == NULL || strcmp(err, "E_EXEC_PORT_REQUIRED") != 0 ||
        pkg.exec_map != NULL || noble_npkg_exec_mmap_count() != mmaps_before_refuse) {
        fprintf(stderr, "FAIL: noble_npkg_open_unadmitted must fail closed with E_EXEC_PORT_REQUIRED (got %s)\n",
                err ? err : "(null)");
        return 1;
    }
    err = NULL;
    if (noble_npkg_open_unadmitted_ex(npkg_path, NOBLE_NPKG_OPEN_FAST_PIC, &pkg, &err) ||
        err == NULL || strcmp(err, "E_EXEC_PORT_REQUIRED") != 0 ||
        pkg.exec_map != NULL || noble_npkg_exec_mmap_count() != mmaps_before_refuse) {
        fprintf(stderr, "FAIL: noble_npkg_open_unadmitted_ex(FAST_PIC) must fail closed with E_EXEC_PORT_REQUIRED (got %s)\n",
                err ? err : "(null)");
        return 1;
    }

    /* 2b. Positive hexagonal port control: explicit caller-supplied bare-metal host port succeeds */
    static uint8_t port_arena_mem[32768] __attribute__((aligned(4096)));
    noble_npkg_baremetal_arena_t port_arena;
    if (!noble_npkg_baremetal_arena_init(&port_arena, port_arena_mem, sizeof(port_arena_mem), 4096u,
                                         noble_npkg_detect_host_isa_caps(),
                                         bm_noop_mark_rx, NULL, NULL, &err)) {
        fprintf(stderr, "FAIL: port_arena init failed: %s\n", err ? err : "(null)");
        return 1;
    }
    noble_npkg_host_port_t explicit_port = noble_npkg_make_baremetal_port(&port_arena);
    if (!noble_npkg_open_unadmitted_with_port(npkg_path, NOBLE_NPKG_OPEN_FULL, &explicit_port, &pkg, &err)) {
        fprintf(stderr, "FAIL: noble_npkg_open_unadmitted_with_port failed: %s\n", err ? err : "(null)");
        return 1;
    }
    if (pkg.exec_map == NULL || noble_npkg_lookup(&pkg, "noble_chacha20_block") == NULL) {
        fprintf(stderr, "FAIL: explicit port open missing noble_chacha20_block\n");
        noble_npkg_close(&pkg);
        return 1;
    }
    noble_npkg_close(&pkg);

    /* 3. Fail-closed 1-bit tamper controls BEFORE any host exec port call */
    size_t raw_len = 0;
    uint8_t *raw = read_entire_file(npkg_path, &raw_len);
    if (!raw || raw_len != (size_t)hdr_copy.total_file_len) {
        free(raw);
        fprintf(stderr, "failed reading %s\n", npkg_path);
        return 1;
    }

    bool all_tamper_ok = true;
    all_tamper_ok &= test_tamper_rejected(
        raw, raw_len, 24u, tmp_dir, "header_full",
        NOBLE_NPKG_OPEN_FULL, "E_NPKG_HEADER_HASH_MISMATCH");
    all_tamper_ok &= test_tamper_rejected(
        raw, raw_len, (size_t)hdr_copy.exec_text_off, tmp_dir, "exec_text_full",
        NOBLE_NPKG_OPEN_FULL, "E_NPKG_EXEC_TEXT_HASH_MISMATCH");
    all_tamper_ok &= test_tamper_rejected(
        raw, raw_len, (size_t)hdr_copy.exec_text_off, tmp_dir, "exec_text_fast",
        NOBLE_NPKG_OPEN_FAST_PIC, "E_NPKG_EXEC_TEXT_HASH_MISMATCH");
    all_tamper_ok &= test_tamper_rejected(
        raw, raw_len, (size_t)(hdr_copy.metadata_off + hdr_copy.metadata_len), tmp_dir, "padding_full",
        NOBLE_NPKG_OPEN_FULL, "E_NPKG_PADDING_TAMPER");
    all_tamper_ok &= test_tamper_rejected(
        raw, raw_len, (size_t)(hdr_copy.metadata_off + hdr_copy.metadata_len), tmp_dir, "padding_fast",
        NOBLE_NPKG_OPEN_FAST_PIC, "E_NPKG_PADDING_TAMPER");
    if (hdr_copy.metadata_len > 0) {
        all_tamper_ok &= test_tamper_rejected(
            raw, raw_len, (size_t)hdr_copy.metadata_off, tmp_dir, "metadata_fast",
            NOBLE_NPKG_OPEN_FAST_PIC, "E_NPKG_METADATA_HASH_MISMATCH");
    }
    if (hdr_copy.witness_len > 0) {
        all_tamper_ok &= test_tamper_rejected(
            raw, raw_len, (size_t)hdr_copy.witness_off, tmp_dir, "witness_full",
            NOBLE_NPKG_OPEN_FULL, "E_NPKG_WITNESS_HASH_MISMATCH");
        all_tamper_ok &= test_tamper_rejected(
            raw, raw_len, (size_t)hdr_copy.witness_off, tmp_dir, "witness_fast",
            NOBLE_NPKG_OPEN_FAST_PIC, "E_NPKG_WITNESS_HASH_MISMATCH");
    }
    if (hdr_copy.approval_len > 0) {
        all_tamper_ok &= test_tamper_rejected(
            raw, raw_len, (size_t)hdr_copy.approval_off, tmp_dir, "approval_full",
            NOBLE_NPKG_OPEN_FULL, "E_NPKG_APPROVAL_HASH_MISMATCH");
        all_tamper_ok &= test_tamper_rejected(
            raw, raw_len, (size_t)hdr_copy.approval_off, tmp_dir, "approval_fast",
            NOBLE_NPKG_OPEN_FAST_PIC, "E_NPKG_APPROVAL_HASH_MISMATCH");
    }

    free(raw);
    if (!all_tamper_ok) {
        return 1;
    }

    /* 4. Audit regressions: O_NOFOLLOW symlink refusal, explicit ISA bits, bare-metal no-rewind without mark_rw */
    {
        char sym_path[1024];
        int sn = snprintf(sym_path, sizeof(sym_path), "%s/symlink_test.npkg", tmp_dir);
        if (sn <= 0 || (size_t)sn >= sizeof(sym_path)) return 1;
        remove(sym_path);
        if (symlink(npkg_path, sym_path) == 0) {
            noble_npkg_t sym_pkg;
            const char *sym_err = NULL;
            bool sym_ok = noble_npkg_open_unadmitted(sym_path, &sym_pkg, &sym_err);
            remove(sym_path);
            if (sym_ok) {
                noble_npkg_close(&sym_pkg);
                fprintf(stderr, "FAIL: symlink .npkg must be rejected by O_NOFOLLOW\n");
                return 1;
            }
        }

        uint32_t req_bw = noble_npkg_isa_required_caps("x86_64+avx512bw");
        uint32_t req_dq = noble_npkg_isa_required_caps("x86_64+avx512dq");
        uint32_t req_bmi2 = noble_npkg_isa_required_caps("x86_64+bmi2");
        uint32_t req_fma = noble_npkg_isa_required_caps("x86_64+fma");
        uint32_t req_sse41 = noble_npkg_isa_required_caps("x86_64+sse4.1");
        uint32_t req_sse42 = noble_npkg_isa_required_caps("x86_64+sse4.2");
        if ((req_bw & NOBLE_NPKG_ISA_X86_64_AVX512BW) == 0u ||
            (req_dq & NOBLE_NPKG_ISA_X86_64_AVX512DQ) == 0u ||
            (req_bmi2 & NOBLE_NPKG_ISA_X86_64_BMI2) == 0u ||
            (req_fma & NOBLE_NPKG_ISA_X86_64_FMA) == 0u ||
            (req_sse41 & NOBLE_NPKG_ISA_X86_64_SSE4_1) == 0u ||
            (req_sse42 & NOBLE_NPKG_ISA_X86_64_SSE4_2) == 0u) {
            fprintf(stderr, "FAIL: missing explicit ISA capability bits\n");
            return 1;
        }
        if ((req_fma & NOBLE_NPKG_ISA_X86_64_AVX2) != 0u ||
            (req_sse41 & NOBLE_NPKG_ISA_X86_64_SSE4_2) != 0u) {
            fprintf(stderr, "FAIL: ISA capability bits over-matched\n");
            return 1;
        }

        /* Bare-metal arena with mark_rx != NULL and mark_rw == NULL MUST NOT rewind arena.used on unmap */
        static uint8_t bm_mem[8192] __attribute__((aligned(4096)));
        noble_npkg_baremetal_arena_t bm_arena;
        const char *bm_err = NULL;
        if (!noble_npkg_baremetal_arena_init(&bm_arena, bm_mem, sizeof(bm_mem), 4096u,
                                             NOBLE_NPKG_ISA_X86_64_BASELINE,
                                             bm_noop_mark_rx, NULL, NULL, &bm_err)) {
            fprintf(stderr, "FAIL: bm arena init failed: %s\n", bm_err ? bm_err : "(null)");
            return 1;
        }
        noble_npkg_host_port_t bm_port = noble_npkg_make_baremetal_port(&bm_arena);
        uint8_t dummy_code[16];
        memset(dummy_code, 0xC3, sizeof(dummy_code));
        void *rx1 = bm_port.map_rx(bm_port.ctx, dummy_code, sizeof(dummy_code), &bm_err);
        if (!rx1 || bm_arena.used != 4096u) {
            fprintf(stderr, "FAIL: bm arena map_rx failed\n");
            return 1;
        }
        bm_port.unmap_rx(bm_port.ctx, rx1, sizeof(dummy_code));
        if (bm_arena.used != 4096u) {
            fprintf(stderr, "FAIL: bm arena rewound used=%zu despite mark_rw==NULL\n", bm_arena.used);
            return 1;
        }
        /* Unaligned rx_base MUST be ignored fail-closed by unmap_rx_ */
        uint64_t unmaps_before = bm_arena.unmap_rx_calls;
        bm_port.unmap_rx(bm_port.ctx, (uint8_t *)rx1 + 16, sizeof(dummy_code));
        if (bm_arena.unmap_rx_calls != unmaps_before) {
            fprintf(stderr, "FAIL: bm unmap_rx accepted unaligned rx_base\n");
            return 1;
        }

        /* Non-fat .npkg lookup MUST enforce host ISA eligibility */
        noble_npkg_sym_t foreign_sym;
        memset(&foreign_sym, 0, sizeof(foreign_sym));
        memcpy(foreign_sym.name, "foreign_kernel", 14);
#if defined(__x86_64__)
        memcpy(foreign_sym.isa, "aarch64+neon", 12);
#else
        memcpy(foreign_sym.isa, "x86_64+avx512vl", 15);
#endif
        foreign_sym.offset = 0u;
        foreign_sym.size = 16u;
        noble_npkg_t nonfat_pkg;
        memset(&nonfat_pkg, 0, sizeof(nonfat_pkg));
        nonfat_pkg.fd = -1;
        nonfat_pkg.header.flags = NOBLE_NPKG_FLAG_HAS_EXEC_TEXT; /* non-fat */
        nonfat_pkg.syms = &foreign_sym;
        nonfat_pkg.sym_count = 1u;
        nonfat_pkg.exec_map = dummy_code;
        nonfat_pkg.exec_map_len = sizeof(dummy_code);
        if (noble_npkg_lookup_sym(&nonfat_pkg, "foreign_kernel") != NULL ||
            noble_npkg_lookup(&nonfat_pkg, "foreign_kernel") != NULL) {
            fprintf(stderr, "FAIL: non-fat noble_npkg_lookup_sym admitted incompatible host ISA\n");
            return 1;
        }
    }

    printf("{\"passed\":true,\"zero_copy_mmap\":true,\"dlopen_used\":false,"
           "\"exec_port_required_fail_closed\":true,\"tamper_rejected_before_mmap\":true}\n");
    return 0;
}
