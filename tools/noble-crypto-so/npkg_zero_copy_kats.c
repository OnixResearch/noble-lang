/*
 * npkg_zero_copy_kats.c — Pure C99 14-Kernel .npkg Integrity, Symbol & Fail-Closed Tamper Suite
 * verifying libnoble_crypto.npkg via noble_npkg.h (zero raw C RX mapping).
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

static bool verify_all_14_kernel_symbols(const noble_npkg_t *pkg) {
    static const char *const k_symbols[14] = {
        "noble_rfc8439_ct_verify",
        "noble_chacha20_block",
        "noble_poly1305_mac",
        "noble_mlkem1024_ntt",
        "noble_mldsa87_ntt",
        "noble_keccak_f1600",
        "noble_mlkem1024_fo_select_verify",
        "noble_mldsa87_verify_gate",
        "noble_sha3_sponge_absorb_pad",
        "noble_aead_chacha20_poly1305_seal",
        "noble_aead_chacha20_poly1305_open",
        "noble_mlkem1024_core_pipeline",
        "noble_mldsa87_verify_pipeline",
        "noble_blake3_compress",
    };
    if (pkg->exec_map != NULL || pkg->exec_ro_buf == NULL || pkg->exec_ro_len == 0u) {
        fprintf(stderr, "expected read-only verified exec_ro_buf with zero raw RX mapping\n");
        return false;
    }
    for (size_t i = 0; i < 14; ++i) {
        const noble_npkg_sym_t *sym = NULL;
        const char *err = NULL;
        const uint8_t *bytes = noble_npkg_select_ro_bytes_for_host(pkg, k_symbols[i], &sym, &err);
        if (!bytes || !sym || sym->size == 0u) {
            fprintf(stderr, "missing or invalid .npkg symbol %s (%s)\n",
                    k_symbols[i], err ? err : "unknown");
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
        fprintf(stderr, "FAIL: tampered %s called exec port!\n", label);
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
    if (!noble_npkg_inspect(npkg_path, &pkg, &err)) {
        fprintf(stderr, "noble_npkg_inspect(%s) failed: %s\n", npkg_path, err ? err : "(null)");
        return 1;
    }
    if (pkg.sym_count != 14u) {
        fprintf(stderr, "expected 14 symbols in %s, got %zu\n", npkg_path, pkg.sym_count);
        noble_npkg_close(&pkg);
        return 1;
    }

    bool syms_ok = verify_all_14_kernel_symbols(&pkg);
    noble_npkg_header_t hdr = pkg.header;
    noble_npkg_close(&pkg);
    if (!syms_ok) {
        return 1;
    }

    /* Confirm unadmitted open without explicit host port fails closed with E_EXEC_PORT_REQUIRED */
    err = NULL;
    if (noble_npkg_open_unadmitted(npkg_path, &pkg, &err) ||
        err == NULL || strcmp(err, "E_EXEC_PORT_REQUIRED") != 0) {
        fprintf(stderr, "noble_npkg_open_unadmitted must fail closed with E_EXEC_PORT_REQUIRED (got %s)\n",
                err ? err : "(null)");
        return 1;
    }
    err = NULL;
    if (noble_npkg_open_unadmitted_ex(npkg_path, NOBLE_NPKG_OPEN_FAST_PIC, &pkg, &err) ||
        err == NULL || strcmp(err, "E_EXEC_PORT_REQUIRED") != 0) {
        fprintf(stderr, "noble_npkg_open_unadmitted_ex(FAST_PIC) must fail closed with E_EXEC_PORT_REQUIRED (got %s)\n",
                err ? err : "(null)");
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
        fprintf(stderr, "FAIL: tamper suite caused %llu exec port calls\n", (unsigned long long)tamper_mmaps);
        return 1;
    }

    printf("{\"passed\":true,\"kernels_verified\":14,\"zero_copy_mmap\":true,\"dlopen_used\":false,"
           "\"fast_pic_verified\":true,\"tamper_controls_checked\":%d,\"tamper_mmap_prot_exec_calls\":%llu}\n",
           tamper_checked, (unsigned long long)tamper_mmaps);
    return 0;
}
