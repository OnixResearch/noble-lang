/*
 * noble_npkg.h — Optional POSIX Verified .npkg Verifier, Inspector & Hexagonal Port Adapter (C99)
 *
 * Strictly outside Noble's Lean/Verus Trusted Computing Base (TCB).
 * Thin POSIX adapter over the strict freestanding core (`noble_npkg_core.h`):
 *   - Uses `open`/`fstat`/`pread` for single-snapshot file verification (zero TOCTOU)
 *   - Uses x86_64 CPUID leaf 7 / aarch64 Linux `getauxval(AT_HWCAP)` for host ISA detection
 *   - Optionally accelerates multi-chunk BLAKE3 with AVX-512 on hosted x86_64
 *   - ZERO dlopen, ZERO libdl, ZERO ld-linux.so, ZERO raw C executable memory mapping
 *
 * For zero-POSIX / bare-metal / OnixOS / WASM environments, include ONLY:
 *   - `noble_npkg_core.h`
 *   - `noble_npkg_port_baremetal.h`
 *
 * NOTHING IN THIS HEADER ADMITS CODE OR MAPS EXECUTABLE PAGES DIRECTLY.
 * Admission means the package's proofs are about the consumer's statements AND each
 * symbol's exact bytes (`noble_stdlib_admit_npkg_v3`, or `verify_npkg_v3_and_admit` in Rust),
 * and OS RX sealing lives exclusively behind the single Rust `SealPermit` funnel in
 * `libnoble_verify_abi` / `noble-verify-core`. Without an explicit caller-supplied
 * `noble_npkg_host_port_t`, `noble_npkg_open_unadmitted*` verify the container and fail
 * closed with `E_EXEC_PORT_REQUIRED`. Use `noble_npkg_check_integrity` / `noble_npkg_inspect`
 * for pure verification and symbol/ISA inspection.
 *
 * Public POSIX API:
 *   - bool noble_npkg_check_integrity(const char *path, const char **err_out)
 *   - bool noble_npkg_inspect(const char *path, noble_npkg_t *out, const char **err_out)
 *   - bool noble_npkg_open_unadmitted_with_port(const char *path, unsigned open_flags,
 *                                               const noble_npkg_host_port_t *port,
 *                                               noble_npkg_t *out, const char **err_out)
 *   - bool noble_npkg_open_unadmitted(const char *path, noble_npkg_t *out, const char **err_out)
 *   - bool noble_npkg_open_unadmitted_ex(const char *path, unsigned open_flags, noble_npkg_t *out, const char **err_out)
 *   - void *noble_npkg_lookup(const noble_npkg_t *handle, const char *symbol_name)
 *   - const noble_npkg_sym_t *noble_npkg_lookup_sym(const noble_npkg_t *handle, const char *symbol_name)
 *   - const uint8_t *noble_npkg_select_ro_bytes_for_isa(...)
 *   - const uint8_t *noble_npkg_select_ro_bytes_for_host(...)
 *   - void *noble_npkg_select_symbol_for_isa(...)
 *   - void *noble_npkg_select_symbol_for_host(...)
 *   - const noble_npkg_sym_t *noble_npkg_select_sym_for_isa(...)
 *   - uint32_t noble_npkg_detect_host_isa_caps(void)
 *   - void noble_npkg_close(noble_npkg_t *handle)
 *   - void noble_npkg_blake3(const uint8_t *data, size_t len, uint8_t out[32])
 *   - bool noble_npkg_blake3_self_test(void)
 *   - uint64_t noble_npkg_exec_mmap_count(void)
 *
 * Security invariants:
 *   - On ANY header, section, symtab, overlap, alignment, or zero-padding tamper,
 *     returns false and frees everything BEFORE any host exec port is invoked.
 *   - Contains ZERO raw OS executable-mapping calls (`E_EXEC_PORT_REQUIRED` fail-closed).
 */

#ifndef NOBLE_NPKG_H
#define NOBLE_NPKG_H

#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <cpuid.h>
#include <immintrin.h>
#if !defined(NOBLE_NPKG_CORE_H)
#define NOBLE_NPKG_USE_HOST_BLAKE3_DISPATCH 1
#endif
#elif defined(__aarch64__) && defined(__linux__)
#include <sys/auxv.h>
#endif

#include "noble_npkg_core.h"

#if !defined(NOBLE_NPKG_NO_VERIFIED_ABI) && \
    (defined(NOBLE_NPKG_USE_VERIFIED_ABI) || \
     (defined(__has_include) && __has_include("noble_verify_abi.h")))
/* Default single-core Verus-verified C-ABI delegation (`tools/noble-verify-abi/`).
 * Automatically active whenever `noble_verify_abi.h` is on the include path (zero
 * opt-in macro required): delegates `.npkg` v1/v2 container geometry, zero-padding gap,
 * NFAT directory and section BLAKE3 checks to `libnoble_verify_abi`. That check replays
 * no proof (`noble_baremetal_verify_npkg_abi` is a container verifier); only the `_nld1_`
 * helpers replay a sidecar proof, and that proof is not bound to the consumer's statement
 * or to the bytes, so they are unadmitted too (audit F2). */
#include "noble_verify_abi.h"
#define NOBLE_NPKG_VERIFIED_ABI_ACTIVE 1
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. POSIX Handle Type
 * ========================================================================= */

typedef struct {
    int                     fd;
    noble_npkg_header_t     header;
    noble_npkg_sym_t       *syms;
    size_t                  sym_count;
    void                   *exec_map;
    size_t                  exec_map_len;
    uint8_t                *exec_ro_buf;
    size_t                  exec_ro_len;
    noble_npkg_host_port_t  exec_port;
    bool                    has_exec_port;
    uint8_t                 npkg_blake3[32];
    bool                    full_verified;
} noble_npkg_t;

/* =========================================================================
 * 2. Optional Hosted x86_64 16-Way AVX-512 BLAKE3 Dispatch + Self-Test
 * ========================================================================= */

#ifdef NOBLE_NPKG_USE_HOST_BLAKE3_DISPATCH
__attribute__((target("avx512f")))
static inline void noble_npkg_b3_g_512_(__m512i s[16], size_t a, size_t b, size_t c, size_t d,
                                        __m512i mx, __m512i my) {
    s[a] = _mm512_add_epi32(_mm512_add_epi32(s[a], s[b]), mx);
    s[d] = _mm512_ror_epi32(_mm512_xor_si512(s[d], s[a]), 16);
    s[c] = _mm512_add_epi32(s[c], s[d]);
    s[b] = _mm512_ror_epi32(_mm512_xor_si512(s[b], s[c]), 12);
    s[a] = _mm512_add_epi32(_mm512_add_epi32(s[a], s[b]), my);
    s[d] = _mm512_ror_epi32(_mm512_xor_si512(s[d], s[a]), 8);
    s[c] = _mm512_add_epi32(s[c], s[d]);
    s[b] = _mm512_ror_epi32(_mm512_xor_si512(s[b], s[c]), 7);
}

__attribute__((target("avx512f")))
static void noble_npkg_b3_round_512_(__m512i s[16], const __m512i m[16]) {
    noble_npkg_b3_g_512_(s, 0, 4, 8,  12, m[0],  m[1]);
    noble_npkg_b3_g_512_(s, 1, 5, 9,  13, m[2],  m[3]);
    noble_npkg_b3_g_512_(s, 2, 6, 10, 14, m[4],  m[5]);
    noble_npkg_b3_g_512_(s, 3, 7, 11, 15, m[6],  m[7]);
    noble_npkg_b3_g_512_(s, 0, 5, 10, 15, m[8],  m[9]);
    noble_npkg_b3_g_512_(s, 1, 6, 11, 12, m[10], m[11]);
    noble_npkg_b3_g_512_(s, 2, 7, 8,  13, m[12], m[13]);
    noble_npkg_b3_g_512_(s, 3, 4, 9,  14, m[14], m[15]);
}

__attribute__((target("avx512f")))
static void noble_npkg_b3_many_chunks_avx512_(const uint8_t *base, size_t n_chunks,
                                              uint64_t start_counter, uint32_t out_cvs[16][8]) {
    __m512i cv[8];
    for (size_t i = 0; i < 8; ++i) {
        cv[i] = _mm512_set1_epi32((int)noble_npkg_b3_iv_[i]);
    }

    uint32_t ctr_lo_arr[16];
    uint32_t ctr_hi_arr[16];
    for (size_t k = 0; k < 16; ++k) {
        uint64_t c = start_counter + (uint64_t)k;
        ctr_lo_arr[k] = (uint32_t)(c & 0xFFFFFFFFu);
        ctr_hi_arr[k] = (uint32_t)(c >> 32);
    }
    __m512i v_ctr_lo = _mm512_loadu_si512((const void *)ctr_lo_arr);
    __m512i v_ctr_hi = _mm512_loadu_si512((const void *)ctr_hi_arr);
    __m512i v_blen   = _mm512_set1_epi32((int)NOBLE_NPKG_B3_BLOCK_LEN);
    __m512i v_iv0    = _mm512_set1_epi32((int)noble_npkg_b3_iv_[0]);
    __m512i v_iv1    = _mm512_set1_epi32((int)noble_npkg_b3_iv_[1]);
    __m512i v_iv2    = _mm512_set1_epi32((int)noble_npkg_b3_iv_[2]);
    __m512i v_iv3    = _mm512_set1_epi32((int)noble_npkg_b3_iv_[3]);

    for (size_t blk = 0; blk < 16; ++blk) {
        uint32_t m_lanes[16][16];
        memset(m_lanes, 0, sizeof(m_lanes));
        for (size_t k = 0; k < n_chunks; ++k) {
            const uint8_t *p = base + k * NOBLE_NPKG_B3_CHUNK_LEN + blk * NOBLE_NPKG_B3_BLOCK_LEN;
            for (size_t w = 0; w < 16; ++w) {
                m_lanes[w][k] = noble_npkg_load_u32_le_(p + w * 4);
            }
        }
        __m512i m[16];
        for (size_t w = 0; w < 16; ++w) {
            m[w] = _mm512_loadu_si512((const void *)m_lanes[w]);
        }

        uint32_t bflags = 0u;
        if (blk == 0)  bflags |= NOBLE_NPKG_B3_CHUNK_START;
        if (blk == 15) bflags |= NOBLE_NPKG_B3_CHUNK_END;

        __m512i s[16];
        for (size_t i = 0; i < 8; ++i) s[i] = cv[i];
        s[8]  = v_iv0;
        s[9]  = v_iv1;
        s[10] = v_iv2;
        s[11] = v_iv3;
        s[12] = v_ctr_lo;
        s[13] = v_ctr_hi;
        s[14] = v_blen;
        s[15] = _mm512_set1_epi32((int)bflags);

        static const uint8_t sched[7][16] = {
            {  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 },
            {  2,  6,  3, 10,  7,  0,  4, 13,  1, 11, 12,  5,  9, 14, 15,  8 },
            {  3,  4, 10, 12, 13,  2,  7, 14,  6,  5,  9,  0, 11, 15,  8,  1 },
            { 10,  7, 12,  9, 14,  3, 13, 15,  4,  0, 11,  2,  5,  8,  1,  6 },
            { 12, 13,  9, 11, 15, 10, 14,  8,  7,  2,  5,  3,  0,  1,  6,  4 },
            {  9, 14, 11,  5,  8, 12, 15,  1, 13,  3,  0, 10,  2,  6,  4,  7 },
            { 11, 15,  5,  0,  1,  9,  8,  6, 14, 10,  2, 12,  3,  4,  7, 13 },
        };
        for (int r = 0; r < 7; ++r) {
            __m512i mr[16];
            for (size_t w = 0; w < 16; ++w) mr[w] = m[sched[r][w]];
            noble_npkg_b3_round_512_(s, mr);
        }
        for (size_t i = 0; i < 8; ++i) {
            cv[i] = _mm512_xor_si512(s[i], s[i + 8]);
        }
    }

    uint32_t cv_rows[8][16];
    for (size_t i = 0; i < 8; ++i) {
        _mm512_storeu_si512((void *)cv_rows[i], cv[i]);
    }
    for (size_t k = 0; k < n_chunks; ++k) {
        for (size_t i = 0; i < 8; ++i) {
            out_cvs[k][i] = cv_rows[i][k];
        }
    }
}

static void noble_npkg_blake3_avx512_(const uint8_t *data, size_t len, uint8_t out[32]) {
    if (len <= NOBLE_NPKG_B3_CHUNK_LEN) {
        noble_npkg_b3_output_ o = noble_npkg_b3_chunk_output_(data, len, 0);
        noble_npkg_b3_output_root_(&o, out);
        return;
    }

    uint32_t cv_stack[54][8];
    size_t stack_len = 0;
    uint64_t chunk_counter = 0;
    size_t pos = 0;

    while (len - pos > NOBLE_NPKG_B3_CHUNK_LEN) {
        size_t full_chunks_rem = (len - pos - 1) / NOBLE_NPKG_B3_CHUNK_LEN;
        if (full_chunks_rem >= 2) {
            size_t batch = (full_chunks_rem > 16) ? 16 : full_chunks_rem;
            uint32_t batch_cvs[16][8];
            noble_npkg_b3_many_chunks_avx512_(data + pos, batch, chunk_counter, batch_cvs);
            for (size_t k = 0; k < batch; ++k) {
                uint32_t new_cv[8];
                memcpy(new_cv, batch_cvs[k], sizeof(new_cv));
                chunk_counter++;
                uint64_t total_chunks = chunk_counter;
                while ((total_chunks & 1ULL) == 0ULL) {
                    noble_npkg_b3_output_ po = noble_npkg_b3_parent_output_(cv_stack[stack_len - 1], new_cv);
                    stack_len--;
                    noble_npkg_b3_output_cv_(&po, new_cv);
                    total_chunks >>= 1;
                }
                memcpy(cv_stack[stack_len], new_cv, 8 * sizeof(uint32_t));
                stack_len++;
            }
            pos += batch * NOBLE_NPKG_B3_CHUNK_LEN;
        } else {
            noble_npkg_b3_output_ co = noble_npkg_b3_chunk_output_(data + pos, NOBLE_NPKG_B3_CHUNK_LEN, chunk_counter);
            uint32_t new_cv[8];
            noble_npkg_b3_output_cv_(&co, new_cv);
            chunk_counter++;
            uint64_t total_chunks = chunk_counter;
            while ((total_chunks & 1ULL) == 0ULL) {
                noble_npkg_b3_output_ po = noble_npkg_b3_parent_output_(cv_stack[stack_len - 1], new_cv);
                stack_len--;
                noble_npkg_b3_output_cv_(&po, new_cv);
                total_chunks >>= 1;
            }
            memcpy(cv_stack[stack_len], new_cv, 8 * sizeof(uint32_t));
            stack_len++;
            pos += NOBLE_NPKG_B3_CHUNK_LEN;
        }
    }

    noble_npkg_b3_output_ o = noble_npkg_b3_chunk_output_(data + pos, len - pos, chunk_counter);
    while (stack_len > 0) {
        uint32_t right_cv[8];
        noble_npkg_b3_output_cv_(&o, right_cv);
        o = noble_npkg_b3_parent_output_(cv_stack[stack_len - 1], right_cv);
        stack_len--;
    }
    noble_npkg_b3_output_root_(&o, out);
}

static bool noble_npkg_has_avx512_(void) {
    static int cached = -1;
    int val = __atomic_load_n(&cached, __ATOMIC_RELAXED);
    if (val < 0) {
        val = __builtin_cpu_supports("avx512f") ? 1 : 0;
        __atomic_store_n(&cached, val, __ATOMIC_RELAXED);
    }
    return val == 1;
}

static void noble_npkg_blake3_host_dispatch_(const uint8_t *data, size_t len, uint8_t out[32]) {
    if (noble_npkg_has_avx512_() && len > NOBLE_NPKG_B3_CHUNK_LEN) {
        noble_npkg_blake3_avx512_(data, len, out);
        return;
    }
    noble_npkg_blake3_scalar(data, len, out);
}
#endif

static NOBLE_NPKG_UNUSED bool noble_npkg_blake3_self_test(void) {
    if (!noble_npkg_blake3_core_self_test()) {
        return false;
    }
#ifdef NOBLE_NPKG_USE_HOST_BLAKE3_DISPATCH
    if (noble_npkg_has_avx512_()) {
        static const size_t lens[] = { 1025, 2048, 4096, 13864, 17960, 42536 };
        uint8_t *tmp = (uint8_t *)malloc(42536);
        if (!tmp) return false;
        for (size_t i = 0; i < 42536; ++i) tmp[i] = (uint8_t)((i * 37u + 11u) & 0xFFu);
        for (size_t k = 0; k < sizeof(lens) / sizeof(lens[0]); ++k) {
            uint8_t h_sc[32], h_v[32];
            noble_npkg_blake3_scalar(tmp, lens[k], h_sc);
            noble_npkg_blake3_avx512_(tmp, lens[k], h_v);
            if (noble_npkg_memcmp_ct(h_sc, h_v, 32) != 0) {
                free(tmp);
                return false;
            }
        }
        free(tmp);
    }
#endif
    return true;
}

/* =========================================================================
 * 3. POSIX Single-Snapshot Container Verifier, Inspector & Hexagonal Port Loader
 * ========================================================================= */

static uint64_t noble_npkg_exec_mmap_counter_ = 0;

static inline uint64_t noble_npkg_exec_mmap_inc_(void) {
#if defined(__GNUC__) || defined(__clang__)
    return __atomic_fetch_add(&noble_npkg_exec_mmap_counter_, 1u, __ATOMIC_RELAXED);
#else
    return noble_npkg_exec_mmap_counter_++;
#endif
}

static NOBLE_NPKG_UNUSED uint64_t noble_npkg_exec_mmap_count(void) {
#if defined(__GNUC__) || defined(__clang__)
    return __atomic_load_n(&noble_npkg_exec_mmap_counter_, __ATOMIC_RELAXED);
#else
    return noble_npkg_exec_mmap_counter_;
#endif
}

static bool noble_npkg_pread_exact_(int fd, uint8_t *dst, size_t len, off_t off) {
    size_t done = 0;
    while (done < len) {
        ssize_t n = pread(fd, dst + done, len - done, off + (off_t)done);
        if (n <= 0) {
            if (n < 0 && errno == EINTR) continue;
            return false;
        }
        done += (size_t)n;
    }
    return true;
}

static bool noble_npkg_alloc_syms_from_buf_(const uint8_t *sym_buf, uint32_t count,
                                            noble_npkg_sym_t **out_syms,
                                            const char **err_out) {
    if (count == 0) {
        *out_syms = NULL;
        return true;
    }
    noble_npkg_sym_t *syms = (noble_npkg_sym_t *)calloc(count, sizeof(noble_npkg_sym_t));
    if (!syms) {
        noble_npkg_set_err_(err_out, "E_OOM");
        return false;
    }
    for (uint32_t i = 0; i < count; ++i) {
        const uint8_t *e = sym_buf + (size_t)i * NOBLE_NPKG_SYMTAB_ENTRY_SIZE;
        noble_npkg_core_decode_sym_entry(e, &syms[i]);
    }
    *out_syms = syms;
    return true;
}

static bool noble_npkg_open_full_fd_(int fd, const noble_npkg_host_port_t *port,
                                     bool inspect_only, noble_npkg_t *out,
                                     const char **err_out) {
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) ||
        st.st_size < (off_t)NOBLE_NPKG_HEADER_SIZE ||
        (uint64_t)st.st_size > NOBLE_NPKG_MAX_FILE_BYTES) {
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_FILE_SIZE");
        close(fd);
        return false;
    }
    size_t fsz = (size_t)st.st_size;
    uint8_t *snapshot = (uint8_t *)malloc(fsz);
    if (!snapshot) {
        noble_npkg_set_err_(err_out, "E_OOM");
        close(fd);
        return false;
    }
    if (!noble_npkg_pread_exact_(fd, snapshot, fsz, 0)) {
        free(snapshot);
        close(fd);
        noble_npkg_set_err_(err_out, "E_PREAD");
        return false;
    }
    close(fd);

    noble_npkg_core_view_t view;
#ifdef NOBLE_NPKG_VERIFIED_ABI_ACTIVE
    noble_npkg_verify_out_t abi_out;
    memset(&abi_out, 0, sizeof(abi_out));
    int32_t abi_rc = noble_baremetal_verify_npkg_abi(snapshot, fsz, &abi_out);
    if (abi_rc != NOBLE_ABI_OK) {
        free(snapshot);
        noble_npkg_set_err_(err_out, noble_verify_abi_status_code(abi_rc));
        return false;
    }
    memset(&view, 0, sizeof(view));
    if (!noble_npkg_core_parse_header(snapshot, fsz, &view.header, err_out)) {
        free(snapshot);
        return false;
    }
    if (abi_out.exec_text_len == 0u ||
        abi_out.exec_text_off > (uint64_t)fsz ||
        abi_out.exec_text_len > (uint64_t)fsz - abi_out.exec_text_off ||
        abi_out.symtab_off > (uint64_t)fsz ||
        (uint64_t)abi_out.sym_count * NOBLE_NPKG_SYMTAB_ENTRY_SIZE > (uint64_t)fsz - abi_out.symtab_off) {
        free(snapshot);
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NO_EXEC_TEXT));
        return false;
    }
    view.symtab_bytes = (abi_out.sym_count > 0u) ? (snapshot + (size_t)abi_out.symtab_off) : NULL;
    view.sym_count = abi_out.sym_count;
    view.exec_text_bytes = snapshot + (size_t)abi_out.exec_text_off;
    view.exec_text_len = (size_t)abi_out.exec_text_len;
    memcpy(view.npkg_blake3, abi_out.npkg_blake3, 32u);
#else
    if (!noble_npkg_core_parse_and_verify(snapshot, fsz, &view, err_out)) {
        free(snapshot);
        return false;
    }
#endif
    if (view.exec_text_bytes == NULL || view.exec_text_len == 0) {
        free(snapshot);
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NO_EXEC_TEXT));
        return false;
    }

    size_t exec_len = view.exec_text_len;
    uint8_t *ro_copy = (uint8_t *)malloc(exec_len);
    if (!ro_copy) {
        free(snapshot);
        noble_npkg_set_err_(err_out, "E_OOM");
        return false;
    }
    memcpy(ro_copy, view.exec_text_bytes, exec_len);
    uint8_t verify_exec_hash[32];
    noble_npkg_blake3(ro_copy, exec_len, verify_exec_hash);
    if (noble_npkg_memcmp_ct(verify_exec_hash, view.header.exec_text_blake3, 32) != 0) {
        free(ro_copy);
        free(snapshot);
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_EXEC_TEXT_HASH_MISMATCH));
        return false;
    }

    noble_npkg_sym_t *syms = NULL;
    if (!noble_npkg_alloc_syms_from_buf_(view.symtab_bytes, view.sym_count, &syms, err_out)) {
        free(ro_copy);
        free(snapshot);
        return false;
    }

    noble_npkg_header_t hdr_copy = view.header;
    uint8_t full_b3[32];
    memcpy(full_b3, view.npkg_blake3, 32);
    free(snapshot);

    void *mapped_rx = NULL;
    size_t mapped_len = 0u;
    bool has_port = false;
    noble_npkg_host_port_t saved_port;
    memset(&saved_port, 0, sizeof(saved_port));

    if (!inspect_only) {
        if (port == NULL || port->map_rx == NULL || port->unmap_rx == NULL) {
            free(ro_copy);
            free(syms);
            noble_npkg_set_err_(err_out, "E_EXEC_PORT_REQUIRED");
            return false;
        }
        noble_npkg_exec_mmap_inc_();
        mapped_rx = port->map_rx(port->ctx, ro_copy, exec_len, err_out);
        if (mapped_rx == NULL) {
            free(ro_copy);
            free(syms);
            if (err_out != NULL && *err_out == NULL) {
                *err_out = noble_npkg_err_str(NOBLE_NPKG_ERR_MAP_RX_FAILED);
            }
            return false;
        }
        mapped_len = exec_len;
        saved_port = *port;
        has_port = true;
    }

    out->fd = -1;
    out->header = hdr_copy;
    out->syms = syms;
    out->sym_count = hdr_copy.symtab_count;
    out->exec_map = mapped_rx;
    out->exec_map_len = mapped_len;
    out->exec_ro_buf = ro_copy;
    out->exec_ro_len = exec_len;
    out->exec_port = saved_port;
    out->has_exec_port = has_port;
    memcpy(out->npkg_blake3, full_b3, 32);
    out->full_verified = true;
    return true;
}

/* Integrity check only: reads `path` and verifies the container (header, sections, symtab,
 * zero-padding gaps and every section BLAKE3), then frees it. Maps nothing, makes nothing
 * executable and admits nothing. */
static NOBLE_NPKG_UNUSED bool noble_npkg_check_integrity(const char *path, const char **err_out) {
    if (path == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    int oflags = O_RDONLY | O_CLOEXEC;
#ifdef O_NOFOLLOW
    oflags |= O_NOFOLLOW;
#endif
#ifdef O_NONBLOCK
    oflags |= O_NONBLOCK;
#endif
    int fd = open(path, oflags);
    if (fd < 0) {
        noble_npkg_set_err_(err_out, "E_OPEN");
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) ||
        st.st_size < (off_t)NOBLE_NPKG_HEADER_SIZE ||
        (uint64_t)st.st_size > NOBLE_NPKG_MAX_FILE_BYTES) {
        close(fd);
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_FILE_SIZE");
        return false;
    }
    size_t fsz = (size_t)st.st_size;
    uint8_t *snapshot = (uint8_t *)malloc(fsz);
    if (!snapshot) {
        close(fd);
        noble_npkg_set_err_(err_out, "E_OOM");
        return false;
    }
    if (!noble_npkg_pread_exact_(fd, snapshot, fsz, 0)) {
        free(snapshot);
        close(fd);
        noble_npkg_set_err_(err_out, "E_PREAD");
        return false;
    }
    close(fd);
#ifdef NOBLE_NPKG_VERIFIED_ABI_ACTIVE
    noble_npkg_verify_out_t abi_out;
    memset(&abi_out, 0, sizeof(abi_out));
    int32_t abi_rc = noble_baremetal_verify_npkg_abi(snapshot, fsz, &abi_out);
    free(snapshot);
    if (abi_rc != NOBLE_ABI_OK) {
        noble_npkg_set_err_(err_out, noble_verify_abi_status_code(abi_rc));
        return false;
    }
    return true;
#else
    noble_npkg_core_view_t view;
    bool ok = noble_npkg_core_parse_and_verify(snapshot, fsz, &view, err_out);
    free(snapshot);
    return ok;
#endif
}

/* Pure read-only container inspection: verifies the entire `.npkg` snapshot and populates
 * `out` (`header`, `syms`, `exec_ro_buf`) with ZERO executable memory mapping. */
static NOBLE_NPKG_UNUSED bool noble_npkg_inspect(const char *path, noble_npkg_t *out,
                                                 const char **err_out) {
    if (path == NULL || out == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    memset(out, 0, sizeof(*out));
    out->fd = -1;

    int oflags = O_RDONLY | O_CLOEXEC;
#ifdef O_NOFOLLOW
    oflags |= O_NOFOLLOW;
#endif
#ifdef O_NONBLOCK
    oflags |= O_NONBLOCK;
#endif
    int fd = open(path, oflags);
    if (fd < 0) {
        noble_npkg_set_err_(err_out, "E_OPEN");
        return false;
    }
    if (!noble_npkg_open_full_fd_(fd, NULL, true, out, err_out)) {
        memset(out, 0, sizeof(*out));
        out->fd = -1;
        return false;
    }
    return true;
}

/* UNADMITTED: verifies container integrity and delegates RX mapping solely to the explicit
 * caller-supplied `port`. Fails closed with `E_EXEC_PORT_REQUIRED` if `port` is NULL. */
static NOBLE_NPKG_UNUSED bool noble_npkg_open_unadmitted_with_port(
    const char *path, unsigned open_flags, const noble_npkg_host_port_t *port,
    noble_npkg_t *out, const char **err_out) {
    if (path == NULL || out == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    memset(out, 0, sizeof(*out));
    out->fd = -1;

    if (open_flags != NOBLE_NPKG_OPEN_FULL && open_flags != NOBLE_NPKG_OPEN_FAST_PIC) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_OPEN_FLAGS));
        return false;
    }

    int oflags = O_RDONLY | O_CLOEXEC;
#ifdef O_NOFOLLOW
    oflags |= O_NOFOLLOW;
#endif
#ifdef O_NONBLOCK
    oflags |= O_NONBLOCK;
#endif
    int fd = open(path, oflags);
    if (fd < 0) {
        noble_npkg_set_err_(err_out, "E_OPEN");
        return false;
    }

    /*
     * Both FULL and FAST_PIC verify the complete container snapshot (header, symtab,
     * metadata, exec_text, payload, witness, approval BLAKE3 digests and all zero-padding
     * gaps) from the single open fd BEFORE any host exec port is invoked, and clear
     * `out` completely on any failure.
     */
    if (!noble_npkg_open_full_fd_(fd, port, false, out, err_out)) {
        memset(out, 0, sizeof(*out));
        out->fd = -1;
        return false;
    }
    return true;
}

/* UNADMITTED: verifies container integrity and fails closed (`E_EXEC_PORT_REQUIRED`) because
 * `noble_npkg.h` contains zero raw C executable-mapping calls. Pass an explicit
 * `noble_npkg_host_port_t` via `noble_npkg_open_unadmitted_with_port` or use
 * `noble_npkg_inspect` / `noble_npkg_check_integrity`. */
static NOBLE_NPKG_UNUSED bool noble_npkg_open_unadmitted_ex(const char *path, unsigned open_flags,
                                                            noble_npkg_t *out, const char **err_out) {
    return noble_npkg_open_unadmitted_with_port(path, open_flags, NULL, out, err_out);
}

/* UNADMITTED: `noble_npkg_open_unadmitted_ex` with `NOBLE_NPKG_OPEN_FULL`. */
static NOBLE_NPKG_UNUSED bool noble_npkg_open_unadmitted(const char *path, noble_npkg_t *out,
                                                         const char **err_out) {
    return noble_npkg_open_unadmitted_ex(path, NOBLE_NPKG_OPEN_FULL, out, err_out);
}

#ifdef NOBLE_NPKG_VERIFIED_ABI_ACTIVE
/* Pure read-only NLD1 inspection: verifies the v1/v2 container and replays a sidecar NLD1
 * delta via `noble_abi_verify_npkg_nld1`, populating `out` (`header`, `syms`, `exec_ro_buf`)
 * and `nld1_out` with ZERO executable memory mapping. `nld1_out->admitted` is always 0
 * because no consumer statements or code bindings are checked (audit F2). */
static NOBLE_NPKG_UNUSED bool noble_npkg_inspect_nld1_pinned(
    const char *path,
    const uint8_t *base_ndjson,
    size_t base_ndjson_len,
    const uint8_t *nld1_bytes,
    size_t nld1_len,
    const char *target_root,
    const uint8_t *expected_spec_id_32,
    const uint8_t *expected_exec_text_blake3_32,
    const uint8_t *expected_base_closure_blake3_32,
    const uint8_t *expected_delta_payload_blake3_32,
    noble_npkg_t *out,
    noble_npkg_nld1_verify_out_t *nld1_out,
    const char **err_out) {
    if (nld1_out != NULL) {
        memset(nld1_out, 0, sizeof(*nld1_out));
    }
    if (path == NULL || out == NULL || base_ndjson == NULL || nld1_bytes == NULL || target_root == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    memset(out, 0, sizeof(*out));
    out->fd = -1;

    int oflags = O_RDONLY | O_CLOEXEC;
#ifdef O_NOFOLLOW
    oflags |= O_NOFOLLOW;
#endif
#ifdef O_NONBLOCK
    oflags |= O_NONBLOCK;
#endif
    int fd = open(path, oflags);
    if (fd < 0) {
        noble_npkg_set_err_(err_out, "E_OPEN");
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) ||
        st.st_size < (off_t)NOBLE_NPKG_HEADER_SIZE ||
        (uint64_t)st.st_size > NOBLE_NPKG_MAX_FILE_BYTES) {
        close(fd);
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_FILE_SIZE");
        return false;
    }
    size_t fsz = (size_t)st.st_size;
    uint8_t *snapshot = (uint8_t *)malloc(fsz);
    if (!snapshot) {
        close(fd);
        noble_npkg_set_err_(err_out, "E_OOM");
        return false;
    }
    if (!noble_npkg_pread_exact_(fd, snapshot, fsz, 0)) {
        free(snapshot);
        close(fd);
        noble_npkg_set_err_(err_out, "E_PREAD");
        return false;
    }
    close(fd);

    noble_npkg_nld1_verify_out_t local_nld1;
    memset(&local_nld1, 0, sizeof(local_nld1));
    int32_t abi_rc = noble_abi_verify_npkg_nld1(
        snapshot,
        fsz,
        base_ndjson,
        base_ndjson_len,
        nld1_bytes,
        nld1_len,
        (const uint8_t *)target_root,
        strlen(target_root),
        expected_spec_id_32,
        expected_exec_text_blake3_32,
        expected_base_closure_blake3_32,
        expected_delta_payload_blake3_32,
        &local_nld1);
    if (abi_rc != NOBLE_ABI_OK) {
        free(snapshot);
        noble_npkg_set_err_(err_out, noble_verify_abi_status_code(abi_rc));
        return false;
    }

    noble_npkg_header_t hdr;
    memset(&hdr, 0, sizeof(hdr));
    if (!noble_npkg_core_parse_header(snapshot, fsz, &hdr, err_out)) {
        free(snapshot);
        return false;
    }
    if (local_nld1.exec_text_len == 0u ||
        local_nld1.exec_text_off > (uint64_t)fsz ||
        local_nld1.exec_text_len > (uint64_t)fsz - local_nld1.exec_text_off ||
        hdr.symtab_off > (uint64_t)fsz ||
        (uint64_t)hdr.symtab_count * NOBLE_NPKG_SYMTAB_ENTRY_SIZE > (uint64_t)fsz - hdr.symtab_off) {
        free(snapshot);
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NO_EXEC_TEXT));
        return false;
    }
    const uint8_t *sym_buf = (hdr.symtab_count > 0u) ? (snapshot + (size_t)hdr.symtab_off) : NULL;
    noble_npkg_sym_t *syms = NULL;
    if (!noble_npkg_alloc_syms_from_buf_(sym_buf, hdr.symtab_count, &syms, err_out)) {
        free(snapshot);
        return false;
    }

    size_t exec_len = (size_t)local_nld1.exec_text_len;
    uint8_t *ro_copy = (uint8_t *)malloc(exec_len);
    if (!ro_copy) {
        free(syms);
        free(snapshot);
        noble_npkg_set_err_(err_out, "E_OOM");
        return false;
    }
    memcpy(ro_copy, snapshot + (size_t)local_nld1.exec_text_off, exec_len);
    free(snapshot);

    out->fd = -1;
    out->header = hdr;
    out->syms = syms;
    out->sym_count = hdr.symtab_count;
    out->exec_map = NULL;
    out->exec_map_len = 0u;
    out->exec_ro_buf = ro_copy;
    out->exec_ro_len = exec_len;
    out->has_exec_port = false;
    memcpy(out->npkg_blake3, local_nld1.npkg_blake3, 32u);
    out->full_verified = true;
    if (nld1_out != NULL) {
        *nld1_out = local_nld1;
    }
    return true;
}

/* UNADMITTED: verifies container + replays sidecar NLD1 delta via `noble_abi_verify_npkg_nld1`,
 * then fails closed with `E_EXEC_PORT_REQUIRED` (zero raw C RX mapping). */
static NOBLE_NPKG_UNUSED bool noble_npkg_open_nld1_unadmitted_pinned(
    const char *path,
    const uint8_t *base_ndjson,
    size_t base_ndjson_len,
    const uint8_t *nld1_bytes,
    size_t nld1_len,
    const char *target_root,
    const uint8_t *expected_spec_id_32,
    const uint8_t *expected_exec_text_blake3_32,
    const uint8_t *expected_base_closure_blake3_32,
    const uint8_t *expected_delta_payload_blake3_32,
    noble_npkg_t *out,
    noble_npkg_nld1_verify_out_t *nld1_out,
    const char **err_out) {
    noble_npkg_t tmp;
    if (!noble_npkg_inspect_nld1_pinned(
            path,
            base_ndjson,
            base_ndjson_len,
            nld1_bytes,
            nld1_len,
            target_root,
            expected_spec_id_32,
            expected_exec_text_blake3_32,
            expected_base_closure_blake3_32,
            expected_delta_payload_blake3_32,
            &tmp,
            nld1_out,
            err_out)) {
        if (out != NULL) {
            memset(out, 0, sizeof(*out));
            out->fd = -1;
        }
        return false;
    }
    free(tmp.exec_ro_buf);
    free(tmp.syms);
    if (out != NULL) {
        memset(out, 0, sizeof(*out));
        out->fd = -1;
    }
    noble_npkg_set_err_(err_out, "E_EXEC_PORT_REQUIRED");
    return false;
}

/* UNADMITTED: `noble_npkg_open_nld1_unadmitted_pinned` without caller pins. */
static NOBLE_NPKG_UNUSED bool noble_npkg_open_nld1_unadmitted(
    const char *path,
    const uint8_t *base_ndjson,
    size_t base_ndjson_len,
    const uint8_t *nld1_bytes,
    size_t nld1_len,
    const char *target_root,
    noble_npkg_t *out,
    noble_npkg_nld1_verify_out_t *nld1_out,
    const char **err_out) {
    return noble_npkg_open_nld1_unadmitted_pinned(
        path,
        base_ndjson,
        base_ndjson_len,
        nld1_bytes,
        nld1_len,
        target_root,
        NULL,
        NULL,
        NULL,
        NULL,
        out,
        nld1_out,
        err_out);
}

/* Verify a `.npkg` v3 container with UNCONDITIONAL `#![no_std]` NoStdLeanKernel replay of
 * 100% of embedded per-symbol NLD1 proofs (`r[NPKGV3-LOADER-01]`).
 * Always fails closed without raw C RX mapping: `noble_abi_verify_npkg_v3` takes no consumer
 * statements or code bindings (reports `admitted == 0` -> `E_NPKG_V3_UNBOUND_STATEMENT`),
 * and OS RX sealing lives exclusively behind Rust's single `SealPermit` funnel.
 * Rejects legacy unreplayed v1/v2 containers (E_NPKG_LEGACY_UNREPLAYED_RETIRED), CI dev keys
 * when `require_prod_key_custody != 0` (E_RELEASE_DEV_KEY_FORBIDDEN), and compromised-key forgeries. */
static NOBLE_NPKG_UNUSED bool noble_npkg_open_v3(
    const char *path,
    const uint8_t *base_ndjson,
    size_t base_ndjson_len,
    const uint8_t *lms_pubkey,
    size_t lms_pubkey_len,
    const uint8_t *lms_sig,
    size_t lms_sig_len,
    uint32_t require_prod_key_custody,
    noble_npkg_t *out,
    noble_npkg_nld1_verify_out_t *nld1_out,
    const char **err_out
) {
    if (!path || !base_ndjson || base_ndjson_len == 0u || !out) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    if (nld1_out != NULL) {
        memset(nld1_out, 0, sizeof(*nld1_out));
    }
    memset(out, 0, sizeof(*out));
    out->fd = -1;
    if (require_prod_key_custody != 0u && lms_pubkey != NULL &&
        noble_npkg_is_dev_ci_lms_pubkey(lms_pubkey, lms_pubkey_len)) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_DEV_KEY_FORBIDDEN));
        return false;
    }

    int oflags = O_RDONLY | O_CLOEXEC;
#ifdef O_NOFOLLOW
    oflags |= O_NOFOLLOW;
#endif
#ifdef O_NONBLOCK
    oflags |= O_NONBLOCK;
#endif
    int fd = open(path, oflags);
    if (fd < 0) {
        noble_npkg_set_err_(err_out, "E_OPEN");
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) ||
        st.st_size < (off_t)NOBLE_NPKG_HEADER_SIZE ||
        (uint64_t)st.st_size > NOBLE_NPKG_MAX_FILE_BYTES) {
        close(fd);
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_FILE_SIZE");
        return false;
    }
    size_t fsz = (size_t)st.st_size;
    uint8_t *snapshot = (uint8_t *)malloc(fsz);
    if (!snapshot) {
        close(fd);
        noble_npkg_set_err_(err_out, "E_OOM");
        return false;
    }
    if (!noble_npkg_pread_exact_(fd, snapshot, fsz, 0)) {
        free(snapshot);
        close(fd);
        noble_npkg_set_err_(err_out, "E_PREAD");
        return false;
    }
    close(fd);

    noble_npkg_nld1_verify_out_t local_v3;
    memset(&local_v3, 0, sizeof(local_v3));
    int32_t abi_rc = noble_abi_verify_npkg_v3(
        snapshot,
        fsz,
        base_ndjson,
        base_ndjson_len,
        NULL,
        NULL,
        lms_pubkey,
        lms_pubkey_len,
        lms_sig,
        lms_sig_len,
        require_prod_key_custody,
        &local_v3);
    free(snapshot);
    if (abi_rc != NOBLE_ABI_OK || local_v3.admitted != 1u || local_v3.npkg_version != 3u) {
        noble_npkg_set_err_(
            err_out,
            abi_rc != NOBLE_ABI_OK ? noble_verify_abi_status_code(abi_rc) : "E_NPKG_V3_UNBOUND_STATEMENT");
        return false;
    }
    noble_npkg_set_err_(err_out, "E_EXEC_PORT_REQUIRED");
    return false;
}

#ifndef NOBLE_STDLIB_H
/* Exact C ABI mirror of `NobleStdlibExpectedStmtDesc` (`tools/noble-verify-abi/src/stdlib_cabi.rs`). */
typedef struct NobleStdlibExpectedStmtDesc {
    const uint8_t *isa_ptr;
    size_t isa_len;
    const uint8_t *symbol_ptr;
    size_t symbol_len;
    const uint8_t *stmt_json_ptr;
    size_t stmt_json_len;
    const uint8_t *code_def_ptr;
    size_t code_def_len;
    uint32_t code_layout;
    uint32_t reserved0;
    const uint8_t *meaning_closure_blake3_32;
} NobleStdlibExpectedStmtDesc;

int32_t noble_stdlib_admit_npkg_v3(
    const uint8_t *npkg_ptr,
    size_t npkg_len,
    const uint8_t *base_ndjson_ptr,
    size_t base_ndjson_len,
    const NobleStdlibExpectedStmtDesc *expected_stmts_ptr,
    size_t expected_stmts_count,
    const uint8_t *lms_pubkey_ptr,
    size_t lms_pubkey_len,
    const uint8_t *lms_sig_ptr,
    size_t lms_sig_len,
    noble_npkg_nld1_verify_out_t *out
);
#endif

typedef NobleStdlibExpectedStmtDesc noble_npkg_expected_stmt_desc_t;

/* First-class admitted-by-default `.npkg` v3 verification wrapper delegating to
 * `noble_stdlib_admit_npkg_v3`: requires consumer-owned expected theorem statements,
 * exact code-byte bindings (`code_def` + `meaning_closure_blake3_32`), and a production
 * LMS/HSS signature. Zero keyless bypass; rejects CI dev keys fail-closed. */
static NOBLE_NPKG_UNUSED bool noble_npkg_admit_v3(
    const uint8_t *npkg_bytes,
    size_t npkg_len,
    const uint8_t *base_ndjson,
    size_t base_ndjson_len,
    const noble_npkg_expected_stmt_desc_t *expected_stmts,
    size_t expected_stmts_count,
    const uint8_t *lms_pubkey,
    size_t lms_pubkey_len,
    const uint8_t *lms_sig,
    size_t lms_sig_len,
    noble_npkg_nld1_verify_out_t *nld1_out,
    const char **err_out
) {
    if (nld1_out != NULL) {
        memset(nld1_out, 0, sizeof(*nld1_out));
    }
    if (!npkg_bytes || npkg_len == 0u || !base_ndjson || base_ndjson_len == 0u) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    if (!expected_stmts || expected_stmts_count == 0u) {
        noble_npkg_set_err_(err_out, "E_NPKG_V3_UNBOUND_STATEMENT");
        return false;
    }
    if (!lms_pubkey || lms_pubkey_len == 0u || !lms_sig || lms_sig_len == 0u) {
        noble_npkg_set_err_(err_out, "E_NPKG_V3_UNAUTHENTICATED");
        return false;
    }
    if (noble_npkg_is_dev_ci_lms_pubkey(lms_pubkey, lms_pubkey_len)) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_DEV_KEY_FORBIDDEN));
        return false;
    }

    noble_npkg_nld1_verify_out_t local_v3;
    memset(&local_v3, 0, sizeof(local_v3));
    int32_t abi_rc = noble_stdlib_admit_npkg_v3(
        npkg_bytes,
        npkg_len,
        base_ndjson,
        base_ndjson_len,
        expected_stmts,
        expected_stmts_count,
        lms_pubkey,
        lms_pubkey_len,
        lms_sig,
        lms_sig_len,
#ifdef NOBLE_STDLIB_H
        (NobleNpkgNld1VerifyOut *)(void *)&local_v3
#else
        &local_v3
#endif
    );
    if (abi_rc != NOBLE_ABI_OK || local_v3.admitted != 1u || local_v3.npkg_version != 3u) {
        noble_npkg_set_err_(
            err_out,
            abi_rc != NOBLE_ABI_OK
                ? noble_verify_abi_status_code(abi_rc)
                : "E_NPKG_V3_UNBOUND_STATEMENT");
        return false;
    }
    if (nld1_out != NULL) {
        *nld1_out = local_v3;
    }
    return true;
}
#endif

/* =========================================================================
 * 4. Portable Host ISA Detection (CPUID Leaf 7 / aarch64 AT_HWCAP) &
 *    Symbol Dispatch Adapters
 * ========================================================================= */

static NOBLE_NPKG_UNUSED uint32_t noble_npkg_detect_host_isa_caps(void) {
#if defined(__x86_64__)
    uint32_t caps = NOBLE_NPKG_ISA_X86_64_BASELINE;
#if defined(__GNUC__) || defined(__clang__)
    unsigned int max_leaf = __get_cpuid_max(0, NULL);
    if (max_leaf >= 1u) {
        unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
        if (__get_cpuid(1u, &eax, &ebx, &ecx, &edx)) {
            bool hw_sse41 = (ecx & (1u << 19)) != 0u;
            bool hw_sse42 = (ecx & (1u << 20)) != 0u;
            bool hw_fma = (ecx & (1u << 12)) != 0u;
            if (hw_sse41 && __builtin_cpu_supports("sse4.1")) {
                caps |= NOBLE_NPKG_ISA_X86_64_SSE4_1;
            }
            if (hw_sse42 && __builtin_cpu_supports("sse4.2")) {
                caps |= NOBLE_NPKG_ISA_X86_64_SSE4_1 | NOBLE_NPKG_ISA_X86_64_SSE4_2;
            }
            if (hw_fma && __builtin_cpu_supports("fma")) {
                caps |= NOBLE_NPKG_ISA_X86_64_FMA;
            }
        }
    }
    if (max_leaf >= 7u) {
        unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
        if (__get_cpuid_count(7u, 0u, &eax, &ebx, &ecx, &edx)) {
            bool hw_bmi1 = (ebx & (1u << 3)) != 0u;
            bool hw_avx2 = (ebx & (1u << 5)) != 0u;
            bool hw_bmi2 = (ebx & (1u << 8)) != 0u;
            bool hw_avx512f = (ebx & (1u << 16)) != 0u;
            bool hw_avx512dq = (ebx & (1u << 17)) != 0u;
            bool hw_avx512bw = (ebx & (1u << 30)) != 0u;
            bool hw_avx512vl = (ebx & (1u << 31)) != 0u;
            if (hw_bmi1 && hw_avx2 && __builtin_cpu_supports("avx2")) {
                caps |= NOBLE_NPKG_ISA_X86_64_AVX2;
                if (hw_bmi2 && __builtin_cpu_supports("bmi2")) {
                    caps |= NOBLE_NPKG_ISA_X86_64_BMI2;
                }
                if (hw_avx512f && hw_avx512vl &&
                    __builtin_cpu_supports("avx512f") &&
                    __builtin_cpu_supports("avx512vl")) {
                    caps |= NOBLE_NPKG_ISA_X86_64_AVX512VL;
                    if (hw_avx512bw && __builtin_cpu_supports("avx512bw")) {
                        caps |= NOBLE_NPKG_ISA_X86_64_AVX512BW;
                    }
                    if (hw_avx512dq && __builtin_cpu_supports("avx512dq")) {
                        caps |= NOBLE_NPKG_ISA_X86_64_AVX512DQ;
                    }
                }
            }
        }
    }
#endif
    return caps;
#elif defined(__aarch64__)
    uint32_t caps = 0u;
#if defined(__linux__) && defined(AT_HWCAP)
    unsigned long hwcap = getauxval(AT_HWCAP);
#ifdef HWCAP_ASIMD
    if ((hwcap & HWCAP_ASIMD) != 0UL) {
        caps |= NOBLE_NPKG_ISA_AARCH64_NEON;
    }
#else
    if ((hwcap & (1UL << 1)) != 0UL) {
        caps |= NOBLE_NPKG_ISA_AARCH64_NEON;
    }
#endif
#elif defined(__ARM_NEON)
    caps |= NOBLE_NPKG_ISA_AARCH64_NEON;
#endif
    return caps;
#elif defined(__riscv) && (__riscv_xlen == 64)
    return NOBLE_NPKG_ISA_RISCV64;
#elif defined(__wasm32__)
    return NOBLE_NPKG_ISA_WASM32;
#else
    return 0u;
#endif
}

static NOBLE_NPKG_UNUSED const noble_npkg_sym_t *noble_npkg_select_sym_for_isa(
    const noble_npkg_t *handle,
    const char *symbol_name,
    uint32_t host_caps,
    const char **err_out) {
    if (handle == NULL || symbol_name == NULL || handle->syms == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return NULL;
    }
    bool saw_symbol = false;
    const noble_npkg_sym_t *best = NULL;
    int best_prio = -1;
    for (size_t i = 0; i < handle->sym_count; ++i) {
        if (!noble_npkg_streq(handle->syms[i].name, symbol_name)) {
            continue;
        }
        saw_symbol = true;
        uint32_t req = noble_npkg_isa_required_caps(handle->syms[i].isa);
        if (req == 0u || (host_caps & req) != req) {
            continue;
        }
        int prio = noble_npkg_isa_priority(req);
        if (prio > best_prio) {
            best_prio = prio;
            best = &handle->syms[i];
        }
    }
    if (best == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(
            saw_symbol ? NOBLE_NPKG_ERR_NO_COMPATIBLE_ISA : NOBLE_NPKG_ERR_SYMBOL_NOT_FOUND));
    }
    return best;
}

static NOBLE_NPKG_UNUSED const uint8_t *noble_npkg_select_ro_bytes_for_isa(
    const noble_npkg_t *handle,
    const char *symbol_name,
    uint32_t host_caps,
    const noble_npkg_sym_t **sym_out,
    const char **err_out) {
    if (sym_out != NULL) {
        *sym_out = NULL;
    }
    if (handle == NULL || handle->exec_ro_buf == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return NULL;
    }
    const noble_npkg_sym_t *sym = noble_npkg_select_sym_for_isa(handle, symbol_name, host_caps, err_out);
    if (sym == NULL) {
        return NULL;
    }
    if ((uint64_t)sym->offset > (uint64_t)handle->exec_ro_len ||
        (uint64_t)sym->size > (uint64_t)handle->exec_ro_len - (uint64_t)sym->offset) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_SYMBOL_BOUNDS));
        return NULL;
    }
    if (sym_out != NULL) {
        *sym_out = sym;
    }
    return handle->exec_ro_buf + sym->offset;
}

static NOBLE_NPKG_UNUSED const uint8_t *noble_npkg_select_ro_bytes_for_host(
    const noble_npkg_t *handle,
    const char *symbol_name,
    const noble_npkg_sym_t **sym_out,
    const char **err_out) {
    return noble_npkg_select_ro_bytes_for_isa(
        handle, symbol_name, noble_npkg_detect_host_isa_caps(), sym_out, err_out);
}

static NOBLE_NPKG_UNUSED void *noble_npkg_select_symbol_for_isa(
    const noble_npkg_t *handle,
    const char *symbol_name,
    uint32_t host_caps,
    const noble_npkg_sym_t **sym_out,
    const char **err_out) {
    if (sym_out != NULL) {
        *sym_out = NULL;
    }
    if (handle == NULL || handle->exec_map == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return NULL;
    }
    const noble_npkg_sym_t *sym = noble_npkg_select_sym_for_isa(handle, symbol_name, host_caps, err_out);
    if (sym == NULL) {
        return NULL;
    }
    if (sym_out != NULL) {
        *sym_out = sym;
    }
    return (uint8_t *)handle->exec_map + sym->offset;
}

static NOBLE_NPKG_UNUSED void *noble_npkg_select_symbol_for_host(
    const noble_npkg_t *handle,
    const char *symbol_name,
    const noble_npkg_sym_t **sym_out,
    const char **err_out) {
    return noble_npkg_select_symbol_for_isa(
        handle, symbol_name, noble_npkg_detect_host_isa_caps(), sym_out, err_out);
}

static NOBLE_NPKG_UNUSED const noble_npkg_sym_t *noble_npkg_lookup_sym(const noble_npkg_t *handle,
                                                                       const char *symbol_name) {
    if (handle == NULL || symbol_name == NULL || handle->syms == NULL) {
        return NULL;
    }
    return noble_npkg_select_sym_for_isa(
        handle, symbol_name, noble_npkg_detect_host_isa_caps(), NULL);
}

static NOBLE_NPKG_UNUSED void *noble_npkg_lookup(const noble_npkg_t *handle,
                                                 const char *symbol_name) {
    if (handle == NULL || handle->exec_map == NULL) {
        return NULL;
    }
    const noble_npkg_sym_t *sym = noble_npkg_lookup_sym(handle, symbol_name);
    if (sym == NULL) {
        return NULL;
    }
    return (uint8_t *)handle->exec_map + sym->offset;
}

static NOBLE_NPKG_UNUSED void noble_npkg_close(noble_npkg_t *handle) {
    if (handle == NULL) {
        return;
    }
    if (handle->has_exec_port && handle->exec_port.unmap_rx != NULL && handle->exec_map != NULL) {
        handle->exec_port.unmap_rx(handle->exec_port.ctx, handle->exec_map, handle->exec_map_len);
    }
    free(handle->exec_ro_buf);
    free(handle->syms);
    if (handle->fd >= 0) {
        close(handle->fd);
    }
    memset(handle, 0, sizeof(*handle));
    handle->fd = -1;
}

/* =========================================================================
 * 5. Fail-Closed POSIX `noble_npkg_host_port_t` Stub (Zero Raw C RX Mapping)
 * ========================================================================= */

static void *noble_npkg_posix_port_map_rx_(void *ctx, const uint8_t *code_bytes,
                                           size_t code_len, const char **err_out) {
    (void)ctx;
    if (code_bytes == NULL || code_len == 0u) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return NULL;
    }
    noble_npkg_set_err_(err_out, "E_EXEC_PORT_REQUIRED");
    return NULL;
}

static void noble_npkg_posix_port_unmap_rx_(void *ctx, void *rx_base, size_t rx_len) {
    (void)ctx;
    (void)rx_base;
    (void)rx_len;
}

static uint32_t noble_npkg_posix_port_detect_caps_(void *ctx) {
    (void)ctx;
    return noble_npkg_detect_host_isa_caps();
}

static NOBLE_NPKG_UNUSED noble_npkg_host_port_t noble_npkg_make_posix_port(void) {
    noble_npkg_host_port_t port;
    port.map_rx = noble_npkg_posix_port_map_rx_;
    port.unmap_rx = noble_npkg_posix_port_unmap_rx_;
    port.detect_cpu_caps = noble_npkg_posix_port_detect_caps_;
    port.ctx = NULL;
    return port;
}

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_NPKG_H */
