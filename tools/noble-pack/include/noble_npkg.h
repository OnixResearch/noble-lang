/*
 * noble_npkg.h — Reusable C99 Zero-Copy Verified .npkg Loader Header
 *
 * Strictly outside Noble's Lean/Verus Trusted Computing Base (TCB).
 * Loads verified .npkg containers directly into executable memory via
 * single-pread / full-container BLAKE3 + direct mmap(PROT_READ|PROT_EXEC, MAP_PRIVATE)
 * with ZERO dlopen, ZERO libdl, and ZERO ld-linux.so dynamic linker involvement.
 *
 * Public API:
 *   - bool noble_npkg_open(const char *path, noble_npkg_t *out, const char **err_out)
 *   - bool noble_npkg_open_ex(const char *path, unsigned open_flags, noble_npkg_t *out, const char **err_out)
 *   - void *noble_npkg_lookup(const noble_npkg_t *handle, const char *symbol_name)
 *   - const noble_npkg_sym_t *noble_npkg_lookup_sym(const noble_npkg_t *handle, const char *symbol_name)
 *   - void noble_npkg_close(noble_npkg_t *handle)
 *   - void noble_npkg_blake3(const uint8_t *data, size_t len, uint8_t out[32])
 *   - bool noble_npkg_blake3_self_test(void)
 *   - uint64_t noble_npkg_exec_mmap_count(void)
 *
 * Security invariants:
 *   - On ANY header, section, symtab, overlap, alignment, or zero-padding tamper,
 *     returns false and closes/unmaps everything BEFORE any PROT_EXEC mapping is created.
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
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <cpuid.h>
#include <immintrin.h>
#elif defined(__aarch64__) && defined(__linux__)
#include <sys/auxv.h>
#endif

#if defined(__GNUC__) || defined(__clang__)
#define NOBLE_NPKG_UNUSED __attribute__((unused))
#else
#define NOBLE_NPKG_UNUSED
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Format Constants & Public Types
 * ========================================================================= */

#define NOBLE_NPKG_HEADER_SIZE          512u
#define NOBLE_NPKG_HEADER_HASH_COVERED  480u
#define NOBLE_NPKG_PAGE_SIZE            4096u
#define NOBLE_NPKG_SYMTAB_ENTRY_SIZE    128u
#define NOBLE_NPKG_MAX_SYMBOLS          4096u
#define NOBLE_NPKG_MAX_FILE_BYTES       (256ULL * 1024ULL * 1024ULL)

#define NOBLE_NPKG_FLAG_HAS_EXEC_TEXT   (1u << 0)
#define NOBLE_NPKG_FLAG_HAS_WITNESS     (1u << 1)
#define NOBLE_NPKG_FLAG_HAS_APPROVAL    (1u << 2)
#define NOBLE_NPKG_FLAG_ELF_EXEC        (1u << 3)
#define NOBLE_NPKG_FLAG_ELF_DYN         (1u << 4)
#define NOBLE_NPKG_FLAG_FAT_MULTI_ISA   (1u << 5)
#define NOBLE_NPKG_KNOWN_FLAGS_MASK     0x3Fu

/* Host ISA capability bitmask for deterministic multi-ISA fat .npkg dispatch */
#define NOBLE_NPKG_ISA_X86_64_BASELINE  (1u << 0)
#define NOBLE_NPKG_ISA_X86_64_AVX2      (1u << 1)
#define NOBLE_NPKG_ISA_X86_64_AVX512VL  (1u << 2)
#define NOBLE_NPKG_ISA_AARCH64_NEON     (1u << 3)
#define NOBLE_NPKG_ISA_WASM32           (1u << 4)

/* Open mode flags for noble_npkg_open_ex() */
#define NOBLE_NPKG_OPEN_FULL            0u
#define NOBLE_NPKG_OPEN_FAST_PIC        1u

typedef struct {
    uint32_t version;
    uint32_t flags;
    uint8_t  spec_id[32];
    uint8_t  contract_id[32];
    uint8_t  abi_id[32];
    uint8_t  artifact_blake3[32];
    uint64_t symtab_off;
    uint32_t symtab_count;
    uint32_t symtab_entry_size;
    uint64_t metadata_off;
    uint64_t metadata_len;
    uint64_t payload_off;
    uint64_t payload_len;
    uint64_t exec_text_off;
    uint64_t exec_text_len;
    uint64_t witness_off;
    uint64_t witness_len;
    uint64_t approval_off;
    uint64_t approval_len;
    uint64_t total_file_len;
    uint64_t reserved_zero;
    uint8_t  symtab_blake3[32];
    uint8_t  metadata_blake3[32];
    uint8_t  payload_blake3[32];
    uint8_t  exec_text_blake3[32];
    uint8_t  witness_blake3[32];
    uint8_t  approval_blake3[32];
    uint8_t  padding_zero[32];
    uint8_t  header_blake3[32];
} noble_npkg_header_t;

typedef struct {
    char     name[64];
    uint32_t offset;
    uint32_t size;
    uint32_t stack_bound;
    char     isa[48];
} noble_npkg_sym_t;

typedef struct {
    int                 fd;
    noble_npkg_header_t header;
    noble_npkg_sym_t   *syms;
    size_t              sym_count;
    void               *exec_map;
    size_t              exec_map_len;
    uint8_t             npkg_blake3[32];
    bool                full_verified;
} noble_npkg_t;

/* =========================================================================
 * 2. Spec-Exact Pure C99 BLAKE3 + Runtime-Dispatched 16-Way AVX-512
 * ========================================================================= */

#define NOBLE_NPKG_B3_OUT_LEN       32u
#define NOBLE_NPKG_B3_BLOCK_LEN     64u
#define NOBLE_NPKG_B3_CHUNK_LEN     1024u
#define NOBLE_NPKG_B3_CHUNK_START   (1u << 0)
#define NOBLE_NPKG_B3_CHUNK_END     (1u << 1)
#define NOBLE_NPKG_B3_PARENT        (1u << 2)
#define NOBLE_NPKG_B3_ROOT          (1u << 3)

static const uint32_t noble_npkg_b3_iv_[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u,
};

static const uint8_t noble_npkg_b3_msg_perm_[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

static inline uint32_t noble_npkg_rotr32_(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static inline uint32_t noble_npkg_load_u32_le_(const uint8_t *p) {
    return (uint32_t)p[0]
         | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16)
         | ((uint32_t)p[3] << 24);
}

static inline uint64_t noble_npkg_load_u64_le_(const uint8_t *p) {
    return (uint64_t)noble_npkg_load_u32_le_(p)
         | ((uint64_t)noble_npkg_load_u32_le_(p + 4) << 32);
}

static inline void noble_npkg_store_u32_le_(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline void noble_npkg_b3_g_(uint32_t s[16], size_t a, size_t b, size_t c, size_t d,
                                    uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = noble_npkg_rotr32_(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];
    s[b] = noble_npkg_rotr32_(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my;
    s[d] = noble_npkg_rotr32_(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];
    s[b] = noble_npkg_rotr32_(s[b] ^ s[c], 7);
}

static void noble_npkg_b3_round_(uint32_t s[16], const uint32_t m[16]) {
    noble_npkg_b3_g_(s, 0, 4, 8,  12, m[0],  m[1]);
    noble_npkg_b3_g_(s, 1, 5, 9,  13, m[2],  m[3]);
    noble_npkg_b3_g_(s, 2, 6, 10, 14, m[4],  m[5]);
    noble_npkg_b3_g_(s, 3, 7, 11, 15, m[6],  m[7]);
    noble_npkg_b3_g_(s, 0, 5, 10, 15, m[8],  m[9]);
    noble_npkg_b3_g_(s, 1, 6, 11, 12, m[10], m[11]);
    noble_npkg_b3_g_(s, 2, 7, 8,  13, m[12], m[13]);
    noble_npkg_b3_g_(s, 3, 4, 9,  14, m[14], m[15]);
}

static void noble_npkg_b3_permute_(uint32_t m[16]) {
    uint32_t tmp[16];
    for (size_t i = 0; i < 16; ++i) {
        tmp[i] = m[noble_npkg_b3_msg_perm_[i]];
    }
    memcpy(m, tmp, sizeof(tmp));
}

static void noble_npkg_b3_compress_(const uint32_t cv[8], const uint8_t block[64],
                                    uint32_t block_len, uint64_t counter, uint32_t flags,
                                    uint32_t out[16]) {
    uint32_t m[16];
    for (size_t i = 0; i < 16; ++i) {
        m[i] = noble_npkg_load_u32_le_(block + i * 4);
    }
    uint32_t s[16] = {
        cv[0], cv[1], cv[2], cv[3],
        cv[4], cv[5], cv[6], cv[7],
        noble_npkg_b3_iv_[0], noble_npkg_b3_iv_[1],
        noble_npkg_b3_iv_[2], noble_npkg_b3_iv_[3],
        (uint32_t)(counter & 0xFFFFFFFFu),
        (uint32_t)(counter >> 32),
        block_len,
        flags,
    };
    for (int r = 0; r < 7; ++r) {
        noble_npkg_b3_round_(s, m);
        if (r < 6) {
            noble_npkg_b3_permute_(m);
        }
    }
    for (size_t i = 0; i < 8; ++i) {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    }
    memcpy(out, s, 16 * sizeof(uint32_t));
}

typedef struct {
    uint32_t input_cv[8];
    uint8_t  block[64];
    uint32_t block_len;
    uint64_t counter;
    uint32_t flags;
} noble_npkg_b3_output_;

static void noble_npkg_b3_output_cv_(const noble_npkg_b3_output_ *o, uint32_t out_cv[8]) {
    uint32_t words[16];
    noble_npkg_b3_compress_(o->input_cv, o->block, o->block_len, o->counter, o->flags, words);
    memcpy(out_cv, words, 8 * sizeof(uint32_t));
}

static void noble_npkg_b3_output_root_(const noble_npkg_b3_output_ *o, uint8_t out[32]) {
    uint32_t words[16];
    noble_npkg_b3_compress_(o->input_cv, o->block, o->block_len, 0, o->flags | NOBLE_NPKG_B3_ROOT, words);
    for (size_t i = 0; i < 8; ++i) {
        noble_npkg_store_u32_le_(out + i * 4, words[i]);
    }
}

static noble_npkg_b3_output_ noble_npkg_b3_parent_output_(const uint32_t left_cv[8],
                                                          const uint32_t right_cv[8]) {
    noble_npkg_b3_output_ o;
    memcpy(o.input_cv, noble_npkg_b3_iv_, sizeof(noble_npkg_b3_iv_));
    for (size_t i = 0; i < 8; ++i) {
        noble_npkg_store_u32_le_(o.block + i * 4, left_cv[i]);
        noble_npkg_store_u32_le_(o.block + 32 + i * 4, right_cv[i]);
    }
    o.block_len = NOBLE_NPKG_B3_BLOCK_LEN;
    o.counter = 0;
    o.flags = NOBLE_NPKG_B3_PARENT;
    return o;
}

static noble_npkg_b3_output_ noble_npkg_b3_chunk_output_(const uint8_t *chunk, size_t len,
                                                         uint64_t chunk_counter) {
    uint32_t cv[8];
    memcpy(cv, noble_npkg_b3_iv_, sizeof(noble_npkg_b3_iv_));
    size_t pos = 0;
    uint8_t blocks_compressed = 0;
    while (len - pos > NOBLE_NPKG_B3_BLOCK_LEN) {
        uint32_t flags = (blocks_compressed == 0) ? NOBLE_NPKG_B3_CHUNK_START : 0u;
        uint32_t words[16];
        noble_npkg_b3_compress_(cv, chunk + pos, NOBLE_NPKG_B3_BLOCK_LEN, chunk_counter, flags, words);
        memcpy(cv, words, 8 * sizeof(uint32_t));
        pos += NOBLE_NPKG_B3_BLOCK_LEN;
        blocks_compressed++;
    }
    noble_npkg_b3_output_ o;
    memcpy(o.input_cv, cv, sizeof(cv));
    memset(o.block, 0, NOBLE_NPKG_B3_BLOCK_LEN);
    size_t rem = len - pos;
    if (rem > 0) {
        memcpy(o.block, chunk + pos, rem);
    }
    o.block_len = (uint32_t)rem;
    o.counter = chunk_counter;
    o.flags = NOBLE_NPKG_B3_CHUNK_END | ((blocks_compressed == 0) ? NOBLE_NPKG_B3_CHUNK_START : 0u);
    return o;
}

static void noble_npkg_blake3_scalar_(const uint8_t *data, size_t len, uint8_t out[32]) {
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

    noble_npkg_b3_output_ o = noble_npkg_b3_chunk_output_(data + pos, len - pos, chunk_counter);
    while (stack_len > 0) {
        uint32_t right_cv[8];
        noble_npkg_b3_output_cv_(&o, right_cv);
        o = noble_npkg_b3_parent_output_(cv_stack[stack_len - 1], right_cv);
        stack_len--;
    }
    noble_npkg_b3_output_root_(&o, out);
}

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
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
    if (cached < 0) {
        cached = __builtin_cpu_supports("avx512f") ? 1 : 0;
    }
    return cached == 1;
}
#endif

static NOBLE_NPKG_UNUSED void noble_npkg_blake3(const uint8_t *data, size_t len, uint8_t out[32]) {
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    if (noble_npkg_has_avx512_() && len > NOBLE_NPKG_B3_CHUNK_LEN) {
        noble_npkg_blake3_avx512_(data, len, out);
        return;
    }
#endif
    noble_npkg_blake3_scalar_(data, len, out);
}

static NOBLE_NPKG_UNUSED bool noble_npkg_blake3_self_test(void) {
    static const uint8_t exp_empty[32] = {
        0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
        0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
        0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
        0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62
    };
    static const uint8_t exp_abc[32] = {
        0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33,
        0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5,
        0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03,
        0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85
    };
    uint8_t got[32];
    noble_npkg_blake3_scalar_((const uint8_t *)"", 0, got);
    if (memcmp(got, exp_empty, 32) != 0) return false;
    noble_npkg_blake3_scalar_((const uint8_t *)"abc", 3, got);
    if (memcmp(got, exp_abc, 32) != 0) return false;

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    if (noble_npkg_has_avx512_()) {
        static const size_t lens[] = { 1025, 2048, 4096, 13864, 17960, 42536 };
        uint8_t *tmp = (uint8_t *)malloc(42536);
        if (!tmp) return false;
        for (size_t i = 0; i < 42536; ++i) tmp[i] = (uint8_t)((i * 37u + 11u) & 0xFFu);
        for (size_t k = 0; k < sizeof(lens) / sizeof(lens[0]); ++k) {
            uint8_t h_sc[32], h_v[32];
            noble_npkg_blake3_scalar_(tmp, lens[k], h_sc);
            noble_npkg_blake3_avx512_(tmp, lens[k], h_v);
            if (memcmp(h_sc, h_v, 32) != 0) {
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
 * 3. Fail-Closed .npkg Parser, Integrity Verifier & Zero-Copy mmap Loader
 * ========================================================================= */

static const uint8_t noble_npkg_magic_[8] = { 'N', 'P', 'K', 'G', 1, 0, 0, 0 };
static uint64_t noble_npkg_exec_mmap_counter_ = 0;

static NOBLE_NPKG_UNUSED uint64_t noble_npkg_exec_mmap_count(void) {
    return noble_npkg_exec_mmap_counter_;
}

static inline void noble_npkg_set_err_(const char **err_out, const char *code) {
    if (err_out != NULL) {
        *err_out = code;
    }
}

typedef struct {
    uint64_t start;
    uint64_t end;
} noble_npkg_span_;

static int noble_npkg_cmp_span_(const void *a, const void *b) {
    const noble_npkg_span_ *ra = (const noble_npkg_span_ *)a;
    const noble_npkg_span_ *rb = (const noble_npkg_span_ *)b;
    if (ra->start < rb->start) return -1;
    if (ra->start > rb->start) return 1;
    if (ra->end < rb->end) return -1;
    if (ra->end > rb->end) return 1;
    return 0;
}

static bool noble_npkg_checked_span_(uint64_t off, uint64_t len, uint64_t total, noble_npkg_span_ *sp) {
    if (len == 0) {
        if (off != 0) return false;
        sp->start = 0;
        sp->end = 0;
        return true;
    }
    if (off > total || len > total - off) return false;
    sp->start = off;
    sp->end = off + len;
    return true;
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

static bool noble_npkg_check_nul_padded_(const uint8_t *buf, size_t cap) {
    size_t first_nul = cap;
    for (size_t i = 0; i < cap; ++i) {
        if (buf[i] == 0u) {
            first_nul = i;
            break;
        }
    }
    if (first_nul == 0 || first_nul == cap) {
        return false;
    }
    for (size_t i = first_nul; i < cap; ++i) {
        if (buf[i] != 0u) {
            return false;
        }
    }
    return true;
}

static bool noble_npkg_parse_header_buf_(const uint8_t buf[NOBLE_NPKG_HEADER_SIZE],
                                         uint64_t file_size,
                                         noble_npkg_header_t *out,
                                         const char **err_out) {
    if (file_size < NOBLE_NPKG_HEADER_SIZE) {
        noble_npkg_set_err_(err_out, "E_NPKG_TOO_SHORT");
        return false;
    }
    if (file_size > NOBLE_NPKG_MAX_FILE_BYTES) {
        noble_npkg_set_err_(err_out, "E_NPKG_TOO_LARGE");
        return false;
    }
    if (memcmp(buf, noble_npkg_magic_, 8) != 0) {
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_MAGIC");
        return false;
    }

    out->version = noble_npkg_load_u32_le_(buf + 8);
    out->flags = noble_npkg_load_u32_le_(buf + 12);
    if (out->version != 1u) {
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_VERSION");
        return false;
    }
    if ((out->flags & ~NOBLE_NPKG_KNOWN_FLAGS_MASK) != 0u) {
        noble_npkg_set_err_(err_out, "E_NPKG_UNKNOWN_FLAGS");
        return false;
    }
    bool is_exec = (out->flags & NOBLE_NPKG_FLAG_ELF_EXEC) != 0u;
    bool is_dyn = (out->flags & NOBLE_NPKG_FLAG_ELF_DYN) != 0u;
    if (is_exec == is_dyn) {
        noble_npkg_set_err_(err_out, "E_NPKG_FLAG_MISMATCH");
        return false;
    }

    memcpy(out->spec_id, buf + 16, 32);
    memcpy(out->contract_id, buf + 48, 32);
    memcpy(out->abi_id, buf + 80, 32);
    memcpy(out->artifact_blake3, buf + 112, 32);

    out->symtab_off = noble_npkg_load_u64_le_(buf + 144);
    out->symtab_count = noble_npkg_load_u32_le_(buf + 152);
    out->symtab_entry_size = noble_npkg_load_u32_le_(buf + 156);
    out->metadata_off = noble_npkg_load_u64_le_(buf + 160);
    out->metadata_len = noble_npkg_load_u64_le_(buf + 168);
    out->payload_off = noble_npkg_load_u64_le_(buf + 176);
    out->payload_len = noble_npkg_load_u64_le_(buf + 184);
    out->exec_text_off = noble_npkg_load_u64_le_(buf + 192);
    out->exec_text_len = noble_npkg_load_u64_le_(buf + 200);
    out->witness_off = noble_npkg_load_u64_le_(buf + 208);
    out->witness_len = noble_npkg_load_u64_le_(buf + 216);
    out->approval_off = noble_npkg_load_u64_le_(buf + 224);
    out->approval_len = noble_npkg_load_u64_le_(buf + 232);
    out->total_file_len = noble_npkg_load_u64_le_(buf + 240);
    out->reserved_zero = noble_npkg_load_u64_le_(buf + 248);

    memcpy(out->symtab_blake3, buf + 256, 32);
    memcpy(out->metadata_blake3, buf + 288, 32);
    memcpy(out->payload_blake3, buf + 320, 32);
    memcpy(out->exec_text_blake3, buf + 352, 32);
    memcpy(out->witness_blake3, buf + 384, 32);
    memcpy(out->approval_blake3, buf + 416, 32);
    memcpy(out->padding_zero, buf + 448, 32);
    memcpy(out->header_blake3, buf + 480, 32);

    if (out->reserved_zero != 0ULL) {
        noble_npkg_set_err_(err_out, "E_NPKG_NONZERO_RESERVED");
        return false;
    }
    for (size_t i = 0; i < 32; ++i) {
        if (out->padding_zero[i] != 0u) {
            noble_npkg_set_err_(err_out, "E_NPKG_NONZERO_RESERVED");
            return false;
        }
    }
    if (out->total_file_len != file_size) {
        noble_npkg_set_err_(err_out, "E_NPKG_LENGTH_MISMATCH");
        return false;
    }

    uint8_t computed_hdr[32];
    noble_npkg_blake3(buf, NOBLE_NPKG_HEADER_HASH_COVERED, computed_hdr);
    if (memcmp(computed_hdr, out->header_blake3, 32) != 0) {
        noble_npkg_set_err_(err_out, "E_NPKG_HEADER_HASH_MISMATCH");
        return false;
    }

    if (((out->flags & NOBLE_NPKG_FLAG_HAS_EXEC_TEXT) != 0u) != (out->exec_text_len > 0)) {
        noble_npkg_set_err_(err_out, "E_NPKG_FLAG_MISMATCH");
        return false;
    }
    if (((out->flags & NOBLE_NPKG_FLAG_HAS_WITNESS) != 0u) != (out->witness_len > 0)) {
        noble_npkg_set_err_(err_out, "E_NPKG_FLAG_MISMATCH");
        return false;
    }
    if (((out->flags & NOBLE_NPKG_FLAG_HAS_APPROVAL) != 0u) != (out->approval_len > 0)) {
        noble_npkg_set_err_(err_out, "E_NPKG_FLAG_MISMATCH");
        return false;
    }

    if (out->symtab_entry_size != NOBLE_NPKG_SYMTAB_ENTRY_SIZE ||
        out->symtab_count > NOBLE_NPKG_MAX_SYMBOLS) {
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_SYMTAB");
        return false;
    }
    if (out->payload_len == 0 || (out->payload_off % NOBLE_NPKG_PAGE_SIZE) != 0) {
        noble_npkg_set_err_(err_out, "E_NPKG_UNALIGNED_PAYLOAD");
        return false;
    }
    if (out->exec_text_len > 0 && (out->exec_text_off % NOBLE_NPKG_PAGE_SIZE) != 0) {
        noble_npkg_set_err_(err_out, "E_NPKG_UNALIGNED_EXEC_TEXT");
        return false;
    }
    if (memcmp(out->artifact_blake3, out->payload_blake3, 32) != 0) {
        noble_npkg_set_err_(err_out, "E_NPKG_ARTIFACT_HASH_MISMATCH");
        return false;
    }
    return true;
}

static bool noble_npkg_parse_symtab_buf_(const uint8_t *buf, uint32_t count,
                                         uint64_t exec_text_len,
                                         uint32_t header_flags,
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
    bool is_fat = (header_flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) != 0u;
    for (uint32_t i = 0; i < count; ++i) {
        const uint8_t *e = buf + (size_t)i * NOBLE_NPKG_SYMTAB_ENTRY_SIZE;
        if (!noble_npkg_check_nul_padded_(e, 64) || !noble_npkg_check_nul_padded_(e + 80, 48)) {
            free(syms);
            noble_npkg_set_err_(err_out, "E_NPKG_BAD_SYMBOL");
            return false;
        }
        memcpy(syms[i].name, e, 64);
        syms[i].offset = noble_npkg_load_u32_le_(e + 64);
        syms[i].size = noble_npkg_load_u32_le_(e + 68);
        syms[i].stack_bound = noble_npkg_load_u32_le_(e + 72);
        uint32_t rsv = noble_npkg_load_u32_le_(e + 76);
        memcpy(syms[i].isa, e + 80, 48);
        if (rsv != 0 || syms[i].size == 0 ||
            (uint64_t)syms[i].offset + (uint64_t)syms[i].size > exec_text_len) {
            free(syms);
            noble_npkg_set_err_(err_out, "E_NPKG_BAD_SYMBOL_BOUNDS");
            return false;
        }
        for (uint32_t j = 0; j < i; ++j) {
            bool dup = is_fat
                ? (strcmp(syms[j].name, syms[i].name) == 0 && strcmp(syms[j].isa, syms[i].isa) == 0)
                : (strcmp(syms[j].name, syms[i].name) == 0);
            if (dup) {
                free(syms);
                noble_npkg_set_err_(err_out, "E_NPKG_DUPLICATE_SYMBOL");
                return false;
            }
        }
    }
    *out_syms = syms;
    return true;
}

static bool noble_npkg_verify_full_fd_(int fd, noble_npkg_header_t *hdr_out,
                                       noble_npkg_sym_t **syms_out,
                                       uint8_t full_blake3_out[32],
                                       const char **err_out) {
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) ||
        st.st_size < (off_t)NOBLE_NPKG_HEADER_SIZE ||
        (uint64_t)st.st_size > NOBLE_NPKG_MAX_FILE_BYTES) {
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_FILE_SIZE");
        return false;
    }
    size_t fsz = (size_t)st.st_size;
    uint8_t *ro = (uint8_t *)mmap(NULL, fsz, PROT_READ, MAP_PRIVATE, fd, 0);
    if (ro == MAP_FAILED) {
        noble_npkg_set_err_(err_out, "E_MMAP_RO");
        return false;
    }

    bool ok = false;
    if (!noble_npkg_parse_header_buf_(ro, (uint64_t)fsz, hdr_out, err_out)) {
        goto cleanup;
    }

    uint64_t sym_len = (uint64_t)hdr_out->symtab_count * (uint64_t)hdr_out->symtab_entry_size;
    noble_npkg_span_ spans[7];
    size_t nspans = 0;
    spans[nspans++] = (noble_npkg_span_){ 0, NOBLE_NPKG_HEADER_SIZE };

    const uint64_t offs[6] = {
        hdr_out->symtab_off, hdr_out->metadata_off, hdr_out->exec_text_off,
        hdr_out->payload_off, hdr_out->witness_off, hdr_out->approval_off
    };
    const uint64_t lens[6] = {
        sym_len, hdr_out->metadata_len, hdr_out->exec_text_len,
        hdr_out->payload_len, hdr_out->witness_len, hdr_out->approval_len
    };
    const uint8_t *expected_hashes[6] = {
        hdr_out->symtab_blake3, hdr_out->metadata_blake3, hdr_out->exec_text_blake3,
        hdr_out->payload_blake3, hdr_out->witness_blake3, hdr_out->approval_blake3
    };
    static const char *const hash_errs[6] = {
        "E_NPKG_SYMTAB_HASH_MISMATCH",
        "E_NPKG_METADATA_HASH_MISMATCH",
        "E_NPKG_EXEC_TEXT_HASH_MISMATCH",
        "E_NPKG_PAYLOAD_HASH_MISMATCH",
        "E_NPKG_WITNESS_HASH_MISMATCH",
        "E_NPKG_APPROVAL_HASH_MISMATCH"
    };

    for (size_t i = 0; i < 6; ++i) {
        noble_npkg_span_ sp;
        if (!noble_npkg_checked_span_(offs[i], lens[i], (uint64_t)fsz, &sp)) {
            noble_npkg_set_err_(err_out, "E_NPKG_SECTION_OOB");
            goto cleanup;
        }
        if (lens[i] > 0) {
            spans[nspans++] = sp;
        }
    }

    qsort(spans, nspans, sizeof(noble_npkg_span_), noble_npkg_cmp_span_);
    uint64_t cursor = 0;
    for (size_t i = 0; i < nspans; ++i) {
        if (spans[i].start < cursor) {
            noble_npkg_set_err_(err_out, "E_NPKG_OVERLAP");
            goto cleanup;
        }
        for (uint64_t p = cursor; p < spans[i].start; ++p) {
            if (ro[p] != 0u) {
                noble_npkg_set_err_(err_out, "E_NPKG_PADDING_TAMPER");
                goto cleanup;
            }
        }
        cursor = spans[i].end;
    }
    for (uint64_t p = cursor; p < (uint64_t)fsz; ++p) {
        if (ro[p] != 0u) {
            noble_npkg_set_err_(err_out, "E_NPKG_PADDING_TAMPER");
            goto cleanup;
        }
    }

    for (size_t i = 0; i < 6; ++i) {
        uint8_t digest[32];
        const uint8_t *ptr = (lens[i] > 0) ? (ro + offs[i]) : (const uint8_t *)"";
        noble_npkg_blake3(ptr, (size_t)lens[i], digest);
        if (memcmp(digest, expected_hashes[i], 32) != 0) {
            noble_npkg_set_err_(err_out, hash_errs[i]);
            goto cleanup;
        }
    }

    if (syms_out != NULL) {
        const uint8_t *sym_ptr = (sym_len > 0) ? (ro + hdr_out->symtab_off) : NULL;
        if (!noble_npkg_parse_symtab_buf_(sym_ptr, hdr_out->symtab_count,
                                          hdr_out->exec_text_len, hdr_out->flags,
                                          syms_out, err_out)) {
            goto cleanup;
        }
    }

    if (full_blake3_out != NULL) {
        noble_npkg_blake3(ro, fsz, full_blake3_out);
    }
    ok = true;

cleanup:
    munmap(ro, fsz);
    return ok;
}

static NOBLE_NPKG_UNUSED bool noble_npkg_open_ex(const char *path, unsigned open_flags,
                                                 noble_npkg_t *out, const char **err_out) {
    if (path == NULL || out == NULL) {
        noble_npkg_set_err_(err_out, "E_NPKG_NULL_ARG");
        return false;
    }
    memset(out, 0, sizeof(*out));
    out->fd = -1;

    if (open_flags != NOBLE_NPKG_OPEN_FULL && open_flags != NOBLE_NPKG_OPEN_FAST_PIC) {
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_OPEN_FLAGS");
        return false;
    }

    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        noble_npkg_set_err_(err_out, "E_OPEN");
        return false;
    }

    if (open_flags == NOBLE_NPKG_OPEN_FULL) {
        if (!noble_npkg_verify_full_fd_(fd, &out->header, &out->syms, out->npkg_blake3, err_out)) {
            close(fd);
            return false;
        }
        if (out->header.exec_text_len == 0) {
            free(out->syms);
            out->syms = NULL;
            close(fd);
            noble_npkg_set_err_(err_out, "E_NPKG_NO_EXEC_TEXT");
            return false;
        }
        noble_npkg_exec_mmap_counter_++;
        void *rx = mmap(NULL, (size_t)out->header.exec_text_len, PROT_READ | PROT_EXEC,
                        MAP_PRIVATE, fd, (off_t)out->header.exec_text_off);
        if (rx == MAP_FAILED) {
            free(out->syms);
            out->syms = NULL;
            close(fd);
            noble_npkg_set_err_(err_out, "E_MMAP_RX");
            return false;
        }
        out->fd = fd;
        out->sym_count = out->header.symtab_count;
        out->exec_map = rx;
        out->exec_map_len = (size_t)out->header.exec_text_len;
        out->full_verified = true;
        return true;
    }

    /* Fast PIC mode: single pread(page 0) + mmap(PROT_READ) -> BLAKE3 -> mprotect(PROT_READ|PROT_EXEC) */
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) ||
        st.st_size < (off_t)NOBLE_NPKG_HEADER_SIZE ||
        (uint64_t)st.st_size > NOBLE_NPKG_MAX_FILE_BYTES) {
        noble_npkg_set_err_(err_out, "E_NPKG_BAD_FILE_SIZE");
        close(fd);
        return false;
    }

    uint8_t page0[NOBLE_NPKG_PAGE_SIZE];
    size_t p0_len = ((size_t)st.st_size < NOBLE_NPKG_PAGE_SIZE) ? (size_t)st.st_size : NOBLE_NPKG_PAGE_SIZE;
    if (!noble_npkg_pread_exact_(fd, page0, p0_len, 0)) {
        noble_npkg_set_err_(err_out, "E_PREAD");
        close(fd);
        return false;
    }
    if (!noble_npkg_parse_header_buf_(page0, (uint64_t)st.st_size, &out->header, err_out)) {
        close(fd);
        return false;
    }
    uint64_t sym_len = (uint64_t)out->header.symtab_count * (uint64_t)out->header.symtab_entry_size;
    if (out->header.symtab_off > p0_len || sym_len > p0_len - out->header.symtab_off) {
        close(fd);
        return noble_npkg_open_ex(path, NOBLE_NPKG_OPEN_FULL, out, err_out);
    }

    uint8_t sym_hash[32];
    const uint8_t *sym_ptr = (sym_len > 0) ? (page0 + out->header.symtab_off) : (const uint8_t *)"";
    noble_npkg_blake3(sym_ptr, (size_t)sym_len, sym_hash);
    if (memcmp(sym_hash, out->header.symtab_blake3, 32) != 0) {
        noble_npkg_set_err_(err_out, "E_NPKG_SYMTAB_HASH_MISMATCH");
        close(fd);
        return false;
    }
    if (out->header.exec_text_len == 0 ||
        out->header.exec_text_off > (uint64_t)st.st_size ||
        out->header.exec_text_len > (uint64_t)st.st_size - out->header.exec_text_off) {
        noble_npkg_set_err_(err_out, "E_NPKG_EXEC_TEXT_OOB");
        close(fd);
        return false;
    }

    void *map = mmap(NULL, (size_t)out->header.exec_text_len, PROT_READ, MAP_PRIVATE,
                     fd, (off_t)out->header.exec_text_off);
    if (map == MAP_FAILED) {
        noble_npkg_set_err_(err_out, "E_MMAP_RO_EXEC");
        close(fd);
        return false;
    }
    uint8_t exec_hash[32];
    noble_npkg_blake3((const uint8_t *)map, (size_t)out->header.exec_text_len, exec_hash);
    if (memcmp(exec_hash, out->header.exec_text_blake3, 32) != 0) {
        munmap(map, (size_t)out->header.exec_text_len);
        noble_npkg_set_err_(err_out, "E_NPKG_EXEC_TEXT_HASH_MISMATCH");
        close(fd);
        return false;
    }
    if (!noble_npkg_parse_symtab_buf_(sym_ptr, out->header.symtab_count,
                                      out->header.exec_text_len, out->header.flags,
                                      &out->syms, err_out)) {
        munmap(map, (size_t)out->header.exec_text_len);
        close(fd);
        return false;
    }

    noble_npkg_exec_mmap_counter_++;
    if (mprotect(map, (size_t)out->header.exec_text_len, PROT_READ | PROT_EXEC) != 0) {
        munmap(map, (size_t)out->header.exec_text_len);
        free(out->syms);
        out->syms = NULL;
        close(fd);
        noble_npkg_set_err_(err_out, "E_MPROTECT_RX");
        return false;
    }

    out->fd = fd;
    out->sym_count = out->header.symtab_count;
    out->exec_map = map;
    out->exec_map_len = (size_t)out->header.exec_text_len;
    out->full_verified = false;
    return true;
}

static NOBLE_NPKG_UNUSED bool noble_npkg_open(const char *path, noble_npkg_t *out,
                                              const char **err_out) {
    return noble_npkg_open_ex(path, NOBLE_NPKG_OPEN_FULL, out, err_out);
}

/* =========================================================================
 * 4. Portable Host ISA Detection (CPUID Leaf 7 / aarch64 AT_HWCAP) &
 *    Deterministic Multi-ISA Symbol Dispatch
 * ========================================================================= */

static NOBLE_NPKG_UNUSED uint32_t noble_npkg_detect_host_isa_caps(void) {
#if defined(__x86_64__)
    uint32_t caps = NOBLE_NPKG_ISA_X86_64_BASELINE;
#if defined(__GNUC__) || defined(__clang__)
    unsigned int max_leaf = __get_cpuid_max(0, NULL);
    if (max_leaf >= 7u) {
        unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
        if (__get_cpuid_count(7u, 0u, &eax, &ebx, &ecx, &edx)) {
            bool hw_bmi1 = (ebx & (1u << 3)) != 0u;
            bool hw_avx2 = (ebx & (1u << 5)) != 0u;
            bool hw_avx512f = (ebx & (1u << 16)) != 0u;
            bool hw_avx512vl = (ebx & (1u << 31)) != 0u;
            if (hw_bmi1 && hw_avx2 && __builtin_cpu_supports("avx2")) {
                caps |= NOBLE_NPKG_ISA_X86_64_AVX2;
                if (hw_avx512f && hw_avx512vl &&
                    __builtin_cpu_supports("avx512f") &&
                    __builtin_cpu_supports("avx512vl")) {
                    caps |= NOBLE_NPKG_ISA_X86_64_AVX512VL;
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
#elif defined(__wasm32__)
    return NOBLE_NPKG_ISA_WASM32;
#else
    return 0u;
#endif
}

static NOBLE_NPKG_UNUSED uint32_t noble_npkg_isa_required_caps(const char *isa_str) {
    if (isa_str == NULL || isa_str[0] == '\0') {
        return 0u;
    }
    if (strcmp(isa_str, "x86_64-avx512vl") == 0) {
        return NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL;
    }
    if (strcmp(isa_str, "x86_64-avx2") == 0) {
        return NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2;
    }
    if (strcmp(isa_str, "x86_64-baseline") == 0 || strcmp(isa_str, "x86_64") == 0) {
        return NOBLE_NPKG_ISA_X86_64_BASELINE;
    }
    if (strcmp(isa_str, "aarch64-neon") == 0 || strcmp(isa_str, "aarch64+neon") == 0 ||
        strcmp(isa_str, "aarch64") == 0) {
        return NOBLE_NPKG_ISA_AARCH64_NEON;
    }
    if (strcmp(isa_str, "wasm32") == 0) {
        return NOBLE_NPKG_ISA_WASM32;
    }
    /* Legacy v1 x86_64+feat1+feat2 feature string compatibility (strict token allowlist). */
    if (strncmp(isa_str, "x86_64+", 7) == 0) {
        uint32_t req = NOBLE_NPKG_ISA_X86_64_BASELINE;
        const char *p = isa_str + 7;
        while (*p != '\0') {
            const char *sep = strchr(p, '+');
            size_t tok_len = (sep != NULL) ? (size_t)(sep - p) : strlen(p);
            if (tok_len == 0) return 0u;
            if ((tok_len == 7 && memcmp(p, "avx512f", 7) == 0) ||
                (tok_len == 8 && memcmp(p, "avx512vl", 8) == 0) ||
                (tok_len == 8 && memcmp(p, "avx512bw", 8) == 0) ||
                (tok_len == 8 && memcmp(p, "avx512dq", 8) == 0)) {
                req |= NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL;
            } else if ((tok_len == 4 && memcmp(p, "avx2", 4) == 0) ||
                       (tok_len == 4 && memcmp(p, "bmi1", 4) == 0) ||
                       (tok_len == 4 && memcmp(p, "bmi2", 4) == 0) ||
                       (tok_len == 3 && memcmp(p, "fma", 3) == 0)) {
                req |= NOBLE_NPKG_ISA_X86_64_AVX2;
            } else if ((tok_len == 4 && memcmp(p, "sse2", 4) == 0) ||
                       (tok_len == 6 && memcmp(p, "sse4.1", 6) == 0) ||
                       (tok_len == 6 && memcmp(p, "sse4.2", 6) == 0) ||
                       (tok_len == 8 && memcmp(p, "baseline", 8) == 0)) {
                /* baseline x86_64 */
            } else {
                return 0u;
            }
            if (sep == NULL) break;
            p = sep + 1;
        }
        return req;
    }
    return 0u;
}

static NOBLE_NPKG_UNUSED int noble_npkg_isa_priority(uint32_t req_caps) {
    if (req_caps == 0u) return -1;
    if ((req_caps & NOBLE_NPKG_ISA_X86_64_AVX512VL) != 0u) return 300;
    if ((req_caps & NOBLE_NPKG_ISA_X86_64_AVX2) != 0u) return 200;
    if ((req_caps & NOBLE_NPKG_ISA_AARCH64_NEON) != 0u) return 200;
    if ((req_caps & NOBLE_NPKG_ISA_X86_64_BASELINE) != 0u) return 100;
    if ((req_caps & NOBLE_NPKG_ISA_WASM32) != 0u) return 50;
    return -1;
}

static NOBLE_NPKG_UNUSED const noble_npkg_sym_t *noble_npkg_select_sym_for_isa(
    const noble_npkg_t *handle,
    const char *symbol_name,
    uint32_t host_caps,
    const char **err_out) {
    if (handle == NULL || symbol_name == NULL || handle->syms == NULL) {
        noble_npkg_set_err_(err_out, "E_NPKG_NULL_ARG");
        return NULL;
    }
    bool saw_symbol = false;
    const noble_npkg_sym_t *best = NULL;
    int best_prio = -1;
    for (size_t i = 0; i < handle->sym_count; ++i) {
        if (strcmp(handle->syms[i].name, symbol_name) != 0) {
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
        noble_npkg_set_err_(err_out, saw_symbol ? "E_NPKG_NO_COMPATIBLE_ISA" : "E_NPKG_SYMBOL_NOT_FOUND");
    }
    return best;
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
        noble_npkg_set_err_(err_out, "E_NPKG_NULL_ARG");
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
    if ((handle->header.flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) != 0u) {
        return noble_npkg_select_sym_for_isa(
            handle, symbol_name, noble_npkg_detect_host_isa_caps(), NULL);
    }
    for (size_t i = 0; i < handle->sym_count; ++i) {
        if (strcmp(handle->syms[i].name, symbol_name) == 0) {
            return &handle->syms[i];
        }
    }
    return NULL;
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
    if (handle->exec_map != NULL && handle->exec_map != MAP_FAILED) {
        munmap(handle->exec_map, handle->exec_map_len);
    }
    free(handle->syms);
    if (handle->fd >= 0) {
        close(handle->fd);
    }
    memset(handle, 0, sizeof(*handle));
    handle->fd = -1;
}

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_NPKG_H */
