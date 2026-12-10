/*
 * noble_exec_bench.c — Zero-Copy .npkg C99 Loader, Pure C99 + Runtime AVX-512 BLAKE3,
 * Fail-Closed Tamper Suite, and Pinned AMD Zen 5 Benchmark vs Stock ELF64 / dlopen.
 *
 * Strictly outside Noble's TCB.
 * Build:
 *   clang -O2 -Wall -Wextra -Werror noble_exec_bench.c -ldl -o noble_exec_bench
 */

#define _GNU_SOURCE

#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#if defined(__x86_64__)
#include <immintrin.h>
#endif

/* =========================================================================
 * 1. Spec-Exact Pure C99 BLAKE3 + Runtime-Dispatched 16-Way AVX-512 Chunks
 * ========================================================================= */

#define B3_OUT_LEN       32u
#define B3_BLOCK_LEN     64u
#define B3_CHUNK_LEN     1024u
#define B3_CHUNK_START   (1u << 0)
#define B3_CHUNK_END     (1u << 1)
#define B3_PARENT        (1u << 2)
#define B3_ROOT          (1u << 3)

static const uint32_t B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u,
};

static const uint8_t B3_MSG_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

static inline uint32_t b3_rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static inline uint32_t load_u32_le(const uint8_t *p) {
    return (uint32_t)p[0]
         | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16)
         | ((uint32_t)p[3] << 24);
}

static inline uint64_t load_u64_le(const uint8_t *p) {
    return (uint64_t)load_u32_le(p) | ((uint64_t)load_u32_le(p + 4) << 32);
}

static inline void store_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline void b3_g(uint32_t s[16], size_t a, size_t b, size_t c, size_t d,
                        uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = b3_rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];
    s[b] = b3_rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my;
    s[d] = b3_rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];
    s[b] = b3_rotr32(s[b] ^ s[c], 7);
}

static void b3_round(uint32_t s[16], const uint32_t m[16]) {
    b3_g(s, 0, 4, 8,  12, m[0],  m[1]);
    b3_g(s, 1, 5, 9,  13, m[2],  m[3]);
    b3_g(s, 2, 6, 10, 14, m[4],  m[5]);
    b3_g(s, 3, 7, 11, 15, m[6],  m[7]);
    b3_g(s, 0, 5, 10, 15, m[8],  m[9]);
    b3_g(s, 1, 6, 11, 12, m[10], m[11]);
    b3_g(s, 2, 7, 8,  13, m[12], m[13]);
    b3_g(s, 3, 4, 9,  14, m[14], m[15]);
}

static void b3_permute(uint32_t m[16]) {
    uint32_t tmp[16];
    for (size_t i = 0; i < 16; ++i) {
        tmp[i] = m[B3_MSG_PERM[i]];
    }
    memcpy(m, tmp, sizeof(tmp));
}

static void b3_compress(const uint32_t cv[8], const uint8_t block[64],
                        uint32_t block_len, uint64_t counter, uint32_t flags,
                        uint32_t out[16]) {
    uint32_t m[16];
    for (size_t i = 0; i < 16; ++i) {
        m[i] = load_u32_le(block + i * 4);
    }
    uint32_t s[16] = {
        cv[0], cv[1], cv[2], cv[3],
        cv[4], cv[5], cv[6], cv[7],
        B3_IV[0], B3_IV[1], B3_IV[2], B3_IV[3],
        (uint32_t)(counter & 0xFFFFFFFFu),
        (uint32_t)(counter >> 32),
        block_len,
        flags,
    };
    for (int r = 0; r < 7; ++r) {
        b3_round(s, m);
        if (r < 6) {
            b3_permute(m);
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
} B3Output;

static void b3_output_cv(const B3Output *o, uint32_t out_cv[8]) {
    uint32_t words[16];
    b3_compress(o->input_cv, o->block, o->block_len, o->counter, o->flags, words);
    memcpy(out_cv, words, 8 * sizeof(uint32_t));
}

static void b3_output_root(const B3Output *o, uint8_t out[32]) {
    uint32_t words[16];
    b3_compress(o->input_cv, o->block, o->block_len, 0, o->flags | B3_ROOT, words);
    for (size_t i = 0; i < 8; ++i) {
        store_u32_le(out + i * 4, words[i]);
    }
}

static B3Output b3_parent_output(const uint32_t left_cv[8], const uint32_t right_cv[8]) {
    B3Output o;
    memcpy(o.input_cv, B3_IV, sizeof(B3_IV));
    for (size_t i = 0; i < 8; ++i) {
        store_u32_le(o.block + i * 4, left_cv[i]);
        store_u32_le(o.block + 32 + i * 4, right_cv[i]);
    }
    o.block_len = B3_BLOCK_LEN;
    o.counter = 0;
    o.flags = B3_PARENT;
    return o;
}

static B3Output b3_chunk_output(const uint8_t *chunk, size_t len, uint64_t chunk_counter) {
    uint32_t cv[8];
    memcpy(cv, B3_IV, sizeof(B3_IV));
    size_t pos = 0;
    uint8_t blocks_compressed = 0;
    while (len - pos > B3_BLOCK_LEN) {
        uint32_t flags = (blocks_compressed == 0) ? B3_CHUNK_START : 0u;
        uint32_t words[16];
        b3_compress(cv, chunk + pos, B3_BLOCK_LEN, chunk_counter, flags, words);
        memcpy(cv, words, 8 * sizeof(uint32_t));
        pos += B3_BLOCK_LEN;
        blocks_compressed++;
    }
    B3Output o;
    memcpy(o.input_cv, cv, sizeof(cv));
    memset(o.block, 0, B3_BLOCK_LEN);
    size_t rem = len - pos;
    if (rem > 0) {
        memcpy(o.block, chunk + pos, rem);
    }
    o.block_len = (uint32_t)rem;
    o.counter = chunk_counter;
    o.flags = B3_CHUNK_END | ((blocks_compressed == 0) ? B3_CHUNK_START : 0u);
    return o;
}

static void blake3_hash_scalar(const uint8_t *data, size_t len, uint8_t out[32]) {
    if (len <= B3_CHUNK_LEN) {
        B3Output o = b3_chunk_output(data, len, 0);
        b3_output_root(&o, out);
        return;
    }

    uint32_t cv_stack[54][8];
    size_t stack_len = 0;
    uint64_t chunk_counter = 0;
    size_t pos = 0;

    while (len - pos > B3_CHUNK_LEN) {
        B3Output co = b3_chunk_output(data + pos, B3_CHUNK_LEN, chunk_counter);
        uint32_t new_cv[8];
        b3_output_cv(&co, new_cv);
        chunk_counter++;
        uint64_t total_chunks = chunk_counter;
        while ((total_chunks & 1ULL) == 0ULL) {
            B3Output po = b3_parent_output(cv_stack[stack_len - 1], new_cv);
            stack_len--;
            b3_output_cv(&po, new_cv);
            total_chunks >>= 1;
        }
        memcpy(cv_stack[stack_len], new_cv, 8 * sizeof(uint32_t));
        stack_len++;
        pos += B3_CHUNK_LEN;
    }

    B3Output o = b3_chunk_output(data + pos, len - pos, chunk_counter);
    while (stack_len > 0) {
        uint32_t right_cv[8];
        b3_output_cv(&o, right_cv);
        o = b3_parent_output(cv_stack[stack_len - 1], right_cv);
        stack_len--;
    }
    b3_output_root(&o, out);
}

#if defined(__x86_64__)
__attribute__((target("avx512f")))
static inline void b3_g_512(__m512i s[16], size_t a, size_t b, size_t c, size_t d,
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
static void b3_round_512(__m512i s[16], const __m512i m[16]) {
    b3_g_512(s, 0, 4, 8,  12, m[0],  m[1]);
    b3_g_512(s, 1, 5, 9,  13, m[2],  m[3]);
    b3_g_512(s, 2, 6, 10, 14, m[4],  m[5]);
    b3_g_512(s, 3, 7, 11, 15, m[6],  m[7]);
    b3_g_512(s, 0, 5, 10, 15, m[8],  m[9]);
    b3_g_512(s, 1, 6, 11, 12, m[10], m[11]);
    b3_g_512(s, 2, 7, 8,  13, m[12], m[13]);
    b3_g_512(s, 3, 4, 9,  14, m[14], m[15]);
}

/* Compress `n_chunks` (1..16) contiguous full 1024-byte chunks in parallel on AVX-512. */
__attribute__((target("avx512f")))
static void b3_hash_many_chunks_avx512(const uint8_t *base, size_t n_chunks,
                                       uint64_t start_counter, uint32_t out_cvs[16][8]) {
    __m512i cv[8];
    for (size_t i = 0; i < 8; ++i) {
        cv[i] = _mm512_set1_epi32((int)B3_IV[i]);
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
    __m512i v_blen   = _mm512_set1_epi32((int)B3_BLOCK_LEN);
    __m512i v_iv0    = _mm512_set1_epi32((int)B3_IV[0]);
    __m512i v_iv1    = _mm512_set1_epi32((int)B3_IV[1]);
    __m512i v_iv2    = _mm512_set1_epi32((int)B3_IV[2]);
    __m512i v_iv3    = _mm512_set1_epi32((int)B3_IV[3]);

    for (size_t blk = 0; blk < 16; ++blk) {
        uint32_t m_lanes[16][16];
        memset(m_lanes, 0, sizeof(m_lanes));
        for (size_t k = 0; k < n_chunks; ++k) {
            const uint8_t *p = base + k * B3_CHUNK_LEN + blk * B3_BLOCK_LEN;
            for (size_t w = 0; w < 16; ++w) {
                m_lanes[w][k] = load_u32_le(p + w * 4);
            }
        }
        __m512i m[16];
        for (size_t w = 0; w < 16; ++w) {
            m[w] = _mm512_loadu_si512((const void *)m_lanes[w]);
        }

        uint32_t bflags = 0u;
        if (blk == 0)  bflags |= B3_CHUNK_START;
        if (blk == 15) bflags |= B3_CHUNK_END;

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
            b3_round_512(s, mr);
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

static bool g_use_avx512 = false;

static void blake3_hash_avx512(const uint8_t *data, size_t len, uint8_t out[32]) {
    if (len <= B3_CHUNK_LEN) {
        B3Output o = b3_chunk_output(data, len, 0);
        b3_output_root(&o, out);
        return;
    }

    uint32_t cv_stack[54][8];
    size_t stack_len = 0;
    uint64_t chunk_counter = 0;
    size_t pos = 0;

    while (len - pos > B3_CHUNK_LEN) {
        size_t full_chunks_rem = (len - pos - 1) / B3_CHUNK_LEN;
        if (full_chunks_rem >= 2) {
            size_t batch = (full_chunks_rem > 16) ? 16 : full_chunks_rem;
            uint32_t batch_cvs[16][8];
            b3_hash_many_chunks_avx512(data + pos, batch, chunk_counter, batch_cvs);
            for (size_t k = 0; k < batch; ++k) {
                uint32_t new_cv[8];
                memcpy(new_cv, batch_cvs[k], sizeof(new_cv));
                chunk_counter++;
                uint64_t total_chunks = chunk_counter;
                while ((total_chunks & 1ULL) == 0ULL) {
                    B3Output po = b3_parent_output(cv_stack[stack_len - 1], new_cv);
                    stack_len--;
                    b3_output_cv(&po, new_cv);
                    total_chunks >>= 1;
                }
                memcpy(cv_stack[stack_len], new_cv, sizeof(new_cv));
                stack_len++;
            }
            pos += batch * B3_CHUNK_LEN;
        } else {
            B3Output co = b3_chunk_output(data + pos, B3_CHUNK_LEN, chunk_counter);
            uint32_t new_cv[8];
            b3_output_cv(&co, new_cv);
            chunk_counter++;
            uint64_t total_chunks = chunk_counter;
            while ((total_chunks & 1ULL) == 0ULL) {
                B3Output po = b3_parent_output(cv_stack[stack_len - 1], new_cv);
                stack_len--;
                b3_output_cv(&po, new_cv);
                total_chunks >>= 1;
            }
            memcpy(cv_stack[stack_len], new_cv, sizeof(new_cv));
            stack_len++;
            pos += B3_CHUNK_LEN;
        }
    }

    B3Output o = b3_chunk_output(data + pos, len - pos, chunk_counter);
    while (stack_len > 0) {
        uint32_t right_cv[8];
        b3_output_cv(&o, right_cv);
        o = b3_parent_output(cv_stack[stack_len - 1], right_cv);
        stack_len--;
    }
    b3_output_root(&o, out);
}
#endif

static void blake3_hash(const uint8_t *data, size_t len, uint8_t out[32]) {
#if defined(__x86_64__)
    if (g_use_avx512 && len > B3_CHUNK_LEN) {
        blake3_hash_avx512(data, len, out);
        return;
    }
#endif
    blake3_hash_scalar(data, len, out);
}

static bool blake3_self_test(void) {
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
    blake3_hash_scalar((const uint8_t *)"", 0, got);
    if (memcmp(got, exp_empty, 32) != 0) return false;
    blake3_hash_scalar((const uint8_t *)"abc", 3, got);
    if (memcmp(got, exp_abc, 32) != 0) return false;

#if defined(__x86_64__)
    if (__builtin_cpu_supports("avx512f")) {
        g_use_avx512 = true;
        static const size_t lens[] = { 1025, 2048, 4096, 13864, 17960, 42536 };
        uint8_t *tmp = (uint8_t *)malloc(42536);
        if (!tmp) return false;
        for (size_t i = 0; i < 42536; ++i) tmp[i] = (uint8_t)((i * 37u + 11u) & 0xFFu);
        for (size_t k = 0; k < sizeof(lens) / sizeof(lens[0]); ++k) {
            uint8_t h_sc[32], h_v[32];
            blake3_hash_scalar(tmp, lens[k], h_sc);
            blake3_hash_avx512(tmp, lens[k], h_v);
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
 * 2. .npkg Format Definitions & Fail-Closed Zero-Copy Loader
 * ========================================================================= */

#define NPKG_HEADER_SIZE          512u
#define NPKG_HEADER_HASH_COVERED  480u
#define NPKG_PAGE_SIZE            4096u
#define NPKG_SYMTAB_ENTRY_SIZE    128u
#define NPKG_MAX_SYMBOLS          4096u
#define NPKG_FLAG_HAS_EXEC_TEXT   (1u << 0)
#define NPKG_FLAG_HAS_WITNESS     (1u << 1)
#define NPKG_FLAG_HAS_APPROVAL    (1u << 2)
#define NPKG_FLAG_ELF_EXEC        (1u << 3)
#define NPKG_FLAG_ELF_DYN         (1u << 4)
#define NPKG_KNOWN_FLAGS_MASK     0x1Fu

static const uint8_t NPKG_MAGIC[8] = { 'N', 'P', 'K', 'G', 1, 0, 0, 0 };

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
} NpkgHeader;

typedef struct {
    char     name[64];
    uint32_t offset;
    uint32_t size;
    uint32_t stack_bound;
    char     isa[48];
} NpkgSym;

typedef struct {
    int        fd;
    NpkgHeader hdr;
    NpkgSym   *syms;
    size_t     sym_count;
    void      *exec_map;
    size_t     exec_map_len;
} NpkgHandle;

static uint64_t g_mmap_prot_exec_calls = 0;
static uint64_t g_execveat_calls = 0;

static bool parse_header_buf(const uint8_t buf[NPKG_HEADER_SIZE], uint64_t file_size,
                             NpkgHeader *out, const char **err) {
    if (memcmp(buf, NPKG_MAGIC, 8) != 0) {
        *err = "E_NPKG_BAD_MAGIC";
        return false;
    }
    out->version = load_u32_le(buf + 8);
    out->flags = load_u32_le(buf + 12);
    if (out->version != 1u) {
        *err = "E_NPKG_BAD_VERSION";
        return false;
    }
    if ((out->flags & ~NPKG_KNOWN_FLAGS_MASK) != 0u) {
        *err = "E_NPKG_UNKNOWN_FLAGS";
        return false;
    }
    bool is_exec = (out->flags & NPKG_FLAG_ELF_EXEC) != 0u;
    bool is_dyn = (out->flags & NPKG_FLAG_ELF_DYN) != 0u;
    if (is_exec == is_dyn) {
        *err = "E_NPKG_FLAG_MISMATCH";
        return false;
    }

    memcpy(out->spec_id, buf + 16, 32);
    memcpy(out->contract_id, buf + 48, 32);
    memcpy(out->abi_id, buf + 80, 32);
    memcpy(out->artifact_blake3, buf + 112, 32);

    out->symtab_off = load_u64_le(buf + 144);
    out->symtab_count = load_u32_le(buf + 152);
    out->symtab_entry_size = load_u32_le(buf + 156);
    out->metadata_off = load_u64_le(buf + 160);
    out->metadata_len = load_u64_le(buf + 168);
    out->payload_off = load_u64_le(buf + 176);
    out->payload_len = load_u64_le(buf + 184);
    out->exec_text_off = load_u64_le(buf + 192);
    out->exec_text_len = load_u64_le(buf + 200);
    out->witness_off = load_u64_le(buf + 208);
    out->witness_len = load_u64_le(buf + 216);
    out->approval_off = load_u64_le(buf + 224);
    out->approval_len = load_u64_le(buf + 232);
    out->total_file_len = load_u64_le(buf + 240);
    out->reserved_zero = load_u64_le(buf + 248);

    memcpy(out->symtab_blake3, buf + 256, 32);
    memcpy(out->metadata_blake3, buf + 288, 32);
    memcpy(out->payload_blake3, buf + 320, 32);
    memcpy(out->exec_text_blake3, buf + 352, 32);
    memcpy(out->witness_blake3, buf + 384, 32);
    memcpy(out->approval_blake3, buf + 416, 32);
    memcpy(out->padding_zero, buf + 448, 32);
    memcpy(out->header_blake3, buf + 480, 32);

    if (out->reserved_zero != 0ULL) {
        *err = "E_NPKG_NONZERO_RESERVED";
        return false;
    }
    for (size_t i = 0; i < 32; ++i) {
        if (out->padding_zero[i] != 0u) {
            *err = "E_NPKG_NONZERO_RESERVED";
            return false;
        }
    }
    if (out->total_file_len != file_size) {
        *err = "E_NPKG_LENGTH_MISMATCH";
        return false;
    }

    uint8_t computed_hdr[32];
    blake3_hash(buf, NPKG_HEADER_HASH_COVERED, computed_hdr);
    if (memcmp(computed_hdr, out->header_blake3, 32) != 0) {
        *err = "E_NPKG_HEADER_HASH_MISMATCH";
        return false;
    }

    if (out->symtab_entry_size != NPKG_SYMTAB_ENTRY_SIZE || out->symtab_count > NPKG_MAX_SYMBOLS) {
        *err = "E_NPKG_BAD_SYMTAB";
        return false;
    }
    if (out->payload_len == 0 || (out->payload_off % NPKG_PAGE_SIZE) != 0) {
        *err = "E_NPKG_UNALIGNED_PAYLOAD";
        return false;
    }
    if (out->exec_text_len > 0 && (out->exec_text_off % NPKG_PAGE_SIZE) != 0) {
        *err = "E_NPKG_UNALIGNED_EXEC_TEXT";
        return false;
    }
    if (memcmp(out->artifact_blake3, out->payload_blake3, 32) != 0) {
        *err = "E_NPKG_ARTIFACT_HASH_MISMATCH";
        return false;
    }
    return true;
}

typedef struct {
    uint64_t start;
    uint64_t end;
} RegionSpan;

static int cmp_region(const void *a, const void *b) {
    const RegionSpan *ra = (const RegionSpan *)a;
    const RegionSpan *rb = (const RegionSpan *)b;
    if (ra->start < rb->start) return -1;
    if (ra->start > rb->start) return 1;
    if (ra->end < rb->end) return -1;
    if (ra->end > rb->end) return 1;
    return 0;
}

static bool checked_span(uint64_t off, uint64_t len, uint64_t total, RegionSpan *sp) {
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

static bool pread_exact(int fd, uint8_t *dst, size_t len, off_t off) {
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

static bool parse_symtab_buf(const uint8_t *buf, uint32_t count, uint64_t exec_text_len,
                             NpkgSym **out_syms, const char **err) {
    if (count == 0) {
        *out_syms = NULL;
        return true;
    }
    NpkgSym *syms = (NpkgSym *)calloc(count, sizeof(NpkgSym));
    if (!syms) {
        *err = "E_OOM";
        return false;
    }
    for (uint32_t i = 0; i < count; ++i) {
        const uint8_t *e = buf + (size_t)i * NPKG_SYMTAB_ENTRY_SIZE;
        if (e[63] != 0 || e[127] != 0) {
            free(syms);
            *err = "E_NPKG_BAD_SYMBOL";
            return false;
        }
        memcpy(syms[i].name, e, 64);
        syms[i].offset = load_u32_le(e + 64);
        syms[i].size = load_u32_le(e + 68);
        syms[i].stack_bound = load_u32_le(e + 72);
        uint32_t rsv = load_u32_le(e + 76);
        memcpy(syms[i].isa, e + 80, 48);
        if (rsv != 0 || syms[i].size == 0 ||
            (uint64_t)syms[i].offset + (uint64_t)syms[i].size > exec_text_len) {
            free(syms);
            *err = "E_NPKG_BAD_SYMBOL_BOUNDS";
            return false;
        }
    }
    *out_syms = syms;
    return true;
}

static bool npkg_verify_full_fd(int fd, NpkgHeader *hdr_out, NpkgSym **syms_out, const char **err) {
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < (off_t)NPKG_HEADER_SIZE) {
        *err = "E_NPKG_TOO_SHORT";
        return false;
    }
    size_t fsz = (size_t)st.st_size;
    uint8_t *ro = (uint8_t *)mmap(NULL, fsz, PROT_READ, MAP_PRIVATE, fd, 0);
    if (ro == MAP_FAILED) {
        *err = "E_MMAP_RO";
        return false;
    }

    bool ok = false;
    if (!parse_header_buf(ro, (uint64_t)fsz, hdr_out, err)) {
        goto cleanup;
    }

    uint64_t sym_len = (uint64_t)hdr_out->symtab_count * (uint64_t)hdr_out->symtab_entry_size;
    RegionSpan spans[7];
    size_t nspans = 0;
    spans[nspans++] = (RegionSpan){ 0, NPKG_HEADER_SIZE };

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
        RegionSpan sp;
        if (!checked_span(offs[i], lens[i], (uint64_t)fsz, &sp)) {
            *err = "E_NPKG_SECTION_OOB";
            goto cleanup;
        }
        if (lens[i] > 0) {
            spans[nspans++] = sp;
        }
    }

    qsort(spans, nspans, sizeof(RegionSpan), cmp_region);
    uint64_t cursor = 0;
    for (size_t i = 0; i < nspans; ++i) {
        if (spans[i].start < cursor) {
            *err = "E_NPKG_OVERLAP";
            goto cleanup;
        }
        for (uint64_t p = cursor; p < spans[i].start; ++p) {
            if (ro[p] != 0u) {
                *err = "E_NPKG_PADDING_TAMPER";
                goto cleanup;
            }
        }
        cursor = spans[i].end;
    }
    for (uint64_t p = cursor; p < (uint64_t)fsz; ++p) {
        if (ro[p] != 0u) {
            *err = "E_NPKG_PADDING_TAMPER";
            goto cleanup;
        }
    }

    for (size_t i = 0; i < 6; ++i) {
        uint8_t digest[32];
        const uint8_t *ptr = (lens[i] > 0) ? (ro + offs[i]) : (const uint8_t *)"";
        blake3_hash(ptr, (size_t)lens[i], digest);
        if (memcmp(digest, expected_hashes[i], 32) != 0) {
            *err = hash_errs[i];
            goto cleanup;
        }
    }

    if (syms_out != NULL) {
        const uint8_t *sym_ptr = (sym_len > 0) ? (ro + hdr_out->symtab_off) : NULL;
        if (!parse_symtab_buf(sym_ptr, hdr_out->symtab_count, hdr_out->exec_text_len, syms_out, err)) {
            goto cleanup;
        }
    }
    ok = true;

cleanup:
    munmap(ro, fsz);
    return ok;
}

/*
 * Zero-copy verified loader:
 * - Fast PIC-load verify: 1 pread for page 0 + single mmap(PROT_READ) of exec_text
 *   -> AVX-512 BLAKE3 check -> mprotect(PROT_READ|PROT_EXEC).
 * - On ANY tamper, munmaps and returns false BEFORE ever calling mprotect/mmap(..., PROT_EXEC).
 */
static bool npkg_open_and_mmap_exec(const char *path, bool full_container_verify,
                                    NpkgHandle *out, const char **err) {
    memset(out, 0, sizeof(*out));
    out->fd = -1;

    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        *err = "E_OPEN";
        return false;
    }

    if (full_container_verify) {
        if (!npkg_verify_full_fd(fd, &out->hdr, &out->syms, err)) {
            close(fd);
            return false;
        }
        if (out->hdr.exec_text_len == 0) {
            free(out->syms);
            out->syms = NULL;
            close(fd);
            *err = "E_NPKG_NO_EXEC_TEXT";
            return false;
        }
        g_mmap_prot_exec_calls++;
        void *rx = mmap(NULL, (size_t)out->hdr.exec_text_len, PROT_READ | PROT_EXEC,
                        MAP_PRIVATE, fd, (off_t)out->hdr.exec_text_off);
        if (rx == MAP_FAILED) {
            free(out->syms);
            out->syms = NULL;
            close(fd);
            *err = "E_MMAP_RX";
            return false;
        }
        out->fd = fd;
        out->sym_count = out->hdr.symtab_count;
        out->exec_map = rx;
        out->exec_map_len = (size_t)out->hdr.exec_text_len;
        return true;
    }

    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < (off_t)NPKG_HEADER_SIZE) {
        *err = "E_NPKG_TOO_SHORT";
        close(fd);
        return false;
    }
    uint8_t page0[NPKG_PAGE_SIZE];
    size_t p0_len = ((size_t)st.st_size < NPKG_PAGE_SIZE) ? (size_t)st.st_size : NPKG_PAGE_SIZE;
    if (!pread_exact(fd, page0, p0_len, 0)) {
        *err = "E_PREAD";
        close(fd);
        return false;
    }
    if (!parse_header_buf(page0, (uint64_t)st.st_size, &out->hdr, err)) {
        close(fd);
        return false;
    }
    uint64_t sym_len = (uint64_t)out->hdr.symtab_count * (uint64_t)out->hdr.symtab_entry_size;
    if (out->hdr.symtab_off + sym_len > p0_len) {
        close(fd);
        return npkg_open_and_mmap_exec(path, true, out, err);
    }

    uint8_t sym_hash[32];
    blake3_hash(page0 + out->hdr.symtab_off, (size_t)sym_len, sym_hash);
    if (memcmp(sym_hash, out->hdr.symtab_blake3, 32) != 0) {
        *err = "E_NPKG_SYMTAB_HASH_MISMATCH";
        close(fd);
        return false;
    }
    if (out->hdr.exec_text_len == 0 ||
        out->hdr.exec_text_off + out->hdr.exec_text_len > (uint64_t)st.st_size) {
        *err = "E_NPKG_EXEC_TEXT_OOB";
        close(fd);
        return false;
    }

    /* Single zero-copy mmap: PROT_READ first -> verify BLAKE3 -> upgrade to PROT_READ|PROT_EXEC */
    void *map = mmap(NULL, (size_t)out->hdr.exec_text_len, PROT_READ, MAP_PRIVATE,
                     fd, (off_t)out->hdr.exec_text_off);
    if (map == MAP_FAILED) {
        *err = "E_MMAP_RO_EXEC";
        close(fd);
        return false;
    }
    uint8_t exec_hash[32];
    blake3_hash((const uint8_t *)map, (size_t)out->hdr.exec_text_len, exec_hash);
    if (memcmp(exec_hash, out->hdr.exec_text_blake3, 32) != 0) {
        munmap(map, (size_t)out->hdr.exec_text_len);
        *err = "E_NPKG_EXEC_TEXT_HASH_MISMATCH";
        close(fd);
        return false;
    }
    if (!parse_symtab_buf(page0 + out->hdr.symtab_off, out->hdr.symtab_count,
                          out->hdr.exec_text_len, &out->syms, err)) {
        munmap(map, (size_t)out->hdr.exec_text_len);
        close(fd);
        return false;
    }

    g_mmap_prot_exec_calls++;
    if (mprotect(map, (size_t)out->hdr.exec_text_len, PROT_READ | PROT_EXEC) != 0) {
        munmap(map, (size_t)out->hdr.exec_text_len);
        free(out->syms);
        out->syms = NULL;
        close(fd);
        *err = "E_MPROTECT_RX";
        return false;
    }

    out->fd = fd;
    out->sym_count = out->hdr.symtab_count;
    out->exec_map = map;
    out->exec_map_len = (size_t)out->hdr.exec_text_len;
    return true;
}

static void npkg_close(NpkgHandle *h) {
    if (h->exec_map != NULL && h->exec_map != MAP_FAILED) {
        munmap(h->exec_map, h->exec_map_len);
    }
    free(h->syms);
    if (h->fd >= 0) {
        close(h->fd);
    }
    memset(h, 0, sizeof(*h));
    h->fd = -1;
}

static void *npkg_sym_ptr(const NpkgHandle *h, const char *name) {
    for (size_t i = 0; i < h->sym_count; ++i) {
        if (strcmp(h->syms[i].name, name) == 0) {
            return (uint8_t *)h->exec_map + h->syms[i].offset;
        }
    }
    return NULL;
}

/* =========================================================================
 * 3. noble-exec Subprocess Runners (stock execve vs memfd + execveat)
 * ========================================================================= */

static bool run_stock_execve(const char *elf_path) {
    pid_t pid = fork();
    if (pid < 0) return false;
    if (pid == 0) {
        char *const argv[] = { (char *)elf_path, NULL };
        char *const envp[] = { NULL };
        execve(elf_path, argv, envp);
        _exit(127);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) return false;
    return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

static bool write_all_fd(int fd, const uint8_t *buf, size_t len) {
    size_t done = 0;
    while (done < len) {
        ssize_t n = write(fd, buf + done, len - done);
        if (n <= 0) {
            if (n < 0 && errno == EINTR) continue;
            return false;
        }
        done += (size_t)n;
    }
    return true;
}

static bool run_noble_exec_memfd(const char *npkg_path, const char **err) {
    int fd = open(npkg_path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        *err = "E_OPEN";
        return false;
    }
    NpkgHeader hdr;
    if (!npkg_verify_full_fd(fd, &hdr, NULL, err)) {
        close(fd);
        return false;
    }
    uint8_t *pay = (uint8_t *)malloc((size_t)hdr.payload_len);
    if (!pay) {
        close(fd);
        *err = "E_OOM";
        return false;
    }
    if (!pread_exact(fd, pay, (size_t)hdr.payload_len, (off_t)hdr.payload_off)) {
        free(pay);
        close(fd);
        *err = "E_PREAD_PAYLOAD";
        return false;
    }
    close(fd);

    int mfd = memfd_create("noble_exec", MFD_CLOEXEC);
    if (mfd < 0) {
        free(pay);
        *err = "E_MEMFD";
        return false;
    }
    bool w_ok = write_all_fd(mfd, pay, (size_t)hdr.payload_len);
    free(pay);
    if (!w_ok) {
        close(mfd);
        *err = "E_MEMFD_WRITE";
        return false;
    }

    g_execveat_calls++;
    pid_t pid = fork();
    if (pid < 0) {
        close(mfd);
        *err = "E_FORK";
        return false;
    }
    if (pid == 0) {
        char *const argv[] = { "noble-exec", NULL };
        char *const envp[] = { NULL };
        syscall(SYS_execveat, mfd, "", argv, envp, AT_EMPTY_PATH);
        _exit(127);
    }
    int status = 0;
    bool ok = (waitpid(pid, &status, 0) >= 0) && WIFEXITED(status) && WEXITSTATUS(status) == 0;
    close(mfd);
    if (!ok) *err = "E_CHILD_EXIT";
    return ok;
}

static bool run_execveat_cached_memfd(int mfd) {
    g_execveat_calls++;
    pid_t pid = fork();
    if (pid < 0) return false;
    if (pid == 0) {
        char *const argv[] = { "noble-exec", NULL };
        char *const envp[] = { NULL };
        syscall(SYS_execveat, mfd, "", argv, envp, AT_EMPTY_PATH);
        _exit(127);
    }
    int status = 0;
    return (waitpid(pid, &status, 0) >= 0) && WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

/* =========================================================================
 * 4. Timing & Statistics Helpers (CLOCK_MONOTONIC_RAW)
 * ========================================================================= */

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

typedef struct {
    double min_val;
    double p50;
    double p95;
    double p99;
    double mean;
} Stats;

static Stats compute_stats(double *samples, size_t n) {
    qsort(samples, n, sizeof(double), cmp_double);
    double sum = 0.0;
    for (size_t i = 0; i < n; ++i) sum += samples[i];
    size_t idx50 = n / 2;
    size_t idx95 = (size_t)((double)(n - 1) * 0.95);
    size_t idx99 = (size_t)((double)(n - 1) * 0.99);
    Stats s;
    s.min_val = samples[0];
    s.p50 = samples[idx50];
    s.p95 = samples[idx95];
    s.p99 = samples[idx99];
    s.mean = sum / (double)n;
    return s;
}

/* =========================================================================
 * 5. RFC 8439 ChaCha20 & FIPS 202 SHA3-512 Test Vectors + Equivalence
 * ========================================================================= */

typedef int64_t (*noble_kernel_fn)(uint8_t *, uint8_t *, int64_t, int64_t);
typedef uint64_t (*tiny_compute_fn)(uint64_t, uint64_t);

static void init_chacha20_rfc8439(uint8_t ctx[256], uint8_t io[2048]) {
    memset(ctx, 0, 256);
    memset(io, 0, 2048);
    for (uint8_t i = 0; i < 32; ++i) ctx[i] = i;
    static const uint8_t nonce[12] = {
        0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00
    };
    memcpy(ctx + 32, nonce, 12);
    store_u32_le(ctx + 44, 1u);
}

static const uint8_t RFC8439_CHACHA_HEAD16[16] = {
    0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15,
    0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4
};

static const uint8_t FIPS202_SHA3_512_ABC_HEAD16[16] = {
    0xb7, 0x51, 0x85, 0x0b, 0x1a, 0x57, 0x16, 0x8a,
    0x56, 0x93, 0xcd, 0x92, 0x4b, 0x6b, 0x09, 0x6e
};

static bool copy_and_flip_bit(const char *src_path, const char *dst_path, size_t offset) {
    int in_fd = open(src_path, O_RDONLY);
    if (in_fd < 0) return false;
    struct stat st;
    if (fstat(in_fd, &st) != 0 || offset >= (size_t)st.st_size) {
        close(in_fd);
        return false;
    }
    size_t len = (size_t)st.st_size;
    uint8_t *buf = (uint8_t *)malloc(len);
    if (!buf) {
        close(in_fd);
        return false;
    }
    bool r_ok = pread_exact(in_fd, buf, len, 0);
    close(in_fd);
    if (!r_ok) {
        free(buf);
        return false;
    }
    buf[offset] ^= 0x01u;
    int out_fd = open(dst_path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (out_fd < 0) {
        free(buf);
        return false;
    }
    bool w_ok = write_all_fd(out_fd, buf, len);
    close(out_fd);
    free(buf);
    return w_ok;
}

/* =========================================================================
 * 6. Main Benchmark Driver
 * ========================================================================= */

int main(int argc, char **argv) {
    const char *crypto_so = NULL;
    const char *crypto_npkg = NULL;
    const char *tiny_elf = NULL;
    const char *tiny_npkg = NULL;
    const char *tmp_dir = NULL;
    size_t samples = 50;
    size_t hot_iters = 100000;
    int pin_cpu = 2;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--crypto-so") == 0 && i + 1 < argc) {
            crypto_so = argv[++i];
        } else if (strcmp(argv[i], "--crypto-npkg") == 0 && i + 1 < argc) {
            crypto_npkg = argv[++i];
        } else if (strcmp(argv[i], "--tiny-elf") == 0 && i + 1 < argc) {
            tiny_elf = argv[++i];
        } else if (strcmp(argv[i], "--tiny-npkg") == 0 && i + 1 < argc) {
            tiny_npkg = argv[++i];
        } else if (strcmp(argv[i], "--tmp-dir") == 0 && i + 1 < argc) {
            tmp_dir = argv[++i];
        } else if (strcmp(argv[i], "--samples") == 0 && i + 1 < argc) {
            samples = (size_t)strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--hot-iters") == 0 && i + 1 < argc) {
            hot_iters = (size_t)strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--cpu") == 0 && i + 1 < argc) {
            pin_cpu = atoi(argv[++i]);
        } else {
            fprintf(stderr, "unknown or incomplete flag: %s\n", argv[i]);
            return 2;
        }
    }

    if (!crypto_so || !crypto_npkg || !tiny_elf || !tiny_npkg || !tmp_dir) {
        fprintf(stderr,
                "usage: noble_exec_bench --crypto-so <SO> --crypto-npkg <NPKG> "
                "--tiny-elf <ELF> --tiny-npkg <NPKG> --tmp-dir <DIR> "
                "[--samples N] [--hot-iters N] [--cpu N]\n");
        return 2;
    }

    if (samples < 10) samples = 10;

    if (!blake3_self_test()) {
        fprintf(stderr, "FATAL: BLAKE3 scalar+AVX-512 self-test failed\n");
        return 1;
    }

    cpu_set_t cpuset;
    CPU_ZERO(&cpuset);
    CPU_SET(pin_cpu, &cpuset);
    bool pinned = (sched_setaffinity(0, sizeof(cpuset), &cpuset) == 0);

    /* ---------------------------------------------------------------------
     * Phase A: Bit-for-bit equivalence verification BEFORE any timing
     * --------------------------------------------------------------------- */
    void *dl_h = dlopen(crypto_so, RTLD_NOW | RTLD_LOCAL);
    if (!dl_h) {
        fprintf(stderr, "FATAL: dlopen(%s): %s\n", crypto_so, dlerror());
        return 1;
    }
    void *dl_chacha_raw = dlsym(dl_h, "noble_chacha20_block");
    void *dl_keccak_raw = dlsym(dl_h, "noble_keccak_f1600");
    if (!dl_chacha_raw || !dl_keccak_raw) {
        fprintf(stderr, "FATAL: dlsym failed\n");
        return 1;
    }
    noble_kernel_fn dl_chacha = NULL;
    noble_kernel_fn dl_keccak = NULL;
    memcpy(&dl_chacha, &dl_chacha_raw, sizeof(dl_chacha));
    memcpy(&dl_keccak, &dl_keccak_raw, sizeof(dl_keccak));

    NpkgHandle npkg_h;
    const char *err = NULL;
    if (!npkg_open_and_mmap_exec(crypto_npkg, true, &npkg_h, &err)) {
        fprintf(stderr, "FATAL: npkg_open_and_mmap_exec(%s): %s\n", crypto_npkg, err);
        return 1;
    }
    void *np_chacha_raw = npkg_sym_ptr(&npkg_h, "noble_chacha20_block");
    void *np_keccak_raw = npkg_sym_ptr(&npkg_h, "noble_keccak_f1600");
    if (!np_chacha_raw || !np_keccak_raw) {
        fprintf(stderr, "FATAL: npkg_sym_ptr failed\n");
        return 1;
    }
    noble_kernel_fn np_chacha = NULL;
    noble_kernel_fn np_keccak = NULL;
    memcpy(&np_chacha, &np_chacha_raw, sizeof(np_chacha));
    memcpy(&np_keccak, &np_keccak_raw, sizeof(np_keccak));

    _Alignas(64) uint8_t ctx1[1024], io1[2048], ctx2[1024], io2[2048];
    init_chacha20_rfc8439(ctx1, io1);
    init_chacha20_rfc8439(ctx2, io2);
    int64_t r1 = dl_chacha(ctx1, io1, 1, 64);
    int64_t r2 = np_chacha(ctx2, io2, 1, 64);
    if (r1 != 64 || r2 != 64 || memcmp(io1, io2, 64) != 0 ||
        memcmp(io1, RFC8439_CHACHA_HEAD16, 16) != 0) {
        fprintf(stderr, "FATAL: ChaCha20 output mismatch between dlopen and .npkg mmap\n");
        return 1;
    }

    memset(ctx1, 0, sizeof(ctx1));
    memset(io1, 0, sizeof(io1));
    memset(ctx2, 0, sizeof(ctx2));
    memset(io2, 0, sizeof(io2));
    memcpy(io1, "abc", 3);
    memcpy(io2, "abc", 3);
    r1 = dl_keccak(ctx1, io1, 3, 3);
    r2 = np_keccak(ctx2, io2, 3, 3);
    if (r1 != 64 || r2 != 64 || memcmp(io1 + 1024, io2 + 1024, 64) != 0 ||
        memcmp(io1 + 1024, FIPS202_SHA3_512_ABC_HEAD16, 16) != 0) {
        fprintf(stderr, "FATAL: Keccak SHA3-512 output mismatch between dlopen and .npkg mmap\n");
        return 1;
    }

    if (!run_stock_execve(tiny_elf)) {
        fprintf(stderr, "FATAL: stock execve(%s) failed\n", tiny_elf);
        return 1;
    }
    if (!run_noble_exec_memfd(tiny_npkg, &err)) {
        fprintf(stderr, "FATAL: noble-exec memfd(%s) failed: %s\n", tiny_npkg, err);
        return 1;
    }
    NpkgHandle tiny_h;
    if (!npkg_open_and_mmap_exec(tiny_npkg, true, &tiny_h, &err)) {
        fprintf(stderr, "FATAL: tiny npkg mmap failed: %s\n", err);
        return 1;
    }
    void *tiny_fn_raw = npkg_sym_ptr(&tiny_h, "noble_tiny_compute");
    if (!tiny_fn_raw) {
        fprintf(stderr, "FATAL: noble_tiny_compute symbol not found in tiny_npkg\n");
        return 1;
    }
    tiny_compute_fn tiny_fn = NULL;
    memcpy(&tiny_fn, &tiny_fn_raw, sizeof(tiny_fn));
    uint64_t tiny_direct_res = tiny_fn(0x0123456789ABCDEFULL, 64ULL);
    if (tiny_direct_res != 0xCF11599FFB987389ULL) {
        fprintf(stderr, "FATAL: tiny_compute direct mmap mismatch\n");
        return 1;
    }

    /* ---------------------------------------------------------------------
     * Phase B: Benchmark 2 — Steady-State Hot-Call Latency (interleaved A/B)
     * --------------------------------------------------------------------- */
    double *buf_a = (double *)calloc(samples, sizeof(double));
    double *buf_b = (double *)calloc(samples, sizeof(double));
    if (!buf_a || !buf_b) return 1;

    volatile int64_t sink = 0;

    /* Stabilize Zen 5 CPU boost clock before hot-call measurements */
    init_chacha20_rfc8439(ctx1, io1);
    init_chacha20_rfc8439(ctx2, io2);
    for (size_t w = 0; w < 100000; ++w) {
        sink += dl_chacha(ctx1, io1, 1, 64);
        sink += np_chacha(ctx2, io2, 1, 64);
    }

    for (size_t s = 0; s < samples; ++s) {
        if ((s & 1u) == 0u) {
            uint64_t t0 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += dl_chacha(ctx1, io1, 1, 64);
            uint64_t t1 = now_ns();
            buf_a[s] = (double)(t1 - t0) / (double)hot_iters;

            uint64_t t2 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += np_chacha(ctx2, io2, 1, 64);
            uint64_t t3 = now_ns();
            buf_b[s] = (double)(t3 - t2) / (double)hot_iters;
        } else {
            uint64_t t2 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += np_chacha(ctx2, io2, 1, 64);
            uint64_t t3 = now_ns();
            buf_b[s] = (double)(t3 - t2) / (double)hot_iters;

            uint64_t t0 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += dl_chacha(ctx1, io1, 1, 64);
            uint64_t t1 = now_ns();
            buf_a[s] = (double)(t1 - t0) / (double)hot_iters;
        }
    }
    Stats hot_chacha_dlopen = compute_stats(buf_a, samples);
    Stats hot_chacha_npkg = compute_stats(buf_b, samples);

    memset(ctx1, 0, sizeof(ctx1));
    memset(io1, 0, sizeof(io1));
    memset(ctx2, 0, sizeof(ctx2));
    memset(io2, 0, sizeof(io2));
    for (size_t w = 0; w < 50000; ++w) {
        sink += dl_keccak(ctx1, io1, 1, 200);
        sink += np_keccak(ctx2, io2, 1, 200);
    }
    for (size_t s = 0; s < samples; ++s) {
        if ((s & 1u) == 0u) {
            uint64_t t0 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += dl_keccak(ctx1, io1, 1, 200);
            uint64_t t1 = now_ns();
            buf_a[s] = (double)(t1 - t0) / (double)hot_iters;

            uint64_t t2 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += np_keccak(ctx2, io2, 1, 200);
            uint64_t t3 = now_ns();
            buf_b[s] = (double)(t3 - t2) / (double)hot_iters;
        } else {
            uint64_t t2 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += np_keccak(ctx2, io2, 1, 200);
            uint64_t t3 = now_ns();
            buf_b[s] = (double)(t3 - t2) / (double)hot_iters;

            uint64_t t0 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += dl_keccak(ctx1, io1, 1, 200);
            uint64_t t1 = now_ns();
            buf_a[s] = (double)(t1 - t0) / (double)hot_iters;
        }
    }
    Stats hot_keccak_dlopen = compute_stats(buf_a, samples);
    Stats hot_keccak_npkg = compute_stats(buf_b, samples);

    dlclose(dl_h);
    npkg_close(&npkg_h);
    npkg_close(&tiny_h);

    /* ---------------------------------------------------------------------
     * Phase C: Benchmark 1 — Library Load + First Call (us)
     * --------------------------------------------------------------------- */
    init_chacha20_rfc8439(ctx1, io1);

    for (size_t w = 0; w < 10; ++w) {
        void *h = dlopen(crypto_so, RTLD_NOW | RTLD_LOCAL);
        void *fraw = dlsym(h, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        dlclose(h);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        void *h = dlopen(crypto_so, RTLD_NOW | RTLD_LOCAL);
        void *fraw = dlsym(h, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        dlclose(h);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats lib_dlopen = compute_stats(buf_a, samples);

    for (size_t w = 0; w < 10; ++w) {
        NpkgHandle h;
        if (!npkg_open_and_mmap_exec(crypto_npkg, false, &h, &err)) return 1;
        void *fraw = npkg_sym_ptr(&h, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        npkg_close(&h);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        NpkgHandle h;
        if (!npkg_open_and_mmap_exec(crypto_npkg, false, &h, &err)) return 1;
        void *fraw = npkg_sym_ptr(&h, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        npkg_close(&h);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats lib_npkg_b3_exec = compute_stats(buf_a, samples);

    for (size_t w = 0; w < 10; ++w) {
        NpkgHandle h;
        if (!npkg_open_and_mmap_exec(crypto_npkg, true, &h, &err)) return 1;
        void *fraw = npkg_sym_ptr(&h, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        npkg_close(&h);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        NpkgHandle h;
        if (!npkg_open_and_mmap_exec(crypto_npkg, true, &h, &err)) return 1;
        void *fraw = npkg_sym_ptr(&h, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        npkg_close(&h);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats lib_npkg_b3_full = compute_stats(buf_a, samples);

    int cached_fd = open(crypto_npkg, O_RDONLY | O_CLOEXEC);
    NpkgHeader cached_hdr;
    NpkgSym *cached_syms = NULL;
    if (cached_fd < 0 || !npkg_verify_full_fd(cached_fd, &cached_hdr, &cached_syms, &err)) {
        return 1;
    }
    NpkgHandle cached_view;
    memset(&cached_view, 0, sizeof(cached_view));
    cached_view.fd = cached_fd;
    cached_view.hdr = cached_hdr;
    cached_view.syms = cached_syms;
    cached_view.sym_count = cached_hdr.symtab_count;

    for (size_t w = 0; w < 10; ++w) {
        void *rx = mmap(NULL, (size_t)cached_hdr.exec_text_len, PROT_READ | PROT_EXEC,
                        MAP_PRIVATE, cached_fd, (off_t)cached_hdr.exec_text_off);
        cached_view.exec_map = rx;
        void *fraw = npkg_sym_ptr(&cached_view, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        munmap(rx, (size_t)cached_hdr.exec_text_len);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        void *rx = mmap(NULL, (size_t)cached_hdr.exec_text_len, PROT_READ | PROT_EXEC,
                        MAP_PRIVATE, cached_fd, (off_t)cached_hdr.exec_text_off);
        cached_view.exec_map = rx;
        void *fraw = npkg_sym_ptr(&cached_view, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        munmap(rx, (size_t)cached_hdr.exec_text_len);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats lib_npkg_warm_fd = compute_stats(buf_a, samples);
    free(cached_syms);
    close(cached_fd);

    /* ---------------------------------------------------------------------
     * Phase D: Benchmark 3 — Executable Startup (us)
     * --------------------------------------------------------------------- */
    for (size_t w = 0; w < 10; ++w) {
        if (!run_stock_execve(tiny_elf)) return 1;
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        if (!run_stock_execve(tiny_elf)) return 1;
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_stock_elf = compute_stats(buf_a, samples);

    for (size_t w = 0; w < 10; ++w) {
        if (!run_noble_exec_memfd(tiny_npkg, &err)) return 1;
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        if (!run_noble_exec_memfd(tiny_npkg, &err)) return 1;
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_noble_memfd = compute_stats(buf_a, samples);

    int pre_fd = open(tiny_npkg, O_RDONLY | O_CLOEXEC);
    NpkgHeader pre_hdr;
    if (pre_fd < 0 || !npkg_verify_full_fd(pre_fd, &pre_hdr, NULL, &err)) return 1;
    uint8_t *pre_pay = (uint8_t *)malloc((size_t)pre_hdr.payload_len);
    if (!pre_pay || !pread_exact(pre_fd, pre_pay, (size_t)pre_hdr.payload_len, (off_t)pre_hdr.payload_off)) return 1;
    close(pre_fd);
    int cached_mfd = memfd_create("noble_exec_cached", MFD_CLOEXEC);
    if (cached_mfd < 0 || !write_all_fd(cached_mfd, pre_pay, (size_t)pre_hdr.payload_len)) return 1;
    free(pre_pay);
    for (size_t w = 0; w < 10; ++w) {
        if (!run_execveat_cached_memfd(cached_mfd)) return 1;
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        if (!run_execveat_cached_memfd(cached_mfd)) return 1;
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_cached_memfd = compute_stats(buf_a, samples);
    close(cached_mfd);

    for (size_t w = 0; w < 10; ++w) {
        NpkgHandle h;
        if (!npkg_open_and_mmap_exec(tiny_npkg, false, &h, &err)) return 1;
        void *fraw = npkg_sym_ptr(&h, "noble_tiny_compute");
        tiny_compute_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += (int64_t)fn(0x0123456789ABCDEFULL, 64ULL);
        npkg_close(&h);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        NpkgHandle h;
        if (!npkg_open_and_mmap_exec(tiny_npkg, false, &h, &err)) return 1;
        void *fraw = npkg_sym_ptr(&h, "noble_tiny_compute");
        tiny_compute_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += (int64_t)fn(0x0123456789ABCDEFULL, 64ULL);
        npkg_close(&h);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_direct_mmap_b3 = compute_stats(buf_a, samples);

    int tiny_cfd = open(tiny_npkg, O_RDONLY | O_CLOEXEC);
    NpkgHeader tiny_chdr;
    NpkgSym *tiny_csyms = NULL;
    if (tiny_cfd < 0 || !npkg_verify_full_fd(tiny_cfd, &tiny_chdr, &tiny_csyms, &err)) return 1;
    NpkgHandle tiny_cview;
    memset(&tiny_cview, 0, sizeof(tiny_cview));
    tiny_cview.fd = tiny_cfd;
    tiny_cview.hdr = tiny_chdr;
    tiny_cview.syms = tiny_csyms;
    tiny_cview.sym_count = tiny_chdr.symtab_count;
    for (size_t w = 0; w < 10; ++w) {
        void *rx = mmap(NULL, (size_t)tiny_chdr.exec_text_len, PROT_READ | PROT_EXEC,
                        MAP_PRIVATE, tiny_cfd, (off_t)tiny_chdr.exec_text_off);
        tiny_cview.exec_map = rx;
        void *fraw = npkg_sym_ptr(&tiny_cview, "noble_tiny_compute");
        tiny_compute_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += (int64_t)fn(0x0123456789ABCDEFULL, 64ULL);
        munmap(rx, (size_t)tiny_chdr.exec_text_len);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        void *rx = mmap(NULL, (size_t)tiny_chdr.exec_text_len, PROT_READ | PROT_EXEC,
                        MAP_PRIVATE, tiny_cfd, (off_t)tiny_chdr.exec_text_off);
        tiny_cview.exec_map = rx;
        void *fraw = npkg_sym_ptr(&tiny_cview, "noble_tiny_compute");
        tiny_compute_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += (int64_t)fn(0x0123456789ABCDEFULL, 64ULL);
        munmap(rx, (size_t)tiny_chdr.exec_text_len);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_direct_mmap_warm = compute_stats(buf_a, samples);
    free(tiny_csyms);
    close(tiny_cfd);

    /* ---------------------------------------------------------------------
     * Phase E: Fail-Closed 1-Bit Tamper Controls (0 PROT_EXEC, 0 execveat)
     * --------------------------------------------------------------------- */
    int inspect_fd = open(crypto_npkg, O_RDONLY | O_CLOEXEC);
    NpkgHeader ihdr;
    if (inspect_fd < 0 || !npkg_verify_full_fd(inspect_fd, &ihdr, NULL, &err)) return 1;
    close(inspect_fd);

    size_t pad_off = (size_t)(ihdr.metadata_off + ihdr.metadata_len);
    if (pad_off >= (size_t)ihdr.exec_text_off) {
        pad_off = (size_t)(ihdr.exec_text_off + ihdr.exec_text_len);
    }

    struct {
        const char *label;
        size_t      offset;
        bool        rejected_mmap;
        bool        rejected_exec;
        const char *err_mmap;
        const char *err_exec;
    } tampers[5] = {
        { "header_1bit",    16u,                         false, false, NULL, NULL },
        { "metadata_1bit",  (size_t)ihdr.metadata_off,   false, false, NULL, NULL },
        { "exec_text_1bit", (size_t)ihdr.exec_text_off,  false, false, NULL, NULL },
        { "payload_1bit",   (size_t)ihdr.payload_off,    false, false, NULL, NULL },
        { "padding_1bit",   pad_off,                     false, false, NULL, NULL },
    };

    uint64_t exec_calls_before = g_mmap_prot_exec_calls;
    uint64_t execveat_before = g_execveat_calls;

    for (size_t t = 0; t < 5; ++t) {
        char path_buf[1024];
        snprintf(path_buf, sizeof(path_buf), "%s/tamper_%s.npkg", tmp_dir, tampers[t].label);
        if (!copy_and_flip_bit(crypto_npkg, path_buf, tampers[t].offset)) {
            fprintf(stderr, "FATAL: failed creating tamper fixture %s\n", path_buf);
            return 1;
        }
        NpkgHandle th;
        const char *em = NULL;
        tampers[t].rejected_mmap = !npkg_open_and_mmap_exec(path_buf, true, &th, &em);
        tampers[t].err_mmap = em ? em : "NONE";
        if (!tampers[t].rejected_mmap) npkg_close(&th);

        const char *ee = NULL;
        tampers[t].rejected_exec = !run_noble_exec_memfd(path_buf, &ee);
        tampers[t].err_exec = ee ? ee : "NONE";
        unlink(path_buf);
    }

    uint64_t tamper_prot_exec_calls = g_mmap_prot_exec_calls - exec_calls_before;
    uint64_t tamper_execveat_calls = g_execveat_calls - execveat_before;
    bool all_tampers_rejected = (tamper_prot_exec_calls == 0 && tamper_execveat_calls == 0);
    for (size_t t = 0; t < 5; ++t) {
        if (!tampers[t].rejected_mmap || !tampers[t].rejected_exec) {
            all_tampers_rejected = false;
        }
    }

    printf("{\n");
    printf("  \"cpu_pin_target\": %d,\n", pin_cpu);
    printf("  \"cpu_pinned\": %s,\n", pinned ? "true" : "false");
    printf("  \"blake3_simd_mode\": \"%s\",\n",
#if defined(__x86_64__)
           g_use_avx512 ? "avx512f_16way" : "scalar_c99"
#else
           "scalar_c99"
#endif
    );
    printf("  \"samples\": %zu,\n", samples);
    printf("  \"hot_iters_per_sample\": %zu,\n", hot_iters);
    printf("  \"equivalence_verified\": {\n");
    printf("    \"chacha20_rfc8439_bit_exact\": true,\n");
    printf("    \"keccak_sha3_512_fips202_bit_exact\": true,\n");
    printf("    \"tiny_compute_3way_exact\": true\n");
    printf("  },\n");
    printf("  \"library_load_first_call_us\": {\n");
    printf("    \"dlopen_dlsym_call_dlclose\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           lib_dlopen.min_val, lib_dlopen.p50, lib_dlopen.p95, lib_dlopen.p99, lib_dlopen.mean);
    printf("    \"npkg_mmap_b3_exec_only\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           lib_npkg_b3_exec.min_val, lib_npkg_b3_exec.p50, lib_npkg_b3_exec.p95, lib_npkg_b3_exec.p99, lib_npkg_b3_exec.mean);
    printf("    \"npkg_mmap_b3_full_file\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           lib_npkg_b3_full.min_val, lib_npkg_b3_full.p50, lib_npkg_b3_full.p95, lib_npkg_b3_full.p99, lib_npkg_b3_full.mean);
    printf("    \"npkg_warm_fd_cached_mmap\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f}\n",
           lib_npkg_warm_fd.min_val, lib_npkg_warm_fd.p50, lib_npkg_warm_fd.p95, lib_npkg_warm_fd.p99, lib_npkg_warm_fd.mean);
    printf("  },\n");
    printf("  \"hot_call_ns_per_call\": {\n");
    printf("    \"chacha20_dlopen\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"mean\": %.3f},\n",
           hot_chacha_dlopen.min_val, hot_chacha_dlopen.p50, hot_chacha_dlopen.p95, hot_chacha_dlopen.mean);
    printf("    \"chacha20_npkg_mmap\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"mean\": %.3f},\n",
           hot_chacha_npkg.min_val, hot_chacha_npkg.p50, hot_chacha_npkg.p95, hot_chacha_npkg.mean);
    printf("    \"chacha20_ratio_npkg_over_dlopen\": %.4f,\n",
           hot_chacha_npkg.p50 / hot_chacha_dlopen.p50);
    printf("    \"keccak_dlopen\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"mean\": %.3f},\n",
           hot_keccak_dlopen.min_val, hot_keccak_dlopen.p50, hot_keccak_dlopen.p95, hot_keccak_dlopen.mean);
    printf("    \"keccak_npkg_mmap\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"mean\": %.3f},\n",
           hot_keccak_npkg.min_val, hot_keccak_npkg.p50, hot_keccak_npkg.p95, hot_keccak_npkg.mean);
    printf("    \"keccak_ratio_npkg_over_dlopen\": %.4f\n",
           hot_keccak_npkg.p50 / hot_keccak_dlopen.p50);
    printf("  },\n");
    printf("  \"executable_startup_us\": {\n");
    printf("    \"stock_static_elf_fork_execve\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           exec_stock_elf.min_val, exec_stock_elf.p50, exec_stock_elf.p95, exec_stock_elf.p99, exec_stock_elf.mean);
    printf("    \"noble_exec_b3_memfd_execveat\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           exec_noble_memfd.min_val, exec_noble_memfd.p50, exec_noble_memfd.p95, exec_noble_memfd.p99, exec_noble_memfd.mean);
    printf("    \"noble_exec_cached_memfd_execveat\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           exec_cached_memfd.min_val, exec_cached_memfd.p50, exec_cached_memfd.p95, exec_cached_memfd.p99, exec_cached_memfd.mean);
    printf("    \"noble_exec_direct_mmap_b3\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           exec_direct_mmap_b3.min_val, exec_direct_mmap_b3.p50, exec_direct_mmap_b3.p95, exec_direct_mmap_b3.p99, exec_direct_mmap_b3.mean);
    printf("    \"noble_exec_direct_mmap_warm_fd\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f}\n",
           exec_direct_mmap_warm.min_val, exec_direct_mmap_warm.p50, exec_direct_mmap_warm.p95, exec_direct_mmap_warm.p99, exec_direct_mmap_warm.mean);
    printf("  },\n");
    printf("  \"tamper_controls\": {\n");
    printf("    \"all_rejected_fail_closed\": %s,\n", all_tampers_rejected ? "true" : "false");
    printf("    \"tamper_mmap_prot_exec_calls\": %llu,\n", (unsigned long long)tamper_prot_exec_calls);
    printf("    \"tamper_execveat_calls\": %llu,\n", (unsigned long long)tamper_execveat_calls);
    printf("    \"cases\": [\n");
    for (size_t t = 0; t < 5; ++t) {
        printf("      {\"case\": \"%s\", \"offset\": %zu, \"rejected_mmap\": %s, \"err_mmap\": \"%s\", \"rejected_exec\": %s, \"err_exec\": \"%s\"}%s\n",
               tampers[t].label, tampers[t].offset,
               tampers[t].rejected_mmap ? "true" : "false", tampers[t].err_mmap,
               tampers[t].rejected_exec ? "true" : "false", tampers[t].err_exec,
               (t + 1 < 5) ? "," : "");
    }
    printf("    ]\n");
    printf("  },\n");
    printf("  \"sink_guard\": %lld\n", (long long)sink);
    printf("}\n");

    free(buf_a);
    free(buf_b);
    return all_tampers_rejected ? 0 : 1;
}
