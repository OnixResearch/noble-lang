/*
 * noble_npkg_core.h — Strict Freestanding C99 .npkg Parser, BLAKE3 Verifier & Host Port
 *
 * Strictly outside Noble's Lean/Verus Trusted Computing Base (TCB).
 * Zero POSIX and zero libc dependencies: includes ONLY <stddef.h>, <stdint.h>, <stdbool.h>.
 * Compiles cleanly with `-ffreestanding -nostdlib -std=c99 -Wall -Wextra -Werror` across:
 *   - x86_64-unknown-none
 *   - aarch64-unknown-none
 *   - wasm32-unknown-unknown
 *
 * Public API:
 *   - Freestanding byte helpers:
 *       noble_npkg_memcmp_ct, noble_npkg_memcpy, noble_npkg_memset, noble_npkg_streq
 *   - Pure C99 BLAKE3-256:
 *       noble_npkg_blake3_scalar, noble_npkg_blake3, noble_npkg_blake3_core_self_test
 *   - Fail-closed container verification from memory buffer (zero allocation):
 *       noble_npkg_core_parse_header
 *       noble_npkg_core_validate_symtab
 *       noble_npkg_core_parse_and_verify
 *       noble_npkg_core_read_sym
 *       noble_npkg_isa_required_caps
 *       noble_npkg_isa_priority
 *       noble_npkg_core_select_slice
 *       noble_npkg_core_find_symbol
 *   - Hexagonal host loader port vtable & buffer loader:
 *       noble_npkg_host_port_t { map_rx, unmap_rx, detect_cpu_caps, ctx }
 *       noble_npkg_open_from_buffer_with_port
 *       noble_npkg_loaded_lookup_for_isa
 *       noble_npkg_loaded_lookup
 *       noble_npkg_close_with_port
 */

#ifndef NOBLE_NPKG_CORE_H
#define NOBLE_NPKG_CORE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if !defined(NOBLE_NPKG_NO_VERIFIED_ABI) && \
    (defined(NOBLE_NPKG_USE_VERIFIED_ABI) || \
     (defined(__has_include) && __has_include("noble_verify_abi.h")))
/* Bare-metal `#![no_std]` zero-alloc Verus-verified C-ABI delegation (`r[DSHELL-C99-01]`).
 * Automatically active whenever `noble_verify_abi.h` is on the include path: delegates
 * `.npkg` v1/v2 header/geometry/padding/symtab/NFAT/BLAKE3 verification directly to the
 * Verus-verified `noble_pcc_elf_core`-backed static library (`noble_baremetal_verify_npkg_abi`)
 * BEFORE any executable mapping. */
#include "noble_verify_abi.h"
#define NOBLE_NPKG_CORE_VERUS_BAREMETAL_ABI_ACTIVE 1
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
 * 1. Format Constants, Error Codes & Public Types
 * ========================================================================= */

#define NOBLE_NPKG_VERSION_V1           1u
#define NOBLE_NPKG_VERSION_V2           2u
#define NOBLE_NPKG_VERSION_V3           3u
#define NOBLE_NPKG_HEADER_SIZE          512u
#define NOBLE_NPKG_V3_EXT_HEADER_SIZE   64u
#define NOBLE_NPKG_V3_TOTAL_HEADER_SIZE (NOBLE_NPKG_HEADER_SIZE + NOBLE_NPKG_V3_EXT_HEADER_SIZE)
#define NOBLE_NPKG_HEADER_HASH_COVERED  480u
#define NOBLE_NPKG_PAGE_SIZE            4096u
#define NOBLE_NPKG_SYMTAB_ENTRY_SIZE    128u
#define NOBLE_NPKG_SYM_NAME_MAX         64u
#define NOBLE_NPKG_SYM_ISA_MAX          48u
#define NOBLE_NPKG_MAX_SYMBOLS          4096u
#define NOBLE_NPKG_MAX_ISA_SLICES       16u
#define NOBLE_NPKG_MAX_FILE_BYTES       (256ULL * 1024ULL * 1024ULL)

#define NOBLE_NPKG_NFAT_HEADER_SIZE     16u
#define NOBLE_NPKG_NFAT_SLICE_REC_SIZE  64u

#define NOBLE_NPKG_FLAG_HAS_EXEC_TEXT   (1u << 0)
#define NOBLE_NPKG_FLAG_HAS_WITNESS     (1u << 1)
#define NOBLE_NPKG_FLAG_HAS_APPROVAL    (1u << 2)
#define NOBLE_NPKG_FLAG_ELF_EXEC        (1u << 3)
#define NOBLE_NPKG_FLAG_ELF_DYN         (1u << 4)
#define NOBLE_NPKG_FLAG_FAT_MULTI_ISA   (1u << 5)
#define NOBLE_NPKG_FLAG_HAS_PROOF_TABLE (1u << 6)
#define NOBLE_NPKG_KNOWN_FLAGS_MASK     0x3Fu
#define NOBLE_NPKG_V3_KNOWN_FLAGS_MASK  0x7Fu

/* Host ISA capability bitmask for deterministic multi-ISA fat .npkg dispatch */
#define NOBLE_NPKG_ISA_X86_64_BASELINE  (1u << 0)
#define NOBLE_NPKG_ISA_X86_64_AVX2      (1u << 1)
#define NOBLE_NPKG_ISA_X86_64_AVX512VL  (1u << 2)
#define NOBLE_NPKG_ISA_AARCH64_NEON     (1u << 3)
#define NOBLE_NPKG_ISA_WASM32           (1u << 4)
#define NOBLE_NPKG_ISA_X86_64_SSE4_1    (1u << 5)
#define NOBLE_NPKG_ISA_X86_64_SSE4_2    (1u << 6)
#define NOBLE_NPKG_ISA_X86_64_FMA       (1u << 7)
#define NOBLE_NPKG_ISA_X86_64_BMI2      (1u << 8)
#define NOBLE_NPKG_ISA_X86_64_AVX512BW  (1u << 9)
#define NOBLE_NPKG_ISA_X86_64_AVX512DQ  (1u << 10)
#define NOBLE_NPKG_ISA_RISCV64          (1u << 11)

/* Open mode flags for POSIX adapter noble_npkg_open_unadmitted_ex() */
#define NOBLE_NPKG_OPEN_FULL            0u
#define NOBLE_NPKG_OPEN_FAST_PIC        1u

typedef enum {
    NOBLE_NPKG_OK = 0,
    NOBLE_NPKG_ERR_NULL_ARG = 1,
    NOBLE_NPKG_ERR_TOO_SHORT = 2,
    NOBLE_NPKG_ERR_TOO_LARGE = 3,
    NOBLE_NPKG_ERR_BAD_MAGIC = 4,
    NOBLE_NPKG_ERR_BAD_VERSION = 5,
    NOBLE_NPKG_ERR_UNKNOWN_FLAGS = 6,
    NOBLE_NPKG_ERR_FLAG_MISMATCH = 7,
    NOBLE_NPKG_ERR_NONZERO_RESERVED = 8,
    NOBLE_NPKG_ERR_LENGTH_MISMATCH = 9,
    NOBLE_NPKG_ERR_HEADER_HASH_MISMATCH = 10,
    NOBLE_NPKG_ERR_BAD_SYMTAB = 11,
    NOBLE_NPKG_ERR_UNALIGNED_PAYLOAD = 12,
    NOBLE_NPKG_ERR_UNALIGNED_EXEC_TEXT = 13,
    NOBLE_NPKG_ERR_ARTIFACT_HASH_MISMATCH = 14,
    NOBLE_NPKG_ERR_SECTION_OOB = 15,
    NOBLE_NPKG_ERR_OVERLAP = 16,
    NOBLE_NPKG_ERR_PADDING_TAMPER = 17,
    NOBLE_NPKG_ERR_SYMTAB_HASH_MISMATCH = 18,
    NOBLE_NPKG_ERR_METADATA_HASH_MISMATCH = 19,
    NOBLE_NPKG_ERR_EXEC_TEXT_HASH_MISMATCH = 20,
    NOBLE_NPKG_ERR_PAYLOAD_HASH_MISMATCH = 21,
    NOBLE_NPKG_ERR_WITNESS_HASH_MISMATCH = 22,
    NOBLE_NPKG_ERR_APPROVAL_HASH_MISMATCH = 23,
    NOBLE_NPKG_ERR_BAD_SYMBOL = 24,
    NOBLE_NPKG_ERR_BAD_SYMBOL_BOUNDS = 25,
    NOBLE_NPKG_ERR_DUPLICATE_SYMBOL = 26,
    NOBLE_NPKG_ERR_NO_EXEC_TEXT = 27,
    NOBLE_NPKG_ERR_EXEC_TEXT_OOB = 28,
    NOBLE_NPKG_ERR_NO_COMPATIBLE_ISA = 29,
    NOBLE_NPKG_ERR_SYMBOL_NOT_FOUND = 30,
    NOBLE_NPKG_ERR_BAD_OPEN_FLAGS = 31,
    NOBLE_NPKG_ERR_BAD_PORT = 32,
    NOBLE_NPKG_ERR_MAP_RX_FAILED = 33,
    NOBLE_NPKG_ERR_ARENA_CAPACITY = 34,
    NOBLE_NPKG_ERR_ARENA_UNALIGNED = 35,
    NOBLE_NPKG_ERR_MARK_RX_FAILED = 36,
    NOBLE_NPKG_ERR_INVALID_FAT = 37,
    NOBLE_NPKG_ERR_UNKNOWN_ISA = 38,
    NOBLE_NPKG_ERR_DUPLICATE_ISA = 39,
    NOBLE_NPKG_ERR_SLICE_HASH_MISMATCH = 40,
    NOBLE_NPKG_ERR_DEV_KEY_FORBIDDEN = 41
} noble_npkg_err_t;

static NOBLE_NPKG_UNUSED const char *noble_npkg_err_str(noble_npkg_err_t err) {
    switch (err) {
        case NOBLE_NPKG_OK:                           return "OK";
        case NOBLE_NPKG_ERR_NULL_ARG:                 return "E_NPKG_NULL_ARG";
        case NOBLE_NPKG_ERR_TOO_SHORT:                return "E_NPKG_TOO_SHORT";
        case NOBLE_NPKG_ERR_TOO_LARGE:                return "E_NPKG_TOO_LARGE";
        case NOBLE_NPKG_ERR_BAD_MAGIC:                return "E_NPKG_BAD_MAGIC";
        case NOBLE_NPKG_ERR_BAD_VERSION:              return "E_NPKG_BAD_VERSION";
        case NOBLE_NPKG_ERR_UNKNOWN_FLAGS:            return "E_NPKG_UNKNOWN_FLAGS";
        case NOBLE_NPKG_ERR_FLAG_MISMATCH:            return "E_NPKG_FLAG_MISMATCH";
        case NOBLE_NPKG_ERR_NONZERO_RESERVED:         return "E_NPKG_NONZERO_RESERVED";
        case NOBLE_NPKG_ERR_LENGTH_MISMATCH:          return "E_NPKG_LENGTH_MISMATCH";
        case NOBLE_NPKG_ERR_HEADER_HASH_MISMATCH:     return "E_NPKG_HEADER_HASH_MISMATCH";
        case NOBLE_NPKG_ERR_BAD_SYMTAB:               return "E_NPKG_BAD_SYMTAB";
        case NOBLE_NPKG_ERR_UNALIGNED_PAYLOAD:        return "E_NPKG_UNALIGNED_PAYLOAD";
        case NOBLE_NPKG_ERR_UNALIGNED_EXEC_TEXT:      return "E_NPKG_UNALIGNED_EXEC_TEXT";
        case NOBLE_NPKG_ERR_ARTIFACT_HASH_MISMATCH:   return "E_NPKG_ARTIFACT_HASH_MISMATCH";
        case NOBLE_NPKG_ERR_SECTION_OOB:              return "E_NPKG_SECTION_OOB";
        case NOBLE_NPKG_ERR_OVERLAP:                  return "E_NPKG_OVERLAP";
        case NOBLE_NPKG_ERR_PADDING_TAMPER:           return "E_NPKG_PADDING_TAMPER";
        case NOBLE_NPKG_ERR_SYMTAB_HASH_MISMATCH:     return "E_NPKG_SYMTAB_HASH_MISMATCH";
        case NOBLE_NPKG_ERR_METADATA_HASH_MISMATCH:   return "E_NPKG_METADATA_HASH_MISMATCH";
        case NOBLE_NPKG_ERR_EXEC_TEXT_HASH_MISMATCH:  return "E_NPKG_EXEC_TEXT_HASH_MISMATCH";
        case NOBLE_NPKG_ERR_PAYLOAD_HASH_MISMATCH:    return "E_NPKG_PAYLOAD_HASH_MISMATCH";
        case NOBLE_NPKG_ERR_WITNESS_HASH_MISMATCH:    return "E_NPKG_WITNESS_HASH_MISMATCH";
        case NOBLE_NPKG_ERR_APPROVAL_HASH_MISMATCH:   return "E_NPKG_APPROVAL_HASH_MISMATCH";
        case NOBLE_NPKG_ERR_BAD_SYMBOL:               return "E_NPKG_BAD_SYMBOL";
        case NOBLE_NPKG_ERR_BAD_SYMBOL_BOUNDS:        return "E_NPKG_BAD_SYMBOL_BOUNDS";
        case NOBLE_NPKG_ERR_DUPLICATE_SYMBOL:         return "E_NPKG_DUPLICATE_SYMBOL";
        case NOBLE_NPKG_ERR_NO_EXEC_TEXT:             return "E_NPKG_NO_EXEC_TEXT";
        case NOBLE_NPKG_ERR_EXEC_TEXT_OOB:            return "E_NPKG_EXEC_TEXT_OOB";
        case NOBLE_NPKG_ERR_NO_COMPATIBLE_ISA:        return "E_NPKG_NO_COMPATIBLE_ISA";
        case NOBLE_NPKG_ERR_SYMBOL_NOT_FOUND:         return "E_NPKG_SYMBOL_NOT_FOUND";
        case NOBLE_NPKG_ERR_BAD_OPEN_FLAGS:           return "E_NPKG_BAD_OPEN_FLAGS";
        case NOBLE_NPKG_ERR_BAD_PORT:                 return "E_NPKG_BAD_PORT";
        case NOBLE_NPKG_ERR_MAP_RX_FAILED:            return "E_NPKG_MAP_RX_FAILED";
        case NOBLE_NPKG_ERR_ARENA_CAPACITY:           return "E_NPKG_ARENA_CAPACITY";
        case NOBLE_NPKG_ERR_ARENA_UNALIGNED:          return "E_NPKG_ARENA_UNALIGNED";
        case NOBLE_NPKG_ERR_MARK_RX_FAILED:           return "E_NPKG_MARK_RX_FAILED";
        case NOBLE_NPKG_ERR_INVALID_FAT:              return "E_NPKG_INVALID_FAT";
        case NOBLE_NPKG_ERR_UNKNOWN_ISA:              return "E_NPKG_UNKNOWN_ISA";
        case NOBLE_NPKG_ERR_DUPLICATE_ISA:            return "E_NPKG_DUPLICATE_ISA";
        case NOBLE_NPKG_ERR_SLICE_HASH_MISMATCH:      return "E_NPKG_SLICE_HASH_MISMATCH";
        case NOBLE_NPKG_ERR_DEV_KEY_FORBIDDEN:        return "E_RELEASE_DEV_KEY_FORBIDDEN";
    }
    return "E_NPKG_UNKNOWN";
}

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

/* Zero-allocation verified view over a caller-owned .npkg byte buffer. */
typedef struct {
    noble_npkg_header_t header;
    const uint8_t      *buf;
    size_t              buf_len;
    const uint8_t      *symtab_bytes;
    uint32_t            sym_count;
    const uint8_t      *exec_text_bytes;
    size_t              exec_text_len;
    uint8_t             npkg_blake3[32];
    bool                verified;
} noble_npkg_core_view_t;

/* 4-field hexagonal host memory/loader port vtable (zero POSIX/libc). */
typedef struct {
    void    *(*map_rx)(void *ctx, const uint8_t *code_bytes, size_t code_len, const char **err_out);
    void     (*unmap_rx)(void *ctx, void *rx_base, size_t rx_len);
    uint32_t (*detect_cpu_caps)(void *ctx);
    void      *ctx;
} noble_npkg_host_port_t;

/* Freestanding loaded handle created via noble_npkg_open_from_buffer_with_port(). */
typedef struct {
    noble_npkg_core_view_t view;
    void                  *exec_base;
    size_t                 exec_len;
    noble_npkg_host_port_t port;
    uint32_t               host_isa_caps;
    bool                   is_open;
} noble_npkg_loaded_t;

/* =========================================================================
 * 2. Self-Contained Freestanding Byte & String Helpers (Zero libc)
 * ========================================================================= */

static inline void noble_npkg_set_err_(const char **err_out, const char *code) {
    if (err_out != NULL) {
        *err_out = code;
    }
}

static NOBLE_NPKG_UNUSED int noble_npkg_memcmp_ct(const void *a, const void *b, size_t len) {
    const uint8_t *pa = (const uint8_t *)a;
    const uint8_t *pb = (const uint8_t *)b;
    uint8_t diff = 0u;
    for (size_t i = 0; i < len; ++i) {
        diff |= (uint8_t)(pa[i] ^ pb[i]);
    }
    return (diff == 0u) ? 0 : 1;
}

static NOBLE_NPKG_UNUSED void *noble_npkg_memcpy(void *dst, const void *src, size_t len) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < len; ++i) {
        d[i] = s[i];
    }
    return dst;
}

static NOBLE_NPKG_UNUSED void *noble_npkg_memset(void *dst, int val, size_t len) {
    uint8_t *d = (uint8_t *)dst;
    uint8_t byte_val = (uint8_t)(val & 0xFF);
    for (size_t i = 0; i < len; ++i) {
        d[i] = byte_val;
    }
    return dst;
}

static NOBLE_NPKG_UNUSED bool noble_npkg_streq(const char *a, const char *b) {
    if (a == NULL || b == NULL) {
        return false;
    }
    size_t i = 0;
    while (a[i] != '\0' && b[i] != '\0') {
        if (a[i] != b[i]) {
            return false;
        }
        ++i;
    }
    return a[i] == b[i];
}

static inline size_t noble_npkg_strlen_(const char *s) {
    size_t n = 0;
    while (s[n] != '\0') {
        ++n;
    }
    return n;
}

static inline const char *noble_npkg_strchr_(const char *s, char c) {
    while (*s != '\0') {
        if (*s == c) {
            return s;
        }
        ++s;
    }
    return NULL;
}

static inline bool noble_npkg_starts_with_(const char *s, const char *prefix, size_t prefix_len) {
    for (size_t i = 0; i < prefix_len; ++i) {
        if (s[i] == '\0' || s[i] != prefix[i]) {
            return false;
        }
    }
    return true;
}

static inline bool noble_npkg_tok_eq_(const char *tok, size_t tok_len, const char *lit, size_t lit_len) {
    if (tok_len != lit_len) {
        return false;
    }
    for (size_t i = 0; i < tok_len; ++i) {
        if (tok[i] != lit[i]) {
            return false;
        }
    }
    return true;
}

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

/* =========================================================================
 * 3. Spec-Exact Pure Freestanding C99 BLAKE3-256 (Zero libc)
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

static inline void noble_npkg_b3_g_(uint32_t s[16], size_t a, size_t b, size_t c, size_t d,
                                    uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = noble_npkg_rotr32_(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];
    s[b] = noble_npkg_rotr32_(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my;
    s[d] = noble_npkg_rotr32_(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];
    s[b] = noble_npkg_rotr32_(s[b] ^ s[c], 7u);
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
    noble_npkg_memcpy(m, tmp, sizeof(tmp));
}

static void noble_npkg_b3_compress_(const uint32_t cv[8], const uint8_t block[64],
                                    uint32_t block_len, uint64_t counter, uint32_t flags,
                                    uint32_t out[16]) {
    uint32_t m[16];
    for (size_t i = 0; i < 16; ++i) {
        m[i] = noble_npkg_load_u32_le_(block + i * 4);
    }
    uint32_t s[16];
    for (size_t i = 0; i < 8; ++i) {
        s[i] = cv[i];
    }
    s[8]  = noble_npkg_b3_iv_[0];
    s[9]  = noble_npkg_b3_iv_[1];
    s[10] = noble_npkg_b3_iv_[2];
    s[11] = noble_npkg_b3_iv_[3];
    s[12] = (uint32_t)(counter & 0xFFFFFFFFu);
    s[13] = (uint32_t)(counter >> 32);
    s[14] = block_len;
    s[15] = flags;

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
    noble_npkg_memcpy(out, s, 16 * sizeof(uint32_t));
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
    noble_npkg_memcpy(out_cv, words, 8 * sizeof(uint32_t));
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
    noble_npkg_memcpy(o.input_cv, noble_npkg_b3_iv_, sizeof(noble_npkg_b3_iv_));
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
    noble_npkg_memcpy(cv, noble_npkg_b3_iv_, sizeof(noble_npkg_b3_iv_));
    size_t pos = 0;
    uint8_t blocks_compressed = 0;
    while (len - pos > NOBLE_NPKG_B3_BLOCK_LEN) {
        uint32_t flags = (blocks_compressed == 0) ? NOBLE_NPKG_B3_CHUNK_START : 0u;
        uint32_t words[16];
        noble_npkg_b3_compress_(cv, chunk + pos, NOBLE_NPKG_B3_BLOCK_LEN, chunk_counter, flags, words);
        noble_npkg_memcpy(cv, words, 8 * sizeof(uint32_t));
        pos += NOBLE_NPKG_B3_BLOCK_LEN;
        blocks_compressed++;
    }
    noble_npkg_b3_output_ o;
    noble_npkg_memcpy(o.input_cv, cv, sizeof(cv));
    noble_npkg_memset(o.block, 0, NOBLE_NPKG_B3_BLOCK_LEN);
    size_t rem = len - pos;
    if (rem > 0) {
        noble_npkg_memcpy(o.block, chunk + pos, rem);
    }
    o.block_len = (uint32_t)rem;
    o.counter = chunk_counter;
    o.flags = NOBLE_NPKG_B3_CHUNK_END | ((blocks_compressed == 0) ? NOBLE_NPKG_B3_CHUNK_START : 0u);
    return o;
}

static NOBLE_NPKG_UNUSED void noble_npkg_blake3_scalar(const uint8_t *data, size_t len, uint8_t out[32]) {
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
        noble_npkg_memcpy(cv_stack[stack_len], new_cv, 8 * sizeof(uint32_t));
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

#ifdef NOBLE_NPKG_USE_HOST_BLAKE3_DISPATCH
static void noble_npkg_blake3_host_dispatch_(const uint8_t *data, size_t len, uint8_t out[32]);
#endif

static NOBLE_NPKG_UNUSED void noble_npkg_blake3(const uint8_t *data, size_t len, uint8_t out[32]) {
#ifdef NOBLE_NPKG_USE_HOST_BLAKE3_DISPATCH
    noble_npkg_blake3_host_dispatch_(data, len, out);
#else
    noble_npkg_blake3_scalar(data, len, out);
#endif
}

static NOBLE_NPKG_UNUSED bool noble_npkg_blake3_core_self_test(void) {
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
    noble_npkg_blake3_scalar((const uint8_t *)"", 0, got);
    if (noble_npkg_memcmp_ct(got, exp_empty, 32) != 0) {
        return false;
    }
    noble_npkg_blake3_scalar((const uint8_t *)"abc", 3, got);
    if (noble_npkg_memcmp_ct(got, exp_abc, 32) != 0) {
        return false;
    }
    return true;
}

/* =========================================================================
 * 4. Fail-Closed .npkg Container Parser & Integrity Verifier (Zero Alloc)
 * ========================================================================= */

static const uint8_t noble_npkg_magic_[8] = { 'N', 'P', 'K', 'G', 1, 0, 0, 0 };
static const uint8_t noble_npkg_magic_v2_[8] = { 'N', 'P', 'K', 'G', 2, 0, 0, 0 };
static const uint8_t noble_npkg_magic_v3_[8] = { 'N', 'P', 'K', 'G', 3, 0, 0, 0 };
static const uint8_t noble_npkg_nfat_magic_[8] = { 'N', 'F', 'A', 'T', 1, 0, 0, 0 };

/* Exact BLAKE3-256 of the forbidden CI dev LMS public key (`DEV_CI_LMS_PUBKEY_BLAKE3`). */
static const uint8_t noble_npkg_dev_ci_lms_pubkey_blake3_[32] = {
    0x68u, 0xb0u, 0x37u, 0xbdu, 0x70u, 0xadu, 0xb2u, 0xf7u,
    0x5bu, 0x65u, 0x67u, 0x68u, 0x00u, 0xf5u, 0xb6u, 0xb3u,
    0x62u, 0x38u, 0x52u, 0xfcu, 0x83u, 0x98u, 0x41u, 0x52u,
    0x76u, 0x36u, 0x8cu, 0xceu, 0x70u, 0xf5u, 0x4au, 0xd8u
};

static NOBLE_NPKG_UNUSED bool noble_npkg_is_dev_ci_lms_pubkey(
    const uint8_t *pubkey_bytes,
    size_t pubkey_len) {
    if (pubkey_bytes == NULL) {
        return false;
    }
    const uint8_t *top_pk = NULL;
    if (pubkey_len == 56u) {
        top_pk = pubkey_bytes;
    } else if (pubkey_len == 60u) {
        /* 2-level HSS public key: u32be(L) || pub_0[56] */
        top_pk = pubkey_bytes + 4u;
    } else {
        return false;
    }
    uint8_t digest[32];
    noble_npkg_blake3(top_pk, 56u, digest);
    return noble_npkg_memcmp_ct(digest, noble_npkg_dev_ci_lms_pubkey_blake3_, 32u) == 0;
}

typedef struct {
    uint64_t start;
    uint64_t end;
} noble_npkg_span_;

static NOBLE_NPKG_UNUSED void noble_npkg_sort_spans_(noble_npkg_span_ *spans, size_t nspans) {
    for (size_t i = 1; i < nspans; ++i) {
        noble_npkg_span_ key = spans[i];
        size_t j = i;
        while (j > 0) {
            bool prev_gt = (spans[j - 1].start > key.start) ||
                           (spans[j - 1].start == key.start && spans[j - 1].end > key.end);
            if (!prev_gt) {
                break;
            }
            spans[j] = spans[j - 1];
            --j;
        }
        spans[j] = key;
    }
}

static NOBLE_NPKG_UNUSED bool noble_npkg_checked_span_(uint64_t off, uint64_t len, uint64_t total, noble_npkg_span_ *sp) {
    if (len == 0) {
        if (off != 0) {
            return false;
        }
        sp->start = 0;
        sp->end = 0;
        return true;
    }
    if (off > total || len > total - off) {
        return false;
    }
    sp->start = off;
    sp->end = off + len;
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

static NOBLE_NPKG_UNUSED bool noble_npkg_core_parse_header(
    const uint8_t buf[NOBLE_NPKG_HEADER_SIZE],
    uint64_t file_size,
    noble_npkg_header_t *out,
    const char **err_out) {
    if (buf == NULL || out == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    if (file_size < NOBLE_NPKG_HEADER_SIZE) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_TOO_SHORT));
        return false;
    }
    if (file_size > NOBLE_NPKG_MAX_FILE_BYTES) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_TOO_LARGE));
        return false;
    }
    bool is_magic_v1 = (noble_npkg_memcmp_ct(buf, noble_npkg_magic_, 8) == 0);
    bool is_magic_v2 = (noble_npkg_memcmp_ct(buf, noble_npkg_magic_v2_, 8) == 0);
    bool is_magic_v3 = (noble_npkg_memcmp_ct(buf, noble_npkg_magic_v3_, 8) == 0);
    if (!is_magic_v1 && !is_magic_v2 && !is_magic_v3) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_MAGIC));
        return false;
    }

    out->version = noble_npkg_load_u32_le_(buf + 8);
    out->flags = noble_npkg_load_u32_le_(buf + 12);
    if (is_magic_v1) {
        if (out->version != NOBLE_NPKG_VERSION_V1) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_VERSION));
            return false;
        }
        if ((out->flags & ~NOBLE_NPKG_KNOWN_FLAGS_MASK) != 0u) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_UNKNOWN_FLAGS));
            return false;
        }
    } else if (is_magic_v2) {
        if (out->version != NOBLE_NPKG_VERSION_V2) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_VERSION));
            return false;
        }
        if ((out->flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) == 0u) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_FLAG_MISMATCH));
            return false;
        }
        if ((out->flags & ~NOBLE_NPKG_KNOWN_FLAGS_MASK) != 0u) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_UNKNOWN_FLAGS));
            return false;
        }
    } else {
        if (out->version != NOBLE_NPKG_VERSION_V3) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_VERSION));
            return false;
        }
        if ((out->flags & NOBLE_NPKG_FLAG_HAS_PROOF_TABLE) == 0u) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_FLAG_MISMATCH));
            return false;
        }
        if ((out->flags & ~NOBLE_NPKG_V3_KNOWN_FLAGS_MASK) != 0u) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_UNKNOWN_FLAGS));
            return false;
        }
    }
    bool is_exec = (out->flags & NOBLE_NPKG_FLAG_ELF_EXEC) != 0u;
    bool is_dyn = (out->flags & NOBLE_NPKG_FLAG_ELF_DYN) != 0u;
    if (is_exec == is_dyn) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_FLAG_MISMATCH));
        return false;
    }

    noble_npkg_memcpy(out->spec_id, buf + 16, 32);
    noble_npkg_memcpy(out->contract_id, buf + 48, 32);
    noble_npkg_memcpy(out->abi_id, buf + 80, 32);
    noble_npkg_memcpy(out->artifact_blake3, buf + 112, 32);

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

    noble_npkg_memcpy(out->symtab_blake3, buf + 256, 32);
    noble_npkg_memcpy(out->metadata_blake3, buf + 288, 32);
    noble_npkg_memcpy(out->payload_blake3, buf + 320, 32);
    noble_npkg_memcpy(out->exec_text_blake3, buf + 352, 32);
    noble_npkg_memcpy(out->witness_blake3, buf + 384, 32);
    noble_npkg_memcpy(out->approval_blake3, buf + 416, 32);
    noble_npkg_memcpy(out->padding_zero, buf + 448, 32);
    noble_npkg_memcpy(out->header_blake3, buf + 480, 32);

    if (out->reserved_zero != 0ULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NONZERO_RESERVED));
        return false;
    }
    if (!is_magic_v3) {
        for (size_t i = 0; i < 32; ++i) {
            if (out->padding_zero[i] != 0u) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NONZERO_RESERVED));
                return false;
            }
        }
    }
    if (out->total_file_len != file_size) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_LENGTH_MISMATCH));
        return false;
    }

    uint8_t computed_hdr[32];
    noble_npkg_blake3(buf, NOBLE_NPKG_HEADER_HASH_COVERED, computed_hdr);
    if (noble_npkg_memcmp_ct(computed_hdr, out->header_blake3, 32) != 0) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_HEADER_HASH_MISMATCH));
        return false;
    }

    if (((out->flags & NOBLE_NPKG_FLAG_HAS_EXEC_TEXT) != 0u) != (out->exec_text_len > 0)) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_FLAG_MISMATCH));
        return false;
    }
    if (((out->flags & NOBLE_NPKG_FLAG_HAS_WITNESS) != 0u) != (out->witness_len > 0)) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_FLAG_MISMATCH));
        return false;
    }
    if (((out->flags & NOBLE_NPKG_FLAG_HAS_APPROVAL) != 0u) != (out->approval_len > 0)) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_FLAG_MISMATCH));
        return false;
    }

    if (out->symtab_entry_size != NOBLE_NPKG_SYMTAB_ENTRY_SIZE ||
        out->symtab_count > NOBLE_NPKG_MAX_SYMBOLS) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_SYMTAB));
        return false;
    }
    if (out->payload_len == 0 || (out->payload_off % NOBLE_NPKG_PAGE_SIZE) != 0) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_UNALIGNED_PAYLOAD));
        return false;
    }
    if (out->exec_text_len > 0 && (out->exec_text_off % NOBLE_NPKG_PAGE_SIZE) != 0) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_UNALIGNED_EXEC_TEXT));
        return false;
    }
    if (noble_npkg_memcmp_ct(out->artifact_blake3, out->payload_blake3, 32) != 0) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_ARTIFACT_HASH_MISMATCH));
        return false;
    }
    return true;
}

static NOBLE_NPKG_UNUSED bool noble_npkg_core_validate_symtab(
    const uint8_t *buf,
    uint32_t count,
    uint64_t exec_text_len,
    uint32_t header_flags,
    const char **err_out) {
    if (count == 0) {
        return true;
    }
    if (buf == NULL || count > NOBLE_NPKG_MAX_SYMBOLS) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_SYMTAB));
        return false;
    }
    bool is_fat = (header_flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) != 0u;
    for (uint32_t i = 0; i < count; ++i) {
        const uint8_t *e = buf + (size_t)i * NOBLE_NPKG_SYMTAB_ENTRY_SIZE;
        if (!noble_npkg_check_nul_padded_(e, NOBLE_NPKG_SYM_NAME_MAX) ||
            !noble_npkg_check_nul_padded_(e + 80, NOBLE_NPKG_SYM_ISA_MAX)) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_SYMBOL));
            return false;
        }
        uint32_t offset = noble_npkg_load_u32_le_(e + 64);
        uint32_t size = noble_npkg_load_u32_le_(e + 68);
        uint32_t rsv = noble_npkg_load_u32_le_(e + 76);
        if (rsv != 0u || size == 0u ||
            (uint64_t)offset + (uint64_t)size > exec_text_len) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_SYMBOL_BOUNDS));
            return false;
        }
        if (is_fat) {
            const char *isa_s = (const char *)(e + 80);
            bool canonical_isa =
                noble_npkg_streq(isa_s, "x86_64-avx512vl") ||
                noble_npkg_streq(isa_s, "x86_64-avx2") ||
                noble_npkg_streq(isa_s, "x86_64-baseline") ||
                noble_npkg_streq(isa_s, "aarch64-neon") ||
                noble_npkg_streq(isa_s, "wasm32") ||
                noble_npkg_streq(isa_s, "riscv64");
            if (!canonical_isa) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_UNKNOWN_ISA));
                return false;
            }
        }
        for (uint32_t j = 0; j < i; ++j) {
            const uint8_t *prev = buf + (size_t)j * NOBLE_NPKG_SYMTAB_ENTRY_SIZE;
            bool same_name = noble_npkg_streq((const char *)prev, (const char *)e);
            bool dup = is_fat
                ? (same_name && noble_npkg_streq((const char *)(prev + 80), (const char *)(e + 80)))
                : same_name;
            if (dup) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_DUPLICATE_SYMBOL));
                return false;
            }
        }
    }
    return true;
}

static NOBLE_NPKG_UNUSED bool noble_npkg_core_decode_sym_entry(
    const uint8_t *entry_bytes,
    noble_npkg_sym_t *sym_out) {
    if (entry_bytes == NULL || sym_out == NULL) {
        return false;
    }
    noble_npkg_memcpy(sym_out->name, entry_bytes, NOBLE_NPKG_SYM_NAME_MAX);
    sym_out->offset = noble_npkg_load_u32_le_(entry_bytes + 64);
    sym_out->size = noble_npkg_load_u32_le_(entry_bytes + 68);
    sym_out->stack_bound = noble_npkg_load_u32_le_(entry_bytes + 72);
    noble_npkg_memcpy(sym_out->isa, entry_bytes + 80, NOBLE_NPKG_SYM_ISA_MAX);
    return true;
}

static NOBLE_NPKG_UNUSED bool noble_npkg_core_read_sym(
    const noble_npkg_core_view_t *view,
    uint32_t index,
    noble_npkg_sym_t *sym_out) {
    if (view == NULL || !view->verified || sym_out == NULL ||
        view->symtab_bytes == NULL || index >= view->sym_count) {
        return false;
    }
    const uint8_t *e = view->symtab_bytes + (size_t)index * NOBLE_NPKG_SYMTAB_ENTRY_SIZE;
    return noble_npkg_core_decode_sym_entry(e, sym_out);
}

static NOBLE_NPKG_UNUSED bool noble_npkg_core_parse_and_verify(
    const uint8_t *buf,
    size_t len,
    noble_npkg_core_view_t *out,
    const char **err_out) {
    if (out != NULL) {
        noble_npkg_memset(out, 0, sizeof(*out));
    }
    if (buf == NULL || out == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
#ifdef NOBLE_NPKG_CORE_VERUS_BAREMETAL_ABI_ACTIVE
    noble_npkg_verify_out_t abi_out;
    noble_npkg_memset(&abi_out, 0, sizeof(abi_out));
    int32_t abi_rc = noble_baremetal_verify_npkg_abi(buf, len, &abi_out);
    if (abi_rc != NOBLE_ABI_OK) {
        noble_npkg_set_err_(err_out, noble_verify_abi_status_code(abi_rc));
        return false;
    }
    noble_npkg_header_t hdr;
    noble_npkg_memset(&hdr, 0, sizeof(hdr));
    hdr.version = abi_out.version;
    hdr.flags = abi_out.flags;
    noble_npkg_memcpy(hdr.spec_id, abi_out.spec_id, 32);
    noble_npkg_memcpy(hdr.contract_id, abi_out.contract_id, 32);
    noble_npkg_memcpy(hdr.abi_id, abi_out.abi_id, 32);
    noble_npkg_memcpy(hdr.artifact_blake3, abi_out.artifact_blake3, 32);
    hdr.symtab_off = abi_out.symtab_off;
    hdr.symtab_count = abi_out.sym_count;
    hdr.symtab_entry_size = NOBLE_NPKG_SYMTAB_ENTRY_SIZE;
    hdr.metadata_off = abi_out.metadata_off;
    hdr.metadata_len = abi_out.metadata_len;
    hdr.payload_off = abi_out.payload_off;
    hdr.payload_len = abi_out.payload_len;
    hdr.exec_text_off = abi_out.exec_text_off;
    hdr.exec_text_len = abi_out.exec_text_len;
    hdr.witness_off = abi_out.witness_off;
    hdr.witness_len = abi_out.witness_len;
    hdr.approval_off = abi_out.approval_off;
    hdr.approval_len = abi_out.approval_len;
    hdr.total_file_len = abi_out.total_file_len;
    hdr.reserved_zero = 0ULL;
    noble_npkg_memcpy(hdr.symtab_blake3, buf + 256, 32);
    noble_npkg_memcpy(hdr.metadata_blake3, buf + 288, 32);
    noble_npkg_memcpy(hdr.payload_blake3, buf + 320, 32);
    noble_npkg_memcpy(hdr.exec_text_blake3, abi_out.exec_text_blake3, 32);
    noble_npkg_memcpy(hdr.witness_blake3, buf + 384, 32);
    noble_npkg_memcpy(hdr.approval_blake3, buf + 416, 32);
    noble_npkg_memcpy(hdr.header_blake3, buf + 480, 32);
    noble_npkg_memcpy(out->npkg_blake3, abi_out.npkg_blake3, 32);
    out->header = hdr;
    out->buf = buf;
    out->buf_len = len;
    out->symtab_bytes = (hdr.symtab_count > 0u) ? (buf + (size_t)hdr.symtab_off) : NULL;
    out->sym_count = hdr.symtab_count;
    out->exec_text_bytes = (hdr.exec_text_len > 0u) ? (buf + (size_t)hdr.exec_text_off) : NULL;
    out->exec_text_len = (size_t)hdr.exec_text_len;
    out->verified = true;
    return true;
#else
    if ((uint64_t)len < (uint64_t)NOBLE_NPKG_HEADER_SIZE) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_TOO_SHORT));
        return false;
    }
    if ((uint64_t)len > NOBLE_NPKG_MAX_FILE_BYTES) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_TOO_LARGE));
        return false;
    }

    noble_npkg_header_t hdr;
    noble_npkg_memset(&hdr, 0, sizeof(hdr));
    if (!noble_npkg_core_parse_header(buf, (uint64_t)len, &hdr, err_out)) {
        return false;
    }

    uint64_t sym_len = (uint64_t)hdr.symtab_count * (uint64_t)hdr.symtab_entry_size;
    noble_npkg_span_ spans[8];
    size_t nspans = 0;
    uint64_t header_total = (hdr.version == NOBLE_NPKG_VERSION_V3)
        ? (uint64_t)NOBLE_NPKG_V3_TOTAL_HEADER_SIZE
        : (uint64_t)NOBLE_NPKG_HEADER_SIZE;
    if ((uint64_t)len < header_total) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_TOO_SHORT));
        return false;
    }
    spans[nspans].start = 0;
    spans[nspans].end = header_total;
    nspans++;

    uint64_t proof_table_off = 0ULL;
    uint64_t proof_table_len = 0ULL;
    uint8_t proof_table_blake3[32];
    noble_npkg_memset(proof_table_blake3, 0, sizeof(proof_table_blake3));
    if (hdr.version == NOBLE_NPKG_VERSION_V3) {
        static const uint8_t ext_dom[25] = "noble-npkg-v3-ext-hdr/v1";
        uint8_t ext_msg[25 + NOBLE_NPKG_V3_EXT_HEADER_SIZE];
        noble_npkg_memcpy(ext_msg, ext_dom, 25);
        noble_npkg_memcpy(ext_msg + 25, buf + NOBLE_NPKG_HEADER_SIZE, NOBLE_NPKG_V3_EXT_HEADER_SIZE);
        uint8_t ext_b3[32];
        noble_npkg_blake3(ext_msg, sizeof(ext_msg), ext_b3);
        if (noble_npkg_memcmp_ct(ext_b3, hdr.padding_zero, 32) != 0) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_HEADER_HASH_MISMATCH));
            return false;
        }
        proof_table_off = noble_npkg_load_u64_le_(buf + 512);
        proof_table_len = noble_npkg_load_u64_le_(buf + 520);
        uint32_t v3_reserved_zero = noble_npkg_load_u32_le_(buf + 540);
        noble_npkg_memcpy(proof_table_blake3, buf + 544, 32);
        if (v3_reserved_zero != 0u || proof_table_len == 0ULL) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NONZERO_RESERVED));
            return false;
        }
        noble_npkg_span_ pt_sp;
        if (!noble_npkg_checked_span_(proof_table_off, proof_table_len, (uint64_t)len, &pt_sp)) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_SECTION_OOB));
            return false;
        }
        spans[nspans++] = pt_sp;
    }

    const uint64_t offs[6] = {
        hdr.symtab_off, hdr.metadata_off, hdr.exec_text_off,
        hdr.payload_off, hdr.witness_off, hdr.approval_off
    };
    const uint64_t lens[6] = {
        sym_len, hdr.metadata_len, hdr.exec_text_len,
        hdr.payload_len, hdr.witness_len, hdr.approval_len
    };
    const uint8_t *expected_hashes[6] = {
        hdr.symtab_blake3, hdr.metadata_blake3, hdr.exec_text_blake3,
        hdr.payload_blake3, hdr.witness_blake3, hdr.approval_blake3
    };
    static const noble_npkg_err_t hash_errs[6] = {
        NOBLE_NPKG_ERR_SYMTAB_HASH_MISMATCH,
        NOBLE_NPKG_ERR_METADATA_HASH_MISMATCH,
        NOBLE_NPKG_ERR_EXEC_TEXT_HASH_MISMATCH,
        NOBLE_NPKG_ERR_PAYLOAD_HASH_MISMATCH,
        NOBLE_NPKG_ERR_WITNESS_HASH_MISMATCH,
        NOBLE_NPKG_ERR_APPROVAL_HASH_MISMATCH
    };

    for (size_t i = 0; i < 6; ++i) {
        noble_npkg_span_ sp;
        if (!noble_npkg_checked_span_(offs[i], lens[i], (uint64_t)len, &sp)) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_SECTION_OOB));
            return false;
        }
        if (lens[i] > 0) {
            spans[nspans++] = sp;
        }
    }

    noble_npkg_sort_spans_(spans, nspans);
    uint64_t cursor = 0;
    for (size_t i = 0; i < nspans; ++i) {
        if (spans[i].start < cursor) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_OVERLAP));
            return false;
        }
        for (uint64_t p = cursor; p < spans[i].start; ++p) {
            if (buf[(size_t)p] != 0u) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_PADDING_TAMPER));
                return false;
            }
        }
        cursor = spans[i].end;
    }
    for (uint64_t p = cursor; p < (uint64_t)len; ++p) {
        if (buf[(size_t)p] != 0u) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_PADDING_TAMPER));
            return false;
        }
    }

    for (size_t i = 0; i < 6; ++i) {
        uint8_t digest[32];
        const uint8_t *ptr = (lens[i] > 0) ? (buf + (size_t)offs[i]) : (const uint8_t *)"";
        noble_npkg_blake3(ptr, (size_t)lens[i], digest);
        if (noble_npkg_memcmp_ct(digest, expected_hashes[i], 32) != 0) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(hash_errs[i]));
            return false;
        }
    }
    if (hdr.version == NOBLE_NPKG_VERSION_V3) {
        uint8_t pt_digest[32];
        noble_npkg_blake3(buf + (size_t)proof_table_off, (size_t)proof_table_len, pt_digest);
        if (noble_npkg_memcmp_ct(pt_digest, proof_table_blake3, 32) != 0) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_WITNESS_HASH_MISMATCH));
            return false;
        }
    }

    const uint8_t *sym_ptr = (sym_len > 0) ? (buf + (size_t)hdr.symtab_off) : NULL;
    if (!noble_npkg_core_validate_symtab(sym_ptr, hdr.symtab_count, hdr.exec_text_len, hdr.flags, err_out)) {
        return false;
    }

    if ((hdr.flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) != 0u) {
        const uint8_t *payload = buf + (size_t)hdr.payload_off;
        uint64_t plen = hdr.payload_len;
        if (plen < NOBLE_NPKG_NFAT_HEADER_SIZE ||
            noble_npkg_memcmp_ct(payload, noble_npkg_nfat_magic_, 8) != 0) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_INVALID_FAT));
            return false;
        }
        uint32_t scount = noble_npkg_load_u32_le_(payload + 8);
        uint32_t srsv = noble_npkg_load_u32_le_(payload + 12);
        if (srsv != 0u || scount == 0u || scount > NOBLE_NPKG_MAX_ISA_SLICES) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_INVALID_FAT));
            return false;
        }
        uint64_t dir_end = (uint64_t)NOBLE_NPKG_NFAT_HEADER_SIZE +
            (uint64_t)scount * (uint64_t)NOBLE_NPKG_NFAT_SLICE_REC_SIZE;
        if (dir_end > plen) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_INVALID_FAT));
            return false;
        }
        uint32_t seen_isa_mask = 0u;
        uint64_t prev_end = dir_end;
        for (uint32_t s = 0; s < scount; ++s) {
            const uint8_t *rec = payload + (size_t)NOBLE_NPKG_NFAT_HEADER_SIZE +
                (size_t)s * (size_t)NOBLE_NPKG_NFAT_SLICE_REC_SIZE;
            uint32_t wire_id = noble_npkg_load_u32_le_(rec);
            uint32_t rsv0 = noble_npkg_load_u32_le_(rec + 4);
            uint64_t sl_off = noble_npkg_load_u64_le_(rec + 8);
            uint64_t sl_len = noble_npkg_load_u64_le_(rec + 16);
            uint64_t rsv1 = noble_npkg_load_u64_le_(rec + 24);
            const uint8_t *sl_b3 = rec + 32;
            if (rsv0 != 0u || rsv1 != 0ULL) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_INVALID_FAT));
                return false;
            }
            if (wire_id < 1u || wire_id > 6u) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_UNKNOWN_ISA));
                return false;
            }
            uint32_t bit = 1u << wire_id;
            if ((seen_isa_mask & bit) != 0u) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_DUPLICATE_ISA));
                return false;
            }
            seen_isa_mask |= bit;
            if (sl_len == 0u || sl_off < dir_end || sl_off > plen || sl_len > plen - sl_off) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_SECTION_OOB));
                return false;
            }
            if ((sl_off & 7ULL) != 0ULL) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_UNALIGNED_PAYLOAD));
                return false;
            }
            if (sl_off < prev_end) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_OVERLAP));
                return false;
            }
            for (uint64_t p = prev_end; p < sl_off; ++p) {
                if (payload[(size_t)p] != 0u) {
                    noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_PADDING_TAMPER));
                    return false;
                }
            }
            uint8_t sl_digest[32];
            noble_npkg_blake3(payload + (size_t)sl_off, (size_t)sl_len, sl_digest);
            if (noble_npkg_memcmp_ct(sl_digest, sl_b3, 32u) != 0) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_SLICE_HASH_MISMATCH));
                return false;
            }
            prev_end = sl_off + sl_len;
        }
        for (uint64_t p = prev_end; p < plen; ++p) {
            if (payload[(size_t)p] != 0u) {
                noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_PADDING_TAMPER));
                return false;
            }
        }
    }

    noble_npkg_blake3(buf, len, out->npkg_blake3);
    out->header = hdr;
    out->buf = buf;
    out->buf_len = len;
    out->symtab_bytes = sym_ptr;
    out->sym_count = hdr.symtab_count;
    out->exec_text_bytes = (hdr.exec_text_len > 0) ? (buf + (size_t)hdr.exec_text_off) : NULL;
    out->exec_text_len = (size_t)hdr.exec_text_len;
    out->verified = true;
    return true;
#endif
}

/* =========================================================================
 * 5. Freestanding Multi-ISA Capability Matching & Symbol Lookup
 * ========================================================================= */

static NOBLE_NPKG_UNUSED uint32_t noble_npkg_isa_required_caps(const char *isa_str) {
    if (isa_str == NULL || isa_str[0] == '\0') {
        return 0u;
    }
    if (noble_npkg_streq(isa_str, "x86_64-avx512vl")) {
        return NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL;
    }
    if (noble_npkg_streq(isa_str, "x86_64-avx2")) {
        return NOBLE_NPKG_ISA_X86_64_BASELINE | NOBLE_NPKG_ISA_X86_64_AVX2;
    }
    if (noble_npkg_streq(isa_str, "x86_64-baseline") || noble_npkg_streq(isa_str, "x86_64")) {
        return NOBLE_NPKG_ISA_X86_64_BASELINE;
    }
    if (noble_npkg_streq(isa_str, "aarch64-neon") || noble_npkg_streq(isa_str, "aarch64+neon") ||
        noble_npkg_streq(isa_str, "aarch64")) {
        return NOBLE_NPKG_ISA_AARCH64_NEON;
    }
    if (noble_npkg_streq(isa_str, "wasm32")) {
        return NOBLE_NPKG_ISA_WASM32;
    }
    if (noble_npkg_streq(isa_str, "riscv64")) {
        return NOBLE_NPKG_ISA_RISCV64;
    }
    if (noble_npkg_starts_with_(isa_str, "riscv64+", 8u)) {
        const char *p = isa_str + 8;
        while (*p != '\0') {
            const char *sep = noble_npkg_strchr_(p, '+');
            size_t tok_len = (sep != NULL) ? (size_t)(sep - p) : noble_npkg_strlen_(p);
            if (tok_len == 0) {
                return 0u;
            }
            if (!(noble_npkg_tok_eq_(p, tok_len, "im", 2u) ||
                  noble_npkg_tok_eq_(p, tok_len, "ima", 3u) ||
                  noble_npkg_tok_eq_(p, tok_len, "imafdc", 6u) ||
                  noble_npkg_tok_eq_(p, tok_len, "gc", 2u) ||
                  noble_npkg_tok_eq_(p, tok_len, "m", 1u) ||
                  noble_npkg_tok_eq_(p, tok_len, "a", 1u) ||
                  noble_npkg_tok_eq_(p, tok_len, "f", 1u) ||
                  noble_npkg_tok_eq_(p, tok_len, "d", 1u) ||
                  noble_npkg_tok_eq_(p, tok_len, "c", 1u))) {
                return 0u;
            }
            if (sep == NULL) {
                break;
            }
            p = sep + 1;
        }
        return NOBLE_NPKG_ISA_RISCV64;
    }
    /* Legacy v1 x86_64+feat1+feat2 feature string compatibility (strict token allowlist). */
    if (noble_npkg_starts_with_(isa_str, "x86_64+", 7u)) {
        uint32_t req = NOBLE_NPKG_ISA_X86_64_BASELINE;
        const char *p = isa_str + 7;
        while (*p != '\0') {
            const char *sep = noble_npkg_strchr_(p, '+');
            size_t tok_len = (sep != NULL) ? (size_t)(sep - p) : noble_npkg_strlen_(p);
            if (tok_len == 0) {
                return 0u;
            }
            if (noble_npkg_tok_eq_(p, tok_len, "avx512f", 7u) ||
                noble_npkg_tok_eq_(p, tok_len, "avx512vl", 8u)) {
                req |= NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL;
            } else if (noble_npkg_tok_eq_(p, tok_len, "avx512bw", 8u)) {
                req |= NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL
                     | NOBLE_NPKG_ISA_X86_64_AVX512BW;
            } else if (noble_npkg_tok_eq_(p, tok_len, "avx512dq", 8u)) {
                req |= NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_AVX512VL
                     | NOBLE_NPKG_ISA_X86_64_AVX512DQ;
            } else if (noble_npkg_tok_eq_(p, tok_len, "avx2", 4u) ||
                       noble_npkg_tok_eq_(p, tok_len, "bmi1", 4u)) {
                req |= NOBLE_NPKG_ISA_X86_64_AVX2;
            } else if (noble_npkg_tok_eq_(p, tok_len, "bmi2", 4u)) {
                req |= NOBLE_NPKG_ISA_X86_64_AVX2 | NOBLE_NPKG_ISA_X86_64_BMI2;
            } else if (noble_npkg_tok_eq_(p, tok_len, "fma", 3u)) {
                req |= NOBLE_NPKG_ISA_X86_64_FMA;
            } else if (noble_npkg_tok_eq_(p, tok_len, "sse4.1", 6u)) {
                req |= NOBLE_NPKG_ISA_X86_64_SSE4_1;
            } else if (noble_npkg_tok_eq_(p, tok_len, "sse4.2", 6u)) {
                req |= NOBLE_NPKG_ISA_X86_64_SSE4_1 | NOBLE_NPKG_ISA_X86_64_SSE4_2;
            } else if (noble_npkg_tok_eq_(p, tok_len, "sse2", 4u) ||
                       noble_npkg_tok_eq_(p, tok_len, "baseline", 8u)) {
                /* baseline x86_64 */
            } else {
                return 0u;
            }
            if (sep == NULL) {
                break;
            }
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
    if ((req_caps & NOBLE_NPKG_ISA_RISCV64) != 0u) return 100;
    if ((req_caps & NOBLE_NPKG_ISA_WASM32) != 0u) return 50;
    return -1;
}

static NOBLE_NPKG_UNUSED bool noble_npkg_core_select_slice(
    const noble_npkg_core_view_t *view,
    const char *symbol_name,
    uint32_t host_isa_caps,
    noble_npkg_sym_t *sym_out,
    const char **err_out) {
    if (view == NULL || !view->verified || symbol_name == NULL || sym_out == NULL ||
        view->symtab_bytes == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    bool saw_symbol = false;
    const uint8_t *best_entry = NULL;
    int best_prio = -1;
    for (uint32_t i = 0; i < view->sym_count; ++i) {
        const uint8_t *e = view->symtab_bytes + (size_t)i * NOBLE_NPKG_SYMTAB_ENTRY_SIZE;
        if (!noble_npkg_streq((const char *)e, symbol_name)) {
            continue;
        }
        saw_symbol = true;
        uint32_t req = noble_npkg_isa_required_caps((const char *)(e + 80));
        if (req == 0u || (host_isa_caps & req) != req) {
            continue;
        }
        int prio = noble_npkg_isa_priority(req);
        if (prio > best_prio) {
            best_prio = prio;
            best_entry = e;
        }
    }
    if (best_entry == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(
            saw_symbol ? NOBLE_NPKG_ERR_NO_COMPATIBLE_ISA : NOBLE_NPKG_ERR_SYMBOL_NOT_FOUND));
        return false;
    }
    noble_npkg_core_decode_sym_entry(best_entry, sym_out);
    return true;
}

static NOBLE_NPKG_UNUSED bool noble_npkg_core_find_symbol(
    const noble_npkg_core_view_t *view,
    const char *symbol_name,
    uint32_t host_isa_caps,
    noble_npkg_sym_t *sym_out,
    uint64_t *exec_offset_out,
    const char **err_out) {
    if (view == NULL || !view->verified || symbol_name == NULL || view->symtab_bytes == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    noble_npkg_sym_t found;
    noble_npkg_memset(&found, 0, sizeof(found));

    if ((view->header.flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) != 0u || host_isa_caps != 0u) {
        if (!noble_npkg_core_select_slice(view, symbol_name, host_isa_caps, &found, err_out)) {
            return false;
        }
    } else {
        bool matched = false;
        for (uint32_t i = 0; i < view->sym_count; ++i) {
            const uint8_t *e = view->symtab_bytes + (size_t)i * NOBLE_NPKG_SYMTAB_ENTRY_SIZE;
            if (noble_npkg_streq((const char *)e, symbol_name)) {
                noble_npkg_core_decode_sym_entry(e, &found);
                matched = true;
                break;
            }
        }
        if (!matched) {
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_SYMBOL_NOT_FOUND));
            return false;
        }
    }

    if (sym_out != NULL) {
        *sym_out = found;
    }
    if (exec_offset_out != NULL) {
        *exec_offset_out = (uint64_t)found.offset;
    }
    return true;
}

/* =========================================================================
 * 6. Hexagonal Host Port Buffer Loader (Zero POSIX, Fail-Closed Before RX)
 * ========================================================================= */

static NOBLE_NPKG_UNUSED bool noble_npkg_open_from_buffer_with_port(
    const uint8_t *buf,
    size_t len,
    const noble_npkg_host_port_t *port,
    noble_npkg_loaded_t *out,
    const char **err_out) {
    if (out != NULL) {
        noble_npkg_memset(out, 0, sizeof(*out));
    }
    if (buf == NULL || port == NULL || out == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    if (port->map_rx == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_PORT));
        return false;
    }

    noble_npkg_core_view_t view;
    if (!noble_npkg_core_parse_and_verify(buf, len, &view, err_out)) {
        return false;
    }
    if (view.exec_text_bytes == NULL || view.exec_text_len == 0) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NO_EXEC_TEXT));
        return false;
    }

    const char *port_err = NULL;
    void *rx = port->map_rx(port->ctx, view.exec_text_bytes, view.exec_text_len, &port_err);
    if (rx == NULL) {
        noble_npkg_set_err_(err_out,
            (port_err != NULL) ? port_err : noble_npkg_err_str(NOBLE_NPKG_ERR_MAP_RX_FAILED));
        return false;
    }

    out->view = view;
    out->exec_base = rx;
    out->exec_len = view.exec_text_len;
    out->port = *port;
    out->host_isa_caps = (port->detect_cpu_caps != NULL) ? port->detect_cpu_caps(port->ctx) : 0u;
    out->is_open = true;
    return true;
}

static NOBLE_NPKG_UNUSED void *noble_npkg_loaded_lookup_for_isa(
    const noble_npkg_loaded_t *loaded,
    const char *symbol_name,
    uint32_t host_isa_caps,
    noble_npkg_sym_t *sym_out,
    const char **err_out) {
    if (loaded == NULL || !loaded->is_open || loaded->exec_base == NULL || symbol_name == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return NULL;
    }
    uint64_t exec_off = 0;
    if (!noble_npkg_core_find_symbol(&loaded->view, symbol_name, host_isa_caps, sym_out, &exec_off, err_out)) {
        return NULL;
    }
    if (exec_off >= (uint64_t)loaded->exec_len) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_BAD_SYMBOL_BOUNDS));
        return NULL;
    }
    return (uint8_t *)loaded->exec_base + (size_t)exec_off;
}

static NOBLE_NPKG_UNUSED void *noble_npkg_loaded_lookup(
    const noble_npkg_loaded_t *loaded,
    const char *symbol_name,
    noble_npkg_sym_t *sym_out,
    const char **err_out) {
    if (loaded == NULL) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return NULL;
    }
    return noble_npkg_loaded_lookup_for_isa(loaded, symbol_name, loaded->host_isa_caps, sym_out, err_out);
}

static NOBLE_NPKG_UNUSED void noble_npkg_close_with_port(noble_npkg_loaded_t *loaded) {
    if (loaded == NULL) {
        return;
    }
    if (loaded->is_open && loaded->exec_base != NULL && loaded->port.unmap_rx != NULL) {
        loaded->port.unmap_rx(loaded->port.ctx, loaded->exec_base, loaded->exec_len);
    }
    noble_npkg_memset(loaded, 0, sizeof(*loaded));
}

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_NPKG_CORE_H */
