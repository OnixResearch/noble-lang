/*
 * nld1_stage0_check.c - Minimal M2-Planet-Compatible ISO C89 Independent Verifier
 *
 * Strictly pure ISO C89 (-std=c89 -Wall -Wextra -Werror -pedantic):
 *   - Zero dynamic allocation (no malloc/calloc/realloc/free)
 *   - Zero recursion (strictly bounded iterative loops and static worklists)
 *   - Zero external dependencies
 *   - Freestanding core compiles with -ffreestanding -nostdlib -DSTAGE0_FREESTANDING
 *     (zero libc / POSIX headers in core verification routines)
 *
 * Subsystems:
 *   1. Freestanding byte, u64, constant-time, UTF-8, and hex primitives
 *   2. Standalone BLAKE3-256 (matching crates/noble-pcc-elf-core/src/blake3_core.rs)
 *   3. Standalone FIPS 202 Keccak-f[1600], SHA3-384/512, SHAKE256 + SP 800-208
 *      LMOTS_SHAKE_N32_W8 / LMS_SHAKE_M32_H5 & H10 / 2-level HSS verification
 *      (matching crates/noble-pcc-elf-core/src/pqc_lms_core.rs)
 *   4. Strict .npkg v1/v2 + NFAT multi-ISA + ELF64 PT_LOAD W^X + keyless/LMS/HSS
 *      verifier (matching npkg_header_core.rs & npkg_core.rs)
 *   5. Strict NLD1 binary Merkle-delta wire parser + pinned base closure +
 *      permitted-axiom subset (propext / Classical.choice / Quot.sound) +
 *      structural DAG & Def/Thm/Opaque acyclicity verifier
 *   6. Minimal CLI entrypoint (excluded under -DSTAGE0_NO_MAIN / -DSTAGE0_FREESTANDING)
 */

#include "nld1_stage0_check.h"

/* =========================================================================
 * 1. Freestanding Byte, u64, Constant-Time, UTF-8 & Hex Primitives
 * ========================================================================= */

static void s0_memcpy(s0_u8 *dst, const s0_u8 *src, s0_usize n) {
    s0_usize i;
    for (i = 0; i < n; i++) {
        dst[i] = src[i];
    }
}

static void s0_memset(s0_u8 *dst, s0_u8 val, s0_usize n) {
    s0_usize i;
    for (i = 0; i < n; i++) {
        dst[i] = val;
    }
}

static int s0_memeq(const s0_u8 *a, const s0_u8 *b, s0_usize n) {
    s0_usize i;
    for (i = 0; i < n; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static s0_usize s0_cstrlen(const char *s) {
    s0_usize n = 0;
    while (s[n] != '\0') {
        n++;
    }
    return n;
}

static int s0_cstreq(const char *a, const char *b) {
    s0_usize i = 0;
    while (a[i] != '\0' && b[i] != '\0') {
        if (a[i] != b[i]) {
            return 0;
        }
        i++;
    }
    return (a[i] == '\0' && b[i] == '\0') ? 1 : 0;
}

int s0_ct_eq(const s0_u8 *a, const s0_u8 *b, s0_usize len) {
    s0_u8 diff = 0u;
    s0_usize i;
    for (i = 0; i < len; i++) {
        diff = (s0_u8)(diff | (s0_u8)(a[i] ^ b[i]));
    }
    return (diff == 0u) ? 1 : 0;
}

int s0_ct_eq_32(const s0_u8 a[32], const s0_u8 b[32]) {
    return s0_ct_eq(a, b, 32u);
}

static s0_u64 s0_u64_make(s0_u32 lo, s0_u32 hi) {
    s0_u64 r;
    r.lo = lo;
    r.hi = hi;
    return r;
}

static s0_u64 s0_u64_from_u32(s0_u32 v) {
    s0_u64 r;
    r.lo = v;
    r.hi = 0u;
    return r;
}

static s0_u64 s0_u64_from_usize(s0_usize v) {
    s0_u64 r;
    r.lo = (s0_u32)(v & 0xffffffffUL);
    r.hi = (s0_u32)((v >> 16) >> 16);
    return r;
}

static int s0_u64_to_usize_checked(s0_u64 v, s0_usize *out) {
    if (sizeof(s0_usize) < 8) {
        if (v.hi != 0u) {
            return 0;
        }
        *out = (s0_usize)v.lo;
        return 1;
    }
    *out = (((s0_usize)v.hi << 16) << 16) | (s0_usize)v.lo;
    return 1;
}

static int s0_u64_is_zero(s0_u64 v) {
    return (v.lo == 0u && v.hi == 0u) ? 1 : 0;
}

static int s0_u64_eq(s0_u64 a, s0_u64 b) {
    return (a.lo == b.lo && a.hi == b.hi) ? 1 : 0;
}

static int s0_u64_lt(s0_u64 a, s0_u64 b) {
    if (a.hi != b.hi) {
        return (a.hi < b.hi) ? 1 : 0;
    }
    return (a.lo < b.lo) ? 1 : 0;
}

static int s0_u64_gt(s0_u64 a, s0_u64 b) {
    return s0_u64_lt(b, a);
}

static int s0_u64_add_checked(s0_u64 a, s0_u64 b, s0_u64 *out) {
    s0_u32 lo = a.lo + b.lo;
    s0_u32 carry = (lo < a.lo) ? 1u : 0u;
    s0_u32 hi_tmp = a.hi + b.hi;
    s0_u32 hi;
    if (hi_tmp < a.hi) {
        return 0;
    }
    hi = hi_tmp + carry;
    if (hi < hi_tmp) {
        return 0;
    }
    out->lo = lo;
    out->hi = hi;
    return 1;
}

static s0_u64 s0_u64_add_wrap(s0_u64 a, s0_u64 b) {
    s0_u64 r;
    s0_u32 carry;
    r.lo = a.lo + b.lo;
    carry = (r.lo < a.lo) ? 1u : 0u;
    r.hi = a.hi + b.hi + carry;
    return r;
}

static s0_u64 s0_u64_shr1(s0_u64 a) {
    s0_u64 r;
    r.lo = (a.lo >> 1) | ((a.hi & 1u) << 31);
    r.hi = a.hi >> 1;
    return r;
}

static s0_u64 s0_u64_xor(s0_u64 a, s0_u64 b) {
    s0_u64 r;
    r.lo = a.lo ^ b.lo;
    r.hi = a.hi ^ b.hi;
    return r;
}

static s0_u64 s0_u64_andnot(s0_u64 a, s0_u64 b) {
    /* (~a) & b */
    s0_u64 r;
    r.lo = (~a.lo) & b.lo;
    r.hi = (~a.hi) & b.hi;
    return r;
}

static s0_u64 s0_rotl64(s0_u64 x, unsigned int n) {
    s0_u64 r;
    unsigned int s;
    if (n == 0u) {
        return x;
    }
    if (n < 32u) {
        r.lo = (x.lo << n) | (x.hi >> (32u - n));
        r.hi = (x.hi << n) | (x.lo >> (32u - n));
        return r;
    }
    if (n == 32u) {
        r.lo = x.hi;
        r.hi = x.lo;
        return r;
    }
    s = n - 32u;
    r.lo = (x.hi << s) | (x.lo >> (32u - s));
    r.hi = (x.lo << s) | (x.hi >> (32u - s));
    return r;
}

static s0_u16 s0_read_u16_le(const s0_u8 *b, s0_usize off) {
    return (s0_u16)(((s0_u16)b[off]) | ((s0_u16)b[off + 1u] << 8));
}

static s0_u32 s0_read_u32_le(const s0_u8 *b, s0_usize off) {
    return ((s0_u32)b[off])
         | ((s0_u32)b[off + 1u] << 8)
         | ((s0_u32)b[off + 2u] << 16)
         | ((s0_u32)b[off + 3u] << 24);
}

static s0_u64 s0_read_u64_le(const s0_u8 *b, s0_usize off) {
    s0_u64 r;
    r.lo = s0_read_u32_le(b, off);
    r.hi = s0_read_u32_le(b, off + 4u);
    return r;
}

static s0_u32 s0_read_u32_be(const s0_u8 *b, s0_usize off) {
    return ((s0_u32)b[off] << 24)
         | ((s0_u32)b[off + 1u] << 16)
         | ((s0_u32)b[off + 2u] << 8)
         | ((s0_u32)b[off + 3u]);
}

static void s0_write_u32_le(s0_u8 out[4], s0_u32 v) {
    out[0] = (s0_u8)(v & 0xffu);
    out[1] = (s0_u8)((v >> 8) & 0xffu);
    out[2] = (s0_u8)((v >> 16) & 0xffu);
    out[3] = (s0_u8)((v >> 24) & 0xffu);
}

static void s0_write_u32_be(s0_u8 out[4], s0_u32 v) {
    out[0] = (s0_u8)((v >> 24) & 0xffu);
    out[1] = (s0_u8)((v >> 16) & 0xffu);
    out[2] = (s0_u8)((v >> 8) & 0xffu);
    out[3] = (s0_u8)(v & 0xffu);
}

static void s0_write_u16_be(s0_u8 out[2], s0_u16 v) {
    out[0] = (s0_u8)((v >> 8) & 0xffu);
    out[1] = (s0_u8)(v & 0xffu);
}

static void s0_write_u64_le(s0_u8 out[8], s0_u64 v) {
    s0_write_u32_le(out, v.lo);
    s0_write_u32_le(out + 4u, v.hi);
}

static int s0_hex_nibble(char c) {
    if (c >= '0' && c <= '9') {
        return (int)(c - '0');
    }
    if (c >= 'a' && c <= 'f') {
        return 10 + (int)(c - 'a');
    }
    if (c >= 'A' && c <= 'F') {
        return 10 + (int)(c - 'A');
    }
    return -1;
}

int s0_hex_decode(const char *hex, s0_usize hex_len, s0_u8 *out, s0_usize out_cap, s0_usize *out_len) {
    s0_usize i;
    s0_usize bytes;
    if (hex == 0 || out == 0) {
        return S0_ERR_NULL_ARG;
    }
    if ((hex_len & 1u) != 0u) {
        return S0_ERR_BAD_HEX;
    }
    bytes = hex_len / 2u;
    if (bytes > out_cap) {
        return S0_ERR_BAD_HEX;
    }
    for (i = 0; i < bytes; i++) {
        int hi = s0_hex_nibble(hex[i * 2u]);
        int lo = s0_hex_nibble(hex[i * 2u + 1u]);
        if (hi < 0 || lo < 0) {
            return S0_ERR_BAD_HEX;
        }
        out[i] = (s0_u8)((hi << 4) | lo);
    }
    if (out_len != 0) {
        *out_len = bytes;
    }
    return S0_OK;
}

int s0_hex_decode_32(const char *hex, s0_u8 out[32]) {
    s0_usize len;
    if (hex == 0 || out == 0) {
        return S0_ERR_NULL_ARG;
    }
    len = s0_cstrlen(hex);
    if (len != 64u) {
        return S0_ERR_BAD_HEX;
    }
    return s0_hex_decode(hex, 64u, out, 32u, 0);
}

void s0_hex_encode_32(const s0_u8 in[32], char out[65]) {
    static const char hex_digits[17] = "0123456789abcdef";
    s0_usize i;
    for (i = 0; i < 32u; i++) {
        out[i * 2u] = hex_digits[(in[i] >> 4) & 0x0fu];
        out[i * 2u + 1u] = hex_digits[in[i] & 0x0fu];
    }
    out[64] = '\0';
}

/* Strict RFC 3629 UTF-8 validator (rejects overlong, surrogates, > U+10FFFF). */
static int s0_is_valid_utf8(const s0_u8 *s, s0_usize len) {
    s0_usize i = 0;
    while (i < len) {
        s0_u8 b0 = s[i];
        if (b0 <= 0x7fu) {
            i += 1u;
        } else if (b0 >= 0xc2u && b0 <= 0xdfu) {
            if (i + 1u >= len) {
                return 0;
            }
            if ((s[i + 1u] & 0xc0u) != 0x80u) {
                return 0;
            }
            i += 2u;
        } else if (b0 == 0xe0u) {
            if (i + 2u >= len) {
                return 0;
            }
            if (s[i + 1u] < 0xa0u || s[i + 1u] > 0xbfu || (s[i + 2u] & 0xc0u) != 0x80u) {
                return 0;
            }
            i += 3u;
        } else if ((b0 >= 0xe1u && b0 <= 0xecu) || (b0 >= 0xeeu && b0 <= 0xefu)) {
            if (i + 2u >= len) {
                return 0;
            }
            if ((s[i + 1u] & 0xc0u) != 0x80u || (s[i + 2u] & 0xc0u) != 0x80u) {
                return 0;
            }
            i += 3u;
        } else if (b0 == 0xedu) {
            if (i + 2u >= len) {
                return 0;
            }
            if (s[i + 1u] < 0x80u || s[i + 1u] > 0x9fu || (s[i + 2u] & 0xc0u) != 0x80u) {
                return 0;
            }
            i += 3u;
        } else if (b0 == 0xf0u) {
            if (i + 3u >= len) {
                return 0;
            }
            if (s[i + 1u] < 0x90u || s[i + 1u] > 0xbfu
                || (s[i + 2u] & 0xc0u) != 0x80u
                || (s[i + 3u] & 0xc0u) != 0x80u) {
                return 0;
            }
            i += 4u;
        } else if (b0 >= 0xf1u && b0 <= 0xf3u) {
            if (i + 3u >= len) {
                return 0;
            }
            if ((s[i + 1u] & 0xc0u) != 0x80u
                || (s[i + 2u] & 0xc0u) != 0x80u
                || (s[i + 3u] & 0xc0u) != 0x80u) {
                return 0;
            }
            i += 4u;
        } else if (b0 == 0xf4u) {
            if (i + 3u >= len) {
                return 0;
            }
            if (s[i + 1u] < 0x80u || s[i + 1u] > 0x8fu
                || (s[i + 2u] & 0xc0u) != 0x80u
                || (s[i + 3u] & 0xc0u) != 0x80u) {
                return 0;
            }
            i += 4u;
        } else {
            return 0;
        }
    }
    return 1;
}

const char *s0_err_str(int err) {
    switch (err) {
        case S0_OK: return "OK";
        case S0_ERR_NULL_ARG: return "E_STAGE0_NULL_ARG";
        case S0_ERR_BAD_HEX: return "E_STAGE0_BAD_HEX";
        case S0_ERR_IO: return "E_STAGE0_IO";
        case S0_ERR_CLI_USAGE: return "E_STAGE0_CLI_USAGE";
        case S0_ERR_NPKG_TOO_SHORT: return "E_NPKG_CORE_TOO_SHORT";
        case S0_ERR_NPKG_TOO_LARGE: return "E_NPKG_CORE_TOO_LARGE";
        case S0_ERR_NPKG_BAD_MAGIC: return "E_NPKG_CORE_BAD_MAGIC";
        case S0_ERR_NPKG_BAD_VERSION: return "E_NPKG_CORE_BAD_VERSION";
        case S0_ERR_NPKG_UNKNOWN_FLAGS: return "E_NPKG_CORE_UNKNOWN_FLAGS";
        case S0_ERR_NPKG_NONZERO_RESERVED: return "E_NPKG_CORE_NONZERO_RESERVED";
        case S0_ERR_NPKG_FLAG_MISMATCH: return "E_NPKG_CORE_FLAG_MISMATCH";
        case S0_ERR_NPKG_LENGTH_MISMATCH: return "E_NPKG_CORE_LENGTH_MISMATCH";
        case S0_ERR_NPKG_HEADER_HASH_MISMATCH: return "E_NPKG_CORE_HEADER_HASH_MISMATCH";
        case S0_ERR_NPKG_BAD_SYMTAB: return "E_NPKG_CORE_BAD_SYMTAB";
        case S0_ERR_NPKG_SECTION_OOB: return "E_NPKG_CORE_SECTION_OOB";
        case S0_ERR_NPKG_UNALIGNED: return "E_NPKG_CORE_UNALIGNED";
        case S0_ERR_NPKG_OVERLAP: return "E_NPKG_CORE_OVERLAP";
        case S0_ERR_NPKG_PADDING_TAMPER: return "E_NPKG_CORE_PADDING_TAMPER";
        case S0_ERR_NPKG_SECTION_HASH_MISMATCH: return "E_NPKG_CORE_SECTION_HASH_MISMATCH";
        case S0_ERR_NPKG_ARTIFACT_HASH_MISMATCH: return "E_NPKG_CORE_ARTIFACT_HASH_MISMATCH";
        case S0_ERR_NPKG_BAD_SYMBOL: return "E_NPKG_CORE_BAD_SYMBOL";
        case S0_ERR_NPKG_SYMBOL_FORGED: return "E_NPKG_CORE_SYMBOL_FORGED";
        case S0_ERR_NPKG_DUPLICATE_SYMBOL: return "E_NPKG_CORE_DUPLICATE_SYMBOL";
        case S0_ERR_NPKG_UNKNOWN_ISA: return "E_NPKG_CORE_UNKNOWN_ISA";
        case S0_ERR_NPKG_INVALID_FAT: return "E_NPKG_CORE_INVALID_FAT";
        case S0_ERR_NPKG_DUPLICATE_ISA_PROFILE: return "E_NPKG_CORE_DUPLICATE_ISA_PROFILE";
        case S0_ERR_NPKG_SLICE_HASH_MISMATCH: return "E_NPKG_CORE_SLICE_HASH_MISMATCH";
        case S0_ERR_NPKG_SPEC_ID_MISMATCH: return "E_NPKG_CORE_SPEC_ID_MISMATCH";
        case S0_ERR_NPKG_EXEC_TEXT_HASH_MISMATCH: return "E_NPKG_CORE_EXEC_TEXT_HASH_MISMATCH";
        case S0_ERR_NPKG_LMS_SIGNATURE_INVALID: return "E_NPKG_CORE_LMS_SIGNATURE_INVALID";
        case S0_ERR_ELF_BAD_HEADER: return "E_ELF64_BAD_HEADER";
        case S0_ERR_ELF_WX_VIOLATION: return "E_ELF64_WX_VIOLATION";
        case S0_ERR_ELF_OOB: return "E_ELF64_OOB";
        case S0_ERR_ELF_OVERLAP: return "E_ELF64_OVERLAP";
        case S0_ERR_LMS_BAD_PUBKEY_LEN: return "E_LMS_BAD_PUBKEY_LEN";
        case S0_ERR_LMS_BAD_PUBKEY_TYPE: return "E_LMS_BAD_PUBKEY_TYPE";
        case S0_ERR_LMS_BAD_SIG_LEN: return "E_LMS_BAD_SIG_LEN";
        case S0_ERR_LMS_BAD_SIG_TYPE: return "E_LMS_BAD_SIG_TYPE";
        case S0_ERR_LMS_OOB_LEAF: return "E_LMS_OOB_LEAF";
        case S0_ERR_LMS_MSG_TOO_LONG: return "E_LMS_MSG_TOO_LONG";
        case S0_ERR_LMS_ROOT_MISMATCH: return "E_LMS_ROOT_MISMATCH";
        case S0_ERR_HSS_BAD_LEVELS: return "E_HSS_BAD_LEVELS";
        case S0_ERR_HSS_BAD_NSP: return "E_HSS_BAD_NSP";
        case S0_ERR_HSS_BAD_PUBKEY_LEN: return "E_HSS_BAD_PUBKEY_LEN";
        case S0_ERR_HSS_BAD_SIG_LEN: return "E_HSS_BAD_SIG_LEN";
        case S0_ERR_HSS_HEIGHT_MISMATCH: return "E_HSS_HEIGHT_MISMATCH";
        case S0_ERR_NLD1_WIRE_TOO_LARGE: return "E_DELTA_LIMIT_EXCEEDED";
        case S0_ERR_NLD1_TRUNCATED: return "E_DELTA_TRUNCATED";
        case S0_ERR_NLD1_BAD_MAGIC: return "E_DELTA_INVALID_MAGIC";
        case S0_ERR_NLD1_UNSUPPORTED_VERSION: return "E_DELTA_UNSUPPORTED_VERSION";
        case S0_ERR_NLD1_INVALID_FLAGS: return "E_DELTA_INVALID_FLAGS";
        case S0_ERR_NLD1_PAYLOAD_HASH_MISMATCH: return "E_DELTA_PAYLOAD_HASH_MISMATCH";
        case S0_ERR_NLD1_LIMIT_EXCEEDED: return "E_DELTA_LIMIT_EXCEEDED";
        case S0_ERR_NLD1_INVALID_TAG: return "E_DELTA_INVALID_TAG";
        case S0_ERR_NLD1_INVALID_UTF8: return "E_DELTA_INVALID_UTF8";
        case S0_ERR_NLD1_INVALID_INDEX: return "E_DELTA_INVALID_INDEX";
        case S0_ERR_NLD1_INVALID_NAT_LIT: return "E_DELTA_INVALID_NAT_LIT";
        case S0_ERR_NLD1_DUPLICATE_DECL: return "E_DELTA_DUPLICATE_DECL";
        case S0_ERR_NLD1_BASE_CLOSURE_MISMATCH: return "E_DELTA_BASE_CLOSURE_MISMATCH";
        case S0_ERR_NLD1_FORBIDDEN_AXIOM: return "E_DELTA_FORBIDDEN_AXIOM";
        case S0_ERR_NLD1_UNPINNED_NESTED: return "E_DELTA_UNPINNED_NESTED_INDUCTIVE";
        case S0_ERR_NLD1_DEPTH_EXCEEDED: return "E_DELTA_DEPTH_EXCEEDED";
        case S0_ERR_NLD1_TRAILING_BYTES: return "E_DELTA_TRAILING_BYTES";
        case S0_ERR_NLD1_DECL_CYCLE: return "E_KERNEL_CYCLIC_DECL";
        default: return "E_STAGE0_UNKNOWN";
    }
}

/* =========================================================================
 * 2. Standalone BLAKE3-256 (matching blake3_core.rs)
 * ========================================================================= */

static const s0_u32 S0_BLAKE3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

static s0_u32 s0_rotr32(s0_u32 x, unsigned int n) {
    return (x >> n) | (x << (32u - n));
}

static void s0_blake3_g(s0_u32 state[16], unsigned int a, unsigned int b,
                        unsigned int c, unsigned int d, s0_u32 mx, s0_u32 my) {
    state[a] = state[a] + state[b] + mx;
    state[d] = s0_rotr32(state[d] ^ state[a], 16u);
    state[c] = state[c] + state[d];
    state[b] = s0_rotr32(state[b] ^ state[c], 12u);
    state[a] = state[a] + state[b] + my;
    state[d] = s0_rotr32(state[d] ^ state[a], 8u);
    state[c] = state[c] + state[d];
    state[b] = s0_rotr32(state[b] ^ state[c], 7u);
}

static void s0_blake3_round(s0_u32 state[16], const s0_u32 m[16]) {
    s0_blake3_g(state, 0u, 4u, 8u, 12u, m[0], m[1]);
    s0_blake3_g(state, 1u, 5u, 9u, 13u, m[2], m[3]);
    s0_blake3_g(state, 2u, 6u, 10u, 14u, m[4], m[5]);
    s0_blake3_g(state, 3u, 7u, 11u, 15u, m[6], m[7]);
    s0_blake3_g(state, 0u, 5u, 10u, 15u, m[8], m[9]);
    s0_blake3_g(state, 1u, 6u, 11u, 12u, m[10], m[11]);
    s0_blake3_g(state, 2u, 7u, 8u, 13u, m[12], m[13]);
    s0_blake3_g(state, 3u, 4u, 9u, 14u, m[14], m[15]);
}

static void s0_blake3_permute(s0_u32 m[16]) {
    static const unsigned int perm[16] = {
        2u, 6u, 3u, 10u, 7u, 0u, 4u, 13u, 1u, 11u, 12u, 5u, 9u, 14u, 15u, 8u
    };
    s0_u32 tmp[16];
    unsigned int i;
    for (i = 0u; i < 16u; i++) {
        tmp[i] = m[perm[i]];
    }
    for (i = 0u; i < 16u; i++) {
        m[i] = tmp[i];
    }
}

static void s0_blake3_compress(
    const s0_u32 cv[8],
    const s0_u32 block_words[16],
    s0_u64 counter,
    s0_u32 block_len,
    s0_u32 flags,
    s0_u32 out[16]
) {
    s0_u32 state[16];
    s0_u32 m[16];
    unsigned int i;
    unsigned int r;

    for (i = 0u; i < 8u; i++) {
        state[i] = cv[i];
    }
    state[8]  = S0_BLAKE3_IV[0];
    state[9]  = S0_BLAKE3_IV[1];
    state[10] = S0_BLAKE3_IV[2];
    state[11] = S0_BLAKE3_IV[3];
    state[12] = counter.lo;
    state[13] = counter.hi;
    state[14] = block_len;
    state[15] = flags;

    for (i = 0u; i < 16u; i++) {
        m[i] = block_words[i];
    }

    for (r = 0u; r < 7u; r++) {
        s0_blake3_round(state, m);
        if (r < 6u) {
            s0_blake3_permute(m);
        }
    }

    for (i = 0u; i < 8u; i++) {
        out[i] = state[i] ^ state[i + 8u];
        out[i + 8u] = state[i + 8u] ^ cv[i];
    }
}

void s0_blake3_compress_bytes(
    const s0_u32 cv[8],
    const s0_u32 block_words[16],
    s0_u64 counter,
    s0_u32 block_len,
    s0_u32 flags,
    s0_u8 out[64]
) {
    s0_u32 words[16];
    unsigned int i;
    s0_blake3_compress(cv, block_words, counter, block_len, flags, words);
    for (i = 0u; i < 16u; i++) {
        s0_write_u32_le(out + i * 4u, words[i]);
    }
}

static void s0_blake3_words_from_le(const s0_u8 block[64], s0_u32 words[16]) {
    unsigned int i;
    for (i = 0u; i < 16u; i++) {
        words[i] = s0_read_u32_le(block, i * 4u);
    }
}

static void s0_blake3_output_root_bytes(
    const s0_u32 cv[8],
    const s0_u32 block_words[16],
    s0_u32 block_len,
    s0_u32 flags,
    s0_u8 out[32]
) {
    s0_u32 words[16];
    unsigned int i;
    s0_blake3_compress(cv, block_words, s0_u64_make(0u, 0u), block_len, flags | S0_BLAKE3_ROOT, words);
    for (i = 0u; i < 8u; i++) {
        s0_write_u32_le(out + i * 4u, words[i]);
    }
}

static void s0_blake3_parent_cv(
    const s0_u32 left[8],
    const s0_u32 right[8],
    const s0_u32 key_words[8],
    s0_u32 flags,
    s0_u32 out_cv[8]
) {
    s0_u32 block_words[16];
    s0_u32 out16[16];
    unsigned int i;
    for (i = 0u; i < 8u; i++) {
        block_words[i] = left[i];
        block_words[8u + i] = right[i];
    }
    s0_blake3_compress(key_words, block_words, s0_u64_make(0u, 0u),
                       S0_BLAKE3_BLOCK_LEN, S0_BLAKE3_PARENT | flags, out16);
    for (i = 0u; i < 8u; i++) {
        out_cv[i] = out16[i];
    }
}

static void s0_blake3_parent_root_bytes(
    const s0_u32 left[8],
    const s0_u32 right[8],
    const s0_u32 key_words[8],
    s0_u32 flags,
    s0_u8 out[32]
) {
    s0_u32 block_words[16];
    unsigned int i;
    for (i = 0u; i < 8u; i++) {
        block_words[i] = left[i];
        block_words[8u + i] = right[i];
    }
    s0_blake3_output_root_bytes(key_words, block_words, S0_BLAKE3_BLOCK_LEN,
                                S0_BLAKE3_PARENT | flags, out);
}

static void s0_blake3_chunk_init(s0_blake3_chunk_state *cs, const s0_u32 key_words[8],
                                 s0_u64 chunk_counter, s0_u32 flags) {
    unsigned int i;
    for (i = 0u; i < 8u; i++) {
        cs->chaining_value[i] = key_words[i];
    }
    cs->chunk_counter = chunk_counter;
    s0_memset(cs->block, 0u, S0_BLAKE3_BLOCK_LEN);
    cs->block_len = 0u;
    cs->blocks_compressed = 0u;
    cs->flags = flags;
}

static s0_usize s0_blake3_chunk_len(const s0_blake3_chunk_state *cs) {
    return (s0_usize)cs->blocks_compressed * (s0_usize)S0_BLAKE3_BLOCK_LEN + (s0_usize)cs->block_len;
}

static s0_u32 s0_blake3_chunk_start_flag(const s0_blake3_chunk_state *cs) {
    return (cs->blocks_compressed == 0u) ? S0_BLAKE3_CHUNK_START : 0u;
}

static void s0_blake3_chunk_update(s0_blake3_chunk_state *cs, const s0_u8 *input, s0_usize len) {
    s0_usize off = 0u;
    while (off < len) {
        s0_usize want;
        s0_usize rem;
        s0_usize take;
        if ((s0_usize)cs->block_len == S0_BLAKE3_BLOCK_LEN) {
            s0_u32 block_words[16];
            s0_u32 out16[16];
            unsigned int i;
            s0_blake3_words_from_le(cs->block, block_words);
            s0_blake3_compress(cs->chaining_value, block_words, cs->chunk_counter,
                               S0_BLAKE3_BLOCK_LEN,
                               cs->flags | s0_blake3_chunk_start_flag(cs), out16);
            for (i = 0u; i < 8u; i++) {
                cs->chaining_value[i] = out16[i];
            }
            cs->blocks_compressed = (s0_u8)(cs->blocks_compressed + 1u);
            s0_memset(cs->block, 0u, S0_BLAKE3_BLOCK_LEN);
            cs->block_len = 0u;
        }
        want = (s0_usize)S0_BLAKE3_BLOCK_LEN - (s0_usize)cs->block_len;
        rem = len - off;
        take = (want < rem) ? want : rem;
        s0_memcpy(cs->block + cs->block_len, input + off, take);
        cs->block_len = (s0_u8)(cs->block_len + (s0_u8)take);
        off += take;
    }
}

static void s0_blake3_chunk_cv(const s0_blake3_chunk_state *cs, s0_u32 out_cv[8]) {
    s0_u32 block_words[16];
    s0_u32 out16[16];
    unsigned int i;
    s0_blake3_words_from_le(cs->block, block_words);
    s0_blake3_compress(cs->chaining_value, block_words, cs->chunk_counter,
                       (s0_u32)cs->block_len,
                       cs->flags | s0_blake3_chunk_start_flag(cs) | S0_BLAKE3_CHUNK_END,
                       out16);
    for (i = 0u; i < 8u; i++) {
        out_cv[i] = out16[i];
    }
}

static void s0_blake3_chunk_root_bytes(const s0_blake3_chunk_state *cs, s0_u8 out[32]) {
    s0_u32 block_words[16];
    s0_blake3_words_from_le(cs->block, block_words);
    s0_blake3_output_root_bytes(cs->chaining_value, block_words, (s0_u32)cs->block_len,
                                cs->flags | s0_blake3_chunk_start_flag(cs) | S0_BLAKE3_CHUNK_END,
                                out);
}

void s0_blake3_init(s0_blake3_ctx *ctx) {
    unsigned int i;
    unsigned int j;
    s0_blake3_chunk_init(&ctx->chunk_state, S0_BLAKE3_IV, s0_u64_make(0u, 0u), 0u);
    for (i = 0u; i < 8u; i++) {
        ctx->key_words[i] = S0_BLAKE3_IV[i];
    }
    for (i = 0u; i < S0_BLAKE3_CV_STACK_CAP; i++) {
        for (j = 0u; j < 8u; j++) {
            ctx->cv_stack[i][j] = 0u;
        }
    }
    ctx->cv_stack_len = 0u;
    ctx->flags = 0u;
}

static void s0_blake3_add_chunk_cv(s0_blake3_ctx *ctx, const s0_u32 new_cv[8], s0_u64 total_chunks) {
    s0_u32 cv[8];
    unsigned int i;
    unsigned int steps = 0u;
    for (i = 0u; i < 8u; i++) {
        cv[i] = new_cv[i];
    }
    while ((total_chunks.lo & 1u) == 0u && ctx->cv_stack_len > 0u && steps < 64u) {
        s0_u32 parent_cv[8];
        ctx->cv_stack_len = (s0_u8)(ctx->cv_stack_len - 1u);
        s0_blake3_parent_cv(ctx->cv_stack[ctx->cv_stack_len], cv, ctx->key_words,
                            ctx->flags, parent_cv);
        for (i = 0u; i < 8u; i++) {
            cv[i] = parent_cv[i];
        }
        total_chunks = s0_u64_shr1(total_chunks);
        steps++;
    }
    if ((unsigned int)ctx->cv_stack_len < S0_BLAKE3_CV_STACK_CAP) {
        for (i = 0u; i < 8u; i++) {
            ctx->cv_stack[ctx->cv_stack_len][i] = cv[i];
        }
        ctx->cv_stack_len = (s0_u8)(ctx->cv_stack_len + 1u);
    }
}

void s0_blake3_update(s0_blake3_ctx *ctx, const s0_u8 *input, s0_usize len) {
    s0_usize off = 0u;
    while (off < len) {
        s0_usize want;
        s0_usize rem;
        s0_usize take;
        if (s0_blake3_chunk_len(&ctx->chunk_state) == S0_BLAKE3_CHUNK_LEN) {
            s0_u32 chunk_cv[8];
            s0_u64 next_chunks;
            s0_blake3_chunk_cv(&ctx->chunk_state, chunk_cv);
            next_chunks = s0_u64_add_wrap(ctx->chunk_state.chunk_counter, s0_u64_make(1u, 0u));
            s0_blake3_add_chunk_cv(ctx, chunk_cv, next_chunks);
            s0_blake3_chunk_init(&ctx->chunk_state, ctx->key_words, next_chunks, ctx->flags);
        }
        want = (s0_usize)S0_BLAKE3_CHUNK_LEN - s0_blake3_chunk_len(&ctx->chunk_state);
        rem = len - off;
        take = (want < rem) ? want : rem;
        s0_blake3_chunk_update(&ctx->chunk_state, input + off, take);
        off += take;
    }
}

void s0_blake3_final(const s0_blake3_ctx *ctx, s0_u8 out[32]) {
    unsigned int remaining = (unsigned int)ctx->cv_stack_len;
    s0_u32 right_cv[8];
    unsigned int i;
    if (remaining > S0_BLAKE3_CV_STACK_CAP) {
        remaining = S0_BLAKE3_CV_STACK_CAP;
    }
    if (remaining == 0u) {
        s0_blake3_chunk_root_bytes(&ctx->chunk_state, out);
        return;
    }
    s0_blake3_chunk_cv(&ctx->chunk_state, right_cv);
    while (remaining > 1u) {
        s0_u32 next_cv[8];
        remaining--;
        s0_blake3_parent_cv(ctx->cv_stack[remaining], right_cv, ctx->key_words,
                            ctx->flags, next_cv);
        for (i = 0u; i < 8u; i++) {
            right_cv[i] = next_cv[i];
        }
    }
    s0_blake3_parent_root_bytes(ctx->cv_stack[0], right_cv, ctx->key_words, ctx->flags, out);
}

void s0_blake3_256(const s0_u8 *data, s0_usize len, s0_u8 out[32]) {
    s0_blake3_ctx ctx;
    s0_blake3_init(&ctx);
    if (len > 0u && data != 0) {
        s0_blake3_update(&ctx, data, len);
    }
    s0_blake3_final(&ctx, out);
}

void s0_blake3_domain_framed(
    const s0_u8 *domain,
    s0_usize domain_len,
    const s0_u8 *payload,
    s0_usize payload_len,
    s0_u8 out[32]
) {
    s0_blake3_ctx ctx;
    s0_u8 nul = 0u;
    s0_u8 len_le[8];
    s0_blake3_init(&ctx);
    if (domain_len > 0u) {
        s0_blake3_update(&ctx, domain, domain_len);
    }
    s0_blake3_update(&ctx, &nul, 1u);
    s0_write_u64_le(len_le, s0_u64_from_usize(payload_len));
    s0_blake3_update(&ctx, len_le, 8u);
    if (payload_len > 0u) {
        s0_blake3_update(&ctx, payload, payload_len);
    }
    s0_blake3_final(&ctx, out);
}

/* =========================================================================
 * 3. Standalone FIPS 202 Keccak-f[1600], SHA3, SHAKE256 & SP 800-208 LMS/HSS
 * ========================================================================= */

static const s0_u64 S0_KECCAK_RC[24] = {
    { 0x00000001u, 0x00000000u }, { 0x00008082u, 0x00000000u },
    { 0x0000808au, 0x80000000u }, { 0x80008000u, 0x80000000u },
    { 0x0000808bu, 0x00000000u }, { 0x80000001u, 0x00000000u },
    { 0x80008081u, 0x80000000u }, { 0x00008009u, 0x80000000u },
    { 0x0000008au, 0x00000000u }, { 0x00000088u, 0x00000000u },
    { 0x80008009u, 0x00000000u }, { 0x8000000au, 0x00000000u },
    { 0x8000808bu, 0x00000000u }, { 0x0000008bu, 0x80000000u },
    { 0x00008089u, 0x80000000u }, { 0x00008003u, 0x80000000u },
    { 0x00008002u, 0x80000000u }, { 0x00000080u, 0x80000000u },
    { 0x0000800au, 0x00000000u }, { 0x8000000au, 0x80000000u },
    { 0x80008081u, 0x80000000u }, { 0x00008080u, 0x80000000u },
    { 0x80000001u, 0x00000000u }, { 0x80008008u, 0x80000000u }
};

void s0_keccak_f1600(s0_u64 st[25]) {
    unsigned int round;
    for (round = 0u; round < 24u; round++) {
        s0_u64 c[5];
        s0_u64 d[5];
        s0_u64 t[25];
        s0_u64 b[25];
        unsigned int i;

        for (i = 0u; i < 5u; i++) {
            c[i] = s0_u64_xor(
                s0_u64_xor(s0_u64_xor(st[i], st[i + 5u]), s0_u64_xor(st[i + 10u], st[i + 15u])),
                st[i + 20u]
            );
        }

        d[0] = s0_u64_xor(c[4], s0_rotl64(c[1], 1u));
        d[1] = s0_u64_xor(c[0], s0_rotl64(c[2], 1u));
        d[2] = s0_u64_xor(c[1], s0_rotl64(c[3], 1u));
        d[3] = s0_u64_xor(c[2], s0_rotl64(c[4], 1u));
        d[4] = s0_u64_xor(c[3], s0_rotl64(c[0], 1u));

        for (i = 0u; i < 25u; i++) {
            t[i] = s0_u64_xor(st[i], d[i % 5u]);
        }

        b[0]  = t[0];
        b[10] = s0_rotl64(t[1], 1u);
        b[20] = s0_rotl64(t[2], 62u);
        b[5]  = s0_rotl64(t[3], 28u);
        b[15] = s0_rotl64(t[4], 27u);
        b[16] = s0_rotl64(t[5], 36u);
        b[1]  = s0_rotl64(t[6], 44u);
        b[11] = s0_rotl64(t[7], 6u);
        b[21] = s0_rotl64(t[8], 55u);
        b[6]  = s0_rotl64(t[9], 20u);
        b[7]  = s0_rotl64(t[10], 3u);
        b[17] = s0_rotl64(t[11], 10u);
        b[2]  = s0_rotl64(t[12], 43u);
        b[12] = s0_rotl64(t[13], 25u);
        b[22] = s0_rotl64(t[14], 39u);
        b[23] = s0_rotl64(t[15], 41u);
        b[8]  = s0_rotl64(t[16], 45u);
        b[18] = s0_rotl64(t[17], 15u);
        b[3]  = s0_rotl64(t[18], 21u);
        b[13] = s0_rotl64(t[19], 8u);
        b[14] = s0_rotl64(t[20], 18u);
        b[24] = s0_rotl64(t[21], 2u);
        b[9]  = s0_rotl64(t[22], 61u);
        b[19] = s0_rotl64(t[23], 56u);
        b[4]  = s0_rotl64(t[24], 14u);

        for (i = 0u; i < 25u; i += 5u) {
            st[i + 0u] = s0_u64_xor(b[i + 0u], s0_u64_andnot(b[i + 1u], b[i + 2u]));
            st[i + 1u] = s0_u64_xor(b[i + 1u], s0_u64_andnot(b[i + 2u], b[i + 3u]));
            st[i + 2u] = s0_u64_xor(b[i + 2u], s0_u64_andnot(b[i + 3u], b[i + 4u]));
            st[i + 3u] = s0_u64_xor(b[i + 3u], s0_u64_andnot(b[i + 4u], b[i + 0u]));
            st[i + 4u] = s0_u64_xor(b[i + 4u], s0_u64_andnot(b[i + 0u], b[i + 1u]));
        }

        st[0] = s0_u64_xor(st[0], S0_KECCAK_RC[round]);
    }
}

static void s0_keccak_xor_byte(s0_u64 st[25], s0_usize pos, s0_u8 byte_val) {
    s0_usize lane = pos / 8u;
    unsigned int byte_in_lane = (unsigned int)(pos % 8u);
    if (byte_in_lane < 4u) {
        st[lane].lo ^= ((s0_u32)byte_val) << (byte_in_lane * 8u);
    } else {
        st[lane].hi ^= ((s0_u32)byte_val) << ((byte_in_lane - 4u) * 8u);
    }
}

static s0_u8 s0_keccak_read_byte(const s0_u64 st[25], s0_usize pos) {
    s0_usize lane = pos / 8u;
    unsigned int byte_in_lane = (unsigned int)(pos % 8u);
    if (byte_in_lane < 4u) {
        return (s0_u8)((st[lane].lo >> (byte_in_lane * 8u)) & 0xffu);
    }
    return (s0_u8)((st[lane].hi >> ((byte_in_lane - 4u) * 8u)) & 0xffu);
}

int s0_keccak_sponge(
    s0_usize rate,
    s0_u8 pad_byte,
    const s0_u8 *input,
    s0_usize input_len,
    s0_u8 *output,
    s0_usize output_len
) {
    s0_u64 st[25];
    s0_usize offset = 0u;
    s0_usize rem;
    s0_usize i;
    s0_usize out_off = 0u;

    if (rate == 0u || rate >= S0_KECCAK_STATE_BYTES) {
        return 0;
    }
    for (i = 0u; i < 25u; i++) {
        st[i] = s0_u64_make(0u, 0u);
    }

    while (input_len - offset >= rate) {
        for (i = 0u; i < rate; i++) {
            s0_keccak_xor_byte(st, i, input[offset + i]);
        }
        s0_keccak_f1600(st);
        offset += rate;
    }

    rem = input_len - offset;
    for (i = 0u; i < rem; i++) {
        s0_keccak_xor_byte(st, i, input[offset + i]);
    }
    s0_keccak_xor_byte(st, rem, pad_byte);
    s0_keccak_xor_byte(st, rate - 1u, 0x80u);
    s0_keccak_f1600(st);

    while (out_off < output_len) {
        s0_usize rem_out = output_len - out_off;
        s0_usize take = (rem_out < rate) ? rem_out : rate;
        for (i = 0u; i < take; i++) {
            output[out_off + i] = s0_keccak_read_byte(st, i);
        }
        out_off += take;
        if (out_off < output_len) {
            s0_keccak_f1600(st);
        }
    }
    return 1;
}

void s0_sha3_384(const s0_u8 *msg, s0_usize len, s0_u8 out[48]) {
    (void)s0_keccak_sponge(S0_SHA3_384_RATE, S0_SHA3_PAD_BYTE, msg, len, out, 48u);
}

void s0_sha3_512(const s0_u8 *msg, s0_usize len, s0_u8 out[64]) {
    (void)s0_keccak_sponge(S0_SHA3_512_RATE, S0_SHA3_PAD_BYTE, msg, len, out, 64u);
}

void s0_shake256(const s0_u8 *msg, s0_usize len, s0_u8 *out, s0_usize out_len) {
    (void)s0_keccak_sponge(S0_SHAKE256_RATE, S0_SHAKE_PAD_BYTE, msg, len, out, out_len);
}

void s0_shake256_32(const s0_u8 *msg, s0_usize len, s0_u8 out[32]) {
    (void)s0_keccak_sponge(S0_SHAKE256_RATE, S0_SHAKE_PAD_BYTE, msg, len, out, 32u);
}

/* SP 800-208 LMOTS / LMS / HSS helpers */

static int s0_lms_height_from_type(s0_u32 lms_type, s0_u32 *out_height,
                                   s0_u32 *out_leaves, s0_usize *out_sig_bytes) {
    if (lms_type == S0_LMS_SHAKE_M32_H5) {
        *out_height = S0_LMS_H5_HEIGHT;
        *out_leaves = S0_LMS_H5_MAX_LEAVES;
        *out_sig_bytes = S0_LMS_H5_SIG_BYTES;
        return 1;
    }
    if (lms_type == S0_LMS_SHAKE_M32_H10) {
        *out_height = S0_LMS_H10_HEIGHT;
        *out_leaves = S0_LMS_H10_MAX_LEAVES;
        *out_sig_bytes = S0_LMS_H10_SIG_BYTES;
        return 1;
    }
    return 0;
}

void s0_lmots_q_with_cksm(const s0_u8 q_hash[32], s0_u8 out[S0_LMOTS_P]) {
    s0_u16 sum = 0u;
    s0_u8 cksm_be[2];
    unsigned int k;
    for (k = 0u; k < 32u; k++) {
        sum = (s0_u16)(sum + (s0_u16)(255u - (s0_u16)q_hash[k]));
        out[k] = q_hash[k];
    }
    s0_write_u16_be(cksm_be, sum);
    out[32] = cksm_be[0];
    out[33] = cksm_be[1];
}

void s0_lmots_chain_step(
    const s0_u8 tree_i[16],
    const s0_u8 q_be[4],
    s0_u16 idx_i,
    s0_u8 step_j,
    const s0_u8 tmp[32],
    s0_u8 out[32]
) {
    s0_u8 buf[55];
    s0_u8 i_be[2];
    s0_memcpy(buf, tree_i, 16u);
    s0_memcpy(buf + 16u, q_be, 4u);
    s0_write_u16_be(i_be, idx_i);
    buf[20] = i_be[0];
    buf[21] = i_be[1];
    buf[22] = step_j;
    s0_memcpy(buf + 23u, tmp, 32u);
    s0_shake256_32(buf, 55u, out);
}

void s0_lmots_derive_kc(
    const s0_u8 tree_i[16],
    const s0_u8 q_be[4],
    const s0_u8 zs[S0_LMOTS_P][32],
    s0_u8 out[32]
) {
    s0_u8 buf[22u + S0_LMOTS_P * 32u];
    unsigned int idx;
    s0_memcpy(buf, tree_i, 16u);
    s0_memcpy(buf + 16u, q_be, 4u);
    buf[20] = 0x80u; /* D_PBLC */
    buf[21] = 0x80u;
    for (idx = 0u; idx < S0_LMOTS_P; idx++) {
        s0_memcpy(buf + 22u + idx * 32u, zs[idx], 32u);
    }
    s0_shake256_32(buf, 22u + S0_LMOTS_P * 32u, out);
}

void s0_lms_leaf_hash(
    const s0_u8 tree_i[16],
    s0_u32 max_leaves,
    s0_u32 q,
    const s0_u8 kc[32],
    s0_u8 out[32]
) {
    s0_u8 buf[54];
    s0_u8 node_be[4];
    s0_write_u32_be(node_be, max_leaves + q);
    s0_memcpy(buf, tree_i, 16u);
    s0_memcpy(buf + 16u, node_be, 4u);
    buf[20] = 0x82u; /* D_LEAF */
    buf[21] = 0x82u;
    s0_memcpy(buf + 22u, kc, 32u);
    s0_shake256_32(buf, 54u, out);
}

void s0_lms_internal_hash(
    const s0_u8 tree_i[16],
    s0_u32 r,
    const s0_u8 left[32],
    const s0_u8 right[32],
    s0_u8 out[32]
) {
    s0_u8 buf[86];
    s0_u8 r_be[4];
    s0_write_u32_be(r_be, r);
    s0_memcpy(buf, tree_i, 16u);
    s0_memcpy(buf + 16u, r_be, 4u);
    buf[20] = 0x83u; /* D_INTR */
    buf[21] = 0x83u;
    s0_memcpy(buf + 22u, left, 32u);
    s0_memcpy(buf + 54u, right, 32u);
    s0_shake256_32(buf, 86u, out);
}

int s0_parse_lms_pubkey(const s0_u8 *bytes, s0_usize len, s0_lms_pubkey *out) {
    s0_u32 lms_type;
    s0_u32 lmots_type;
    s0_u32 height;
    s0_u32 max_leaves;
    s0_usize sig_bytes;

    if (bytes == 0 || out == 0) {
        return S0_ERR_NULL_ARG;
    }
    if (len != S0_LMS_PUBKEY_BYTES) {
        return S0_ERR_LMS_BAD_PUBKEY_LEN;
    }
    lms_type = s0_read_u32_be(bytes, 0u);
    lmots_type = s0_read_u32_be(bytes, 4u);
    if (!s0_lms_height_from_type(lms_type, &height, &max_leaves, &sig_bytes)) {
        return S0_ERR_LMS_BAD_PUBKEY_TYPE;
    }
    if (lmots_type != S0_LMOTS_SHAKE_N32_W8) {
        return S0_ERR_LMS_BAD_PUBKEY_TYPE;
    }
    out->height = height;
    out->max_leaves = max_leaves;
    out->lmots_type = lmots_type;
    s0_memcpy(out->tree_i, bytes + 8u, 16u);
    s0_memcpy(out->root, bytes + 24u, 32u);
    return S0_OK;
}

int s0_validate_lms_sig(const s0_u8 *bytes, s0_usize len, s0_lms_sig_hdr *out) {
    s0_u32 q;
    s0_u32 lmots_type;
    s0_u32 lms_type;
    s0_u32 height;
    s0_u32 max_leaves;
    s0_usize expected_len;

    if (bytes == 0 || out == 0) {
        return S0_ERR_NULL_ARG;
    }
    if (len < S0_LMS_SIG_PREFIX_BYTES) {
        return S0_ERR_LMS_BAD_SIG_LEN;
    }
    q = s0_read_u32_be(bytes, 0u);
    lmots_type = s0_read_u32_be(bytes, 4u);
    lms_type = s0_read_u32_be(bytes, 1128u);
    if (!s0_lms_height_from_type(lms_type, &height, &max_leaves, &expected_len)) {
        return S0_ERR_LMS_BAD_SIG_TYPE;
    }
    if (lmots_type != S0_LMOTS_SHAKE_N32_W8) {
        return S0_ERR_LMS_BAD_SIG_TYPE;
    }
    if (len != expected_len) {
        return S0_ERR_LMS_BAD_SIG_LEN;
    }
    if (q >= max_leaves) {
        return S0_ERR_LMS_OOB_LEAF;
    }
    out->height = height;
    out->q = q;
    out->lmots_type = lmots_type;
    return S0_OK;
}

int s0_verify_lms_wire(
    const s0_u8 *pk_bytes,
    s0_usize pk_len,
    const s0_u8 *sig_bytes,
    s0_usize sig_len,
    const s0_u8 *msg,
    s0_usize msg_len,
    s0_lms_sig_hdr *out_hdr
) {
    s0_lms_pubkey pk;
    s0_lms_sig_hdr hdr;
    s0_u8 q_be[4];
    s0_u8 q_in_buf[54u + S0_LMS_MAX_MSG_BYTES];
    s0_u8 q_hash[32];
    s0_u8 q_cksm[S0_LMOTS_P];
    s0_u8 zs[S0_LMOTS_P][32];
    s0_u8 kc[32];
    s0_u8 cur[32];
    s0_u32 node_num;
    unsigned int i;
    unsigned int lvl;
    int rc;

    if (pk_bytes == 0 || sig_bytes == 0 || (msg_len > 0u && msg == 0)) {
        return S0_ERR_NULL_ARG;
    }
    if (msg_len > S0_LMS_MAX_MSG_BYTES) {
        return S0_ERR_LMS_MSG_TOO_LONG;
    }
    rc = s0_parse_lms_pubkey(pk_bytes, pk_len, &pk);
    if (rc != S0_OK) {
        return rc;
    }
    rc = s0_validate_lms_sig(sig_bytes, sig_len, &hdr);
    if (rc != S0_OK) {
        return rc;
    }
    if (hdr.height != pk.height) {
        return S0_ERR_LMS_BAD_SIG_TYPE;
    }

    s0_write_u32_be(q_be, hdr.q);
    s0_memcpy(q_in_buf, pk.tree_i, 16u);
    s0_memcpy(q_in_buf + 16u, q_be, 4u);
    q_in_buf[20] = 0x81u; /* D_MESG */
    q_in_buf[21] = 0x81u;
    s0_memcpy(q_in_buf + 22u, sig_bytes + 8u, 32u); /* C[32] */
    if (msg_len > 0u) {
        s0_memcpy(q_in_buf + 54u, msg, msg_len);
    }
    s0_shake256_32(q_in_buf, 54u + msg_len, q_hash);
    s0_lmots_q_with_cksm(q_hash, q_cksm);

    for (i = 0u; i < S0_LMOTS_P; i++) {
        s0_u8 tmp[32];
        s0_u8 next[32];
        unsigned int j;
        s0_memcpy(tmp, sig_bytes + 40u + (s0_usize)i * 32u, 32u);
        for (j = (unsigned int)q_cksm[i]; j < 255u; j++) {
            s0_lmots_chain_step(pk.tree_i, q_be, (s0_u16)i, (s0_u8)j, tmp, next);
            s0_memcpy(tmp, next, 32u);
        }
        s0_memcpy(zs[i], tmp, 32u);
    }

    s0_lmots_derive_kc(pk.tree_i, q_be, zs, kc);
    node_num = pk.max_leaves + hdr.q;
    s0_lms_leaf_hash(pk.tree_i, pk.max_leaves, hdr.q, kc, cur);

    for (lvl = 0u; lvl < pk.height; lvl++) {
        const s0_u8 *sibling = sig_bytes + S0_LMS_SIG_PREFIX_BYTES + (s0_usize)lvl * 32u;
        s0_u8 parent[32];
        int is_odd = ((node_num & 1u) == 1u) ? 1 : 0;
        node_num >>= 1u;
        if (is_odd) {
            s0_lms_internal_hash(pk.tree_i, node_num, sibling, cur, parent);
        } else {
            s0_lms_internal_hash(pk.tree_i, node_num, cur, sibling, parent);
        }
        s0_memcpy(cur, parent, 32u);
    }

    if (!s0_ct_eq_32(cur, pk.root)) {
        return S0_ERR_LMS_ROOT_MISMATCH;
    }
    if (out_hdr != 0) {
        s0_memcpy((s0_u8 *)out_hdr, (const s0_u8 *)&hdr, sizeof(hdr));
    }
    return S0_OK;
}

int s0_verify_hss_l2_wire(
    const s0_u8 *root_pk_bytes,
    s0_usize root_pk_len,
    const s0_u8 *sig_bytes,
    s0_usize sig_len,
    const s0_u8 *msg,
    s0_usize msg_len,
    s0_hss_l2_verified *out_verified
) {
    s0_u32 levels;
    s0_u32 nsp;
    s0_u32 sig0_lms_type;
    s0_u32 sig0_height;
    s0_u32 sig0_leaves;
    s0_usize sig0_len;
    s0_usize expected_total;
    s0_lms_pubkey top_pk;
    s0_lms_pubkey child_pk;
    s0_lms_sig_hdr sig1_hdr;
    s0_lms_sig_hdr lvl0;
    s0_lms_sig_hdr lvl1;
    const s0_u8 *top_pk_slice;
    const s0_u8 *sig0_slice;
    const s0_u8 *child_pk_slice;
    const s0_u8 *sig1_slice;
    int rc;

    if (root_pk_bytes == 0 || sig_bytes == 0 || (msg_len > 0u && msg == 0)) {
        return S0_ERR_NULL_ARG;
    }
    if (root_pk_len != S0_HSS_PUBKEY_BYTES) {
        return S0_ERR_HSS_BAD_PUBKEY_LEN;
    }
    levels = s0_read_u32_be(root_pk_bytes, 0u);
    if (levels != S0_HSS_L2_LEVELS) {
        return S0_ERR_HSS_BAD_LEVELS;
    }
    top_pk_slice = root_pk_bytes + 4u;
    rc = s0_parse_lms_pubkey(top_pk_slice, S0_LMS_PUBKEY_BYTES, &top_pk);
    if (rc != S0_OK) {
        return rc;
    }

    if (sig_len < 4u + S0_LMS_SIG_PREFIX_BYTES) {
        return S0_ERR_HSS_BAD_SIG_LEN;
    }
    nsp = s0_read_u32_be(sig_bytes, 0u);
    if (nsp != S0_HSS_L2_NSP) {
        return S0_ERR_HSS_BAD_NSP;
    }
    sig0_lms_type = s0_read_u32_be(sig_bytes, 4u + 1128u);
    if (!s0_lms_height_from_type(sig0_lms_type, &sig0_height, &sig0_leaves, &sig0_len)) {
        return S0_ERR_LMS_BAD_SIG_TYPE;
    }
    expected_total = 4u + sig0_len + S0_LMS_PUBKEY_BYTES + sig0_len;
    if (sig_len != expected_total) {
        return S0_ERR_HSS_BAD_SIG_LEN;
    }

    sig0_slice = sig_bytes + 4u;
    child_pk_slice = sig0_slice + sig0_len;
    sig1_slice = child_pk_slice + S0_LMS_PUBKEY_BYTES;

    rc = s0_parse_lms_pubkey(child_pk_slice, S0_LMS_PUBKEY_BYTES, &child_pk);
    if (rc != S0_OK) {
        return rc;
    }
    rc = s0_validate_lms_sig(sig1_slice, sig0_len, &sig1_hdr);
    if (rc != S0_OK) {
        return rc;
    }
    if (sig0_height != top_pk.height || child_pk.height != top_pk.height
        || sig1_hdr.height != top_pk.height) {
        return S0_ERR_HSS_HEIGHT_MISMATCH;
    }

    rc = s0_verify_lms_wire(top_pk_slice, S0_LMS_PUBKEY_BYTES, sig0_slice, sig0_len,
                            child_pk_slice, S0_LMS_PUBKEY_BYTES, &lvl0);
    if (rc != S0_OK) {
        return rc;
    }
    rc = s0_verify_lms_wire(child_pk_slice, S0_LMS_PUBKEY_BYTES, sig1_slice, sig0_len,
                            msg, msg_len, &lvl1);
    if (rc != S0_OK) {
        return rc;
    }

    if (out_verified != 0) {
        out_verified->height = top_pk.height;
        out_verified->level0_q = lvl0.q;
        out_verified->level1_q = lvl1.q;
    }
    return S0_OK;
}

/* =========================================================================
 * 4. Strict ELF64 PT_LOAD W^X & .npkg v1/v2 + NFAT Verifier
 * ========================================================================= */

int s0_verify_elf64_wx(const s0_u8 *bytes, s0_usize len) {
    s0_u16 e_type;
    s0_u16 e_ehsize;
    s0_u16 e_phentsize;
    s0_u16 e_phnum;
    s0_u64 e_phoff;
    s0_u64 ph_table_bytes;
    s0_u64 ph_table_end;
    s0_u64 file_len_u64;
    s0_usize phoff_sz;
    s0_u64 prev_page_end;
    int has_prev_load = 0;
    unsigned int idx;

    if (bytes == 0) {
        return S0_ERR_NULL_ARG;
    }
    if (len < 64u) {
        return S0_ERR_ELF_BAD_HEADER;
    }
    if (bytes[0] != 0x7fu || bytes[1] != 'E' || bytes[2] != 'L' || bytes[3] != 'F') {
        return S0_ERR_ELF_BAD_HEADER;
    }
    if (bytes[4] != 2u || bytes[5] != 1u || bytes[6] != 1u) {
        /* Must be ELFCLASS64, ELFDATA2LSB, EV_CURRENT */
        return S0_ERR_ELF_BAD_HEADER;
    }
    e_type = s0_read_u16_le(bytes, 16u);
    if (e_type != 2u && e_type != 3u) {
        /* ET_EXEC or ET_DYN */
        return S0_ERR_ELF_BAD_HEADER;
    }
    e_phoff = s0_read_u64_le(bytes, 32u);
    e_ehsize = s0_read_u16_le(bytes, 52u);
    e_phentsize = s0_read_u16_le(bytes, 54u);
    e_phnum = s0_read_u16_le(bytes, 56u);
    if (e_ehsize != 64u || e_phentsize != 56u || e_phnum == 0xffffu) {
        return S0_ERR_ELF_BAD_HEADER;
    }

    file_len_u64 = s0_u64_from_usize(len);
    ph_table_bytes = s0_u64_from_u32((s0_u32)e_phnum * 56u);
    if (!s0_u64_add_checked(e_phoff, ph_table_bytes, &ph_table_end)
        || s0_u64_gt(ph_table_end, file_len_u64)
        || !s0_u64_to_usize_checked(e_phoff, &phoff_sz)) {
        return S0_ERR_ELF_OOB;
    }

    prev_page_end = s0_u64_make(0u, 0u);
    for (idx = 0u; idx < (unsigned int)e_phnum; idx++) {
        s0_usize off = phoff_sz + (s0_usize)idx * 56u;
        s0_u32 p_type = s0_read_u32_le(bytes, off);
        s0_u32 p_flags = s0_read_u32_le(bytes, off + 4u);
        s0_u64 p_offset = s0_read_u64_le(bytes, off + 8u);
        s0_u64 p_vaddr = s0_read_u64_le(bytes, off + 16u);
        s0_u64 p_filesz = s0_read_u64_le(bytes, off + 32u);
        s0_u64 p_memsz = s0_read_u64_le(bytes, off + 40u);

        if (p_type == 0x6474e551u) {
            /* PT_GNU_STACK must never be executable (PF_X = 1) */
            if ((p_flags & 1u) != 0u) {
                return S0_ERR_ELF_WX_VIOLATION;
            }
        } else if (p_type == 1u) {
            /* PT_LOAD: strict W^X (forbid PF_W | PF_X == 3) */
            s0_u64 f_end;
            s0_u64 v_end;
            s0_u64 page_lo;
            s0_u64 page_hi_raw;
            s0_u64 page_hi;

            if ((p_flags & 3u) == 3u) {
                return S0_ERR_ELF_WX_VIOLATION;
            }
            if (s0_u64_gt(p_filesz, p_memsz)) {
                return S0_ERR_ELF_OOB;
            }
            if (!s0_u64_add_checked(p_offset, p_filesz, &f_end)
                || s0_u64_gt(f_end, file_len_u64)) {
                return S0_ERR_ELF_OOB;
            }
            if (!s0_u64_add_checked(p_vaddr, p_memsz, &v_end)) {
                return S0_ERR_ELF_OOB;
            }
            if (!s0_u64_is_zero(p_memsz)) {
                page_lo = s0_u64_make(p_vaddr.lo & ~0xfffu, p_vaddr.hi);
                if (!s0_u64_add_checked(v_end, s0_u64_from_u32(4095u), &page_hi_raw)) {
                    return S0_ERR_ELF_OOB;
                }
                page_hi = s0_u64_make(page_hi_raw.lo & ~0xfffu, page_hi_raw.hi);
                if (has_prev_load && s0_u64_lt(page_lo, prev_page_end)) {
                    return S0_ERR_ELF_OVERLAP;
                }
                prev_page_end = page_hi;
                has_prev_load = 1;
            }
        }
    }
    return S0_OK;
}

/* Verus npkg_header_core::validate_npkg_header_geometry parity */
static int s0_validate_npkg_header_geom(
    s0_u64 total_len,
    s0_u64 header_len,
    s0_u64 payload_off,
    s0_u64 payload_len,
    s0_u64 text_off,
    s0_u64 text_len
) {
    s0_u64 payload_end;
    s0_u64 text_rel_end;
    if (s0_u64_is_zero(header_len) || s0_u64_gt(header_len, total_len)) {
        return S0_ERR_NPKG_TOO_SHORT;
    }
    if (s0_u64_is_zero(payload_len)) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    if (s0_u64_lt(payload_off, header_len)) {
        return S0_ERR_NPKG_OVERLAP;
    }
    if (!s0_u64_add_checked(payload_off, payload_len, &payload_end)
        || s0_u64_gt(payload_end, total_len)) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    if (!s0_u64_add_checked(text_off, text_len, &text_rel_end)
        || s0_u64_gt(text_rel_end, payload_len)) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    return S0_OK;
}

/* Verus npkg_header_core::validate_npkg_file_sections_disjoint parity */
static int s0_validate_npkg_sections_disjoint(
    s0_u64 total_len,
    s0_u64 header_len,
    s0_u64 payload_off,
    s0_u64 payload_len,
    s0_u64 exec_text_off,
    s0_u64 exec_text_len
) {
    s0_u64 payload_end;
    s0_u64 exec_text_end;
    if (s0_u64_is_zero(header_len) || s0_u64_gt(header_len, total_len)) {
        return S0_ERR_NPKG_TOO_SHORT;
    }
    if (s0_u64_is_zero(payload_len)) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    if (!s0_u64_add_checked(payload_off, payload_len, &payload_end)
        || s0_u64_gt(payload_end, total_len)) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    if (s0_u64_is_zero(exec_text_len)) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    if (!s0_u64_add_checked(exec_text_off, exec_text_len, &exec_text_end)
        || s0_u64_gt(exec_text_end, total_len)) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    if (s0_u64_lt(payload_off, header_len) || s0_u64_lt(exec_text_off, header_len)) {
        return S0_ERR_NPKG_OVERLAP;
    }
    if (s0_u64_gt(payload_end, exec_text_off) && s0_u64_gt(exec_text_end, payload_off)) {
        return S0_ERR_NPKG_OVERLAP;
    }
    return S0_OK;
}

static int s0_checked_slice(
    const s0_u8 *buf,
    s0_usize buf_len,
    s0_u64 off,
    s0_u64 len,
    const s0_u8 **out_ptr,
    s0_usize *out_len
) {
    s0_usize start_sz;
    s0_usize len_sz;
    if (s0_u64_is_zero(len)) {
        if (!s0_u64_is_zero(off)) {
            return S0_ERR_NPKG_SECTION_OOB;
        }
        *out_ptr = buf;
        *out_len = 0u;
        return S0_OK;
    }
    if (!s0_u64_to_usize_checked(off, &start_sz) || !s0_u64_to_usize_checked(len, &len_sz)) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    if (start_sz > buf_len || len_sz > buf_len - start_sz) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    *out_ptr = buf + start_sz;
    *out_len = len_sz;
    return S0_OK;
}

typedef struct {
    s0_usize start;
    s0_usize end;
} s0_region;

static int s0_verify_zero_gaps(const s0_u8 *buf, s0_usize buf_len, s0_region *regs, unsigned int count) {
    unsigned int i;
    unsigned int j;
    s0_usize cursor = 0u;

    /* Simple insertion sort on <= 7 regions (zero libc qsort). */
    for (i = 1u; i < count; i++) {
        s0_region key = regs[i];
        j = i;
        while (j > 0u && (regs[j - 1u].start > key.start
                          || (regs[j - 1u].start == key.start && regs[j - 1u].end > key.end))) {
            regs[j] = regs[j - 1u];
            j--;
        }
        regs[j] = key;
    }

    for (i = 0u; i < count; i++) {
        s0_usize k;
        if (regs[i].start < cursor) {
            return S0_ERR_NPKG_OVERLAP;
        }
        for (k = cursor; k < regs[i].start; k++) {
            if (buf[k] != 0u) {
                return S0_ERR_NPKG_PADDING_TAMPER;
            }
        }
        cursor = regs[i].end;
    }
    while (cursor < buf_len) {
        if (buf[cursor] != 0u) {
            return S0_ERR_NPKG_PADDING_TAMPER;
        }
        cursor++;
    }
    return S0_OK;
}

static int s0_validate_nul_padded_str(const s0_u8 *slice, s0_usize max_len, s0_usize *out_len) {
    s0_usize nul = max_len;
    s0_usize i;
    for (i = 0u; i < max_len; i++) {
        if (slice[i] == 0u) {
            nul = i;
            break;
        }
    }
    if (nul == max_len || nul == 0u) {
        return S0_ERR_NPKG_BAD_SYMBOL;
    }
    for (i = nul; i < max_len; i++) {
        if (slice[i] != 0u) {
            return S0_ERR_NPKG_BAD_SYMBOL;
        }
    }
    if (!s0_is_valid_utf8(slice, nul)) {
        return S0_ERR_NPKG_BAD_SYMBOL;
    }
    *out_len = nul;
    return S0_OK;
}

static int s0_is_valid_isa_str(const s0_u8 *s, s0_usize len) {
    if (len == 15u && s0_memeq(s, (const s0_u8 *)"x86_64-avx512vl", 15u)) { return 1; }
    if (len == 11u && s0_memeq(s, (const s0_u8 *)"x86_64-avx2", 11u)) { return 1; }
    if (len == 15u && s0_memeq(s, (const s0_u8 *)"x86_64-baseline", 15u)) { return 1; }
    if (len == 12u && s0_memeq(s, (const s0_u8 *)"aarch64-neon", 12u)) { return 1; }
    if (len == 6u && s0_memeq(s, (const s0_u8 *)"wasm32", 6u)) { return 1; }
    return 0;
}

static int s0_validate_flat_symtab(
    const s0_u8 *symtab,
    s0_usize symtab_len,
    s0_u32 count,
    s0_u64 total_file_len,
    s0_u64 exec_text_off,
    s0_u64 exec_text_len,
    int is_fat
) {
    s0_u32 idx;
    s0_u32 prev;
    if (count > S0_NPKG_MAX_SYMBOLS) {
        return S0_ERR_NPKG_BAD_SYMTAB;
    }
    if (symtab_len != (s0_usize)count * (s0_usize)S0_NPKG_SYMTAB_ENTRY_SIZE) {
        return S0_ERR_NPKG_BAD_SYMTAB;
    }
    for (idx = 0u; idx < count; idx++) {
        const s0_u8 *entry = symtab + (s0_usize)idx * (s0_usize)S0_NPKG_SYMTAB_ENTRY_SIZE;
        s0_usize name_len;
        s0_usize isa_len;
        s0_u32 offset;
        s0_u32 size;
        s0_u32 reserved;
        int rc;

        rc = s0_validate_nul_padded_str(entry, S0_NPKG_SYM_NAME_MAX, &name_len);
        if (rc != S0_OK) {
            return rc;
        }
        offset = s0_read_u32_le(entry, 64u);
        size = s0_read_u32_le(entry, 68u);
        reserved = s0_read_u32_le(entry, 76u);
        if (reserved != 0u || size == 0u) {
            return S0_ERR_NPKG_BAD_SYMBOL;
        }
        rc = s0_validate_npkg_header_geom(
            total_file_len,
            s0_u64_from_u32(S0_NPKG_HEADER_SIZE),
            exec_text_off,
            exec_text_len,
            s0_u64_from_u32(offset),
            s0_u64_from_u32(size)
        );
        if (rc != S0_OK) {
            return S0_ERR_NPKG_SYMBOL_FORGED;
        }
        rc = s0_validate_nul_padded_str(entry + 80u, S0_NPKG_SYM_ISA_MAX, &isa_len);
        if (rc != S0_OK) {
            return rc;
        }
        if (is_fat && !s0_is_valid_isa_str(entry + 80u, isa_len)) {
            return S0_ERR_NPKG_UNKNOWN_ISA;
        }
        for (prev = 0u; prev < idx; prev++) {
            const s0_u8 *pe = symtab + (s0_usize)prev * (s0_usize)S0_NPKG_SYMTAB_ENTRY_SIZE;
            if (s0_memeq(entry, pe, S0_NPKG_SYM_NAME_MAX)) {
                if (!is_fat || s0_memeq(entry + 80u, pe + 80u, S0_NPKG_SYM_ISA_MAX)) {
                    return S0_ERR_NPKG_DUPLICATE_SYMBOL;
                }
            }
        }
    }
    return S0_OK;
}

static int s0_decode_nfat_directory(
    const s0_u8 *payload,
    s0_usize payload_len,
    int check_elf_wx,
    s0_npkg_view *view
) {
    static const s0_u8 nfat_magic[8] = { 'N', 'F', 'A', 'T', 1u, 0u, 0u, 0u };
    s0_u32 slice_count;
    s0_u32 reserved;
    s0_usize dir_end;
    s0_u64 dir_end_u64;
    s0_u64 payload_len_u64;
    s0_u64 prev_end;
    s0_usize cursor;
    s0_u32 idx;
    s0_u32 prev;

    if (payload_len < S0_NFAT_HEADER_BYTES) {
        return S0_ERR_NPKG_INVALID_FAT;
    }
    if (!s0_memeq(payload, nfat_magic, 8u)) {
        return S0_ERR_NPKG_INVALID_FAT;
    }
    slice_count = s0_read_u32_le(payload, 8u);
    reserved = s0_read_u32_le(payload, 12u);
    if (reserved != 0u || slice_count == 0u || slice_count > S0_NPKG_MAX_ISA_SLICES) {
        return S0_ERR_NPKG_INVALID_FAT;
    }
    dir_end = S0_NFAT_HEADER_BYTES + (s0_usize)slice_count * S0_NFAT_RECORD_BYTES;
    if (dir_end > payload_len) {
        return S0_ERR_NPKG_INVALID_FAT;
    }
    dir_end_u64 = s0_u64_from_usize(dir_end);
    payload_len_u64 = s0_u64_from_usize(payload_len);
    prev_end = s0_u64_make(0u, 0u);

    for (idx = 0u; idx < slice_count; idx++) {
        s0_usize rec_off = S0_NFAT_HEADER_BYTES + (s0_usize)idx * S0_NFAT_RECORD_BYTES;
        s0_u32 isa_id = s0_read_u32_le(payload, rec_off);
        s0_u32 rsv0 = s0_read_u32_le(payload, rec_off + 4u);
        s0_u64 sl_off = s0_read_u64_le(payload, rec_off + 8u);
        s0_u64 sl_len = s0_read_u64_le(payload, rec_off + 16u);
        s0_u64 rsv1 = s0_read_u64_le(payload, rec_off + 24u);
        s0_u64 sl_end;

        if (rsv0 != 0u || !s0_u64_is_zero(rsv1)) {
            return S0_ERR_NPKG_INVALID_FAT;
        }
        if (isa_id < 1u || isa_id > 5u) {
            return S0_ERR_NPKG_UNKNOWN_ISA;
        }
        if (s0_u64_is_zero(sl_len)) {
            return S0_ERR_NPKG_SECTION_OOB;
        }
        if (!s0_u64_add_checked(sl_off, sl_len, &sl_end) || s0_u64_gt(sl_end, payload_len_u64)) {
            return S0_ERR_NPKG_SECTION_OOB;
        }
        if (s0_u64_lt(sl_off, dir_end_u64)) {
            return S0_ERR_NPKG_OVERLAP;
        }
        if ((sl_off.lo & (S0_NFAT_SLICE_ALIGN_8 - 1u)) != 0u) {
            return S0_ERR_NPKG_UNALIGNED;
        }
        if (idx > 0u && s0_u64_lt(sl_off, prev_end)) {
            return S0_ERR_NPKG_OVERLAP;
        }
        for (prev = 0u; prev < idx; prev++) {
            if (view->fat_slices[prev].isa_wire_id == isa_id) {
                return S0_ERR_NPKG_DUPLICATE_ISA_PROFILE;
            }
        }
        prev_end = sl_end;
        view->fat_slices[idx].isa_wire_id = isa_id;
        view->fat_slices[idx].offset = sl_off;
        view->fat_slices[idx].len = sl_len;
        s0_memcpy(view->fat_slices[idx].artifact_blake3, payload + rec_off + 32u, 32u);
    }

    /* Check zero-padding across leading, inter-slice, and trailing gaps. */
    cursor = dir_end;
    for (idx = 0u; idx < slice_count; idx++) {
        s0_usize sl_start;
        s0_usize sl_len_sz;
        s0_usize k;
        if (!s0_u64_to_usize_checked(view->fat_slices[idx].offset, &sl_start)
            || !s0_u64_to_usize_checked(view->fat_slices[idx].len, &sl_len_sz)) {
            return S0_ERR_NPKG_SECTION_OOB;
        }
        for (k = cursor; k < sl_start; k++) {
            if (payload[k] != 0u) {
                return S0_ERR_NPKG_PADDING_TAMPER;
            }
        }
        cursor = sl_start + sl_len_sz;
    }
    while (cursor < payload_len) {
        if (payload[cursor] != 0u) {
            return S0_ERR_NPKG_PADDING_TAMPER;
        }
        cursor++;
    }

    /* Verify per-slice BLAKE3 digests and optional ELF64 W^X. */
    for (idx = 0u; idx < slice_count; idx++) {
        const s0_u8 *sl_ptr;
        s0_usize sl_len_sz;
        s0_u8 digest[32];
        int rc = s0_checked_slice(payload, payload_len, view->fat_slices[idx].offset,
                                  view->fat_slices[idx].len, &sl_ptr, &sl_len_sz);
        if (rc != S0_OK) {
            return rc;
        }
        s0_blake3_256(sl_ptr, sl_len_sz, digest);
        if (!s0_ct_eq_32(digest, view->fat_slices[idx].artifact_blake3)) {
            return S0_ERR_NPKG_SLICE_HASH_MISMATCH;
        }
        if (check_elf_wx && sl_len_sz >= 4u && sl_ptr[0] == 0x7fu
            && sl_ptr[1] == 'E' && sl_ptr[2] == 'L' && sl_ptr[3] == 'F') {
            rc = s0_verify_elf64_wx(sl_ptr, sl_len_sz);
            if (rc != S0_OK) {
                return rc;
            }
        }
    }

    view->fat_slice_count = slice_count;
    return S0_OK;
}

void s0_npkg_lms_signing_msg_v1(const s0_npkg_view *v, s0_u8 out[S0_NPKG_LMS_MSG_V1_LEN]) {
    static const s0_u8 dom[18] = "noble-lms-npkg/v1";
    s0_usize p = 0u;
    s0_memcpy(out + p, dom, 17u); p += 17u;
    out[p++] = 0u;
    s0_memcpy(out + p, v->spec_id, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->contract_id, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->abi_id, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->artifact_blake3, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->exec_text_blake3, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->metadata_blake3, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->symtab_blake3, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->witness_blake3, 32u); p += 32u; out[p++] = 0u;
    out[p] = (s0_u8)(v->is_fat ? 1u : 0u);
}

void s0_npkg_lms_signing_msg_v2(const s0_npkg_view *v, s0_u8 out[S0_NPKG_LMS_MSG_V2_LEN]) {
    static const s0_u8 dom[18] = "noble-lms-npkg/v2";
    s0_usize p = 0u;
    s0_memcpy(out + p, dom, 17u); p += 17u;
    out[p++] = 0u;
    s0_memcpy(out + p, v->spec_id, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->contract_id, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->abi_id, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->artifact_blake3, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->exec_text_blake3, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->metadata_blake3, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->symtab_blake3, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->witness_blake3, 32u); p += 32u; out[p++] = 0u;
    s0_memcpy(out + p, v->approval_blake3, 32u); p += 32u; out[p++] = 0u;
    out[p++] = (s0_u8)(v->is_fat ? 1u : 0u);
    out[p++] = (s0_u8)(v->elf_kind == S0_NPKG_ELF_DYN ? 1u : 0u);
    s0_write_u32_le(out + p, v->version);
}

int s0_verify_npkg_structural(
    const s0_u8 *bytes,
    s0_usize len,
    int check_elf_wx,
    s0_npkg_view *out_view
) {
    static const s0_u8 magic_v1[8] = { 'N', 'P', 'K', 'G', 1u, 0u, 0u, 0u };
    static const s0_u8 magic_v2[8] = { 'N', 'P', 'K', 'G', 2u, 0u, 0u, 0u };
    s0_npkg_view v;
    s0_u64 file_len_u64;
    s0_u32 symtab_entry_size;
    s0_u64 reserved_zero;
    s0_u64 symtab_len;
    s0_u8 hdr_digest[32];
    s0_u8 sec_digest[32];
    const s0_u8 *symtab_ptr;
    s0_usize symtab_len_sz;
    const s0_u8 *meta_ptr;
    s0_usize meta_len_sz;
    const s0_u8 *exec_ptr;
    s0_usize exec_len_sz;
    const s0_u8 *pay_ptr;
    s0_usize pay_len_sz;
    const s0_u8 *wit_ptr;
    s0_usize wit_len_sz;
    const s0_u8 *app_ptr;
    s0_usize app_len_sz;
    s0_region regions[7];
    unsigned int reg_count = 0u;
    int has_exec_flag;
    int has_dyn_flag;
    int is_m1;
    int is_m2;
    unsigned int i;
    int rc;

    if (bytes == 0) {
        return S0_ERR_NULL_ARG;
    }
    if (len < S0_NPKG_HEADER_SIZE) {
        return S0_ERR_NPKG_TOO_SHORT;
    }
    file_len_u64 = s0_u64_from_usize(len);
    if (s0_u64_gt(file_len_u64, s0_u64_from_u32(S0_NPKG_MAX_FILE_BYTES))) {
        return S0_ERR_NPKG_TOO_LARGE;
    }

    s0_memset((s0_u8 *)&v, 0u, sizeof(v));

    v.version = s0_read_u32_le(bytes, 8u);
    v.flags = s0_read_u32_le(bytes, 12u);
    s0_memcpy(v.spec_id, bytes + 16u, 32u);
    s0_memcpy(v.contract_id, bytes + 48u, 32u);
    s0_memcpy(v.abi_id, bytes + 80u, 32u);
    s0_memcpy(v.artifact_blake3, bytes + 112u, 32u);
    v.symtab_off = s0_read_u64_le(bytes, 144u);
    v.symtab_count = s0_read_u32_le(bytes, 152u);
    symtab_entry_size = s0_read_u32_le(bytes, 156u);
    v.metadata_off = s0_read_u64_le(bytes, 160u);
    v.metadata_len = s0_read_u64_le(bytes, 168u);
    v.payload_off = s0_read_u64_le(bytes, 176u);
    v.payload_len = s0_read_u64_le(bytes, 184u);
    v.exec_text_off = s0_read_u64_le(bytes, 192u);
    v.exec_text_len = s0_read_u64_le(bytes, 200u);
    v.witness_off = s0_read_u64_le(bytes, 208u);
    v.witness_len = s0_read_u64_le(bytes, 216u);
    v.approval_off = s0_read_u64_le(bytes, 224u);
    v.approval_len = s0_read_u64_le(bytes, 232u);
    v.total_file_len = s0_read_u64_le(bytes, 240u);
    reserved_zero = s0_read_u64_le(bytes, 248u);
    s0_memcpy(v.symtab_blake3, bytes + 256u, 32u);
    s0_memcpy(v.metadata_blake3, bytes + 288u, 32u);
    s0_memcpy(v.payload_blake3, bytes + 320u, 32u);
    s0_memcpy(v.exec_text_blake3, bytes + 352u, 32u);
    s0_memcpy(v.witness_blake3, bytes + 384u, 32u);
    s0_memcpy(v.approval_blake3, bytes + 416u, 32u);
    s0_memcpy(v.header_blake3, bytes + 480u, 32u);

    is_m1 = s0_memeq(bytes, magic_v1, 8u);
    is_m2 = s0_memeq(bytes, magic_v2, 8u);
    if (is_m1 && v.version == S0_NPKG_VERSION_V1) {
        if ((v.flags & S0_NPKG_FLAG_FAT_MULTI_ISA) != 0u) {
            v.format = S0_NPKG_FMT_FAT_V1;
            v.is_fat = 1u;
        } else {
            v.format = S0_NPKG_FMT_SINGLE_V1;
            v.is_fat = 0u;
        }
    } else if (is_m2 && v.version == S0_NPKG_VERSION_V2) {
        if ((v.flags & S0_NPKG_FLAG_FAT_MULTI_ISA) == 0u) {
            return S0_ERR_NPKG_FLAG_MISMATCH;
        }
        v.format = S0_NPKG_FMT_FAT_V2;
        v.is_fat = 1u;
    } else if (is_m1 || is_m2) {
        return S0_ERR_NPKG_BAD_VERSION;
    } else {
        return S0_ERR_NPKG_BAD_MAGIC;
    }

    if ((v.flags & ~S0_NPKG_KNOWN_FLAGS_MASK) != 0u) {
        return S0_ERR_NPKG_UNKNOWN_FLAGS;
    }
    if (!s0_u64_is_zero(reserved_zero)) {
        return S0_ERR_NPKG_NONZERO_RESERVED;
    }
    for (i = 0u; i < 32u; i++) {
        if (bytes[448u + i] != 0u) {
            return S0_ERR_NPKG_NONZERO_RESERVED;
        }
    }

    has_exec_flag = ((v.flags & S0_NPKG_FLAG_ELF_EXEC) != 0u) ? 1 : 0;
    has_dyn_flag = ((v.flags & S0_NPKG_FLAG_ELF_DYN) != 0u) ? 1 : 0;
    if (has_exec_flag == has_dyn_flag) {
        return S0_ERR_NPKG_FLAG_MISMATCH;
    }
    v.elf_kind = has_exec_flag ? S0_NPKG_ELF_EXEC : S0_NPKG_ELF_DYN;

    if (!s0_u64_eq(v.total_file_len, file_len_u64)) {
        return S0_ERR_NPKG_LENGTH_MISMATCH;
    }

    s0_blake3_256(bytes, S0_NPKG_HEADER_HASH_COVERED, hdr_digest);
    if (!s0_ct_eq_32(hdr_digest, v.header_blake3)) {
        return S0_ERR_NPKG_HEADER_HASH_MISMATCH;
    }

    if (symtab_entry_size != S0_NPKG_SYMTAB_ENTRY_SIZE || v.symtab_count > S0_NPKG_MAX_SYMBOLS) {
        return S0_ERR_NPKG_BAD_SYMTAB;
    }
    if (s0_u64_is_zero(v.metadata_len)
        || s0_u64_gt(v.metadata_len, s0_u64_from_u32(S0_NPKG_MAX_METADATA_BYTES))) {
        return S0_ERR_NPKG_SECTION_OOB;
    }
    if (s0_u64_is_zero(v.payload_len) || (v.payload_off.lo & (S0_NPKG_PAGE_SIZE - 1u)) != 0u) {
        return S0_ERR_NPKG_UNALIGNED;
    }
    if ((((v.flags & S0_NPKG_FLAG_HAS_EXEC_TEXT) != 0u) ? 1 : 0) != (!s0_u64_is_zero(v.exec_text_len) ? 1 : 0)
        || (((v.flags & S0_NPKG_FLAG_HAS_WITNESS) != 0u) ? 1 : 0) != (!s0_u64_is_zero(v.witness_len) ? 1 : 0)
        || (((v.flags & S0_NPKG_FLAG_HAS_APPROVAL) != 0u) ? 1 : 0) != (!s0_u64_is_zero(v.approval_len) ? 1 : 0)) {
        return S0_ERR_NPKG_FLAG_MISMATCH;
    }
    if (s0_u64_is_zero(v.exec_text_len) || (v.exec_text_off.lo & (S0_NPKG_PAGE_SIZE - 1u)) != 0u) {
        return S0_ERR_NPKG_UNALIGNED;
    }

    rc = s0_validate_npkg_sections_disjoint(
        file_len_u64,
        s0_u64_from_u32(S0_NPKG_HEADER_SIZE),
        v.payload_off,
        v.payload_len,
        v.exec_text_off,
        v.exec_text_len
    );
    if (rc != S0_OK) {
        return rc;
    }

    symtab_len = s0_u64_from_u32(v.symtab_count * S0_NPKG_SYMTAB_ENTRY_SIZE);
    rc = s0_checked_slice(bytes, len, v.symtab_off, symtab_len, &symtab_ptr, &symtab_len_sz);
    if (rc != S0_OK) { return rc; }
    rc = s0_checked_slice(bytes, len, v.metadata_off, v.metadata_len, &meta_ptr, &meta_len_sz);
    if (rc != S0_OK) { return rc; }
    rc = s0_checked_slice(bytes, len, v.exec_text_off, v.exec_text_len, &exec_ptr, &exec_len_sz);
    if (rc != S0_OK) { return rc; }
    rc = s0_checked_slice(bytes, len, v.payload_off, v.payload_len, &pay_ptr, &pay_len_sz);
    if (rc != S0_OK) { return rc; }
    rc = s0_checked_slice(bytes, len, v.witness_off, v.witness_len, &wit_ptr, &wit_len_sz);
    if (rc != S0_OK) { return rc; }
    rc = s0_checked_slice(bytes, len, v.approval_off, v.approval_len, &app_ptr, &app_len_sz);
    if (rc != S0_OK) { return rc; }

    regions[reg_count].start = 0u;
    regions[reg_count].end = S0_NPKG_HEADER_SIZE;
    reg_count++;
    if (symtab_len_sz > 0u) {
        regions[reg_count].start = (s0_usize)(symtab_ptr - bytes);
        regions[reg_count].end = regions[reg_count].start + symtab_len_sz;
        reg_count++;
    }
    if (meta_len_sz > 0u) {
        regions[reg_count].start = (s0_usize)(meta_ptr - bytes);
        regions[reg_count].end = regions[reg_count].start + meta_len_sz;
        reg_count++;
    }
    if (exec_len_sz > 0u) {
        regions[reg_count].start = (s0_usize)(exec_ptr - bytes);
        regions[reg_count].end = regions[reg_count].start + exec_len_sz;
        reg_count++;
    }
    if (pay_len_sz > 0u) {
        regions[reg_count].start = (s0_usize)(pay_ptr - bytes);
        regions[reg_count].end = regions[reg_count].start + pay_len_sz;
        reg_count++;
    }
    if (wit_len_sz > 0u) {
        regions[reg_count].start = (s0_usize)(wit_ptr - bytes);
        regions[reg_count].end = regions[reg_count].start + wit_len_sz;
        reg_count++;
    }
    if (app_len_sz > 0u) {
        regions[reg_count].start = (s0_usize)(app_ptr - bytes);
        regions[reg_count].end = regions[reg_count].start + app_len_sz;
        reg_count++;
    }

    rc = s0_verify_zero_gaps(bytes, len, regions, reg_count);
    if (rc != S0_OK) {
        return rc;
    }

    s0_blake3_256(symtab_ptr, symtab_len_sz, sec_digest);
    if (!s0_ct_eq_32(sec_digest, v.symtab_blake3)) { return S0_ERR_NPKG_SECTION_HASH_MISMATCH; }
    s0_blake3_256(meta_ptr, meta_len_sz, sec_digest);
    if (!s0_ct_eq_32(sec_digest, v.metadata_blake3)) { return S0_ERR_NPKG_SECTION_HASH_MISMATCH; }
    s0_blake3_256(exec_ptr, exec_len_sz, sec_digest);
    if (!s0_ct_eq_32(sec_digest, v.exec_text_blake3)) { return S0_ERR_NPKG_SECTION_HASH_MISMATCH; }
    s0_blake3_256(pay_ptr, pay_len_sz, sec_digest);
    if (!s0_ct_eq_32(sec_digest, v.payload_blake3)) { return S0_ERR_NPKG_SECTION_HASH_MISMATCH; }
    if (!s0_ct_eq_32(v.artifact_blake3, v.payload_blake3)) { return S0_ERR_NPKG_ARTIFACT_HASH_MISMATCH; }
    s0_blake3_256(wit_ptr, wit_len_sz, sec_digest);
    if (!s0_ct_eq_32(sec_digest, v.witness_blake3)) { return S0_ERR_NPKG_SECTION_HASH_MISMATCH; }
    s0_blake3_256(app_ptr, app_len_sz, sec_digest);
    if (!s0_ct_eq_32(sec_digest, v.approval_blake3)) { return S0_ERR_NPKG_SECTION_HASH_MISMATCH; }

    rc = s0_validate_flat_symtab(
        symtab_ptr, symtab_len_sz, v.symtab_count,
        v.total_file_len, v.exec_text_off, v.exec_text_len,
        v.is_fat ? 1 : 0
    );
    if (rc != S0_OK) {
        return rc;
    }

    if (v.is_fat) {
        rc = s0_decode_nfat_directory(pay_ptr, pay_len_sz, check_elf_wx, &v);
        if (rc != S0_OK) {
            return rc;
        }
    } else if (check_elf_wx && pay_len_sz >= 4u && pay_ptr[0] == 0x7fu
               && pay_ptr[1] == 'E' && pay_ptr[2] == 'L' && pay_ptr[3] == 'F') {
        rc = s0_verify_elf64_wx(pay_ptr, pay_len_sz);
        if (rc != S0_OK) {
            return rc;
        }
    }

    if (out_view != 0) {
        s0_memcpy((s0_u8 *)out_view, (const s0_u8 *)&v, sizeof(v));
    }
    return S0_OK;
}

int s0_verify_npkg_container(
    const s0_u8 *bytes,
    s0_usize len,
    const s0_npkg_auth *auth,
    s0_npkg_view *out_view
) {
    s0_npkg_view v;
    int rc;

    if (bytes == 0 || auth == 0) {
        return S0_ERR_NULL_ARG;
    }
    rc = s0_verify_npkg_structural(bytes, len, auth->check_elf_wx, &v);
    if (rc != S0_OK) {
        return rc;
    }

    if (auth->mode == S0_NPKG_AUTH_STRUCTURAL_ONLY) {
        /* Structural-only mode */
    } else if (auth->mode == S0_NPKG_AUTH_KEYLESS_PIN) {
        if (!s0_ct_eq_32(v.spec_id, auth->expected_spec_id)) {
            return S0_ERR_NPKG_SPEC_ID_MISMATCH;
        }
        if (!s0_ct_eq_32(v.exec_text_blake3, auth->expected_exec_text_blake3)) {
            return S0_ERR_NPKG_EXEC_TEXT_HASH_MISMATCH;
        }
        if (auth->check_artifact_blake3
            && !s0_ct_eq_32(v.artifact_blake3, auth->expected_artifact_blake3)) {
            return S0_ERR_NPKG_ARTIFACT_HASH_MISMATCH;
        }
    } else if (auth->mode == S0_NPKG_AUTH_LMS_V1) {
        s0_u8 msg[S0_NPKG_LMS_MSG_V1_LEN];
        s0_npkg_lms_signing_msg_v1(&v, msg);
        rc = s0_verify_lms_wire(auth->pk_bytes, auth->pk_len, auth->sig_bytes, auth->sig_len,
                                msg, S0_NPKG_LMS_MSG_V1_LEN, 0);
        if (rc != S0_OK) {
            return S0_ERR_NPKG_LMS_SIGNATURE_INVALID;
        }
    } else if (auth->mode == S0_NPKG_AUTH_HSS_V1) {
        s0_u8 msg[S0_NPKG_LMS_MSG_V1_LEN];
        s0_npkg_lms_signing_msg_v1(&v, msg);
        rc = s0_verify_hss_l2_wire(auth->pk_bytes, auth->pk_len, auth->sig_bytes, auth->sig_len,
                                   msg, S0_NPKG_LMS_MSG_V1_LEN, 0);
        if (rc != S0_OK) {
            return S0_ERR_NPKG_LMS_SIGNATURE_INVALID;
        }
    } else if (auth->mode == S0_NPKG_AUTH_LMS_V2) {
        s0_u8 msg[S0_NPKG_LMS_MSG_V2_LEN];
        s0_npkg_lms_signing_msg_v2(&v, msg);
        rc = s0_verify_lms_wire(auth->pk_bytes, auth->pk_len, auth->sig_bytes, auth->sig_len,
                                msg, S0_NPKG_LMS_MSG_V2_LEN, 0);
        if (rc != S0_OK) {
            return S0_ERR_NPKG_LMS_SIGNATURE_INVALID;
        }
    } else if (auth->mode == S0_NPKG_AUTH_HSS_V2) {
        s0_u8 msg[S0_NPKG_LMS_MSG_V2_LEN];
        s0_npkg_lms_signing_msg_v2(&v, msg);
        rc = s0_verify_hss_l2_wire(auth->pk_bytes, auth->pk_len, auth->sig_bytes, auth->sig_len,
                                   msg, S0_NPKG_LMS_MSG_V2_LEN, 0);
        if (rc != S0_OK) {
            return S0_ERR_NPKG_LMS_SIGNATURE_INVALID;
        }
    } else {
        return S0_ERR_CLI_USAGE;
    }

    if (out_view != 0) {
        s0_memcpy((s0_u8 *)out_view, (const s0_u8 *)&v, sizeof(v));
    }
    return S0_OK;
}

/* =========================================================================
 * 5. Strict NLD1 Binary Merkle-Delta Wire Parser & Axiom/DAG Validator
 * ========================================================================= */

typedef struct {
    const s0_u8 *bytes;
    s0_usize     len;
    s0_usize     pos;
} s0_cursor;

static int s0_cur_u8(s0_cursor *c, s0_u8 *out) {
    if (c->pos >= c->len) {
        return S0_ERR_NLD1_TRUNCATED;
    }
    *out = c->bytes[c->pos];
    c->pos++;
    return S0_OK;
}

static int s0_cur_bool(s0_cursor *c, int *out) {
    s0_u8 b;
    int rc = s0_cur_u8(c, &b);
    if (rc != S0_OK) {
        return rc;
    }
    if (b == 0u) {
        *out = 0;
        return S0_OK;
    }
    if (b == 1u) {
        *out = 1;
        return S0_OK;
    }
    return S0_ERR_NLD1_INVALID_TAG;
}

static int s0_cur_var_u32(s0_cursor *c, s0_u32 *out) {
    s0_u32 acc = 0u;
    unsigned int shift = 0u;
    unsigned int step;
    for (step = 0u; step < 5u; step++) {
        s0_u8 b;
        int rc = s0_cur_u8(c, &b);
        if (rc != S0_OK) {
            return rc;
        }
        if (step == 4u && (b & 0xf0u) != 0u) {
            return S0_ERR_NLD1_INVALID_TAG;
        }
        if (step > 0u && b == 0u) {
            return S0_ERR_NLD1_INVALID_TAG;
        }
        acc |= ((s0_u32)(b & 0x7fu)) << shift;
        if ((b & 0x80u) == 0u) {
            *out = acc;
            return S0_OK;
        }
        shift += 7u;
    }
    return S0_ERR_NLD1_INVALID_TAG;
}

static int s0_cur_var_u64(s0_cursor *c, s0_u64 *out) {
    s0_u32 lo = 0u;
    s0_u32 hi = 0u;
    unsigned int shift = 0u;
    unsigned int step;
    for (step = 0u; step < 10u; step++) {
        s0_u8 b;
        s0_u32 chunk;
        int rc = s0_cur_u8(c, &b);
        if (rc != S0_OK) {
            return rc;
        }
        if (step == 9u && (b & 0xfeu) != 0u) {
            return S0_ERR_NLD1_INVALID_TAG;
        }
        if (step > 0u && b == 0u) {
            return S0_ERR_NLD1_INVALID_TAG;
        }
        chunk = (s0_u32)(b & 0x7fu);
        if (shift < 32u) {
            lo |= chunk << shift;
            if (shift + 7u > 32u) {
                hi |= chunk >> (32u - shift);
            }
        } else {
            hi |= chunk << (shift - 32u);
        }
        if ((b & 0x80u) == 0u) {
            out->lo = lo;
            out->hi = hi;
            return S0_OK;
        }
        shift += 7u;
    }
    return S0_ERR_NLD1_INVALID_TAG;
}

/* Verus dag_scc_core::is_valid_delta_str_segment parity */
static int s0_is_valid_delta_str_segment(const s0_u8 *s, s0_usize len) {
    s0_usize i;
    int all_digits;
    if (len == 0u) {
        return 0;
    }
    for (i = 0u; i < len; i++) {
        if (s[i] == '.' || s[i] < 0x20u || s[i] == 0x7fu) {
            return 0;
        }
    }
    if (len >= 2u && s[0] == '#') {
        all_digits = 1;
        for (i = 1u; i < len; i++) {
            if (s[i] < '0' || s[i] > '9') {
                all_digits = 0;
                break;
            }
        }
        if (all_digits) {
            return 0;
        }
    }
    return 1;
}

static int s0_is_canonical_decimal_nat(const s0_u8 *s, s0_usize len) {
    s0_usize i;
    if (len == 0u) {
        return 0;
    }
    if (len > 1u && s[0] == '0') {
        return 0;
    }
    for (i = 0u; i < len; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
    }
    return 1;
}

static void s0_nld1_compute_payload_digest(
    const s0_u8 header_prefix_64[64],
    const s0_u8 *payload,
    s0_usize payload_len,
    s0_u8 out[32]
) {
    static const s0_u8 dom[27] = "noble-lean-delta-export/v1";
    s0_blake3_ctx ctx;
    s0_u8 nul = 0u;
    s0_blake3_init(&ctx);
    s0_blake3_update(&ctx, dom, 26u);
    s0_blake3_update(&ctx, &nul, 1u);
    s0_blake3_update(&ctx, header_prefix_64, 64u);
    if (payload_len > 0u) {
        s0_blake3_update(&ctx, payload, payload_len);
    }
    s0_blake3_final(&ctx, out);
}

int s0_nld1_seal_digest(s0_u8 *wire, s0_usize len, s0_u8 out_digest[32]) {
    s0_u8 digest[32];
    if (wire == 0) {
        return S0_ERR_NULL_ARG;
    }
    if (len < S0_NLD1_HEADER_BYTES) {
        return S0_ERR_NLD1_TRUNCATED;
    }
    s0_nld1_compute_payload_digest(wire, wire + S0_NLD1_HEADER_BYTES,
                                   len - S0_NLD1_HEADER_BYTES, digest);
    s0_memcpy(wire + 64u, digest, 32u);
    if (out_digest != 0) {
        s0_memcpy(out_digest, digest, 32u);
    }
    return S0_OK;
}

/* Format u64 in decimal without division-by-10 on 64-bit types (works on 32-bit C89). */
static s0_usize s0_u64_to_dec(s0_u64 v, s0_u8 out[24]) {
    s0_u8 rev[24];
    s0_usize n = 0u;
    s0_usize i;
    if (s0_u64_is_zero(v)) {
        out[0] = '0';
        return 1u;
    }
    while (!s0_u64_is_zero(v)) {
        /* Divide 64-bit (hi:lo) by 10 using 16-bit limbs. */
        s0_u32 limbs[4];
        s0_u32 rem = 0u;
        int k;
        limbs[3] = (v.hi >> 16) & 0xffffu;
        limbs[2] = v.hi & 0xffffu;
        limbs[1] = (v.lo >> 16) & 0xffffu;
        limbs[0] = v.lo & 0xffffu;
        for (k = 3; k >= 0; k--) {
            s0_u32 cur = (rem << 16) | limbs[k];
            limbs[k] = cur / 10u;
            rem = cur % 10u;
        }
        rev[n++] = (s0_u8)('0' + rem);
        v.hi = (limbs[3] << 16) | limbs[2];
        v.lo = (limbs[1] << 16) | limbs[0];
    }
    for (i = 0u; i < n; i++) {
        out[i] = rev[n - 1u - i];
    }
    return n;
}

/* Stream canonical dotted display name of name_idx into a BLAKE3 digest & optional small buffer. */
static void s0_nld1_hash_and_render_name(
    s0_nld1_arena *arena,
    const s0_u8 *wire,
    s0_u32 name_idx,
    s0_u8 out_hash[32],
    char *out_buf,
    s0_usize out_cap,
    s0_usize *out_len
) {
    s0_u32 count = 0u;
    s0_u32 cur = name_idx;
    s0_blake3_ctx hctx;
    s0_usize pos = 0u;
    s0_u32 idx;

    while (cur != 0u && count < S0_NLD1_MAX_DEPTH) {
        arena->name_chain[count++] = cur;
        cur = arena->names[cur - 1u].parent;
    }

    s0_blake3_init(&hctx);
    for (idx = 0u; idx < count; idx++) {
        const s0_nld1_name_entry *ent = &arena->names[arena->name_chain[count - 1u - idx] - 1u];
        if (idx > 0u) {
            s0_u8 dot = '.';
            s0_blake3_update(&hctx, &dot, 1u);
            if (out_buf != 0 && pos + 1u < out_cap) {
                out_buf[pos] = '.';
            }
            pos++;
        }
        if (ent->tag == S0_NLD1_NAME_STR) {
            const s0_nld1_str_ref *sr = &arena->strings[ent->str_idx];
            const s0_u8 *sp = wire + sr->off;
            s0_blake3_update(&hctx, sp, (s0_usize)sr->len);
            if (out_buf != 0) {
                s0_usize k;
                for (k = 0u; k < (s0_usize)sr->len; k++) {
                    if (pos + 1u < out_cap) {
                        out_buf[pos] = (char)sp[k];
                    }
                    pos++;
                }
            } else {
                pos += (s0_usize)sr->len;
            }
        } else {
            s0_u8 hash_ch = '#';
            s0_u8 dec[24];
            s0_usize dlen = s0_u64_to_dec(ent->num_val, dec);
            s0_blake3_update(&hctx, &hash_ch, 1u);
            s0_blake3_update(&hctx, dec, dlen);
            if (out_buf != 0) {
                s0_usize k;
                if (pos + 1u < out_cap) {
                    out_buf[pos] = '#';
                }
                pos++;
                for (k = 0u; k < dlen; k++) {
                    if (pos + 1u < out_cap) {
                        out_buf[pos] = (char)dec[k];
                    }
                    pos++;
                }
            } else {
                pos += 1u + dlen;
            }
        }
    }
    if (out_buf != 0 && out_cap > 0u) {
        s0_usize term = (pos < out_cap) ? pos : (out_cap - 1u);
        out_buf[term] = '\0';
    }
    if (out_len != 0) {
        *out_len = pos;
    }
    if (out_hash != 0) {
        s0_blake3_final(&hctx, out_hash);
    }
}

static int s0_is_permitted_axiom_name(const char *name, s0_usize full_len) {
    if (full_len == 7u && s0_cstreq(name, "propext")) {
        return 1;
    }
    if (full_len == 16u && s0_cstreq(name, "Classical.choice")) {
        return 1;
    }
    if (full_len == 10u && s0_cstreq(name, "Quot.sound")) {
        return 1;
    }
    return 0;
}

static int s0_is_forbidden_native_const(const char *name, s0_usize full_len) {
    if (full_len == 7u && s0_cstreq(name, "sorryAx")) {
        return 1;
    }
    if (full_len == 17u && s0_cstreq(name, "Lean.ofReduceBool")) {
        return 1;
    }
    if (full_len == 16u && s0_cstreq(name, "Lean.ofReduceNat")) {
        return 1;
    }
    if (full_len == 18u && s0_cstreq(name, "Lean.trustCompiler")) {
        return 1;
    }
    return 0;
}

static int s0_nld1_check_decl_cycles(s0_nld1_arena *arena, s0_u32 decl_count, s0_u32 expr_count) {
    s0_u32 d;
    s0_u32 i;

    for (d = 0u; d < decl_count; d++) {
        arena->edge_head[d] = 0xffffffffu;
        arena->visit_color[d] = 0u;
    }
    arena->edge_count = 0u;
    for (i = 0u; i < expr_count; i++) {
        arena->expr_mark[i] = 0u;
    }
    arena->expr_mark_gen = 0u;

    /* For each delta Def/Thm/Opaque, iteratively traverse its type & value exprs
     * to record edges to any delta Def/Thm/Opaque declaration referenced by Const. */
    for (d = 0u; d < decl_count; d++) {
        s0_u8 kind = arena->decls[d].kind;
        s0_u32 sp = 0u;
        if (kind != S0_NLD1_DECL_DEF && kind != S0_NLD1_DECL_THM && kind != S0_NLD1_DECL_OPAQUE) {
            continue;
        }
        arena->expr_mark_gen++;
        arena->expr_stack[sp++] = arena->decls[d].type_expr;
        if (arena->decls[d].has_value_expr) {
            arena->expr_stack[sp++] = arena->decls[d].value_expr;
        }
        while (sp > 0u) {
            s0_u32 e = arena->expr_stack[--sp];
            s0_u8 etag;
            if (arena->expr_mark[e] == arena->expr_mark_gen) {
                continue;
            }
            arena->expr_mark[e] = arena->expr_mark_gen;
            etag = arena->expr_tags[e];
            if (etag == S0_NLD1_EXPR_CONST) {
                s0_u32 cname = arena->expr_c0[e];
                s0_u32 tgt;
                for (tgt = 0u; tgt < decl_count; tgt++) {
                    if (arena->decls[tgt].name_idx == cname) {
                        s0_u8 tkind = arena->decls[tgt].kind;
                        if (tkind == S0_NLD1_DECL_DEF || tkind == S0_NLD1_DECL_THM
                            || tkind == S0_NLD1_DECL_OPAQUE) {
                            if (tgt == d) {
                                return S0_ERR_NLD1_DECL_CYCLE;
                            }
                            if (arena->edge_count >= S0_NLD1_ARENA_DECL_EDGES) {
                                return S0_ERR_NLD1_LIMIT_EXCEEDED;
                            }
                            arena->edge_to[arena->edge_count] = tgt;
                            arena->edge_next[arena->edge_count] = arena->edge_head[d];
                            arena->edge_head[d] = arena->edge_count;
                            arena->edge_count++;
                        }
                        break;
                    }
                }
            } else if (etag == S0_NLD1_EXPR_APP || etag == S0_NLD1_EXPR_LAM
                       || etag == S0_NLD1_EXPR_FORALL) {
                if (sp + 2u > S0_NLD1_ARENA_EXPRS) {
                    return S0_ERR_NLD1_LIMIT_EXCEEDED;
                }
                arena->expr_stack[sp++] = arena->expr_c0[e];
                arena->expr_stack[sp++] = arena->expr_c1[e];
            } else if (etag == S0_NLD1_EXPR_LET) {
                if (sp + 3u > S0_NLD1_ARENA_EXPRS) {
                    return S0_ERR_NLD1_LIMIT_EXCEEDED;
                }
                arena->expr_stack[sp++] = arena->expr_c0[e];
                arena->expr_stack[sp++] = arena->expr_c1[e];
                arena->expr_stack[sp++] = arena->expr_c2[e];
            } else if (etag == S0_NLD1_EXPR_PROJ) {
                if (sp + 1u > S0_NLD1_ARENA_EXPRS) {
                    return S0_ERR_NLD1_LIMIT_EXCEEDED;
                }
                arena->expr_stack[sp++] = arena->expr_c0[e];
            }
        }
    }

    /* Iterative 3-color DFS cycle detection (0=unvisited, 1=visiting, 2=done). */
    for (d = 0u; d < decl_count; d++) {
        s0_u32 top = 0u;
        if (arena->visit_color[d] != 0u) {
            continue;
        }
        arena->visit_color[d] = 1u;
        arena->dfs_node[0] = d;
        arena->dfs_edge[0] = arena->edge_head[d];
        top = 1u;
        while (top > 0u) {
            s0_u32 u = arena->dfs_node[top - 1u];
            s0_u32 ei = arena->dfs_edge[top - 1u];
            if (ei == 0xffffffffu) {
                arena->visit_color[u] = 2u;
                top--;
            } else {
                s0_u32 v = arena->edge_to[ei];
                arena->dfs_edge[top - 1u] = arena->edge_next[ei];
                if (arena->visit_color[v] == 1u) {
                    return S0_ERR_NLD1_DECL_CYCLE;
                }
                if (arena->visit_color[v] == 0u) {
                    arena->visit_color[v] = 1u;
                    arena->dfs_node[top] = v;
                    arena->dfs_edge[top] = arena->edge_head[v];
                    top++;
                }
            }
        }
    }
    return S0_OK;
}

int s0_verify_nld1(
    const s0_u8 *wire,
    s0_usize len,
    const s0_nld1_policy *policy,
    s0_nld1_arena *arena,
    s0_nld1_summary *out_summary
) {
    s0_nld1_summary sum;
    s0_u8 computed_digest[32];
    s0_cursor cur;
    s0_u32 i;
    s0_u32 d_idx;
    int rc;

    if (wire == 0 || arena == 0) {
        return S0_ERR_NULL_ARG;
    }
    if (len > S0_NLD1_MAX_WIRE_BYTES) {
        return S0_ERR_NLD1_WIRE_TOO_LARGE;
    }
    if (len < S0_NLD1_HEADER_BYTES) {
        return S0_ERR_NLD1_TRUNCATED;
    }
    if (wire[0] != 'N' || wire[1] != 'L' || wire[2] != 'D' || wire[3] != '1') {
        return S0_ERR_NLD1_BAD_MAGIC;
    }

    s0_memset((s0_u8 *)&sum, 0u, sizeof(sum));
    sum.version = s0_read_u16_le(wire, 4u);
    sum.flags = s0_read_u16_le(wire, 6u);
    if (sum.version != S0_NLD1_VERSION) {
        return S0_ERR_NLD1_UNSUPPORTED_VERSION;
    }
    if (sum.flags != 0u) {
        return S0_ERR_NLD1_INVALID_FLAGS;
    }

    s0_memcpy(sum.base_closure_blake3, wire + 8u, 32u);
    sum.base_decl_count = s0_read_u32_le(wire, 40u);
    sum.delta_decl_count = s0_read_u32_le(wire, 44u);
    sum.string_table_len = s0_read_u32_le(wire, 48u);
    sum.name_table_len = s0_read_u32_le(wire, 52u);
    sum.level_table_len = s0_read_u32_le(wire, 56u);
    sum.expr_table_len = s0_read_u32_le(wire, 60u);
    s0_memcpy(sum.delta_payload_blake3, wire + 64u, 32u);

    /* Authenticate domain-separated BLAKE3 BEFORE parsing any payload tables. */
    s0_nld1_compute_payload_digest(wire, wire + S0_NLD1_HEADER_BYTES,
                                   len - S0_NLD1_HEADER_BYTES, computed_digest);
    if (!s0_ct_eq_32(computed_digest, sum.delta_payload_blake3)) {
        return S0_ERR_NLD1_PAYLOAD_HASH_MISMATCH;
    }

    /* Check pinned base closure policy if provided. */
    if (policy != 0) {
        if (policy->pin_base_closure
            && !s0_ct_eq_32(sum.base_closure_blake3, policy->expected_base_closure_blake3)) {
            return S0_ERR_NLD1_BASE_CLOSURE_MISMATCH;
        }
        if (policy->pin_base_decl_count
            && sum.base_decl_count != policy->expected_base_decl_count) {
            return S0_ERR_NLD1_BASE_CLOSURE_MISMATCH;
        }
    }

    if (sum.base_decl_count > S0_NLD1_MAX_BASE_DECLS
        || sum.string_table_len > S0_NLD1_ARENA_STRINGS
        || sum.name_table_len > S0_NLD1_ARENA_NAMES
        || sum.level_table_len > S0_NLD1_ARENA_LEVELS
        || sum.expr_table_len > S0_NLD1_ARENA_EXPRS
        || sum.delta_decl_count > S0_NLD1_ARENA_DECLS) {
        return S0_ERR_NLD1_LIMIT_EXCEEDED;
    }

    cur.bytes = wire;
    cur.len = len;
    cur.pos = S0_NLD1_HEADER_BYTES;

    /* 1. string_table */
    for (i = 0u; i < sum.string_table_len; i++) {
        s0_u32 slen;
        rc = s0_cur_var_u32(&cur, &slen);
        if (rc != S0_OK) { return rc; }
        if (slen > S0_NLD1_MAX_STRING_BYTES) {
            return S0_ERR_NLD1_LIMIT_EXCEEDED;
        }
        if ((s0_usize)slen > cur.len - cur.pos) {
            return S0_ERR_NLD1_TRUNCATED;
        }
        if (!s0_is_valid_utf8(wire + cur.pos, (s0_usize)slen)) {
            return S0_ERR_NLD1_INVALID_UTF8;
        }
        arena->strings[i].off = cur.pos;
        arena->strings[i].len = slen;
        cur.pos += (s0_usize)slen;
    }

    /* 2. name_table (1-based; strict parent < i DAG acyclicity) */
    for (i = 1u; i <= sum.name_table_len; i++) {
        s0_u8 tag;
        s0_u32 parent;
        s0_u32 parent_depth;
        s0_u32 depth;
        rc = s0_cur_u8(&cur, &tag);
        if (rc != S0_OK) { return rc; }
        rc = s0_cur_var_u32(&cur, &parent);
        if (rc != S0_OK) { return rc; }
        if (parent >= i) {
            return S0_ERR_NLD1_INVALID_INDEX;
        }
        parent_depth = (parent == 0u) ? 0u : (s0_u32)arena->names[parent - 1u].depth;
        depth = parent_depth + 1u;
        if (depth > S0_NLD1_MAX_DEPTH) {
            return S0_ERR_NLD1_DEPTH_EXCEEDED;
        }
        arena->names[i - 1u].tag = tag;
        arena->names[i - 1u].parent = parent;
        arena->names[i - 1u].str_idx = 0u;
        arena->names[i - 1u].num_val = s0_u64_make(0u, 0u);
        arena->names[i - 1u].depth = (s0_u16)depth;

        if (tag == S0_NLD1_NAME_STR) {
            s0_u32 str_idx;
            rc = s0_cur_var_u32(&cur, &str_idx);
            if (rc != S0_OK) { return rc; }
            if (str_idx >= sum.string_table_len) {
                return S0_ERR_NLD1_INVALID_INDEX;
            }
            if (!s0_is_valid_delta_str_segment(wire + arena->strings[str_idx].off,
                                               (s0_usize)arena->strings[str_idx].len)) {
                return S0_ERR_NLD1_INVALID_UTF8;
            }
            arena->names[i - 1u].str_idx = str_idx;
        } else if (tag == S0_NLD1_NAME_NUM) {
            s0_u64 num_val;
            rc = s0_cur_var_u64(&cur, &num_val);
            if (rc != S0_OK) { return rc; }
            arena->names[i - 1u].num_val = num_val;
        } else {
            return S0_ERR_NLD1_INVALID_TAG;
        }
    }

    /* 3. level_table (1-based; strict child < i DAG acyclicity) */
    for (i = 1u; i <= sum.level_table_len; i++) {
        s0_u8 tag;
        s0_u32 depth;
        rc = s0_cur_u8(&cur, &tag);
        if (rc != S0_OK) { return rc; }
        if (tag == S0_NLD1_LVL_SUCC) {
            s0_u32 a;
            s0_u32 da;
            rc = s0_cur_var_u32(&cur, &a);
            if (rc != S0_OK) { return rc; }
            if (a >= i) { return S0_ERR_NLD1_INVALID_INDEX; }
            da = (a == 0u) ? 0u : (s0_u32)arena->level_depths[a - 1u];
            depth = da + 1u;
        } else if (tag == S0_NLD1_LVL_MAX || tag == S0_NLD1_LVL_IMAX) {
            s0_u32 a;
            s0_u32 b;
            s0_u32 da;
            s0_u32 db;
            rc = s0_cur_var_u32(&cur, &a);
            if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u32(&cur, &b);
            if (rc != S0_OK) { return rc; }
            if (a >= i || b >= i) { return S0_ERR_NLD1_INVALID_INDEX; }
            da = (a == 0u) ? 0u : (s0_u32)arena->level_depths[a - 1u];
            db = (b == 0u) ? 0u : (s0_u32)arena->level_depths[b - 1u];
            depth = ((da > db) ? da : db) + 1u;
        } else if (tag == S0_NLD1_LVL_PARAM) {
            s0_u32 nm;
            rc = s0_cur_var_u32(&cur, &nm);
            if (rc != S0_OK) { return rc; }
            if (nm == 0u || nm > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            depth = 1u;
        } else {
            return S0_ERR_NLD1_INVALID_TAG;
        }
        if (depth > S0_NLD1_MAX_DEPTH) {
            return S0_ERR_NLD1_DEPTH_EXCEEDED;
        }
        arena->level_depths[i - 1u] = (s0_u16)depth;
    }

    /* 4. expr_table (0-based; strict child < i DAG acyclicity + forbidden native axiom guard) */
    for (i = 0u; i < sum.expr_table_len; i++) {
        s0_u8 tag;
        s0_u32 depth = 1u;
        rc = s0_cur_u8(&cur, &tag);
        if (rc != S0_OK) { return rc; }
        arena->expr_tags[i] = tag;
        arena->expr_c0[i] = 0u;
        arena->expr_c1[i] = 0u;
        arena->expr_c2[i] = 0u;

        if (tag == S0_NLD1_EXPR_BVAR) {
            s0_u64 bv;
            rc = s0_cur_var_u64(&cur, &bv);
            if (rc != S0_OK) { return rc; }
        } else if (tag == S0_NLD1_EXPR_SORT) {
            s0_u32 lid;
            rc = s0_cur_var_u32(&cur, &lid);
            if (rc != S0_OK) { return rc; }
            if (lid > sum.level_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
        } else if (tag == S0_NLD1_EXPR_CONST) {
            s0_u32 nm;
            s0_u32 us_len;
            s0_u32 k;
            char name_buf[64];
            s0_usize full_len = 0u;
            rc = s0_cur_var_u32(&cur, &nm);
            if (rc != S0_OK) { return rc; }
            if (nm == 0u || nm > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            rc = s0_cur_var_u32(&cur, &us_len);
            if (rc != S0_OK) { return rc; }
            if (us_len > S0_NLD1_MAX_LIST_ITEMS) { return S0_ERR_NLD1_LIMIT_EXCEEDED; }
            for (k = 0u; k < us_len; k++) {
                s0_u32 uid;
                rc = s0_cur_var_u32(&cur, &uid);
                if (rc != S0_OK) { return rc; }
                if (uid > sum.level_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            }
            s0_nld1_hash_and_render_name(arena, wire, nm, 0, name_buf, sizeof(name_buf), &full_len);
            if (s0_is_forbidden_native_const(name_buf, full_len)) {
                return S0_ERR_NLD1_FORBIDDEN_AXIOM;
            }
            arena->expr_c0[i] = nm;
        } else if (tag == S0_NLD1_EXPR_APP) {
            s0_u32 fn_e;
            s0_u32 arg_e;
            s0_u32 df;
            s0_u32 da;
            rc = s0_cur_var_u32(&cur, &fn_e);
            if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u32(&cur, &arg_e);
            if (rc != S0_OK) { return rc; }
            if (fn_e >= i || arg_e >= i) { return S0_ERR_NLD1_INVALID_INDEX; }
            df = (s0_u32)arena->expr_depths[fn_e];
            da = (s0_u32)arena->expr_depths[arg_e];
            depth = ((df > da) ? df : da) + 1u;
            arena->expr_c0[i] = fn_e;
            arena->expr_c1[i] = arg_e;
        } else if (tag == S0_NLD1_EXPR_LAM || tag == S0_NLD1_EXPR_FORALL) {
            s0_u32 bname;
            s0_u8 binfo;
            s0_u32 ty;
            s0_u32 body;
            s0_u32 dt;
            s0_u32 db;
            rc = s0_cur_var_u32(&cur, &bname);
            if (rc != S0_OK) { return rc; }
            if (bname > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            rc = s0_cur_u8(&cur, &binfo);
            if (rc != S0_OK) { return rc; }
            if (binfo > 3u) { return S0_ERR_NLD1_INVALID_TAG; }
            rc = s0_cur_var_u32(&cur, &ty);
            if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u32(&cur, &body);
            if (rc != S0_OK) { return rc; }
            if (ty >= i || body >= i) { return S0_ERR_NLD1_INVALID_INDEX; }
            dt = (s0_u32)arena->expr_depths[ty];
            db = (s0_u32)arena->expr_depths[body];
            depth = ((dt > db) ? dt : db) + 1u;
            arena->expr_c0[i] = ty;
            arena->expr_c1[i] = body;
        } else if (tag == S0_NLD1_EXPR_LET) {
            s0_u32 dname;
            int nondep;
            s0_u32 ty;
            s0_u32 val;
            s0_u32 body;
            s0_u32 dmax;
            rc = s0_cur_var_u32(&cur, &dname);
            if (rc != S0_OK) { return rc; }
            if (dname > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            rc = s0_cur_bool(&cur, &nondep);
            if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u32(&cur, &ty);
            if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u32(&cur, &val);
            if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u32(&cur, &body);
            if (rc != S0_OK) { return rc; }
            if (ty >= i || val >= i || body >= i) { return S0_ERR_NLD1_INVALID_INDEX; }
            dmax = (s0_u32)arena->expr_depths[ty];
            if ((s0_u32)arena->expr_depths[val] > dmax) { dmax = (s0_u32)arena->expr_depths[val]; }
            if ((s0_u32)arena->expr_depths[body] > dmax) { dmax = (s0_u32)arena->expr_depths[body]; }
            depth = dmax + 1u;
            arena->expr_c0[i] = ty;
            arena->expr_c1[i] = val;
            arena->expr_c2[i] = body;
        } else if (tag == S0_NLD1_EXPR_NAT_LIT) {
            s0_u32 si;
            rc = s0_cur_var_u32(&cur, &si);
            if (rc != S0_OK) { return rc; }
            if (si >= sum.string_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            if (!s0_is_canonical_decimal_nat(wire + arena->strings[si].off,
                                             (s0_usize)arena->strings[si].len)) {
                return S0_ERR_NLD1_INVALID_NAT_LIT;
            }
        } else if (tag == S0_NLD1_EXPR_STR_LIT) {
            s0_u32 si;
            rc = s0_cur_var_u32(&cur, &si);
            if (rc != S0_OK) { return rc; }
            if (si >= sum.string_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
        } else if (tag == S0_NLD1_EXPR_PROJ) {
            s0_u32 tname;
            s0_u64 pidx;
            s0_u32 sexpr;
            rc = s0_cur_var_u32(&cur, &tname);
            if (rc != S0_OK) { return rc; }
            if (tname == 0u || tname > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            rc = s0_cur_var_u64(&cur, &pidx);
            if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u32(&cur, &sexpr);
            if (rc != S0_OK) { return rc; }
            if (sexpr >= i) { return S0_ERR_NLD1_INVALID_INDEX; }
            depth = (s0_u32)arena->expr_depths[sexpr] + 1u;
            arena->expr_c0[i] = sexpr;
        } else {
            return S0_ERR_NLD1_INVALID_TAG;
        }

        if (depth > S0_NLD1_MAX_DEPTH) {
            return S0_ERR_NLD1_DEPTH_EXCEEDED;
        }
        arena->expr_depths[i] = (s0_u16)depth;
    }

    /* 5. delta_decls */
    for (d_idx = 0u; d_idx < sum.delta_decl_count; d_idx++) {
        s0_u8 ktag;
        s0_u32 nm;
        s0_u32 lp_len;
        s0_u32 type_expr;
        s0_u32 k;
        s0_u32 prev;
        char name_buf[64];
        s0_usize full_len = 0u;

        rc = s0_cur_u8(&cur, &ktag);
        if (rc != S0_OK) { return rc; }
        if (ktag > S0_NLD1_DECL_REC) { return S0_ERR_NLD1_INVALID_TAG; }

        rc = s0_cur_var_u32(&cur, &nm);
        if (rc != S0_OK) { return rc; }
        if (nm == 0u || nm > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }

        rc = s0_cur_var_u32(&cur, &lp_len);
        if (rc != S0_OK) { return rc; }
        if (lp_len > S0_NLD1_MAX_LIST_ITEMS) { return S0_ERR_NLD1_LIMIT_EXCEEDED; }
        for (k = 0u; k < lp_len; k++) {
            s0_u32 lp;
            rc = s0_cur_var_u32(&cur, &lp);
            if (rc != S0_OK) { return rc; }
            if (lp == 0u || lp > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
        }

        rc = s0_cur_var_u32(&cur, &type_expr);
        if (rc != S0_OK) { return rc; }
        if (type_expr >= sum.expr_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }

        arena->decls[d_idx].kind = ktag;
        arena->decls[d_idx].name_idx = nm;
        arena->decls[d_idx].type_expr = type_expr;
        arena->decls[d_idx].has_value_expr = 0;
        arena->decls[d_idx].value_expr = 0u;

        s0_nld1_hash_and_render_name(arena, wire, nm, arena->decls[d_idx].name_hash,
                                     name_buf, sizeof(name_buf), &full_len);

        /* Reject duplicate declaration name index OR distinct name_table collision. */
        for (prev = 0u; prev < d_idx; prev++) {
            if (arena->decls[prev].name_idx == nm
                || s0_ct_eq_32(arena->decls[prev].name_hash, arena->decls[d_idx].name_hash)) {
                return S0_ERR_NLD1_DUPLICATE_DECL;
            }
        }

        if (ktag == S0_NLD1_DECL_AXIOM) {
            if (!s0_is_permitted_axiom_name(name_buf, full_len)) {
                return S0_ERR_NLD1_FORBIDDEN_AXIOM;
            }
            sum.axiom_count++;
        } else if (ktag == S0_NLD1_DECL_DEF) {
            s0_u32 val_e;
            s0_u8 htag;
            rc = s0_cur_var_u32(&cur, &val_e);
            if (rc != S0_OK) { return rc; }
            if (val_e >= sum.expr_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            rc = s0_cur_u8(&cur, &htag);
            if (rc != S0_OK) { return rc; }
            if (htag == 2u) {
                s0_u32 hval;
                rc = s0_cur_var_u32(&cur, &hval);
                if (rc != S0_OK) { return rc; }
            } else if (htag > 2u) {
                return S0_ERR_NLD1_INVALID_TAG;
            }
            arena->decls[d_idx].has_value_expr = 1;
            arena->decls[d_idx].value_expr = val_e;
            sum.def_count++;
        } else if (ktag == S0_NLD1_DECL_THM || ktag == S0_NLD1_DECL_OPAQUE) {
            s0_u32 val_e;
            rc = s0_cur_var_u32(&cur, &val_e);
            if (rc != S0_OK) { return rc; }
            if (val_e >= sum.expr_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            arena->decls[d_idx].has_value_expr = 1;
            arena->decls[d_idx].value_expr = val_e;
            if (ktag == S0_NLD1_DECL_THM) {
                sum.thm_count++;
            }
        } else if (ktag == S0_NLD1_DECL_QUOT) {
            s0_u8 qtag;
            rc = s0_cur_u8(&cur, &qtag);
            if (rc != S0_OK) { return rc; }
            if (qtag > 3u) { return S0_ERR_NLD1_INVALID_TAG; }
        } else if (ktag == S0_NLD1_DECL_IND) {
            s0_u64 num_params;
            s0_u64 num_indices;
            s0_u32 all_len;
            s0_u32 ctors_len;
            s0_u8 ind_flags;
            s0_u64 num_nested;
            rc = s0_cur_var_u64(&cur, &num_params);
            if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u64(&cur, &num_indices);
            if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u32(&cur, &all_len);
            if (rc != S0_OK) { return rc; }
            if (all_len > S0_NLD1_MAX_LIST_ITEMS) { return S0_ERR_NLD1_LIMIT_EXCEEDED; }
            for (k = 0u; k < all_len; k++) {
                s0_u32 a;
                rc = s0_cur_var_u32(&cur, &a);
                if (rc != S0_OK) { return rc; }
                if (a == 0u || a > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            }
            rc = s0_cur_var_u32(&cur, &ctors_len);
            if (rc != S0_OK) { return rc; }
            if (ctors_len > S0_NLD1_MAX_LIST_ITEMS) { return S0_ERR_NLD1_LIMIT_EXCEEDED; }
            for (k = 0u; k < ctors_len; k++) {
                s0_u32 c;
                rc = s0_cur_var_u32(&cur, &c);
                if (rc != S0_OK) { return rc; }
                if (c == 0u || c > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            }
            rc = s0_cur_u8(&cur, &ind_flags);
            if (rc != S0_OK) { return rc; }
            if ((ind_flags & ~0x03u) != 0u) { return S0_ERR_NLD1_INVALID_TAG; }
            rc = s0_cur_var_u64(&cur, &num_nested);
            if (rc != S0_OK) { return rc; }
            if ((policy == 0 || policy->reject_unpinned_nested) && !s0_u64_is_zero(num_nested)) {
                return S0_ERR_NLD1_UNPINNED_NESTED;
            }
        } else if (ktag == S0_NLD1_DECL_CTOR) {
            s0_u32 induct;
            s0_u64 tmp64;
            rc = s0_cur_var_u32(&cur, &induct);
            if (rc != S0_OK) { return rc; }
            if (induct == 0u || induct > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            rc = s0_cur_var_u64(&cur, &tmp64); if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u64(&cur, &tmp64); if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u64(&cur, &tmp64); if (rc != S0_OK) { return rc; }
        } else if (ktag == S0_NLD1_DECL_REC) {
            s0_u32 all_len;
            s0_u64 tmp64;
            int k_flag;
            s0_u32 rules_len;
            rc = s0_cur_var_u32(&cur, &all_len);
            if (rc != S0_OK) { return rc; }
            if (all_len > S0_NLD1_MAX_LIST_ITEMS) { return S0_ERR_NLD1_LIMIT_EXCEEDED; }
            for (k = 0u; k < all_len; k++) {
                s0_u32 a;
                rc = s0_cur_var_u32(&cur, &a);
                if (rc != S0_OK) { return rc; }
                if (a == 0u || a > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            }
            rc = s0_cur_var_u64(&cur, &tmp64); if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u64(&cur, &tmp64); if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u64(&cur, &tmp64); if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u64(&cur, &tmp64); if (rc != S0_OK) { return rc; }
            rc = s0_cur_bool(&cur, &k_flag); if (rc != S0_OK) { return rc; }
            rc = s0_cur_var_u32(&cur, &rules_len);
            if (rc != S0_OK) { return rc; }
            if (rules_len > S0_NLD1_MAX_LIST_ITEMS) { return S0_ERR_NLD1_LIMIT_EXCEEDED; }
            for (k = 0u; k < rules_len; k++) {
                s0_u32 r_ctor;
                s0_u64 r_nfields;
                s0_u32 r_rhs;
                rc = s0_cur_var_u32(&cur, &r_ctor);
                if (rc != S0_OK) { return rc; }
                if (r_ctor == 0u || r_ctor > sum.name_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
                rc = s0_cur_var_u64(&cur, &r_nfields);
                if (rc != S0_OK) { return rc; }
                rc = s0_cur_var_u32(&cur, &r_rhs);
                if (rc != S0_OK) { return rc; }
                if (r_rhs >= sum.expr_table_len) { return S0_ERR_NLD1_INVALID_INDEX; }
            }
        }
    }

    if (cur.pos != cur.len) {
        return S0_ERR_NLD1_TRAILING_BYTES;
    }

    /* Check delta Def/Thm/Opaque declaration dependency graph acyclicity. */
    rc = s0_nld1_check_decl_cycles(arena, sum.delta_decl_count, sum.expr_table_len);
    if (rc != S0_OK) {
        return rc;
    }

    if (out_summary != 0) {
        s0_memcpy((s0_u8 *)out_summary, (const s0_u8 *)&sum, sizeof(sum));
    }
    return S0_OK;
}

/* =========================================================================
 * 6. Minimal CLI Entrypoint (disabled under STAGE0_FREESTANDING / STAGE0_NO_MAIN)
 * ========================================================================= */

#if !defined(STAGE0_FREESTANDING) && !defined(STAGE0_NO_MAIN)
#include <stdio.h>

#define S0_CLI_MAX_FILE (16u * 1024u * 1024u)

static s0_u8         g_cli_buf[S0_CLI_MAX_FILE];
static s0_u8         g_cli_pk[128];
static s0_u8         g_cli_sig[4096];
static s0_nld1_arena g_cli_arena;

static int s0_cli_read_file(const char *path, s0_u8 *buf, s0_usize cap, s0_usize *out_len) {
    FILE *fp;
    s0_usize total = 0u;
    s0_usize n;
    fp = fopen(path, "rb");
    if (fp == 0) {
        return S0_ERR_IO;
    }
    while (total < cap) {
        n = (s0_usize)fread(buf + total, 1u, cap - total, fp);
        total += n;
        if (n == 0u) {
            break;
        }
    }
    if (!feof(fp)) {
        fclose(fp);
        return S0_ERR_IO;
    }
    fclose(fp);
    *out_len = total;
    return S0_OK;
}

static int s0_parse_u32_dec(const char *s, s0_u32 *out) {
    s0_u32 acc = 0u;
    s0_usize i = 0u;
    if (s == 0 || s[0] == '\0') {
        return 0;
    }
    while (s[i] != '\0') {
        s0_u32 d;
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        d = (s0_u32)(s[i] - '0');
        if (acc > (0xffffffffu - d) / 10u) {
            return 0;
        }
        acc = acc * 10u + d;
        i++;
    }
    *out = acc;
    return 1;
}

static void s0_cli_usage(void) {
    fprintf(stderr,
        "Usage:\n"
        "  nld1_stage0_check npkg <file> [--pin-spec <hex64> --pin-exec <hex64> [--pin-artifact <hex64>]]\n"
        "                                [--lms-pk <file> --lms-sig <file> [--v2]]\n"
        "                                [--hss-pk <file> --hss-sig <file> [--v2]]\n"
        "  nld1_stage0_check nld1 <file> [--pin-base <hex64>] [--pin-base-decls <u32>]\n"
        "  nld1_stage0_check blake3 <file>\n"
        "  nld1_stage0_check shake256 <file>\n"
        "  nld1_stage0_check lms-verify <pk> <sig> <msg>\n"
        "  nld1_stage0_check hss-verify <pk> <sig> <msg>\n"
    );
}

int main(int argc, char **argv) {
    int rc;
    s0_usize file_len = 0u;

    if (argc < 3) {
        s0_cli_usage();
        return S0_ERR_CLI_USAGE;
    }

    if (s0_cstreq(argv[1], "blake3")) {
        s0_u8 digest[32];
        char hex[65];
        rc = s0_cli_read_file(argv[2], g_cli_buf, S0_CLI_MAX_FILE, &file_len);
        if (rc != S0_OK) {
            fprintf(stderr, "FAIL %s: cannot read %s\n", s0_err_str(rc), argv[2]);
            return rc;
        }
        s0_blake3_256(g_cli_buf, file_len, digest);
        s0_hex_encode_32(digest, hex);
        printf("%s\n", hex);
        return S0_OK;
    }

    if (s0_cstreq(argv[1], "shake256")) {
        s0_u8 digest[32];
        char hex[65];
        rc = s0_cli_read_file(argv[2], g_cli_buf, S0_CLI_MAX_FILE, &file_len);
        if (rc != S0_OK) {
            fprintf(stderr, "FAIL %s: cannot read %s\n", s0_err_str(rc), argv[2]);
            return rc;
        }
        s0_shake256_32(g_cli_buf, file_len, digest);
        s0_hex_encode_32(digest, hex);
        printf("%s\n", hex);
        return S0_OK;
    }

    if (s0_cstreq(argv[1], "lms-verify") || s0_cstreq(argv[1], "hss-verify")) {
        s0_usize pk_len = 0u;
        s0_usize sig_len = 0u;
        if (argc != 5) {
            s0_cli_usage();
            return S0_ERR_CLI_USAGE;
        }
        rc = s0_cli_read_file(argv[2], g_cli_pk, sizeof(g_cli_pk), &pk_len);
        if (rc != S0_OK) { return rc; }
        rc = s0_cli_read_file(argv[3], g_cli_sig, sizeof(g_cli_sig), &sig_len);
        if (rc != S0_OK) { return rc; }
        rc = s0_cli_read_file(argv[4], g_cli_buf, S0_CLI_MAX_FILE, &file_len);
        if (rc != S0_OK) { return rc; }
        if (s0_cstreq(argv[1], "lms-verify")) {
            s0_lms_sig_hdr hdr;
            rc = s0_verify_lms_wire(g_cli_pk, pk_len, g_cli_sig, sig_len, g_cli_buf, file_len, &hdr);
            if (rc != S0_OK) {
                fprintf(stderr, "FAIL %s\n", s0_err_str(rc));
                return rc;
            }
            printf("OK lms height=%u q=%u\n", (unsigned int)hdr.height, (unsigned int)hdr.q);
            return S0_OK;
        } else {
            s0_hss_l2_verified ver;
            rc = s0_verify_hss_l2_wire(g_cli_pk, pk_len, g_cli_sig, sig_len, g_cli_buf, file_len, &ver);
            if (rc != S0_OK) {
                fprintf(stderr, "FAIL %s\n", s0_err_str(rc));
                return rc;
            }
            printf("OK hss height=%u q0=%u q1=%u\n",
                   (unsigned int)ver.height, (unsigned int)ver.level0_q, (unsigned int)ver.level1_q);
            return S0_OK;
        }
    }

    if (s0_cstreq(argv[1], "npkg")) {
        s0_npkg_auth auth;
        s0_npkg_view view;
        int i;
        int has_spec = 0;
        int has_exec = 0;
        int use_lms = 0;
        int use_hss = 0;
        int use_v2 = 0;
        const char *pk_path = 0;
        const char *sig_path = 0;
        s0_usize pk_len = 0u;
        s0_usize sig_len = 0u;

        s0_memset((s0_u8 *)&auth, 0u, sizeof(auth));
        auth.mode = S0_NPKG_AUTH_STRUCTURAL_ONLY;
        auth.check_elf_wx = 1;

        for (i = 3; i < argc; i++) {
            if (s0_cstreq(argv[i], "--pin-spec") && i + 1 < argc) {
                rc = s0_hex_decode_32(argv[++i], auth.expected_spec_id);
                if (rc != S0_OK) { return rc; }
                has_spec = 1;
            } else if (s0_cstreq(argv[i], "--pin-exec") && i + 1 < argc) {
                rc = s0_hex_decode_32(argv[++i], auth.expected_exec_text_blake3);
                if (rc != S0_OK) { return rc; }
                has_exec = 1;
            } else if (s0_cstreq(argv[i], "--pin-artifact") && i + 1 < argc) {
                rc = s0_hex_decode_32(argv[++i], auth.expected_artifact_blake3);
                if (rc != S0_OK) { return rc; }
                auth.check_artifact_blake3 = 1;
            } else if (s0_cstreq(argv[i], "--lms-pk") && i + 1 < argc) {
                pk_path = argv[++i];
                use_lms = 1;
            } else if (s0_cstreq(argv[i], "--lms-sig") && i + 1 < argc) {
                sig_path = argv[++i];
                use_lms = 1;
            } else if (s0_cstreq(argv[i], "--hss-pk") && i + 1 < argc) {
                pk_path = argv[++i];
                use_hss = 1;
            } else if (s0_cstreq(argv[i], "--hss-sig") && i + 1 < argc) {
                sig_path = argv[++i];
                use_hss = 1;
            } else if (s0_cstreq(argv[i], "--v2")) {
                use_v2 = 1;
            } else {
                s0_cli_usage();
                return S0_ERR_CLI_USAGE;
            }
        }

        if (has_spec || has_exec) {
            if (!has_spec || !has_exec) {
                s0_cli_usage();
                return S0_ERR_CLI_USAGE;
            }
            auth.mode = S0_NPKG_AUTH_KEYLESS_PIN;
        } else if (use_lms || use_hss) {
            if (pk_path == 0 || sig_path == 0 || (use_lms && use_hss)) {
                s0_cli_usage();
                return S0_ERR_CLI_USAGE;
            }
            rc = s0_cli_read_file(pk_path, g_cli_pk, sizeof(g_cli_pk), &pk_len);
            if (rc != S0_OK) { return rc; }
            rc = s0_cli_read_file(sig_path, g_cli_sig, sizeof(g_cli_sig), &sig_len);
            if (rc != S0_OK) { return rc; }
            auth.pk_bytes = g_cli_pk;
            auth.pk_len = pk_len;
            auth.sig_bytes = g_cli_sig;
            auth.sig_len = sig_len;
            if (use_lms) {
                auth.mode = use_v2 ? S0_NPKG_AUTH_LMS_V2 : S0_NPKG_AUTH_LMS_V1;
            } else {
                auth.mode = use_v2 ? S0_NPKG_AUTH_HSS_V2 : S0_NPKG_AUTH_HSS_V1;
            }
        }

        rc = s0_cli_read_file(argv[2], g_cli_buf, S0_CLI_MAX_FILE, &file_len);
        if (rc != S0_OK) {
            fprintf(stderr, "FAIL %s: cannot read %s\n", s0_err_str(rc), argv[2]);
            return rc;
        }
        rc = s0_verify_npkg_container(g_cli_buf, file_len, &auth, &view);
        if (rc != S0_OK) {
            fprintf(stderr, "FAIL %s\n", s0_err_str(rc));
            return rc;
        }
        printf("OK npkg version=%u fat=%u symbols=%u fat_slices=%u\n",
               (unsigned int)view.version, (unsigned int)view.is_fat,
               (unsigned int)view.symtab_count, (unsigned int)view.fat_slice_count);
        return S0_OK;
    }

    if (s0_cstreq(argv[1], "nld1")) {
        s0_nld1_policy pol;
        s0_nld1_summary sum;
        int i;

        s0_memset((s0_u8 *)&pol, 0u, sizeof(pol));
        pol.reject_unpinned_nested = 1;

        for (i = 3; i < argc; i++) {
            if (s0_cstreq(argv[i], "--pin-base") && i + 1 < argc) {
                rc = s0_hex_decode_32(argv[++i], pol.expected_base_closure_blake3);
                if (rc != S0_OK) { return rc; }
                pol.pin_base_closure = 1;
            } else if (s0_cstreq(argv[i], "--pin-base-decls") && i + 1 < argc) {
                if (!s0_parse_u32_dec(argv[++i], &pol.expected_base_decl_count)) {
                    return S0_ERR_CLI_USAGE;
                }
                pol.pin_base_decl_count = 1;
            } else {
                s0_cli_usage();
                return S0_ERR_CLI_USAGE;
            }
        }

        rc = s0_cli_read_file(argv[2], g_cli_buf, S0_CLI_MAX_FILE, &file_len);
        if (rc != S0_OK) {
            fprintf(stderr, "FAIL %s: cannot read %s\n", s0_err_str(rc), argv[2]);
            return rc;
        }
        rc = s0_verify_nld1(g_cli_buf, file_len, &pol, &g_cli_arena, &sum);
        if (rc != S0_OK) {
            fprintf(stderr, "FAIL %s\n", s0_err_str(rc));
            return rc;
        }
        printf("OK nld1 base_decls=%u delta_decls=%u axioms=%u thms=%u defs=%u\n",
               (unsigned int)sum.base_decl_count, (unsigned int)sum.delta_decl_count,
               (unsigned int)sum.axiom_count, (unsigned int)sum.thm_count,
               (unsigned int)sum.def_count);
        return S0_OK;
    }

    s0_cli_usage();
    return S0_ERR_CLI_USAGE;
}
#endif /* !STAGE0_FREESTANDING && !STAGE0_NO_MAIN */
