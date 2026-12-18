/*
 * nld1_stage0_check.h - Minimal M2-Planet-Compatible ISO C89 Independent Verifier
 *
 * Zero external dependencies, zero dynamic allocation, zero recursion, zero libc
 * in freestanding core mode (-DSTAGE0_FREESTANDING).
 *
 * Implements:
 *   1. Standalone BLAKE3-256 (compression, CV chaining, Merkle tree, domain framing)
 *   2. Standalone NIST FIPS 202 Keccak-f[1600], SHA3-384, SHA3-512, SHAKE256
 *   3. Standalone NIST SP 800-208 LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5 / H10,
 *      and 2-level HSS verification with constant-time 256-bit root comparison
 *      and compiled-in DEV_CI_LMS_PUBKEY_BLAKE3 production key firewall
 *   4. Strict .npkg v1/v2/v3 + NFAT multi-ISA (incl. riscv64 EM_RISCV=243) +
 *      NPTB 1-to-1 proof-table bijection, zero-padding gap, symtab, hardened
 *      ELF64 PT_LOAD W^X / NX PT_GNU_STACK / DT_TEXTREL / ET_EXEC physical
 *      placement, keyless BLAKE3 pin, and LMS/HSS v1/v2/v3 verifier
 *   5. Strict NLD1 binary Merkle-delta wire parser, pinned base closure check,
 *      Lean 4.35 axiom type-shape pinning (propext / Classical.choice / Quot.sound),
 *      and canonical name-hash DAG acyclicity validator
 */

#ifndef NLD1_STAGE0_CHECK_H
#define NLD1_STAGE0_CHECK_H

/* Fixed-width C89 types (zero <stdint.h> / <stdbool.h> / long long). */
#ifndef S0_BASE_TYPES_DEFINED
#define S0_BASE_TYPES_DEFINED
typedef unsigned char  s0_u8;
typedef unsigned short s0_u16;
typedef unsigned int   s0_u32;
typedef unsigned long  s0_usize;

typedef struct {
    s0_u32 lo;
    s0_u32 hi;
} s0_u64;

/* Compile-time width assertions (pure C89). */
typedef char s0_assert_u8_size[sizeof(s0_u8) == 1 ? 1 : -1];
typedef char s0_assert_u16_size[sizeof(s0_u16) == 2 ? 1 : -1];
typedef char s0_assert_u32_size[sizeof(s0_u32) == 4 ? 1 : -1];
#endif

#include "stage0_cic.h"

/* =========================================================================
 * 1. Deterministic Error Codes (0 = OK, non-zero = fail-closed denial)
 * ========================================================================= */

#define S0_OK                                  0

/* General errors (1..9) */
#define S0_ERR_NULL_ARG                        1
#define S0_ERR_BAD_HEX                         2
#define S0_ERR_IO                              3
#define S0_ERR_CLI_USAGE                       4

/* .npkg / NFAT / ELF64 W^X errors (10..49) */
#define S0_ERR_NPKG_TOO_SHORT                  10
#define S0_ERR_NPKG_TOO_LARGE                  11
#define S0_ERR_NPKG_BAD_MAGIC                  12
#define S0_ERR_NPKG_BAD_VERSION                13
#define S0_ERR_NPKG_UNKNOWN_FLAGS              14
#define S0_ERR_NPKG_NONZERO_RESERVED           15
#define S0_ERR_NPKG_FLAG_MISMATCH              16
#define S0_ERR_NPKG_LENGTH_MISMATCH            17
#define S0_ERR_NPKG_HEADER_HASH_MISMATCH       18
#define S0_ERR_NPKG_BAD_SYMTAB                 19
#define S0_ERR_NPKG_SECTION_OOB                20
#define S0_ERR_NPKG_UNALIGNED                  21
#define S0_ERR_NPKG_OVERLAP                    22
#define S0_ERR_NPKG_PADDING_TAMPER             23
#define S0_ERR_NPKG_SECTION_HASH_MISMATCH      24
#define S0_ERR_NPKG_ARTIFACT_HASH_MISMATCH     25
#define S0_ERR_NPKG_BAD_SYMBOL                 26
#define S0_ERR_NPKG_SYMBOL_FORGED              27
#define S0_ERR_NPKG_DUPLICATE_SYMBOL           28
#define S0_ERR_NPKG_UNKNOWN_ISA                29
#define S0_ERR_NPKG_INVALID_FAT                30
#define S0_ERR_NPKG_DUPLICATE_ISA_PROFILE      31
#define S0_ERR_NPKG_SLICE_HASH_MISMATCH        32
#define S0_ERR_NPKG_SPEC_ID_MISMATCH           33
#define S0_ERR_NPKG_EXEC_TEXT_HASH_MISMATCH    34
#define S0_ERR_NPKG_LMS_SIGNATURE_INVALID      35
#define S0_ERR_ELF_BAD_HEADER                  36
#define S0_ERR_ELF_WX_VIOLATION                37
#define S0_ERR_ELF_OOB                         38
#define S0_ERR_ELF_OVERLAP                     39
#define S0_ERR_ELF_FORBIDDEN_PHDR              40
#define S0_ERR_ELF_MISSING_GNU_STACK           41
#define S0_ERR_ELF_FORBIDDEN_DYNAMIC           42
#define S0_ERR_ELF_PADDR_MISMATCH              43
#define S0_ERR_ELF_BAD_MACHINE                 44
#define S0_ERR_NPKG_V3_UNVERIFIED_DEPTH        45
#define S0_ERR_NPKG_V3_BAD_PROOF_TABLE         46
#define S0_ERR_NPKG_V3_PROOF_TAMPERED          47
#define S0_ERR_NPKG_V3_ARTIFACT_MISMATCH       48
#define S0_ERR_NPKG_V3_MISSING_PROOF           49

/* SP 800-208 LMS / HSS errors (50..69) */
#define S0_ERR_LMS_BAD_PUBKEY_LEN              50
#define S0_ERR_LMS_BAD_PUBKEY_TYPE             51
#define S0_ERR_LMS_BAD_SIG_LEN                 52
#define S0_ERR_LMS_BAD_SIG_TYPE                53
#define S0_ERR_LMS_OOB_LEAF                    54
#define S0_ERR_LMS_MSG_TOO_LONG                55
#define S0_ERR_LMS_ROOT_MISMATCH               56
#define S0_ERR_HSS_BAD_LEVELS                  57
#define S0_ERR_HSS_BAD_NSP                     58
#define S0_ERR_HSS_BAD_PUBKEY_LEN              59
#define S0_ERR_HSS_BAD_SIG_LEN                 60
#define S0_ERR_HSS_HEIGHT_MISMATCH             61
#define S0_ERR_DEV_KEY_FORBIDDEN               62
#define S0_ERR_NPKG_AUTH_REQUIRED              63

/* NLD1 binary Merkle-delta errors (70..99) */
#define S0_ERR_NLD1_WIRE_TOO_LARGE             70
#define S0_ERR_NLD1_TRUNCATED                  71
#define S0_ERR_NLD1_BAD_MAGIC                  72
#define S0_ERR_NLD1_UNSUPPORTED_VERSION        73
#define S0_ERR_NLD1_INVALID_FLAGS              74
#define S0_ERR_NLD1_PAYLOAD_HASH_MISMATCH      75
#define S0_ERR_NLD1_LIMIT_EXCEEDED             76
#define S0_ERR_NLD1_INVALID_TAG                77
#define S0_ERR_NLD1_INVALID_UTF8               78
#define S0_ERR_NLD1_INVALID_INDEX              79
#define S0_ERR_NLD1_INVALID_NAT_LIT            80
#define S0_ERR_NLD1_DUPLICATE_DECL             81
#define S0_ERR_NLD1_BASE_CLOSURE_MISMATCH      82
#define S0_ERR_NLD1_FORBIDDEN_AXIOM            83
#define S0_ERR_NLD1_UNPINNED_NESTED            84
#define S0_ERR_NLD1_DEPTH_EXCEEDED             85
#define S0_ERR_NLD1_TRAILING_BYTES             86
#define S0_ERR_NLD1_DECL_CYCLE                 87

/* =========================================================================
 * 2. Protocol Constants
 * ========================================================================= */

/* BLAKE3 */
#define S0_BLAKE3_OUT_LEN                      32u
#define S0_BLAKE3_BLOCK_LEN                    64u
#define S0_BLAKE3_CHUNK_LEN                    1024u
#define S0_BLAKE3_CV_STACK_CAP                 54u
#define S0_BLAKE3_CHUNK_START                  1u
#define S0_BLAKE3_CHUNK_END                    2u
#define S0_BLAKE3_PARENT                       4u
#define S0_BLAKE3_ROOT                         8u

/* FIPS 202 Keccak / SP 800-208 LMS & HSS */
#define S0_KECCAK_STATE_BYTES                  200u
#define S0_SHA3_384_RATE                       104u
#define S0_SHA3_512_RATE                       72u
#define S0_SHAKE256_RATE                       136u
#define S0_SHA3_PAD_BYTE                       0x06u
#define S0_SHAKE_PAD_BYTE                      0x1fu

#define S0_LMS_SHAKE_M32_H5                    0x0000000fu
#define S0_LMS_SHAKE_M32_H10                   0x00000010u
#define S0_LMOTS_SHAKE_N32_W8                  0x0000000cu
#define S0_LMS_H5_HEIGHT                       5u
#define S0_LMS_H10_HEIGHT                      10u
#define S0_LMS_H5_MAX_LEAVES                   32u
#define S0_LMS_H10_MAX_LEAVES                  1024u
#define S0_LMOTS_N                             32u
#define S0_LMOTS_P                             34u
#define S0_LMS_PUBKEY_BYTES                    56u
#define S0_LMS_SIG_PREFIX_BYTES                1132u
#define S0_LMS_H5_SIG_BYTES                    1292u
#define S0_LMS_H10_SIG_BYTES                   1452u
#define S0_HSS_L2_LEVELS                       2u
#define S0_HSS_L2_NSP                          1u
#define S0_HSS_PUBKEY_BYTES                    60u
#define S0_HSS_L2_H5_SIG_BYTES                 2644u
#define S0_HSS_L2_H10_SIG_BYTES                2964u
#define S0_LMS_MAX_MSG_BYTES                   1024u

/* .npkg v1/v2/v3 & NFAT & NPTB */
#define S0_NPKG_VERSION_V1                     1u
#define S0_NPKG_VERSION_V2                     2u
#define S0_NPKG_VERSION_V3                     3u
#define S0_NPKG_HEADER_SIZE                    512u
#define S0_NPKG_V3_HEADER_SIZE                 576u
#define S0_NPKG_HEADER_HASH_COVERED            480u
#define S0_NPKG_PAGE_SIZE                      4096u
#define S0_NPKG_SYMTAB_ENTRY_SIZE              128u
#define S0_NPKG_SYM_NAME_MAX                   64u
#define S0_NPKG_SYM_ISA_MAX                    48u
#define S0_NPKG_MAX_SYMBOLS                    4096u
#define S0_NPKG_MAX_METADATA_BYTES             (16u * 1024u * 1024u)
#define S0_NPKG_MAX_FILE_BYTES                 (256u * 1024u * 1024u)
#define S0_NPKG_MAX_ISA_SLICES                 16u
#define S0_NFAT_HEADER_BYTES                   16u
#define S0_NFAT_RECORD_BYTES                   64u
#define S0_NFAT_SLICE_ALIGN_8                  8u
#define S0_NPTB_HEADER_BYTES                   16u
#define S0_NPTB_ENTRY_BYTES                    256u
#define S0_NPTB_ALIGN_8                        8u
#define S0_NPTB_TARGET_ROOT_MAX                64u
#define S0_NPKG_V3_DEPTH_SPEC_VERIFIED         3u

#define S0_ELF_EM_X86_64                       62u
#define S0_ELF_EM_AARCH64                      183u
#define S0_ELF_EM_RISCV                        243u

#define S0_ISA_WIRE_X86_64_AVX512VL            1u
#define S0_ISA_WIRE_X86_64_AVX2                2u
#define S0_ISA_WIRE_X86_64_BASELINE            3u
#define S0_ISA_WIRE_AARCH64_NEON               4u
#define S0_ISA_WIRE_WASM32                     5u
#define S0_ISA_WIRE_RISCV64                    6u

#define S0_NPKG_FLAG_HAS_EXEC_TEXT             (1u << 0)
#define S0_NPKG_FLAG_HAS_WITNESS               (1u << 1)
#define S0_NPKG_FLAG_HAS_APPROVAL              (1u << 2)
#define S0_NPKG_FLAG_ELF_EXEC                  (1u << 3)
#define S0_NPKG_FLAG_ELF_DYN                   (1u << 4)
#define S0_NPKG_FLAG_FAT_MULTI_ISA             (1u << 5)
#define S0_NPKG_FLAG_HAS_PROOF_TABLE           (1u << 6)
#define S0_NPKG_KNOWN_FLAGS_MASK               0x3fu
#define S0_NPKG_V3_KNOWN_FLAGS_MASK            0x7fu

#define S0_NPKG_FMT_SINGLE_V1                  1u
#define S0_NPKG_FMT_FAT_V1                     2u
#define S0_NPKG_FMT_FAT_V2                     3u
#define S0_NPKG_FMT_SINGLE_V3                  4u
#define S0_NPKG_FMT_FAT_V3                     5u

#define S0_NPKG_ELF_EXEC                       0u
#define S0_NPKG_ELF_DYN                        1u

#define S0_NPKG_AUTH_STRUCTURAL_ONLY           0u
#define S0_NPKG_AUTH_KEYLESS_PIN               1u
#define S0_NPKG_AUTH_LMS_V1                    2u
#define S0_NPKG_AUTH_HSS_V1                    3u
#define S0_NPKG_AUTH_LMS_V2                    4u
#define S0_NPKG_AUTH_HSS_V2                    5u
#define S0_NPKG_AUTH_LMS_V3                    6u
#define S0_NPKG_AUTH_HSS_V3                    7u
#define S0_NPKG_AUTH_V3_PROOF_REPLAY           8u

#define S0_NPKG_LMS_MSG_V1_LEN                 283u
#define S0_NPKG_LMS_MSG_V2_LEN                 321u
#define S0_NPKG_LMS_MSG_V3_LEN                 358u

/* NLD1 */
#define S0_NLD1_VERSION                        1u
#define S0_NLD1_HEADER_PREFIX_BYTES            64u
#define S0_NLD1_HEADER_BYTES                   96u
#define S0_NLD1_MAX_WIRE_BYTES                 (16u * 1024u * 1024u)
#define S0_NLD1_MAX_BASE_DECLS                 500000u
#define S0_NLD1_MAX_DEPTH                      2048u
#define S0_NLD1_MAX_LIST_ITEMS                 16384u
#define S0_NLD1_MAX_STRING_BYTES               (1024u * 1024u)

/* Bounded static arena capacities for zero-malloc NLD1 verification */
#define S0_NLD1_ARENA_STRINGS                  16384u
#define S0_NLD1_ARENA_NAMES                    16384u
#define S0_NLD1_ARENA_LEVELS                   16384u
#define S0_NLD1_ARENA_EXPRS                    32768u
#define S0_NLD1_ARENA_DECLS                    4096u
#define S0_NLD1_ARENA_EXPR_REFS                65536u
#define S0_NLD1_ARENA_DECL_EDGES               16384u

/* NLD1 wire tags */
#define S0_NLD1_NAME_STR                       1u
#define S0_NLD1_NAME_NUM                       2u

#define S0_NLD1_LVL_SUCC                       1u
#define S0_NLD1_LVL_MAX                        2u
#define S0_NLD1_LVL_IMAX                       3u
#define S0_NLD1_LVL_PARAM                      4u

#define S0_NLD1_EXPR_BVAR                      0u
#define S0_NLD1_EXPR_SORT                      1u
#define S0_NLD1_EXPR_CONST                     2u
#define S0_NLD1_EXPR_APP                       3u
#define S0_NLD1_EXPR_LAM                       4u
#define S0_NLD1_EXPR_FORALL                    5u
#define S0_NLD1_EXPR_LET                       6u
#define S0_NLD1_EXPR_NAT_LIT                   7u
#define S0_NLD1_EXPR_STR_LIT                   8u
#define S0_NLD1_EXPR_PROJ                      9u

#define S0_NLD1_DECL_AXIOM                     0u
#define S0_NLD1_DECL_DEF                       1u
#define S0_NLD1_DECL_THM                       2u
#define S0_NLD1_DECL_OPAQUE                    3u
#define S0_NLD1_DECL_QUOT                      4u
#define S0_NLD1_DECL_IND                       5u
#define S0_NLD1_DECL_CTOR                      6u
#define S0_NLD1_DECL_REC                       7u

/* =========================================================================
 * 3. Public Data Structures
 * ========================================================================= */

typedef struct {
    s0_u32 chaining_value[8];
    s0_u64 chunk_counter;
    s0_u8  block[S0_BLAKE3_BLOCK_LEN];
    s0_u8  block_len;
    s0_u8  blocks_compressed;
    s0_u32 flags;
} s0_blake3_chunk_state;

typedef struct {
    s0_blake3_chunk_state chunk_state;
    s0_u32 key_words[8];
    s0_u32 cv_stack[S0_BLAKE3_CV_STACK_CAP][8];
    s0_u8  cv_stack_len;
    s0_u32 flags;
} s0_blake3_ctx;

typedef struct {
    s0_u32 height;      /* 5 or 10 */
    s0_u32 max_leaves;  /* 32 or 1024 */
    s0_u32 lmots_type;
    s0_u8  tree_i[16];
    s0_u8  root[32];
} s0_lms_pubkey;

typedef struct {
    s0_u32 height;
    s0_u32 q;
    s0_u32 lmots_type;
} s0_lms_sig_hdr;

typedef struct {
    s0_u32 height;
    s0_u32 level0_q;
    s0_u32 level1_q;
} s0_hss_l2_verified;

typedef struct {
    s0_u32 isa_wire_id;
    s0_u64 offset;
    s0_u64 len;
    s0_u8  artifact_blake3[32];
} s0_nfat_slice;

typedef struct {
    s0_u32 format;
    s0_u32 version;
    s0_u32 flags;
    s0_u32 elf_kind;
    s0_u32 is_fat;
    s0_u8  spec_id[32];
    s0_u8  contract_id[32];
    s0_u8  abi_id[32];
    s0_u8  artifact_blake3[32];
    s0_u8  header_blake3[32];
    s0_u8  symtab_blake3[32];
    s0_u8  metadata_blake3[32];
    s0_u8  payload_blake3[32];
    s0_u8  exec_text_blake3[32];
    s0_u8  witness_blake3[32];
    s0_u8  approval_blake3[32];
    s0_u64 symtab_off;
    s0_u32 symtab_count;
    s0_u64 metadata_off;
    s0_u64 metadata_len;
    s0_u64 payload_off;
    s0_u64 payload_len;
    s0_u64 exec_text_off;
    s0_u64 exec_text_len;
    s0_u64 witness_off;
    s0_u64 witness_len;
    s0_u64 approval_off;
    s0_u64 approval_len;
    s0_u64 total_file_len;
    s0_u32 verification_depth;
    s0_u64 proof_table_off;
    s0_u64 proof_table_len;
    s0_u32 proof_table_count;
    s0_u8  proof_table_blake3[32];
    s0_u32 replayed_nld1_count;
    s0_u32 fat_slice_count;
    s0_nfat_slice fat_slices[S0_NPKG_MAX_ISA_SLICES];
} s0_npkg_view;

typedef struct s0_nld1_arena_s s0_nld1_arena;

typedef struct {
    int    pin_base_closure;
    s0_u8  expected_base_closure_blake3[32];
    int    pin_base_decl_count;
    s0_u32 expected_base_decl_count;
    int    reject_unpinned_nested; /* non-zero: reject num_nested != 0 */
    const s0_cic_limits *cic_limits; /* optional CIC step/depth/arena limits (0 = defaults) */
} s0_nld1_policy;

typedef struct {
    s0_u32 mode; /* S0_NPKG_AUTH_* */
    int    check_spec_id;
    s0_u8  expected_spec_id[32];
    int    check_exec_text_blake3;
    s0_u8  expected_exec_text_blake3[32];
    int    check_artifact_blake3;
    s0_u8  expected_artifact_blake3[32];
    const s0_u8 *pk_bytes;
    s0_usize     pk_len;
    const s0_u8 *sig_bytes;
    s0_usize     sig_len;
    int          check_elf_wx;     /* non-zero to enforce ELF64 PT_LOAD W^X on \x7fELF payloads */
    int          allow_dev_ci_key; /* 0 = reject DEV_CI_LMS_PUBKEY_BLAKE3 fail-closed */
    const s0_nld1_policy *nld1_policy; /* optional NLD1 policy for .npkg v3 embedded replay */
    s0_nld1_arena        *nld1_arena;  /* required for .npkg v3 unconditional NLD1 replay */
} s0_npkg_auth;

typedef struct {
    s0_u16 version;
    s0_u16 flags;
    s0_u8  base_closure_blake3[32];
    s0_u32 base_decl_count;
    s0_u32 delta_decl_count;
    s0_u32 string_table_len;
    s0_u32 name_table_len;
    s0_u32 level_table_len;
    s0_u32 expr_table_len;
    s0_u8  delta_payload_blake3[32];
    s0_u32 axiom_count;
    s0_u32 thm_count;
    s0_u32 def_count;
    s0_cic_report cic_report;
} s0_nld1_summary;

typedef struct {
    s0_usize off;
    s0_u32   len;
} s0_nld1_str_ref;

typedef struct {
    s0_u8  tag;     /* S0_NLD1_NAME_STR or S0_NLD1_NAME_NUM */
    s0_u32 parent;
    s0_u32 str_idx;
    s0_u64 num_val;
    s0_u16 depth;
} s0_nld1_name_entry;

typedef struct {
    s0_u8  kind;
    s0_u32 name_idx;
    s0_u32 type_expr;
    int    has_value_expr;
    s0_u32 value_expr;
    s0_u8  name_hash[32];
} s0_nld1_decl_entry;

/* Caller-owned / static arena for zero-malloc NLD1 parsing and cycle checking. */
struct s0_nld1_arena_s {
    s0_nld1_str_ref    strings[S0_NLD1_ARENA_STRINGS];
    s0_nld1_name_entry names[S0_NLD1_ARENA_NAMES];
    s0_u16             level_depths[S0_NLD1_ARENA_LEVELS];
    s0_u8              level_tags[S0_NLD1_ARENA_LEVELS];
    s0_u32             level_c0[S0_NLD1_ARENA_LEVELS];
    s0_u32             level_c1[S0_NLD1_ARENA_LEVELS];
    s0_u16             expr_depths[S0_NLD1_ARENA_EXPRS];
    s0_u8              expr_tags[S0_NLD1_ARENA_EXPRS];
    s0_u32             expr_c0[S0_NLD1_ARENA_EXPRS];
    s0_u32             expr_c1[S0_NLD1_ARENA_EXPRS];
    s0_u32             expr_c2[S0_NLD1_ARENA_EXPRS];
    s0_nld1_decl_entry decls[S0_NLD1_ARENA_DECLS];
    /* Iterative cycle-detection scratch for delta Def/Thm/Opaque decls */
    s0_u32             edge_head[S0_NLD1_ARENA_DECLS];
    s0_u32             edge_to[S0_NLD1_ARENA_DECL_EDGES];
    s0_u32             edge_next[S0_NLD1_ARENA_DECL_EDGES];
    s0_u32             edge_count;
    s0_u8              visit_color[S0_NLD1_ARENA_DECLS];
    s0_u32             dfs_node[S0_NLD1_ARENA_DECLS];
    s0_u32             dfs_edge[S0_NLD1_ARENA_DECLS];
    s0_u32             expr_stack[S0_NLD1_ARENA_EXPRS];
    s0_u32             expr_mark[S0_NLD1_ARENA_EXPRS];
    s0_u32             expr_mark_gen;
    s0_u32             name_chain[S0_NLD1_MAX_DEPTH];
    /* Full iterative CIC typechecker arena (zero-malloc, zero-recursion) */
    s0_cic_ctx         cic;
};

/* =========================================================================
 * 4. Public API Prototypes
 * ========================================================================= */

const char *s0_err_str(int err);

/* Constant-time & hex utilities */
int s0_ct_eq(const s0_u8 *a, const s0_u8 *b, s0_usize len);
int s0_ct_eq_32(const s0_u8 a[32], const s0_u8 b[32]);
int s0_hex_decode(const char *hex, s0_usize hex_len, s0_u8 *out, s0_usize out_cap, s0_usize *out_len);
int s0_hex_decode_32(const char *hex, s0_u8 out[32]);
void s0_hex_encode_32(const s0_u8 in[32], char out[65]);

/* BLAKE3-256 */
void s0_blake3_compress_bytes(
    const s0_u32 cv[8],
    const s0_u32 block_words[16],
    s0_u64 counter,
    s0_u32 block_len,
    s0_u32 flags,
    s0_u8 out[64]
);
void s0_blake3_init(s0_blake3_ctx *ctx);
void s0_blake3_update(s0_blake3_ctx *ctx, const s0_u8 *input, s0_usize len);
void s0_blake3_final(const s0_blake3_ctx *ctx, s0_u8 out[32]);
void s0_blake3_256(const s0_u8 *data, s0_usize len, s0_u8 out[32]);
void s0_blake3_domain_framed(
    const s0_u8 *domain,
    s0_usize domain_len,
    const s0_u8 *payload,
    s0_usize payload_len,
    s0_u8 out[32]
);

/* FIPS 202 Keccak-f[1600] / SHA3 / SHAKE256 */
void s0_keccak_f1600(s0_u64 st[25]);
int s0_keccak_sponge(
    s0_usize rate,
    s0_u8 pad_byte,
    const s0_u8 *input,
    s0_usize input_len,
    s0_u8 *output,
    s0_usize output_len
);
void s0_sha3_384(const s0_u8 *msg, s0_usize len, s0_u8 out[48]);
void s0_sha3_512(const s0_u8 *msg, s0_usize len, s0_u8 out[64]);
void s0_shake256(const s0_u8 *msg, s0_usize len, s0_u8 *out, s0_usize out_len);
void s0_shake256_32(const s0_u8 *msg, s0_usize len, s0_u8 out[32]);

/* SP 800-208 LMS / HSS */
void s0_lmots_q_with_cksm(const s0_u8 q_hash[32], s0_u8 out[S0_LMOTS_P]);
void s0_lmots_chain_step(
    const s0_u8 tree_i[16],
    const s0_u8 q_be[4],
    s0_u16 idx_i,
    s0_u8 step_j,
    const s0_u8 tmp[32],
    s0_u8 out[32]
);
void s0_lmots_derive_kc(
    const s0_u8 tree_i[16],
    const s0_u8 q_be[4],
    const s0_u8 zs[S0_LMOTS_P][32],
    s0_u8 out[32]
);
void s0_lms_leaf_hash(
    const s0_u8 tree_i[16],
    s0_u32 max_leaves,
    s0_u32 q,
    const s0_u8 kc[32],
    s0_u8 out[32]
);
void s0_lms_internal_hash(
    const s0_u8 tree_i[16],
    s0_u32 r,
    const s0_u8 left[32],
    const s0_u8 right[32],
    s0_u8 out[32]
);
int s0_parse_lms_pubkey(const s0_u8 *bytes, s0_usize len, s0_lms_pubkey *out);
int s0_validate_lms_sig(const s0_u8 *bytes, s0_usize len, s0_lms_sig_hdr *out);
int s0_verify_lms_wire(
    const s0_u8 *pk_bytes,
    s0_usize pk_len,
    const s0_u8 *sig_bytes,
    s0_usize sig_len,
    const s0_u8 *msg,
    s0_usize msg_len,
    s0_lms_sig_hdr *out_hdr
);
int s0_verify_hss_l2_wire(
    const s0_u8 *root_pk_bytes,
    s0_usize root_pk_len,
    const s0_u8 *sig_bytes,
    s0_usize sig_len,
    const s0_u8 *msg,
    s0_usize msg_len,
    s0_hss_l2_verified *out_verified
);

int s0_is_dev_ci_lms_pubkey(const s0_u8 *pk_bytes, s0_usize pk_len);

/* .npkg v1/v2/v3 + NFAT + NPTB + ELF64 W^X */
int s0_verify_elf64_wx(const s0_u8 *bytes, s0_usize len);
int s0_verify_elf64_wx_for_isa(const s0_u8 *bytes, s0_usize len, s0_u16 expected_e_machine);
void s0_npkg_v3_ext_header_blake3(const s0_u8 ext_hdr_64[64], s0_u8 out[32]);
void s0_npkg_lms_signing_msg_v1(const s0_npkg_view *v, s0_u8 out[S0_NPKG_LMS_MSG_V1_LEN]);
void s0_npkg_lms_signing_msg_v2(const s0_npkg_view *v, s0_u8 out[S0_NPKG_LMS_MSG_V2_LEN]);
void s0_npkg_lms_signing_msg_v3(const s0_npkg_view *v, s0_u8 out[S0_NPKG_LMS_MSG_V3_LEN]);
int s0_verify_npkg_structural(
    const s0_u8 *bytes,
    s0_usize len,
    int check_elf_wx,
    s0_npkg_view *out_view
);
int s0_verify_npkg_v3_embedded_nld1(
    const s0_u8 *bytes,
    s0_usize len,
    const s0_npkg_view *view,
    const s0_nld1_policy *policy,
    s0_nld1_arena *arena,
    s0_u32 *out_replayed
);
int s0_verify_npkg_container(
    const s0_u8 *bytes,
    s0_usize len,
    const s0_npkg_auth *auth,
    s0_npkg_view *out_view
);

/* NLD1 binary Merkle-delta */
int s0_nld1_seal_digest(s0_u8 *wire, s0_usize len, s0_u8 out_digest[32]);
int s0_verify_nld1(
    const s0_u8 *wire,
    s0_usize len,
    const s0_nld1_policy *policy,
    s0_nld1_arena *arena,
    s0_nld1_summary *out_summary
);

#endif /* NLD1_STAGE0_CHECK_H */
