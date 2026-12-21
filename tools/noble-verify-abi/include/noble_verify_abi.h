/*
 * noble_verify_abi.h — Single Verus-Verified Loader C-ABI Bridge (C99)
 *
 * Minimal, bounded buffer-in / status-out C ABI backed 100% by the Verus-verified
 * `#![no_std]` cores in `noble-pcc-elf-core` and `noble-verify-core`:
 *   - `noble_verify_npkg_v2_abi`: `.npkg` v1/v2 container + `NFAT` multi-ISA + optional
 *     keyless BLAKE3 pins + optional `noble-pinned-spec-manifest/v2` + ELF64 `PF_X` binding.
 *   - `noble_abi_verify_npkg_nld1`: `.npkg` v1/v2 container check plus `#![no_std]`
 *     `NoStdLeanKernel` replay of a sidecar `NLD1` delta that must prove a theorem named
 *     `target_root`, bound to the package by its witness commitment or caller pins. The
 *     theorem is not checked against a consumer statement and need not mention the code
 *     bytes, so this is NOT admission: `admitted` is always 0 (audit F2). Fails closed on
 *     1-bit tamper or a missing symbol delta. Admission: `noble_stdlib_admit_npkg_v3`.
 *   - `noble_verify_nsto_v1_abi`: `NSTO` v1 header, dep/entry tables, 8-byte W^X trampolines,
 *     zero unverified gaps, and constant-time BLAKE3/ISA pins.
 *   - `noble_verify_hotswap_subsumption_abi`: Verus-verified monotone hot-swap subsumption
 *     (`c_new <= c_old`) between retiring and staged `NSTO` v1 artifacts.
 *   - `noble_compute_base_table_blake3_abi`: Zero-heap Verus W^X disjointness check +
 *     canonical `noble-nsto-base-table/v1\0` BLAKE3-256 digest.
 *
 * Strictly freestanding C99 header: includes ONLY <stddef.h> and <stdint.h>.
 * Zero heap pointers cross the ABI boundary; callers own all input/output buffers.
 */

#ifndef NOBLE_VERIFY_ABI_H
#define NOBLE_VERIFY_ABI_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define NOBLE_VERIFY_ABI_VERSION 1u

/* ISA wire IDs matching `noble-verify-core` / `store_link_core` */
#define NOBLE_ABI_ISA_NONE             0u
#define NOBLE_ABI_ISA_X86_64_AVX512VL  1u
#define NOBLE_ABI_ISA_X86_64_AVX2      2u
#define NOBLE_ABI_ISA_X86_64_BASELINE  3u
#define NOBLE_ABI_ISA_AARCH64_NEON     4u
#define NOBLE_ABI_ISA_WASM32           5u
#define NOBLE_ABI_ISA_RISCV64          6u

/* Canonical fail-closed status codes (0 = OK, < 0 = error) */
typedef enum {
    NOBLE_ABI_OK                                 = 0,

    /* Boundary / argument validation errors */
    NOBLE_ABI_ERR_NULL_ARG                       = -1,
    NOBLE_ABI_ERR_LEN_OVERFLOW                   = -2,
    NOBLE_ABI_ERR_INVALID_ARG                    = -3,
    NOBLE_ABI_ERR_INTERNAL_PANIC                 = -4,

    /* `.npkg` v1/v2 core structural & NFAT errors */
    NOBLE_ABI_ERR_NPKG_TOO_SHORT                 = -101,
    NOBLE_ABI_ERR_NPKG_TOO_LARGE                 = -102,
    NOBLE_ABI_ERR_NPKG_BAD_MAGIC                 = -103,
    NOBLE_ABI_ERR_NPKG_BAD_VERSION               = -104,
    NOBLE_ABI_ERR_NPKG_UNKNOWN_FLAGS             = -105,
    NOBLE_ABI_ERR_NPKG_NONZERO_RESERVED          = -106,
    NOBLE_ABI_ERR_NPKG_FLAG_MISMATCH             = -107,
    NOBLE_ABI_ERR_NPKG_LENGTH_MISMATCH           = -108,
    NOBLE_ABI_ERR_NPKG_HEADER_HASH_MISMATCH      = -109,
    NOBLE_ABI_ERR_NPKG_BAD_SYMTAB                = -110,
    NOBLE_ABI_ERR_NPKG_SECTION_OOB               = -111,
    NOBLE_ABI_ERR_NPKG_UNALIGNED                 = -112,
    NOBLE_ABI_ERR_NPKG_OVERLAP                   = -113,
    NOBLE_ABI_ERR_NPKG_PADDING_TAMPER            = -114,
    NOBLE_ABI_ERR_NPKG_SECTION_HASH_MISMATCH     = -115,
    NOBLE_ABI_ERR_NPKG_ARTIFACT_HASH_MISMATCH    = -116,
    NOBLE_ABI_ERR_NPKG_BAD_SYMBOL                = -117,
    NOBLE_ABI_ERR_NPKG_SYMBOL_FORGED             = -118,
    NOBLE_ABI_ERR_NPKG_DUPLICATE_SYMBOL          = -119,
    NOBLE_ABI_ERR_NPKG_UNKNOWN_ISA               = -120,
    NOBLE_ABI_ERR_NPKG_INVALID_FAT               = -121,
    NOBLE_ABI_ERR_NPKG_DUPLICATE_ISA             = -122,
    NOBLE_ABI_ERR_NPKG_SLICE_HASH_MISMATCH       = -123,
    NOBLE_ABI_ERR_NPKG_SPEC_ID_MISMATCH          = -124,
    NOBLE_ABI_ERR_NPKG_EXEC_TEXT_HASH_MISMATCH   = -125,
    NOBLE_ABI_ERR_NPKG_LMS_SIGNATURE_INVALID     = -126,
    NOBLE_ABI_ERR_NPKG_LEGACY_UNREPLAYED_RETIRED = -127,
    NOBLE_ABI_ERR_NPKG_V3_MISSING_EMBEDDED_NLD1  = -128,
    NOBLE_ABI_ERR_NPKG_V3_UNVERIFIED_FORBIDDEN   = -129,
    NOBLE_ABI_ERR_RELEASE_DEV_KEY_FORBIDDEN      = -130,
    NOBLE_ABI_ERR_RELEASE_UNREPLAYED_FORBIDDEN   = -131,
    NOBLE_ABI_ERR_NPKG_V3_PROOF_TAMPERED         = -132,
    NOBLE_ABI_ERR_NPKG_V3_ARTIFACT_BINDING       = -133,
    NOBLE_ABI_ERR_NPKG_V3_UNBOUND_STATEMENT      = -134,
    NOBLE_ABI_ERR_NPKG_V3_BINDING_REQUIRED       = -135,
    NOBLE_ABI_ERR_NPKG_V3_CODE_BINDING_MISMATCH  = -136,
    NOBLE_ABI_ERR_NPKG_V3_CODE_NOT_REFERENCED    = -137,
    NOBLE_ABI_ERR_NPKG_V3_MEANING_CLOSURE        = -138,
    NOBLE_ABI_ERR_NPKG_V3_UNAUTHENTICATED        = -139,

    /* `.npkg` hosted pinned-spec-manifest/v2, metadata, witness & ELF64 binding errors */
    NOBLE_ABI_ERR_NPKG_PINNED_SPEC_V1_REJECTED   = -150,
    NOBLE_ABI_ERR_NPKG_PINNED_SPEC_INVALID       = -151,
    NOBLE_ABI_ERR_NPKG_PINNED_SPEC_MISSING       = -152,
    NOBLE_ABI_ERR_NPKG_PIN_OFFSET_MISMATCH       = -153,
    NOBLE_ABI_ERR_NPKG_PIN_MISMATCH              = -154,
    NOBLE_ABI_ERR_NPKG_TARGET_ISA_REQUIRED       = -155,
    NOBLE_ABI_ERR_NPKG_ISA_SLICE_NOT_FOUND       = -156,
    NOBLE_ABI_ERR_NPKG_UNPINNED_SYMBOL           = -157,
    NOBLE_ABI_ERR_NPKG_WITNESS_MISSING           = -158,
    NOBLE_ABI_ERR_NPKG_UNEXPECTED_WITNESS        = -159,
    NOBLE_ABI_ERR_NPKG_WITNESS_HASH_MISMATCH     = -160,
    NOBLE_ABI_ERR_NPKG_WITNESS_INVALID           = -161,
    NOBLE_ABI_ERR_NPKG_MANIFEST_DUPLICATE_KEY    = -162,
    NOBLE_ABI_ERR_NPKG_METADATA_DUPLICATE_KEY    = -163,
    NOBLE_ABI_ERR_NPKG_WITNESS_DUPLICATE_KEY     = -164,
    NOBLE_ABI_ERR_NPKG_METADATA_ID_MISMATCH      = -165,
    NOBLE_ABI_ERR_NPKG_INVALID_METADATA          = -166,
    NOBLE_ABI_ERR_NPKG_ELF_HEADER                = -167,
    NOBLE_ABI_ERR_NPKG_ELF_INVALID               = -168,
    NOBLE_ABI_ERR_NPKG_EXEC_TEXT_MISMATCH        = -169,
    NOBLE_ABI_ERR_NPKG_SYMTAB_MISMATCH           = -170,
    NOBLE_ABI_ERR_NPKG_UNSUPPORTED_ELF_KIND      = -171,
    NOBLE_ABI_ERR_NPKG_PINNED_STMT_MISMATCH      = -172,

    /* `NSTO` v1 container, trampoline, base-table & hot-swap subsumption errors */
    NOBLE_ABI_ERR_NSTO_TRUNCATED                 = -201,
    NOBLE_ABI_ERR_NSTO_BAD_MAGIC                 = -202,
    NOBLE_ABI_ERR_NSTO_BAD_VERSION               = -203,
    NOBLE_ABI_ERR_NSTO_BAD_FLAGS                 = -204,
    NOBLE_ABI_ERR_NSTO_UNSUPPORTED_ISA           = -205,
    NOBLE_ABI_ERR_NSTO_BAD_ENTRY_COUNT           = -206,
    NOBLE_ABI_ERR_NSTO_BAD_DEP_COUNT             = -207,
    NOBLE_ABI_ERR_NSTO_BAD_TRAMPOLINE_STRIDE     = -208,
    NOBLE_ABI_ERR_NSTO_LAYOUT_OVERFLOW           = -209,
    NOBLE_ABI_ERR_NSTO_BAD_CODE_OFFSET           = -210,
    NOBLE_ABI_ERR_NSTO_CODE_TOO_SHORT            = -211,
    NOBLE_ABI_ERR_NSTO_TRAILING_BYTES            = -212,
    NOBLE_ABI_ERR_NSTO_FILE_TOO_LARGE            = -213,
    NOBLE_ABI_ERR_NSTO_A64_UNALIGNED             = -214,
    NOBLE_ABI_ERR_NSTO_DIRTY_HEADER_GAP          = -215,
    NOBLE_ABI_ERR_NSTO_ENTRY_OOB                 = -216,
    NOBLE_ABI_ERR_NSTO_BAD_SLOT_INDEX            = -217,
    NOBLE_ABI_ERR_NSTO_BODY_IN_TRAMPOLINES       = -218,
    NOBLE_ABI_ERR_NSTO_EMPTY_BODY                = -219,
    NOBLE_ABI_ERR_NSTO_BODY_OOB                  = -220,
    NOBLE_ABI_ERR_NSTO_BODY_OVERLAP_OR_UNSORTED  = -221,
    NOBLE_ABI_ERR_NSTO_GAP_TOO_LARGE             = -222,
    NOBLE_ABI_ERR_NSTO_BAD_RESERVED              = -223,
    NOBLE_ABI_ERR_NSTO_DUPLICATE_CONTRACT_ID     = -224,
    NOBLE_ABI_ERR_NSTO_TRAMPOLINE_OOB            = -225,
    NOBLE_ABI_ERR_NSTO_INDIRECT_GADGET_FORBIDDEN = -226,
    NOBLE_ABI_ERR_NSTO_BAD_TRAMPOLINE_TARGET     = -227,
    NOBLE_ABI_ERR_NSTO_BAD_TRAMPOLINE_PAD        = -228,
    NOBLE_ABI_ERR_NSTO_TRAMPOLINE_DISP_OVERFLOW  = -229,
    NOBLE_ABI_ERR_NSTO_UNVERIFIED_GAP_BYTES      = -230,
    NOBLE_ABI_ERR_NSTO_BASE_TABLE_FULL           = -231,
    NOBLE_ABI_ERR_NSTO_NULL_OR_EMPTY_BASE        = -232,
    NOBLE_ABI_ERR_NSTO_UNALIGNED_BASE            = -233,
    NOBLE_ABI_ERR_NSTO_BASE_OVERFLOW             = -234,
    NOBLE_ABI_ERR_NSTO_BASE_OVERLAP              = -235,
    NOBLE_ABI_ERR_NSTO_HOTSWAP_ENTRY_SHRINK      = -236,
    NOBLE_ABI_ERR_NSTO_HOTSWAP_CONTRACT_MISMATCH = -237,
    NOBLE_ABI_ERR_NSTO_HOTSWAP_CAP_ESCALATION    = -238,
    NOBLE_ABI_ERR_NSTO_HOTSWAP_STACK_WIDENED     = -239,
    NOBLE_ABI_ERR_NSTO_HOTSWAP_ISA_MISMATCH      = -240,
    NOBLE_ABI_ERR_NSTO_ARTIFACT_PIN_MISMATCH     = -241,
    NOBLE_ABI_ERR_NSTO_CODE_PIN_MISMATCH         = -242,
    NOBLE_ABI_ERR_NSTO_ISA_MISMATCH              = -243,

    /* `NLD1` binary Merkle-delta `#![no_std]` CIC proof replay errors */
    NOBLE_ABI_ERR_NLD1_TOO_LARGE                 = -301,
    NOBLE_ABI_ERR_NLD1_INVALID_MAGIC             = -302,
    NOBLE_ABI_ERR_NLD1_UNSUPPORTED_VERSION       = -303,
    NOBLE_ABI_ERR_NLD1_INVALID_FLAGS             = -304,
    NOBLE_ABI_ERR_NLD1_TRUNCATED                 = -305,
    NOBLE_ABI_ERR_NLD1_TRAILING_BYTES            = -306,
    NOBLE_ABI_ERR_NLD1_PAYLOAD_HASH_MISMATCH     = -307,
    NOBLE_ABI_ERR_NLD1_BASE_CLOSURE_MISMATCH     = -308,
    NOBLE_ABI_ERR_NLD1_SHADOWS_BASE_DECL         = -309,
    NOBLE_ABI_ERR_NLD1_DUPLICATE_DECL            = -310,
    NOBLE_ABI_ERR_NLD1_FORBIDDEN_AXIOM           = -311,
    NOBLE_ABI_ERR_NLD1_INVALID_INDEX             = -312,
    NOBLE_ABI_ERR_NLD1_MISSING_SYMBOL_DELTA      = -313,
    NOBLE_ABI_ERR_NLD1_BASE_INVALID              = -314,
    NOBLE_ABI_ERR_NLD1_KERNEL_TYPE_MISMATCH      = -315,
    NOBLE_ABI_ERR_NLD1_KERNEL_UNKNOWN_CONST      = -316,
    NOBLE_ABI_ERR_NLD1_KERNEL_REJECTED           = -317,
    NOBLE_ABI_ERR_NLD1_DELTA_PIN_MISMATCH        = -318,
    NOBLE_ABI_ERR_NLD1_BASE_PIN_MISMATCH         = -319
} noble_verify_abi_status_t;

/* Output summary written by `noble_verify_npkg_v2_abi` (caller-owned, zeroed on failure). */
typedef struct {
    uint32_t version;
    uint32_t flags;
    uint32_t elf_kind;              /* 0 = ET_EXEC, 1 = ET_DYN */
    uint32_t is_fat_multi_isa;      /* 0 = single-ISA, 1 = NFAT multi-ISA */
    uint32_t sym_count;
    uint32_t fat_slice_count;
    uint32_t selected_isa_wire_id;  /* 0 if single-ISA / unselected */
    uint32_t reserved;
    uint64_t symtab_off;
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
    uint8_t  spec_id[32];
    uint8_t  contract_id[32];
    uint8_t  abi_id[32];
    uint8_t  artifact_blake3[32];
    uint8_t  exec_text_blake3[32];
    uint8_t  npkg_blake3[32];
} noble_npkg_verify_out_t;

/* Output summary written by `noble_abi_verify_npkg_nld1`, `noble_abi_verify_npkg_v3` and
 * `noble_stdlib_admit_npkg_v3` (zeroed on failure). `admitted == 1` only when consumer statements
 * AND code bindings bound every symbol, which only `noble_stdlib_admit_npkg_v3` checks; the
 * other two always report 0 (audit F2). */
typedef struct {
    uint32_t admitted;
    uint32_t npkg_version;
    uint32_t npkg_flags;
    uint32_t sym_count;
    uint32_t base_decl_count;
    uint32_t delta_checked_decls;
    uint32_t delta_checked_theorems;
    uint32_t delta_checked_defs;
    uint64_t exec_text_off;
    uint64_t exec_text_len;
    uint64_t steps_used;
    uint64_t delta_wire_bytes;
    uint8_t  spec_id[32];
    uint8_t  contract_id[32];
    uint8_t  abi_id[32];
    uint8_t  exec_text_blake3[32];
    uint8_t  npkg_blake3[32];
    uint8_t  base_closure_blake3[32];
    uint8_t  delta_payload_blake3[32];
} noble_npkg_nld1_verify_out_t;

/* Output summary written by `noble_verify_nsto_v1_abi` and `noble_verify_hotswap_subsumption_abi`. */
typedef struct {
    uint32_t version;
    uint32_t isa_wire_id;
    uint32_t entry_count;
    uint32_t dep_count;
    uint32_t trampoline_stride;
    uint32_t reserved;
    uint64_t code_offset;
    uint64_t code_len;
    uint64_t trampoline_end;
    uint8_t  artifact_blake3[32];
    uint8_t  code_blake3[32];
} noble_nsto_verify_out_t;

/* Input slot descriptor for `noble_compute_base_table_blake3_abi` (<= 64 slots). */
typedef struct {
    uint32_t dep_idx;
    uint32_t entry_count;
    uint32_t isa_wire_id;
    uint32_t reserved;              /* MUST be 0 */
    uint64_t base_addr;             /* MUST be non-zero, 4 KiB-aligned */
    uint64_t code_len;              /* MUST be > 0, no u64 overflow */
    uint64_t generation;
    uint8_t  artifact_blake3[32];
    uint8_t  code_blake3[32];
} noble_base_table_slot_desc_t;

uint32_t noble_verify_abi_version(void);

const char *noble_verify_abi_status_code(int32_t status);

/* Bare-metal `#![no_std]` zero-alloc `.npkg` v1/v2 container verifier backed directly
 * by Verus-verified `noble_pcc_elf_core::npkg_header_core` + pure BLAKE3 (`r[DSHELL-C99-01]`).
 * Available in both hosted and bare-metal `staticlib` builds (`x86_64/aarch64/riscv64/wasm32-unknown-none`). */
int32_t noble_baremetal_verify_npkg_abi(
    const uint8_t *npkg_ptr,
    size_t npkg_len,
    noble_npkg_verify_out_t *out);

/* Bare-metal `#![no_std]` zero-alloc pure BLAKE3-256 digest helper. */
int32_t noble_baremetal_blake3_abi(
    const uint8_t *data_ptr,
    size_t data_len,
    uint8_t out_digest_32[32]);

int32_t noble_verify_npkg_v2_abi(
    const uint8_t *npkg_ptr,
    size_t npkg_len,
    const uint8_t *manifest_ptr,
    size_t manifest_len,
    uint32_t target_isa_wire_id,
    const uint8_t *expected_spec_id_32,
    const uint8_t *expected_exec_text_blake3_32,
    const uint8_t *expected_artifact_blake3_32,
    const uint8_t *lookup_sym_ptr,
    size_t lookup_sym_len,
    noble_npkg_verify_out_t *out);

int32_t noble_abi_verify_npkg_nld1(
    const uint8_t *npkg_ptr,
    size_t npkg_len,
    const uint8_t *base_ndjson_ptr,
    size_t base_ndjson_len,
    const uint8_t *nld1_ptr,
    size_t nld1_len,
    const uint8_t *target_root_ptr,
    size_t target_root_len,
    const uint8_t *expected_spec_id_32,
    const uint8_t *expected_exec_text_blake3_32,
    const uint8_t *expected_base_closure_blake3_32,
    const uint8_t *expected_delta_payload_blake3_32,
    noble_npkg_nld1_verify_out_t *out);

/* `.npkg` v3 verifier with UNCONDITIONAL `#![no_std]` NoStdLeanKernel replay of 100% of
 * embedded per-symbol NLD1 proofs. It takes no consumer statements or code bindings, so it
 * reports `admitted == 0`; map code only after `noble_stdlib_admit_npkg_v3` admits it.
 * Rejects legacy unreplayed v1/v2 containers (-127 E_NPKG_LEGACY_UNREPLAYED_RETIRED),
 * CI dev keys when require_prod_key_custody != 0 (-130 E_RELEASE_DEV_KEY_FORBIDDEN),
 * and validly signed compromised-key forgeries fail-closed. */
int32_t noble_abi_verify_npkg_v3(
    const uint8_t *npkg_ptr,
    size_t npkg_len,
    const uint8_t *base_ndjson_ptr,
    size_t base_ndjson_len,
    const uint8_t *expected_spec_id_32,
    const uint8_t *expected_exec_text_blake3_32,
    const uint8_t *lms_pubkey_ptr,
    size_t lms_pubkey_len,
    const uint8_t *lms_sig_ptr,
    size_t lms_sig_len,
    uint32_t require_prod_key_custody,
    noble_npkg_nld1_verify_out_t *out);

int32_t noble_verify_nsto_v1_abi(
    const uint8_t *nsto_ptr,
    size_t nsto_len,
    const uint8_t *expected_artifact_blake3_32,
    const uint8_t *expected_code_blake3_32,
    uint32_t expected_isa_wire_id,
    noble_nsto_verify_out_t *out);

int32_t noble_verify_hotswap_subsumption_abi(
    const uint8_t *old_nsto_ptr,
    size_t old_nsto_len,
    const uint8_t *new_nsto_ptr,
    size_t new_nsto_len,
    noble_nsto_verify_out_t *new_out);

int32_t noble_compute_base_table_blake3_abi(
    const noble_base_table_slot_desc_t *slots_ptr,
    size_t slot_count,
    uint8_t out_digest_32[32]);

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_VERIFY_ABI_H */
