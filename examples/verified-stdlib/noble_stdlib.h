#ifndef NOBLE_STDLIB_H
#define NOBLE_STDLIB_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Noble Verified C-ABI Stdlib (`libnoble_verify_abi`)
 *
 * Alignment-safe, panic-safe, fail-closed C99/C11 bindings over Verus-verified
 * `noble-pcc-elf-core` and `#![no_std]` `NoStdLeanKernel` (`noble-verify-core`).
 * ========================================================================= */

/* Status codes */
#define NOBLE_ABI_OK                                 0
#define NOBLE_ABI_ERR_NULL_ARG                      -1
#define NOBLE_ABI_ERR_LEN_OVERFLOW                  -2
#define NOBLE_ABI_ERR_INVALID_ARG                   -3
#define NOBLE_ABI_ERR_INTERNAL_PANIC                -4

#define NOBLE_ABI_ERR_NPKG_LMS_SIGNATURE_INVALID  -126
#define NOBLE_ABI_ERR_NPKG_LEGACY_RETIRED         -127
#define NOBLE_ABI_ERR_RELEASE_DEV_KEY_FORBIDDEN   -130
#define NOBLE_ABI_ERR_NPKG_V3_UNBOUND_STATEMENT   -134
#define NOBLE_ABI_ERR_NPKG_V3_BINDING_REQUIRED    -135
#define NOBLE_ABI_ERR_NPKG_V3_CODE_BINDING_MISMATCH -136
#define NOBLE_ABI_ERR_NPKG_V3_CODE_NOT_REFERENCED -137
#define NOBLE_ABI_ERR_NPKG_V3_MEANING_CLOSURE     -138
#define NOBLE_ABI_ERR_NPKG_V3_UNAUTHENTICATED     -139

#define NOBLE_ABI_ERR_STDLIB_JSON_SYNTAX          -401
#define NOBLE_ABI_ERR_STDLIB_JSON_DUPLICATE_KEY   -402
#define NOBLE_ABI_ERR_STDLIB_JSON_DEPTH_EXCEEDED  -403
#define NOBLE_ABI_ERR_STDLIB_JSON_INVALID_ESCAPE  -404
#define NOBLE_ABI_ERR_STDLIB_JSON_TRAILING_GARBAGE -405
#define NOBLE_ABI_ERR_STDLIB_INVALID_UTF8         -406
#define NOBLE_ABI_ERR_STDLIB_DNS_INVALID          -407
#define NOBLE_ABI_ERR_STDLIB_ASN1_DER_INVALID     -408
#define NOBLE_ABI_ERR_STDLIB_MCP_LEN              -409
#define NOBLE_ABI_ERR_STDLIB_MCP_FORBIDDEN_CHAR   -410
#define NOBLE_ABI_ERR_STDLIB_MCP_TRAVERSAL        -411
#define NOBLE_ABI_ERR_STDLIB_MCP_METHOD_DENIED    -412

/* MCP policy flags */
#define NOBLE_MCP_FLAG_STRICT_BACKSLASH    (1u << 0)
#define NOBLE_MCP_FLAG_REQUIRE_JSONRPC_2_0 (1u << 1)

/* MCP matched allowlisted method IDs */
#define NOBLE_MCP_METHOD_UNKNOWN        0u
#define NOBLE_MCP_METHOD_INITIALIZE     1u
#define NOBLE_MCP_METHOD_TOOLS_LIST     2u
#define NOBLE_MCP_METHOD_TOOLS_CALL     3u
#define NOBLE_MCP_METHOD_RESOURCES_LIST 4u
#define NOBLE_MCP_METHOD_RESOURCES_READ 5u
#define NOBLE_MCP_METHOD_PING           6u

typedef struct NobleStdlibByteSlice {
    const uint8_t *ptr;
    size_t len;
} NobleStdlibByteSlice;

typedef struct NobleStdlibLmsOut {
    uint32_t verified;
    uint32_t is_hss;
    uint32_t leaf_index;
    uint32_t reserved;
    uint8_t pubkey_blake3[32];
    uint8_t msg_blake3[32];
} NobleStdlibLmsOut;

typedef struct NobleStdlibJsonOut {
    uint32_t valid;
    uint32_t max_depth_allowed;
    uint64_t bytes_scanned;
    uint8_t doc_blake3[32];
} NobleStdlibJsonOut;

typedef struct NobleStdlibUtf8Out {
    uint32_t valid;
    uint32_t reserved;
    uint64_t scalar_count;
    uint64_t offending_offset;
} NobleStdlibUtf8Out;

typedef struct NobleStdlibDnsOut {
    uint32_t valid;
    uint32_t label_count;
    uint32_t max_label_len;
    uint32_t offending_offset;
} NobleStdlibDnsOut;

typedef struct NobleStdlibAsn1DerHeaderOut {
    uint8_t tag;
    uint8_t tag_class;
    uint8_t constructed;
    uint8_t reserved;
    uint32_t header_len;
    uint64_t content_len;
    uint64_t total_len;
} NobleStdlibAsn1DerHeaderOut;

typedef struct NobleStdlibMcpPolicyOut {
    int32_t decision_code;
    uint32_t matched_method_id;
    uint64_t offending_offset;
    uint64_t scanned_bytes;
} NobleStdlibMcpPolicyOut;

/* Consumer policy for one (isa, symbol): the expected theorem statement AND the code binding.
 * code_def names the NLD1 definition that must hold the symbol's exact bytes
 * (code_layout 0 = List UInt8, 1 = List (List UInt8)); meaning_closure_blake3_32 points at the
 * consumer's 32-byte pin over every definition behind the statement. reserved0 must be 0.
 * A descriptor without code_def/meaning pin fails with -135 (E_NPKG_V3_BINDING_REQUIRED). */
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

typedef struct NobleNpkgNld1VerifyOut {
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
    uint8_t spec_id[32];
    uint8_t contract_id[32];
    uint8_t abi_id[32];
    uint8_t exec_text_blake3[32];
    uint8_t npkg_blake3[32];
    uint8_t base_closure_blake3[32];
    uint8_t delta_payload_blake3[32];
} NobleNpkgNld1VerifyOut;

uint32_t noble_verify_abi_version(void);
const char *noble_verify_abi_status_code(int32_t status);

int32_t noble_stdlib_blake3_256(
    const uint8_t *data_ptr,
    size_t data_len,
    uint8_t *out_digest_32
);

int32_t noble_stdlib_blake3_256_chunks(
    const NobleStdlibByteSlice *chunks_ptr,
    size_t chunk_count,
    uint8_t *out_digest_32
);

int32_t noble_stdlib_lms_verify(
    const uint8_t *pubkey_ptr,
    size_t pubkey_len,
    const uint8_t *msg_ptr,
    size_t msg_len,
    const uint8_t *sig_ptr,
    size_t sig_len,
    NobleStdlibLmsOut *out
);

int32_t noble_stdlib_strict_json_validate(
    const uint8_t *json_ptr,
    size_t json_len,
    uint32_t max_depth,
    NobleStdlibJsonOut *out
);

int32_t noble_stdlib_utf8_validate(
    const uint8_t *bytes_ptr,
    size_t bytes_len,
    NobleStdlibUtf8Out *out
);

int32_t noble_stdlib_dns_label_validate(
    const uint8_t *name_ptr,
    size_t name_len,
    NobleStdlibDnsOut *out
);

int32_t noble_stdlib_asn1_der_header(
    const uint8_t *der_ptr,
    size_t der_len,
    uint32_t require_exact_len,
    NobleStdlibAsn1DerHeaderOut *out
);

int32_t noble_stdlib_mcp_policy_eval(
    const uint8_t *req_ptr,
    size_t req_len,
    uint32_t max_len,
    uint32_t flags,
    NobleStdlibMcpPolicyOut *out
);

/* Admits only signed (LMS/HSS) packages whose theorems are about each symbol's exact bytes
 * under the consumer's pinned definitions. Keyless calls (both key pairs NULL, 0) fail with
 * -139 (E_NPKG_V3_UNAUTHENTICATED); code-binding failures return -135..-138. */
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
    NobleNpkgNld1VerifyOut *out
);

/* =========================================================================
 * Optional Standalone `.nssa` Kernel ABI (`kernels/crypto/adler32_swar.nssa`)
 *
 * Honest Status (Inv #15): UNPROVED IN LEAN (machine-byte proof pending);
 * empirically validated on 8/8 RFC 1950 KATs + streaming + negative length
 * control. Link against `libnoble_adler32_swar.so` lowered via `noble-lower`.
 * ========================================================================= */
#define NOBLE_ADLER32_MAX_LEN 1073741824LL

int64_t noble_adler32(
    uint8_t *ctx,
    const uint8_t *io,
    int64_t init_adler,
    int64_t len
);

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_STDLIB_H */
