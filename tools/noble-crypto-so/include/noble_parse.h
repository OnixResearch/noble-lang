/*
 * noble_parse.h — Zero-Dependency C99 ABI for Proof-Carrying libnoble_parse.npkg
 *
 * Exports 3 hostile-input zero-CVE parser kernels packed contiguously with
 * ZERO unverified executable bytes and ZERO inter-symbol/trailing padding:
 *   1. noble_utf8_validate_fast (RFC 3629 strict UTF-8 validator, 506 B x86_64+avx2,
 *                                8 B stack, verbatim Lean 4.35 byte-proved)
 *   2. noble_http1_req_parse    (RFC 9112 strict HTTP/1.1 anti-smuggling request parser,
 *                                x86_64, 352 B stack, compiled from kernels/parse/http1_req_parse.nssa)
 *   3. noble_dns_wire_parse     (RFC 1035 strict DNS wire-format & anti-compression-loop parser,
 *                                x86_64, 160 B stack, compiled from kernels/parse/dns_wire_parse.nssa)
 *
 * Calling Convention: System V AMD64 4-arg StoreWorld ABI
 *   int64_t fn(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len)
 */

#ifndef NOBLE_PARSE_H
#define NOBLE_PARSE_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Static stack bounds (bytes) */
#define NOBLE_UTF8_VALIDATE_FAST_STACK_BOUND_BYTES   8u
#define NOBLE_HTTP1_REQ_PARSE_STACK_BOUND_BYTES      352u
#define NOBLE_DNS_WIRE_PARSE_STACK_BOUND_BYTES       160u
#define NOBLE_PARSE_MAX_STACK_BOUND_BYTES            352u

/* Caller-allocated buffer sizes (bytes) */
#define NOBLE_PARSE_CTX_BYTES                        128u
#define NOBLE_UTF8_MAX_INPUT_BYTES                   65536u
#define NOBLE_HTTP1_MAX_INPUT_BYTES                  4096u
#define NOBLE_DNS_MIN_PACKET_BYTES                   12u
#define NOBLE_DNS_MAX_PACKET_BYTES                   512u

/* Operation codes */
#define NOBLE_UTF8_OP_VALIDATE                       1
#define NOBLE_HTTP1_OP_PARSE_REQ                     1
#define NOBLE_DNS_OP_PARSE_WIRE                      1

/* Shared & per-kernel return codes */
#define NOBLE_PARSE_OK                               0
#define NOBLE_PARSE_ERR_BAD_LEN                      (-1)
#define NOBLE_PARSE_ERR_UNKNOWN_OP                   (-44)

/* RFC 3629 UTF-8 errors */
#define NOBLE_UTF8_ERR_INVALID                       (-2)

/* RFC 9112 HTTP/1.1 anti-smuggling errors */
#define NOBLE_HTTP1_ERR_BARE_CRLF                    (-2)
#define NOBLE_HTTP1_ERR_FORBIDDEN_BYTE               (-3)
#define NOBLE_HTTP1_ERR_OBS_FOLD                     (-4)
#define NOBLE_HTTP1_ERR_BAD_SYNTAX                   (-5)
#define NOBLE_HTTP1_ERR_DUP_CONTENT_LENGTH           (-6)
#define NOBLE_HTTP1_ERR_CL_TE_SMUGGLING              (-7)
#define NOBLE_HTTP1_ERR_INCOMPLETE                   (-8)

/* RFC 1035 DNS wire-format errors */
#define NOBLE_DNS_ERR_TRUNCATED                      (-2)
#define NOBLE_DNS_ERR_PTR_LOOP_OR_FWD                (-3)
#define NOBLE_DNS_ERR_LABEL_GT_63                    (-4)
#define NOBLE_DNS_ERR_NAME_GT_255                    (-5)

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_PARSE_H */
