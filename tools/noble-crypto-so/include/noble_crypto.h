/*
 * noble_crypto.h — Drop-In Proof-Carrying C99 ABI for libnoble_crypto.so
 *
 * Exports 6 formally verified x86-64 System V AMD64 cryptographic kernels
 * extracted verbatim from Noble's Lean 4.35 triple-kernel proofs:
 *   - noble_rfc8439_ct_verify  (RFC 8439 constant-time 128-bit tag verify)
 *   - noble_chacha20_block     (RFC 8439 §2.3.2 ChaCha20 block & §2.4.2 XOR)
 *   - noble_poly1305_mac       (RFC 8439 §2.5 Poly1305 130-bit MAC & CT verify)
 *   - noble_mlkem1024_ntt      (NIST FIPS 203 ML-KEM-1024 NTT / INTT / MultiplyNTTs)
 *   - noble_mldsa87_ntt        (NIST FIPS 204 ML-DSA-87 NTT / INTT / MultiplyNTT)
 *   - noble_keccak_f1600       (NIST FIPS 202 Keccak-f[1600] / SHA3-384 / SHA3-512 / SHAKE256)
 *
 * Verification Tier: T1_NATIVE_BYTES (x86_64 System V AMD64, StoreWorld ABI)
 * ELF64 Security:    ET_DYN, zero DT_NEEDED, zero PT_INTERP, zero PT_TLS,
 *                    non-executable PT_GNU_STACK, W^X clean, PT_DYNAMIC
 *                    mapped-byte equal, zero unverified executable bytes.
 */

#ifndef NOBLE_CRYPTO_H
#define NOBLE_CRYPTO_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Required caller-allocated buffer sizes (bytes) per kernel. */
#define NOBLE_RFC8439_CT_VERIFY_TAGS_BYTES  64u
#define NOBLE_RFC8439_CT_VERIFY_OUT_BYTES   64u

#define NOBLE_CHACHA20_CTX_BYTES            256u
#define NOBLE_CHACHA20_IO_BYTES             2048u
#define NOBLE_CHACHA20_OP_BLOCK             1
#define NOBLE_CHACHA20_OP_XOR               2

#define NOBLE_POLY1305_CTX_BYTES            128u
#define NOBLE_POLY1305_IO_BYTES             1024u
#define NOBLE_POLY1305_OP_MAC               1
#define NOBLE_POLY1305_OP_VERIFY            2

#define NOBLE_MLKEM1024_NTT_CTX_BYTES       1024u
#define NOBLE_MLKEM1024_NTT_IO_BYTES        2048u
#define NOBLE_MLKEM1024_OP_NTT              1
#define NOBLE_MLKEM1024_OP_INTT             2
#define NOBLE_MLKEM1024_OP_MULTIPLY_NTTS    3
#define NOBLE_MLKEM1024_OP_MONT_REDUCE      4

#define NOBLE_MLDSA87_NTT_CTX_BYTES         2048u
#define NOBLE_MLDSA87_NTT_IO_BYTES          4096u
#define NOBLE_MLDSA87_OP_NTT                1
#define NOBLE_MLDSA87_OP_INTT               2
#define NOBLE_MLDSA87_OP_MULTIPLY_NTT       3

#define NOBLE_KECCAK_F1600_CTX_BYTES        1024u
#define NOBLE_KECCAK_F1600_IO_BYTES         2048u
#define NOBLE_KECCAK_OP_PERMUTE             1
#define NOBLE_KECCAK_OP_SHA3_384            2
#define NOBLE_KECCAK_OP_SHA3_512            3
#define NOBLE_KECCAK_OP_SHAKE256            4

/* Common return status codes. */
#define NOBLE_CRYPTO_OK                     0
#define NOBLE_CRYPTO_ERR_BAD_LEN           (-1)
#define NOBLE_CRYPTO_ERR_TAG_MISMATCH      (-33)
#define NOBLE_CRYPTO_ERR_UNKNOWN_OP        (-44)

/*
 * RFC 8439 constant-time 128-bit Poly1305 tag verification & fail-closed gate.
 *   tags[0..16)  : computed 128-bit tag
 *   tags[16..32) : expected 128-bit tag
 *   out[0..16)   : plaintext block (preserved on match, zeroed on mismatch)
 * Returns 0 on match, -33 on mismatch.
 */
int64_t noble_rfc8439_ct_verify(uint8_t *tags, uint8_t *out, int64_t op, int64_t arg);

/*
 * RFC 8439 §2.3.2 ChaCha20 block function & §2.4.2 keystream XOR.
 *   ctx[0..32)  : 256-bit key (8 x u32 LE)
 *   ctx[32..44) : 96-bit nonce (3 x u32 LE)
 *   ctx[44..48) : u32 LE initial block counter
 *   op=1 (BLOCK): writes 64-byte keystream block to io[0..64), returns 64.
 *   op=2 (XOR)  : XORs io[0..len) -> io[1024..1024+len), len <= 1024, returns len.
 */
int64_t noble_chacha20_block(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);

/*
 * RFC 8439 §2.5 Poly1305 130-bit MAC & constant-time verify.
 *   ctx[0..32)  : 256-bit one-time key (r[0..16), s[16..32))
 *   ctx[32..48) : output tag (op=1) or expected tag (op=2)
 *   io[0..len)  : message bytes (len <= 1024)
 *   op=1 (MAC)   : writes 16-byte tag to ctx[32..48), returns 16.
 *   op=2 (VERIFY): returns 0 on match, -33 on mismatch.
 */
int64_t noble_poly1305_mac(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);

/*
 * NIST FIPS 203 ML-KEM-1024 NTT / INTT / MultiplyNTTs (q = 3329, n = 256).
 *   ctx : 1024 B scratch
 *   io[0..512)     : poly f (256 x u16 LE in [0, 3329))
 *   io[512..1024)  : poly g (for op=3)
 *   io[1024..1536) : poly out (for op=3)
 */
int64_t noble_mlkem1024_ntt(uint8_t *ctx, uint8_t *io, int64_t op, int64_t arg);

/*
 * NIST FIPS 204 ML-DSA-87 NTT / INTT / Pointwise Multiply (q = 8380417, n = 256).
 *   ctx : 2048 B scratch
 *   io[0..1024)    : poly f (256 x u32 LE in [0, 8380417))
 *   io[1024..2048) : poly g (for op=3)
 *   io[2048..3072) : poly out (for op=3)
 */
int64_t noble_mldsa87_ntt(uint8_t *ctx, uint8_t *io, int64_t op, int64_t arg);

/*
 * NIST FIPS 202 Keccak-f[1600] 24-round permutation + SHA3-384 / SHA3-512 / SHAKE256.
 *   ctx : 1024 B state + scratch (ctx[864..872) = u64 LE XOF length for op=4)
 *   io[0..1024)    : input message (or 200-byte raw state for op=1)
 *   io[1024..1536) : output digest / XOF bytes (or 200-byte permuted state for op=1)
 */
int64_t noble_keccak_f1600(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_CRYPTO_H */
