/*
 * noble_crypto.h — Drop-In Proof-Carrying C99 ABI for libnoble_crypto.so
 *
 * Exports 14 formally verified x86-64 System V AMD64 cryptographic kernels
 * extracted verbatim from Noble's Lean 4.35 triple-kernel proofs (10 primitives +
 * 4 hash-linked whole-protocol compositions):
 *   - noble_rfc8439_ct_verify          (RFC 8439 constant-time 128-bit tag verify & wipe)
 *   - noble_chacha20_block             (RFC 8439 §2.3.2 ChaCha20 block & §2.4.2 XOR)
 *   - noble_poly1305_mac               (RFC 8439 §2.5 Poly1305 130-bit MAC & CT verify)
 *   - noble_mlkem1024_ntt              (NIST FIPS 203 ML-KEM-1024 NTT / INTT / MultiplyNTTs / Reduce)
 *   - noble_mldsa87_ntt                (NIST FIPS 204 ML-DSA-87 NTT / INTT / MultiplyNTT / Reduce)
 *   - noble_keccak_f1600               (NIST FIPS 202 Keccak-f[1600] / SHA3-384 / SHA3-512 / SHAKE256)
 *   - noble_mlkem1024_fo_select_verify (NIST FIPS 203 Alg. 18 ML-KEM-1024 CT FO implicit-reject select)
 *   - noble_mldsa87_verify_gate        (NIST FIPS 204 Alg. 8 ML-DSA-87 CT norm/hint/c_tilde verify gate)
 *   - noble_sha3_sponge_absorb_pad     (NIST FIPS 202 SHA3-256 / SHAKE256 sponge rate-absorb XOR & pad10*1)
 *   - noble_blake3_compress            (Official BLAKE3 7-round SIMD compression: 64 B full / 32 B CV)
 *   - noble_aead_chacha20_poly1305_seal (RFC 8439 §2.8 arbitrary-length streaming AEAD Seal)
 *   - noble_aead_chacha20_poly1305_open (RFC 8439 §2.8 arbitrary-length streaming AEAD Open + zero-wipe)
 *   - noble_mlkem1024_core_pipeline    (NIST FIPS 203 ML-KEM-1024 NTT + poly add + CT compare + FO select)
 *   - noble_mldsa87_verify_pipeline    (NIST FIPS 204 ML-DSA-87 NTT + poly sub + verify gate)
 *
 * Verification Tier: T1_NATIVE_BYTES (x86_64 System V AMD64, StoreWorld/RegAlloc/SIMD ABI)
 * Required ISA:      Aggregate library ISA is x86_64+avx2+bmi1+avx512f+avx512vl:
 *                      - noble_chacha20_block         : x86_64+avx2+avx512f+avx512vl
 *                      - noble_blake3_compress        : x86_64+avx2+avx512f+avx512vl
 *                      - noble_aead_chacha20_poly1305_{seal,open}: x86_64+avx2+avx512f+avx512vl
 *                      - noble_keccak_f1600           : x86_64+avx2+bmi1
 *                      - noble_mlkem1024_ntt / _core_pipeline : x86_64+avx2
 *                      - noble_mldsa87_ntt / _verify_pipeline : x86_64+avx2
 *                      - noble_sha3_sponge_absorb_pad : x86_64+avx2
 *                      - all other 4 symbols          : baseline x86_64
 * ELF64 Security:    ET_DYN, zero DT_NEEDED, zero PT_INTERP, zero PT_TLS,
 *                    zero STT_GNU_IFUNC, non-executable PT_GNU_STACK, W^X clean,
 *                    PT_DYNAMIC mapped-byte equal, valid .text section header,
 *                    zero unverified executable bytes, zero padding.
 *
 * Global Caller Preconditions (Required by Lean 4.35 `SWEntryPreSat` & `StackMemDisjoint`):
 *   1. Non-NULL Writable Buffers: Every pointer argument MUST be non-NULL and point to
 *      caller-owned writable memory of at least the kernel's `NOBLE_*_BYTES` span.
 *   2. Disjointness / `restrict`: Unless explicitly documented as aliasing-safe
 *      (`noble_mlkem1024_fo_select_verify`), pointer arguments (`ctx` / `io`, `tags` / `out`,
 *      `ctilde` / `out`, `state` / `blk`) MUST be pairwise disjoint (`restrict` in C99) and
 *      MUST NOT overlap the active call stack `[rsp - stack_bound, rsp]`.
 *   3. Alignment: Buffers require only 1-byte alignment (x86-64 unaligned loads/stores
 *      are formally modeled at byte granularity); 8-byte alignment is recommended for
 *      performance. Call-site `%rsp` MUST follow System V AMD64 ABI (`rsp % 16 == 0`
 *      before `call`, so callee enters with `rsp % 16 == 8`).
 *   4. Stack Headroom: Caller MUST provide at least `NOBLE_*_STACK_BOUND_BYTES` bytes
 *      of contiguous writable stack space below `%rsp` (exact Lean-proved
 *      `raStaticStackBound` / `swStaticStackBound` / superopt static stack bounds,
 *      including saved callee-saved regs + local frame).
 *   5. Callee-Saved Preservation: Every kernel preserves `rbx, rbp, r12, r13, r14, r15`
 *      and restores `%rsp` identically upon return.
 */

#ifndef NOBLE_CRYPTO_H
#define NOBLE_CRYPTO_H

#include <stdint.h>

#ifdef __cplusplus
#define NOBLE_RESTRICT
extern "C" {
#else
#define NOBLE_RESTRICT restrict
#endif

/* Exact Lean-proved static stack bounds (bytes, Wave 18 whole-protocol + AVX2/SIMD kernels). */
#define NOBLE_RFC8439_CT_VERIFY_STACK_BOUND_BYTES          16u
#define NOBLE_CHACHA20_STACK_BOUND_BYTES                   72u
#define NOBLE_POLY1305_STACK_BOUND_BYTES                   72u
#define NOBLE_MLKEM1024_NTT_STACK_BOUND_BYTES              8u
#define NOBLE_MLDSA87_NTT_STACK_BOUND_BYTES                8u
#define NOBLE_KECCAK_F1600_STACK_BOUND_BYTES               56u
#define NOBLE_MLKEM1024_FO_STACK_BOUND_BYTES               80u
#define NOBLE_MLDSA87_VERIFY_GATE_STACK_BOUND_BYTES        80u
#define NOBLE_SHA3_SPONGE_ABSORB_PAD_STACK_BOUND_BYTES     8u
#define NOBLE_BLAKE3_COMPRESS_STACK_BOUND_BYTES            8u
#define NOBLE_AEAD_SEAL_STACK_BOUND_BYTES                  264u
#define NOBLE_AEAD_OPEN_STACK_BOUND_BYTES                  264u
#define NOBLE_MLKEM1024_CORE_PIPELINE_STACK_BOUND_BYTES    176u
#define NOBLE_MLDSA87_VERIFY_PIPELINE_STACK_BOUND_BYTES    176u
#define NOBLE_CRYPTO_MAX_STACK_BOUND_BYTES                 264u

/* Whole-protocol composed kernel buffer sizes & ops. */
#define NOBLE_AEAD_CTX_BYTES                               512u
#define NOBLE_MLKEM1024_CORE_PIPELINE_CTX_BYTES            2048u
#define NOBLE_MLKEM1024_CORE_PIPELINE_IO_BYTES             2048u
#define NOBLE_MLKEM1024_CORE_PIPELINE_OP_RUN               1
#define NOBLE_MLDSA87_VERIFY_PIPELINE_CTX_BYTES            4096u
#define NOBLE_MLDSA87_VERIFY_PIPELINE_IO_BYTES             4096u

/* Required caller-allocated buffer sizes (bytes) & operation codes per kernel. */
#define NOBLE_RFC8439_CT_VERIFY_TAGS_BYTES           64u
#define NOBLE_RFC8439_CT_VERIFY_OUT_BYTES            64u

#define NOBLE_CHACHA20_CTX_BYTES                     256u
#define NOBLE_CHACHA20_IO_BYTES                      2048u
#define NOBLE_CHACHA20_OP_BLOCK                      1
#define NOBLE_CHACHA20_OP_XOR                        2

#define NOBLE_POLY1305_CTX_BYTES                     128u
#define NOBLE_POLY1305_IO_BYTES                      1024u
#define NOBLE_POLY1305_OP_MAC                        1
#define NOBLE_POLY1305_OP_VERIFY                     2

#define NOBLE_MLKEM1024_NTT_CTX_BYTES                1024u
#define NOBLE_MLKEM1024_NTT_IO_BYTES                 2048u
#define NOBLE_MLKEM1024_OP_NTT                       1
#define NOBLE_MLKEM1024_OP_INTT                      2
#define NOBLE_MLKEM1024_OP_MULTIPLY_NTTS             3
#define NOBLE_MLKEM1024_OP_MONT_REDUCE               4
#define NOBLE_MLKEM1024_OP_BARRETT_REDUCE            5
#define NOBLE_MLKEM1024_OP_INIT_ZETAS                10
#define NOBLE_MLKEM1024_OP_NTT_CACHED                11
#define NOBLE_MLKEM1024_OP_INTT_CACHED               12
#define NOBLE_MLKEM1024_OP_MULTIPLY_NTTS_CACHED      13

#define NOBLE_MLDSA87_NTT_CTX_BYTES                  2048u
#define NOBLE_MLDSA87_NTT_IO_BYTES                   4096u
#define NOBLE_MLDSA87_OP_NTT                         1
#define NOBLE_MLDSA87_OP_INTT                        2
#define NOBLE_MLDSA87_OP_MULTIPLY_NTT                3
#define NOBLE_MLDSA87_OP_MONT_REDUCE                 4
#define NOBLE_MLDSA87_OP_BARRETT_REDUCE              5
#define NOBLE_MLDSA87_OP_INIT_ZETAS                  10
#define NOBLE_MLDSA87_OP_NTT_CACHED                  11
#define NOBLE_MLDSA87_OP_INTT_CACHED                 12
#define NOBLE_MLDSA87_OP_MULTIPLY_NTT_CACHED         13

#define NOBLE_KECCAK_F1600_CTX_BYTES                 1024u
#define NOBLE_KECCAK_F1600_IO_BYTES                  2048u
#define NOBLE_KECCAK_OP_PERMUTE                      1
#define NOBLE_KECCAK_OP_SHA3_384                     2
#define NOBLE_KECCAK_OP_SHA3_512                     3
#define NOBLE_KECCAK_OP_SHAKE256                     4

#define NOBLE_MLKEM1024_FO_KEYS_BYTES                128u
#define NOBLE_MLKEM1024_FO_OUT_BYTES                 64u

#define NOBLE_MLDSA87_VERIFY_GATE_CTILDE_BYTES       128u
#define NOBLE_MLDSA87_VERIFY_GATE_OUT_BYTES          64u
#define NOBLE_MLDSA87_Z_NORM_BOUND                   524168u
#define NOBLE_MLDSA87_HINT_WEIGHT_MAX                75u

#define NOBLE_SHA3_SPONGE_STATE_BYTES                200u
#define NOBLE_SHA3_SPONGE_BLK_BYTES                  136u
#define NOBLE_SHA3_SPONGE_RATE_BYTES                 136
#define NOBLE_SHA3_SPONGE_MODE_SHA3_256              0
#define NOBLE_SHA3_SPONGE_MODE_SHAKE256              1

#define NOBLE_BLAKE3_COMPRESS_CTX_BYTES              128u
#define NOBLE_BLAKE3_COMPRESS_IO_BYTES               128u
#define NOBLE_BLAKE3_OP_COMPRESS_FULL                1
#define NOBLE_BLAKE3_OP_COMPRESS_CV                  2
#define NOBLE_BLAKE3_FLAG_CHUNK_START                1u
#define NOBLE_BLAKE3_FLAG_CHUNK_END                  2u
#define NOBLE_BLAKE3_FLAG_PARENT                     4u
#define NOBLE_BLAKE3_FLAG_ROOT                       8u

/* Common return status codes. */
#define NOBLE_CRYPTO_OK                              0
#define NOBLE_CRYPTO_ERR_BAD_LEN                    (-1)
#define NOBLE_CRYPTO_ERR_INVALID_ARG                (-22)
#define NOBLE_CRYPTO_ERR_TAG_MISMATCH               (-33)
#define NOBLE_CRYPTO_ERR_UNKNOWN_OP                 (-44)
#define NOBLE_CRYPTO_ERR_DSA_REJECT                 (-55)

/*
 * RFC 8439 constant-time 128-bit Poly1305 tag verification & fail-closed gate.
 *   tags : non-NULL, writable 64 B, disjoint from `out`
 *     [0..16)  computed 128-bit tag
 *     [16..32) expected 128-bit tag
 *   out  : non-NULL, writable 64 B, disjoint from `tags`
 *     [0..16)  plaintext block (preserved on match, zeroed on mismatch)
 *   ISA        : x86_64
 *   Stack bound: NOBLE_RFC8439_CT_VERIFY_STACK_BOUND_BYTES (16 B).
 * Returns 0 on match, -33 on mismatch.
 */
int64_t noble_rfc8439_ct_verify(
    uint8_t * NOBLE_RESTRICT tags,
    uint8_t * NOBLE_RESTRICT out,
    int64_t op,
    int64_t arg);

/*
 * RFC 8439 §2.3.2 ChaCha20 block function & §2.4.2 keystream XOR.
 *   ctx : non-NULL, writable 256 B, disjoint from `io`
 *     [0..32)  256-bit key (8 x u32 LE)
 *     [32..44) 96-bit nonce (3 x u32 LE)
 *     [44..48) u32 LE initial block counter
 *   io  : non-NULL, writable 2048 B, disjoint from `ctx`
 *   op  :
 *     1 (NOBLE_CHACHA20_OP_BLOCK): writes 64-byte keystream block to io[0..64), returns 64.
 *     2 (NOBLE_CHACHA20_OP_XOR)  : XORs io[0..len) -> io[1024..1024+len), len <= 1024,
 *                                  returns len (or -1 on len > 1024).
 *     other                      : returns -44.
 *   ISA        : x86_64+avx2+avx512f+avx512vl
 *   Stack bound: NOBLE_CHACHA20_STACK_BOUND_BYTES (72 B).
 */
int64_t noble_chacha20_block(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t op,
    int64_t len);

/*
 * RFC 8439 §2.5 Poly1305 130-bit MAC & constant-time verify.
 *   ctx : non-NULL, writable 128 B, disjoint from `io`
 *     [0..32)  256-bit one-time key (r[0..16), s[16..32))
 *     [32..48) output tag (op=1) or expected tag (op=2)
 *   io  : non-NULL, writable 1024 B, disjoint from `ctx`
 *     [0..len) message bytes (len <= 1024)
 *   op  :
 *     1 (NOBLE_POLY1305_OP_MAC)   : writes 16-byte tag to ctx[32..48), returns 16.
 *     2 (NOBLE_POLY1305_OP_VERIFY): returns 0 on match, -33 on mismatch.
 *     other                       : returns -44 (-1 if len > 1024).
 *   ISA        : x86_64
 *   Stack bound: NOBLE_POLY1305_STACK_BOUND_BYTES (72 B).
 */
int64_t noble_poly1305_mac(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t op,
    int64_t len);

/*
 * NIST FIPS 203 ML-KEM-1024 NTT / INTT / MultiplyNTTs / Reduction (q = 3329, n = 256).
 *   ctx : non-NULL, writable 1024 B scratch / cached zeta table, disjoint from `io`
 *     [0..256)   pow17[0..128) (128 x u16 LE, populated by op=1/2/3/10)
 *     [256..512) zeta[0..128)  (128 x u16 LE, 17^{BitRev7(k)} mod 3329, read-only for op=11/12/13)
 *   io  : non-NULL, writable 2048 B, disjoint from `ctx`
 *     [0..512)     poly f   (256 x u16 LE in [0, 3329))
 *     [512..1024)  poly g   (256 x u16 LE in [0, 3329), for op=3 / op=13)
 *     [1024..1536) poly out (256 x u16 LE, for op=3 / op=13)
 *   op  :
 *     1  (NOBLE_MLKEM1024_OP_NTT)                 : self-contained forward NTT in-place on io[0..512), returns 0.
 *     2  (NOBLE_MLKEM1024_OP_INTT)                : self-contained inverse NTT in-place on io[0..512), returns 0.
 *     3  (NOBLE_MLKEM1024_OP_MULTIPLY_NTTS)       : self-contained BaseCaseMultiply f x g -> out, returns 0.
 *     4  (NOBLE_MLKEM1024_OP_MONT_REDUCE)         : arg * 2^{-16} mod 3329 (0 <= arg < 3329*65536).
 *     5  (NOBLE_MLKEM1024_OP_BARRETT_REDUCE)      : arg mod 3329 (0 <= arg < 2^28).
 *     10 (NOBLE_MLKEM1024_OP_INIT_ZETAS)          : populate FIPS 203 zeta table in ctx (leaves io untouched), returns 0.
 *     11 (NOBLE_MLKEM1024_OP_NTT_CACHED)          : cached-zeta forward NTT using pre-init ctx (ctx read-only), returns 0.
 *     12 (NOBLE_MLKEM1024_OP_INTT_CACHED)         : cached-zeta inverse NTT using pre-init ctx (ctx read-only), returns 0.
 *     13 (NOBLE_MLKEM1024_OP_MULTIPLY_NTTS_CACHED): cached-zeta BaseCaseMultiply using pre-init ctx (ctx read-only), returns 0.
 *     other                                       : returns -44 with zero memory mutation.
 *   ISA        : x86_64+avx2
 *   Stack bound: NOBLE_MLKEM1024_NTT_STACK_BOUND_BYTES (8 B).
 */
int64_t noble_mlkem1024_ntt(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t op,
    int64_t arg);

/*
 * NIST FIPS 204 ML-DSA-87 NTT / INTT / Pointwise Multiply / Reduction (q = 8380417, n = 256).
 *   ctx : non-NULL, writable 2048 B scratch / cached Montgomery zeta table, disjoint from `io`
 *     [0..1024)    pow_zeta_R[0..256) (256 x u32 LE, populated by op=1/2/10)
 *     [1024..2048) zeta_mont[0..256)  (256 x u32 LE, (1753^{BitRev8(k)}*2^32) mod q, read-only for op=11/12/13)
 *   io  : non-NULL, writable 4096 B, disjoint from `ctx`
 *     [0..1024)    poly f   (256 x u32 LE in [0, 8380417))
 *     [1024..2048) poly g   (256 x u32 LE in [0, 8380417), for op=3 / op=13)
 *     [2048..3072) poly out (256 x u32 LE, for op=3 / op=13)
 *   op  :
 *     1  (NOBLE_MLDSA87_OP_NTT)                : self-contained forward NTT in-place on io[0..1024), returns 0.
 *     2  (NOBLE_MLDSA87_OP_INTT)               : self-contained inverse NTT in-place on io[0..1024), returns 0.
 *     3  (NOBLE_MLDSA87_OP_MULTIPLY_NTT)       : pointwise (f[i]*g[i]) mod q -> out, returns 0.
 *     4  (NOBLE_MLDSA87_OP_MONT_REDUCE)        : arg * 2^{-32} mod 8380417 (0 <= arg < q*2^32).
 *     5  (NOBLE_MLDSA87_OP_BARRETT_REDUCE)     : arg mod 8380417 (0 <= arg < 2^32).
 *     10 (NOBLE_MLDSA87_OP_INIT_ZETAS)         : populate FIPS 204 Montgomery zeta table in ctx (leaves io untouched), returns 0.
 *     11 (NOBLE_MLDSA87_OP_NTT_CACHED)         : cached-zeta forward NTT using pre-init ctx (ctx read-only), returns 0.
 *     12 (NOBLE_MLDSA87_OP_INTT_CACHED)        : cached-zeta inverse NTT using pre-init ctx (ctx read-only), returns 0.
 *     13 (NOBLE_MLDSA87_OP_MULTIPLY_NTT_CACHED): cached-zeta pointwise MultiplyNTT (ctx read-only), returns 0.
 *     other                                    : returns -44 with zero memory mutation.
 *   ISA        : x86_64+avx2
 *   Stack bound: NOBLE_MLDSA87_NTT_STACK_BOUND_BYTES (8 B).
 */
int64_t noble_mldsa87_ntt(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t op,
    int64_t arg);

/*
 * NIST FIPS 202 Keccak-f[1600] 24-round permutation + SHA3-384 / SHA3-512 / SHAKE256.
 *   ctx : non-NULL, writable 1024 B state + scratch, disjoint from `io`
 *     [864..872) u64 LE requested XOF output length for op=4 (0 -> default 32, max 512)
 *   io  : non-NULL, writable 2048 B, disjoint from `ctx`
 *     [0..1024)    input message bytes (or 200-byte raw state for op=1)
 *     [1024..1536) output digest / XOF bytes (or 200-byte permuted state for op=1)
 *   op  :
 *     1 (NOBLE_KECCAK_OP_PERMUTE) : raw Keccak-f[1600] permutation, returns 200.
 *     2 (NOBLE_KECCAK_OP_SHA3_384): SHA3-384 (len <= 1024), returns 48 (or -1).
 *     3 (NOBLE_KECCAK_OP_SHA3_512): SHA3-512 (len <= 1024), returns 64 (or -1).
 *     4 (NOBLE_KECCAK_OP_SHAKE256): SHAKE256 (len <= 1024, out <= 512), returns out_len (or -1).
 *     other                       : returns -44.
 *   ISA        : x86_64+avx2+bmi1
 *   Stack bound: NOBLE_KECCAK_F1600_STACK_BOUND_BYTES (56 B).
 */
int64_t noble_keccak_f1600(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t op,
    int64_t len);

/*
 * NIST FIPS 203 Algorithm 18 ML-KEM-1024 constant-time Fujisaki-Okamoto (FO)
 * implicit-rejection shared-secret selector (EXPLICITLY aliasing-safe: all 8 input
 * u64 words are loaded before any store to `out`, so `out` may overlap `keys`).
 *   keys : non-NULL, writable 128 B
 *     [0..32)  K'    (real 32-byte decapsulated shared secret, 4 x u64 LE)
 *     [32..64) K_bar (implicit-rejection key J(z || c), 4 x u64 LE)
 *   out  : non-NULL, writable 64 B
 *     [0..32)  selected 32-byte shared secret K (4 x u64 LE)
 *   ct_eq: 0 iff re-encrypted ciphertext equals input ciphertext; non-zero on mismatch
 *   ISA        : x86_64
 *   Stack bound: NOBLE_MLKEM1024_FO_STACK_BOUND_BYTES (80 B).
 * Returns 1 when ct_eq == 0 (K' selected), 0 when ct_eq != 0 (K_bar selected).
 */
int64_t noble_mlkem1024_fo_select_verify(
    uint8_t *keys,
    uint8_t *out,
    int64_t ct_eq,
    int64_t arg);

/*
 * NIST FIPS 204 Algorithm 8 ML-DSA-87 constant-time final verification gate.
 *   ctilde : non-NULL, writable 128 B, disjoint from `out`
 *     [0..64)   candidate 64-byte commitment challenge hash c_tilde  (8 x u64 LE)
 *     [64..128) recomputed 64-byte commitment challenge hash c_tilde' (8 x u64 LE)
 *   out    : non-NULL, writable 64 B, disjoint from `ctilde`
 *     [0..8)    branchless acceptance flag (1 on valid signature, 0 on rejection)
 *   z_norm   : unsigned ||z||_inf (valid iff < 524168 = gamma1 - beta)
 *   hint_cnt : unsigned hint weight (valid iff <= 75 = omega)
 *   ISA        : x86_64
 *   Stack bound: NOBLE_MLDSA87_VERIFY_GATE_STACK_BOUND_BYTES (80 B).
 * Returns 0 iff z_norm < 524168 && hint_cnt <= 75 && c_tilde == c_tilde', else -55 fail-closed.
 */
int64_t noble_mldsa87_verify_gate(
    uint8_t * NOBLE_RESTRICT ctilde,
    uint8_t * NOBLE_RESTRICT out,
    int64_t z_norm,
    int64_t hint_cnt);

/*
 * NIST FIPS 202 SHA3-256 / SHAKE256 sponge rate-absorb XOR + domain-separation `pad10*1`.
 *   state   : non-NULL, writable 200 B (25 x u64 LE Keccak-f[1600] lanes), disjoint from `blk`
 *     [0..136)   17 rate lanes (mutated in-place by XORing `blk` and optional `pad10*1`)
 *     [136..200) 8 capacity lanes (strictly invariant; ZERO bytes mutated on every call)
 *   blk     : non-NULL, writable 136 B (17 x u64 LE rate block), disjoint from `state`
 *     For partial tail blocks (`pad_pos < 136`), caller MUST zero-pad `blk[pad_pos..136)`.
 *   mode    :
 *     0 (NOBLE_SHA3_SPONGE_MODE_SHA3_256): domain byte 0x06 (merges to 0x86 at pad_pos=135)
 *     1 (NOBLE_SHA3_SPONGE_MODE_SHAKE256): domain byte 0x1F (merges to 0x9F at pad_pos=135)
 *     other                              : fails closed returning -22 with ZERO memory mutation
 *   pad_pos : unsigned byte index in [0, 136]:
 *     0..135 : XORs 17 rate lanes, then XORs domain byte at state[pad_pos] and 0x80 at state[135]
 *     136    : full rate-block absorb XOR only (skips `pad10*1`)
 *     > 136 (unsigned, including < 0): fails closed returning -22 with ZERO memory mutation
 *   ISA        : x86_64+avx2
 *   Alignment  : 1-byte minimum (8-byte recommended); SysV call-site `rsp % 16 == 0`.
 *   Stack bound: NOBLE_SHA3_SPONGE_ABSORB_PAD_STACK_BOUND_BYTES (8 B).
 * Returns 136 (NOBLE_SHA3_SPONGE_RATE_BYTES) on success, or -22 (NOBLE_CRYPTO_ERR_INVALID_ARG)
 * fail-closed with zero memory mutation.
 */
int64_t noble_sha3_sponge_absorb_pad(
    uint8_t * NOBLE_RESTRICT state,
    uint8_t * NOBLE_RESTRICT blk,
    int64_t mode,
    int64_t pad_pos);

/*
 * Whole-Protocol RFC 8439 §2.8 AEAD ChaCha20-Poly1305 Seal (arbitrary-length streaming;
 * ZERO 1024-byte cap; pre-wrap guard rejects aad_len >= 2^61 or pt_len >= 2^61 with -1).
 *   ctx : non-NULL, writable 512 B, disjoint from `io`
 *     [0..32)   256-bit key
 *     [32..44)  96-bit nonce
 *     [48..64)  output 128-bit Poly1305 authentication tag
 *     [64..512) internal scratch (ChaCha20 block-0 OTK & keystream block)
 *   io  : non-NULL, writable `aad_len + pt_len` bytes, disjoint from `ctx`
 *     [0..aad_len)                 associated data (AAD, read-only)
 *     [aad_len..aad_len + pt_len)  plaintext in -> ciphertext out (in-place)
 *   ISA        : x86_64+avx2+avx512f+avx512vl
 *   Stack bound: NOBLE_AEAD_SEAL_STACK_BOUND_BYTES (264 B, inclusive of noble_chacha20_block).
 * Returns `pt_len` on success, or -1 (NOBLE_CRYPTO_ERR_BAD_LEN) on out-of-range length.
 */
int64_t noble_aead_chacha20_poly1305_seal(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t aad_len,
    int64_t pt_len);

/*
 * Whole-Protocol RFC 8439 §2.8 AEAD ChaCha20-Poly1305 Open (arbitrary-length streaming;
 * verify-then-decrypt + full-length zero-wipe of `io[aad_len..aad_len+ct_len)` on tamper).
 *   ctx : non-NULL, writable 512 B, disjoint from `io`
 *     [0..32)   256-bit key
 *     [32..44)  96-bit nonce
 *     [48..64)  expected 128-bit Poly1305 authentication tag
 *     [64..512) internal scratch
 *   io  : non-NULL, writable `aad_len + ct_len` bytes, disjoint from `ctx`
 *     [0..aad_len)                 associated data (AAD, read-only)
 *     [aad_len..aad_len + ct_len)  ciphertext in -> plaintext out (or all-zero on tamper!)
 *   ISA        : x86_64+avx2+avx512f+avx512vl
 *   Stack bound: NOBLE_AEAD_OPEN_STACK_BOUND_BYTES (264 B, inclusive of callees).
 * Returns `ct_len` on match, -33 (NOBLE_CRYPTO_ERR_TAG_MISMATCH) on tamper (with zero-wipe),
 * or -1 (NOBLE_CRYPTO_ERR_BAD_LEN) on out-of-range length.
 */
int64_t noble_aead_chacha20_poly1305_open(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t aad_len,
    int64_t ct_len);

/*
 * Whole-Protocol NIST FIPS 203 ML-KEM-1024 Core Pipeline (hash-linked composition of
 * 4x noble_mlkem1024_ntt + branchless mod-3329 poly add + CT 256-coeff compare +
 * noble_mlkem1024_fo_select_verify).
 *   ctx : non-NULL, writable 2048 B, disjoint from `io`
 *     [0..1024)    NTT scratch / cached zeta table
 *     [1024..1056) K'    (32 B real shared secret)
 *     [1056..1088) K_bar (32 B implicit-rejection key)
 *     [1152..1216) out K (selected 32 B shared secret at [1152..1184))
 *     [1280..1792) poly e (256 x u16 LE in [0, 3329))
 *   io  : non-NULL, writable 2048 B, disjoint from `ctx`
 *     [0..512)     poly f (256 x u16 LE in [0, 3329), mutated to NTT(f))
 *     [512..1024)  poly g (256 x u16 LE in [0, 3329), mutated to NTT(g))
 *     [1024..1536) output poly = (INTT(NTT(f) * NTT(g)) + e) mod 3329
 *     [1536..2048) expected poly h (256 x u16 LE for CT comparison)
 *   op    : 1 (NOBLE_MLKEM1024_CORE_PIPELINE_OP_RUN); any other value returns -44 (zero mutation)
 *   ct_eq : caller mismatch accumulator (0 if prior checks passed; ORed with poly CT diff)
 *   ISA        : x86_64+avx2
 *   Stack bound: NOBLE_MLKEM1024_CORE_PIPELINE_STACK_BOUND_BYTES (176 B, inclusive).
 * Returns 1 (K' selected) iff out == h && ct_eq == 0, 0 (K_bar selected) on mismatch, -44 on bad op.
 */
int64_t noble_mlkem1024_core_pipeline(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t op,
    int64_t ct_eq);

/*
 * Whole-Protocol NIST FIPS 204 ML-DSA-87 Alg. 8 Verification Pipeline (hash-linked
 * composition of 4x noble_mldsa87_ntt + branchless mod-8380417 poly sub +
 * noble_mldsa87_verify_gate).
 *   ctx : non-NULL, writable 4096 B, disjoint from `io`
 *     [0..2048)    NTT scratch / cached Montgomery zeta table
 *     [2048..2112) candidate c_tilde  (64 B)
 *     [2112..2176) recomputed c_tilde' (64 B)
 *     [2176..2240) gate output (u64 LE at [2176..2184): 1 on accept, 0 on reject)
 *     [2240..3264) poly t1_2d (256 x u32 LE in [0, 8380417))
 *   io  : non-NULL, writable 4096 B, disjoint from `ctx`
 *     [0..1024)    poly a (256 x u32 LE in [0, 8380417), mutated to NTT(a))
 *     [1024..2048) poly z (256 x u32 LE in [0, 8380417), mutated to NTT(z))
 *     [2048..3072) output poly w = (INTT(NTT(a) * NTT(z)) - t1_2d) mod 8380417
 *   z_norm   : unsigned ||z||_inf (valid iff < 524168)
 *   hint_cnt : unsigned hint weight (valid iff <= 75)
 *   ISA        : x86_64+avx2
 *   Stack bound: NOBLE_MLDSA87_VERIFY_PIPELINE_STACK_BOUND_BYTES (176 B, inclusive).
 * Returns 0 iff z_norm < 524168 && hint_cnt <= 75 && c_tilde == c_tilde', else -55.
 */
int64_t noble_mldsa87_verify_pipeline(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t z_norm,
    int64_t hint_cnt);

/*
 * Official BLAKE3 7-Round Cryptographic Compression Function (BLAKE3 Spec §2.1 & §2.2).
 * Certified down to exact 427-byte x86-64+AVX2+AVX-512VL machine code in
 * `verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean` (`blake3CompressFastChunks`).
 *   ctx : non-NULL, writable 128 B (read-only by kernel), disjoint from `io`
 *     [0..32)    cv[0..7]   (8 x u32 LE chaining value; IV for first chunk block)
 *     [32..40)   counter    (u64 LE block counter: t0 at [32..36), t1 at [36..40))
 *     [40..44)   block_len  (u32 LE input byte count in [0, 64])
 *     [44..48)   flags      (u32 LE domain separation flags: CHUNK_START|CHUNK_END|PARENT|ROOT)
 *     [48..128)  reserved   (untouched)
 *   io  : non-NULL, writable 128 B, disjoint from `ctx`
 *     [0..64)    block[0..15] (16 x u32 LE input block words, read-only)
 *     [64..128)  out[0..15]   (16 x u32 LE output words: op=1 writes [64..128), op=2 writes [64..96))
 *   op  :
 *     1 (NOBLE_BLAKE3_OP_COMPRESS_FULL): writes 64 B full output out[0..15] to io[64..128), returns 64.
 *     2 (NOBLE_BLAKE3_OP_COMPRESS_CV)  : writes 32 B chaining value out[0..7] to io[64..96), returns 32
 *                                        (leaves io[96..128) untouched).
 *     other                            : fails closed returning -44 (NOBLE_CRYPTO_ERR_UNKNOWN_OP) with
 *                                        ZERO memory mutation.
 *   len : reserved (ignored; pass 0).
 *   ISA        : x86_64+avx2+avx512f+avx512vl
 *   Stack bound: NOBLE_BLAKE3_COMPRESS_STACK_BOUND_BYTES (8 B).
 */
int64_t noble_blake3_compress(
    uint8_t * NOBLE_RESTRICT ctx,
    uint8_t * NOBLE_RESTRICT io,
    int64_t op,
    int64_t len);

#ifdef __cplusplus
}
#endif

#undef NOBLE_RESTRICT

#endif /* NOBLE_CRYPTO_H */
