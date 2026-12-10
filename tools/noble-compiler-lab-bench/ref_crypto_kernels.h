#ifndef NOBLE_COMPILER_LAB_BENCH_REF_CRYPTO_KERNELS_H
#define NOBLE_COMPILER_LAB_BENCH_REF_CRYPTO_KERNELS_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Exact 4-argument System V AMD64 ABI matching libnoble_crypto.so (include/noble_crypto.h). */
int64_t ref_rfc8439_ct_verify(uint8_t *restrict tags, uint8_t *restrict out, int64_t op, int64_t arg);
int64_t ref_chacha20_block(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t len);
int64_t ref_poly1305_mac(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t len);
int64_t ref_mlkem1024_ntt(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t arg);
int64_t ref_mldsa87_ntt(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t arg);
int64_t ref_keccak_f1600(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t len);
int64_t ref_sha3_sponge_absorb_pad(uint8_t *restrict state, uint8_t *restrict blk, int64_t mode, int64_t pad_pos);

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_COMPILER_LAB_BENCH_REF_CRYPTO_KERNELS_H */
