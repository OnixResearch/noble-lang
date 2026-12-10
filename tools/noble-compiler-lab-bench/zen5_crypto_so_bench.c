/*
 * zen5_crypto_so_bench.c — Repeatable Live AMD Zen 5 Shared-Library Benchmark
 * Harness comparing verbatim Lean-proved `libnoble_crypto.so` kernels against
 * apples-to-apples C99 baselines compiled with `clang -O2` and
 * `clang -O3 -march=native`.
 *
 * Methodology:
 *   - Pins to a single physical Zen 5 core via sched_setaffinity.
 *   - Verifies bit-for-bit output equivalence across 8 deterministic vectors
 *     BEFORE timing every kernel (fails closed on any 1-byte mismatch).
 *   - Uses explicit warm-cache warmup batches followed by interleaved
 *     round-robin timed batches (CLOCK_MONOTONIC_RAW) across all 3 .so targets
 *     to eliminate CPU boost / thermal drift bias.
 *   - Retains every raw per-sample ns/op measurement (>= 30 samples/kernel)
 *     in structured JSON output.
 */

#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include "../noble-crypto-so/include/noble_crypto.h"

typedef int64_t (*kernel_fn_t)(uint8_t *, uint8_t *, int64_t, int64_t);

/* Deterministic SplitMix64 PRNG for reproducible test vectors */
static uint64_t g_rng = 0x55317950ED012026ULL;

static uint64_t rng_next(void) {
    g_rng += 0x9E3779B97F4A7C15ULL;
    uint64_t z = g_rng;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static void rng_fill(uint8_t *dst, size_t n) {
    size_t i = 0;
    while (i + 8u <= n) {
        uint64_t v = rng_next();
        memcpy(dst + i, &v, 8);
        i += 8u;
    }
    if (i < n) {
        uint64_t v = rng_next();
        memcpy(dst + i, &v, n - i);
    }
}

static inline uint64_t now_monotonic_raw_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) {
        perror("clock_gettime(CLOCK_MONOTONIC_RAW)");
        exit(2);
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static double percentile_sorted(const double *sorted, size_t n, double p) {
    if (n == 0u) return 0.0;
    if (n == 1u) return sorted[0];
    double pos = p * (double)(n - 1u);
    size_t lo = (size_t)pos;
    size_t hi = (lo + 1u < n) ? (lo + 1u) : (n - 1u);
    double frac = pos - (double)lo;
    return sorted[lo] * (1.0 - frac) + sorted[hi] * frac;
}

typedef struct {
    double min_ns;
    double median_ns;
    double p95_ns;
    double p99_ns;
    double max_ns;
    double mean_ns;
    double throughput_mops;
    double throughput_mib_per_s;
    double *raw_ns_per_op;
    uint64_t *raw_batch_ns;
    size_t sample_count;
} Stats;

static void compute_stats(
    Stats *out,
    const double *samples,
    const uint64_t *batch_ns,
    size_t n,
    size_t payload_bytes
) {
    double *sorted = (double *)malloc(n * sizeof(double));
    double *raw_copy = (double *)malloc(n * sizeof(double));
    uint64_t *batch_copy = (uint64_t *)malloc(n * sizeof(uint64_t));
    if (!sorted || !raw_copy || !batch_copy) {
        fprintf(stderr, "OOM in compute_stats\n");
        exit(2);
    }
    double sum = 0.0;
    for (size_t i = 0; i < n; i++) {
        sorted[i] = samples[i];
        raw_copy[i] = samples[i];
        batch_copy[i] = batch_ns[i];
        sum += samples[i];
    }
    qsort(sorted, n, sizeof(double), cmp_double);

    out->min_ns = sorted[0];
    out->median_ns = percentile_sorted(sorted, n, 0.50);
    out->p95_ns = percentile_sorted(sorted, n, 0.95);
    out->p99_ns = percentile_sorted(sorted, n, 0.99);
    out->max_ns = sorted[n - 1u];
    out->mean_ns = sum / (double)n;
    out->throughput_mops = (out->median_ns > 0.0) ? (1000.0 / out->median_ns) : 0.0;
    out->throughput_mib_per_s = (out->median_ns > 0.0)
        ? (((double)payload_bytes / (1024.0 * 1024.0)) / (out->median_ns * 1e-9))
        : 0.0;
    out->raw_ns_per_op = raw_copy;
    out->raw_batch_ns = batch_copy;
    out->sample_count = n;
    free(sorted);
}

static void free_stats(Stats *s) {
    free(s->raw_ns_per_op);
    free(s->raw_batch_ns);
    s->raw_ns_per_op = NULL;
    s->raw_batch_ns = NULL;
}

static kernel_fn_t must_dlsym(void *handle, const char *sym) {
    dlerror();
    void *p = dlsym(handle, sym);
    const char *err = dlerror();
    if (err != NULL || p == NULL) {
        fprintf(stderr, "dlsym(%s) failed: %s\n", sym, err ? err : "NULL");
        exit(2);
    }
    return (kernel_fn_t)p;
}

typedef enum {
    KID_CHACHA20 = 0,
    KID_POLY1305 = 1,
    KID_KECCAK = 2,
    KID_MLKEM1024_NTT = 3,
    KID_MLKEM1024_NTT_CACHED = 4,
    KID_MLDSA87_NTT = 5,
    KID_MLDSA87_NTT_CACHED = 6,
    KID_SHA3_ABSORB_PAD = 7,
    KID_RFC8439_CT_VERIFY = 8,
    KID_COUNT = 9
} KernelId;

typedef struct {
    KernelId id;
    const char *noble_symbol;
    const char *elf_symbol;
    const char *ref_symbol;
    const char *workload_desc;
    const char *baseline_notes;
    size_t buf0_bytes;
    size_t buf1_bytes;
    size_t payload_bytes;
    int64_t init_op;
    int64_t noble_op;
    int64_t ref_op;
    int64_t arg;
    uint32_t iters_per_sample;
    uint32_t stack_bound_bytes;
} KernelSpec;

static const KernelSpec KERNELS[KID_COUNT] = {
    {
        KID_CHACHA20,
        "noble_chacha20_block",
        "noble_chacha20_block",
        "ref_chacha20_block",
        "RFC 8439 ChaCha20 64-byte keystream block (op=1)",
        "Apples-to-apples C99 ChaCha20 20-round block via identical SysV 4-arg ABI vs Noble 128-bit SIMD ChaCha20",
        NOBLE_CHACHA20_CTX_BYTES,
        NOBLE_CHACHA20_IO_BYTES,
        64u,
        0,
        NOBLE_CHACHA20_OP_BLOCK,
        NOBLE_CHACHA20_OP_BLOCK,
        0,
        5000u,
        NOBLE_CHACHA20_STACK_BOUND_BYTES
    },
    {
        KID_POLY1305,
        "noble_poly1305_mac",
        "noble_poly1305_mac",
        "ref_poly1305_mac",
        "RFC 8439 Poly1305 130-bit MAC over 1024-byte message (op=1)",
        "Apples-to-apples C99 5x26-bit limb Poly1305 MAC over 1024B message vs Noble RegAlloc Poly1305",
        NOBLE_POLY1305_CTX_BYTES,
        NOBLE_POLY1305_IO_BYTES,
        1024u,
        0,
        NOBLE_POLY1305_OP_MAC,
        NOBLE_POLY1305_OP_MAC,
        1024,
        2000u,
        NOBLE_POLY1305_STACK_BOUND_BYTES
    },
    {
        KID_KECCAK,
        "noble_keccak_f1600",
        "noble_keccak_f1600",
        "ref_keccak_f1600",
        "NIST FIPS 202 Keccak-f[1600] 24-round permutation (200 B state, op=1)",
        "Apples-to-apples C99 24-round Keccak-f[1600] state permutation vs Noble fused rol+BMI1-andn Keccak",
        NOBLE_KECCAK_F1600_CTX_BYTES,
        NOBLE_KECCAK_F1600_IO_BYTES,
        200u,
        0,
        NOBLE_KECCAK_OP_PERMUTE,
        NOBLE_KECCAK_OP_PERMUTE,
        200,
        2000u,
        NOBLE_KECCAK_F1600_STACK_BOUND_BYTES
    },
    {
        KID_MLKEM1024_NTT,
        "noble_mlkem1024_ntt",
        "noble_mlkem1024_ntt",
        "ref_mlkem1024_ntt",
        "NIST FIPS 203 ML-KEM-1024 self-contained forward NTT (256 x u16 mod 3329, op=1)",
        "Honest real-world C99 FIPS 203 Alg 9 uses static const zeta table; self-contained op=1 rebuilds zeta table in ctx per call (see noble_mlkem1024_ntt_cached for cached-zeta op=11 parity)",
        NOBLE_MLKEM1024_NTT_CTX_BYTES,
        NOBLE_MLKEM1024_NTT_IO_BYTES,
        512u,
        0,
        NOBLE_MLKEM1024_OP_NTT,
        NOBLE_MLKEM1024_OP_NTT,
        0,
        1000u,
        NOBLE_MLKEM1024_NTT_STACK_BOUND_BYTES
    },
    {
        KID_MLKEM1024_NTT_CACHED,
        "noble_mlkem1024_ntt_cached",
        "noble_mlkem1024_ntt",
        "ref_mlkem1024_ntt",
        "NIST FIPS 203 ML-KEM-1024 cached-zeta forward NTT (op=10 once + op=11 timed)",
        "True apples-to-apples cached-zeta FIPS 203 Alg 9: Noble calls op=10 once to populate ctx zeta table, then times op=11 (ctx read-only) vs C99 static const MLKEM_ZETAS",
        NOBLE_MLKEM1024_NTT_CTX_BYTES,
        NOBLE_MLKEM1024_NTT_IO_BYTES,
        512u,
        NOBLE_MLKEM1024_OP_INIT_ZETAS,
        NOBLE_MLKEM1024_OP_NTT_CACHED,
        NOBLE_MLKEM1024_OP_NTT,
        0,
        1000u,
        NOBLE_MLKEM1024_NTT_STACK_BOUND_BYTES
    },
    {
        KID_MLDSA87_NTT,
        "noble_mldsa87_ntt",
        "noble_mldsa87_ntt",
        "ref_mldsa87_ntt",
        "NIST FIPS 204 ML-DSA-87 self-contained forward NTT (256 x u32 mod 8380417, op=1)",
        "Honest real-world C99 FIPS 204 Alg 41 uses precomputed Montgomery zeta table; self-contained op=1 rebuilds zeta table in ctx per call (see noble_mldsa87_ntt_cached for cached-zeta op=11 parity)",
        NOBLE_MLDSA87_NTT_CTX_BYTES,
        NOBLE_MLDSA87_NTT_IO_BYTES,
        1024u,
        0,
        NOBLE_MLDSA87_OP_NTT,
        NOBLE_MLDSA87_OP_NTT,
        0,
        1000u,
        NOBLE_MLDSA87_NTT_STACK_BOUND_BYTES
    },
    {
        KID_MLDSA87_NTT_CACHED,
        "noble_mldsa87_ntt_cached",
        "noble_mldsa87_ntt",
        "ref_mldsa87_ntt",
        "NIST FIPS 204 ML-DSA-87 cached-zeta forward NTT (op=10 once + op=11 timed)",
        "True apples-to-apples cached-zeta FIPS 204 Alg 41: Noble calls op=10 once to populate ctx Montgomery zeta table, then times op=11 (ctx read-only) vs C99 precomputed g_mldsa_zetas_mont",
        NOBLE_MLDSA87_NTT_CTX_BYTES,
        NOBLE_MLDSA87_NTT_IO_BYTES,
        1024u,
        NOBLE_MLDSA87_OP_INIT_ZETAS,
        NOBLE_MLDSA87_OP_NTT_CACHED,
        NOBLE_MLDSA87_OP_NTT,
        0,
        1000u,
        NOBLE_MLDSA87_NTT_STACK_BOUND_BYTES
    },
    {
        KID_SHA3_ABSORB_PAD,
        "noble_sha3_sponge_absorb_pad",
        "noble_sha3_sponge_absorb_pad",
        "ref_sha3_sponge_absorb_pad",
        "NIST FIPS 202 SHA3-256 sponge 136-byte rate absorb XOR + pad10*1 (mode=0, pad_pos=100)",
        "Apples-to-apples C99 17-lane u64 XOR + domain pad10*1 with capacity preservation vs Noble AVX2 absorb/pad",
        NOBLE_SHA3_SPONGE_STATE_BYTES,
        NOBLE_SHA3_SPONGE_BLK_BYTES,
        136u,
        0,
        NOBLE_SHA3_SPONGE_MODE_SHA3_256,
        NOBLE_SHA3_SPONGE_MODE_SHA3_256,
        100,
        50000u,
        NOBLE_SHA3_SPONGE_ABSORB_PAD_STACK_BOUND_BYTES
    },
    {
        KID_RFC8439_CT_VERIFY,
        "noble_rfc8439_ct_verify",
        "noble_rfc8439_ct_verify",
        "ref_rfc8439_ct_verify",
        "RFC 8439 constant-time 128-bit tag verify & conditional plaintext wipe (16 B tag)",
        "Apples-to-apples C99 branchless 128-bit tag verify & wipe vs Noble RegAlloc ct_verify",
        NOBLE_RFC8439_CT_VERIFY_TAGS_BYTES,
        NOBLE_RFC8439_CT_VERIFY_OUT_BYTES,
        16u,
        0,
        0,
        0,
        0,
        50000u,
        NOBLE_RFC8439_CT_VERIFY_STACK_BOUND_BYTES
    }
};

static void init_kernel_inputs(
    const KernelSpec *k,
    uint8_t *b0,
    uint8_t *b1,
    uint32_t vector_idx,
    int64_t *out_noble_op,
    int64_t *out_ref_op,
    int64_t *out_arg
) {
    memset(b0, 0, k->buf0_bytes);
    memset(b1, 0, k->buf1_bytes);
    *out_noble_op = k->noble_op;
    *out_ref_op = k->ref_op;
    *out_arg = k->arg;

    switch (k->id) {
        case KID_CHACHA20:
            rng_fill(b0, 48u);
            break;
        case KID_POLY1305:
            rng_fill(b0, 32u);
            rng_fill(b1, 1024u);
            break;
        case KID_KECCAK:
            rng_fill(b1, 200u);
            break;
        case KID_MLKEM1024_NTT:
        case KID_MLKEM1024_NTT_CACHED:
            for (size_t i = 0; i < 256u; i++) {
                uint16_t v = (uint16_t)(rng_next() % 3329ULL);
                memcpy(b1 + i * 2u, &v, 2);
            }
            break;
        case KID_MLDSA87_NTT:
        case KID_MLDSA87_NTT_CACHED:
            for (size_t i = 0; i < 256u; i++) {
                uint32_t v = (uint32_t)(rng_next() % 8380417ULL);
                memcpy(b1 + i * 4u, &v, 4);
            }
            break;
        case KID_SHA3_ABSORB_PAD:
            rng_fill(b0, NOBLE_SHA3_SPONGE_STATE_BYTES);
            rng_fill(b1, NOBLE_SHA3_SPONGE_BLK_BYTES);
            if (vector_idx == 1u) {
                *out_noble_op = NOBLE_SHA3_SPONGE_MODE_SHAKE256;
                *out_ref_op = NOBLE_SHA3_SPONGE_MODE_SHAKE256;
                *out_arg = 135;
            } else if (vector_idx == 2u) {
                *out_noble_op = NOBLE_SHA3_SPONGE_MODE_SHA3_256;
                *out_ref_op = NOBLE_SHA3_SPONGE_MODE_SHA3_256;
                *out_arg = 136;
            } else if (vector_idx == 3u) {
                *out_noble_op = NOBLE_SHA3_SPONGE_MODE_SHA3_256;
                *out_ref_op = NOBLE_SHA3_SPONGE_MODE_SHA3_256;
                *out_arg = 0;
            }
            break;
        case KID_RFC8439_CT_VERIFY:
            rng_fill(b0, 16u);
            memcpy(b0 + 16u, b0, 16u);
            rng_fill(b1, 64u);
            if ((vector_idx & 1u) != 0u) {
                /* Tamper 1 bit on odd equivalence vectors to verify fail-closed wipe parity */
                b0[16u + (vector_idx % 16u)] ^= (uint8_t)(1u << (vector_idx % 8u));
            }
            break;
        case KID_COUNT:
            break;
    }
}

static int compare_kernel_outputs(
    const KernelSpec *k,
    int64_t rc_a, const uint8_t *a0, const uint8_t *a1,
    int64_t rc_b, const uint8_t *b0, const uint8_t *b1
) {
    if (rc_a != rc_b) {
        return 0;
    }
    switch (k->id) {
        case KID_CHACHA20:
            return memcmp(a1, b1, 64u) == 0;
        case KID_POLY1305:
            return memcmp(a0 + 32u, b0 + 32u, 16u) == 0;
        case KID_KECCAK:
            return memcmp(a1 + 1024u, b1 + 1024u, 200u) == 0;
        case KID_MLKEM1024_NTT:
        case KID_MLKEM1024_NTT_CACHED:
            return memcmp(a1, b1, 512u) == 0;
        case KID_MLDSA87_NTT:
        case KID_MLDSA87_NTT_CACHED:
            return memcmp(a1, b1, 1024u) == 0;
        case KID_SHA3_ABSORB_PAD:
            return memcmp(a0, b0, NOBLE_SHA3_SPONGE_STATE_BYTES) == 0 &&
                   memcmp(a1, b1, NOBLE_SHA3_SPONGE_BLK_BYTES) == 0;
        case KID_RFC8439_CT_VERIFY:
            return memcmp(a1, b1, NOBLE_RFC8439_CT_VERIFY_OUT_BYTES) == 0;
        case KID_COUNT:
            return 0;
    }
    return 0;
}

static uint64_t run_batch(
    kernel_fn_t fn,
    uint8_t *b0,
    uint8_t *b1,
    int64_t op,
    int64_t arg,
    uint32_t iters,
    uint64_t *sink
) {
    uint64_t acc = *sink;
    uint64_t t0 = now_monotonic_raw_ns();
    for (uint32_t i = 0; i < iters; i++) {
        int64_t rc = fn(b0, b1, op, arg);
        acc ^= (uint64_t)rc;
        __asm__ volatile("" : "+r"(b0), "+r"(b1), "+r"(acc) :: "memory");
    }
    uint64_t t1 = now_monotonic_raw_ns();
    *sink = acc;
    return t1 - t0;
}

static void print_stats_json(const Stats *s, const char *indent) {
    printf(
        "%s\"sample_count\": %zu,\n"
        "%s\"min_ns\": %.3f,\n"
        "%s\"median_ns\": %.3f,\n"
        "%s\"p95_ns\": %.3f,\n"
        "%s\"p99_ns\": %.3f,\n"
        "%s\"max_ns\": %.3f,\n"
        "%s\"mean_ns\": %.3f,\n"
        "%s\"throughput_mops\": %.6f,\n"
        "%s\"throughput_mib_per_s\": %.3f,\n"
        "%s\"raw_samples_ns_per_op\": [",
        indent, s->sample_count,
        indent, s->min_ns,
        indent, s->median_ns,
        indent, s->p95_ns,
        indent, s->p99_ns,
        indent, s->max_ns,
        indent, s->mean_ns,
        indent, s->throughput_mops,
        indent, s->throughput_mib_per_s,
        indent
    );
    for (size_t i = 0; i < s->sample_count; i++) {
        if (i > 0u) printf(", ");
        printf("%.3f", s->raw_ns_per_op[i]);
    }
    printf("],\n%s\"raw_batch_ns\": [", indent);
    for (size_t i = 0; i < s->sample_count; i++) {
        if (i > 0u) printf(", ");
        printf("%" PRIu64, s->raw_batch_ns[i]);
    }
    printf("]");
}

int main(int argc, char **argv) {
    const char *noble_so = NULL;
    const char *o2_so = NULL;
    const char *o3_so = NULL;
    uint32_t samples = 40u;
    uint32_t warmups = 5u;
    int pin_cpu = 2;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--noble-so") == 0 && i + 1 < argc) {
            noble_so = argv[++i];
        } else if (strcmp(argv[i], "--clang-o2-so") == 0 && i + 1 < argc) {
            o2_so = argv[++i];
        } else if (strcmp(argv[i], "--clang-o3-native-so") == 0 && i + 1 < argc) {
            o3_so = argv[++i];
        } else if (strcmp(argv[i], "--samples") == 0 && i + 1 < argc) {
            samples = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--warmups") == 0 && i + 1 < argc) {
            warmups = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--cpu") == 0 && i + 1 < argc) {
            pin_cpu = atoi(argv[++i]);
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 2;
        }
    }
    if (!noble_so || !o2_so || !o3_so) {
        fprintf(stderr, "Usage: %s --noble-so <so> --clang-o2-so <so> --clang-o3-native-so <so> [--samples N] [--warmups W] [--cpu C]\n", argv[0]);
        return 2;
    }
    if (samples < 30u) {
        fprintf(stderr, "--samples must be >= 30 (got %u)\n", samples);
        return 2;
    }
    if (warmups < 1u) {
        fprintf(stderr, "--warmups must be >= 1 (got %u)\n", warmups);
        return 2;
    }

    int pinned_ok = 0;
    long nprocs = sysconf(_SC_NPROCESSORS_ONLN);
    if (nprocs > 0 && pin_cpu >= 0 && pin_cpu < (int)nprocs) {
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(pin_cpu, &set);
        if (sched_setaffinity(0, sizeof(set), &set) == 0) {
            pinned_ok = 1;
        }
    }
    if (!pinned_ok) {
        fprintf(stderr, "sched_setaffinity(cpu=%d) failed: %s\n", pin_cpu, strerror(errno));
        return 2;
    }

    void *h_noble = dlopen(noble_so, RTLD_NOW | RTLD_LOCAL);
    if (!h_noble) {
        fprintf(stderr, "dlopen(%s) failed: %s\n", noble_so, dlerror());
        return 2;
    }
    void *h_o2 = dlopen(o2_so, RTLD_NOW | RTLD_LOCAL);
    if (!h_o2) {
        fprintf(stderr, "dlopen(%s) failed: %s\n", o2_so, dlerror());
        return 2;
    }
    void *h_o3 = dlopen(o3_so, RTLD_NOW | RTLD_LOCAL);
    if (!h_o3) {
        fprintf(stderr, "dlopen(%s) failed: %s\n", o3_so, dlerror());
        return 2;
    }

    uint64_t total_equiv_vectors = 0u;
    uint64_t total_equiv_mismatches = 0u;
    uint64_t sink = 0u;

    Stats noble_stats[KID_COUNT];
    Stats o2_stats[KID_COUNT];
    Stats o3_stats[KID_COUNT];
    uint64_t kernel_equiv_checks[KID_COUNT];
    uint64_t kernel_equiv_mismatches[KID_COUNT];

    uint8_t *n0 = (uint8_t *)aligned_alloc(64u, 4096u);
    uint8_t *n1 = (uint8_t *)aligned_alloc(64u, 4096u);
    uint8_t *c0 = (uint8_t *)aligned_alloc(64u, 4096u);
    uint8_t *c1 = (uint8_t *)aligned_alloc(64u, 4096u);
    uint8_t *v0 = (uint8_t *)aligned_alloc(64u, 4096u);
    uint8_t *v1 = (uint8_t *)aligned_alloc(64u, 4096u);
    if (!n0 || !n1 || !c0 || !c1 || !v0 || !v1) {
        fprintf(stderr, "aligned_alloc failed\n");
        return 2;
    }

    double *buf_ns_n = (double *)malloc(samples * sizeof(double));
    double *buf_ns_o2 = (double *)malloc(samples * sizeof(double));
    double *buf_ns_o3 = (double *)malloc(samples * sizeof(double));
    uint64_t *buf_bt_n = (uint64_t *)malloc(samples * sizeof(uint64_t));
    uint64_t *buf_bt_o2 = (uint64_t *)malloc(samples * sizeof(uint64_t));
    uint64_t *buf_bt_o3 = (uint64_t *)malloc(samples * sizeof(uint64_t));
    if (!buf_ns_n || !buf_ns_o2 || !buf_ns_o3 || !buf_bt_n || !buf_bt_o2 || !buf_bt_o3) {
        fprintf(stderr, "malloc failed\n");
        return 2;
    }

    for (size_t ki = 0; ki < (size_t)KID_COUNT; ki++) {
        const KernelSpec *k = &KERNELS[ki];
        kernel_fn_t fn_noble = must_dlsym(h_noble, k->elf_symbol);
        kernel_fn_t fn_o2    = must_dlsym(h_o2, k->ref_symbol);
        kernel_fn_t fn_o3    = must_dlsym(h_o3, k->ref_symbol);

        /* Step 1: Bit-for-bit output equivalence verification across 8 vectors BEFORE timing */
        uint64_t k_checks = 0u;
        uint64_t k_mismatches = 0u;
        for (uint32_t vec = 0; vec < 8u; vec++) {
            int64_t op_noble = 0, op_ref = 0, arg = 0;
            init_kernel_inputs(k, n0, n1, vec, &op_noble, &op_ref, &arg);
            memcpy(c0, n0, k->buf0_bytes);
            memcpy(c1, n1, k->buf1_bytes);
            memcpy(v0, n0, k->buf0_bytes);
            memcpy(v1, n1, k->buf1_bytes);

            if (k->init_op != 0) {
                int64_t rc_init = fn_noble(n0, n1, k->init_op, 0);
                if (rc_init != 0) {
                    fprintf(stderr, "FAIL-CLOSED: init_op %" PRId64 " failed on %s: rc=%" PRId64 "\n",
                            k->init_op, k->noble_symbol, rc_init);
                    return 1;
                }
            }

            int64_t rc_n  = fn_noble(n0, n1, op_noble, arg);
            int64_t rc_o2 = fn_o2(c0, c1, op_ref, arg);
            int64_t rc_o3 = fn_o3(v0, v1, op_ref, arg);

            k_checks++;
            total_equiv_vectors++;
            if (!compare_kernel_outputs(k, rc_n, n0, n1, rc_o2, c0, c1) ||
                !compare_kernel_outputs(k, rc_n, n0, n1, rc_o3, v0, v1)) {
                k_mismatches++;
                total_equiv_mismatches++;
                fprintf(
                    stderr,
                    "EQUIVALENCE MISMATCH on %s vector %u: rc_noble=%" PRId64 " rc_o2=%" PRId64 " rc_o3=%" PRId64 "\n",
                    k->noble_symbol, vec, rc_n, rc_o2, rc_o3
                );
            }
        }
        kernel_equiv_checks[ki] = k_checks;
        kernel_equiv_mismatches[ki] = k_mismatches;
        if (k_mismatches > 0u) {
            fprintf(stderr, "FAIL-CLOSED: refusing to time %s after equivalence mismatch\n", k->noble_symbol);
            return 1;
        }

        /* Step 2: Prepare canonical benchmark inputs (vector 0) separately for each impl */
        int64_t op_noble = 0, op_ref = 0, arg = 0;
        init_kernel_inputs(k, n0, n1, 0u, &op_noble, &op_ref, &arg);
        memcpy(c0, n0, k->buf0_bytes);
        memcpy(c1, n1, k->buf1_bytes);
        memcpy(v0, n0, k->buf0_bytes);
        memcpy(v1, n1, k->buf1_bytes);
        if (k->init_op != 0) {
            int64_t rc_init = fn_noble(n0, n1, k->init_op, 0);
            if (rc_init != 0) {
                fprintf(stderr, "FAIL-CLOSED: benchmark init_op %" PRId64 " failed on %s: rc=%" PRId64 "\n",
                        k->init_op, k->noble_symbol, rc_init);
                return 1;
            }
        }

        /* Step 3: Explicit warm-cache warmups */
        for (uint32_t w = 0; w < warmups; w++) {
            (void)run_batch(fn_noble, n0, n1, op_noble, arg, k->iters_per_sample, &sink);
            (void)run_batch(fn_o2,    c0, c1, op_ref,   arg, k->iters_per_sample, &sink);
            (void)run_batch(fn_o3,    v0, v1, op_ref,   arg, k->iters_per_sample, &sink);
        }

        /* Step 4: Interleaved round-robin timed batches (eliminates thermal/boost ordering bias) */
        for (uint32_t s = 0; s < samples; s++) {
            for (uint32_t slot = 0; slot < 3u; slot++) {
                uint32_t which = (s + slot) % 3u;
                if (which == 0u) {
                    uint64_t dt = run_batch(fn_noble, n0, n1, op_noble, arg, k->iters_per_sample, &sink);
                    buf_bt_n[s] = dt;
                    buf_ns_n[s] = (double)dt / (double)k->iters_per_sample;
                } else if (which == 1u) {
                    uint64_t dt = run_batch(fn_o2, c0, c1, op_ref, arg, k->iters_per_sample, &sink);
                    buf_bt_o2[s] = dt;
                    buf_ns_o2[s] = (double)dt / (double)k->iters_per_sample;
                } else {
                    uint64_t dt = run_batch(fn_o3, v0, v1, op_ref, arg, k->iters_per_sample, &sink);
                    buf_bt_o3[s] = dt;
                    buf_ns_o3[s] = (double)dt / (double)k->iters_per_sample;
                }
            }
        }

        compute_stats(&noble_stats[ki], buf_ns_n,  buf_bt_n,  samples, k->payload_bytes);
        compute_stats(&o2_stats[ki],    buf_ns_o2, buf_bt_o2, samples, k->payload_bytes);
        compute_stats(&o3_stats[ki],    buf_ns_o3, buf_bt_o3, samples, k->payload_bytes);
    }

    int passed = (total_equiv_mismatches == 0u && total_equiv_vectors == (uint64_t)KID_COUNT * 8u);

    printf("{\n");
    printf("  \"schema\": \"noble-zen5-crypto-so-raw-bench/v1\",\n");
    printf("  \"passed\": %s,\n", passed ? "true" : "false");
    printf("  \"cache_state\": \"warm\",\n");
    printf("  \"clock_source\": \"CLOCK_MONOTONIC_RAW\",\n");
    printf("  \"sampling_policy\": \"interleaved_round_robin_3way\",\n");
    printf("  \"pinned_cpu\": %d,\n", pin_cpu);
    printf("  \"warmup_batches\": %u,\n", warmups);
    printf("  \"timed_samples\": %u,\n", samples);
    printf("  \"equivalence_vectors_checked\": %" PRIu64 ",\n", total_equiv_vectors);
    printf("  \"equivalence_mismatches\": %" PRIu64 ",\n", total_equiv_mismatches);
    printf("  \"sink_checksum\": %" PRIu64 ",\n", sink);
    printf("  \"ratio_definition\": \"noble_median_ns / baseline_median_ns (< 1.0 means Noble faster)\",\n");
    printf("  \"kernels\": [\n");
    for (size_t ki = 0; ki < (size_t)KID_COUNT; ki++) {
        const KernelSpec *k = &KERNELS[ki];
        double ratio_o2 = (o2_stats[ki].median_ns > 0.0)
            ? (noble_stats[ki].median_ns / o2_stats[ki].median_ns)
            : 0.0;
        double ratio_o3 = (o3_stats[ki].median_ns > 0.0)
            ? (noble_stats[ki].median_ns / o3_stats[ki].median_ns)
            : 0.0;
        printf("    {\n");
        printf("      \"symbol\": \"%s\",\n", k->noble_symbol);
        printf("      \"elf_symbol\": \"%s\",\n", k->elf_symbol);
        printf("      \"ref_symbol\": \"%s\",\n", k->ref_symbol);
        printf("      \"workload\": \"%s\",\n", k->workload_desc);
        printf("      \"baseline_notes\": \"%s\",\n", k->baseline_notes);
        printf("      \"payload_bytes\": %zu,\n", k->payload_bytes);
        printf("      \"iters_per_sample\": %u,\n", k->iters_per_sample);
        printf("      \"stack_bound_bytes\": %u,\n", k->stack_bound_bytes);
        printf("      \"equivalence_vectors_checked\": %" PRIu64 ",\n", kernel_equiv_checks[ki]);
        printf("      \"equivalence_mismatches\": %" PRIu64 ",\n", kernel_equiv_mismatches[ki]);
        printf("      \"ratio_vs_clang_o2\": %.4f,\n", ratio_o2);
        printf("      \"ratio_vs_clang_o3_native\": %.4f,\n", ratio_o3);
        printf("      \"noble\": {\n");
        print_stats_json(&noble_stats[ki], "        ");
        printf("\n      },\n");
        printf("      \"clang_o2\": {\n");
        print_stats_json(&o2_stats[ki], "        ");
        printf("\n      },\n");
        printf("      \"clang_o3_native\": {\n");
        print_stats_json(&o3_stats[ki], "        ");
        printf("\n      }\n");
        printf("    }%s\n", (ki + 1u < (size_t)KID_COUNT) ? "," : "");
    }
    printf("  ]\n");
    printf("}\n");

    for (size_t ki = 0; ki < (size_t)KID_COUNT; ki++) {
        free_stats(&noble_stats[ki]);
        free_stats(&o2_stats[ki]);
        free_stats(&o3_stats[ki]);
    }
    free(buf_ns_n); free(buf_ns_o2); free(buf_ns_o3);
    free(buf_bt_n); free(buf_bt_o2); free(buf_bt_o3);
    free(n0); free(n1); free(c0); free(c1); free(v0); free(v1);
    dlclose(h_noble);
    dlclose(h_o2);
    dlclose(h_o3);
    return passed ? 0 : 1;
}
