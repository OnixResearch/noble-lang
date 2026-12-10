/*
 * zen5_goose_bench.c — Repeatable Live AMD Zen 5 Flat-Data & `checkfree`
 * Benchmark Harness (Wave 15 Goose-Inspired Track #3).
 *
 * Methodology (modeled on aardappel/goose/bench/summary.html):
 *   - Pins execution to a single physical CPU core via sched_setaffinity.
 *   - Verifies bit-for-bit output equivalence across ALL implementations
 *     BEFORE timing any workload (fails closed on any 1-byte mismatch).
 *   - Verifies fail-closed 1-bit & structural tamper rejection across all
 *     3 workloads (`records_var`, `relptr_bst`, `csr_bfs`).
 *   - Uses explicit warm-cache warmup batches followed by interleaved
 *     round-robin timed batches (CLOCK_MONOTONIC_RAW) across all variants
 *     to eliminate CPU boost / thermal drift bias.
 *   - Measures BOTH execution speed (min/p50/p95/p99/max/mean + raw samples)
 *     AND exact memory footprint (bytes & compression ratio, including real
 *     glibc malloc_usable_size + chunk header overhead for heap baselines).
 *
 * Strictly outside Noble's Trusted Computing Base (TCB).
 */

#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <malloc.h>
#include <math.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include "ref_goose_kernels.h"

/* ---- Deterministic SplitMix64 PRNG ---- */
static uint64_t g_rng = 0x6005E2026F1A7DA7ULL;

static uint64_t rng_next(void) {
    g_rng += 0x9E3779B97F4A7C15ULL;
    uint64_t z = g_rng;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static inline uint64_t now_monotonic_raw_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) {
        perror("clock_gettime(CLOCK_MONOTONIC_RAW)");
        exit(2);
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline void store_u32_le_local(uint8_t *p, size_t off, uint32_t v) {
    memcpy(p + off, &v, sizeof(v));
}

static inline uint32_t load_u32_le_local(const uint8_t *p, size_t off) {
    uint32_t v;
    memcpy(&v, p + off, sizeof(v));
    return v;
}

static inline uint64_t load_u64_le_local(const uint8_t *p, size_t off) {
    uint64_t v;
    memcpy(&v, p + off, sizeof(v));
    return v;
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
    double *raw_ns_per_op;
    uint64_t *raw_batch_ns;
    size_t sample_count;
} Stats;

static void compute_stats(Stats *out, const double *samples, const uint64_t *batch_ns, size_t n) {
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

static void print_stats_json(const Stats *s, const char *indent) {
    printf(
        "%s\"sample_count\": %zu,\n"
        "%s\"min_ns\": %.3f,\n"
        "%s\"median_ns\": %.3f,\n"
        "%s\"p95_ns\": %.3f,\n"
        "%s\"p99_ns\": %.3f,\n"
        "%s\"max_ns\": %.3f,\n"
        "%s\"mean_ns\": %.3f,\n"
        "%s\"raw_samples_ns_per_op\": [",
        indent, s->sample_count,
        indent, s->min_ns,
        indent, s->median_ns,
        indent, s->p95_ns,
        indent, s->p99_ns,
        indent, s->max_ns,
        indent, s->mean_ns,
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

static goose_kernel_fn_t must_dlsym(void *handle, const char *sym) {
    dlerror();
    void *p = dlsym(handle, sym);
    const char *err = dlerror();
    if (err != NULL || p == NULL) {
        fprintf(stderr, "dlsym(%s) failed: %s\n", sym, err ? err : "NULL");
        exit(2);
    }
    return (goose_kernel_fn_t)p;
}

static uint64_t run_std_batch(
    goose_kernel_fn_t fn,
    uint8_t *b0,
    uint8_t *b1,
    int64_t a2,
    int64_t a3,
    uint32_t iters,
    uint64_t *sink
) {
    uint64_t acc = *sink;
    uint64_t t0 = now_monotonic_raw_ns();
    for (uint32_t i = 0; i < iters; i++) {
        int64_t rc = fn(b0, b1, a2, a3);
        acc ^= (uint64_t)rc;
        __asm__ volatile("" : "+r"(b0), "+r"(b1), "+r"(acc) :: "memory");
    }
    uint64_t t1 = now_monotonic_raw_ns();
    *sink = acc;
    return t1 - t0;
}

/* Timed batch for heap-allocating PtrBst operations (insert / from_bytes):
 * builds `iters` fresh heap trees during the timed region, stops the clock,
 * and destroys all `iters` trees outside the timer (zero leaks, honest build cost). */
static uint64_t run_ptr_bst_alloc_batch(
    goose_kernel_fn_t build_fn,
    goose_kernel_fn_t destroy_fn,
    PtrBstHandle *handles,
    uint8_t *b1,
    int64_t a2,
    int64_t a3,
    uint32_t iters,
    uint64_t *sink
) {
    uint64_t acc = *sink;
    uint64_t t0 = now_monotonic_raw_ns();
    for (uint32_t i = 0; i < iters; i++) {
        int64_t rc = build_fn((uint8_t *)&handles[i], b1, a2, a3);
        acc ^= (uint64_t)rc;
        __asm__ volatile("" : "+r"(handles), "+r"(b1), "+r"(acc) :: "memory");
    }
    uint64_t t1 = now_monotonic_raw_ns();
    for (uint32_t i = 0; i < iters; i++) {
        (void)destroy_fn((uint8_t *)&handles[i], NULL, 0, 0);
    }
    *sink = acc;
    return t1 - t0;
}

static uint32_t recompute_bst_fnv_checksum(const uint8_t *pool, uint32_t node_count) {
    uint32_t h = 0x811c9dc5u;
    h = (h ^ load_u32_le_local(pool, 0u)) * 0x01000193u;
    h = (h ^ load_u32_le_local(pool, 4u)) * 0x01000193u;
    h = (h ^ load_u32_le_local(pool, 8u)) * 0x01000193u;
    for (uint32_t i = 0; i < node_count * 3u; i++) {
        h = (h ^ load_u32_le_local(pool, 16u + (size_t)i * 4u)) * 0x01000193u;
    }
    return h;
}

typedef struct {
    const char *id;
    const char *workload;
    const char *variant;
    const char *compiler;
    const char *symbol;
    const char *interface_group;
    uint64_t logical_memory_bytes;
    uint64_t alloc_memory_bytes;
    uint64_t baseline_memory_bytes;
    uint32_t iters_per_sample;
    Stats stats;
} BenchEntry;

static void print_entry_json(const BenchEntry *e, int is_last) {
    double mem_ratio_logical = (e->baseline_memory_bytes > 0u)
        ? ((double)e->logical_memory_bytes / (double)e->baseline_memory_bytes)
        : 1.0;
    double mem_ratio_alloc = (e->baseline_memory_bytes > 0u)
        ? ((double)e->alloc_memory_bytes / (double)e->baseline_memory_bytes)
        : 1.0;
    printf("    {\n");
    printf("      \"id\": \"%s\",\n", e->id);
    printf("      \"workload\": \"%s\",\n", e->workload);
    printf("      \"variant\": \"%s\",\n", e->variant);
    printf("      \"compiler\": \"%s\",\n", e->compiler);
    printf("      \"symbol\": \"%s\",\n", e->symbol);
    printf("      \"interface_group\": \"%s\",\n", e->interface_group);
    printf("      \"logical_memory_bytes\": %" PRIu64 ",\n", e->logical_memory_bytes);
    printf("      \"alloc_memory_bytes\": %" PRIu64 ",\n", e->alloc_memory_bytes);
    printf("      \"baseline_memory_bytes\": %" PRIu64 ",\n", e->baseline_memory_bytes);
    printf("      \"memory_ratio_logical_vs_flat\": %.4f,\n", mem_ratio_logical);
    printf("      \"memory_ratio_alloc_vs_flat\": %.4f,\n", mem_ratio_alloc);
    printf("      \"iters_per_sample\": %u,\n", e->iters_per_sample);
    printf("      \"timing\": {\n");
    print_stats_json(&e->stats, "        ");
    printf("\n      }\n");
    printf("    }%s\n", is_last ? "" : ",");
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
    if (samples < 30u || warmups < 1u) {
        fprintf(stderr, "Invalid parameters: samples=%u (>=30) warmups=%u (>=1)\n", samples, warmups);
        return 2;
    }

    /* Single-core CPU pinning */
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

    /* Resolve Noble symbols */
    goose_kernel_fn_t fn_noble_records_var    = must_dlsym(h_noble, "noble_records_var_sum");
    goose_kernel_fn_t fn_noble_relptr_bst     = must_dlsym(h_noble, "noble_relptr_bst_exec");
    goose_kernel_fn_t fn_noble_csr_validate   = must_dlsym(h_noble, "noble_csr_validate");
    goose_kernel_fn_t fn_noble_csr_checkfree  = must_dlsym(h_noble, "noble_csr_bfs_checkfree");
    goose_kernel_fn_t fn_noble_csr_checked    = must_dlsym(h_noble, "noble_csr_bfs_checked");

    /* Resolve Clang -O2 symbols */
    goose_kernel_fn_t fn_o2_rec_packed        = must_dlsym(h_o2, "ref_records_var_packed");
    goose_kernel_fn_t fn_o2_rec_padded        = must_dlsym(h_o2, "ref_records_var_padded");
    goose_kernel_fn_t fn_o2_rec_heap          = must_dlsym(h_o2, "ref_records_var_heap");
    goose_kernel_fn_t fn_o2_relptr_bst        = must_dlsym(h_o2, "ref_relptr_bst_exec");
    goose_kernel_fn_t fn_o2_ptr_insert        = must_dlsym(h_o2, "ref_ptr_bst_insert");
    goose_kernel_fn_t fn_o2_ptr_from_bytes    = must_dlsym(h_o2, "ref_ptr_bst_from_bytes");
    goose_kernel_fn_t fn_o2_ptr_lookup        = must_dlsym(h_o2, "ref_ptr_bst_lookup");
    goose_kernel_fn_t fn_o2_ptr_destroy       = must_dlsym(h_o2, "ref_ptr_bst_destroy");
    goose_kernel_fn_t fn_o2_csr_validate      = must_dlsym(h_o2, "ref_csr_validate");
    goose_kernel_fn_t fn_o2_csr_checkfree     = must_dlsym(h_o2, "ref_csr_bfs_checkfree");
    goose_kernel_fn_t fn_o2_csr_checked       = must_dlsym(h_o2, "ref_csr_bfs_checked");

    /* Resolve Clang -O3 -march=native symbols */
    goose_kernel_fn_t fn_o3_rec_packed        = must_dlsym(h_o3, "ref_records_var_packed");
    goose_kernel_fn_t fn_o3_rec_padded        = must_dlsym(h_o3, "ref_records_var_padded");
    goose_kernel_fn_t fn_o3_rec_heap          = must_dlsym(h_o3, "ref_records_var_heap");
    goose_kernel_fn_t fn_o3_relptr_bst        = must_dlsym(h_o3, "ref_relptr_bst_exec");
    goose_kernel_fn_t fn_o3_ptr_insert        = must_dlsym(h_o3, "ref_ptr_bst_insert");
    goose_kernel_fn_t fn_o3_ptr_from_bytes    = must_dlsym(h_o3, "ref_ptr_bst_from_bytes");
    goose_kernel_fn_t fn_o3_ptr_lookup        = must_dlsym(h_o3, "ref_ptr_bst_lookup");
    goose_kernel_fn_t fn_o3_ptr_destroy       = must_dlsym(h_o3, "ref_ptr_bst_destroy");
    goose_kernel_fn_t fn_o3_csr_validate      = must_dlsym(h_o3, "ref_csr_validate");
    goose_kernel_fn_t fn_o3_csr_checkfree     = must_dlsym(h_o3, "ref_csr_bfs_checkfree");
    goose_kernel_fn_t fn_o3_csr_checked       = must_dlsym(h_o3, "ref_csr_bfs_checked");

    uint64_t total_equiv_checks = 0u;
    uint64_t total_equiv_mismatches = 0u;
    uint64_t total_tamper_checks = 0u;
    uint64_t total_tamper_rejected = 0u;
    uint64_t sink = 0u;

    /* ========================================================================
     * WORKLOAD A: records_var (10,000 mixed Dot 1B / Circle 9B / Rect 17B)
     * ======================================================================== */
    uint8_t *rec_stream = (uint8_t *)aligned_alloc(64u, GOOSE_RECORDS_STREAM_CAP);
    PaddedRecord24 *rec_padded = (PaddedRecord24 *)aligned_alloc(
        64u, ((GOOSE_RECORDS_COUNT * sizeof(PaddedRecord24) + 63u) / 64u) * 64u
    );
    void **rec_heap_ptrs = (void **)calloc(GOOSE_RECORDS_COUNT, sizeof(void *));
    uint32_t *perm = (uint32_t *)malloc(GOOSE_RECORDS_COUNT * sizeof(uint32_t));
    uint8_t *rec_out_n = (uint8_t *)aligned_alloc(64u, 64u);
    uint8_t *rec_out_c = (uint8_t *)aligned_alloc(64u, 64u);
    if (!rec_stream || !rec_padded || !rec_heap_ptrs || !perm || !rec_out_n || !rec_out_c) {
        fprintf(stderr, "OOM allocating records_var buffers\n");
        return 2;
    }
    memset(rec_stream, 0, GOOSE_RECORDS_STREAM_CAP);
    memset(rec_padded, 0, GOOSE_RECORDS_COUNT * sizeof(PaddedRecord24));

    size_t rec_stream_len = 0u;
    uint64_t dot_count = 0u, circle_count = 0u, rect_count = 0u;

    for (uint32_t i = 0; i < GOOSE_RECORDS_COUNT; i++) {
        uint64_t r0 = rng_next();
        uint32_t tag = (uint32_t)(r0 % 3ULL);
        rec_padded[i].tag = tag;
        rec_padded[i].pad = 0u;
        if (tag == GOOSE_REC_TAG_DOT) {
            dot_count++;
            rec_stream[rec_stream_len++] = GOOSE_REC_TAG_DOT;
        } else if (tag == GOOSE_REC_TAG_CIRCLE) {
            circle_count++;
            uint32_t x = (uint32_t)(rng_next() & 0xFFFFu);
            uint32_t r = (uint32_t)(rng_next() & 0x0FFFu);
            rec_stream[rec_stream_len++] = GOOSE_REC_TAG_CIRCLE;
            store_u32_le_local(rec_stream, rec_stream_len, x); rec_stream_len += 4u;
            store_u32_le_local(rec_stream, rec_stream_len, r); rec_stream_len += 4u;
            rec_padded[i].a = x;
            rec_padded[i].b = r;
        } else {
            rect_count++;
            uint32_t x = (uint32_t)(rng_next() & 0xFFFFu);
            uint32_t y = (uint32_t)(rng_next() & 0xFFFFu);
            uint32_t w = (uint32_t)(rng_next() & 0x0FFFu);
            uint32_t h = (uint32_t)(rng_next() & 0x0FFFu);
            rec_stream[rec_stream_len++] = GOOSE_REC_TAG_RECT;
            store_u32_le_local(rec_stream, rec_stream_len, x); rec_stream_len += 4u;
            store_u32_le_local(rec_stream, rec_stream_len, y); rec_stream_len += 4u;
            store_u32_le_local(rec_stream, rec_stream_len, w); rec_stream_len += 4u;
            store_u32_le_local(rec_stream, rec_stream_len, h); rec_stream_len += 4u;
            rec_padded[i].a = x;
            rec_padded[i].b = y;
            rec_padded[i].c = w;
            rec_padded[i].d = h;
        }
        perm[i] = i;
    }

    /* Deterministic Fisher-Yates shuffle of allocation order to reflect realistic heap scatter */
    for (uint32_t i = GOOSE_RECORDS_COUNT - 1u; i > 0u; i--) {
        uint32_t j = (uint32_t)(rng_next() % (uint64_t)(i + 1u));
        uint32_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }

    uint64_t rec_heap_logical_bytes = (uint64_t)GOOSE_RECORDS_COUNT * sizeof(void *);
    uint64_t rec_heap_alloc_bytes = (uint64_t)malloc_usable_size(rec_heap_ptrs) + sizeof(size_t);
    for (uint32_t pi = 0; pi < GOOSE_RECORDS_COUNT; pi++) {
        uint32_t idx = perm[pi];
        uint32_t tag = rec_padded[idx].tag;
        if (tag == GOOSE_REC_TAG_DOT) {
            HeapDot *d = (HeapDot *)malloc(sizeof(HeapDot));
            if (!d) return 2;
            d->tag = GOOSE_REC_TAG_DOT;
            rec_heap_ptrs[idx] = d;
            rec_heap_logical_bytes += sizeof(HeapDot);
            rec_heap_alloc_bytes += (uint64_t)malloc_usable_size(d) + sizeof(size_t);
        } else if (tag == GOOSE_REC_TAG_CIRCLE) {
            HeapCircle *c = (HeapCircle *)malloc(sizeof(HeapCircle));
            if (!c) return 2;
            c->tag = GOOSE_REC_TAG_CIRCLE;
            c->x = rec_padded[idx].a;
            c->r = rec_padded[idx].b;
            rec_heap_ptrs[idx] = c;
            rec_heap_logical_bytes += sizeof(HeapCircle);
            rec_heap_alloc_bytes += (uint64_t)malloc_usable_size(c) + sizeof(size_t);
        } else {
            HeapRect *r = (HeapRect *)malloc(sizeof(HeapRect));
            if (!r) return 2;
            r->tag = GOOSE_REC_TAG_RECT;
            r->x = rec_padded[idx].a;
            r->y = rec_padded[idx].b;
            r->w = rec_padded[idx].c;
            r->h = rec_padded[idx].d;
            rec_heap_ptrs[idx] = r;
            rec_heap_logical_bytes += sizeof(HeapRect);
            rec_heap_alloc_bytes += (uint64_t)malloc_usable_size(r) + sizeof(size_t);
        }
    }

    uint64_t rec_padded_bytes = (uint64_t)GOOSE_RECORDS_COUNT * sizeof(PaddedRecord24);

    /* Equivalence check for records_var across ALL 7 variants */
    memset(rec_out_n, 0, 64u);
    int64_t rc_rec_noble = fn_noble_records_var(rec_stream, rec_out_n, GOOSE_RECORDS_COUNT, (int64_t)rec_stream_len);
    uint64_t rec_expected_sum = load_u64_le_local(rec_out_n, 0u);
    uint64_t rec_expected_pos = load_u64_le_local(rec_out_n, 8u);
    total_equiv_checks++;
    if (rc_rec_noble != 0 || rec_expected_pos != (uint64_t)rec_stream_len) {
        fprintf(stderr, "FAIL-CLOSED: noble_records_var_sum failed rc=%" PRId64 " pos=%" PRIu64 "\n", rc_rec_noble, rec_expected_pos);
        return 1;
    }

    struct {
        const char *name;
        goose_kernel_fn_t fn;
        uint8_t *buf;
        int64_t arg3;
    } rec_equiv_targets[6] = {
        { "clang_o2_packed", fn_o2_rec_packed, rec_stream, (int64_t)rec_stream_len },
        { "clang_o3_packed", fn_o3_rec_packed, rec_stream, (int64_t)rec_stream_len },
        { "clang_o2_padded", fn_o2_rec_padded, (uint8_t *)rec_padded, (int64_t)rec_padded_bytes },
        { "clang_o3_padded", fn_o3_rec_padded, (uint8_t *)rec_padded, (int64_t)rec_padded_bytes },
        { "clang_o2_heap",   fn_o2_rec_heap,   (uint8_t *)rec_heap_ptrs, 0 },
        { "clang_o3_heap",   fn_o3_rec_heap,   (uint8_t *)rec_heap_ptrs, 0 }
    };
    for (int i = 0; i < 6; i++) {
        memset(rec_out_c, 0, 64u);
        int64_t rc = rec_equiv_targets[i].fn(rec_equiv_targets[i].buf, rec_out_c, GOOSE_RECORDS_COUNT, rec_equiv_targets[i].arg3);
        uint64_t got = load_u64_le_local(rec_out_c, 0u);
        total_equiv_checks++;
        if (rc != 0 || got != rec_expected_sum) {
            total_equiv_mismatches++;
            fprintf(stderr, "EQUIV MISMATCH records_var %s: rc=%" PRId64 " got=%" PRIu64 " exp=%" PRIu64 "\n",
                rec_equiv_targets[i].name, rc, got, rec_expected_sum);
            return 1;
        }
    }

    /* Tamper tests for records_var: bad tag & truncated stream */
    {
        uint8_t *tampered = (uint8_t *)aligned_alloc(64u, GOOSE_RECORDS_STREAM_CAP);
        if (!tampered) return 2;
        memcpy(tampered, rec_stream, rec_stream_len);
        tampered[0] = 3u; /* unknown tag */
        goose_kernel_fn_t packed_fns[3] = { fn_noble_records_var, fn_o2_rec_packed, fn_o3_rec_packed };
        for (int i = 0; i < 3; i++) {
            total_tamper_checks++;
            int64_t rc_bad_tag = packed_fns[i](tampered, rec_out_c, GOOSE_RECORDS_COUNT, (int64_t)rec_stream_len);
            if (rc_bad_tag == -22) total_tamper_rejected++;
            else fprintf(stderr, "TAMPER FAILURE: records_var bad tag accepted by impl %d (rc=%" PRId64 ")\n", i, rc_bad_tag);

            total_tamper_checks++;
            int64_t rc_trunc = packed_fns[i](rec_stream, rec_out_c, GOOSE_RECORDS_COUNT, (int64_t)(rec_stream_len - 1u));
            if (rc_trunc == -22) total_tamper_rejected++;
            else fprintf(stderr, "TAMPER FAILURE: records_var truncated stream accepted by impl %d (rc=%" PRId64 ")\n", i, rc_trunc);
        }
        free(tampered);
    }

    /* ========================================================================
     * WORKLOAD B: relptr_bst (256-node BST insert + 10,000 lookups + from_bytes)
     * ======================================================================== */
    uint8_t *bst_pool_n = (uint8_t *)aligned_alloc(64u, GOOSE_BST_POOL_CAP);
    uint8_t *bst_pool_o2 = (uint8_t *)aligned_alloc(64u, GOOSE_BST_POOL_CAP);
    uint8_t *bst_pool_o3 = (uint8_t *)aligned_alloc(64u, GOOSE_BST_POOL_CAP);
    uint8_t *bst_reloc_n = (uint8_t *)aligned_alloc(64u, GOOSE_BST_POOL_CAP + 4096u);
    uint8_t *bst_reloc_o2 = (uint8_t *)aligned_alloc(64u, GOOSE_BST_POOL_CAP + 4096u);
    uint8_t *bst_reloc_o3 = (uint8_t *)aligned_alloc(64u, GOOSE_BST_POOL_CAP + 4096u);
    uint8_t *bst_keys_io = (uint8_t *)aligned_alloc(64u, GOOSE_BST_IO_CAP);
    uint8_t *bst_queries_io_n = (uint8_t *)aligned_alloc(64u, GOOSE_BST_IO_CAP);
    uint8_t *bst_queries_io_c = (uint8_t *)aligned_alloc(64u, GOOSE_BST_IO_CAP);
    if (!bst_pool_n || !bst_pool_o2 || !bst_pool_o3 || !bst_reloc_n || !bst_reloc_o2 ||
        !bst_reloc_o3 || !bst_keys_io || !bst_queries_io_n || !bst_queries_io_c) {
        fprintf(stderr, "OOM allocating relptr_bst buffers\n");
        return 2;
    }
    memset(bst_pool_n, 0, GOOSE_BST_POOL_CAP);
    memset(bst_pool_o2, 0, GOOSE_BST_POOL_CAP);
    memset(bst_pool_o3, 0, GOOSE_BST_POOL_CAP);
    memset(bst_keys_io, 0, GOOSE_BST_IO_CAP);
    memset(bst_queries_io_n, 0, GOOSE_BST_IO_CAP);
    memset(bst_queries_io_c, 0, GOOSE_BST_IO_CAP);

    /* Generate 256 strictly distinct deterministic u32 keys */
    uint32_t bst_keys[GOOSE_BST_NODE_COUNT];
    for (uint32_t i = 0; i < GOOSE_BST_NODE_COUNT; i++) {
        uint32_t k = 0u;
        int dup = 1;
        while (dup) {
            k = (uint32_t)(rng_next() & 0x0FFFFFFFu) + 1u;
            dup = 0;
            for (uint32_t j = 0; j < i; j++) {
                if (bst_keys[j] == k) { dup = 1; break; }
            }
        }
        bst_keys[i] = k;
        store_u32_le_local(bst_keys_io, (size_t)i * 4u, k);
    }

    /* Generate 10,000 query keys: 50% present (even indices), 50% miss/random (odd indices) */
    for (uint32_t i = 0; i < GOOSE_BST_QUERY_COUNT; i++) {
        uint32_t q;
        if ((i & 1u) == 0u) {
            q = bst_keys[rng_next() % GOOSE_BST_NODE_COUNT];
        } else {
            q = (uint32_t)(rng_next() | 0x40000000u); /* guaranteed miss (> 0x0FFFFFFF) */
        }
        store_u32_le_local(bst_queries_io_n, (size_t)i * 4u, q);
        store_u32_le_local(bst_queries_io_c, (size_t)i * 4u, q);
    }

    /* Insert & verify byte-for-byte identical 3,088-byte serialized relptr pools */
    int64_t sz_n = fn_noble_relptr_bst(bst_pool_n, bst_keys_io, GOOSE_BST_OP_INSERT, GOOSE_BST_NODE_COUNT);
    int64_t sz_o2 = fn_o2_relptr_bst(bst_pool_o2, bst_keys_io, GOOSE_BST_OP_INSERT, GOOSE_BST_NODE_COUNT);
    int64_t sz_o3 = fn_o3_relptr_bst(bst_pool_o3, bst_keys_io, GOOSE_BST_OP_INSERT, GOOSE_BST_NODE_COUNT);
    total_equiv_checks += 2u;
    if (sz_n != (int64_t)GOOSE_BST_SERIALIZED_BYTES || sz_o2 != sz_n || sz_o3 != sz_n ||
        memcmp(bst_pool_n, bst_pool_o2, GOOSE_BST_SERIALIZED_BYTES) != 0 ||
        memcmp(bst_pool_n, bst_pool_o3, GOOSE_BST_SERIALIZED_BYTES) != 0) {
        total_equiv_mismatches++;
        fprintf(stderr, "EQUIV MISMATCH relptr_bst serialized bytes: sz_n=%" PRId64 " sz_o2=%" PRId64 " sz_o3=%" PRId64 "\n",
            sz_n, sz_o2, sz_o3);
        return 1;
    }

    /* Zero-copy relocation test: copy serialized bytes to distinct shifted addresses (+192, +384, +576) */
    uint8_t *reloc_n = bst_reloc_n + 192u;
    uint8_t *reloc_o2 = bst_reloc_o2 + 384u;
    uint8_t *reloc_o3 = bst_reloc_o3 + 576u;
    memcpy(reloc_n, bst_pool_n, GOOSE_BST_SERIALIZED_BYTES);
    memcpy(reloc_o2, bst_pool_n, GOOSE_BST_SERIALIZED_BYTES);
    memcpy(reloc_o3, bst_pool_n, GOOSE_BST_SERIALIZED_BYTES);

    uint32_t bst_max_depth = load_u32_le_local(reloc_n, 4u) >> 16u;

    int64_t fb_n = fn_noble_relptr_bst(reloc_n, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES);
    int64_t fb_o2 = fn_o2_relptr_bst(reloc_o2, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES);
    int64_t fb_o3 = fn_o3_relptr_bst(reloc_o3, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES);
    PtrBstHandle ptr_h_o2;
    PtrBstHandle ptr_h_o3;
    int64_t fb_ptr_o2 = fn_o2_ptr_from_bytes((uint8_t *)&ptr_h_o2, reloc_o2, GOOSE_BST_SERIALIZED_BYTES, 0);
    int64_t fb_ptr_o3 = fn_o3_ptr_from_bytes((uint8_t *)&ptr_h_o3, reloc_o3, GOOSE_BST_SERIALIZED_BYTES, 0);
    total_equiv_checks += 5u;
    if (fb_n != 0 || fb_o2 != 0 || fb_o3 != 0 || fb_ptr_o2 != 0 || fb_ptr_o3 != 0) {
        total_equiv_mismatches++;
        fprintf(stderr, "EQUIV MISMATCH relptr_bst from_bytes: n=%" PRId64 " o2=%" PRId64 " o3=%" PRId64 " ptr_o2=%" PRId64 " ptr_o3=%" PRId64 "\n",
            fb_n, fb_o2, fb_o3, fb_ptr_o2, fb_ptr_o3);
        return 1;
    }

    uint64_t ptr_bst_logical_bytes = ptr_h_o2.logical_bytes;
    uint64_t ptr_bst_alloc_bytes = ptr_h_o2.alloc_chunk_bytes;

    /* Lookup equivalence across ALL 5 BST implementations on relocated pools & pointer BSTs */
    int64_t hits_n = fn_noble_relptr_bst(reloc_n, bst_queries_io_n, GOOSE_BST_OP_LOOKUP, GOOSE_BST_QUERY_COUNT);
    uint64_t bst_exp_acc = load_u64_le_local(bst_queries_io_n, GOOSE_BST_IO_ACC_OFF);
    uint64_t bst_exp_hits = load_u64_le_local(bst_queries_io_n, GOOSE_BST_IO_HITS_OFF);
    total_equiv_checks++;
    if (hits_n != 5000 || bst_exp_hits != 5000u) {
        total_equiv_mismatches++;
        fprintf(stderr, "EQUIV MISMATCH relptr_bst noble lookup hits=%" PRId64 "\n", hits_n);
        return 1;
    }

    struct {
        const char *name;
        goose_kernel_fn_t fn;
        uint8_t *b0;
        int64_t op;
    } bst_lookup_targets[4] = {
        { "clang_o2_relptr", fn_o2_relptr_bst, reloc_o2, GOOSE_BST_OP_LOOKUP },
        { "clang_o3_relptr", fn_o3_relptr_bst, reloc_o3, GOOSE_BST_OP_LOOKUP },
        { "clang_o2_ptr",    fn_o2_ptr_lookup, (uint8_t *)&ptr_h_o2, GOOSE_BST_QUERY_COUNT },
        { "clang_o3_ptr",    fn_o3_ptr_lookup, (uint8_t *)&ptr_h_o3, GOOSE_BST_QUERY_COUNT }
    };
    for (int i = 0; i < 4; i++) {
        int64_t h;
        if (i < 2) {
            h = bst_lookup_targets[i].fn(bst_lookup_targets[i].b0, bst_queries_io_c, GOOSE_BST_OP_LOOKUP, GOOSE_BST_QUERY_COUNT);
        } else {
            h = bst_lookup_targets[i].fn(bst_lookup_targets[i].b0, bst_queries_io_c, GOOSE_BST_QUERY_COUNT, 0);
        }
        uint64_t acc = load_u64_le_local(bst_queries_io_c, GOOSE_BST_IO_ACC_OFF);
        total_equiv_checks++;
        if (h != hits_n || acc != bst_exp_acc) {
            total_equiv_mismatches++;
            fprintf(stderr, "EQUIV MISMATCH relptr_bst lookup %s: hits=%" PRId64 " acc=%" PRIu64 " exp_acc=%" PRIu64 "\n",
                bst_lookup_targets[i].name, h, acc, bst_exp_acc);
            return 1;
        }
    }

    /* 1-bit & structural tamper rejection tests for relptr_bst from_bytes */
    {
        uint8_t *tampered = (uint8_t *)aligned_alloc(64u, GOOSE_BST_POOL_CAP);
        if (!tampered) return 2;
        const size_t flip_offsets[6] = {
            0u,                         /* 1-bit flip in magic */
            4u,                         /* 1-bit flip in count */
            8u,                         /* 1-bit flip in root_rel */
            12u,                        /* 1-bit flip in checksum */
            16u + 10u * 12u,            /* 1-bit flip in node[10].key */
            16u + 4u                    /* 1-bit flip in root.left_rel */
        };
        for (int ti = 0; ti < 6; ti++) {
            memcpy(tampered, reloc_n, GOOSE_BST_SERIALIZED_BYTES);
            tampered[flip_offsets[ti]] ^= 0x01u;
            PtrBstHandle tmp_h;

            total_tamper_checks += 5u;
            if (fn_noble_relptr_bst(tampered, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES) == -22)
                total_tamper_rejected++;
            if (fn_o2_relptr_bst(tampered, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES) == -22)
                total_tamper_rejected++;
            if (fn_o3_relptr_bst(tampered, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES) == -22)
                total_tamper_rejected++;
            if (fn_o2_ptr_from_bytes((uint8_t *)&tmp_h, tampered, GOOSE_BST_SERIALIZED_BYTES, 0) == -22)
                total_tamper_rejected++;
            if (fn_o3_ptr_from_bytes((uint8_t *)&tmp_h, tampered, GOOSE_BST_SERIALIZED_BYTES, 0) == -22)
                total_tamper_rejected++;
        }

        /* Forged-checksum structural tamper 1: misaligned left_rel = 13 (not multiple of 12) */
        memcpy(tampered, reloc_n, GOOSE_BST_SERIALIZED_BYTES);
        store_u32_le_local(tampered, 20u, 13u);
        store_u32_le_local(tampered, 12u, recompute_bst_fnv_checksum(tampered, GOOSE_BST_NODE_COUNT));
        {
            PtrBstHandle tmp_h;
            total_tamper_checks += 5u;
            if (fn_noble_relptr_bst(tampered, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES) == -22)
                total_tamper_rejected++;
            if (fn_o2_relptr_bst(tampered, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES) == -22)
                total_tamper_rejected++;
            if (fn_o3_relptr_bst(tampered, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES) == -22)
                total_tamper_rejected++;
            if (fn_o2_ptr_from_bytes((uint8_t *)&tmp_h, tampered, GOOSE_BST_SERIALIZED_BYTES, 0) == -22)
                total_tamper_rejected++;
            if (fn_o3_ptr_from_bytes((uint8_t *)&tmp_h, tampered, GOOSE_BST_SERIALIZED_BYTES, 0) == -22)
                total_tamper_rejected++;
        }

        /* Forged-checksum structural tamper 2: BST ordering violation (swap left/right rels on root) */
        memcpy(tampered, reloc_n, GOOSE_BST_SERIALIZED_BYTES);
        uint32_t orig_l = load_u32_le_local(tampered, 20u);
        uint32_t orig_r = load_u32_le_local(tampered, 24u);
        store_u32_le_local(tampered, 20u, orig_r);
        store_u32_le_local(tampered, 24u, orig_l);
        store_u32_le_local(tampered, 12u, recompute_bst_fnv_checksum(tampered, GOOSE_BST_NODE_COUNT));
        {
            PtrBstHandle tmp_h;
            total_tamper_checks += 5u;
            if (fn_noble_relptr_bst(tampered, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES) == -22)
                total_tamper_rejected++;
            if (fn_o2_relptr_bst(tampered, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES) == -22)
                total_tamper_rejected++;
            if (fn_o3_relptr_bst(tampered, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES) == -22)
                total_tamper_rejected++;
            if (fn_o2_ptr_from_bytes((uint8_t *)&tmp_h, tampered, GOOSE_BST_SERIALIZED_BYTES, 0) == -22)
                total_tamper_rejected++;
            if (fn_o3_ptr_from_bytes((uint8_t *)&tmp_h, tampered, GOOSE_BST_SERIALIZED_BYTES, 0) == -22)
                total_tamper_rejected++;
        }

        free(tampered);
    }

    /* ========================================================================
     * WORKLOAD C: csr_bfs (1,024-node / 4,096-edge CSR graph BFS)
     * ======================================================================== */
    uint8_t *csr_buf = (uint8_t *)aligned_alloc(64u, GOOSE_CSR_BUF_CAP);
    uint8_t *csr_work_n = (uint8_t *)aligned_alloc(64u, GOOSE_CSR_WORK_BYTES);
    uint8_t *csr_work_c = (uint8_t *)aligned_alloc(64u, GOOSE_CSR_WORK_BYTES);
    uint8_t *csr_val_out = (uint8_t *)aligned_alloc(64u, 64u);
    if (!csr_buf || !csr_work_n || !csr_work_c || !csr_val_out) {
        fprintf(stderr, "OOM allocating csr_bfs buffers\n");
        return 2;
    }
    memset(csr_buf, 0, GOOSE_CSR_BUF_CAP);

    /* Build deterministic connected 1,024-node / 4,096-edge CSR graph (exact out-degree 4/node):
     * edge 0 of vertex u: (u + 1) % 1024 (spanning cycle guarantees all 1,024 nodes reachable)
     * edges 1..3 of vertex u: deterministic SplitMix64 targets in [0, 1024) */
    store_u32_le_local(csr_buf, 0u, GOOSE_CSR_NUM_NODES);
    store_u32_le_local(csr_buf, 4u, GOOSE_CSR_NUM_EDGES);
    store_u32_le_local(csr_buf, 8u, GOOSE_CSR_MAGIC);
    store_u32_le_local(csr_buf, 12u, 0u);
    size_t csr_col_off = 16u + (size_t)(GOOSE_CSR_NUM_NODES + 1u) * 4u;
    for (uint32_t u = 0; u <= GOOSE_CSR_NUM_NODES; u++) {
        store_u32_le_local(csr_buf, 16u + (size_t)u * 4u, u * 4u);
    }
    for (uint32_t u = 0; u < GOOSE_CSR_NUM_NODES; u++) {
        uint32_t base = u * 4u;
        store_u32_le_local(csr_buf, csr_col_off + (size_t)(base + 0u) * 4u, (u + 1u) % GOOSE_CSR_NUM_NODES);
        store_u32_le_local(csr_buf, csr_col_off + (size_t)(base + 1u) * 4u, (uint32_t)(rng_next() % GOOSE_CSR_NUM_NODES));
        store_u32_le_local(csr_buf, csr_col_off + (size_t)(base + 2u) * 4u, (uint32_t)(rng_next() % GOOSE_CSR_NUM_NODES));
        store_u32_le_local(csr_buf, csr_col_off + (size_t)(base + 3u) * 4u, (uint32_t)(rng_next() % GOOSE_CSR_NUM_NODES));
    }

    /* Validate CSR once at ingress via Noble and C99 */
    total_equiv_checks += 3u;
    if (fn_noble_csr_validate(csr_buf, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0) != 0 ||
        fn_o2_csr_validate(csr_buf, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0) != 0 ||
        fn_o3_csr_validate(csr_buf, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0) != 0) {
        total_equiv_mismatches++;
        fprintf(stderr, "EQUIV MISMATCH: csr_validate rejected valid graph\n");
        return 1;
    }

    /* BFS equivalence across 4 distinct start vertices & all 6 BFS implementations */
    const int64_t bfs_srcs[4] = { 0, 17, 511, 1023 };
    for (int si = 0; si < 4; si++) {
        int64_t src = bfs_srcs[si];
        memset(csr_work_n, 0, GOOSE_CSR_WORK_BYTES);
        int64_t exp_rc = fn_noble_csr_checkfree(csr_buf, csr_work_n, src, 0);
        total_equiv_checks++;
        if (exp_rc <= 0) {
            total_equiv_mismatches++;
            fprintf(stderr, "EQUIV MISMATCH: noble_csr_bfs_checkfree returned %" PRId64 "\n", exp_rc);
            return 1;
        }
        struct {
            const char *name;
            goose_kernel_fn_t fn;
            int64_t arg3;
        } bfs_targets[5] = {
            { "noble_checked",       fn_noble_csr_checked, GOOSE_CSR_SERIALIZED_BYTES },
            { "clang_o2_checkfree",  fn_o2_csr_checkfree,  0 },
            { "clang_o2_checked",    fn_o2_csr_checked,    GOOSE_CSR_SERIALIZED_BYTES },
            { "clang_o3_checkfree",  fn_o3_csr_checkfree,  0 },
            { "clang_o3_checked",    fn_o3_csr_checked,    GOOSE_CSR_SERIALIZED_BYTES }
        };
        for (int ti = 0; ti < 5; ti++) {
            memset(csr_work_c, 0, GOOSE_CSR_WORK_BYTES);
            int64_t got = bfs_targets[ti].fn(csr_buf, csr_work_c, src, bfs_targets[ti].arg3);
            total_equiv_checks++;
            if (got != exp_rc || memcmp(csr_work_n, csr_work_c, GOOSE_CSR_NUM_NODES * 4u) != 0) {
                total_equiv_mismatches++;
                fprintf(stderr, "EQUIV MISMATCH csr_bfs src=%" PRId64 " %s: got=%" PRId64 " exp=%" PRId64 "\n",
                    src, bfs_targets[ti].name, got, exp_rc);
                return 1;
            }
        }
    }

    /* Tamper tests for CSR: out-of-bounds col_idx & non-monotonic row_ptr */
    {
        uint8_t *tampered = (uint8_t *)aligned_alloc(64u, GOOSE_CSR_BUF_CAP);
        if (!tampered) return 2;

        /* Tamper 1: col_idx[100] = 1024 (OOB vertex index) */
        memcpy(tampered, csr_buf, GOOSE_CSR_SERIALIZED_BYTES);
        store_u32_le_local(tampered, csr_col_off + 100u * 4u, GOOSE_CSR_NUM_NODES);
        total_tamper_checks += 6u;
        if (fn_noble_csr_validate(tampered, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0) == -22) total_tamper_rejected++;
        if (fn_o2_csr_validate(tampered, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0) == -22) total_tamper_rejected++;
        if (fn_o3_csr_validate(tampered, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0) == -22) total_tamper_rejected++;
        if (fn_noble_csr_checked(tampered, csr_work_c, 0, GOOSE_CSR_SERIALIZED_BYTES) == -22) total_tamper_rejected++;
        if (fn_o2_csr_checked(tampered, csr_work_c, 0, GOOSE_CSR_SERIALIZED_BYTES) == -22) total_tamper_rejected++;
        if (fn_o3_csr_checked(tampered, csr_work_c, 0, GOOSE_CSR_SERIALIZED_BYTES) == -22) total_tamper_rejected++;

        /* Tamper 2: non-monotonic row_ptr[10] = 999 > row_ptr[11] = 44 */
        memcpy(tampered, csr_buf, GOOSE_CSR_SERIALIZED_BYTES);
        store_u32_le_local(tampered, 16u + 10u * 4u, 999u);
        total_tamper_checks += 6u;
        if (fn_noble_csr_validate(tampered, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0) == -22) total_tamper_rejected++;
        if (fn_o2_csr_validate(tampered, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0) == -22) total_tamper_rejected++;
        if (fn_o3_csr_validate(tampered, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0) == -22) total_tamper_rejected++;
        if (fn_noble_csr_checked(tampered, csr_work_c, 0, GOOSE_CSR_SERIALIZED_BYTES) == -22) total_tamper_rejected++;
        if (fn_o2_csr_checked(tampered, csr_work_c, 0, GOOSE_CSR_SERIALIZED_BYTES) == -22) total_tamper_rejected++;
        if (fn_o3_csr_checked(tampered, csr_work_c, 0, GOOSE_CSR_SERIALIZED_BYTES) == -22) total_tamper_rejected++;

        free(tampered);
    }

    if (total_equiv_mismatches != 0u || total_tamper_rejected != total_tamper_checks) {
        fprintf(stderr, "FAIL-CLOSED: equiv_mismatches=%" PRIu64 " tamper_rejected=%" PRIu64 "/%" PRIu64 "\n",
            total_equiv_mismatches, total_tamper_rejected, total_tamper_checks);
        return 1;
    }

    /* ========================================================================
     * TIMED BENCHMARK EXECUTION (Interleaved Round-Robin per Workload Group)
     * ======================================================================== */
    enum {
        /* Group 1: records_var (7 variants) */
        E_REC_NOBLE_PACKED = 0,
        E_REC_O2_PACKED,
        E_REC_O3_PACKED,
        E_REC_O2_PADDED,
        E_REC_O3_PADDED,
        E_REC_O2_HEAP,
        E_REC_O3_HEAP,
        /* Group 2: relptr_bst_insert (5 variants) */
        E_BST_INS_NOBLE,
        E_BST_INS_O2_RELPTR,
        E_BST_INS_O3_RELPTR,
        E_BST_INS_O2_PTR,
        E_BST_INS_O3_PTR,
        /* Group 3: relptr_bst_from_bytes (5 variants) */
        E_BST_FB_NOBLE,
        E_BST_FB_O2_RELPTR,
        E_BST_FB_O3_RELPTR,
        E_BST_FB_O2_PTR,
        E_BST_FB_O3_PTR,
        /* Group 4: relptr_bst_lookup (5 variants) */
        E_BST_LKP_NOBLE,
        E_BST_LKP_O2_RELPTR,
        E_BST_LKP_O3_RELPTR,
        E_BST_LKP_O2_PTR,
        E_BST_LKP_O3_PTR,
        /* Group 5: csr_validate (3 variants) */
        E_CSR_VAL_NOBLE,
        E_CSR_VAL_O2,
        E_CSR_VAL_O3,
        /* Group 6: csr_bfs (6 variants: checkfree & checked across Noble, -O2, -O3) */
        E_CSR_BFS_NOBLE_CF,
        E_CSR_BFS_NOBLE_CHK,
        E_CSR_BFS_O2_CF,
        E_CSR_BFS_O2_CHK,
        E_CSR_BFS_O3_CF,
        E_CSR_BFS_O3_CHK,
        ENTRY_COUNT
    };

    BenchEntry entries[ENTRY_COUNT];
    memset(entries, 0, sizeof(entries));

    double *ns_buf[ENTRY_COUNT];
    uint64_t *bt_buf[ENTRY_COUNT];
    for (int i = 0; i < ENTRY_COUNT; i++) {
        ns_buf[i] = (double *)malloc(samples * sizeof(double));
        bt_buf[i] = (uint64_t *)malloc(samples * sizeof(uint64_t));
        if (!ns_buf[i] || !bt_buf[i]) return 2;
    }

    /* Helper macro to populate entry metadata */
    #define INIT_ENTRY(idx, _id, _wl, _var, _comp, _sym, _grp, _lmem, _amem, _bmem, _it) do { \
        entries[idx].id = (_id); \
        entries[idx].workload = (_wl); \
        entries[idx].variant = (_var); \
        entries[idx].compiler = (_comp); \
        entries[idx].symbol = (_sym); \
        entries[idx].interface_group = (_grp); \
        entries[idx].logical_memory_bytes = (_lmem); \
        entries[idx].alloc_memory_bytes = (_amem); \
        entries[idx].baseline_memory_bytes = (_bmem); \
        entries[idx].iters_per_sample = (_it); \
    } while (0)

    const uint32_t REC_ITERS = 80u;
    INIT_ENTRY(E_REC_NOBLE_PACKED, "records_var_noble_packed", "records_var", "flat_packed_stream", "noble_regalloc", "noble_records_var_sum", "records_var_10k", rec_stream_len, rec_stream_len, rec_stream_len, REC_ITERS);
    INIT_ENTRY(E_REC_O2_PACKED,    "records_var_clang_o2_packed", "records_var", "flat_packed_stream", "clang_o2", "ref_records_var_packed", "records_var_10k", rec_stream_len, rec_stream_len, rec_stream_len, REC_ITERS);
    INIT_ENTRY(E_REC_O3_PACKED,    "records_var_clang_o3_packed", "records_var", "flat_packed_stream", "clang_o3_native", "ref_records_var_packed", "records_var_10k", rec_stream_len, rec_stream_len, rec_stream_len, REC_ITERS);
    INIT_ENTRY(E_REC_O2_PADDED,    "records_var_clang_o2_padded24", "records_var", "fixed_padded_24b", "clang_o2", "ref_records_var_padded", "records_var_10k", rec_padded_bytes, rec_padded_bytes, rec_stream_len, REC_ITERS);
    INIT_ENTRY(E_REC_O3_PADDED,    "records_var_clang_o3_padded24", "records_var", "fixed_padded_24b", "clang_o3_native", "ref_records_var_padded", "records_var_10k", rec_padded_bytes, rec_padded_bytes, rec_stream_len, REC_ITERS);
    INIT_ENTRY(E_REC_O2_HEAP,      "records_var_clang_o2_heap_ptr", "records_var", "malloc_ptr_array", "clang_o2", "ref_records_var_heap", "records_var_10k", rec_heap_logical_bytes, rec_heap_alloc_bytes, rec_stream_len, REC_ITERS);
    INIT_ENTRY(E_REC_O3_HEAP,      "records_var_clang_o3_heap_ptr", "records_var", "malloc_ptr_array", "clang_o3_native", "ref_records_var_heap", "records_var_10k", rec_heap_logical_bytes, rec_heap_alloc_bytes, rec_stream_len, REC_ITERS);

    const uint32_t BST_INS_ITERS = 150u;
    INIT_ENTRY(E_BST_INS_NOBLE,     "relptr_bst_insert_noble", "relptr_bst_insert", "relptr_12b_pool", "noble_regalloc", "noble_relptr_bst_exec", "bst_insert_256", GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_INS_ITERS);
    INIT_ENTRY(E_BST_INS_O2_RELPTR, "relptr_bst_insert_clang_o2_relptr", "relptr_bst_insert", "relptr_12b_pool", "clang_o2", "ref_relptr_bst_exec", "bst_insert_256", GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_INS_ITERS);
    INIT_ENTRY(E_BST_INS_O3_RELPTR, "relptr_bst_insert_clang_o3_relptr", "relptr_bst_insert", "relptr_12b_pool", "clang_o3_native", "ref_relptr_bst_exec", "bst_insert_256", GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_INS_ITERS);
    INIT_ENTRY(E_BST_INS_O2_PTR,    "relptr_bst_insert_clang_o2_ptr24", "relptr_bst_insert", "malloc_ptr_24b", "clang_o2", "ref_ptr_bst_insert", "bst_insert_256", ptr_bst_logical_bytes, ptr_bst_alloc_bytes, GOOSE_BST_SERIALIZED_BYTES, BST_INS_ITERS);
    INIT_ENTRY(E_BST_INS_O3_PTR,    "relptr_bst_insert_clang_o3_ptr24", "relptr_bst_insert", "malloc_ptr_24b", "clang_o3_native", "ref_ptr_bst_insert", "bst_insert_256", ptr_bst_logical_bytes, ptr_bst_alloc_bytes, GOOSE_BST_SERIALIZED_BYTES, BST_INS_ITERS);

    const uint32_t BST_FB_ITERS = 200u;
    INIT_ENTRY(E_BST_FB_NOBLE,     "relptr_bst_from_bytes_noble", "relptr_bst_from_bytes", "relptr_12b_zerocopy", "noble_regalloc", "noble_relptr_bst_exec", "bst_from_bytes_256", GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS);
    INIT_ENTRY(E_BST_FB_O2_RELPTR, "relptr_bst_from_bytes_clang_o2_relptr", "relptr_bst_from_bytes", "relptr_12b_zerocopy", "clang_o2", "ref_relptr_bst_exec", "bst_from_bytes_256", GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS);
    INIT_ENTRY(E_BST_FB_O3_RELPTR, "relptr_bst_from_bytes_clang_o3_relptr", "relptr_bst_from_bytes", "relptr_12b_zerocopy", "clang_o3_native", "ref_relptr_bst_exec", "bst_from_bytes_256", GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS);
    INIT_ENTRY(E_BST_FB_O2_PTR,    "relptr_bst_from_bytes_clang_o2_ptr24", "relptr_bst_from_bytes", "malloc_ptr_24b_deserialize", "clang_o2", "ref_ptr_bst_from_bytes", "bst_from_bytes_256", ptr_bst_logical_bytes, ptr_bst_alloc_bytes, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS);
    INIT_ENTRY(E_BST_FB_O3_PTR,    "relptr_bst_from_bytes_clang_o3_ptr24", "relptr_bst_from_bytes", "malloc_ptr_24b_deserialize", "clang_o3_native", "ref_ptr_bst_from_bytes", "bst_from_bytes_256", ptr_bst_logical_bytes, ptr_bst_alloc_bytes, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS);

    const uint32_t BST_LKP_ITERS = 30u;
    INIT_ENTRY(E_BST_LKP_NOBLE,     "relptr_bst_lookup_noble", "relptr_bst_lookup", "relptr_12b_pool", "noble_regalloc", "noble_relptr_bst_exec", "bst_lookup_10k", GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_LKP_ITERS);
    INIT_ENTRY(E_BST_LKP_O2_RELPTR, "relptr_bst_lookup_clang_o2_relptr", "relptr_bst_lookup", "relptr_12b_pool", "clang_o2", "ref_relptr_bst_exec", "bst_lookup_10k", GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_LKP_ITERS);
    INIT_ENTRY(E_BST_LKP_O3_RELPTR, "relptr_bst_lookup_clang_o3_relptr", "relptr_bst_lookup", "relptr_12b_pool", "clang_o3_native", "ref_relptr_bst_exec", "bst_lookup_10k", GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_LKP_ITERS);
    INIT_ENTRY(E_BST_LKP_O2_PTR,    "relptr_bst_lookup_clang_o2_ptr24", "relptr_bst_lookup", "malloc_ptr_24b", "clang_o2", "ref_ptr_bst_lookup", "bst_lookup_10k", ptr_bst_logical_bytes, ptr_bst_alloc_bytes, GOOSE_BST_SERIALIZED_BYTES, BST_LKP_ITERS);
    INIT_ENTRY(E_BST_LKP_O3_PTR,    "relptr_bst_lookup_clang_o3_ptr24", "relptr_bst_lookup", "malloc_ptr_24b", "clang_o3_native", "ref_ptr_bst_lookup", "bst_lookup_10k", ptr_bst_logical_bytes, ptr_bst_alloc_bytes, GOOSE_BST_SERIALIZED_BYTES, BST_LKP_ITERS);

    const uint64_t CSR_MEM_TOTAL = (uint64_t)GOOSE_CSR_SERIALIZED_BYTES + (uint64_t)GOOSE_CSR_WORK_BYTES;
    const uint32_t CSR_VAL_ITERS = 300u;
    INIT_ENTRY(E_CSR_VAL_NOBLE, "csr_validate_noble", "csr_validate", "ingress_validate", "noble_regalloc", "noble_csr_validate", "csr_validate_1k_4k", GOOSE_CSR_SERIALIZED_BYTES, GOOSE_CSR_SERIALIZED_BYTES, GOOSE_CSR_SERIALIZED_BYTES, CSR_VAL_ITERS);
    INIT_ENTRY(E_CSR_VAL_O2,    "csr_validate_clang_o2", "csr_validate", "ingress_validate", "clang_o2", "ref_csr_validate", "csr_validate_1k_4k", GOOSE_CSR_SERIALIZED_BYTES, GOOSE_CSR_SERIALIZED_BYTES, GOOSE_CSR_SERIALIZED_BYTES, CSR_VAL_ITERS);
    INIT_ENTRY(E_CSR_VAL_O3,    "csr_validate_clang_o3", "csr_validate", "ingress_validate", "clang_o3_native", "ref_csr_validate", "csr_validate_1k_4k", GOOSE_CSR_SERIALIZED_BYTES, GOOSE_CSR_SERIALIZED_BYTES, GOOSE_CSR_SERIALIZED_BYTES, CSR_VAL_ITERS);

    const uint32_t CSR_BFS_ITERS = 150u;
    INIT_ENTRY(E_CSR_BFS_NOBLE_CF,  "csr_bfs_noble_checkfree", "csr_bfs", "checkfree_bfs", "noble_regalloc", "noble_csr_bfs_checkfree", "csr_bfs_1k_4k", CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_BFS_ITERS);
    INIT_ENTRY(E_CSR_BFS_NOBLE_CHK, "csr_bfs_noble_checked",   "csr_bfs", "checked_bfs",   "noble_regalloc", "noble_csr_bfs_checked",   "csr_bfs_1k_4k", CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_BFS_ITERS);
    INIT_ENTRY(E_CSR_BFS_O2_CF,     "csr_bfs_clang_o2_checkfree", "csr_bfs", "checkfree_bfs", "clang_o2", "ref_csr_bfs_checkfree", "csr_bfs_1k_4k", CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_BFS_ITERS);
    INIT_ENTRY(E_CSR_BFS_O2_CHK,    "csr_bfs_clang_o2_checked",   "csr_bfs", "checked_bfs",   "clang_o2", "ref_csr_bfs_checked",   "csr_bfs_1k_4k", CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_BFS_ITERS);
    INIT_ENTRY(E_CSR_BFS_O3_CF,     "csr_bfs_clang_o3_checkfree", "csr_bfs", "checkfree_bfs", "clang_o3_native", "ref_csr_bfs_checkfree", "csr_bfs_1k_4k", CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_BFS_ITERS);
    INIT_ENTRY(E_CSR_BFS_O3_CHK,    "csr_bfs_clang_o3_checked",   "csr_bfs", "checked_bfs",   "clang_o3_native", "ref_csr_bfs_checked",   "csr_bfs_1k_4k", CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_MEM_TOTAL, CSR_BFS_ITERS);

    #undef INIT_ENTRY

    /* ---- Group 1: records_var (7-way interleaved round-robin) ---- */
    {
        goose_kernel_fn_t fns[7] = {
            fn_noble_records_var, fn_o2_rec_packed, fn_o3_rec_packed,
            fn_o2_rec_padded, fn_o3_rec_padded, fn_o2_rec_heap, fn_o3_rec_heap
        };
        uint8_t *b0s[7] = {
            rec_stream, rec_stream, rec_stream,
            (uint8_t *)rec_padded, (uint8_t *)rec_padded,
            (uint8_t *)rec_heap_ptrs, (uint8_t *)rec_heap_ptrs
        };
        int64_t a3s[7] = {
            (int64_t)rec_stream_len, (int64_t)rec_stream_len, (int64_t)rec_stream_len,
            (int64_t)rec_padded_bytes, (int64_t)rec_padded_bytes, 0, 0
        };
        for (uint32_t w = 0; w < warmups; w++) {
            for (int k = 0; k < 7; k++) {
                (void)run_std_batch(fns[k], b0s[k], rec_out_c, GOOSE_RECORDS_COUNT, a3s[k], REC_ITERS, &sink);
            }
        }
        for (uint32_t s = 0; s < samples; s++) {
            for (uint32_t slot = 0; slot < 7u; slot++) {
                uint32_t k = (s + slot) % 7u;
                uint64_t dt = run_std_batch(fns[k], b0s[k], rec_out_c, GOOSE_RECORDS_COUNT, a3s[k], REC_ITERS, &sink);
                int idx = E_REC_NOBLE_PACKED + (int)k;
                bt_buf[idx][s] = dt;
                ns_buf[idx][s] = (double)dt / (double)REC_ITERS;
            }
        }
    }

    /* ---- Group 2: relptr_bst_insert (5-way interleaved round-robin) ---- */
    {
        PtrBstHandle *tmp_handles = (PtrBstHandle *)calloc(BST_INS_ITERS, sizeof(PtrBstHandle));
        if (!tmp_handles) return 2;
        for (uint32_t w = 0; w < warmups; w++) {
            (void)run_std_batch(fn_noble_relptr_bst, bst_pool_n, bst_keys_io, GOOSE_BST_OP_INSERT, GOOSE_BST_NODE_COUNT, BST_INS_ITERS, &sink);
            (void)run_std_batch(fn_o2_relptr_bst, bst_pool_o2, bst_keys_io, GOOSE_BST_OP_INSERT, GOOSE_BST_NODE_COUNT, BST_INS_ITERS, &sink);
            (void)run_std_batch(fn_o3_relptr_bst, bst_pool_o3, bst_keys_io, GOOSE_BST_OP_INSERT, GOOSE_BST_NODE_COUNT, BST_INS_ITERS, &sink);
            (void)run_ptr_bst_alloc_batch(fn_o2_ptr_insert, fn_o2_ptr_destroy, tmp_handles, bst_keys_io, GOOSE_BST_NODE_COUNT, 0, BST_INS_ITERS, &sink);
            (void)run_ptr_bst_alloc_batch(fn_o3_ptr_insert, fn_o3_ptr_destroy, tmp_handles, bst_keys_io, GOOSE_BST_NODE_COUNT, 0, BST_INS_ITERS, &sink);
        }
        for (uint32_t s = 0; s < samples; s++) {
            for (uint32_t slot = 0; slot < 5u; slot++) {
                uint32_t k = (s + slot) % 5u;
                uint64_t dt = 0u;
                if (k == 0u) dt = run_std_batch(fn_noble_relptr_bst, bst_pool_n, bst_keys_io, GOOSE_BST_OP_INSERT, GOOSE_BST_NODE_COUNT, BST_INS_ITERS, &sink);
                else if (k == 1u) dt = run_std_batch(fn_o2_relptr_bst, bst_pool_o2, bst_keys_io, GOOSE_BST_OP_INSERT, GOOSE_BST_NODE_COUNT, BST_INS_ITERS, &sink);
                else if (k == 2u) dt = run_std_batch(fn_o3_relptr_bst, bst_pool_o3, bst_keys_io, GOOSE_BST_OP_INSERT, GOOSE_BST_NODE_COUNT, BST_INS_ITERS, &sink);
                else if (k == 3u) dt = run_ptr_bst_alloc_batch(fn_o2_ptr_insert, fn_o2_ptr_destroy, tmp_handles, bst_keys_io, GOOSE_BST_NODE_COUNT, 0, BST_INS_ITERS, &sink);
                else dt = run_ptr_bst_alloc_batch(fn_o3_ptr_insert, fn_o3_ptr_destroy, tmp_handles, bst_keys_io, GOOSE_BST_NODE_COUNT, 0, BST_INS_ITERS, &sink);
                int idx = E_BST_INS_NOBLE + (int)k;
                bt_buf[idx][s] = dt;
                ns_buf[idx][s] = (double)dt / (double)BST_INS_ITERS;
            }
        }
        free(tmp_handles);
    }

    /* ---- Group 3: relptr_bst_from_bytes (5-way interleaved round-robin) ---- */
    {
        PtrBstHandle *tmp_handles = (PtrBstHandle *)calloc(BST_FB_ITERS, sizeof(PtrBstHandle));
        if (!tmp_handles) return 2;
        for (uint32_t w = 0; w < warmups; w++) {
            (void)run_std_batch(fn_noble_relptr_bst, reloc_n, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS, &sink);
            (void)run_std_batch(fn_o2_relptr_bst, reloc_o2, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS, &sink);
            (void)run_std_batch(fn_o3_relptr_bst, reloc_o3, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS, &sink);
            (void)run_ptr_bst_alloc_batch(fn_o2_ptr_from_bytes, fn_o2_ptr_destroy, tmp_handles, reloc_o2, GOOSE_BST_SERIALIZED_BYTES, 0, BST_FB_ITERS, &sink);
            (void)run_ptr_bst_alloc_batch(fn_o3_ptr_from_bytes, fn_o3_ptr_destroy, tmp_handles, reloc_o3, GOOSE_BST_SERIALIZED_BYTES, 0, BST_FB_ITERS, &sink);
        }
        for (uint32_t s = 0; s < samples; s++) {
            for (uint32_t slot = 0; slot < 5u; slot++) {
                uint32_t k = (s + slot) % 5u;
                uint64_t dt = 0u;
                if (k == 0u) dt = run_std_batch(fn_noble_relptr_bst, reloc_n, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS, &sink);
                else if (k == 1u) dt = run_std_batch(fn_o2_relptr_bst, reloc_o2, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS, &sink);
                else if (k == 2u) dt = run_std_batch(fn_o3_relptr_bst, reloc_o3, bst_keys_io, GOOSE_BST_OP_FROM_BYTES, GOOSE_BST_SERIALIZED_BYTES, BST_FB_ITERS, &sink);
                else if (k == 3u) dt = run_ptr_bst_alloc_batch(fn_o2_ptr_from_bytes, fn_o2_ptr_destroy, tmp_handles, reloc_o2, GOOSE_BST_SERIALIZED_BYTES, 0, BST_FB_ITERS, &sink);
                else dt = run_ptr_bst_alloc_batch(fn_o3_ptr_from_bytes, fn_o3_ptr_destroy, tmp_handles, reloc_o3, GOOSE_BST_SERIALIZED_BYTES, 0, BST_FB_ITERS, &sink);
                int idx = E_BST_FB_NOBLE + (int)k;
                bt_buf[idx][s] = dt;
                ns_buf[idx][s] = (double)dt / (double)BST_FB_ITERS;
            }
        }
        free(tmp_handles);
    }

    /* ---- Group 4: relptr_bst_lookup (5-way interleaved round-robin) ---- */
    {
        for (uint32_t w = 0; w < warmups; w++) {
            (void)run_std_batch(fn_noble_relptr_bst, reloc_n, bst_queries_io_n, GOOSE_BST_OP_LOOKUP, GOOSE_BST_QUERY_COUNT, BST_LKP_ITERS, &sink);
            (void)run_std_batch(fn_o2_relptr_bst, reloc_o2, bst_queries_io_c, GOOSE_BST_OP_LOOKUP, GOOSE_BST_QUERY_COUNT, BST_LKP_ITERS, &sink);
            (void)run_std_batch(fn_o3_relptr_bst, reloc_o3, bst_queries_io_c, GOOSE_BST_OP_LOOKUP, GOOSE_BST_QUERY_COUNT, BST_LKP_ITERS, &sink);
            (void)run_std_batch(fn_o2_ptr_lookup, (uint8_t *)&ptr_h_o2, bst_queries_io_c, GOOSE_BST_QUERY_COUNT, 0, BST_LKP_ITERS, &sink);
            (void)run_std_batch(fn_o3_ptr_lookup, (uint8_t *)&ptr_h_o3, bst_queries_io_c, GOOSE_BST_QUERY_COUNT, 0, BST_LKP_ITERS, &sink);
        }
        for (uint32_t s = 0; s < samples; s++) {
            for (uint32_t slot = 0; slot < 5u; slot++) {
                uint32_t k = (s + slot) % 5u;
                uint64_t dt = 0u;
                if (k == 0u) dt = run_std_batch(fn_noble_relptr_bst, reloc_n, bst_queries_io_n, GOOSE_BST_OP_LOOKUP, GOOSE_BST_QUERY_COUNT, BST_LKP_ITERS, &sink);
                else if (k == 1u) dt = run_std_batch(fn_o2_relptr_bst, reloc_o2, bst_queries_io_c, GOOSE_BST_OP_LOOKUP, GOOSE_BST_QUERY_COUNT, BST_LKP_ITERS, &sink);
                else if (k == 2u) dt = run_std_batch(fn_o3_relptr_bst, reloc_o3, bst_queries_io_c, GOOSE_BST_OP_LOOKUP, GOOSE_BST_QUERY_COUNT, BST_LKP_ITERS, &sink);
                else if (k == 3u) dt = run_std_batch(fn_o2_ptr_lookup, (uint8_t *)&ptr_h_o2, bst_queries_io_c, GOOSE_BST_QUERY_COUNT, 0, BST_LKP_ITERS, &sink);
                else dt = run_std_batch(fn_o3_ptr_lookup, (uint8_t *)&ptr_h_o3, bst_queries_io_c, GOOSE_BST_QUERY_COUNT, 0, BST_LKP_ITERS, &sink);
                int idx = E_BST_LKP_NOBLE + (int)k;
                bt_buf[idx][s] = dt;
                ns_buf[idx][s] = (double)dt / (double)BST_LKP_ITERS;
            }
        }
    }

    /* ---- Group 5: csr_validate (3-way interleaved round-robin) ---- */
    {
        goose_kernel_fn_t fns[3] = { fn_noble_csr_validate, fn_o2_csr_validate, fn_o3_csr_validate };
        for (uint32_t w = 0; w < warmups; w++) {
            for (int k = 0; k < 3; k++) {
                (void)run_std_batch(fns[k], csr_buf, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0, CSR_VAL_ITERS, &sink);
            }
        }
        for (uint32_t s = 0; s < samples; s++) {
            for (uint32_t slot = 0; slot < 3u; slot++) {
                uint32_t k = (s + slot) % 3u;
                uint64_t dt = run_std_batch(fns[k], csr_buf, csr_val_out, GOOSE_CSR_SERIALIZED_BYTES, 0, CSR_VAL_ITERS, &sink);
                int idx = E_CSR_VAL_NOBLE + (int)k;
                bt_buf[idx][s] = dt;
                ns_buf[idx][s] = (double)dt / (double)CSR_VAL_ITERS;
            }
        }
    }

    /* ---- Group 6: csr_bfs (6-way interleaved round-robin: checkfree vs checked) ---- */
    {
        goose_kernel_fn_t fns[6] = {
            fn_noble_csr_checkfree, fn_noble_csr_checked,
            fn_o2_csr_checkfree, fn_o2_csr_checked,
            fn_o3_csr_checkfree, fn_o3_csr_checked
        };
        int64_t a3s[6] = {
            0, GOOSE_CSR_SERIALIZED_BYTES,
            0, GOOSE_CSR_SERIALIZED_BYTES,
            0, GOOSE_CSR_SERIALIZED_BYTES
        };
        for (uint32_t w = 0; w < warmups; w++) {
            for (int k = 0; k < 6; k++) {
                (void)run_std_batch(fns[k], csr_buf, csr_work_c, 0, a3s[k], CSR_BFS_ITERS, &sink);
            }
        }
        for (uint32_t s = 0; s < samples; s++) {
            for (uint32_t slot = 0; slot < 6u; slot++) {
                uint32_t k = (s + slot) % 6u;
                uint64_t dt = run_std_batch(fns[k], csr_buf, csr_work_c, 0, a3s[k], CSR_BFS_ITERS, &sink);
                int idx = E_CSR_BFS_NOBLE_CF + (int)k;
                bt_buf[idx][s] = dt;
                ns_buf[idx][s] = (double)dt / (double)CSR_BFS_ITERS;
            }
        }
    }

    for (int i = 0; i < ENTRY_COUNT; i++) {
        compute_stats(&entries[i].stats, ns_buf[i], bt_buf[i], samples);
    }

    int all_equiv_ok = (total_equiv_mismatches == 0u && total_equiv_checks > 0u);
    int all_tamper_ok = (total_tamper_checks > 0u && total_tamper_rejected == total_tamper_checks);
    int passed = all_equiv_ok && all_tamper_ok;

    printf("{\n");
    printf("  \"schema\": \"noble-goose-flat-bench-raw/v1\",\n");
    printf("  \"passed\": %s,\n", passed ? "true" : "false");
    printf("  \"cache_state\": \"warm\",\n");
    printf("  \"clock_source\": \"CLOCK_MONOTONIC_RAW\",\n");
    printf("  \"sampling_policy\": \"interleaved_round_robin_per_workload_group\",\n");
    printf("  \"pinned_cpu\": %d,\n", pin_cpu);
    printf("  \"warmup_batches\": %u,\n", warmups);
    printf("  \"timed_samples\": %u,\n", samples);
    printf("  \"all_bit_equiv\": %s,\n", all_equiv_ok ? "true" : "false");
    printf("  \"equivalence_checks\": %" PRIu64 ",\n", total_equiv_checks);
    printf("  \"equivalence_mismatches\": %" PRIu64 ",\n", total_equiv_mismatches);
    printf("  \"all_tamper_rejected\": %s,\n", all_tamper_ok ? "true" : "false");
    printf("  \"tamper_checks\": %" PRIu64 ",\n", total_tamper_checks);
    printf("  \"tamper_rejected\": %" PRIu64 ",\n", total_tamper_rejected);
    printf("  \"sink_checksum\": %" PRIu64 ",\n", sink);
    printf("  \"workload_metadata\": {\n");
    printf("    \"records_var\": {\n");
    printf("      \"record_count\": %u,\n", GOOSE_RECORDS_COUNT);
    printf("      \"dot_count\": %" PRIu64 ",\n", dot_count);
    printf("      \"circle_count\": %" PRIu64 ",\n", circle_count);
    printf("      \"rect_count\": %" PRIu64 ",\n", rect_count);
    printf("      \"packed_stream_bytes\": %zu,\n", rec_stream_len);
    printf("      \"padded_24b_bytes\": %" PRIu64 ",\n", rec_padded_bytes);
    printf("      \"heap_ptr_logical_bytes\": %" PRIu64 ",\n", rec_heap_logical_bytes);
    printf("      \"heap_ptr_alloc_bytes\": %" PRIu64 ",\n", rec_heap_alloc_bytes);
    printf("      \"avg_packed_bytes_per_record\": %.3f\n", (double)rec_stream_len / (double)GOOSE_RECORDS_COUNT);
    printf("    },\n");
    printf("    \"relptr_bst\": {\n");
    printf("      \"node_count\": %u,\n", GOOSE_BST_NODE_COUNT);
    printf("      \"query_count\": %u,\n", GOOSE_BST_QUERY_COUNT);
    printf("      \"bst_max_depth\": %u,\n", bst_max_depth);
    printf("      \"relptr_serialized_bytes\": %u,\n", GOOSE_BST_SERIALIZED_BYTES);
    printf("      \"ptr_bst_logical_bytes\": %" PRIu64 ",\n", ptr_bst_logical_bytes);
    printf("      \"ptr_bst_alloc_bytes\": %" PRIu64 ",\n", ptr_bst_alloc_bytes);
    printf("      \"zero_copy_relocation_verified\": true,\n");
    printf("      \"noble_bounded_for_disclosure\": \"StoreWorld .nssa uses total counted for-loops (zero while/break), so Noble BST lookup executes bst_max_depth bounded iterations with zero memory loads after match/miss.\"\n");
    printf("    },\n");
    printf("    \"csr_bfs\": {\n");
    printf("      \"num_nodes\": %u,\n", GOOSE_CSR_NUM_NODES);
    printf("      \"num_edges\": %u,\n", GOOSE_CSR_NUM_EDGES);
    printf("      \"csr_serialized_bytes\": %u,\n", GOOSE_CSR_SERIALIZED_BYTES);
    printf("      \"work_buffer_bytes\": %u,\n", GOOSE_CSR_WORK_BYTES);
    printf("      \"total_working_set_bytes\": %" PRIu64 "\n", CSR_MEM_TOTAL);
    printf("    }\n");
    printf("  },\n");
    printf("  \"entries\": [\n");
    for (int i = 0; i < ENTRY_COUNT; i++) {
        print_entry_json(&entries[i], i + 1 == ENTRY_COUNT);
    }
    printf("  ]\n");
    printf("}\n");

    /* Clean up */
    (void)fn_o2_ptr_destroy((uint8_t *)&ptr_h_o2, NULL, 0, 0);
    (void)fn_o3_ptr_destroy((uint8_t *)&ptr_h_o3, NULL, 0, 0);
    for (int i = 0; i < ENTRY_COUNT; i++) {
        free_stats(&entries[i].stats);
        free(ns_buf[i]);
        free(bt_buf[i]);
    }
    for (uint32_t i = 0; i < GOOSE_RECORDS_COUNT; i++) {
        free(rec_heap_ptrs[i]);
    }
    free(rec_heap_ptrs);
    free(perm);
    free(rec_stream);
    free(rec_padded);
    free(rec_out_n);
    free(rec_out_c);
    free(bst_pool_n);
    free(bst_pool_o2);
    free(bst_pool_o3);
    free(bst_reloc_n);
    free(bst_reloc_o2);
    free(bst_reloc_o3);
    free(bst_keys_io);
    free(bst_queries_io_n);
    free(bst_queries_io_c);
    free(csr_buf);
    free(csr_work_n);
    free(csr_work_c);
    free(csr_val_out);
    dlclose(h_noble);
    dlclose(h_o2);
    dlclose(h_o3);
    return passed ? 0 : 1;
}
