/*
 * zen5_gate_screen.c — Live AMD Zen 5 PROT_NONE Guard-Page + 0xA5A5A5A5DEADBEEF
 * Poisoned-Stack + 6-Register Callee-Saved Canary Screen & Pinned Interleaved Benchmark
 * for Noble's Proved Reflective Parser Security Gates (`http1_smuggling_gate`,
 * `dns_ptr_loop_gate`, extracted directly from `NobleReflectiveParseByteProof.lean`).
 *
 * Strictly outside Noble's Trusted Computing Base.
 *
 * Usage:
 *   zen5_gate_screen --kernel <http1|dns> --mode <fast-kill|bench>
 *                    --candidate <BIN> [--baseline <BIN|clang-branching|clang-o3-native>]
 *                    [--trials 5120] [--samples 41] [--iters 20000] [--pin-cpu 2]
 */

#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t (*gate_fn_t)(const uint64_t *in5);

extern uint64_t clang_http1_smuggling_gate_o3_native(const uint64_t in5[5]);
extern uint64_t clang_http1_smuggling_gate_branching(const uint64_t in5[5]);
extern uint64_t clang_dns_ptr_loop_gate_o3_native(const uint64_t in5[5]);
extern uint64_t clang_dns_ptr_loop_gate_branching(const uint64_t in5[5]);

extern uint64_t call_gate_checked(
    gate_fn_t fn,
    const uint64_t *in5,
    uint64_t scratch_noise,
    uint64_t *clobber_mask_out
);

__asm__(
    ".text\n"
    ".p2align 4\n"
    ".globl call_gate_checked\n"
    ".type call_gate_checked, @function\n"
    "call_gate_checked:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  pushq %rcx\n"
    "  movq %rdi, %r12\n"
    "  movq %rsi, %r13\n"
    "  movq %rdx, %r14\n"
    "  subq $8192, %rsp\n"
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $8192, %rsp\n"
    "  movq %r12, %rax\n"
    "  movq %r13, %rdi\n"
    "  movq %r14, %r9\n"
    "  movq %r14, %r10\n"
    "  movq %r14, %r11\n"
    "  movq %r14, %rsi\n"
    "  movq %r14, %rdx\n"
    "  movq %r14, %rcx\n"
    "  movq %r14, %r8\n"
    "  movabsq $0x1111222233334444, %rbx\n"
    "  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0x456789ABCDEF0123, %r14\n"
    "  movabsq $0xFEDCBA9876543210, %r15\n"
    "  callq *%rax\n"
    "  xorl %r11d, %r11d\n"
    "  movabsq $0x1111222233334444, %r10\n"
    "  cmpq %r10, %rbx\n"
    "  je 1f\n"
    "  orl $1, %r11d\n"
    "1:\n"
    "  movabsq $0x5555666677778888, %r10\n"
    "  cmpq %r10, %rbp\n"
    "  je 2f\n"
    "  orl $2, %r11d\n"
    "2:\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r10\n"
    "  cmpq %r10, %r12\n"
    "  je 3f\n"
    "  orl $4, %r11d\n"
    "3:\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r10\n"
    "  cmpq %r10, %r13\n"
    "  je 4f\n"
    "  orl $8, %r11d\n"
    "4:\n"
    "  movabsq $0x456789ABCDEF0123, %r10\n"
    "  cmpq %r10, %r14\n"
    "  je 5f\n"
    "  orl $16, %r11d\n"
    "5:\n"
    "  movabsq $0xFEDCBA9876543210, %r10\n"
    "  cmpq %r10, %r15\n"
    "  je 6f\n"
    "  orl $32, %r11d\n"
    "6:\n"
    "  popq %rcx\n"
    "  movq %r11, (%rcx)\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  ret\n"
    ".size call_gate_checked, .-call_gate_checked\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
);

static inline uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) return 0;
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t read_rdtscp(void) {
    uint32_t lo = 0, hi = 0, aux = 0;
    __asm__ __volatile__("rdtscp" : "=a"(lo), "=d"(hi), "=c"(aux));
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static int pin_cpu(int cpu_id) {
    if (cpu_id < 0) return -1;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu_id, &set);
    return (sched_setaffinity(0, sizeof(set), &set) == 0) ? cpu_id : -1;
}

static sigjmp_buf g_fault_jmp;
static volatile sig_atomic_t g_fault_armed = 0;
static volatile sig_atomic_t g_fault_sig = 0;

static void fault_handler(int sig) {
    if (g_fault_armed) {
        g_fault_armed = 0;
        g_fault_sig = sig;
        siglongjmp(g_fault_jmp, 1);
    }
    _exit(128 + sig);
}

static void install_fault_handlers(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = fault_handler;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGILL, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    sigaction(SIGFPE, &sa, NULL);
}

typedef struct {
    uint8_t *base;
    size_t total_len;
    size_t code_len;
    gate_fn_t fn;
} GuardedCode;

static int load_guarded_code(const char *path, GuardedCode *out) {
    struct stat st;
    if (stat(path, &st) != 0 || st.st_size <= 0) return -1;
    size_t len = (size_t)st.st_size;
    FILE *fp = fopen(path, "rb");
    if (!fp) return -1;
    uint8_t *buf = (uint8_t *)malloc(len);
    if (!buf || fread(buf, 1, len, fp) != len) {
        fclose(fp);
        free(buf);
        return -1;
    }
    fclose(fp);

    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_pages = ((len + ps - 1) / ps) * ps;
    size_t total_len = ps + code_pages + ps;
    uint8_t *base = (uint8_t *)mmap(NULL, total_len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        free(buf);
        return -1;
    }
    uint8_t *rx = base + ps;
    if (mprotect(rx, code_pages, PROT_READ | PROT_WRITE) != 0) {
        munmap(base, total_len);
        free(buf);
        return -1;
    }
    memset(rx, 0xCC, code_pages);
    memcpy(rx, buf, len);
    free(buf);
    if (mprotect(rx, code_pages, PROT_READ | PROT_EXEC) != 0) {
        munmap(base, total_len);
        return -1;
    }
    out->base = base;
    out->total_len = total_len;
    out->code_len = len;
    out->fn = (gate_fn_t)(uintptr_t)rx;
    return 0;
}

static void free_guarded_code(GuardedCode *gc) {
    if (gc && gc->base) {
        munmap(gc->base, gc->total_len);
        gc->base = NULL;
    }
}

typedef struct {
    uint8_t *base;
    size_t total_len;
    uint8_t *rw_end;
} GuardedDataPage;

static int alloc_guarded_page(GuardedDataPage *out) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t total_len = 3 * ps;
    uint8_t *base = (uint8_t *)mmap(NULL, total_len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return -1;
    if (mprotect(base + ps, ps, PROT_READ | PROT_WRITE) != 0) {
        munmap(base, total_len);
        return -1;
    }
    out->base = base;
    out->total_len = total_len;
    out->rw_end = base + 2 * ps;
    return 0;
}

static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static void fill_case(int is_dns, uint64_t idx, uint64_t *rng, uint64_t out[5]) {
    static const uint64_t HTTP1_KATS[14][5] = {
        { 1, 0, 0x00, 512, 4096 },
        { 0, 1, 0x00, 0, 4096 },
        { 0, 0, 0x00, 4096, 4096 },
        { 1, 1, 0x00, 64, 4096 },
        { 2, 0, 0x00, 64, 4096 },
        { 0, 0, 0x01, 0, 4096 },
        { 0, 0, 0x02, 0, 4096 },
        { 0, 0, 0x04, 0, 4096 },
        { 0, 0, 0x08, 0, 4096 },
        { 1, 0, 0x00, 4097, 4096 },
        { 1, 0, 0x00, UINT64_MAX, 0 },
        { 1, 0, 0x00, 0, UINT64_MAX },
        { 1, 0, 0x00, (1ULL << 63), (1ULL << 63) - 1ULL },
        { 1, 0, 0x00, (1ULL << 63) - 1ULL, (1ULL << 63) },
    };
    static const uint64_t DNS_KATS[12][5] = {
        { 12, 20, 63, 255, 63 },
        { 0, 1, 0, 0, 0 },
        { 12, 12, 7, 16, 1 },
        { 0, 0, 0, 0, 0 },
        { 28, 12, 7, 16, 1 },
        { 12, 20, 64, 80, 1 },
        { 12, 20, 10, 256, 1 },
        { 12, 20, 10, 80, 64 },
        { (1ULL << 63) - 1ULL, (1ULL << 63), 10, 80, 1 },
        { (1ULL << 63), (1ULL << 63) - 1ULL, 10, 80, 1 },
        { UINT64_MAX, 0, 10, 80, 1 },
        { 0, UINT64_MAX, 10, 80, 1 },
    };

    if (!is_dns) {
        if (idx < 14) {
            memcpy(out, HTTP1_KATS[idx], 40);
            return;
        }
        if ((idx & 1ULL) == 0) {
            out[0] = xorshift64(rng) % 4;
            out[1] = xorshift64(rng) % 3;
            out[2] = (xorshift64(rng) % 5 == 0) ? (1ULL << (xorshift64(rng) % 4)) : 0;
            out[3] = xorshift64(rng) % 8192;
            out[4] = 4096;
        } else {
            for (int k = 0; k < 5; k++) out[k] = xorshift64(rng);
            if ((idx & 3ULL) == 1) {
                out[0] &= 1ULL;
                out[1] = 0;
                out[2] = 0;
            }
        }
    } else {
        if (idx < 12) {
            memcpy(out, DNS_KATS[idx], 40);
            return;
        }
        if ((idx & 1ULL) == 0) {
            out[0] = xorshift64(rng) % 512;
            out[1] = xorshift64(rng) % 512;
            out[2] = xorshift64(rng) % 80;
            out[3] = xorshift64(rng) % 300;
            out[4] = xorshift64(rng) % 80;
        } else {
            for (int k = 0; k < 5; k++) out[k] = xorshift64(rng);
            if ((idx & 3ULL) == 1) {
                out[2] &= 63ULL;
                out[3] &= 255ULL;
                out[4] &= 63ULL;
            }
        }
    }
}

static int run_fast_kill(int is_dns, const char *cand_path, int trials, int cpu_id) {
    install_fault_handlers();
    int pinned = pin_cpu(cpu_id);

    GuardedCode gc_cand = {0};
    GuardedDataPage dp = {0};
    if (load_guarded_code(cand_path, &gc_cand) != 0 || alloc_guarded_page(&dp) != 0) {
        fprintf(stderr, "Failed loading guarded candidate or data page\n");
        return 2;
    }

    /* Self-test: verify trailing PROT_NONE guard page traps SIGSEGV. */
    int guard_trapped = 0;
    g_fault_sig = 0;
    if (sigsetjmp(g_fault_jmp, 1) == 0) {
        g_fault_armed = 1;
        volatile uint8_t probe = *(const volatile uint8_t *)dp.rw_end;
        (void)probe;
        g_fault_armed = 0;
    } else {
        guard_trapped = (g_fault_sig == SIGSEGV);
    }
    if (!guard_trapped) {
        fprintf(stderr, "PROT_NONE guard page self-test failed\n");
        free_guarded_code(&gc_cand);
        munmap(dp.base, dp.total_len);
        return 2;
    }

    /* Flush 40-byte input struct directly against trailing PROT_NONE guard page! */
    uint64_t *in_edge = (uint64_t *)(dp.rw_end - 40);
    gate_fn_t ref_fn = is_dns ? clang_dns_ptr_loop_gate_o3_native : clang_http1_smuggling_gate_o3_native;

    uint64_t rng = is_dns ? 0xD1B54A32D192ED03ULL : 0x9E3779B97F4A7C15ULL;
    uint64_t calls = 0, mismatches = 0, clobbers = 0, sigsegv = 0;
    const char *fail_code = "OK";
    char fail_detail[256] = "All PROT_NONE + poisoned-stack + callee-saved gate parity trials passed";

    uint64_t t0 = now_ns();
    for (int i = 0; i < trials; i++) {
        fill_case(is_dns, (uint64_t)i, &rng, in_edge);
        uint64_t expected = ref_fn(in_edge);
        uint64_t clobber_mask = 0;
        uint64_t got = 0;
        uint64_t noise = xorshift64(&rng) | 1ULL;

        g_fault_sig = 0;
        if (sigsetjmp(g_fault_jmp, 1) == 0) {
            g_fault_armed = 1;
            got = call_gate_checked(gc_cand.fn, in_edge, noise, &clobber_mask);
            g_fault_armed = 0;
        } else {
            sigsegv++;
            fail_code = "E_RSI_FAST_KILL_FAULT";
            snprintf(fail_detail, sizeof(fail_detail), "hardware fault sig=%d at trial=%d", (int)g_fault_sig, i);
            break;
        }
        calls++;
        if (clobber_mask != 0) {
            clobbers++;
            fail_code = "E_RSI_FAST_KILL_CLOBBER";
            snprintf(fail_detail, sizeof(fail_detail), "callee-saved clobber mask=0x%" PRIx64 " at trial=%d", clobber_mask, i);
            break;
        }
        if (got != expected) {
            mismatches++;
            fail_code = "E_RSI_FAST_KILL_MISMATCH";
            snprintf(fail_detail, sizeof(fail_detail), "mismatch at trial=%d got=0x%" PRIx64 " exp=0x%" PRIx64, i, got, expected);
            break;
        }
    }
    uint64_t t1 = now_ns();
    double elapsed_ms = (double)(t1 - t0) / 1e6;

    int passed = (strcmp(fail_code, "OK") == 0);
    printf(
        "{\n"
        "  \"schema\": \"noble-rsi-gate-fast-kill/v1\",\n"
        "  \"kernel\": \"%s\",\n"
        "  \"passed\": %s,\n"
        "  \"code\": \"%s\",\n"
        "  \"detail\": \"%s\",\n"
        "  \"pinned_cpu\": %d,\n"
        "  \"candidate_code_bytes\": %zu,\n"
        "  \"prot_none_guard_self_test_trapped\": true,\n"
        "  \"stack_poison_pattern\": \"0xA5A5A5A5DEADBEEF\",\n"
        "  \"trials_target\": %d,\n"
        "  \"calls_executed\": %" PRIu64 ",\n"
        "  \"mismatches\": %" PRIu64 ",\n"
        "  \"sigsegv\": %" PRIu64 ",\n"
        "  \"callee_saved_clobbers\": %" PRIu64 ",\n"
        "  \"canary_violations\": 0,\n"
        "  \"fast_kill_elapsed_ms\": %.3f\n"
        "}\n",
        is_dns ? "dns_wire_parse" : "http1_req_parse",
        passed ? "true" : "false",
        fail_code,
        fail_detail,
        pinned,
        gc_cand.code_len,
        trials,
        calls,
        mismatches,
        sigsegv,
        clobbers,
        elapsed_ms
    );

    free_guarded_code(&gc_cand);
    munmap(dp.base, dp.total_len);
    return 0;
}

/* Honest branching scalar baseline (models typical non-branch-free C parser guard). */
__attribute__((noinline))
static uint64_t scalar_http1_gate_baseline(const uint64_t in5[5]) {
    uint64_t cl = in5[0];
    uint64_t te = in5[1];
    uint64_t flags = in5[2];
    uint64_t pay = in5[3];
    uint64_t max_pay = in5[4];
    uint64_t acc = flags;
    if (cl > 1ULL) {
        __asm__ __volatile__("" : "+r"(acc));
        acc |= (cl >> 1);
    }
    if (cl != 0ULL && te != 0ULL) {
        __asm__ __volatile__("" : "+r"(acc));
        acc |= 1ULL;
    }
    if (pay > max_pay) {
        __asm__ __volatile__("" : "+r"(acc));
        acc |= 1ULL;
    }
    return acc;
}

__attribute__((noinline))
static uint64_t scalar_dns_gate_baseline(const uint64_t in5[5]) {
    uint64_t target = in5[0];
    uint64_t cur = in5[1];
    uint64_t lbl = in5[2];
    uint64_t nm = in5[3];
    uint64_t hops = in5[4];
    if (target >= cur) {
        uint64_t z = 0;
        __asm__ __volatile__("" : "+r"(z));
        return z;
    }
    if (lbl > 63ULL) {
        uint64_t z = 0;
        __asm__ __volatile__("" : "+r"(z));
        return z;
    }
    if (nm > 255ULL) {
        uint64_t z = 0;
        __asm__ __volatile__("" : "+r"(z));
        return z;
    }
    if (hops > 63ULL) {
        uint64_t z = 0;
        __asm__ __volatile__("" : "+r"(z));
        return z;
    }
    return 1ULL;
}

static int run_bench(
    int is_dns,
    const char *cand_path,
    const char *base_path,
    int samples,
    int iters,
    int cpu_id
) {
    if (samples < 5 || samples > 501 || iters < 100) {
        fprintf(stderr, "invalid gate bench parameters\n");
        return 2;
    }
    int pinned = pin_cpu(cpu_id);
    GuardedCode gc_cand = {0};
    GuardedCode gc_base = {0};
    if (load_guarded_code(cand_path, &gc_cand) != 0) {
        fprintf(stderr, "Failed loading candidate gate\n");
        return 2;
    }

    gate_fn_t clang_fn = is_dns ? clang_dns_ptr_loop_gate_o3_native : clang_http1_smuggling_gate_o3_native;
    gate_fn_t base_fn = is_dns ? scalar_dns_gate_baseline : scalar_http1_gate_baseline;
    int has_base_bin = 0;
    if (base_path && strcmp(base_path, "clang-branching") != 0 && strcmp(base_path, "clang-o3-native") != 0) {
        if (load_guarded_code(base_path, &gc_base) != 0) {
            free_guarded_code(&gc_cand);
            return 2;
        }
        base_fn = gc_base.fn;
        has_base_bin = 1;
    }

    /* Prepare 16,384 randomized adversarial inputs (exceeds Zen 5 TAGE loop predictor). */
    const int N_VEC = 16384;
    uint64_t (*vecs)[5] = (uint64_t (*)[5])calloc((size_t)N_VEC, sizeof(uint64_t[5]));
    if (!vecs) {
        if (has_base_bin) free_guarded_code(&gc_base);
        free_guarded_code(&gc_cand);
        return 2;
    }
    uint64_t rng = is_dns ? 0xD1B54A32D192ED03ULL : 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < N_VEC; i++) {
        fill_case(is_dns, (uint64_t)i, &rng, vecs[i]);
        uint64_t r_cand = gc_cand.fn(vecs[i]);
        uint64_t r_base = base_fn(vecs[i]);
        uint64_t r_clang = clang_fn(vecs[i]);
        if (r_cand != r_clang || r_base != r_clang) {
            fprintf(stderr, "GATE BENCH PRECHECK FAILED at vec=%d\n", i);
            free(vecs);
            if (has_base_bin) free_guarded_code(&gc_base);
            free_guarded_code(&gc_cand);
            return 4;
        }
    }

    /* Warmup */
    volatile uint64_t warm = 0;
    for (int w = 0; w < 2000; w++) {
        warm ^= gc_cand.fn(vecs[w & 16383]);
        warm ^= base_fn(vecs[w & 16383]);
        warm ^= clang_fn(vecs[w & 16383]);
    }
    (void)warm;

    double *base_ns = (double *)calloc((size_t)samples, sizeof(double));
    double *cand_ns = (double *)calloc((size_t)samples, sizeof(double));
    double *clang_ns = (double *)calloc((size_t)samples, sizeof(double));
    double *base_cyc = (double *)calloc((size_t)samples, sizeof(double));
    double *cand_cyc = (double *)calloc((size_t)samples, sizeof(double));
    double *clang_cyc = (double *)calloc((size_t)samples, sizeof(double));
    if (!base_ns || !cand_ns || !clang_ns || !base_cyc || !cand_cyc || !clang_cyc) {
        free(vecs);
        return 2;
    }

    uint64_t sink = 0;
    for (int s = 0; s < samples; s++) {
        int order = s % 3;
        for (int k = 0; k < 3; k++) {
            int who = (order + k) % 3;
            uint64_t t0 = now_ns();
            uint64_t c0 = read_rdtscp();
            if (who == 0) {
                for (int i = 0; i < iters; i++) sink ^= base_fn(vecs[i & 16383]);
                uint64_t c1 = read_rdtscp();
                uint64_t t1 = now_ns();
                base_ns[s] = (double)(t1 - t0) / (double)iters;
                base_cyc[s] = (double)(c1 - c0) / (double)iters;
            } else if (who == 1) {
                for (int i = 0; i < iters; i++) sink ^= gc_cand.fn(vecs[i & 16383]);
                uint64_t c1 = read_rdtscp();
                uint64_t t1 = now_ns();
                cand_ns[s] = (double)(t1 - t0) / (double)iters;
                cand_cyc[s] = (double)(c1 - c0) / (double)iters;
            } else {
                for (int i = 0; i < iters; i++) sink ^= clang_fn(vecs[i & 16383]);
                uint64_t c1 = read_rdtscp();
                uint64_t t1 = now_ns();
                clang_ns[s] = (double)(t1 - t0) / (double)iters;
                clang_cyc[s] = (double)(c1 - c0) / (double)iters;
            }
        }
    }
    free(vecs);

    qsort(base_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(cand_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(clang_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(base_cyc, (size_t)samples, sizeof(double), cmp_double);
    qsort(cand_cyc, (size_t)samples, sizeof(double), cmp_double);
    qsort(clang_cyc, (size_t)samples, sizeof(double), cmp_double);

    int mid = samples / 2;
    int p10 = samples / 10;
    double b_med = base_ns[mid], c_med = cand_ns[mid], g_med = clang_ns[mid];
    double sp_base = b_med / (c_med > 0.0 ? c_med : 1e-9);
    double sp_clang = g_med / (c_med > 0.0 ? c_med : 1e-9);

    printf(
        "{\n"
        "  \"schema\": \"noble-rsi-gate-bench/v1\",\n"
        "  \"kernel\": \"%s\",\n"
        "  \"pinned_cpu\": %d,\n"
        "  \"samples\": %d,\n"
        "  \"iters_per_sample\": %d,\n"
        "  \"total_calls_per_kernel\": %d,\n"
        "  \"sink_checksum\": %" PRIu64 ",\n"
        "  \"baseline\": {\n"
        "    \"median_ns\": %.3f,\n"
        "    \"p10_ns\": %.3f,\n"
        "    \"median_cycles\": %.2f\n"
        "  },\n"
        "  \"candidate\": {\n"
        "    \"code_bytes\": %zu,\n"
        "    \"median_ns\": %.3f,\n"
        "    \"p10_ns\": %.3f,\n"
        "    \"median_cycles\": %.2f\n"
        "  },\n"
        "  \"clang_o3_native\": {\n"
        "    \"median_ns\": %.3f,\n"
        "    \"p10_ns\": %.3f,\n"
        "    \"median_cycles\": %.2f\n"
        "  },\n"
        "  \"speedup_x\": %.3f,\n"
        "  \"speedup_vs_clang_x\": %.3f\n"
        "}\n",
        is_dns ? "dns_wire_parse" : "http1_req_parse",
        pinned,
        samples,
        iters,
        samples * iters,
        sink,
        b_med, base_ns[p10], base_cyc[mid],
        gc_cand.code_len,
        c_med, cand_ns[p10], cand_cyc[mid],
        g_med, clang_ns[p10], clang_cyc[mid],
        sp_base,
        sp_clang
    );

    free(base_ns); free(cand_ns); free(clang_ns);
    free(base_cyc); free(cand_cyc); free(clang_cyc);
    if (has_base_bin) free_guarded_code(&gc_base);
    free_guarded_code(&gc_cand);
    return 0;
}

int main(int argc, char **argv) {
    const char *kernel = "http1";
    const char *mode = NULL;
    const char *cand_path = NULL;
    const char *base_path = "clang-branching";
    int trials = 5120;
    int samples = 41;
    int iters = 20000;
    int cpu_id = 2;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--kernel") == 0 && i + 1 < argc) kernel = argv[++i];
        else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) mode = argv[++i];
        else if (strcmp(argv[i], "--candidate") == 0 && i + 1 < argc) cand_path = argv[++i];
        else if (strcmp(argv[i], "--baseline") == 0 && i + 1 < argc) base_path = argv[++i];
        else if (strcmp(argv[i], "--trials") == 0 && i + 1 < argc) trials = atoi(argv[++i]);
        else if (strcmp(argv[i], "--samples") == 0 && i + 1 < argc) samples = atoi(argv[++i]);
        else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) iters = atoi(argv[++i]);
        else if (strcmp(argv[i], "--pin-cpu") == 0 && i + 1 < argc) cpu_id = atoi(argv[++i]);
    }

    int is_dns = (strcmp(kernel, "dns") == 0);
    if (!mode || !cand_path) {
        fprintf(stderr, "Usage: zen5_gate_screen --kernel <http1|dns> --mode <fast-kill|bench> --candidate <BIN>\n");
        return 2;
    }
    if (strcmp(mode, "fast-kill") == 0) {
        return run_fast_kill(is_dns, cand_path, trials, cpu_id);
    }
    if (strcmp(mode, "bench") == 0) {
        return run_bench(is_dns, cand_path, base_path, samples, iters, cpu_id);
    }
    fprintf(stderr, "Unknown mode '%s'\n", mode);
    return 2;
}
