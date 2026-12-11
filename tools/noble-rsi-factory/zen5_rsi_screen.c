/*
 * zen5_rsi_screen.c — Live AMD Zen 5 PROT_NONE Fast-Kill Screen & Interleaved
 * Quiet-CPU Benchmark for Noble's RSI Factory (strictly out-of-TCB).
 *
 * Modes:
 *   --mode fast-kill --baseline <BIN> --candidate <BIN> [--trials 1200] [--pin-cpu 2]
 *     1. Loads baseline & candidate raw x86_64 machine bytes into W^X-clean
 *        PROT_NONE | PROT_READ|PROT_EXEC | PROT_NONE guarded pages.
 *     2. Allocates PROT_NONE-guarded ctx (128 B) and io (1024 B) buffers with
 *        0x5A boundary canaries, testing both lower- and upper-page boundaries.
 *     3. Invokes candidate via a SysV ABI trampoline that poisons 8 KiB of
 *        stack with 0xA5A5A5A5DEADBEEF and verifies all 6 callee-saved
 *        registers (rbx, rbp, r12, r13, r14, r15) are preserved bit-for-bit.
 *     4. Catches SIGSEGV/SIGILL/SIGBUS/SIGFPE via sigsetjmp/siglongjmp so
 *        buggy candidates are killed fail-closed in milliseconds.
 *     5. Runs RFC 8439 §2.5.2 KAT + bad-op (-44) / bad-len (-1) zero-mutation
 *        controls + >= 1,000 randomized differential inputs (op=1 MAC,
 *        op=2 VERIFY match, op=2 1-bit flipped tag -33) comparing candidate vs
 *        baseline bit-for-bit, plus a quick rdtscp / perf_event timing screen.
 *
 *   --mode bench --baseline <BIN> --candidate <BIN> [--msg-len 1024]
 *                [--samples 61] [--iters 2000] [--pin-cpu 2]
 *     Pins to a quiet CPU, verifies bit-for-bit RFC 8439 §2.5.2 + msg-len
 *     equivalence before timing, then runs interleaved A/B timing samples
 *     with CLOCK_MONOTONIC_RAW and rdtscp to report median/p10/mean ns and
 *     hardware cycles.
 *
 * Compile:
 *   clang -std=c99 -O2 -Wall -Wextra -Werror zen5_rsi_screen.c -o zen5_rsi_screen
 */

#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <linux/perf_event.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

typedef int64_t (*noble_poly1305_fn)(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);

/* Reference C BLAKE3 & Poly1305 kernels compiled with `clang -O3 -march=native`. */
extern int64_t clang_blake3_compress_o3_native(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);
extern int64_t clang_poly1305_mac_o3_native(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);

/* SysV AMD64 trampoline: poisons 8 KiB stack with 0xA5A5A5A5DEADBEEF and verifies
 * all 6 callee-saved registers (rbx, rbp, r12, r13, r14, r15) are preserved. */
extern int64_t call_kernel_checked(
    noble_poly1305_fn fn,
    uint8_t *ctx,
    uint8_t *io,
    int64_t op,
    int64_t len,
    uint64_t *clobber_mask_out
);

__asm__(
    ".text\n"
    ".p2align 4\n"
    ".globl call_kernel_checked\n"
    ".type call_kernel_checked, @function\n"
    "call_kernel_checked:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  pushq %r9\n"
    "  movq %rdi, %r10\n"
    "  movq %rsi, %r12\n"
    "  movq %rdx, %r13\n"
    "  movq %rcx, %r14\n"
    "  movq %r8,  %r15\n"
    "  subq $8192, %rsp\n"
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $8192, %rsp\n"
    "  movq %r12, %rdi\n"
    "  movq %r13, %rsi\n"
    "  movq %r14, %rdx\n"
    "  movq %r15, %rcx\n"
    "  movabsq $0x1111222233334444, %rbx\n"
    "  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0x456789ABCDEF0123, %r14\n"
    "  movabsq $0xFEDCBA9876543210, %r15\n"
    "  callq *%r10\n"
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
    "  popq %r9\n"
    "  movq %r11, (%r9)\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  ret\n"
    ".size call_kernel_checked, .-call_kernel_checked\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
);

static inline uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) {
        return 0;
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t read_rdtscp(void) {
    uint32_t lo = 0, hi = 0, aux = 0;
    __asm__ __volatile__("rdtscp" : "=a"(lo), "=d"(hi), "=c"(aux));
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static uint64_t g_rng = 0x517CC1B727220A95ULL;
static uint64_t rng_u64(void) {
    uint64_t z = (g_rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static void rng_fill(uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) {
        p[i] = (uint8_t)(rng_u64() & 0xFFu);
    }
}

static sigjmp_buf g_fault_jmp;
static volatile sig_atomic_t g_fault_armed = 0;
static volatile sig_atomic_t g_last_sig = 0;

static void fault_handler(int sig) {
    if (g_fault_armed) {
        g_fault_armed = 0;
        g_last_sig = sig;
        siglongjmp(g_fault_jmp, sig);
    }
    _exit(128 + sig);
}

static void install_fault_handlers(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = fault_handler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGILL, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    sigaction(SIGFPE, &sa, NULL);
}

typedef struct {
    uint8_t *base;
    size_t total_len;
    size_t page;
    size_t code_len;
    noble_poly1305_fn fn;
} GuardedCode;

static GuardedCode load_guarded_code(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "failed opening code binary '%s': %s\n", path, strerror(errno));
        exit(2);
    }
    struct stat st;
    if (fstat(fileno(fp), &st) != 0 || st.st_size <= 0 || st.st_size > 1048576) {
        fprintf(stderr, "invalid code binary size for '%s'\n", path);
        fclose(fp);
        exit(2);
    }
    size_t code_len = (size_t)st.st_size;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_pages = (code_len + page - 1) / page;
    size_t total = (code_pages + 2) * page;
    uint8_t *m = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) {
        perror("mmap code");
        fclose(fp);
        exit(2);
    }
    /* Fill unused tail of code page with 0xCC (INT3) so OOB execution traps immediately */
    memset(m + page, 0xCC, code_pages * page);
    if (fread(m + page, 1, code_len, fp) != code_len) {
        fprintf(stderr, "short read on '%s'\n", path);
        fclose(fp);
        exit(2);
    }
    fclose(fp);
    if (mprotect(m, page, PROT_NONE) != 0 ||
        mprotect(m + (code_pages + 1) * page, page, PROT_NONE) != 0 ||
        mprotect(m + page, code_pages * page, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect code");
        exit(2);
    }
    GuardedCode gc;
    gc.base = m;
    gc.total_len = total;
    gc.page = page;
    gc.code_len = code_len;
    /* ISO C99 strict conversion via memcpy */
    void *entry = (void *)(m + page);
    memcpy(&gc.fn, &entry, sizeof(gc.fn));
    return gc;
}

static void free_guarded_code(GuardedCode *gc) {
    if (gc->base) {
        munmap(gc->base, gc->total_len);
        gc->base = NULL;
    }
}

typedef struct {
    uint8_t *base;
    size_t total_len;
    size_t page;
    uint8_t *ptr_hi;
    uint8_t *ptr_lo;
    size_t size;
} GuardBuf;

static GuardBuf guard_alloc(size_t sz) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t data_pages = (sz + page - 1) / page;
    size_t total = (data_pages + 2) * page;
    uint8_t *m = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) {
        perror("mmap guard");
        exit(2);
    }
    if (mprotect(m, page, PROT_NONE) != 0 ||
        mprotect(m + (data_pages + 1) * page, page, PROT_NONE) != 0) {
        perror("mprotect guard");
        exit(2);
    }
    memset(m + page, 0x5A, data_pages * page);
    GuardBuf g;
    g.base = m;
    g.total_len = total;
    g.page = page;
    g.ptr_lo = m + page;
    g.ptr_hi = m + (data_pages + 1) * page - sz;
    g.size = sz;
    return g;
}

static void guard_free(GuardBuf *g) {
    if (g->base) {
        munmap(g->base, g->total_len);
        g->base = NULL;
    }
}

static int check_canaries(const GuardBuf *g, const uint8_t *buf) {
    const uint8_t *rw_base = g->base + g->page;
    size_t rw_len = g->total_len - 2 * g->page;
    for (size_t i = 0; i < rw_len; i++) {
        const uint8_t *p = rw_base + i;
        if (p >= buf && p < buf + g->size) continue;
        if (*p != 0x5A) return 0;
    }
    return 1;
}

static void reset_canaries(const GuardBuf *g) {
    memset(g->base + g->page, 0x5A, g->total_len - 2 * g->page);
}

static int pin_cpu(int cpu_id) {
    if (cpu_id < 0) return -1;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET((unsigned)cpu_id, &set);
    if (sched_setaffinity(0, sizeof(set), &set) == 0) {
        return cpu_id;
    }
    return -1;
}

static int try_open_perf_cycles(void) {
    struct perf_event_attr pe;
    memset(&pe, 0, sizeof(pe));
    pe.type = PERF_TYPE_HARDWARE;
    pe.size = sizeof(pe);
    pe.config = PERF_COUNT_HW_CPU_CYCLES;
    pe.disabled = 1;
    pe.exclude_kernel = 1;
    pe.exclude_hv = 1;
    long fd = syscall(__NR_perf_event_open, &pe, 0, -1, -1, 0);
    return fd >= 0 ? (int)fd : -1;
}

static int invoke_safe(
    noble_poly1305_fn fn,
    uint8_t *ctx,
    uint8_t *io,
    int64_t op,
    int64_t len,
    int64_t *rc_out,
    uint64_t *clobber_out,
    int *sig_out
) {
    *sig_out = 0;
    *clobber_out = 0xDEAD;
    if (sigsetjmp(g_fault_jmp, 1) != 0) {
        *sig_out = (int)g_last_sig;
        return 0;
    }
    g_fault_armed = 1;
    *rc_out = call_kernel_checked(fn, ctx, io, op, len, clobber_out);
    g_fault_armed = 0;
    return 1;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static const uint8_t RFC8439_KAT_KEY[32] = {
    0x85,0xd6,0xbe,0x78,0x57,0x55,0x6d,0x33,0x7f,0x44,0x52,0xfe,0x42,0xd5,0x06,0xa8,
    0x01,0x03,0x80,0x8a,0xfb,0x0d,0xb2,0xfd,0x4a,0xbf,0xf6,0xaf,0x41,0x49,0xf5,0x1b
};
static const char RFC8439_KAT_MSG[] = "Cryptographic Forum Research Group";
static const uint8_t RFC8439_KAT_TAG[16] = {
    0xa8,0x06,0x1d,0xc1,0x30,0x51,0x36,0xc6,0xc2,0x2b,0x8b,0xaf,0x0c,0x01,0x27,0xa9
};

static int run_fast_kill(
    const char *base_path,
    const char *cand_path,
    int trials,
    int cpu_id
) {
    int pinned = pin_cpu(cpu_id);
    install_fault_handlers();

    GuardedCode gc_base = load_guarded_code(base_path);
    GuardedCode gc_cand = load_guarded_code(cand_path);
    GuardBuf gctx_b = guard_alloc(128);
    GuardBuf gio_b  = guard_alloc(1024);
    GuardBuf gctx_c = guard_alloc(128);
    GuardBuf gio_c  = guard_alloc(1024);

    uint64_t t_start = now_ns();
    uint64_t calls_executed = 0;
    uint64_t trials_run = 0;
    uint64_t mismatches = 0;
    uint64_t sigsegv = 0;
    uint64_t clobbers = 0;
    uint64_t canary_violations = 0;
    const char *fail_code = "OK";
    char fail_detail[256];
    fail_detail[0] = '\0';

    /* 1. Official RFC 8439 §2.5.2 KAT check on candidate */
    reset_canaries(&gctx_c);
    reset_canaries(&gio_c);
    memset(gctx_c.ptr_hi, 0xCC, 128);
    memset(gio_c.ptr_hi, 0xDD, 1024);
    memcpy(gctx_c.ptr_hi, RFC8439_KAT_KEY, 32);
    memcpy(gio_c.ptr_hi, RFC8439_KAT_MSG, 34);
    int64_t rc_kat = 0;
    uint64_t clob = 0;
    int sig = 0;
    calls_executed++;
    if (!invoke_safe(gc_cand.fn, gctx_c.ptr_hi, gio_c.ptr_hi, 1, 34, &rc_kat, &clob, &sig)) {
        sigsegv++;
        fail_code = "E_RSI_FAST_KILL_SIGNAL";
        snprintf(fail_detail, sizeof(fail_detail), "candidate trapped with signal %d on RFC8439 KAT", sig);
        goto done;
    }
    if (clob != 0) {
        clobbers++;
        fail_code = "E_RSI_FAST_KILL_CLOBBER";
        snprintf(fail_detail, sizeof(fail_detail), "callee-saved clobber mask 0x%" PRIx64 " on RFC8439 KAT", clob);
        goto done;
    }
    if (!check_canaries(&gctx_c, gctx_c.ptr_hi) || !check_canaries(&gio_c, gio_c.ptr_hi)) {
        canary_violations++;
        fail_code = "E_RSI_FAST_KILL_CANARY";
        snprintf(fail_detail, sizeof(fail_detail), "guard canary corrupted on RFC8439 KAT");
        goto done;
    }
    if (rc_kat != 16 || memcmp(gctx_c.ptr_hi + 32, RFC8439_KAT_TAG, 16) != 0) {
        mismatches++;
        fail_code = "E_RSI_FAST_KILL_MISMATCH";
        snprintf(fail_detail, sizeof(fail_detail), "RFC8439 §2.5.2 KAT mismatch (rc=%" PRId64 ")", rc_kat);
        goto done;
    }

    /* 2. Fail-closed invalid op (-44) and bad len (-1) checks */
    const int64_t bad_ops[] = {0, 3, -1, 99, INT64_MIN, INT64_MAX};
    for (size_t i = 0; i < sizeof(bad_ops) / sizeof(bad_ops[0]); i++) {
        uint8_t snap_ctx[128], snap_io[1024];
        reset_canaries(&gctx_c);
        reset_canaries(&gio_c);
        rng_fill(gctx_c.ptr_hi, 128);
        rng_fill(gio_c.ptr_hi, 1024);
        memcpy(snap_ctx, gctx_c.ptr_hi, 128);
        memcpy(snap_io, gio_c.ptr_hi, 1024);
        int64_t rc = 0;
        calls_executed++;
        if (!invoke_safe(gc_cand.fn, gctx_c.ptr_hi, gio_c.ptr_hi, bad_ops[i], 32, &rc, &clob, &sig)) {
            sigsegv++;
            fail_code = "E_RSI_FAST_KILL_SIGNAL";
            snprintf(fail_detail, sizeof(fail_detail), "signal %d on bad_op=%" PRId64, sig, bad_ops[i]);
            goto done;
        }
        if (clob != 0) {
            clobbers++;
            fail_code = "E_RSI_FAST_KILL_CLOBBER";
            snprintf(fail_detail, sizeof(fail_detail), "clobber 0x%" PRIx64 " on bad_op=%" PRId64, clob, bad_ops[i]);
            goto done;
        }
        if (rc != -44 || memcmp(gctx_c.ptr_hi, snap_ctx, 128) != 0 || memcmp(gio_c.ptr_hi, snap_io, 1024) != 0) {
            mismatches++;
            fail_code = "E_RSI_FAST_KILL_MISMATCH";
            snprintf(fail_detail, sizeof(fail_detail), "bad_op=%" PRId64 " rc=%" PRId64 " (expected -44, zero mutation)", bad_ops[i], rc);
            goto done;
        }
    }
    const int64_t bad_lens[] = {-1, -16, 1025, 4096, INT64_MIN, INT64_MAX};
    for (size_t i = 0; i < sizeof(bad_lens) / sizeof(bad_lens[0]); i++) {
        for (int64_t op = 1; op <= 2; op++) {
            uint8_t snap_ctx[128], snap_io[1024];
            reset_canaries(&gctx_c);
            reset_canaries(&gio_c);
            rng_fill(gctx_c.ptr_hi, 128);
            rng_fill(gio_c.ptr_hi, 1024);
            memcpy(snap_ctx, gctx_c.ptr_hi, 128);
            memcpy(snap_io, gio_c.ptr_hi, 1024);
            int64_t rc = 0;
            calls_executed++;
            if (!invoke_safe(gc_cand.fn, gctx_c.ptr_hi, gio_c.ptr_hi, op, bad_lens[i], &rc, &clob, &sig)) {
                sigsegv++;
                fail_code = "E_RSI_FAST_KILL_SIGNAL";
                snprintf(fail_detail, sizeof(fail_detail), "signal %d on bad_len=%" PRId64, sig, bad_lens[i]);
                goto done;
            }
            if (clob != 0) {
                clobbers++;
                fail_code = "E_RSI_FAST_KILL_CLOBBER";
                snprintf(fail_detail, sizeof(fail_detail), "clobber 0x%" PRIx64 " on bad_len=%" PRId64, clob, bad_lens[i]);
                goto done;
            }
            if (rc != -1 || memcmp(gctx_c.ptr_hi, snap_ctx, 128) != 0 || memcmp(gio_c.ptr_hi, snap_io, 1024) != 0) {
                mismatches++;
                fail_code = "E_RSI_FAST_KILL_MISMATCH";
                snprintf(fail_detail, sizeof(fail_detail), "bad_len=%" PRId64 " rc=%" PRId64 " (expected -1, zero mutation)", bad_lens[i], rc);
                goto done;
            }
        }
    }

    /* 3. >= 1,000 differential randomized + edge-case trials (baseline vs candidate) */
    uint8_t key[32], msg[1024];
    for (int t = 0; t < trials; t++) {
        int use_hi = (t & 1);
        int64_t len;
        if (t < 32) {
            static const int64_t edge_lens[32] = {
                0, 1, 2, 3, 7, 8, 15, 16, 17, 31, 32, 33, 47, 48, 49, 63,
                64, 65, 127, 128, 129, 255, 256, 511, 512, 768, 1007, 1008, 1009, 1022, 1023, 1024
            };
            len = edge_lens[t];
            if (t % 4 == 0) {
                memset(key, 0xFF, 32);
                memset(msg, 0xFF, 1024);
            } else if (t % 4 == 1) {
                memset(key, 0x00, 32);
                memset(msg, 0x00, 1024);
            } else if (t % 4 == 2) {
                memset(key, 0x00, 32);
                key[0] = 0x01;
                memset(msg, 0xFF, 1024);
                msg[0] = 0xFB;
            } else {
                rng_fill(key, 32);
                rng_fill(msg, (size_t)len);
            }
        } else {
            len = (int64_t)(rng_u64() % 1025ULL);
            rng_fill(key, 32);
            rng_fill(msg, (size_t)len);
        }

        uint8_t *cb = use_hi ? gctx_b.ptr_hi : gctx_b.ptr_lo;
        uint8_t *ib = use_hi ? gio_b.ptr_hi  : gio_b.ptr_lo;
        uint8_t *cc = use_hi ? gctx_c.ptr_hi : gctx_c.ptr_lo;
        uint8_t *ic = use_hi ? gio_c.ptr_hi  : gio_c.ptr_lo;

        reset_canaries(&gctx_b);
        reset_canaries(&gio_b);
        reset_canaries(&gctx_c);
        reset_canaries(&gio_c);

        memset(cb, 0xCC, 128);
        memset(ib, 0xDD, 1024);
        memcpy(cb, key, 32);
        if (len > 0) memcpy(ib, msg, (size_t)len);
        memcpy(cc, cb, 128);
        memcpy(ic, ib, 1024);

        uint8_t snap_ctx_init[128];
        memcpy(snap_ctx_init, cc, 128);

        /* op=1 MAC */
        int64_t rc_b = 0, rc_c = 0;
        uint64_t clob_b = 0, clob_c = 0;
        int sig_b = 0, sig_c = 0;
        if (!invoke_safe(gc_base.fn, cb, ib, 1, len, &rc_b, &clob_b, &sig_b) || clob_b != 0) {
            fprintf(stderr, "baseline kernel faulted on trial %d\n", t);
            exit(3);
        }
        calls_executed++;
        if (!invoke_safe(gc_cand.fn, cc, ic, 1, len, &rc_c, &clob_c, &sig_c)) {
            sigsegv++;
            fail_code = "E_RSI_FAST_KILL_SIGNAL";
            snprintf(fail_detail, sizeof(fail_detail), "signal %d on op=1 trial=%d len=%" PRId64, sig_c, t, len);
            goto done;
        }
        if (clob_c != 0) {
            clobbers++;
            fail_code = "E_RSI_FAST_KILL_CLOBBER";
            snprintf(fail_detail, sizeof(fail_detail), "clobber 0x%" PRIx64 " on op=1 trial=%d len=%" PRId64, clob_c, t, len);
            goto done;
        }
        if (!check_canaries(&gctx_c, cc) || !check_canaries(&gio_c, ic)) {
            canary_violations++;
            fail_code = "E_RSI_FAST_KILL_CANARY";
            snprintf(fail_detail, sizeof(fail_detail), "canary violation on op=1 trial=%d len=%" PRId64, t, len);
            goto done;
        }
        /* ABI contract: ctx[0..32) key unchanged, ctx[32..48) tag exact match,
         * ctx[48..80) ABI scratch, ctx[80..128) reserved unchanged, io[0..1024) unchanged. */
        if (rc_c != rc_b ||
            memcmp(cc, snap_ctx_init, 32) != 0 ||
            memcmp(cc + 32, cb + 32, 16) != 0 ||
            memcmp(cc + 80, snap_ctx_init + 80, 48) != 0 ||
            memcmp(ic, ib, 1024) != 0) {
            mismatches++;
            fail_code = "E_RSI_FAST_KILL_MISMATCH";
            snprintf(fail_detail, sizeof(fail_detail), "op=1 output mismatch on trial=%d len=%" PRId64 " (rc_c=%" PRId64 ", rc_b=%" PRId64 ")", t, len, rc_c, rc_b);
            goto done;
        }

        /* op=2 VERIFY match */
        uint8_t snap_ver[128];
        memcpy(snap_ver, cc, 128);
        calls_executed++;
        if (!invoke_safe(gc_cand.fn, cc, ic, 2, len, &rc_c, &clob_c, &sig_c)) {
            sigsegv++;
            fail_code = "E_RSI_FAST_KILL_SIGNAL";
            snprintf(fail_detail, sizeof(fail_detail), "signal %d on op=2 match trial=%d len=%" PRId64, sig_c, t, len);
            goto done;
        }
        if (clob_c != 0 || rc_c != 0 ||
            memcmp(cc, snap_ver, 48) != 0 ||
            memcmp(cc + 80, snap_ver + 80, 48) != 0 ||
            memcmp(ic, ib, 1024) != 0) {
            if (clob_c != 0) clobbers++;
            else mismatches++;
            fail_code = clob_c != 0 ? "E_RSI_FAST_KILL_CLOBBER" : "E_RSI_FAST_KILL_MISMATCH";
            snprintf(fail_detail, sizeof(fail_detail), "op=2 verify match failed trial=%d len=%" PRId64 " rc=%" PRId64, t, len, rc_c);
            goto done;
        }

        /* op=2 VERIFY 1-bit flipped tag mismatch (-33) */
        cc[32 + (size_t)(t % 16)] ^= (uint8_t)(1u << (t % 8));
        uint8_t snap_bad[128];
        memcpy(snap_bad, cc, 128);
        calls_executed++;
        if (!invoke_safe(gc_cand.fn, cc, ic, 2, len, &rc_c, &clob_c, &sig_c)) {
            sigsegv++;
            fail_code = "E_RSI_FAST_KILL_SIGNAL";
            snprintf(fail_detail, sizeof(fail_detail), "signal %d on op=2 reject trial=%d len=%" PRId64, sig_c, t, len);
            goto done;
        }
        if (clob_c != 0 || rc_c != -33 ||
            memcmp(cc, snap_bad, 48) != 0 ||
            memcmp(cc + 80, snap_bad + 80, 48) != 0) {
            if (clob_c != 0) clobbers++;
            else mismatches++;
            fail_code = clob_c != 0 ? "E_RSI_FAST_KILL_CLOBBER" : "E_RSI_FAST_KILL_MISMATCH";
            snprintf(fail_detail, sizeof(fail_detail), "op=2 tamper reject failed trial=%d len=%" PRId64 " rc=%" PRId64, t, len, rc_c);
            goto done;
        }
        trials_run++;
    }

done:;
    uint64_t t_end = now_ns();
    double elapsed_ms = (double)(t_end - t_start) / 1e6;

    /* Quick 1024B screen timing (only if correctness passed) */
    double screen_base_ns = 0.0, screen_cand_ns = 0.0;
    double screen_base_cyc = 0.0, screen_cand_cyc = 0.0;
    const char *timing_source = "rdtscp+CLOCK_MONOTONIC_RAW";
    if (strcmp(fail_code, "OK") == 0) {
        uint8_t sctx[128], sio[1024];
        memset(sctx, 0x22, sizeof(sctx));
        memset(sio, 0x33, sizeof(sio));
        memcpy(sctx, RFC8439_KAT_KEY, 32);
        const int screen_iters = 512;
        int perf_fd = try_open_perf_cycles();
        if (perf_fd >= 0) timing_source = "perf_event_open(HW_CPU_CYCLES)+CLOCK_MONOTONIC_RAW";

        /* Warmup */
        for (int i = 0; i < 64; i++) {
            (void)gc_base.fn(sctx, sio, 1, 1024);
            (void)gc_cand.fn(sctx, sio, 1, 1024);
        }

        if (perf_fd >= 0) {
            ioctl(perf_fd, PERF_EVENT_IOC_RESET, 0);
            ioctl(perf_fd, PERF_EVENT_IOC_ENABLE, 0);
        }
        uint64_t b0 = now_ns();
        uint64_t bc0 = read_rdtscp();
        for (int i = 0; i < screen_iters; i++) (void)gc_base.fn(sctx, sio, 1, 1024);
        uint64_t bc1 = read_rdtscp();
        uint64_t b1 = now_ns();
        uint64_t perf_base_cyc = bc1 - bc0;
        if (perf_fd >= 0) {
            ioctl(perf_fd, PERF_EVENT_IOC_DISABLE, 0);
            uint64_t v = 0;
            if (read(perf_fd, &v, sizeof(v)) == (ssize_t)sizeof(v)) perf_base_cyc = v;
            ioctl(perf_fd, PERF_EVENT_IOC_RESET, 0);
            ioctl(perf_fd, PERF_EVENT_IOC_ENABLE, 0);
        }
        uint64_t c0 = now_ns();
        uint64_t cc0 = read_rdtscp();
        for (int i = 0; i < screen_iters; i++) (void)gc_cand.fn(sctx, sio, 1, 1024);
        uint64_t cc1 = read_rdtscp();
        uint64_t c1 = now_ns();
        uint64_t perf_cand_cyc = cc1 - cc0;
        if (perf_fd >= 0) {
            ioctl(perf_fd, PERF_EVENT_IOC_DISABLE, 0);
            uint64_t v = 0;
            if (read(perf_fd, &v, sizeof(v)) == (ssize_t)sizeof(v)) perf_cand_cyc = v;
            close(perf_fd);
        }
        screen_base_ns = (double)(b1 - b0) / (double)screen_iters;
        screen_cand_ns = (double)(c1 - c0) / (double)screen_iters;
        screen_base_cyc = (double)perf_base_cyc / (double)screen_iters;
        screen_cand_cyc = (double)perf_cand_cyc / (double)screen_iters;
    }

    int passed = (strcmp(fail_code, "OK") == 0);
    printf(
        "{\n"
        "  \"schema\": \"noble-rsi-fast-kill/v1\",\n"
        "  \"passed\": %s,\n"
        "  \"code\": \"%s\",\n"
        "  \"detail\": \"%s\",\n"
        "  \"pinned_cpu\": %d,\n"
        "  \"baseline_code_bytes\": %zu,\n"
        "  \"candidate_code_bytes\": %zu,\n"
        "  \"trials_target\": %d,\n"
        "  \"trials_run\": %" PRIu64 ",\n"
        "  \"calls_executed\": %" PRIu64 ",\n"
        "  \"mismatches\": %" PRIu64 ",\n"
        "  \"sigsegv\": %" PRIu64 ",\n"
        "  \"callee_saved_clobbers\": %" PRIu64 ",\n"
        "  \"canary_violations\": %" PRIu64 ",\n"
        "  \"fast_kill_elapsed_ms\": %.3f,\n"
        "  \"timing_source\": \"%s\",\n"
        "  \"screen_1024b_baseline_ns\": %.2f,\n"
        "  \"screen_1024b_candidate_ns\": %.2f,\n"
        "  \"screen_1024b_baseline_cycles\": %.1f,\n"
        "  \"screen_1024b_candidate_cycles\": %.1f\n"
        "}\n",
        passed ? "true" : "false",
        fail_code,
        fail_detail,
        pinned,
        gc_base.code_len,
        gc_cand.code_len,
        trials,
        trials_run,
        calls_executed,
        mismatches,
        sigsegv,
        clobbers,
        canary_violations,
        elapsed_ms,
        timing_source,
        screen_base_ns,
        screen_cand_ns,
        screen_base_cyc,
        screen_cand_cyc
    );

    guard_free(&gctx_b);
    guard_free(&gio_b);
    guard_free(&gctx_c);
    guard_free(&gio_c);
    free_guarded_code(&gc_base);
    free_guarded_code(&gc_cand);
    return 0;
}

static int run_bench(
    const char *base_path,
    const char *cand_path,
    int msg_len,
    int samples,
    int iters,
    int cpu_id
) {
    if (msg_len < 0 || msg_len > 1024 || samples < 5 || samples > 501 || iters < 10) {
        fprintf(stderr, "invalid bench parameters\n");
        return 2;
    }
    int pinned = pin_cpu(cpu_id);
    GuardedCode gc_base = load_guarded_code(base_path);
    GuardedCode gc_cand = load_guarded_code(cand_path);

    uint8_t ctx_b[128], ctx_c[128], ctx_g[128], io[1024];
    memset(ctx_b, 0, sizeof(ctx_b));
    memset(ctx_c, 0, sizeof(ctx_c));
    memset(ctx_g, 0, sizeof(ctx_g));
    memcpy(ctx_b, RFC8439_KAT_KEY, 32);
    memcpy(ctx_c, RFC8439_KAT_KEY, 32);
    memcpy(ctx_g, RFC8439_KAT_KEY, 32);
    for (int i = 0; i < 1024; i++) io[i] = (uint8_t)((i * 37 + 13) & 0xFF);

    /* Mandatory pre-benchmark bit-for-bit equivalence check across baseline, candidate, and clang -O3 -march=native */
    int64_t rb = gc_base.fn(ctx_b, io, 1, msg_len);
    int64_t rc = gc_cand.fn(ctx_c, io, 1, msg_len);
    int64_t rg = clang_poly1305_mac_o3_native(ctx_g, io, 1, msg_len);
    if (rb != 16 || rc != 16 || rg != 16 ||
        memcmp(ctx_b + 32, ctx_c + 32, 16) != 0 ||
        memcmp(ctx_b + 32, ctx_g + 32, 16) != 0) {
        fprintf(stderr, "BENCH PRECHECK FAILED: baseline vs candidate vs clang tag mismatch\n");
        return 4;
    }

    /* Warmup */
    for (int w = 0; w < 2000; w++) {
        (void)gc_base.fn(ctx_b, io, 1, msg_len);
        (void)gc_cand.fn(ctx_c, io, 1, msg_len);
        (void)clang_poly1305_mac_o3_native(ctx_g, io, 1, msg_len);
    }

    double *base_ns = (double *)calloc((size_t)samples, sizeof(double));
    double *cand_ns = (double *)calloc((size_t)samples, sizeof(double));
    double *clang_ns = (double *)calloc((size_t)samples, sizeof(double));
    double *base_cyc = (double *)calloc((size_t)samples, sizeof(double));
    double *cand_cyc = (double *)calloc((size_t)samples, sizeof(double));
    double *clang_cyc = (double *)calloc((size_t)samples, sizeof(double));
    if (!base_ns || !cand_ns || !clang_ns || !base_cyc || !cand_cyc || !clang_cyc) {
        perror("calloc");
        return 2;
    }

    int64_t sink = 0;
    for (int s = 0; s < samples; s++) {
        int order = s % 3;
        for (int k = 0; k < 3; k++) {
            int who = (order + k) % 3;
            uint64_t t0 = now_ns();
            uint64_t c0 = read_rdtscp();
            if (who == 0) {
                for (int i = 0; i < iters; i++) sink ^= gc_base.fn(ctx_b, io, 1, msg_len);
                uint64_t c1 = read_rdtscp();
                uint64_t t1 = now_ns();
                base_ns[s] = (double)(t1 - t0) / (double)iters;
                base_cyc[s] = (double)(c1 - c0) / (double)iters;
            } else if (who == 1) {
                for (int i = 0; i < iters; i++) sink ^= gc_cand.fn(ctx_c, io, 1, msg_len);
                uint64_t c1 = read_rdtscp();
                uint64_t t1 = now_ns();
                cand_ns[s] = (double)(t1 - t0) / (double)iters;
                cand_cyc[s] = (double)(c1 - c0) / (double)iters;
            } else {
                for (int i = 0; i < iters; i++) sink ^= clang_poly1305_mac_o3_native(ctx_g, io, 1, msg_len);
                uint64_t c1 = read_rdtscp();
                uint64_t t1 = now_ns();
                clang_ns[s] = (double)(t1 - t0) / (double)iters;
                clang_cyc[s] = (double)(c1 - c0) / (double)iters;
            }
        }
    }

    double base_sum = 0.0, cand_sum = 0.0, clang_sum = 0.0;
    for (int s = 0; s < samples; s++) {
        base_sum += base_ns[s];
        cand_sum += cand_ns[s];
        clang_sum += clang_ns[s];
    }
    qsort(base_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(cand_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(clang_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(base_cyc, (size_t)samples, sizeof(double), cmp_double);
    qsort(cand_cyc, (size_t)samples, sizeof(double), cmp_double);
    qsort(clang_cyc, (size_t)samples, sizeof(double), cmp_double);

    int mid = samples / 2;
    int p10 = samples / 10;
    double b_med = base_ns[mid];
    double c_med = cand_ns[mid];
    double g_med = clang_ns[mid];
    double b_p10 = base_ns[p10];
    double c_p10 = cand_ns[p10];
    double g_p10 = clang_ns[p10];
    double b_mean = base_sum / (double)samples;
    double c_mean = cand_sum / (double)samples;
    double g_mean = clang_sum / (double)samples;
    double b_mib = ((double)msg_len / (1024.0 * 1024.0)) / (b_med * 1e-9);
    double c_mib = ((double)msg_len / (1024.0 * 1024.0)) / (c_med * 1e-9);
    double g_mib = ((double)msg_len / (1024.0 * 1024.0)) / (g_med * 1e-9);
    double speedup = b_med / (c_med > 0.0 ? c_med : 1e-9);
    double speedup_clang = g_med / (c_med > 0.0 ? c_med : 1e-9);

    printf(
        "{\n"
        "  \"schema\": \"noble-rsi-zen5-bench-raw/v1\",\n"
        "  \"kernel\": \"poly1305\",\n"
        "  \"pinned_cpu\": %d,\n"
        "  \"msg_len_bytes\": %d,\n"
        "  \"samples\": %d,\n"
        "  \"iters_per_sample\": %d,\n"
        "  \"total_calls_per_kernel\": %d,\n"
        "  \"sink_checksum\": %" PRId64 ",\n"
        "  \"baseline\": {\n"
        "    \"code_bytes\": %zu,\n"
        "    \"median_ns\": %.2f,\n"
        "    \"p10_ns\": %.2f,\n"
        "    \"min_ns\": %.2f,\n"
        "    \"mean_ns\": %.2f,\n"
        "    \"median_cycles\": %.1f,\n"
        "    \"mib_per_s\": %.1f\n"
        "  },\n"
        "  \"candidate\": {\n"
        "    \"code_bytes\": %zu,\n"
        "    \"median_ns\": %.2f,\n"
        "    \"p10_ns\": %.2f,\n"
        "    \"min_ns\": %.2f,\n"
        "    \"mean_ns\": %.2f,\n"
        "    \"median_cycles\": %.1f,\n"
        "    \"mib_per_s\": %.1f\n"
        "  },\n"
        "  \"clang_o3_native\": {\n"
        "    \"median_ns\": %.2f,\n"
        "    \"p10_ns\": %.2f,\n"
        "    \"min_ns\": %.2f,\n"
        "    \"mean_ns\": %.2f,\n"
        "    \"median_cycles\": %.1f,\n"
        "    \"mib_per_s\": %.1f\n"
        "  },\n"
        "  \"speedup_x\": %.3f,\n"
        "  \"speedup_vs_clang_x\": %.3f\n"
        "}\n",
        pinned,
        msg_len,
        samples,
        iters,
        samples * iters,
        sink,
        gc_base.code_len,
        b_med, b_p10, base_ns[0], b_mean, base_cyc[mid], b_mib,
        gc_cand.code_len,
        c_med, c_p10, cand_ns[0], c_mean, cand_cyc[mid], c_mib,
        g_med, g_p10, clang_ns[0], g_mean, clang_cyc[mid], g_mib,
        speedup,
        speedup_clang
    );

    free(base_ns);
    free(cand_ns);
    free(clang_ns);
    free(base_cyc);
    free(cand_cyc);
    free(clang_cyc);
    free_guarded_code(&gc_base);
    free_guarded_code(&gc_cand);
    return 0;
}

static const uint32_t BLAKE3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

static const uint8_t BLAKE3_KAT_EMPTY_64[64] = {
    0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
    0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62,
    0xe0, 0x0f, 0x03, 0xe7, 0xb6, 0x9a, 0xf2, 0x6b, 0x7f, 0xaa, 0xf0, 0x9f, 0xcd, 0x33, 0x30, 0x50,
    0x33, 0x8d, 0xdf, 0xe0, 0x85, 0xb8, 0xcc, 0x86, 0x9c, 0xa9, 0x8b, 0x20, 0x6c, 0x08, 0x24, 0x3a
};

static const uint8_t BLAKE3_KAT_64B_64[64] = {
    0x4e, 0xed, 0x71, 0x41, 0xea, 0x4a, 0x5c, 0xd4, 0xb7, 0x88, 0x60, 0x6b, 0xd2, 0x3f, 0x46, 0xe2,
    0x12, 0xaf, 0x9c, 0xac, 0xeb, 0xac, 0xdc, 0x7d, 0x1f, 0x4c, 0x6d, 0xc7, 0xf2, 0x51, 0x1b, 0x98,
    0xfc, 0x9c, 0xc5, 0x6c, 0xb8, 0x31, 0xff, 0xe3, 0x3e, 0xa8, 0xe7, 0xe1, 0xd1, 0xdf, 0x09, 0xb2,
    0x6e, 0xfd, 0x27, 0x67, 0x67, 0x00, 0x66, 0xaa, 0x82, 0xd0, 0x23, 0xb1, 0xdf, 0xe8, 0xab, 0x1b
};

static int run_blake3_fast_kill(const char *base_path, const char *cand_path, int trials, int cpu_id) {
    int pinned = pin_cpu(cpu_id);
    install_fault_handlers();

    GuardedCode gc_base = {0};
    int use_clang_base = (strcmp(base_path, "clang-o3-native") == 0);
    noble_poly1305_fn base_fn = clang_blake3_compress_o3_native;
    size_t base_code_len = 0;
    if (!use_clang_base) {
        gc_base = load_guarded_code(base_path);
        base_fn = gc_base.fn;
        base_code_len = gc_base.code_len;
    }
    GuardedCode gc_cand = load_guarded_code(cand_path);

    GuardBuf gctx_b = guard_alloc(128);
    GuardBuf gio_b  = guard_alloc(128);
    GuardBuf gctx_c = guard_alloc(128);
    GuardBuf gio_c  = guard_alloc(128);

    uint64_t t_start = now_ns();
    uint64_t trials_run = 0;
    uint64_t calls_executed = 0;
    uint64_t mismatches = 0;
    uint64_t sigsegv = 0;
    uint64_t clobbers = 0;
    uint64_t canary_violations = 0;
    const char *fail_code = "OK";
    char fail_detail[256] = "All official BLAKE3 KAT, negative-op, and differential PROT_NONE trials passed";

    /* 1. Official BLAKE3 empty-input KAT (op=1) */
    reset_canaries(&gctx_c); reset_canaries(&gio_c);
    uint8_t *ctx_k = gctx_c.ptr_hi;
    uint8_t *io_k  = gio_c.ptr_hi;
    memset(ctx_k, 0, 128); memset(io_k, 0, 128);
    memcpy(ctx_k, BLAKE3_IV, 32);
    uint32_t flg11 = 11u;
    memcpy(ctx_k + 44, &flg11, 4);
    int64_t rc_k = 0; uint64_t clob_k = 0; int sig_k = 0;
    calls_executed++;
    if (!invoke_safe(gc_cand.fn, ctx_k, io_k, 1, 0, &rc_k, &clob_k, &sig_k)) {
        sigsegv++; fail_code = "E_RSI_FAST_KILL_FAULT";
        snprintf(fail_detail, sizeof(fail_detail), "Candidate trapped signal %d on empty BLAKE3 KAT", sig_k);
        goto done_b3_fk;
    }
    if (clob_k != 0) {
        clobbers++; fail_code = "E_RSI_FAST_KILL_CLOBBER";
        snprintf(fail_detail, sizeof(fail_detail), "Callee-saved clobber mask 0x%" PRIx64 " on empty BLAKE3 KAT", clob_k);
        goto done_b3_fk;
    }
    if (!check_canaries(&gctx_c, ctx_k) || !check_canaries(&gio_c, io_k)) {
        canary_violations++; fail_code = "E_RSI_FAST_KILL_CANARY";
        snprintf(fail_detail, sizeof(fail_detail), "Guard canary overwritten on empty BLAKE3 KAT");
        goto done_b3_fk;
    }
    if (rc_k != 64 || memcmp(io_k + 64, BLAKE3_KAT_EMPTY_64, 64) != 0) {
        mismatches++; fail_code = "E_RSI_FAST_KILL_MISMATCH";
        snprintf(fail_detail, sizeof(fail_detail), "Official BLAKE3 empty-input KAT mismatch (rc=%" PRId64 ")", rc_k);
        goto done_b3_fk;
    }

    /* 2. Official BLAKE3 64-byte sequential KAT (op=1) */
    reset_canaries(&gctx_c); reset_canaries(&gio_c);
    ctx_k = gctx_c.ptr_lo; io_k = gio_c.ptr_lo;
    memset(ctx_k, 0, 128); memset(io_k, 0, 128);
    memcpy(ctx_k, BLAKE3_IV, 32);
    uint32_t blen64 = 64u;
    memcpy(ctx_k + 40, &blen64, 4);
    memcpy(ctx_k + 44, &flg11, 4);
    for (int i = 0; i < 64; i++) io_k[i] = (uint8_t)i;
    calls_executed++;
    if (!invoke_safe(gc_cand.fn, ctx_k, io_k, 1, 0, &rc_k, &clob_k, &sig_k)) {
        sigsegv++; fail_code = "E_RSI_FAST_KILL_FAULT";
        snprintf(fail_detail, sizeof(fail_detail), "Candidate trapped signal %d on 64B BLAKE3 KAT", sig_k);
        goto done_b3_fk;
    }
    if (clob_k != 0) { clobbers++; fail_code = "E_RSI_FAST_KILL_CLOBBER"; goto done_b3_fk; }
    if (!check_canaries(&gctx_c, ctx_k) || !check_canaries(&gio_c, io_k)) {
        canary_violations++; fail_code = "E_RSI_FAST_KILL_CANARY"; goto done_b3_fk;
    }
    if (rc_k != 64 || memcmp(io_k + 64, BLAKE3_KAT_64B_64, 64) != 0) {
        mismatches++; fail_code = "E_RSI_FAST_KILL_MISMATCH";
        snprintf(fail_detail, sizeof(fail_detail), "Official BLAKE3 64-byte KAT mismatch (rc=%" PRId64 ")", rc_k);
        goto done_b3_fk;
    }

    /* 3. Invalid-op (-44) zero-mutation control */
    uint8_t io_snap[128], ctx_snap[128];
    memcpy(ctx_snap, ctx_k, 128); memcpy(io_snap, io_k, 128);
    calls_executed++;
    if (!invoke_safe(gc_cand.fn, ctx_k, io_k, 0, 0, &rc_k, &clob_k, &sig_k) ||
        rc_k != -44 || clob_k != 0 ||
        memcmp(ctx_k, ctx_snap, 128) != 0 || memcmp(io_k, io_snap, 128) != 0) {
        mismatches++; fail_code = "E_RSI_FAST_KILL_INVALID_OP";
        snprintf(fail_detail, sizeof(fail_detail), "Invalid op=0 did not return -44 with zero mutation (rc=%" PRId64 ")", rc_k);
        goto done_b3_fk;
    }

    /* 4. Randomized differential trials (>= 1,000) across op=1, op=2, and invalid op */
    for (int t = 0; t < trials; t++) {
        reset_canaries(&gctx_b); reset_canaries(&gio_b);
        reset_canaries(&gctx_c); reset_canaries(&gio_c);
        uint8_t *cb = (t & 1) ? gctx_b.ptr_hi : gctx_b.ptr_lo;
        uint8_t *ib = (t & 1) ? gio_b.ptr_lo  : gio_b.ptr_hi;
        uint8_t *cc = (t & 1) ? gctx_c.ptr_hi : gctx_c.ptr_lo;
        uint8_t *ic = (t & 1) ? gio_c.ptr_lo  : gio_c.ptr_hi;
        rng_fill(cb, 128); rng_fill(ib, 128);
        memcpy(cc, cb, 128); memcpy(ic, ib, 128);
        int64_t op = (t % 11 == 10) ? 3 : ((t % 3 == 0) ? 2 : 1);
        int64_t len_arg = (int64_t)rng_u64();

        int64_t rc_b = 0, rc_c = 0;
        uint64_t clob_b = 0, clob_c = 0;
        int sig_b = 0, sig_c = 0;
        calls_executed += 2;
        if (!invoke_safe(base_fn, cb, ib, op, len_arg, &rc_b, &clob_b, &sig_b)) {
            sigsegv++; fail_code = "E_RSI_BASELINE_FAULT"; goto done_b3_fk;
        }
        if (!invoke_safe(gc_cand.fn, cc, ic, op, len_arg, &rc_c, &clob_c, &sig_c)) {
            sigsegv++; fail_code = "E_RSI_FAST_KILL_FAULT";
            snprintf(fail_detail, sizeof(fail_detail), "Candidate trapped signal %d on trial %d", sig_c, t);
            goto done_b3_fk;
        }
        if (clob_c != 0) {
            clobbers++; fail_code = "E_RSI_FAST_KILL_CLOBBER";
            snprintf(fail_detail, sizeof(fail_detail), "Callee-saved clobber 0x%" PRIx64 " on trial %d", clob_c, t);
            goto done_b3_fk;
        }
        if (!check_canaries(&gctx_c, cc) || !check_canaries(&gio_c, ic)) {
            canary_violations++; fail_code = "E_RSI_FAST_KILL_CANARY";
            snprintf(fail_detail, sizeof(fail_detail), "Guard canary violated on trial %d", t);
            goto done_b3_fk;
        }
        if (rc_c != rc_b || memcmp(cc, cb, 128) != 0 || memcmp(ic, ib, 128) != 0) {
            mismatches++; fail_code = "E_RSI_FAST_KILL_MISMATCH";
            snprintf(fail_detail, sizeof(fail_detail), "Differential mismatch on trial %d (op=%" PRId64 ", rc_b=%" PRId64 ", rc_c=%" PRId64 ")", t, op, rc_b, rc_c);
            goto done_b3_fk;
        }
        trials_run++;
    }

done_b3_fk:;
    uint64_t t_end = now_ns();
    double elapsed_ms = (double)(t_end - t_start) / 1e6;
    int passed = (mismatches == 0 && sigsegv == 0 && clobbers == 0 && canary_violations == 0 && trials_run >= (uint64_t)trials);

    printf(
        "{\n"
        "  \"schema\": \"noble-rsi-fast-kill/v1\",\n"
        "  \"kernel\": \"blake3\",\n"
        "  \"passed\": %s,\n"
        "  \"code\": \"%s\",\n"
        "  \"detail\": \"%s\",\n"
        "  \"pinned_cpu\": %d,\n"
        "  \"baseline_code_bytes\": %zu,\n"
        "  \"candidate_code_bytes\": %zu,\n"
        "  \"trials_target\": %d,\n"
        "  \"trials_run\": %" PRIu64 ",\n"
        "  \"calls_executed\": %" PRIu64 ",\n"
        "  \"mismatches\": %" PRIu64 ",\n"
        "  \"sigsegv\": %" PRIu64 ",\n"
        "  \"callee_saved_clobbers\": %" PRIu64 ",\n"
        "  \"canary_violations\": %" PRIu64 ",\n"
        "  \"fast_kill_elapsed_ms\": %.3f\n"
        "}\n",
        passed ? "true" : "false",
        fail_code,
        fail_detail,
        pinned,
        base_code_len,
        gc_cand.code_len,
        trials,
        trials_run,
        calls_executed,
        mismatches,
        sigsegv,
        clobbers,
        canary_violations,
        elapsed_ms
    );

    guard_free(&gctx_b); guard_free(&gio_b);
    guard_free(&gctx_c); guard_free(&gio_c);
    if (!use_clang_base) free_guarded_code(&gc_base);
    free_guarded_code(&gc_cand);
    return 0;
}

static int run_blake3_bench(const char *base_path, const char *cand_path, int samples, int iters, int cpu_id) {
    if (samples < 5 || samples > 501 || iters < 10) {
        fprintf(stderr, "invalid blake3 bench parameters\n");
        return 2;
    }
    int pinned = pin_cpu(cpu_id);
    int use_clang_base = (strcmp(base_path, "clang-o3-native") == 0);
    GuardedCode gc_base = {0};
    noble_poly1305_fn base_fn = clang_blake3_compress_o3_native;
    size_t base_code_len = 0;
    if (!use_clang_base) {
        gc_base = load_guarded_code(base_path);
        base_fn = gc_base.fn;
        base_code_len = gc_base.code_len;
    }
    GuardedCode gc_cand = load_guarded_code(cand_path);

    uint8_t ctx[128] __attribute__((aligned(64)));
    uint8_t io_b[128] __attribute__((aligned(64)));
    uint8_t io_c[128] __attribute__((aligned(64)));
    uint8_t io_g[128] __attribute__((aligned(64)));
    memset(ctx, 0, sizeof(ctx));
    memset(io_b, 0, sizeof(io_b));
    memset(io_c, 0, sizeof(io_c));
    memset(io_g, 0, sizeof(io_g));
    memcpy(ctx, BLAKE3_IV, 32);
    uint32_t blen64 = 64u, flg11 = 11u;
    memcpy(ctx + 40, &blen64, 4);
    memcpy(ctx + 44, &flg11, 4);
    for (int i = 0; i < 64; i++) io_b[i] = io_c[i] = io_g[i] = (uint8_t)i;

    /* Mandatory pre-benchmark bit-for-bit 3-way equivalence check */
    int64_t rb = base_fn(ctx, io_b, 1, 0);
    int64_t rc = gc_cand.fn(ctx, io_c, 1, 0);
    int64_t rg = clang_blake3_compress_o3_native(ctx, io_g, 1, 0);
    if (rb != 64 || rc != 64 || rg != 64 ||
        memcmp(io_b + 64, BLAKE3_KAT_64B_64, 64) != 0 ||
        memcmp(io_c + 64, BLAKE3_KAT_64B_64, 64) != 0 ||
        memcmp(io_g + 64, BLAKE3_KAT_64B_64, 64) != 0) {
        fprintf(stderr, "BLAKE3 BENCH PRECHECK FAILED\n");
        return 4;
    }

    for (int w = 0; w < 5000; w++) {
        (void)base_fn(ctx, io_b, 1, 0);
        (void)gc_cand.fn(ctx, io_c, 1, 0);
        (void)clang_blake3_compress_o3_native(ctx, io_g, 1, 0);
    }

    double *base_ns = (double *)calloc((size_t)samples, sizeof(double));
    double *cand_ns = (double *)calloc((size_t)samples, sizeof(double));
    double *clang_ns = (double *)calloc((size_t)samples, sizeof(double));
    double *base_cyc = (double *)calloc((size_t)samples, sizeof(double));
    double *cand_cyc = (double *)calloc((size_t)samples, sizeof(double));
    double *clang_cyc = (double *)calloc((size_t)samples, sizeof(double));
    if (!base_ns || !cand_ns || !clang_ns || !base_cyc || !cand_cyc || !clang_cyc) {
        perror("calloc");
        return 2;
    }

    int64_t sink = 0;
    for (int s = 0; s < samples; s++) {
        int order = s % 3;
        for (int k = 0; k < 3; k++) {
            int which = (order + k) % 3;
            if (which == 0) {
                uint64_t t0 = now_ns(), c0 = read_rdtscp();
                for (int i = 0; i < iters; i++) {
                    sink ^= base_fn(ctx, io_b, 1, 0);
                    __asm__ __volatile__("" : "+m"(io_b[0]) : "r"(io_b + 64) : "memory");
                }
                uint64_t c1 = read_rdtscp(), t1 = now_ns();
                base_ns[s] = (double)(t1 - t0) / (double)iters;
                base_cyc[s] = (double)(c1 - c0) / (double)iters;
            } else if (which == 1) {
                uint64_t t0 = now_ns(), c0 = read_rdtscp();
                for (int i = 0; i < iters; i++) {
                    sink ^= gc_cand.fn(ctx, io_c, 1, 0);
                    __asm__ __volatile__("" : "+m"(io_c[0]) : "r"(io_c + 64) : "memory");
                }
                uint64_t c1 = read_rdtscp(), t1 = now_ns();
                cand_ns[s] = (double)(t1 - t0) / (double)iters;
                cand_cyc[s] = (double)(c1 - c0) / (double)iters;
            } else {
                uint64_t t0 = now_ns(), c0 = read_rdtscp();
                for (int i = 0; i < iters; i++) {
                    sink ^= clang_blake3_compress_o3_native(ctx, io_g, 1, 0);
                    __asm__ __volatile__("" : "+m"(io_g[0]) : "r"(io_g + 64) : "memory");
                }
                uint64_t c1 = read_rdtscp(), t1 = now_ns();
                clang_ns[s] = (double)(t1 - t0) / (double)iters;
                clang_cyc[s] = (double)(c1 - c0) / (double)iters;
            }
        }
    }

    double b_sum = 0.0, c_sum = 0.0, g_sum = 0.0;
    for (int s = 0; s < samples; s++) {
        b_sum += base_ns[s]; c_sum += cand_ns[s]; g_sum += clang_ns[s];
    }
    qsort(base_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(cand_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(clang_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(base_cyc, (size_t)samples, sizeof(double), cmp_double);
    qsort(cand_cyc, (size_t)samples, sizeof(double), cmp_double);
    qsort(clang_cyc, (size_t)samples, sizeof(double), cmp_double);

    int mid = samples / 2, p10 = samples / 10;
    double b_med = base_ns[mid], c_med = cand_ns[mid], g_med = clang_ns[mid];
    double b_mib = (64.0 / (1024.0 * 1024.0)) / (b_med * 1e-9);
    double c_mib = (64.0 / (1024.0 * 1024.0)) / (c_med * 1e-9);
    double g_mib = (64.0 / (1024.0 * 1024.0)) / (g_med * 1e-9);
    double speedup = b_med / (c_med > 0.0 ? c_med : 1e-9);
    double speedup_vs_clang = g_med / (c_med > 0.0 ? c_med : 1e-9);

    printf(
        "{\n"
        "  \"schema\": \"noble-rsi-zen5-bench-raw/v1\",\n"
        "  \"kernel\": \"blake3\",\n"
        "  \"pinned_cpu\": %d,\n"
        "  \"block_bytes\": 64,\n"
        "  \"samples\": %d,\n"
        "  \"iters_per_sample\": %d,\n"
        "  \"total_calls_per_kernel\": %d,\n"
        "  \"sink_checksum\": %" PRId64 ",\n"
        "  \"baseline\": {\n"
        "    \"code_bytes\": %zu,\n"
        "    \"median_ns\": %.2f,\n"
        "    \"p10_ns\": %.2f,\n"
        "    \"min_ns\": %.2f,\n"
        "    \"mean_ns\": %.2f,\n"
        "    \"median_cycles\": %.1f,\n"
        "    \"mib_per_s\": %.1f\n"
        "  },\n"
        "  \"candidate\": {\n"
        "    \"code_bytes\": %zu,\n"
        "    \"median_ns\": %.2f,\n"
        "    \"p10_ns\": %.2f,\n"
        "    \"min_ns\": %.2f,\n"
        "    \"mean_ns\": %.2f,\n"
        "    \"median_cycles\": %.1f,\n"
        "    \"mib_per_s\": %.1f\n"
        "  },\n"
        "  \"clang_o3_native\": {\n"
        "    \"median_ns\": %.2f,\n"
        "    \"p10_ns\": %.2f,\n"
        "    \"min_ns\": %.2f,\n"
        "    \"mean_ns\": %.2f,\n"
        "    \"median_cycles\": %.1f,\n"
        "    \"mib_per_s\": %.1f\n"
        "  },\n"
        "  \"speedup_x\": %.3f,\n"
        "  \"speedup_vs_clang_x\": %.3f\n"
        "}\n",
        pinned, samples, iters, samples * iters, sink,
        base_code_len, b_med, base_ns[p10], base_ns[0], b_sum / (double)samples, base_cyc[mid], b_mib,
        gc_cand.code_len, c_med, cand_ns[p10], cand_ns[0], c_sum / (double)samples, cand_cyc[mid], c_mib,
        g_med, clang_ns[p10], clang_ns[0], g_sum / (double)samples, clang_cyc[mid], g_mib,
        speedup, speedup_vs_clang
    );

    free(base_ns); free(cand_ns); free(clang_ns);
    free(base_cyc); free(cand_cyc); free(clang_cyc);
    if (!use_clang_base) free_guarded_code(&gc_base);
    free_guarded_code(&gc_cand);
    return 0;
}

int main(int argc, char **argv) {
    const char *mode = NULL;
    const char *kernel = "poly1305";
    const char *base_path = NULL;
    const char *cand_path = NULL;
    int trials = 1200;
    int msg_len = 1024;
    int samples = 61;
    int iters = 2000;
    int cpu_id = 2;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
            mode = argv[++i];
        } else if (strcmp(argv[i], "--kernel") == 0 && i + 1 < argc) {
            kernel = argv[++i];
        } else if (strcmp(argv[i], "--baseline") == 0 && i + 1 < argc) {
            base_path = argv[++i];
        } else if (strcmp(argv[i], "--candidate") == 0 && i + 1 < argc) {
            cand_path = argv[++i];
        } else if (strcmp(argv[i], "--trials") == 0 && i + 1 < argc) {
            trials = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--msg-len") == 0 && i + 1 < argc) {
            msg_len = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--samples") == 0 && i + 1 < argc) {
            samples = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
            iters = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--pin-cpu") == 0 && i + 1 < argc) {
            cpu_id = atoi(argv[++i]);
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    if (!mode || !base_path || !cand_path) {
        fprintf(
            stderr,
            "Usage: zen5_rsi_screen --mode <fast-kill|bench> [--kernel <poly1305|blake3>] "
            "--baseline <BIN> --candidate <BIN> [--trials 1200] [--msg-len 1024] [--samples 61] [--iters 2000] [--pin-cpu 2]\n"
        );
        return 2;
    }

    if (strcmp(kernel, "blake3") == 0) {
        if (strcmp(mode, "fast-kill") == 0) {
            return run_blake3_fast_kill(base_path, cand_path, trials, cpu_id);
        }
        if (strcmp(mode, "bench") == 0) {
            return run_blake3_bench(base_path, cand_path, samples, iters, cpu_id);
        }
        fprintf(stderr, "Unknown mode: %s\n", mode);
        return 2;
    }

    if (strcmp(mode, "fast-kill") == 0) {
        return run_fast_kill(base_path, cand_path, trials, cpu_id);
    }
    if (strcmp(mode, "bench") == 0) {
        return run_bench(base_path, cand_path, msg_len, samples, iters, cpu_id);
    }
    fprintf(stderr, "Unknown mode: %s\n", mode);
    return 2;
}
