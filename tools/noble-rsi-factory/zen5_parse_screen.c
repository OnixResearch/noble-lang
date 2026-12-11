/*
 * zen5_parse_screen.c — Live AMD Zen 5 PROT_NONE + Poisoned-Stack Fast-Kill Screen
 * & Interleaved Quiet-CPU Benchmark vs `clang 21.1.8 -O3 -march=native` for Noble's
 * Multi-Target Parser RSI Engine (`tools/noble-rsi-factory/`, strictly out-of-TCB).
 *
 * Modes:
 *   --mode fast-kill --candidate <BIN> [--baseline <BIN>] [--trials 5120] [--pin-cpu 2]
 *   --mode bench     --baseline <BIN> --candidate <BIN> [--msg-len 4096]
 *                    [--samples 61] [--iters 4000] [--pin-cpu 2]
 *
 * Compile:
 *   NIX_ENFORCE_NO_NATIVE=0 clang -std=c99 -O3 -march=native -c clang_utf8_ref.c -o clang_utf8_ref.o
 *   clang -std=c99 -O2 -Wall -Wextra -Werror zen5_parse_screen.c clang_utf8_ref.o -o zen5_parse_screen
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

typedef int64_t (*noble_parse_fn)(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);

extern int64_t clang_utf8_validate_o3_native(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);

/* SysV AMD64 trampoline: poisons 8 KiB stack with 0xA5A5A5A5DEADBEEF and verifies
 * all 6 callee-saved GPRs (rbx, rbp, r12, r13, r14, r15) are preserved bit-for-bit. */
extern int64_t call_parse_checked(
    noble_parse_fn fn,
    uint8_t *ctx,
    uint8_t *io,
    int64_t op,
    int64_t len,
    uint64_t *clobber_mask_out
);

__asm__(
    ".text\n"
    ".p2align 4\n"
    ".globl call_parse_checked\n"
    ".type call_parse_checked, @function\n"
    "call_parse_checked:\n"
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
    ".size call_parse_checked, .-call_parse_checked\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
);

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

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t read_rdtscp(void) {
    uint32_t lo = 0, hi = 0, aux = 0;
    __asm__ __volatile__("rdtscp" : "=a"(lo), "=d"(hi), "=c"(aux));
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static void pin_to_cpu(int cpu) {
    if (cpu < 0) return;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    (void)sched_setaffinity(0, sizeof(set), &set);
}

typedef struct {
    void *base;
    size_t total_len;
    noble_parse_fn fn;
    size_t code_len;
} MappedCode;

static int map_code_wx_clean(const char *path, MappedCode *out) {
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    struct stat st;
    if (fstat(fileno(f), &st) != 0 || st.st_size <= 0 || st.st_size > 1024 * 1024) {
        fclose(f);
        return -1;
    }
    size_t code_len = (size_t)st.st_size;
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_pages = ((code_len + ps - 1) / ps) * ps;
    size_t total_len = ps + code_pages + ps;

    uint8_t *base = mmap(NULL, total_len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        fclose(f);
        return -1;
    }
    uint8_t *rx_page = base + ps;
    if (mprotect(rx_page, code_pages, PROT_READ | PROT_WRITE) != 0) {
        munmap(base, total_len);
        fclose(f);
        return -1;
    }
    memset(rx_page, 0xCC, code_pages);
    if (fread(rx_page, 1, code_len, f) != code_len) {
        munmap(base, total_len);
        fclose(f);
        return -1;
    }
    fclose(f);
    if (mprotect(rx_page, code_pages, PROT_READ | PROT_EXEC) != 0) {
        munmap(base, total_len);
        return -1;
    }
    out->base = base;
    out->total_len = total_len;
    out->fn = (noble_parse_fn)(uintptr_t)rx_page;
    out->code_len = code_len;
    return 0;
}

static void unmap_code(MappedCode *mc) {
    if (mc->base) {
        munmap(mc->base, mc->total_len);
        mc->base = NULL;
    }
}

typedef struct {
    uint8_t *base;
    size_t total_len;
    uint8_t *rw_base;
    size_t rw_len;
} GuardedBuf;

static int alloc_guarded_buf(size_t data_len, GuardedBuf *out) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t rw_len = ((data_len + ps - 1) / ps) * ps;
    size_t total_len = ps + rw_len + ps;
    uint8_t *base = mmap(NULL, total_len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return -1;
    if (mprotect(base + ps, rw_len, PROT_READ | PROT_WRITE) != 0) {
        munmap(base, total_len);
        return -1;
    }
    out->base = base;
    out->total_len = total_len;
    out->rw_base = base + ps;
    out->rw_len = rw_len;
    return 0;
}

static void free_guarded_buf(GuardedBuf *gb) {
    if (gb->base) {
        munmap(gb->base, gb->total_len);
        gb->base = NULL;
    }
}

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;
static inline uint64_t next_u64(void) {
    uint64_t x = g_rng;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    g_rng = x;
    return x;
}

static size_t fill_valid_utf8(uint8_t *dst, size_t max_len, int ascii_bias_pct) {
    size_t pos = 0;
    while (pos < max_len) {
        uint64_t r = next_u64();
        int pick = (int)(r % 100);
        if (pick < ascii_bias_pct || max_len - pos < 2) {
            dst[pos++] = (uint8_t)(r & 0x7Fu);
        } else if (pick < ascii_bias_pct + (100 - ascii_bias_pct) / 3 || max_len - pos < 3) {
            uint32_t cp = 0x80u + (uint32_t)(r % (0x800u - 0x80u));
            dst[pos++] = (uint8_t)(0xC0u | (cp >> 6));
            dst[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        } else if (pick < ascii_bias_pct + 2 * (100 - ascii_bias_pct) / 3 || max_len - pos < 4) {
            uint32_t cp = 0x800u + (uint32_t)(r % (0x10000u - 0x800u));
            if (cp >= 0xD800u && cp <= 0xDFFFu) cp = 0xE000u + (cp & 0xFFu);
            dst[pos++] = (uint8_t)(0xE0u | (cp >> 12));
            dst[pos++] = (uint8_t)(0x80u | ((cp >> 6) & 0x3Fu));
            dst[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        } else {
            uint32_t cp = 0x10000u + (uint32_t)(r % (0x110000u - 0x10000u));
            dst[pos++] = (uint8_t)(0xF0u | (cp >> 18));
            dst[pos++] = (uint8_t)(0x80u | ((cp >> 12) & 0x3Fu));
            dst[pos++] = (uint8_t)(0x80u | ((cp >> 6) & 0x3Fu));
            dst[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        }
    }
    return pos;
}

typedef struct {
    int64_t calls;
    int64_t mismatches;
    int64_t sigsegv;
    int64_t callee_saved_clobbers;
    int64_t canary_violations;
    int64_t mutation_violations;
    const char *first_fail_case;
    int64_t first_expected;
    int64_t first_actual;
} ScreenStats;

static int run_one_check(
    noble_parse_fn cand_fn,
    noble_parse_fn base_fn,
    GuardedBuf *ctx_gb,
    GuardedBuf *io_gb,
    const uint8_t *data,
    size_t len,
    int64_t op,
    int64_t call_len,
    int upper_edge,
    const char *case_name,
    ScreenStats *st
) {
    size_t usable_io = io_gb->rw_len;
    size_t actual_copy = len <= usable_io ? len : usable_io;
    uint8_t *ctx_ptr = upper_edge ? (ctx_gb->rw_base + ctx_gb->rw_len - 128) : ctx_gb->rw_base;
    uint8_t *io_ptr = upper_edge ? (io_gb->rw_base + io_gb->rw_len - actual_copy) : io_gb->rw_base;

    memset(ctx_gb->rw_base, 0x5A, ctx_gb->rw_len);
    memset(io_gb->rw_base, 0x5A, io_gb->rw_len);
    if (actual_copy > 0 && data) {
        memcpy(io_ptr, data, actual_copy);
    }

    int64_t expected = clang_utf8_validate_o3_native(ctx_ptr, io_ptr, op, call_len);
    if (base_fn) {
        uint64_t base_clob = 0;
        int64_t brc = call_parse_checked(base_fn, ctx_ptr, io_ptr, op, call_len, &base_clob);
        if (brc != expected || base_clob != 0) {
            st->mismatches++;
            if (!st->first_fail_case) {
                st->first_fail_case = "baseline_vs_clang_mismatch";
                st->first_expected = expected;
                st->first_actual = brc;
            }
            return -1;
        }
    }

    uint64_t clobber = 0;
    int64_t actual = 0;
    g_fault_sig = 0;
    if (sigsetjmp(g_fault_jmp, 1) == 0) {
        g_fault_armed = 1;
        actual = call_parse_checked(cand_fn, ctx_ptr, io_ptr, op, call_len, &clobber);
        g_fault_armed = 0;
    } else {
        st->calls++;
        st->sigsegv++;
        if (!st->first_fail_case) {
            st->first_fail_case = case_name;
            st->first_expected = expected;
            st->first_actual = -(1000 + g_fault_sig);
        }
        return -1;
    }
    st->calls++;

    if (clobber != 0) {
        st->callee_saved_clobbers++;
        if (!st->first_fail_case) {
            st->first_fail_case = "callee_saved_clobber";
            st->first_expected = 0;
            st->first_actual = (int64_t)clobber;
        }
        return -1;
    }

    /* Verify strict zero-mutation of ctx and io (read-only contract) and boundary canaries */
    for (size_t i = 0; i < 128; i++) {
        if (ctx_ptr[i] != 0x5A) {
            st->mutation_violations++;
            if (!st->first_fail_case) st->first_fail_case = "ctx_mutated";
            return -1;
        }
    }
    if (actual_copy > 0 && data && memcmp(io_ptr, data, actual_copy) != 0) {
        st->mutation_violations++;
        if (!st->first_fail_case) st->first_fail_case = "io_mutated";
        return -1;
    }
    if (!upper_edge && actual_copy < io_gb->rw_len && io_gb->rw_base[actual_copy] != 0x5A) {
        st->canary_violations++;
        if (!st->first_fail_case) st->first_fail_case = "io_canary_overrun";
        return -1;
    }

    if (actual != expected) {
        st->mismatches++;
        if (!st->first_fail_case) {
            st->first_fail_case = case_name;
            st->first_expected = expected;
            st->first_actual = actual;
        }
        return -1;
    }
    return 0;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static int run_fast_kill(const char *cand_path, const char *base_path, int trials, int pin_cpu) {
    pin_to_cpu(pin_cpu);
    install_fault_handlers();

    MappedCode cand = {0}, base = {0};
    if (map_code_wx_clean(cand_path, &cand) != 0) {
        fprintf(stderr, "Failed mapping candidate %s\n", cand_path);
        return 2;
    }
    if (base_path && map_code_wx_clean(base_path, &base) != 0) {
        unmap_code(&cand);
        fprintf(stderr, "Failed mapping baseline %s\n", base_path);
        return 2;
    }

    GuardedBuf ctx_gb = {0}, io_gb = {0};
    if (alloc_guarded_buf(128, &ctx_gb) != 0 || alloc_guarded_buf(65536, &io_gb) != 0) {
        fprintf(stderr, "Failed allocating PROT_NONE guarded buffers\n");
        return 2;
    }

    ScreenStats st;
    memset(&st, 0, sizeof(st));
    uint64_t t_start = now_ns();

    /* 1. ABI negative controls (bad op, bad len > 65536, negative len) */
    const uint8_t sample_ok[4] = {'A', 'B', 'C', 'D'};
    if (run_one_check(cand.fn, base.fn, &ctx_gb, &io_gb, sample_ok, 4, 0, 4, 0, "bad_op_0", &st) != 0) goto done;
    if (run_one_check(cand.fn, base.fn, &ctx_gb, &io_gb, sample_ok, 4, 2, 4, 1, "bad_op_2", &st) != 0) goto done;
    if (run_one_check(cand.fn, base.fn, &ctx_gb, &io_gb, sample_ok, 4, 1, 65537, 0, "bad_len_65537", &st) != 0) goto done;
    if (run_one_check(cand.fn, base.fn, &ctx_gb, &io_gb, sample_ok, 4, 1, -1, 1, "bad_len_neg1", &st) != 0) goto done;

    /* 2. Targeted RFC 3629 hostile & boundary KATs */
    static const struct { const char *name; uint8_t bytes[8]; size_t len; } kats[] = {
        {"empty", {0}, 0},
        {"ascii_1", {'Z'}, 1},
        {"valid_2b_min", {0xC2, 0x80}, 2},
        {"valid_2b_max", {0xDF, 0xBF}, 2},
        {"valid_3b_min", {0xE0, 0xA0, 0x80}, 3},
        {"valid_3b_pre_surr", {0xED, 0x9F, 0xBF}, 3},
        {"valid_3b_post_surr", {0xEE, 0x80, 0x80}, 3},
        {"valid_4b_min", {0xF0, 0x90, 0x80, 0x80}, 4},
        {"valid_4b_max", {0xF4, 0x8F, 0xBF, 0xBF}, 4},
        {"overlong_2b_c0", {0xC0, 0x80}, 2},
        {"overlong_2b_c1", {0xC1, 0xBF}, 2},
        {"overlong_3b_e0_80", {0xE0, 0x80, 0x80}, 3},
        {"overlong_3b_e0_9f", {0xE0, 0x9F, 0xBF}, 3},
        {"overlong_4b_f0_80", {0xF0, 0x80, 0x80, 0x80}, 4},
        {"overlong_4b_f0_8f", {0xF0, 0x8F, 0xBF, 0xBF}, 4},
        {"surrogate_d800", {0xED, 0xA0, 0x80}, 3},
        {"surrogate_dfff", {0xED, 0xBF, 0xBF}, 3},
        {"above_10ffff_f4", {0xF4, 0x90, 0x80, 0x80}, 4},
        {"lead_f5", {0xF5, 0x80, 0x80, 0x80}, 4},
        {"lead_ff", {0xFF}, 1},
        {"trunc_2b", {0xC2}, 1},
        {"trunc_3b_1", {0xE2}, 1},
        {"trunc_3b_2", {0xE2, 0x82}, 2},
        {"trunc_4b_3", {0xF0, 0x9F, 0x98}, 3},
        {"unexpected_cont_80", {0x80}, 1},
        {"unexpected_cont_bf", {0xBF}, 1},
    };
    for (size_t k = 0; k < sizeof(kats) / sizeof(kats[0]); k++) {
        if (run_one_check(cand.fn, base.fn, &ctx_gb, &io_gb, kats[k].bytes, kats[k].len, 1,
                          (int64_t)kats[k].len, (int)(k & 1), kats[k].name, &st) != 0) {
            goto done;
        }
    }

    /* 3. SIMD boundary sweep (0..135 B pure ASCII + single hostile byte at every offset 0..130) */
    uint8_t work[4096];
    for (size_t l = 0; l <= 135; l++) {
        memset(work, 'x', l);
        if (run_one_check(cand.fn, base.fn, &ctx_gb, &io_gb, work, l, 1, (int64_t)l,
                          (int)(l & 1), "ascii_len_sweep", &st) != 0) {
            goto done;
        }
        if (l > 0) {
            work[l - 1] = 0x80;
            if (run_one_check(cand.fn, base.fn, &ctx_gb, &io_gb, work, l, 1, (int64_t)l,
                              1, "ascii_tail_invalid_sweep", &st) != 0) {
                goto done;
            }
        }
    }

    /* 4. Randomized differential fuzzing (>= 5,000 total calls across ASCII, multibyte, hostile mutations) */
    int target_trials = trials < 5000 ? 5000 : trials;
    for (int t = 0; t < target_trials; t++) {
        uint64_t r = next_u64();
        size_t len = (t % 17 == 0) ? (size_t)(1024 + (r % 3072)) : (size_t)(1 + (r % 256));
        int mode = t % 5;
        if (mode == 0) {
            fill_valid_utf8(work, len, 100); /* pure ASCII (exercises 64B + 32B AVX2 fast paths) */
        } else if (mode == 1) {
            fill_valid_utf8(work, len, 75);  /* mixed ASCII + multibyte */
        } else if (mode == 2) {
            fill_valid_utf8(work, len, 15);  /* dense multibyte UTF-8 */
        } else if (mode == 3) {
            fill_valid_utf8(work, len, 70);
            /* Inject a targeted hostile RFC 3629 violation at a random offset */
            size_t pos = (size_t)(next_u64() % len);
            int atk = (int)(next_u64() % 5);
            if (atk == 0) {
                work[pos] = 0xC0;
                if (pos + 1 < len) work[pos + 1] = 0x80;
            } else if (atk == 1 && pos + 2 < len) {
                work[pos] = 0xED; work[pos + 1] = 0xA0; work[pos + 2] = 0x80;
            } else if (atk == 2 && pos + 3 < len) {
                work[pos] = 0xF4; work[pos + 1] = 0x90; work[pos + 2] = 0x80; work[pos + 3] = 0x80;
            } else if (atk == 3 && pos + 2 < len) {
                work[pos] = 0xE0; work[pos + 1] = 0x9F; work[pos + 2] = 0xBF;
            } else {
                work[pos] = (uint8_t)(0x80u + (next_u64() % 0x40u));
            }
        } else {
            for (size_t i = 0; i < len; i++) work[i] = (uint8_t)(next_u64() & 0xFFu);
        }
        if (run_one_check(cand.fn, base.fn, &ctx_gb, &io_gb, work, len, 1, (int64_t)len,
                          (t & 1), "random_utf8_fuzz", &st) != 0) {
            goto done;
        }
    }

done:;
    uint64_t t_end = now_ns();
    double elapsed_ms = (double)(t_end - t_start) / 1e6;
    int passed = (st.mismatches == 0 && st.sigsegv == 0 && st.callee_saved_clobbers == 0 &&
                  st.canary_violations == 0 && st.mutation_violations == 0);

    printf("{\n");
    printf("  \"schema\": \"noble-parse-zen5-fast-kill/v1\",\n");
    printf("  \"passed\": %s,\n", passed ? "true" : "false");
    printf("  \"code\": \"%s\",\n", passed ? "OK" : (st.sigsegv ? "E_RSI_FAST_KILL_FAULT" : "E_RSI_FAST_KILL_MISMATCH"));
    printf("  \"calls\": %" PRId64 ",\n", st.calls);
    printf("  \"mismatches\": %" PRId64 ",\n", st.mismatches);
    printf("  \"sigsegv\": %" PRId64 ",\n", st.sigsegv);
    printf("  \"callee_saved_clobbers\": %" PRId64 ",\n", st.callee_saved_clobbers);
    printf("  \"canary_violations\": %" PRId64 ",\n", st.canary_violations);
    printf("  \"mutation_violations\": %" PRId64 ",\n", st.mutation_violations);
    printf("  \"candidate_size_bytes\": %zu,\n", cand.code_len);
    printf("  \"fast_kill_elapsed_ms\": %.3f,\n", elapsed_ms);
    printf("  \"first_fail_case\": \"%s\",\n", st.first_fail_case ? st.first_fail_case : "");
    printf("  \"first_expected\": %" PRId64 ",\n", st.first_expected);
    printf("  \"first_actual\": %" PRId64 "\n", st.first_actual);
    printf("}\n");

    free_guarded_buf(&ctx_gb);
    free_guarded_buf(&io_gb);
    unmap_code(&cand);
    unmap_code(&base);
    return passed ? 0 : 1;
}

static int run_bench(
    const char *base_path,
    const char *cand_path,
    size_t msg_len,
    int samples,
    int iters,
    int pin_cpu
) {
    pin_to_cpu(pin_cpu);
    MappedCode base = {0}, cand = {0};
    if (map_code_wx_clean(base_path, &base) != 0 || map_code_wx_clean(cand_path, &cand) != 0) {
        fprintf(stderr, "Failed mapping bench binaries\n");
        return 2;
    }

    uint8_t ctx[128] = {0};
    uint8_t *ascii_buf = malloc(msg_len);
    uint8_t *mixed_buf = malloc(msg_len);
    if (!ascii_buf || !mixed_buf) return 2;
    for (size_t i = 0; i < msg_len; i++) ascii_buf[i] = (uint8_t)('a' + (i % 26));
    fill_valid_utf8(mixed_buf, msg_len, 80);

    /* Parity check before timing */
    int64_t r_cl_a = clang_utf8_validate_o3_native(ctx, ascii_buf, 1, (int64_t)msg_len);
    int64_t r_bs_a = base.fn(ctx, ascii_buf, 1, (int64_t)msg_len);
    int64_t r_cn_a = cand.fn(ctx, ascii_buf, 1, (int64_t)msg_len);
    int64_t r_cl_m = clang_utf8_validate_o3_native(ctx, mixed_buf, 1, (int64_t)msg_len);
    int64_t r_bs_m = base.fn(ctx, mixed_buf, 1, (int64_t)msg_len);
    int64_t r_cn_m = cand.fn(ctx, mixed_buf, 1, (int64_t)msg_len);
    if (r_cl_a != 0 || r_bs_a != 0 || r_cn_a != 0 || r_cl_m != 0 || r_bs_m != 0 || r_cn_m != 0) {
        fprintf(stderr, "Bench parity check failed!\n");
        return 1;
    }

    double *b_ns = calloc((size_t)samples, sizeof(double));
    double *c_ns = calloc((size_t)samples, sizeof(double));
    double *cl_ns = calloc((size_t)samples, sizeof(double));
    double *cm_ns = calloc((size_t)samples, sizeof(double));
    double *clm_ns = calloc((size_t)samples, sizeof(double));
    volatile int64_t sink = 0;

    /* Warmup */
    for (int i = 0; i < 200; i++) {
        sink += base.fn(ctx, ascii_buf, 1, (int64_t)msg_len);
        sink += cand.fn(ctx, ascii_buf, 1, (int64_t)msg_len);
        sink += clang_utf8_validate_o3_native(ctx, ascii_buf, 1, (int64_t)msg_len);
    }

    uint64_t cyc_c_start = read_rdtscp();
    for (int s = 0; s < samples; s++) {
        uint64_t t0 = now_ns();
        for (int i = 0; i < iters; i++) sink += base.fn(ctx, ascii_buf, 1, (int64_t)msg_len);
        uint64_t t1 = now_ns();
        b_ns[s] = (double)(t1 - t0) / (double)iters;

        t0 = now_ns();
        for (int i = 0; i < iters; i++) sink += cand.fn(ctx, ascii_buf, 1, (int64_t)msg_len);
        t1 = now_ns();
        c_ns[s] = (double)(t1 - t0) / (double)iters;

        t0 = now_ns();
        for (int i = 0; i < iters; i++) sink += clang_utf8_validate_o3_native(ctx, ascii_buf, 1, (int64_t)msg_len);
        t1 = now_ns();
        cl_ns[s] = (double)(t1 - t0) / (double)iters;

        t0 = now_ns();
        for (int i = 0; i < iters; i++) sink += cand.fn(ctx, mixed_buf, 1, (int64_t)msg_len);
        t1 = now_ns();
        cm_ns[s] = (double)(t1 - t0) / (double)iters;

        t0 = now_ns();
        for (int i = 0; i < iters; i++) sink += clang_utf8_validate_o3_native(ctx, mixed_buf, 1, (int64_t)msg_len);
        t1 = now_ns();
        clm_ns[s] = (double)(t1 - t0) / (double)iters;
    }
    uint64_t cyc_c_end = read_rdtscp();
    (void)cyc_c_start; (void)cyc_c_end; (void)sink;

    qsort(b_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(c_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(cl_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(cm_ns, (size_t)samples, sizeof(double), cmp_double);
    qsort(clm_ns, (size_t)samples, sizeof(double), cmp_double);

    int mid = samples / 2;
    double base_med = b_ns[mid];
    double cand_med = c_ns[mid];
    double clang_med = cl_ns[mid];
    double cand_mixed_med = cm_ns[mid];
    double clang_mixed_med = clm_ns[mid];

    double base_mbps = ((double)msg_len * 1000.0) / base_med;
    double cand_mbps = ((double)msg_len * 1000.0) / cand_med;
    double clang_mbps = ((double)msg_len * 1000.0) / clang_med;
    double cand_mixed_mbps = ((double)msg_len * 1000.0) / cand_mixed_med;
    double clang_mixed_mbps = ((double)msg_len * 1000.0) / clang_mixed_med;

    printf("{\n");
    printf("  \"schema\": \"noble-parse-zen5-bench/v1\",\n");
    printf("  \"msg_len_bytes\": %zu,\n", msg_len);
    printf("  \"samples\": %d,\n", samples);
    printf("  \"iters_per_sample\": %d,\n", iters);
    printf("  \"pin_cpu\": %d,\n", pin_cpu);
    printf("  \"baseline_size_bytes\": %zu,\n", base.code_len);
    printf("  \"candidate_size_bytes\": %zu,\n", cand.code_len);
    printf("  \"baseline_median_ns\": %.2f,\n", base_med);
    printf("  \"candidate_median_ns\": %.2f,\n", cand_med);
    printf("  \"clang_o3_native_median_ns\": %.2f,\n", clang_med);
    printf("  \"baseline_mbps\": %.1f,\n", base_mbps);
    printf("  \"candidate_mbps\": %.1f,\n", cand_mbps);
    printf("  \"clang_o3_native_mbps\": %.1f,\n", clang_mbps);
    printf("  \"speedup_vs_baseline_x\": %.2f,\n", base_med / cand_med);
    printf("  \"speedup_vs_clang_x\": %.2f,\n", clang_med / cand_med);
    printf("  \"mixed_utf8_candidate_median_ns\": %.2f,\n", cand_mixed_med);
    printf("  \"mixed_utf8_clang_median_ns\": %.2f,\n", clang_mixed_med);
    printf("  \"mixed_utf8_candidate_mbps\": %.1f,\n", cand_mixed_mbps);
    printf("  \"mixed_utf8_clang_mbps\": %.1f,\n", clang_mixed_mbps);
    printf("  \"mixed_utf8_speedup_vs_clang_x\": %.2f,\n", clang_mixed_med / cand_mixed_med);
    printf("  \"speedup_ok\": %s,\n", (cand_med < base_med) ? "true" : "false");
    printf("  \"beats_clang_ok\": %s\n", (cand_med < clang_med) ? "true" : "false");
    printf("}\n");

    free(ascii_buf); free(mixed_buf);
    free(b_ns); free(c_ns); free(cl_ns); free(cm_ns); free(clm_ns);
    unmap_code(&base);
    unmap_code(&cand);
    return 0;
}

int main(int argc, char **argv) {
    const char *mode = NULL;
    const char *cand_path = NULL;
    const char *base_path = NULL;
    int trials = 5120;
    size_t msg_len = 4096;
    int samples = 61;
    int iters = 4000;
    int pin_cpu = 2;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) mode = argv[++i];
        else if (strcmp(argv[i], "--candidate") == 0 && i + 1 < argc) cand_path = argv[++i];
        else if (strcmp(argv[i], "--baseline") == 0 && i + 1 < argc) base_path = argv[++i];
        else if (strcmp(argv[i], "--trials") == 0 && i + 1 < argc) trials = atoi(argv[++i]);
        else if (strcmp(argv[i], "--msg-len") == 0 && i + 1 < argc) msg_len = (size_t)strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--samples") == 0 && i + 1 < argc) samples = atoi(argv[++i]);
        else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) iters = atoi(argv[++i]);
        else if (strcmp(argv[i], "--pin-cpu") == 0 && i + 1 < argc) pin_cpu = atoi(argv[++i]);
    }
    if (!mode || !cand_path) {
        fprintf(stderr, "Usage: zen5_parse_screen --mode <fast-kill|bench> --candidate <BIN> [--baseline <BIN>]\n");
        return 2;
    }
    if (strcmp(mode, "fast-kill") == 0) {
        return run_fast_kill(cand_path, base_path, trials, pin_cpu);
    }
    if (strcmp(mode, "bench") == 0) {
        if (!base_path) {
            fprintf(stderr, "--mode bench requires --baseline <BIN>\n");
            return 2;
        }
        return run_bench(base_path, cand_path, msg_len, samples, iters, pin_cpu);
    }
    fprintf(stderr, "Unknown mode '%s'\n", mode);
    return 2;
}
