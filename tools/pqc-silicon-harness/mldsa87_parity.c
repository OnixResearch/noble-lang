#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef int64_t (*sw_fn_t)(void *p0, void *p1, int64_t a2, int64_t a3);

__attribute__((noinline))
static void poison_stack_frame(void) {
    volatile uint64_t poison_buf[512];
    for (int i = 0; i < 512; i++) poison_buf[i] = 0xdeadbeefcafebabeULL ^ (uint64_t)i;
    (void)poison_buf[0];
}

__attribute__((noinline))
static int64_t call_checked_abi(sw_fn_t fn, void *p0, void *p1, int64_t a2, int64_t a3, int *clobber_flag) {
    poison_stack_frame();
    uint64_t saved_before[6], saved_after[6];
    int64_t ret;
    register void *r_rdi __asm__("rdi") = p0;
    register void *r_rsi __asm__("rsi") = p1;
    register int64_t r_rdx __asm__("rdx") = a2;
    register int64_t r_rcx __asm__("rcx") = a3;
    register sw_fn_t r_r10 __asm__("r10") = fn;
    __asm__ volatile(
        "movq %%rbx, 0(%[sb])\n\t"
        "movq %%rbp, 8(%[sb])\n\t"
        "movq %%r12, 16(%[sb])\n\t"
        "movq %%r13, 24(%[sb])\n\t"
        "movq %%r14, 32(%[sb])\n\t"
        "movq %%r15, 40(%[sb])\n\t"
        "pushq %[sa]\n\t"
        "subq $8, %%rsp\n\t"
        "call *%[fn]\n\t"
        "addq $8, %%rsp\n\t"
        "popq %%r11\n\t"
        "movq %%rbx, 0(%%r11)\n\t"
        "movq %%rbp, 8(%%r11)\n\t"
        "movq %%r12, 16(%%r11)\n\t"
        "movq %%r13, 24(%%r11)\n\t"
        "movq %%r14, 32(%%r11)\n\t"
        "movq %%r15, 40(%%r11)\n\t"
        : "=a"(ret), "+r"(r_rdi), "+r"(r_rsi), "+r"(r_rdx), "+r"(r_rcx), "+r"(r_r10)
        : [fn] "r"(r_r10), [sb] "r"(saved_before), [sa] "r"(saved_after)
        : "r8", "r9", "r11", "memory", "cc"
    );
    for (int i = 0; i < 6; i++) {
        if (saved_before[i] != saved_after[i]) *clobber_flag = 1;
    }
    return ret;
}

static void *alloc_guarded(size_t size, void **base_out, size_t *map_len_out) {
    size_t page = 4096;
    size_t data_pages = (size + page - 1) / page;
    size_t total = (data_pages + 2) * page;
    uint8_t *base = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap"); exit(1); }
    if (mprotect(base, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(1); }
    if (mprotect(base + (data_pages + 1) * page, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(1); }
    *base_out = base;
    *map_len_out = total;
    return base + (data_pages + 1) * page - size;
}

static uint64_t rng_state = 0x20487c5a20260001ULL;
static uint64_t next_u64(void) {
    rng_state = rng_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return rng_state;
}

static const uint32_t Q = 8380417U;
static const int32_t GAMMA2 = 261888;
static const int32_t TWO_GAMMA2 = 523776;
static const uint32_t NORM_BOUND = 524168U;
static const uint32_t OMEGA = 75U;

static void schoolbook_negacyclic(const uint32_t *a, const uint32_t *b, uint32_t *out) {
    int64_t acc[256];
    memset(acc, 0, sizeof(acc));
    for (int i = 0; i < 256; i++) {
        for (int j = 0; j < 256; j++) {
            int64_t p = (int64_t)a[i] * (int64_t)b[j];
            if (i + j < 256) acc[i + j] += p;
            else acc[i + j - 256] -= p;
        }
    }
    for (int i = 0; i < 256; i++) {
        int64_t v = acc[i] % (int64_t)Q;
        if (v < 0) v += Q;
        out[i] = (uint32_t)v;
    }
}

static void ref_power2round(uint32_t r, uint32_t *r1_out, int32_t *r0_out) {
    int32_t r0 = (int32_t)(r % 8192U);
    if (r0 > 4096) r0 -= 8192;
    *r0_out = r0;
    *r1_out = (uint32_t)(((int64_t)r - (int64_t)r0) / 8192);
}

static void ref_decompose(uint32_t r, uint32_t *r1_out, int32_t *r0_out) {
    int32_t r0 = (int32_t)(r % (uint32_t)TWO_GAMMA2);
    if (r0 > GAMMA2) r0 -= TWO_GAMMA2;
    if ((int64_t)r - (int64_t)r0 == (int64_t)(Q - 1U)) {
        *r1_out = 0;
        *r0_out = r0 - 1;
    } else {
        *r1_out = (uint32_t)(((int64_t)r - (int64_t)r0) / TWO_GAMMA2);
        *r0_out = r0;
    }
}

static uint32_t ref_highbits(uint32_t r) {
    uint32_t r1; int32_t r0;
    ref_decompose(r, &r1, &r0);
    return r1;
}

static sw_fn_t load_sym(const char *so_path, const char *sym) {
    void *h = dlopen(so_path, RTLD_NOW);
    if (!h) { fprintf(stderr, "dlopen %s failed: %s\n", so_path, dlerror()); exit(1); }
    sw_fn_t fn = (sw_fn_t)dlsym(h, sym);
    if (!fn) { fprintf(stderr, "dlsym %s failed: %s\n", sym, dlerror()); exit(1); }
    return fn;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <build-dir>\n", argv[0]);
        return 2;
    }
    const char *dir = argv[1];
    char path[512];
    const char *modes[2] = { "sw", "ra" };
    int clobbers = 0;
    uint64_t total_calls = 0;
    uint64_t mismatches = 0;
    uint64_t usehint_invalid_regression_calls = 0;
    uint64_t checknorm_geq_regression_calls = 0;

    void *b0, *b1; size_t l0, l1;

    uint32_t zeros256[256];
    memset(zeros256, 0, sizeof(zeros256));

    for (int m = 0; m < 2; m++) {
        /* --- 1. NTT Kernel --- */
        snprintf(path, sizeof(path), "%s/ml_dsa87_ntt_%s.so", dir, modes[m]);
        sw_fn_t fn_ntt = load_sym(path, "ml_dsa87_ntt_exec");
        uint8_t *ctx = alloc_guarded(2048, &b0, &l0);
        uint32_t *io = alloc_guarded(4096, &b1, &l1);

        for (int i = 0; i < 400; i++) {
            uint64_t a = (i == 0) ? 0ULL : (i == 1) ? ((uint64_t)Q * (1ULL << 32) - 1ULL) :
                         (next_u64() % ((uint64_t)Q * (1ULL << 32)));
            int64_t got = call_checked_abi(fn_ntt, ctx, io, 4, (int64_t)a, &clobbers);
            total_calls++;
            if (got < 0 || (uint64_t)got >= Q || (((__uint128_t)got << 32) % Q) != (a % Q)) {
                fprintf(stderr, "[%s] montReduce mismatch at i=%d\n", modes[m], i);
                mismatches++;
            }
            uint64_t x = (i == 0) ? 0ULL : (i == 1) ? 0xffffffffULL : (i == 2) ? Q : (next_u64() & 0xffffffffULL);
            int64_t bgot = call_checked_abi(fn_ntt, ctx, io, 5, (int64_t)x, &clobbers);
            total_calls++;
            if ((uint64_t)bgot != (x % Q)) {
                fprintf(stderr, "[%s] barrettReduce mismatch at i=%d\n", modes[m], i);
                mismatches++;
            }
        }
        if (call_checked_abi(fn_ntt, ctx, io, 99, 0, &clobbers) != -44) mismatches++;
        total_calls++;

        uint32_t pa[256], pb[256], pref[256], fa[256], fb[256];
        for (int tc = 0; tc < 120; tc++) {
            if (tc == 0) {
                memset(pa, 0, sizeof(pa)); memset(pb, 0, sizeof(pb));
                pa[1] = 1; pb[255] = 1;
            } else {
                for (int i = 0; i < 256; i++) {
                    pa[i] = (uint32_t)(next_u64() % Q);
                    pb[i] = (uint32_t)(next_u64() % Q);
                }
            }
            schoolbook_negacyclic(pa, pb, pref);
            memcpy(io, pa, 1024);
            if (call_checked_abi(fn_ntt, ctx, io, 1, 0, &clobbers) != 0) mismatches++;
            total_calls++;
            memcpy(fa, io, 1024);

            memcpy(io, pb, 1024);
            if (call_checked_abi(fn_ntt, ctx, io, 1, 0, &clobbers) != 0) mismatches++;
            total_calls++;
            memcpy(fb, io, 1024);

            memcpy(io, fa, 1024);
            memcpy(io + 256, fb, 1024);
            if (call_checked_abi(fn_ntt, ctx, io, 3, 0, &clobbers) != 0) mismatches++;
            total_calls++;

            memcpy(io, io + 512, 1024);
            if (call_checked_abi(fn_ntt, ctx, io, 2, 0, &clobbers) != 0) mismatches++;
            total_calls++;

            if (memcmp(io, pref, 1024) != 0) {
                fprintf(stderr, "[%s] NTT mul mismatch at tc=%d\n", modes[m], tc);
                mismatches++;
            }
        }
        munmap(b0, l0); munmap(b1, l1);

        /* --- 2. Poly Kernel --- */
        snprintf(path, sizeof(path), "%s/ml_dsa87_poly_%s.so", dir, modes[m]);
        sw_fn_t fn_poly = load_sym(path, "ml_dsa87_poly_exec");
        uint8_t *pctx = alloc_guarded(64, &b0, &l0);
        uint32_t *pio = alloc_guarded(4096, &b1, &l1);

        const uint32_t edges[18] = {
            0, 1, 4095, 4096, 4097, 8191, 8192,
            261887, 261888, 261889, 523775, 523776,
            8118527, 8118528, 8118529, 8118530, 8380415, 8380416
        };
        for (int tc = 0; tc < 200; tc++) {
            for (int i = 0; i < 256; i++) {
                pio[i] = (tc == 0 && i < 18) ? edges[i] : (uint32_t)(next_u64() % Q);
            }
            if (call_checked_abi(fn_poly, pctx, pio, 1, 0, &clobbers) != 0) mismatches++;
            total_calls++;
            for (int i = 0; i < 256; i++) {
                uint32_t er1; int32_t er0;
                ref_power2round(pio[i], &er1, &er0);
                if (pio[256 + i] != er1 || (int32_t)pio[512 + i] != er0) {
                    fprintf(stderr, "[%s] Power2Round mismatch r=%u\n", modes[m], pio[i]);
                    mismatches++; break;
                }
            }
            if (call_checked_abi(fn_poly, pctx, pio, 2, 0, &clobbers) != 0) mismatches++;
            total_calls++;
            for (int i = 0; i < 256; i++) {
                uint32_t er1; int32_t er0;
                ref_decompose(pio[i], &er1, &er0);
                if (pio[256 + i] != er1 || (int32_t)pio[512 + i] != er0) {
                    fprintf(stderr, "[%s] Decompose mismatch r=%u\n", modes[m], pio[i]);
                    mismatches++; break;
                }
            }
            uint32_t r_save[256], z_save[256];
            for (int i = 0; i < 256; i++) {
                r_save[i] = pio[i];
                int32_t zs = (int32_t)(next_u64() % (2 * (uint64_t)GAMMA2 + 1)) - GAMMA2;
                z_save[i] = (uint32_t)((zs < 0) ? (zs + (int32_t)Q) : zs);
                pio[i] = z_save[i];
                pio[256 + i] = r_save[i];
            }
            int64_t hcnt = call_checked_abi(fn_poly, pctx, pio, 5, 0, &clobbers);
            total_calls++;
            int64_t exp_hcnt = 0;
            for (int i = 0; i < 256; i++) {
                uint32_t h = (ref_highbits(r_save[i]) != ref_highbits((r_save[i] + z_save[i]) % Q)) ? 1U : 0U;
                exp_hcnt += h;
                if (pio[512 + i] != h) { mismatches++; break; }
            }
            if (hcnt != exp_hcnt) mismatches++;

            memcpy(pio, r_save, 1024);
            if (call_checked_abi(fn_poly, pctx, pio, 6, 0, &clobbers) != 0) mismatches++;
            total_calls++;
            for (int i = 0; i < 256; i++) {
                uint32_t want = ref_highbits((r_save[i] + z_save[i]) % Q);
                if (pio[256 + i] != want) {
                    fprintf(stderr, "[%s] UseHint recovery mismatch at i=%d\n", modes[m], i);
                    mismatches++; break;
                }
            }
        }

        /* Audit P2-5 regression (Op 6 UseHint): invalid hint h[i] > 1 MUST return -55 AND scrub r1' to 0! */
        const uint32_t bad_hints[5] = { 2U, 3U, 7U, 255U, 0xffffffffU };
        for (int tc = 0; tc < 20; tc++) {
            for (int i = 0; i < 256; i++) {
                pio[i] = (uint32_t)(next_u64() % Q);
                pio[256 + i] = 0xA5A5A5A5U;
                pio[512 + i] = (uint32_t)(next_u64() & 1U);
            }
            pio[512 + ((tc * 13) % 256)] = bad_hints[tc % 5];
            int64_t rc6_bad = call_checked_abi(fn_poly, pctx, pio, 6, 0, &clobbers);
            total_calls++;
            usehint_invalid_regression_calls++;
            if (rc6_bad != -55 || memcmp(pio + 256, zeros256, 1024) != 0) {
                fprintf(stderr, "[%s] UseHint invalid-hint regression FAIL tc=%d rc=%lld\n",
                        modes[m], tc, (long long)rc6_bad);
                mismatches++;
            }
        }

        /* Op 7 (CheckNorm) & Op 8 (CheckHintWt) boundary & random tests */
        for (int tc = 0; tc < 100; tc++) {
            for (int i = 0; i < 256; i++) {
                uint32_t mag = (uint32_t)(next_u64() % NORM_BOUND);
                pio[i] = (next_u64() & 1) ? mag : ((mag == 0) ? 0 : Q - mag);
            }
            pio[256] = 0xDEADBEEFU;
            int expect_ok = 1;
            int expect_bad_coeff = 0;
            if (tc == 0) { pio[7] = NORM_BOUND - 1; expect_ok = 1; }
            else if (tc == 1) { pio[7] = NORM_BOUND; expect_ok = 0; }
            else if (tc == 2) { pio[9] = Q - (NORM_BOUND - 1); expect_ok = 1; }
            else if (tc == 3) { pio[9] = Q - NORM_BOUND; expect_ok = 0; }
            else if (tc == 4) { pio[11] = Q; expect_ok = 0; expect_bad_coeff = 1; }
            else if (tc % 2 == 1) { pio[tc % 256] = NORM_BOUND + (uint32_t)(next_u64() % 10000); expect_ok = 0; }
            int64_t rc7 = call_checked_abi(fn_poly, pctx, pio, 7, 0, &clobbers);
            total_calls++;
            if (rc7 != (expect_ok ? 0 : -55)) {
                fprintf(stderr, "[%s] CheckNorm mismatch tc=%d rc=%lld\n", modes[m], tc, (long long)rc7);
                mismatches++;
            }
            if (expect_bad_coeff && pio[256] != 0U) {
                fprintf(stderr, "[%s] CheckNorm coeff>=q must write 0, got %u\n", modes[m], pio[256]);
                mismatches++;
            }

            memset(pio + 512, 0, 1024);
            uint32_t wt = (tc == 0) ? 75 : (tc == 1) ? 76 : (uint32_t)(next_u64() % 90);
            for (uint32_t k = 0; k < wt; k++) pio[512 + k] = 1;
            int h_ok = (wt <= OMEGA);
            if (tc == 2) { pio[512 + 3] = 2; h_ok = 0; }
            int64_t rc8 = call_checked_abi(fn_poly, pctx, pio, 8, 0, &clobbers);
            total_calls++;
            if (rc8 != (h_ok ? 0 : -55)) {
                fprintf(stderr, "[%s] CheckHintWt mismatch tc=%d wt=%u rc=%lld\n", modes[m], tc, wt, (long long)rc8);
                mismatches++;
            }
        }

        /* Audit P2-5 regression (Op 7 CheckNorm): coeff >= q MUST return -55 AND write 0 (not wrapped max_norm)! */
        const uint32_t bad_coeffs[4] = { Q, Q + 1U, Q + 12345U, 0xffffffffU };
        for (int tc = 0; tc < 20; tc++) {
            for (int i = 0; i < 256; i++) {
                uint32_t mag = (uint32_t)(next_u64() % NORM_BOUND);
                pio[i] = (next_u64() & 1) ? mag : ((mag == 0) ? 0 : Q - mag);
            }
            pio[256] = 0xDEADBEEFU;
            pio[(tc * 11) % 256] = bad_coeffs[tc % 4];
            int64_t rc7_bad = call_checked_abi(fn_poly, pctx, pio, 7, 0, &clobbers);
            total_calls++;
            checknorm_geq_regression_calls++;
            if (rc7_bad != -55 || pio[256] != 0U) {
                fprintf(stderr, "[%s] CheckNorm coeff>=q regression FAIL tc=%d rc=%lld written=%u\n",
                        modes[m], tc, (long long)rc7_bad, pio[256]);
                mismatches++;
            }
        }

        if (call_checked_abi(fn_poly, pctx, pio, 99, 0, &clobbers) != -44) mismatches++;
        total_calls++;
        munmap(b0, l0); munmap(b1, l1);

        /* --- 3. Verify Gate Kernel --- */
        snprintf(path, sizeof(path), "%s/ml_dsa87_verify_gate_%s.so", dir, modes[m]);
        sw_fn_t fn_gate = load_sym(path, "ml_dsa87_verify_gate_exec");
        uint8_t *ctilde = alloc_guarded(128, &b0, &l0);
        uint64_t *gout = alloc_guarded(64, &b1, &l1);

        for (int tc = 0; tc < 800; tc++) {
            for (int i = 0; i < 64; i++) {
                uint8_t byte = (uint8_t)(next_u64() & 0xff);
                ctilde[i] = byte;
                ctilde[64 + i] = byte;
            }
            int64_t z_norm = (int64_t)(next_u64() % NORM_BOUND);
            int64_t h_cnt = (int64_t)(next_u64() % (OMEGA + 1));
            int expect_pass = 1;

            if (tc < 64) {
                ctilde[tc] ^= (uint8_t)(1U << (tc & 7));
                expect_pass = 0;
            } else if (tc == 64) { z_norm = NORM_BOUND - 1; h_cnt = OMEGA; expect_pass = 1; }
            else if (tc == 65) { z_norm = NORM_BOUND; expect_pass = 0; }
            else if (tc == 66) { h_cnt = OMEGA + 1; expect_pass = 0; }
            else if (tc == 67) { z_norm = -1; expect_pass = 0; }
            else if (tc == 68) { h_cnt = -1; expect_pass = 0; }
            else if (tc % 3 == 0) {
                ctilde[64 + (tc % 64)] ^= 0x80;
                expect_pass = 0;
            }
            gout[0] = 0x5555555555555555ULL;
            int64_t rc = call_checked_abi(fn_gate, ctilde, gout, z_norm, h_cnt, &clobbers);
            total_calls++;
            int64_t exp_rc = expect_pass ? 0 : -55;
            uint64_t exp_flag = expect_pass ? 1ULL : 0ULL;
            if (rc != exp_rc || gout[0] != exp_flag) {
                fprintf(stderr, "[%s] verify_gate mismatch tc=%d rc=%lld exp=%lld flag=%llu\n",
                        modes[m], tc, (long long)rc, (long long)exp_rc, (unsigned long long)gout[0]);
                mismatches++;
            }
        }
        munmap(b0, l0); munmap(b1, l1);
    }

    printf("{\"track\":\"mldsa87\",\"status\":\"%s\",\"total_calls\":%llu,\"mismatches\":%llu,\"abi_clobbers\":%d,\"usehint_invalid_regression_calls\":%llu,\"checknorm_geq_regression_calls\":%llu,\"prot_none_guard_pages\":true,\"poisoned_stack\":true}\n",
           (mismatches == 0 && clobbers == 0) ? "PASS" : "FAIL",
           (unsigned long long)total_calls, (unsigned long long)mismatches, clobbers,
           (unsigned long long)usehint_invalid_regression_calls,
           (unsigned long long)checknorm_geq_regression_calls);
    return (mismatches == 0 && clobbers == 0) ? 0 : 1;
}
