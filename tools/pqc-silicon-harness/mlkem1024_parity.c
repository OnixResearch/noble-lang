#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*sw_fn_t)(void *a, void *b, int64_t op, int64_t arg);

/* Inline asm ABI wrapper: poisons 4 KiB stack below RSP, saves/checks all callee-saved regs
 * (rbx, r12, r13, r14, r15) across the call to fn(a, b, op, arg). */
__attribute__((noinline))
static void poison_stack_4k(void) {
    volatile uint8_t poison[4096];
    for (size_t i = 0; i < sizeof(poison); i++) poison[i] = 0xA5;
    (void)poison[0];
}

__attribute__((noinline))
static int64_t call_checked_abi(sw_fn_t fn, void *a, void *b, int64_t op, int64_t arg, int *clobber_flag) {
    poison_stack_4k();
    uint64_t args[5] = { (uint64_t)(uintptr_t)fn, (uint64_t)(uintptr_t)a, (uint64_t)(uintptr_t)b, (uint64_t)op, (uint64_t)arg };
    uint64_t pre[5]  = {0x1111222233334444ULL, 0x5555666677778888ULL,
                        0x9999aaaabbbbccccULL, 0xddddeeeeffff0001ULL,
                        0x123456789abcdef0ULL};
    uint64_t post[5] = {0};
    int64_t ret = 0;

    register uint64_t *r_args __asm__("r8") = args;
    register uint64_t *r_pre  __asm__("r9") = pre;
    register uint64_t *r_post __asm__("r10") = post;

    __asm__ __volatile__ (
        "pushq %%rbx\n\t"
        "pushq %%r12\n\t"
        "pushq %%r13\n\t"
        "pushq %%r14\n\t"
        "pushq %%r15\n\t"
        "subq  $8, %%rsp\n\t"
        "movq  %%r10, 0(%%rsp)\n\t"
        "movq  0(%%r9), %%rbx\n\t"
        "movq  8(%%r9), %%r12\n\t"
        "movq 16(%%r9), %%r13\n\t"
        "movq 24(%%r9), %%r14\n\t"
        "movq 32(%%r9), %%r15\n\t"
        "movq  0(%%r8), %%rax\n\t"
        "movq  8(%%r8), %%rdi\n\t"
        "movq 16(%%r8), %%rsi\n\t"
        "movq 24(%%r8), %%rdx\n\t"
        "movq 32(%%r8), %%rcx\n\t"
        "call *%%rax\n\t"
        "movq  0(%%rsp), %%r11\n\t"
        "movq %%rbx,  0(%%r11)\n\t"
        "movq %%r12,  8(%%r11)\n\t"
        "movq %%r13, 16(%%r11)\n\t"
        "movq %%r14, 24(%%r11)\n\t"
        "movq %%r15, 32(%%r11)\n\t"
        "addq  $8, %%rsp\n\t"
        "popq %%r15\n\t"
        "popq %%r14\n\t"
        "popq %%r13\n\t"
        "popq %%r12\n\t"
        "popq %%rbx\n\t"
        : "=a" (ret), "+r" (r_args), "+r" (r_pre), "+r" (r_post)
        :
        : "rcx", "rdx", "rsi", "rdi", "r11", "memory", "cc"
    );

    for (int i = 0; i < 5; i++) {
        if (pre[i] != post[i]) *clobber_flag = 1;
    }
    return ret;
}

typedef struct {
    void *base;
    uint8_t *ptr;
    size_t total_map;
} guarded_buf_t;

static guarded_buf_t alloc_guarded(size_t size) {
    size_t pg = 4096;
    size_t data_pages = (size + pg - 1) / pg;
    size_t total = (data_pages + 2) * pg;
    uint8_t *m = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(1); }
    if (mprotect(m, pg, PROT_NONE) != 0) { perror("mprotect lo"); exit(1); }
    if (mprotect(m + (data_pages + 1) * pg, pg, PROT_NONE) != 0) { perror("mprotect hi"); exit(1); }
    uint8_t *ptr = m + (data_pages + 1) * pg - size;
    guarded_buf_t g = { m, ptr, total };
    return g;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

#define Q 3329

static void ref_schoolbook_negacyclic(const uint16_t a[256], const uint16_t b[256], uint16_t out[256]) {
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
        int64_t v = acc[i] % Q;
        if (v < 0) v += Q;
        out[i] = (uint16_t)v;
    }
}

static uint16_t ref_compress(uint16_t x, int d) {
    uint64_t num = ((uint64_t)x << (d + 1)) + Q;
    return (uint16_t)((num / (2 * Q)) & ((1ULL << d) - 1));
}

static uint16_t ref_decompress(uint16_t y, int d) {
    return (uint16_t)((((uint64_t)y * Q) + (1ULL << (d - 1))) >> d);
}

static void ref_byte_encode12(const uint16_t f[256], uint8_t out[384]) {
    for (int i = 0; i < 128; i++) {
        uint16_t a = f[2 * i], b = f[2 * i + 1];
        out[3 * i + 0] = (uint8_t)(a & 0xff);
        out[3 * i + 1] = (uint8_t)(((a >> 8) & 0x0f) | ((b & 0x0f) << 4));
        out[3 * i + 2] = (uint8_t)((b >> 4) & 0xff);
    }
}

static void ref_cbd2(const uint8_t seed[128], uint16_t f[256]) {
    for (int i = 0; i < 128; i++) {
        uint8_t b = seed[i];
        int x0 = (b & 1) + ((b >> 1) & 1);
        int y0 = ((b >> 2) & 1) + ((b >> 3) & 1);
        int x1 = ((b >> 4) & 1) + ((b >> 5) & 1);
        int y1 = ((b >> 6) & 1) + ((b >> 7) & 1);
        f[2 * i]     = (uint16_t)((x0 - y0 + Q) % Q);
        f[2 * i + 1] = (uint16_t)((x1 - y1 + Q) % Q);
    }
}

static sw_fn_t load_sym(const char *path, const char *sym) {
    void *h = dlopen(path, RTLD_NOW);
    if (!h) { fprintf(stderr, "dlopen %s: %s\n", path, dlerror()); exit(1); }
    void *p = dlsym(h, sym);
    if (!p) { fprintf(stderr, "dlsym %s: %s\n", sym, dlerror()); exit(1); }
    return (sw_fn_t)p;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <build-dir>\n", argv[0]);
        return 2;
    }
    const char *dir = argv[1];
    const char *variants[2] = {"sw", "ra"};
    uint64_t rng = 0x20261208c5a20001ULL;
    int total_calls = 0;
    int mismatches = 0;
    int clobbers = 0;
    int alias_regression_calls = 0;
    int decode12_scrub_regression_calls = 0;

    guarded_buf_t ntt_ctx  = alloc_guarded(1024);
    guarded_buf_t ntt_io   = alloc_guarded(2048);
    guarded_buf_t poly_ctx = alloc_guarded(64);
    guarded_buf_t poly_io  = alloc_guarded(1024);
    guarded_buf_t ct_keys  = alloc_guarded(128);
    guarded_buf_t ct_out   = alloc_guarded(64);
    guarded_buf_t ct_alias = alloc_guarded(192);

    uint8_t zeros512[512];
    memset(zeros512, 0, sizeof(zeros512));

    for (int v = 0; v < 2; v++) {
        char p_ntt[512], p_poly[512], p_ct[512];
        snprintf(p_ntt,  sizeof(p_ntt),  "%s/mlkem1024_ntt_%s.so", dir, variants[v]);
        snprintf(p_poly, sizeof(p_poly), "%s/mlkem1024_poly_%s.so", dir, variants[v]);
        snprintf(p_ct,   sizeof(p_ct),   "%s/mlkem1024_ct_select_%s.so", dir, variants[v]);

        sw_fn_t fn_ntt  = load_sym(p_ntt,  "mlkem1024_ntt_exec");
        sw_fn_t fn_poly = load_sym(p_poly, "mlkem1024_poly_exec");
        sw_fn_t fn_ct   = load_sym(p_ct,   "mlkem1024_ct_select_exec");

        /* 1. NTT -> MultiplyNTTs -> INTT vs schoolbook negacyclic multiply */
        for (int t = 0; t < 250; t++) {
            uint16_t a[256], b[256], ref_prod[256], f_hat[256], g_hat[256], got_prod[256];
            for (int i = 0; i < 256; i++) {
                a[i] = (uint16_t)(xorshift64(&rng) % Q);
                b[i] = (uint16_t)(xorshift64(&rng) % Q);
            }
            ref_schoolbook_negacyclic(a, b, ref_prod);

            memcpy(ntt_io.ptr, a, 512);
            int64_t r1 = call_checked_abi(fn_ntt, ntt_ctx.ptr, ntt_io.ptr, 1, 0, &clobbers); total_calls++;
            memcpy(f_hat, ntt_io.ptr, 512);

            memcpy(ntt_io.ptr, b, 512);
            int64_t r2 = call_checked_abi(fn_ntt, ntt_ctx.ptr, ntt_io.ptr, 1, 0, &clobbers); total_calls++;
            memcpy(g_hat, ntt_io.ptr, 512);

            memcpy(ntt_io.ptr, f_hat, 512);
            memcpy(ntt_io.ptr + 512, g_hat, 512);
            int64_t r3 = call_checked_abi(fn_ntt, ntt_ctx.ptr, ntt_io.ptr, 3, 0, &clobbers); total_calls++;

            memcpy(ntt_io.ptr, ntt_io.ptr + 1024, 512);
            int64_t r4 = call_checked_abi(fn_ntt, ntt_ctx.ptr, ntt_io.ptr, 2, 0, &clobbers); total_calls++;
            memcpy(got_prod, ntt_io.ptr, 512);

            if (r1 != 0 || r2 != 0 || r3 != 0 || r4 != 0 || memcmp(ref_prod, got_prod, 512) != 0) {
                mismatches++;
                if (mismatches <= 3) {
                    fprintf(stderr, "NTT mismatch (%s t=%d)\n", variants[v], t);
                }
            }
        }

        /* 2. Montgomery & Barrett reduction direct checks */
        for (int t = 0; t < 250; t++) {
            uint64_t x_mont = xorshift64(&rng) % ((uint64_t)Q * 65536ULL);
            int64_t gm = call_checked_abi(fn_ntt, ntt_ctx.ptr, ntt_io.ptr, 4, (int64_t)x_mont, &clobbers); total_calls++;
            if (gm < 0 || gm >= Q || ((uint64_t)gm * 65536ULL) % Q != x_mont % Q) mismatches++;

            uint64_t x_bar = xorshift64(&rng) % (1ULL << 28);
            int64_t gb = call_checked_abi(fn_ntt, ntt_ctx.ptr, ntt_io.ptr, 5, (int64_t)x_bar, &clobbers); total_calls++;
            if (gb != (int64_t)(x_bar % Q)) mismatches++;
        }

        /* 3. Poly Compress/Decompress (d=1,5,11), ByteEncode/Decode_12, CBD_2 */
        int ds[3] = {1, 5, 11};
        for (int t = 0; t < 200; t++) {
            uint16_t f[256], ref_c[256], ref_d[256], got[256];
            for (int i = 0; i < 256; i++) f[i] = (uint16_t)(xorshift64(&rng) % Q);
            int d = ds[t % 3];
            for (int i = 0; i < 256; i++) {
                ref_c[i] = ref_compress(f[i], d);
                ref_d[i] = ref_decompress(ref_c[i], d);
            }
            memcpy(poly_io.ptr, f, 512);
            int64_t rc1 = call_checked_abi(fn_poly, poly_ctx.ptr, poly_io.ptr, 1, d, &clobbers); total_calls++;
            memcpy(got, poly_io.ptr, 512);
            if (rc1 != 0 || memcmp(ref_c, got, 512) != 0) mismatches++;

            int64_t rc2 = call_checked_abi(fn_poly, poly_ctx.ptr, poly_io.ptr, 2, d, &clobbers); total_calls++;
            memcpy(got, poly_io.ptr, 512);
            if (rc2 != 0 || memcmp(ref_d, got, 512) != 0) mismatches++;

            uint8_t enc_ref[384];
            ref_byte_encode12(f, enc_ref);
            memcpy(poly_io.ptr, f, 512);
            int64_t rc3 = call_checked_abi(fn_poly, poly_ctx.ptr, poly_io.ptr, 3, 0, &clobbers); total_calls++;
            if (rc3 != 384 || memcmp(enc_ref, poly_io.ptr + 512, 384) != 0) mismatches++;

            memset(poly_io.ptr, 0, 512);
            int64_t rc4 = call_checked_abi(fn_poly, poly_ctx.ptr, poly_io.ptr, 4, 0, &clobbers); total_calls++;
            if (rc4 != 0 || memcmp(f, poly_io.ptr, 512) != 0) mismatches++;

            uint8_t seed[128];
            uint16_t cbd_ref[256];
            for (int i = 0; i < 128; i++) seed[i] = (uint8_t)(xorshift64(&rng) & 0xff);
            ref_cbd2(seed, cbd_ref);
            memcpy(poly_io.ptr + 512, seed, 128);
            int64_t rc5 = call_checked_abi(fn_poly, poly_ctx.ptr, poly_io.ptr, 5, 0, &clobbers); total_calls++;
            if (rc5 != 0 || memcmp(cbd_ref, poly_io.ptr, 512) != 0) mismatches++;
        }

        /* Audit P2-5 regression: ByteDecode_12 (>= 3329 rejected with -22 AND scrubs all 512 B of io[0..512) to 0!) */
        for (int t = 0; t < 100; t++) {
            uint16_t badf[256];
            for (int i = 0; i < 256; i++) badf[i] = (uint16_t)(xorshift64(&rng) % Q);
            badf[t % 256] = (uint16_t)(Q + (t % (4096 - Q)));
            uint8_t enc_bad[384];
            ref_byte_encode12(badf, enc_bad);
            memset(poly_io.ptr, 0xA5, 512);
            memcpy(poly_io.ptr + 512, enc_bad, 384);
            int64_t rc_bad = call_checked_abi(fn_poly, poly_ctx.ptr, poly_io.ptr, 4, 0, &clobbers);
            total_calls++;
            decode12_scrub_regression_calls++;
            if (rc_bad != -22 || memcmp(poly_io.ptr, zeros512, 512) != 0) {
                fprintf(stderr, "ByteDecode_12 scrub regression FAIL (%s t=%d rc=%ld)\n",
                        variants[v], t, (long)rc_bad);
                mismatches++;
            }
        }
        if (call_checked_abi(fn_poly, poly_ctx.ptr, poly_io.ptr, 1, 7, &clobbers) != -1) mismatches++;
        total_calls++;
        if (call_checked_abi(fn_poly, poly_ctx.ptr, poly_io.ptr, 99, 0, &clobbers) != -44) mismatches++;
        total_calls++;
        if (call_checked_abi(fn_ntt, ntt_ctx.ptr, ntt_io.ptr, 99, 0, &clobbers) != -44) mismatches++;
        total_calls++;

        /* 4. Constant-time implicit-rejection selector (disjoint buffers) */
        for (int t = 0; t < 500; t++) {
            uint8_t k_real[32], k_rej[32];
            for (int i = 0; i < 32; i++) {
                k_real[i] = (uint8_t)(xorshift64(&rng) & 0xff);
                k_rej[i]  = (uint8_t)(xorshift64(&rng) & 0xff);
            }
            memcpy(ct_keys.ptr, k_real, 32);
            memcpy(ct_keys.ptr + 32, k_rej, 32);
            int64_t ct_eq = (t & 1) ? 0 : (int64_t)(xorshift64(&rng) | 1ULL);
            int64_t rc = call_checked_abi(fn_ct, ct_keys.ptr, ct_out.ptr, ct_eq, 0, &clobbers); total_calls++;
            if (ct_eq == 0) {
                if (rc != 1 || memcmp(ct_out.ptr, k_real, 32) != 0) mismatches++;
            } else {
                if (rc != 0 || memcmp(ct_out.ptr, k_rej, 32) != 0) mismatches++;
            }
        }

        /* 5. Audit P1-2 regression: overlapping %out = %keys + offset (incl. out = keys + 8)
         *    for BOTH ct_eq == 0 and ct_eq != 0! */
        const size_t alias_offsets[5] = { 0, 8, 16, 24, 32 };
        for (int rep = 0; rep < 4; rep++) {
            for (int oi = 0; oi < 5; oi++) {
                size_t off = alias_offsets[oi];
                for (int mode = 0; mode < 2; mode++) {
                    uint8_t k_real[32], k_rej[32];
                    for (int i = 0; i < 32; i++) {
                        k_real[i] = (uint8_t)(xorshift64(&rng) & 0xff);
                        k_rej[i]  = (uint8_t)(xorshift64(&rng) & 0xff);
                    }
                    memset(ct_alias.ptr, 0x5A, 192);
                    memcpy(ct_alias.ptr, k_real, 32);
                    memcpy(ct_alias.ptr + 32, k_rej, 32);
                    int64_t ct_eq = (mode == 0) ? 0 : (int64_t)(xorshift64(&rng) | 1ULL);
                    uint8_t *out_ptr = ct_alias.ptr + off;
                    int64_t rc = call_checked_abi(fn_ct, ct_alias.ptr, out_ptr, ct_eq, 0, &clobbers);
                    total_calls++;
                    alias_regression_calls++;
                    if (ct_eq == 0) {
                        if (rc != 1 || memcmp(out_ptr, k_real, 32) != 0) {
                            fprintf(stderr, "ct_select aliasing FAIL (%s off=%zu ct_eq=0 rc=%ld)\n",
                                    variants[v], off, (long)rc);
                            mismatches++;
                        }
                    } else {
                        if (rc != 0 || memcmp(out_ptr, k_rej, 32) != 0) {
                            fprintf(stderr, "ct_select aliasing FAIL (%s off=%zu ct_eq!=0 rc=%ld)\n",
                                    variants[v], off, (long)rc);
                            mismatches++;
                        }
                    }
                }
            }
        }
    }

    printf("{\"track\":\"mlkem1024\",\"status\":\"%s\",\"total_calls\":%d,\"mismatches\":%d,\"abi_clobbers\":%d,\"alias_regression_calls\":%d,\"decode12_scrub_regression_calls\":%d,\"prot_none_guard_pages\":true,\"poisoned_stack\":true}\n",
           (mismatches == 0 && clobbers == 0) ? "PASS" : "FAIL",
           total_calls, mismatches, clobbers, alias_regression_calls, decode12_scrub_regression_calls);
    return (mismatches == 0 && clobbers == 0) ? 0 : 1;
}
