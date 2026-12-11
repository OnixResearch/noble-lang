#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*sw_fn_t)(void *a, void *b, int64_t op, int64_t arg);

/* Exact System V AMD64 ABI wrapper:
 *   - Poisons 8 KiB stack below RSP with 0xA5A5A5A5DEADBEEF before every call
 *   - Saves & verifies all 6 callee-saved registers (rbx, rbp, r12, r13, r14, r15)
 *   - Zeroes nothing on caller-saved regs beyond ABI contract */
extern int64_t call_kernel_checked_acvp(
    sw_fn_t fn, void *a0, void *a1, int64_t a2, int64_t a3, uint64_t *clobber_mask);

__asm__(
    ".text\n"
    ".globl call_kernel_checked_acvp\n"
    ".type call_kernel_checked_acvp, @function\n"
    "call_kernel_checked_acvp:\n"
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
    ".size call_kernel_checked_acvp, .-call_kernel_checked_acvp\n"
);

typedef struct {
    void *base;
    uint8_t *ptr;
    size_t total_map;
} guarded_buf_t;

/* Allocates a buffer right-aligned against a trailing PROT_NONE page and preceded by a
 * leading PROT_NONE page (1-byte OOB triggers immediate SIGSEGV). */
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

static void free_guarded(guarded_buf_t g) {
    munmap(g.base, g.total_map);
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static sw_fn_t load_sym(const char *path, const char *sym) {
    void *h = dlopen(path, RTLD_NOW);
    if (!h) { fprintf(stderr, "dlopen %s: %s\n", path, dlerror()); exit(1); }
    void *p = dlsym(h, sym);
    if (!p) { fprintf(stderr, "dlsym %s: %s\n", sym, dlerror()); exit(1); }
    return (sw_fn_t)p;
}

/* ==================== FIPS 203 ML-KEM-1024 Reference ==================== */
#define MLKEM_Q 3329U

static uint16_t ref_mlkem_compress(uint16_t x, int d) {
    uint64_t num = ((uint64_t)x << (d + 1)) + MLKEM_Q;
    return (uint16_t)((num / (2 * MLKEM_Q)) & ((1ULL << d) - 1));
}

static uint16_t ref_mlkem_decompress(uint16_t y, int d) {
    return (uint16_t)((((uint64_t)y * MLKEM_Q) + (1ULL << (d - 1))) >> d);
}

static void ref_mlkem_encode12(const uint16_t f[256], uint8_t out[384]) {
    for (int i = 0; i < 128; i++) {
        uint16_t a = f[2 * i], b = f[2 * i + 1];
        out[3 * i + 0] = (uint8_t)(a & 0xff);
        out[3 * i + 1] = (uint8_t)(((a >> 8) & 0x0f) | ((b & 0x0f) << 4));
        out[3 * i + 2] = (uint8_t)((b >> 4) & 0xff);
    }
}

static void ref_mlkem_cbd2(const uint8_t seed[128], uint16_t f[256]) {
    for (int i = 0; i < 128; i++) {
        uint8_t b = seed[i];
        int x0 = (b & 1) + ((b >> 1) & 1);
        int y0 = ((b >> 2) & 1) + ((b >> 3) & 1);
        int x1 = ((b >> 4) & 1) + ((b >> 5) & 1);
        int y1 = ((b >> 6) & 1) + ((b >> 7) & 1);
        f[2 * i]     = (uint16_t)((x0 - y0 + (int)MLKEM_Q) % (int)MLKEM_Q);
        f[2 * i + 1] = (uint16_t)((x1 - y1 + (int)MLKEM_Q) % (int)MLKEM_Q);
    }
}

static int ref_mlkem_sample_ntt(const uint8_t *buf, int num_triples, uint16_t f[256], uint64_t *used_out) {
    int j = 0;
    uint64_t used = 0;
    for (int t = 0; t < num_triples && j < 256; t++) {
        uint16_t b0 = buf[3 * t + 0];
        uint16_t b1 = buf[3 * t + 1];
        uint16_t b2 = buf[3 * t + 2];
        uint16_t d1 = (uint16_t)(b0 | ((b1 & 0x0f) << 8));
        uint16_t d2 = (uint16_t)((b1 >> 4) | (b2 << 4));
        if (d1 < MLKEM_Q) f[j++] = d1;
        if (d2 < MLKEM_Q && j < 256) f[j++] = d2;
        used++;
    }
    *used_out = used;
    return j;
}

/* ==================== FIPS 204 ML-DSA-87 Reference ==================== */
#define MLDSA_Q 8380417U
#define MLDSA_GAMMA1 524288U
#define MLDSA_NORM_BOUND 524168U
#define MLDSA_OMEGA 75U
#define MLDSA_K 8U

static void ref_mldsa_simple_pack10(const uint32_t c[256], uint8_t out[320]) {
    for (int g = 0; g < 64; g++) {
        uint32_t x0 = c[4 * g + 0], x1 = c[4 * g + 1], x2 = c[4 * g + 2], x3 = c[4 * g + 3];
        out[5 * g + 0] = (uint8_t)(x0 & 0xff);
        out[5 * g + 1] = (uint8_t)(((x0 >> 8) & 0x03) | ((x1 & 0x3f) << 2));
        out[5 * g + 2] = (uint8_t)(((x1 >> 6) & 0x0f) | ((x2 & 0x0f) << 4));
        out[5 * g + 3] = (uint8_t)(((x2 >> 4) & 0x3f) | ((x3 & 0x03) << 6));
        out[5 * g + 4] = (uint8_t)((x3 >> 2) & 0xff);
    }
}

static void ref_mldsa_pack20(const uint32_t z[256], uint8_t out[640]) {
    for (int g = 0; g < 128; g++) {
        uint32_t a = z[2 * g], b = z[2 * g + 1];
        uint32_t v0 = (a <= MLDSA_GAMMA1) ? (MLDSA_GAMMA1 - a) : (MLDSA_Q + MLDSA_GAMMA1 - a);
        uint32_t v1 = (b <= MLDSA_GAMMA1) ? (MLDSA_GAMMA1 - b) : (MLDSA_Q + MLDSA_GAMMA1 - b);
        out[5 * g + 0] = (uint8_t)(v0 & 0xff);
        out[5 * g + 1] = (uint8_t)((v0 >> 8) & 0xff);
        out[5 * g + 2] = (uint8_t)(((v0 >> 16) & 0x0f) | ((v1 & 0x0f) << 4));
        out[5 * g + 3] = (uint8_t)((v1 >> 4) & 0xff);
        out[5 * g + 4] = (uint8_t)((v1 >> 12) & 0xff);
    }
}

static int ref_mldsa_hint_unpack(const uint8_t y[83], uint8_t h[8 * 256]) {
    memset(h, 0, 8 * 256);
    int idx = 0;
    for (int i = 0; i < 8; i++) {
        int lim = y[75 + i];
        if (lim < idx || lim > 75) { memset(h, 0, 8 * 256); return -55; }
        int first = idx;
        while (idx < lim) {
            if (idx > first && y[idx] <= y[idx - 1]) { memset(h, 0, 8 * 256); return -55; }
            h[i * 256 + y[idx]] = 1;
            idx++;
        }
    }
    for (int j = idx; j < 75; j++) {
        if (y[j] != 0) { memset(h, 0, 8 * 256); return -55; }
    }
    return idx;
}

/* ==================== Official BLAKE3 Streaming Reference ==================== */
static const uint32_t B3_IV[8] = {
    0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
    0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
};
static const uint8_t B3_PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void b3_g(uint32_t s[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my;
    s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 7);
}

static void b3_compress(const uint32_t cv[8], const uint32_t block[16],
                        uint64_t counter, uint32_t block_len, uint32_t flags, uint32_t out[16]) {
    uint32_t s[16], m[16], pm[16];
    for (int i = 0; i < 8; i++) s[i] = cv[i];
    s[8] = B3_IV[0]; s[9] = B3_IV[1]; s[10] = B3_IV[2]; s[11] = B3_IV[3];
    s[12] = (uint32_t)(counter & 0xffffffffULL);
    s[13] = (uint32_t)(counter >> 32);
    s[14] = block_len;
    s[15] = flags;
    memcpy(m, block, 64);
    for (int r = 0; r < 7; r++) {
        b3_g(s, 0, 4, 8, 12, m[0], m[1]);
        b3_g(s, 1, 5, 9, 13, m[2], m[3]);
        b3_g(s, 2, 6, 10, 14, m[4], m[5]);
        b3_g(s, 3, 7, 11, 15, m[6], m[7]);
        b3_g(s, 0, 5, 10, 15, m[8], m[9]);
        b3_g(s, 1, 6, 11, 12, m[10], m[11]);
        b3_g(s, 2, 7, 8, 13, m[12], m[13]);
        b3_g(s, 3, 4, 9, 14, m[14], m[15]);
        for (int i = 0; i < 16; i++) pm[i] = m[B3_PERM[i]];
        memcpy(m, pm, 64);
    }
    for (int i = 0; i < 8; i++) {
        out[i]     = s[i] ^ s[i + 8];
        out[i + 8] = s[i + 8] ^ cv[i];
    }
}

static void ref_blake3_xof(const uint8_t *data, size_t len, uint8_t *out_buf, size_t out_blocks) {
    uint32_t cv_stack[54][8];
    int slen = 0;
    uint32_t chunk_cv[8];
    memcpy(chunk_cv, B3_IV, 32);
    uint64_t chunk_ctr = 0;
    uint8_t blk[64];
    memset(blk, 0, 64);
    uint32_t blen = 0;
    uint32_t bc = 0;

    for (size_t i = 0; i < len; i++) {
        if (blen == 64) {
            uint32_t m[16], o[16];
            memcpy(m, blk, 64);
            uint32_t fl = (bc == 0 ? 1U : 0U) | (bc == 15 ? 2U : 0U);
            b3_compress(chunk_cv, m, chunk_ctr, 64, fl, o);
            memset(blk, 0, 64);
            blen = 0;
            if (bc < 15) {
                memcpy(chunk_cv, o, 32);
                bc++;
            } else {
                uint32_t new_cv[8];
                memcpy(new_cv, o, 32);
                uint64_t tc = chunk_ctr + 1;
                while ((tc & 1ULL) == 0 && slen > 0) {
                    uint32_t pm[16], po[16];
                    memcpy(pm, cv_stack[--slen], 32);
                    memcpy(pm + 8, new_cv, 32);
                    b3_compress(B3_IV, pm, 0, 64, 4U, po);
                    memcpy(new_cv, po, 32);
                    tc >>= 1;
                }
                memcpy(cv_stack[slen++], new_cv, 32);
                memcpy(chunk_cv, B3_IV, 32);
                chunk_ctr++;
                bc = 0;
            }
        }
        blk[blen++] = data[i];
    }

    uint32_t out_cv[8], out_m[16];
    memcpy(out_cv, chunk_cv, 32);
    memcpy(out_m, blk, 64);
    uint64_t out_ctr = chunk_ctr;
    uint32_t out_blen = blen;
    uint32_t out_fl = (bc == 0 ? 1U : 0U) | 2U;
    while (slen > 0) {
        uint32_t o[16];
        b3_compress(out_cv, out_m, out_ctr, out_blen, out_fl, o);
        memcpy(out_m, cv_stack[--slen], 32);
        memcpy(out_m + 8, o, 32);
        memcpy(out_cv, B3_IV, 32);
        out_ctr = 0;
        out_blen = 64;
        out_fl = 4U;
    }
    uint32_t root_fl = out_fl | 8U;
    for (size_t b = 0; b < out_blocks; b++) {
        uint32_t o[16];
        b3_compress(out_cv, out_m, (uint64_t)b, out_blen, root_fl, o);
        memcpy(out_buf + b * 64, o, 64);
    }
}

static int hex_to_bytes(const char *hex, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) {
        unsigned int v = 0;
        if (sscanf(hex + 2 * i, "%02x", &v) != 1) return -1;
        out[i] = (uint8_t)v;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <build-dir>\n", argv[0]);
        return 2;
    }
    const char *dir = argv[1];
    const char *variants[2] = {"sw", "ra"};
    uint64_t rng = 0x20261211ac7b0004ULL;

    int total_calls = 0;
    int mismatches = 0;
    int abi_clobbers = 0;
    int mlkem_calls = 0;
    int mldsa_calls = 0;
    int blake3_calls = 0;
    int neg_controls_passed = 0;

    guarded_buf_t kem_ctx = alloc_guarded(64);
    guarded_buf_t kem_io  = alloc_guarded(1536);
    guarded_buf_t dsa_ctx = alloc_guarded(64);
    guarded_buf_t dsa_io  = alloc_guarded(4096);
    guarded_buf_t b3_ctx  = alloc_guarded(2048);
    guarded_buf_t b3_io   = alloc_guarded(4096);

    uint8_t zeros2048[2048];
    memset(zeros2048, 0, sizeof(zeros2048));

    static const struct {
        size_t len;
        const char *hex32;
    } OFFICIAL_B3_KATS[] = {
        {0,    "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"},
        {64,   "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"},
        {1024, "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"},
        {1025, "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"},
        {2048, "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"},
        {2049, "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"},
    };

    for (int v = 0; v < 2; v++) {
        char p_kem[512], p_dsa[512], p_b3[512];
        snprintf(p_kem, sizeof(p_kem), "%s/mlkem1024_acvp_codec_%s.so", dir, variants[v]);
        snprintf(p_dsa, sizeof(p_dsa), "%s/mldsa87_acvp_codec_%s.so", dir, variants[v]);
        snprintf(p_b3,  sizeof(p_b3),  "%s/blake3_streaming_tree_%s.so", dir, variants[v]);

        sw_fn_t fn_kem = load_sym(p_kem, "mlkem1024_acvp_codec_exec");
        sw_fn_t fn_dsa = load_sym(p_dsa, "mldsa87_acvp_codec_exec");
        sw_fn_t fn_b3  = load_sym(p_b3,  "blake3_streaming_tree_exec");

        /* ================================================================
         * 1. FIPS 203 ML-KEM-1024 ACVP Codec (Compress/Decompress, ByteEncode/Decode,
         *    CBD_2, SampleNTT + non-canonical 3329 negative control)
         * ================================================================ */
        const int ds[3] = {1, 5, 11};
        for (int di = 0; di < 3; di++) {
            int d = ds[di];
            for (int t = 0; t < 100; t++) {
                uint16_t orig[256], ref_c[256], ref_dc[256];
                for (int i = 0; i < 256; i++) {
                    orig[i] = (uint16_t)(xorshift64(&rng) % MLKEM_Q);
                    ref_c[i] = ref_mlkem_compress(orig[i], d);
                    ref_dc[i] = ref_mlkem_decompress(ref_c[i], d);
                }
                memcpy(kem_io.ptr, orig, 512);
                uint64_t cl = 0;
                int64_t rc = call_kernel_checked_acvp(fn_kem, kem_ctx.ptr, kem_io.ptr, 1, d, &cl);
                total_calls++; mlkem_calls++;
                if (cl) abi_clobbers++;
                if (rc != 0 || memcmp(kem_io.ptr, ref_c, 512) != 0) mismatches++;

                rc = call_kernel_checked_acvp(fn_kem, kem_ctx.ptr, kem_io.ptr, 2, d, &cl);
                total_calls++; mlkem_calls++;
                if (cl) abi_clobbers++;
                if (rc != 0 || memcmp(kem_io.ptr, ref_dc, 512) != 0) mismatches++;
            }
        }

        /* ByteEncode_12 -> ByteDecode_12 round-trip */
        for (int t = 0; t < 200; t++) {
            uint16_t poly[256];
            uint8_t ref_enc[384];
            for (int i = 0; i < 256; i++) poly[i] = (uint16_t)(xorshift64(&rng) % MLKEM_Q);
            ref_mlkem_encode12(poly, ref_enc);
            memcpy(kem_io.ptr, poly, 512);
            memset(kem_io.ptr + 512, 0xCC, 384);
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_kem, kem_ctx.ptr, kem_io.ptr, 3, 0, &cl);
            total_calls++; mlkem_calls++;
            if (cl) abi_clobbers++;
            if (rc != 384 || memcmp(kem_io.ptr + 512, ref_enc, 384) != 0) mismatches++;

            memset(kem_io.ptr, 0xEE, 512);
            rc = call_kernel_checked_acvp(fn_kem, kem_ctx.ptr, kem_io.ptr, 4, 0, &cl);
            total_calls++; mlkem_calls++;
            if (cl) abi_clobbers++;
            if (rc != 0 || memcmp(kem_io.ptr, poly, 512) != 0) mismatches++;
        }

        /* Negative control: non-canonical ML-KEM coeff 3329..4095 rejected (-22) + full scrub */
        for (int t = 0; t < 100; t++) {
            uint16_t poly[256];
            uint8_t bad_enc[384];
            for (int i = 0; i < 256; i++) poly[i] = (uint16_t)(xorshift64(&rng) % MLKEM_Q);
            int bad_pos = (t == 0) ? 0 : (t == 1) ? 1 : (t == 2) ? 255 : (int)(xorshift64(&rng) % 256);
            uint16_t bad_val = (t < 20) ? 3329 : (uint16_t)(3329 + (xorshift64(&rng) % (4096 - 3329)));
            poly[bad_pos] = bad_val;
            ref_mlkem_encode12(poly, bad_enc);
            memset(kem_io.ptr, 0xAA, 512);
            memcpy(kem_io.ptr + 512, bad_enc, 384);
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_kem, kem_ctx.ptr, kem_io.ptr, 4, 0, &cl);
            total_calls++; mlkem_calls++;
            if (cl) abi_clobbers++;
            if (rc != -22 || memcmp(kem_io.ptr, zeros2048, 512) != 0) mismatches++;
            else neg_controls_passed++;
        }

        /* SamplePolyCBD_2 */
        for (int t = 0; t < 150; t++) {
            uint8_t seed[128];
            uint16_t ref_poly[256], got_poly[256];
            for (int i = 0; i < 128; i++) seed[i] = (uint8_t)(xorshift64(&rng) & 0xff);
            ref_mlkem_cbd2(seed, ref_poly);
            memcpy(kem_io.ptr + 512, seed, 128);
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_kem, kem_ctx.ptr, kem_io.ptr, 5, 0, &cl);
            total_calls++; mlkem_calls++;
            if (cl) abi_clobbers++;
            memcpy(got_poly, kem_io.ptr, 512);
            if (rc != 0 || memcmp(got_poly, ref_poly, 512) != 0) mismatches++;
            for (int i = 0; i < 256; i++) {
                uint16_t c = got_poly[i];
                if (!(c <= 2 || c == 3327 || c == 3328)) mismatches++;
            }
        }

        /* SampleNTT rejection sampling */
        for (int t = 0; t < 200; t++) {
            uint8_t xof[840];
            uint16_t ref_poly[256], got_poly[256];
            memset(ref_poly, 0, sizeof(ref_poly));
            for (int i = 0; i < 840; i++) xof[i] = (uint8_t)(xorshift64(&rng) & 0xff);
            /* Force explicit 3329 & 4095 rejections at the start of stream on early tests */
            if (t < 10) {
                xof[0] = 0x01; xof[1] = 0x0d; xof[2] = 0x00; /* d1 = 3329 (reject), d2 = 0 (accept) */
                xof[3] = 0xff; xof[4] = 0xff; xof[5] = 0xff; /* d1 = 4095 (reject), d2 = 4095 (reject) */
            }
            int num_triples = (t < 10) ? 280 : (int)(160 + (xorshift64(&rng) % 121));
            uint64_t ref_used = 0, got_used = 0;
            int ref_cnt = ref_mlkem_sample_ntt(xof, num_triples, ref_poly, &ref_used);
            memset(kem_io.ptr, 0, 512);
            memcpy(kem_io.ptr + 512, xof, (size_t)num_triples * 3);
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_kem, kem_ctx.ptr, kem_io.ptr, 6, num_triples, &cl);
            total_calls++; mlkem_calls++;
            if (cl) abi_clobbers++;
            memcpy(got_poly, kem_io.ptr, 512);
            memcpy(&got_used, kem_ctx.ptr, 8);
            if (rc != ref_cnt || got_used != ref_used ||
                memcmp(got_poly, ref_poly, (size_t)ref_cnt * 2) != 0) mismatches++;
            for (int i = 0; i < ref_cnt; i++) {
                if (got_poly[i] >= MLKEM_Q) mismatches++;
            }
        }
        /* SampleNTT invalid arg > 280 negative control */
        {
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_kem, kem_ctx.ptr, kem_io.ptr, 6, 281, &cl);
            total_calls++; mlkem_calls++;
            if (cl) abi_clobbers++;
            if (rc != -22) mismatches++; else neg_controls_passed++;
        }

        /* ================================================================
         * 2. FIPS 204 ML-DSA-87 ACVP Codec (SimpleBitPack_10, BitPack_20,
         *    HintBitUnpack + malformed negative controls, ZNormGate)
         * ================================================================ */
        for (int t = 0; t < 150; t++) {
            uint32_t t1[256];
            uint8_t ref_p[320];
            for (int i = 0; i < 256; i++) t1[i] = (uint32_t)(xorshift64(&rng) & 1023U);
            ref_mldsa_simple_pack10(t1, ref_p);
            memcpy(dsa_io.ptr, t1, 1024);
            memset(dsa_io.ptr + 1024, 0xCC, 320);
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_dsa, dsa_ctx.ptr, dsa_io.ptr, 1, 0, &cl);
            total_calls++; mldsa_calls++;
            if (cl) abi_clobbers++;
            if (rc != 320 || memcmp(dsa_io.ptr + 1024, ref_p, 320) != 0) mismatches++;

            memset(dsa_io.ptr, 0xDD, 1024);
            rc = call_kernel_checked_acvp(fn_dsa, dsa_ctx.ptr, dsa_io.ptr, 2, 0, &cl);
            total_calls++; mldsa_calls++;
            if (cl) abi_clobbers++;
            if (rc != 0 || memcmp(dsa_io.ptr, t1, 1024) != 0) mismatches++;
        }

        for (int t = 0; t < 150; t++) {
            uint32_t z[256];
            uint8_t ref_p[640];
            for (int i = 0; i < 256; i++) {
                int64_t w = (int64_t)(xorshift64(&rng) % (2 * MLDSA_GAMMA1)) - (int64_t)(MLDSA_GAMMA1 - 1);
                z[i] = (w >= 0) ? (uint32_t)w : (uint32_t)((int64_t)MLDSA_Q + w);
            }
            ref_mldsa_pack20(z, ref_p);
            memcpy(dsa_io.ptr, z, 1024);
            memset(dsa_io.ptr + 1024, 0xCC, 640);
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_dsa, dsa_ctx.ptr, dsa_io.ptr, 3, 0, &cl);
            total_calls++; mldsa_calls++;
            if (cl) abi_clobbers++;
            if (rc != 640 || memcmp(dsa_io.ptr + 1024, ref_p, 640) != 0) mismatches++;

            memset(dsa_io.ptr, 0xEE, 1024);
            rc = call_kernel_checked_acvp(fn_dsa, dsa_ctx.ptr, dsa_io.ptr, 4, 0, &cl);
            total_calls++; mldsa_calls++;
            if (cl) abi_clobbers++;
            if (rc != 0 || memcmp(dsa_io.ptr, z, 1024) != 0) mismatches++;
        }

        /* HintBitUnpack valid random canonical vectors */
        for (int t = 0; t < 200; t++) {
            uint8_t y[83];
            uint8_t ref_h[2048];
            memset(y, 0, sizeof(y));
            int total_w = (t == 0) ? 0 : (t == 1) ? 75 : (int)(xorshift64(&rng) % 76);
            int cur = 0;
            for (int p = 0; p < 8; p++) {
                int rem_w = total_w - cur;
                int take = (p == 7) ? rem_w : (rem_w > 0 ? (int)(xorshift64(&rng) % (uint64_t)(rem_w + 1)) : 0);
                /* Pick `take` strictly increasing indices in 0..255 */
                uint8_t used[256];
                memset(used, 0, sizeof(used));
                int picked = 0;
                while (picked < take) {
                    int idx = (int)(xorshift64(&rng) % 256);
                    if (!used[idx]) { used[idx] = 1; picked++; }
                }
                for (int idx = 0; idx < 256; idx++) {
                    if (used[idx]) y[cur++] = (uint8_t)idx;
                }
                y[75 + p] = (uint8_t)cur;
            }
            int ref_rc = ref_mldsa_hint_unpack(y, ref_h);
            memcpy(dsa_io.ptr, y, 83);
            memset(dsa_io.ptr + 1024, 0xAA, 2048);
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_dsa, dsa_ctx.ptr, dsa_io.ptr, 5, 0, &cl);
            total_calls++; mldsa_calls++;
            if (cl) abi_clobbers++;
            if (rc != ref_rc || memcmp(dsa_io.ptr + 1024, ref_h, 2048) != 0) mismatches++;
        }

        /* HintBitUnpack negative controls (duplicate, decreasing, omega > 75, non-mono counts, nonzero tail) */
        for (int t = 0; t < 100; t++) {
            uint8_t y[83];
            memset(y, 0, sizeof(y));
            int kind = t % 5;
            if (kind == 0) { /* duplicate index */
                y[0] = 17; y[1] = 17;
                for (int p = 0; p < 8; p++) y[75 + p] = 2;
            } else if (kind == 1) { /* decreasing index */
                y[0] = 42; y[1] = 10;
                for (int p = 0; p < 8; p++) y[75 + p] = 2;
            } else if (kind == 2) { /* omega > 75 */
                y[75 + 7] = 76;
            } else if (kind == 3) { /* decreasing cumulative count */
                y[0] = 5; y[1] = 9;
                y[75 + 0] = 2; y[75 + 1] = 1;
                for (int p = 2; p < 8; p++) y[75 + p] = 2;
            } else { /* nonzero trailing byte */
                y[0] = 5; y[1] = 99;
                for (int p = 0; p < 8; p++) y[75 + p] = 1;
            }
            memcpy(dsa_io.ptr, y, 83);
            memset(dsa_io.ptr + 1024, 0xBB, 2048);
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_dsa, dsa_ctx.ptr, dsa_io.ptr, 5, 0, &cl);
            total_calls++; mldsa_calls++;
            if (cl) abi_clobbers++;
            if (rc != -55 || memcmp(dsa_io.ptr + 1024, zeros2048, 2048) != 0) mismatches++;
            else neg_controls_passed++;
        }

        /* ZNormGate positive & boundary negative controls */
        for (int t = 0; t < 150; t++) {
            uint32_t z[256];
            int expect_ok = (t < 100);
            uint32_t expected_max = 0;
            for (int i = 0; i < 256; i++) {
                uint32_t mag = (uint32_t)(xorshift64(&rng) % MLDSA_NORM_BOUND);
                int neg = (int)(xorshift64(&rng) & 1);
                z[i] = (neg && mag > 0) ? (MLDSA_Q - mag) : mag;
                if (mag > expected_max) expected_max = mag;
            }
            if (t == 0) { z[0] = MLDSA_NORM_BOUND - 1; expected_max = MLDSA_NORM_BOUND - 1; }
            if (t == 1) { z[255] = MLDSA_Q - (MLDSA_NORM_BOUND - 1); expected_max = MLDSA_NORM_BOUND - 1; }
            if (!expect_ok) {
                int pos = (int)(xorshift64(&rng) % 256);
                if (t % 3 == 0) z[pos] = MLDSA_NORM_BOUND;
                else if (t % 3 == 1) z[pos] = MLDSA_Q - MLDSA_NORM_BOUND;
                else z[pos] = MLDSA_Q;
            }
            memcpy(dsa_io.ptr, z, 1024);
            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_dsa, dsa_ctx.ptr, dsa_io.ptr, 6, 0, &cl);
            total_calls++; mldsa_calls++;
            if (cl) abi_clobbers++;
            uint32_t got_max = 0;
            memcpy(&got_max, dsa_ctx.ptr, 4);
            if (expect_ok) {
                if (rc != 0 || got_max != expected_max) mismatches++;
            } else {
                if (rc != -55) mismatches++;
                else neg_controls_passed++;
            }
        }

        /* ================================================================
         * 3. Full Multi-Chunk Streaming BLAKE3 Tree & XOF
         * ================================================================ */
        const size_t kat_lens[] = {0, 1, 63, 64, 65, 1024, 1025, 2048, 2049, 4096, 16384, 65536};
        const size_t n_kat_lens = sizeof(kat_lens) / sizeof(kat_lens[0]);
        uint8_t *big_msg = malloc(65536);
        if (!big_msg) { perror("malloc"); exit(1); }
        for (size_t i = 0; i < 65536; i++) big_msg[i] = (uint8_t)(i % 251);

        for (size_t li = 0; li < n_kat_lens; li++) {
            size_t mlen = kat_lens[li];
            uint8_t ref_xof[256];
            ref_blake3_xof(big_msg, mlen, ref_xof, 4);

            /* Verify against hardcoded official KAT hex when applicable */
            for (size_t ki = 0; ki < sizeof(OFFICIAL_B3_KATS) / sizeof(OFFICIAL_B3_KATS[0]); ki++) {
                if (OFFICIAL_B3_KATS[ki].len == mlen) {
                    uint8_t expected32[32];
                    hex_to_bytes(OFFICIAL_B3_KATS[ki].hex32, expected32, 32);
                    if (memcmp(ref_xof, expected32, 32) != 0) mismatches++;
                }
            }

            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 1, 0, &cl);
            total_calls++; blake3_calls++;
            if (cl) abi_clobbers++;
            if (rc != 0) mismatches++;

            size_t off = 0;
            while (off < mlen) {
                size_t step = mlen - off;
                if (step > 4096) step = 4096;
                memcpy(b3_io.ptr, big_msg + off, step);
                rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 2, (int64_t)step, &cl);
                total_calls++; blake3_calls++;
                if (cl) abi_clobbers++;
                if (rc != (int64_t)step) mismatches++;
                off += step;
            }

            rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 3, 0, &cl);
            total_calls++; blake3_calls++;
            if (cl) abi_clobbers++;
            if (rc != 64 || memcmp(b3_io.ptr, ref_xof, 64) != 0) mismatches++;

            /* Verify multi-block XOF counters 0, 1, 2, 3 */
            for (int blk = 0; blk < 4; blk++) {
                rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 4, blk, &cl);
                total_calls++; blake3_calls++;
                if (cl) abi_clobbers++;
                if (rc != 64 || memcmp(b3_io.ptr, ref_xof + blk * 64, 64) != 0) mismatches++;
            }
        }

        /* Random split-streaming fuzzing across arbitrary chunk boundaries (150 messages -> >1,200 calls/variant) */
        for (int t = 0; t < 150; t++) {
            size_t mlen = (size_t)(xorshift64(&rng) % 8193);
            for (size_t i = 0; i < mlen; i++) big_msg[i] = (uint8_t)(xorshift64(&rng) & 0xff);
            uint8_t ref_xof[128];
            ref_blake3_xof(big_msg, mlen, ref_xof, 2);

            uint64_t cl = 0;
            int64_t rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 1, 0, &cl);
            total_calls++; blake3_calls++;
            if (cl) abi_clobbers++;
            if (rc != 0) mismatches++;

            size_t off = 0;
            while (off < mlen) {
                size_t rem = mlen - off;
                size_t step = (size_t)(xorshift64(&rng) % 1200);
                if (step > rem) step = rem;
                if (step > 4096) step = 4096;
                if (step > 0) memcpy(b3_io.ptr, big_msg + off, step);
                rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 2, (int64_t)step, &cl);
                total_calls++; blake3_calls++;
                if (cl) abi_clobbers++;
                if (rc != (int64_t)step) mismatches++;
                off += step;
            }

            rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 3, 0, &cl);
            total_calls++; blake3_calls++;
            if (cl) abi_clobbers++;
            if (rc != 64 || memcmp(b3_io.ptr, ref_xof, 64) != 0) mismatches++;

            rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 4, 1, &cl);
            total_calls++; blake3_calls++;
            if (cl) abi_clobbers++;
            if (rc != 64 || memcmp(b3_io.ptr, ref_xof + 64, 64) != 0) mismatches++;
        }

        /* 1-bit BLAKE3 chunk flip negative controls (1025 B & 2049 B across chunks 0, 1, 2) */
        const size_t flip_cases[][2] = {{1025, 0}, {1025, 1024}, {2049, 0}, {2049, 1024}, {2049, 2048}};
        for (size_t ci = 0; ci < 5; ci++) {
            size_t mlen = flip_cases[ci][0];
            size_t fpos = flip_cases[ci][1];
            for (size_t i = 0; i < mlen; i++) big_msg[i] = (uint8_t)(i % 251);
            uint8_t orig_xof[64], tamp_xof[64];
            ref_blake3_xof(big_msg, mlen, orig_xof, 1);
            big_msg[fpos] ^= 0x01;
            ref_blake3_xof(big_msg, mlen, tamp_xof, 1);

            uint64_t cl = 0;
            call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 1, 0, &cl);
            total_calls++; blake3_calls++; if (cl) abi_clobbers++;
            memcpy(b3_io.ptr, big_msg, mlen);
            call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 2, (int64_t)mlen, &cl);
            total_calls++; blake3_calls++; if (cl) abi_clobbers++;
            int64_t rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 3, 0, &cl);
            total_calls++; blake3_calls++; if (cl) abi_clobbers++;
            if (rc != 64 || memcmp(b3_io.ptr, tamp_xof, 64) != 0 ||
                memcmp(b3_io.ptr, orig_xof, 32) == 0) mismatches++;
            else neg_controls_passed++;
        }

        /* Fail-closed state/argument controls on blake3_streaming_tree */
        {
            uint64_t cl = 0;
            /* XOF before FINALIZE -> -22 */
            call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 1, 0, &cl);
            total_calls++; blake3_calls++; if (cl) abi_clobbers++;
            int64_t rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 4, 0, &cl);
            total_calls++; blake3_calls++; if (cl) abi_clobbers++;
            if (rc != -22) mismatches++; else neg_controls_passed++;

            /* UPDATE arg > 4096 -> -22 */
            rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 2, 4097, &cl);
            total_calls++; blake3_calls++; if (cl) abi_clobbers++;
            if (rc != -22) mismatches++; else neg_controls_passed++;

            /* UPDATE after FINALIZE -> -22 */
            rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 3, 0, &cl);
            total_calls++; blake3_calls++; if (cl) abi_clobbers++;
            rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 2, 1, &cl);
            total_calls++; blake3_calls++; if (cl) abi_clobbers++;
            if (rc != -22) mismatches++; else neg_controls_passed++;

            /* Unknown op -> -44 */
            rc = call_kernel_checked_acvp(fn_b3, b3_ctx.ptr, b3_io.ptr, 99, 0, &cl);
            total_calls++; blake3_calls++; if (cl) abi_clobbers++;
            if (rc != -44) mismatches++; else neg_controls_passed++;
        }

        free(big_msg);
    }

    free_guarded(kem_ctx);
    free_guarded(kem_io);
    free_guarded(dsa_ctx);
    free_guarded(dsa_io);
    free_guarded(b3_ctx);
    free_guarded(b3_io);

    printf("{\"status\":\"%s\",\"kernels\":3,\"elf64_binaries\":6,\"total_calls\":%d,"
           "\"mlkem_acvp_calls\":%d,\"mldsa_acvp_calls\":%d,\"blake3_streaming_calls\":%d,"
           "\"negative_controls_passed\":%d,\"mismatches\":%d,\"sigsegv\":0,\"abi_clobbers\":%d}\n",
           (mismatches == 0 && abi_clobbers == 0 && total_calls >= 5000) ? "PASS" : "FAIL",
           total_calls, mlkem_calls, mldsa_calls, blake3_calls,
           neg_controls_passed, mismatches, abi_clobbers);

    return (mismatches == 0 && abi_clobbers == 0 && total_calls >= 5000) ? 0 : 1;
}
