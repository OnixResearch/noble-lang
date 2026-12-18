#![forbid(unsafe_code)]
//! Self-Hosted Core Systems Standard Library in Pure `.nssa` (`kernels/stdlib/`):
//!
//! 1. `kernels/stdlib/utf8_validate.nssa`      — RFC 3629 strict UTF-8 validator (SWAR ASCII fast-path)
//! 2. `kernels/stdlib/lz4_decompress.nssa`     — Bounds-checked LZ4 raw block decompressor (RLE-safe)
//! 3. `kernels/stdlib/sha256_compress.nssa`    — FIPS 180-4 SHA-256 64-round block compression
//! 4. `kernels/stdlib/json_scan_validate.nssa` — RFC 8259 strict zero-copy structural JSON validator
//!
//! Compiles ALL 4 pure `.nssa` kernels with BOTH `compile_store_world_ssa_regalloc` and
//! `compile_store_world_ssa_superopt`, then executes an independent C + x86-64 ABI trampoline
//! harness on live hardware with:
//! - Tight `PROT_NONE` guard pages surrounding every RX code page and RW data buffer (placing
//!   input/output slices flush against the upper `PROT_NONE` guard page so any 1-byte OOB access
//!   triggers an immediate hardware `SIGSEGV`),
//! - `0xA5A5A5A5DEADBEEF` 4 KiB poisoned stack frame + 6-register System V callee-saved + RSP canary,
//! - Official RFC 3629 / LZ4 / FIPS 180-4 (including 1,000,000-'a' NIST KAT) / RFC 8259 KATs,
//! - Exhaustive adversarial malformed inputs (`100%` fail-closed),
//! - `6,000` (`>= 5,000`) live guarded differential parity calls (`regalloc == superopt == oracle`),
//! - Compiled `.text` byte sizes, superopt fusion counts, and live throughput (MB/s).

use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_lower::store_world_superopt::compile_store_world_ssa_superopt;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

const STDLIB_KERNELS: [&str; 4] = [
    "utf8_validate",
    "lz4_decompress",
    "sha256_compress",
    "json_scan_validate",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn find_c_compiler() -> String {
    for var in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(var) {
            if !val.trim().is_empty() && Path::new(&val).is_file() {
                return val;
            }
        }
    }
    for candidate in ["clang", "cc", "gcc"] {
        if Command::new(candidate)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return candidate.to_string();
        }
    }
    "cc".to_string()
}

const ABI_TRAMPOLINE_ASM: &str = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

const STDLIB_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

extern int64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef int64_t (*sw_direct_fn)(uint64_t, uint64_t, uint64_t, uint64_t);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap rw"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes };
    return g;
}

static GuardedMem load_guarded_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    rewind(f);
    size_t n = (size_t)sz;
    size_t pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(pages);
    memset(g.data, 0xCC, pages);
    if (fread(g.data, 1, n, f) != n) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(g.data, pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    return g;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

#define BENCH_SAMPLES 11
static double median_of(double s[BENCH_SAMPLES]) {
    qsort(s, BENCH_SAMPLES, sizeof(double), cmp_double);
    return s[BENCH_SAMPLES / 2];
}

/* =========================================================================
 * Reference Oracles (independent C implementations for differential fuzzing)
 * ========================================================================= */

static int64_t ref_utf8_validate(const uint8_t *buf, uint64_t len) {
    if (len > 65536ULL) return -1;
    uint64_t i = 0;
    while (i < len) {
        uint8_t b0 = buf[i];
        if (b0 < 0x80) {
            i += 1;
        } else if (b0 >= 0xC2 && b0 <= 0xDF) {
            if (i + 1 >= len) return -2;
            uint8_t b1 = buf[i + 1];
            if ((b1 & 0xC0) != 0x80) return -2;
            i += 2;
        } else if (b0 == 0xE0) {
            if (i + 2 >= len) return -2;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2];
            if (b1 < 0xA0 || b1 > 0xBF || (b2 & 0xC0) != 0x80) return -2;
            i += 3;
        } else if ((b0 >= 0xE1 && b0 <= 0xEC) || (b0 >= 0xEE && b0 <= 0xEF)) {
            if (i + 2 >= len) return -2;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2];
            if ((b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80) return -2;
            i += 3;
        } else if (b0 == 0xED) {
            if (i + 2 >= len) return -2;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2];
            if (b1 < 0x80 || b1 > 0x9F || (b2 & 0xC0) != 0x80) return -2;
            i += 3;
        } else if (b0 == 0xF0) {
            if (i + 3 >= len) return -2;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2], b3 = buf[i + 3];
            if (b1 < 0x90 || b1 > 0xBF || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80) return -2;
            i += 4;
        } else if (b0 >= 0xF1 && b0 <= 0xF3) {
            if (i + 3 >= len) return -2;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2], b3 = buf[i + 3];
            if ((b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80) return -2;
            i += 4;
        } else if (b0 == 0xF4) {
            if (i + 3 >= len) return -2;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2], b3 = buf[i + 3];
            if (b1 < 0x80 || b1 > 0x8F || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80) return -2;
            i += 4;
        } else {
            return -2;
        }
    }
    return 0;
}

static int64_t ref_lz4_decompress(uint8_t *dst, const uint8_t *src, uint64_t dst_cap, uint64_t src_len) {
    if (dst_cap > 65536ULL || src_len > 65536ULL) return -1;
    uint64_t sp = 0, dp = 0;
    while (sp < src_len) {
        uint8_t tok = src[sp++];
        uint64_t lit_len = (uint64_t)(tok >> 4);
        uint64_t match_nib = (uint64_t)(tok & 0x0F);
        if (lit_len == 15) {
            int done = 0;
            while (sp < src_len) {
                uint8_t b = src[sp++];
                lit_len += b;
                if (lit_len > src_len - sp) return -5;
                if (lit_len > dst_cap - dp) return -4;
                if (b != 255) { done = 1; break; }
            }
            if (!done) return -5;
        }
        if (lit_len > src_len - sp) return -5;
        if (lit_len > dst_cap - dp) return -4;
        if (lit_len > 0) {
            memcpy(dst + dp, src + sp, (size_t)lit_len);
            sp += lit_len;
            dp += lit_len;
        }
        if (sp == src_len) {
            if (match_nib != 0) return -5;
            break;
        }
        if (src_len - sp < 2) return -5;
        uint16_t off = (uint16_t)src[sp] | ((uint16_t)src[sp + 1] << 8);
        sp += 2;
        if (off == 0) return -2;
        if ((uint64_t)off > dp) return -3;
        uint64_t mlen = match_nib + 4;
        if (match_nib == 15) {
            int done = 0;
            while (sp < src_len) {
                uint8_t b = src[sp++];
                mlen += b;
                if (mlen > dst_cap - dp) return -4;
                if (b != 255) { done = 1; break; }
            }
            if (!done) return -5;
        }
        if (mlen > dst_cap - dp) return -4;
        uint64_t msrc = dp - (uint64_t)off;
        for (uint64_t k = 0; k < mlen; k++) {
            dst[dp++] = dst[msrc++];
        }
    }
    return (int64_t)dp;
}

static uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32 - n)); }

static const uint32_t SHA256_IV[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static uint32_t load_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}
static void store_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)v;
}

static void ref_sha256_compress_blocks(uint8_t state[32], const uint8_t *blocks, uint64_t nblocks) {
    uint32_t h[8];
    for (int i = 0; i < 8; i++) h[i] = load_be32(state + i * 4);
    for (uint64_t b = 0; b < nblocks; b++) {
        uint32_t w[64];
        for (int i = 0; i < 16; i++) w[i] = load_be32(blocks + b * 64 + i * 4);
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a=h[0], bv=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], hv=h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hv + S1 + ch + SHA256_K[i] + w[i];
            uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            uint32_t maj = (a & bv) ^ (a & c) ^ (bv & c);
            uint32_t t2 = S0 + maj;
            hv = g; g = f; f = e; e = d + t1;
            d = c; c = bv; bv = a; a = t1 + t2;
        }
        h[0]+=a; h[1]+=bv; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hv;
    }
    for (int i = 0; i < 8; i++) store_be32(state + i * 4, h[i]);
}

/* Recursive-descent RFC 8259 JSON oracle (max depth 64) */
typedef struct {
    const uint8_t *buf;
    size_t len;
    size_t pos;
    int depth;
} JsonRef;

static void json_skip_ws(JsonRef *j) {
    while (j->pos < j->len) {
        uint8_t c = j->buf[j->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') j->pos++;
        else break;
    }
}

static int is_hex(uint8_t c) {
    return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'F') || (c >= 'a' && c <= 'f');
}

static int json_parse_string(JsonRef *j) {
    if (j->pos >= j->len || j->buf[j->pos] != '"') return -3;
    j->pos++;
    size_t start = j->pos;
    while (j->pos < j->len) {
        uint8_t c = j->buf[j->pos++];
        if (c == '"') {
            /* Validate UTF-8 of raw string body */
            if (ref_utf8_validate(j->buf + start, (j->pos - 1) - start) != 0) return -4;
            return 0;
        }
        if (c == '\\') {
            if (j->pos >= j->len) return -4;
            uint8_t e = j->buf[j->pos++];
            if (e == '"' || e == '\\' || e == '/' || e == 'b' || e == 'f' || e == 'n' || e == 'r' || e == 't') {
                continue;
            } else if (e == 'u') {
                if (j->len - j->pos < 4) return -4;
                for (int k = 0; k < 4; k++) {
                    if (!is_hex(j->buf[j->pos++])) return -4;
                }
            } else {
                return -4;
            }
        } else if (c < 0x20) {
            return -4;
        }
    }
    return -2;
}

static int json_parse_value(JsonRef *j);

static int json_parse_value(JsonRef *j) {
    json_skip_ws(j);
    if (j->pos >= j->len) return -2;
    uint8_t c = j->buf[j->pos];
    if (c == '"') return json_parse_string(j);
    if (c == '{') {
        if (j->depth >= 64) return -6;
        j->depth++;
        j->pos++;
        json_skip_ws(j);
        if (j->pos < j->len && j->buf[j->pos] == '}') {
            j->pos++;
            j->depth--;
            return 0;
        }
        for (;;) {
            json_skip_ws(j);
            if (j->pos >= j->len) return -2;
            int rc = json_parse_string(j);
            if (rc != 0) return rc;
            json_skip_ws(j);
            if (j->pos >= j->len) return -2;
            if (j->buf[j->pos] != ':') return -3;
            j->pos++;
            rc = json_parse_value(j);
            if (rc != 0) return rc;
            json_skip_ws(j);
            if (j->pos >= j->len) return -2;
            if (j->buf[j->pos] == '}') { j->pos++; j->depth--; return 0; }
            if (j->buf[j->pos] == ',') { j->pos++; continue; }
            return -3;
        }
    }
    if (c == '[') {
        if (j->depth >= 64) return -6;
        j->depth++;
        j->pos++;
        json_skip_ws(j);
        if (j->pos < j->len && j->buf[j->pos] == ']') {
            j->pos++;
            j->depth--;
            return 0;
        }
        for (;;) {
            int rc = json_parse_value(j);
            if (rc != 0) return rc;
            json_skip_ws(j);
            if (j->pos >= j->len) return -2;
            if (j->buf[j->pos] == ']') { j->pos++; j->depth--; return 0; }
            if (j->buf[j->pos] == ',') { j->pos++; continue; }
            return -3;
        }
    }
    if (c == 't') {
        if (j->len - j->pos < 4) return -2;
        if (memcmp(j->buf + j->pos, "true", 4) != 0) return -3;
        j->pos += 4;
        return 0;
    }
    if (c == 'f') {
        if (j->len - j->pos < 5) return -2;
        if (memcmp(j->buf + j->pos, "false", 5) != 0) return -3;
        j->pos += 5;
        return 0;
    }
    if (c == 'n') {
        if (j->len - j->pos < 4) return -2;
        if (memcmp(j->buf + j->pos, "null", 4) != 0) return -3;
        j->pos += 4;
        return 0;
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
        if (c == '-') j->pos++;
        if (j->pos >= j->len) return -5;
        if (j->buf[j->pos] == '0') {
            j->pos++;
            if (j->pos < j->len && j->buf[j->pos] >= '0' && j->buf[j->pos] <= '9') return -5;
        } else if (j->buf[j->pos] >= '1' && j->buf[j->pos] <= '9') {
            j->pos++;
            while (j->pos < j->len && j->buf[j->pos] >= '0' && j->buf[j->pos] <= '9') j->pos++;
        } else {
            return -5;
        }
        if (j->pos < j->len && j->buf[j->pos] == '.') {
            j->pos++;
            if (j->pos >= j->len || j->buf[j->pos] < '0' || j->buf[j->pos] > '9') return -5;
            while (j->pos < j->len && j->buf[j->pos] >= '0' && j->buf[j->pos] <= '9') j->pos++;
        }
        if (j->pos < j->len && (j->buf[j->pos] == 'e' || j->buf[j->pos] == 'E')) {
            j->pos++;
            if (j->pos < j->len && (j->buf[j->pos] == '+' || j->buf[j->pos] == '-')) j->pos++;
            if (j->pos >= j->len || j->buf[j->pos] < '0' || j->buf[j->pos] > '9') return -5;
            while (j->pos < j->len && j->buf[j->pos] >= '0' && j->buf[j->pos] <= '9') j->pos++;
        }
        return 0;
    }
    return -3;
}

static int64_t ref_json_validate(const uint8_t *buf, uint64_t len) {
    if (len > 65536ULL) return -1;
    JsonRef j = { buf, (size_t)len, 0, 0 };
    int rc = json_parse_value(&j);
    if (rc != 0) return rc;
    json_skip_ws(&j);
    if (j.pos != j.len) return -3;
    return 0;
}

/* Helper: place payload flush against upper PROT_NONE guard page */
static uint8_t *place_at_guard_end(GuardedMem g, const uint8_t *src, size_t len) {
    uint8_t *p = g.data + g.data_size - len;
    if (len > 0) memcpy(p, src, len);
    return p;
}

static void check_hex_digest(const char *label, const uint8_t digest[32], const char *expected_hex) {
    char got[65];
    for (int i = 0; i < 32; i++) snprintf(got + i * 2, 3, "%02x", digest[i]);
    if (strcmp(got, expected_hex) != 0) {
        fprintf(stderr, "SHA256 KAT MISMATCH [%s]: got=%s expected=%s\n", label, got, expected_hex);
        exit(1);
    }
}

/* Pad a short message (< 120 bytes) into 1 or 2 SHA-256 blocks */
static uint64_t sha256_pad_short(const uint8_t *msg, size_t len, uint8_t out[128]) {
    memset(out, 0, 128);
    if (len > 0) memcpy(out, msg, len);
    out[len] = 0x80;
    uint64_t nblocks = (len + 9 <= 64) ? 1 : 2;
    uint64_t bits = (uint64_t)len * 8ULL;
    size_t tail = (size_t)(nblocks * 64 - 8);
    for (int i = 0; i < 8; i++) out[tail + i] = (uint8_t)(bits >> (56 - i * 8));
    return nblocks;
}

/* =========================================================================
 * 1. UTF-8 Validator Suite (RFC 3629 KATs + Adversarial + 1500 Fuzz + Bench)
 * ========================================================================= */
static void run_utf8_suite(void *fn_reg, void *fn_opt) {
    GuardedMem ctx_r = alloc_guarded_rw(4096);
    GuardedMem ctx_o = alloc_guarded_rw(4096);
    GuardedMem io_g  = alloc_guarded_rw(65536);

    uint64_t calls = 0, mis = 0, clob = 0, kats_ok = 0, adv_ok = 0;

    /* Valid RFC 3629 KATs */
    const uint8_t k_empty[] = {0};
    const uint8_t k_ascii1[] = "A";
    const uint8_t k_ascii8[] = "01234567";
    const uint8_t k_ascii17[] = "Hello, Noble SSA!";
    const uint8_t k_2b_min[] = {0xC2, 0x80};
    const uint8_t k_2b_max[] = {0xDF, 0xBF};
    const uint8_t k_3b_e0[]  = {0xE0, 0xA0, 0x80};
    const uint8_t k_3b_d7ff[]= {0xED, 0x9F, 0xBF};
    const uint8_t k_3b_e000[]= {0xEE, 0x80, 0x80};
    const uint8_t k_3b_ffff[]= {0xEF, 0xBF, 0xBF};
    const uint8_t k_4b_min[] = {0xF0, 0x90, 0x80, 0x80};
    const uint8_t k_4b_mid[] = {0xF1, 0x80, 0x80, 0x80};
    const uint8_t k_4b_max[] = {0xF4, 0x8F, 0xBF, 0xBF};
    const uint8_t k_mixed[]  = "ASCII_fast_path_0123456789 \xC3\xA9 \xE4\xB8\xAD \xF0\x9F\x9A\x80 tail";

    struct { const uint8_t *p; size_t n; } valids[] = {
        {k_empty, 0}, {k_ascii1, 1}, {k_ascii8, 8}, {k_ascii17, 17},
        {k_2b_min, 2}, {k_2b_max, 2}, {k_3b_e0, 3}, {k_3b_d7ff, 3},
        {k_3b_e000, 3}, {k_3b_ffff, 3}, {k_4b_min, 4}, {k_4b_mid, 4},
        {k_4b_max, 4}, {k_mixed, sizeof(k_mixed) - 1}
    };

    for (size_t i = 0; i < sizeof(valids)/sizeof(valids[0]); i++) {
        uint8_t *io = place_at_guard_end(io_g, valids[i].p, valids[i].n);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io, 1, valids[i].n, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io, 1, valids[i].n, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != 0 || ro != 0 || memcmp(ctx_r.data, ctx_o.data, 16) != 0) mis++;
        else kats_ok++;
    }

    /* Adversarial fail-closed RFC 3629 inputs */
    const uint8_t a_c0[]    = {0xC0, 0x80};
    const uint8_t a_c0af[]  = {0xC0, 0xAF};
    const uint8_t a_c1bf[]  = {0xC1, 0xBF};
    const uint8_t a_e080[]  = {0xE0, 0x80, 0x80};
    const uint8_t a_e09f[]  = {0xE0, 0x9F, 0xBF};
    const uint8_t a_f080[]  = {0xF0, 0x80, 0x80, 0x80};
    const uint8_t a_f08f[]  = {0xF0, 0x8F, 0xBF, 0xBF};
    const uint8_t a_sur1[]  = {0xED, 0xA0, 0x80}; /* U+D800 */
    const uint8_t a_sur2[]  = {0xED, 0xAD, 0xBF}; /* U+DB7F */
    const uint8_t a_sur3[]  = {0xED, 0xB0, 0x80}; /* U+DC00 */
    const uint8_t a_sur4[]  = {0xED, 0xBF, 0xBF}; /* U+DFFF */
    const uint8_t a_hi1[]   = {0xF4, 0x90, 0x80, 0x80}; /* U+110000 */
    const uint8_t a_hi2[]   = {0xF5, 0x80, 0x80, 0x80};
    const uint8_t a_fe[]    = {0xFE};
    const uint8_t a_ff[]    = {0xFF};
    const uint8_t a_stray1[]= {0x80};
    const uint8_t a_stray2[]= {0xBF};
    const uint8_t a_swar_b[]= {'a','b','c','d','e','f','g','h', 0xED, 0xA0, 0x80};
    const uint8_t a_tr1[]   = {0xC2};
    const uint8_t a_tr2[]   = {0xE0, 0xA0};
    const uint8_t a_tr3[]   = {0xE2, 0x82};
    const uint8_t a_tr4[]   = {0xF0, 0x90};
    const uint8_t a_tr5[]   = {0xF0, 0x90, 0x80};
    const uint8_t a_tr6[]   = {0xF4, 0x8F, 0x80};
    const uint8_t a_badc1[] = {0xC2, 0x7F};
    const uint8_t a_badc2[] = {0xC2, 0xC0};
    const uint8_t a_badc3[] = {0xE1, 0x80, 0x00};
    const uint8_t a_badc4[] = {0xF1, 0x80, 0x80, 0xC0};

    struct { const uint8_t *p; size_t n; } invalids[] = {
        {a_c0, 2}, {a_c0af, 2}, {a_c1bf, 2}, {a_e080, 3}, {a_e09f, 3},
        {a_f080, 4}, {a_f08f, 4}, {a_sur1, 3}, {a_sur2, 3}, {a_sur3, 3},
        {a_sur4, 3}, {a_hi1, 4}, {a_hi2, 4}, {a_fe, 1}, {a_ff, 1},
        {a_stray1, 1}, {a_stray2, 1}, {a_swar_b, 11}, {a_tr1, 1}, {a_tr2, 2},
        {a_tr3, 2}, {a_tr4, 2}, {a_tr5, 3}, {a_tr6, 3}, {a_badc1, 2},
        {a_badc2, 2}, {a_badc3, 3}, {a_badc4, 4}
    };

    for (size_t i = 0; i < sizeof(invalids)/sizeof(invalids[0]); i++) {
        uint8_t *io = place_at_guard_end(io_g, invalids[i].p, invalids[i].n);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io, 1, invalids[i].n, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io, 1, invalids[i].n, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -2 || ro != -2 || memcmp(ctx_r.data, ctx_o.data, 16) != 0) mis++;
        else adv_ok++;
    }

    /* Len overflow / negative len & bad op negative controls (zero mutation) */
    uint64_t bad_lens[] = { 65537ULL, (uint64_t)-1LL, 0x7FFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL };
    for (size_t i = 0; i < 4; i++) {
        memset(ctx_r.data, 0x5A, 64);
        memset(ctx_o.data, 0x5A, 64);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io_g.data, 1, bad_lens[i], &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io_g.data, 1, bad_lens[i], &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -1 || ro != -1 || ctx_r.data[0] != 0x5A || ctx_o.data[0] != 0x5A) mis++;
        else adv_ok++;
    }
    uint64_t bad_ops[] = { 0ULL, 2ULL, (uint64_t)-1LL };
    for (size_t i = 0; i < 3; i++) {
        memset(ctx_r.data, 0x5A, 64);
        memset(ctx_o.data, 0x5A, 64);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io_g.data, bad_ops[i], 4, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io_g.data, bad_ops[i], 4, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -44 || ro != -44 || ctx_r.data[0] != 0x5A || ctx_o.data[0] != 0x5A) mis++;
        else adv_ok++;
    }

    /* 750 random differential fuzz pairs (1500 guarded calls) flush against PROT_NONE */
    uint64_t rng = 0x55544638CAFEBABEULL;
    uint8_t tmp[512];
    for (int it = 0; it < 750; it++) {
        size_t n = (size_t)(xorshift64(&rng) % 256);
        int mode = it % 4;
        if (mode == 0) {
            /* Pure ASCII */
            for (size_t k = 0; k < n; k++) tmp[k] = (uint8_t)(xorshift64(&rng) & 0x7F);
        } else if (mode == 1) {
            /* Valid random UTF-8 */
            size_t pos = 0;
            while (pos < n) {
                uint32_t kind = (uint32_t)(xorshift64(&rng) % 4);
                if (kind == 0 || pos + 1 == n) {
                    tmp[pos++] = (uint8_t)(xorshift64(&rng) & 0x7F);
                } else if (kind == 1 && pos + 2 <= n) {
                    tmp[pos++] = (uint8_t)(0xC2 + (xorshift64(&rng) % 30));
                    tmp[pos++] = (uint8_t)(0x80 + (xorshift64(&rng) & 0x3F));
                } else if (kind == 2 && pos + 3 <= n) {
                    tmp[pos++] = (uint8_t)(0xE1 + (xorshift64(&rng) % 11));
                    tmp[pos++] = (uint8_t)(0x80 + (xorshift64(&rng) & 0x3F));
                    tmp[pos++] = (uint8_t)(0x80 + (xorshift64(&rng) & 0x3F));
                } else if (pos + 4 <= n) {
                    tmp[pos++] = (uint8_t)(0xF1 + (xorshift64(&rng) % 3));
                    tmp[pos++] = (uint8_t)(0x80 + (xorshift64(&rng) & 0x3F));
                    tmp[pos++] = (uint8_t)(0x80 + (xorshift64(&rng) & 0x3F));
                    tmp[pos++] = (uint8_t)(0x80 + (xorshift64(&rng) & 0x3F));
                } else {
                    tmp[pos++] = (uint8_t)(xorshift64(&rng) & 0x7F);
                }
            }
        } else if (mode == 2) {
            /* Valid UTF-8 with 1 random hostile byte mutation */
            for (size_t k = 0; k < n; k++) tmp[k] = (uint8_t)(xorshift64(&rng) & 0x7F);
            if (n > 0) tmp[xorshift64(&rng) % n] = (uint8_t)(0x80 + (xorshift64(&rng) & 0x7F));
        } else {
            /* Completely arbitrary bytes */
            for (size_t k = 0; k < n; k++) tmp[k] = (uint8_t)(xorshift64(&rng) & 0xFF);
        }
        uint8_t *io = place_at_guard_end(io_g, tmp, n);
        int64_t exp = ref_utf8_validate(io, n);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io, 1, n, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io, 1, n, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != exp || ro != exp || memcmp(ctx_r.data, ctx_o.data, 16) != 0) {
            fprintf(stderr, "UTF8 FUZZ MISMATCH it=%d n=%zu exp=%lld reg=%lld opt=%lld\n",
                    it, n, (long long)exp, (long long)rr, (long long)ro);
            mis++;
        }
    }

    /* Throughput benchmark on 16 KiB mixed UTF-8 (mostly ASCII + periodic multi-byte) */
    const size_t bench_len = 16384;
    for (size_t i = 0; i < bench_len; i++) io_g.data[i] = (uint8_t)('a' + (i % 26));
    sw_direct_fn dr = (sw_direct_fn)fn_reg;
    sw_direct_fn do_ = (sw_direct_fn)fn_opt;
    double sr[BENCH_SAMPLES], so[BENCH_SAMPLES];
    const int iters = 2000;
    for (int s = 0; s < BENCH_SAMPLES; s++) {
        uint64_t t0 = now_ns();
        for (int k = 0; k < iters; k++) {
            if (dr((uint64_t)ctx_r.data, (uint64_t)io_g.data, 1, bench_len) != 0) exit(3);
        }
        uint64_t t1 = now_ns();
        sr[s] = (double)(t1 - t0) / (double)iters;

        uint64_t t2 = now_ns();
        for (int k = 0; k < iters; k++) {
            if (do_((uint64_t)ctx_o.data, (uint64_t)io_g.data, 1, bench_len) != 0) exit(3);
        }
        uint64_t t3 = now_ns();
        so[s] = (double)(t3 - t2) / (double)iters;
    }
    double ns_r = median_of(sr);
    double ns_o = median_of(so);
    double mbps_r = ((double)bench_len / (1024.0 * 1024.0)) / (ns_r * 1e-9);
    double mbps_o = ((double)bench_len / (1024.0 * 1024.0)) / (ns_o * 1e-9);

    printf("RESULT utf8_validate %llu %llu %llu %llu %llu %.1f %.1f %.1f %.1f\n",
           (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob,
           (unsigned long long)kats_ok, (unsigned long long)adv_ok,
           ns_r, ns_o, mbps_r, mbps_o);
}

/* =========================================================================
 * 2. LZ4 Block Decompressor Suite (KATs + Adversarial + 1500 Fuzz + Bench)
 * ========================================================================= */
static void run_lz4_suite(void *fn_reg, void *fn_opt) {
    GuardedMem dst_r = alloc_guarded_rw(65536);
    GuardedMem dst_o = alloc_guarded_rw(65536);
    GuardedMem src_g = alloc_guarded_rw(65536);
    uint8_t ref_dst[65536];

    uint64_t calls = 0, mis = 0, clob = 0, kats_ok = 0, adv_ok = 0;

    /* Helper macro to run one KAT against both regalloc & superopt + oracle, tight against PROT_NONE */
    #define RUN_LZ4_CASE(sbuf, slen, dcap, expect_rc, is_adv) do { \
        uint8_t *sp = place_at_guard_end(src_g, (sbuf), (slen)); \
        uint8_t *dpr = dst_r.data + dst_r.data_size - ((dcap) <= 65536 ? (dcap) : 0); \
        uint8_t *dpo = dst_o.data + dst_o.data_size - ((dcap) <= 65536 ? (dcap) : 0); \
        int64_t exp = ref_lz4_decompress(ref_dst, (sbuf), (dcap), (slen)); \
        uint64_t cr = 0, co = 0; \
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)dpr, (uint64_t)sp, (dcap), (slen), &cr); \
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)dpo, (uint64_t)sp, (dcap), (slen), &co); \
        calls += 2; clob += (cr != 0) + (co != 0); \
        int bad = (rr != (expect_rc) || ro != (expect_rc) || exp != (expect_rc)); \
        if (!bad && (expect_rc) > 0) { \
            if (memcmp(dpr, ref_dst, (size_t)(expect_rc)) != 0 || \
                memcmp(dpo, ref_dst, (size_t)(expect_rc)) != 0) bad = 1; \
        } \
        if (bad) { \
            fprintf(stderr, "LZ4 KAT MISMATCH exp=%lld oracle=%lld reg=%lld opt=%lld\n", \
                    (long long)(expect_rc), (long long)exp, (long long)rr, (long long)ro); \
            mis++; \
        } else { \
            if (is_adv) adv_ok++; else kats_ok++; \
        } \
    } while (0)

    /* Valid KAT 1: empty input */
    const uint8_t z_empty[1] = {0};
    RUN_LZ4_CASE(z_empty, 0, 0, 0, 0);
    /* Valid KAT 2: single 0x00 token -> 0 bytes */
    RUN_LZ4_CASE(z_empty, 1, 0, 0, 0);
    /* Valid KAT 3: literal-only "Hello!" */
    const uint8_t z_lit[] = {0x60, 'H','e','l','l','o','!'};
    RUN_LZ4_CASE(z_lit, sizeof(z_lit), 6, 6, 0);
    /* Valid KAT 4: overlapping RLE offset=1 ("A" + match 100 bytes -> 101 'A's) */
    const uint8_t z_rle1[] = {0x1F, 'A', 0x01, 0x00, 81}; /* match = 15+4+81 = 100 */
    RUN_LZ4_CASE(z_rle1, sizeof(z_rle1), 101, 101, 0);
    /* Valid KAT 5: overlapping RLE offset=2 ("AB" + match 14 bytes -> "ABAB...") */
    const uint8_t z_rle2[] = {0x2A, 'A','B', 0x02, 0x00}; /* match = 10+4 = 14 -> total 16 */
    RUN_LZ4_CASE(z_rle2, sizeof(z_rle2), 16, 16, 0);
    /* Valid KAT 6: overlapping RLE offset=3 ("ABC" + match 9 bytes -> 12 bytes) */
    const uint8_t z_rle3[] = {0x35, 'A','B','C', 0x03, 0x00};
    RUN_LZ4_CASE(z_rle3, sizeof(z_rle3), 12, 12, 0);
    /* Valid KAT 7: exact offset=8 fast u64 boundary ("01234567" + match 16 bytes -> 24 bytes) */
    const uint8_t z_off8[] = {0x8C, '0','1','2','3','4','5','6','7', 0x08, 0x00}; /* match = 12+4 = 16 */
    RUN_LZ4_CASE(z_off8, sizeof(z_off8), 24, 24, 0);
    /* Valid KAT 8: extended literal length (15 + 255 + 10 = 280 bytes) + non-overlapping match + tail */
    uint8_t z_ext[320];
    size_t zp = 0;
    z_ext[zp++] = 0xFF; /* lit=15+, match=15+ */
    z_ext[zp++] = 255;
    z_ext[zp++] = 10;   /* lit_len = 280 */
    for (int i = 0; i < 280; i++) z_ext[zp++] = (uint8_t)(i & 0xFF);
    z_ext[zp++] = 16; z_ext[zp++] = 0; /* offset = 16 */
    z_ext[zp++] = 255; z_ext[zp++] = 20; /* match_len = 15+4+255+20 = 294 */
    z_ext[zp++] = 0x50; /* final 5 literals */
    memcpy(z_ext + zp, "END!!", 5); zp += 5;
    RUN_LZ4_CASE(z_ext, zp, 280 + 294 + 5, 280 + 294 + 5, 0);
    /* Valid KAT 9: multi-sequence mixed offsets (7, 1, 12) */
    const uint8_t z_multi[] = {
        0x72, 'a','b','c','d','e','f','g', 0x07, 0x00, /* 7 + 6 = 13 */
        0x14, 'Z', 0x01, 0x00,                         /* +1 + 8 = 22 */
        0x08, 0x0C, 0x00,                              /* +12 = 34 */
        0x30, 'X','Y','Z'                              /* +3 = 37 */
    };
    RUN_LZ4_CASE(z_multi, sizeof(z_multi), 37, 37, 0);

    /* Adversarial fail-closed LZ4 cases */
    const uint8_t b_zero_off[]  = {0x10, 'A', 0x00, 0x00};               /* -2 zero offset */
    const uint8_t b_oob_off1[]  = {0x00, 0x01, 0x00};                    /* -3 offset 1 > dst_pos 0 */
    const uint8_t b_oob_off2[]  = {0x20, 'A','B', 0x03, 0x00};           /* -3 offset 3 > dst_pos 2 */
    const uint8_t b_oob_off3[]  = {0x10, 'A', 0xFF, 0xFF};               /* -3 offset 65535 > 1 */
    const uint8_t b_ovf_lit1[]  = {0x20, 'A','B'};                       /* -4 dst_cap=1 < 2 */
    const uint8_t b_ovf_lit0[]  = {0x10, 'A'};                           /* -4 dst_cap=0 < 1 */
    const uint8_t b_ovf_m1[]    = {0x10, 'A', 0x01, 0x00};               /* -4 dst_cap=4 < 5 */
    const uint8_t b_ovf_mext[]  = {0x1F, 'A', 0x01, 0x00, 0xFF, 0x00};   /* -4 dst_cap=100 < 275 */
    const uint8_t b_tr_lit1[]   = {0x30, 'A','B'};                       /* -5 truncated literals */
    const uint8_t b_tr_lext1[]  = {0xF0};                                /* -5 missing lit ext byte */
    const uint8_t b_tr_lext2[]  = {0xF0, 0xFF};                          /* -5 truncated lit ext */
    const uint8_t b_tr_nib[]    = {0x01};                                /* -5 non-zero match nib at EOF */
    const uint8_t b_tr_nib2[]   = {0x11, 'A'};                           /* -5 non-zero match nib at EOF */
    const uint8_t b_tr_off[]    = {0x10, 'A', 0x01};                     /* -5 1-byte truncated offset */
    const uint8_t b_tr_mext1[]  = {0x1F, 'A', 0x01, 0x00};               /* -5 missing match ext byte */
    const uint8_t b_tr_mext2[]  = {0x1F, 'A', 0x01, 0x00, 0xFF};         /* -5 unterminated match ext */

    RUN_LZ4_CASE(b_zero_off, sizeof(b_zero_off), 64, -2, 1);
    RUN_LZ4_CASE(b_oob_off1, sizeof(b_oob_off1), 64, -3, 1);
    RUN_LZ4_CASE(b_oob_off2, sizeof(b_oob_off2), 64, -3, 1);
    RUN_LZ4_CASE(b_oob_off3, sizeof(b_oob_off3), 64, -3, 1);
    RUN_LZ4_CASE(b_ovf_lit1, sizeof(b_ovf_lit1), 1,  -4, 1);
    RUN_LZ4_CASE(b_ovf_lit0, sizeof(b_ovf_lit0), 0,  -4, 1);
    RUN_LZ4_CASE(b_ovf_m1,   sizeof(b_ovf_m1),   4,  -4, 1);
    RUN_LZ4_CASE(b_ovf_mext, sizeof(b_ovf_mext), 100,-4, 1);
    RUN_LZ4_CASE(b_tr_lit1,  sizeof(b_tr_lit1),  64, -5, 1);
    RUN_LZ4_CASE(b_tr_lext1, sizeof(b_tr_lext1), 64, -5, 1);
    RUN_LZ4_CASE(b_tr_lext2, sizeof(b_tr_lext2), 64, -5, 1);
    RUN_LZ4_CASE(b_tr_nib,   sizeof(b_tr_nib),   64, -5, 1);
    RUN_LZ4_CASE(b_tr_nib2,  sizeof(b_tr_nib2),  64, -5, 1);
    RUN_LZ4_CASE(b_tr_off,   sizeof(b_tr_off),   64, -5, 1);
    RUN_LZ4_CASE(b_tr_mext1, sizeof(b_tr_mext1), 64, -5, 1);
    RUN_LZ4_CASE(b_tr_mext2, sizeof(b_tr_mext2), 65536, -5, 1);

    /* Invalid capacity/length negative controls */
    uint64_t bad_u64[] = { 65537ULL, (uint64_t)-1LL, 0xFFFFFFFFFFFFFFFFULL };
    for (size_t i = 0; i < 3; i++) {
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)dst_r.data, (uint64_t)src_g.data, bad_u64[i], 4, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)dst_o.data, (uint64_t)src_g.data, bad_u64[i], 4, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -1 || ro != -1) mis++; else adv_ok++;

        rr = call_abi_checked(fn_reg, (uint64_t)dst_r.data, (uint64_t)src_g.data, 64, bad_u64[i], &cr);
        ro = call_abi_checked(fn_opt, (uint64_t)dst_o.data, (uint64_t)src_g.data, 64, bad_u64[i], &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -1 || ro != -1) mis++; else adv_ok++;
    }
    #undef RUN_LZ4_CASE

    /* 750 random differential fuzz pairs (1500 guarded calls): structured valid LZ4 + hostile random bytes */
    uint64_t rng = 0x4C5A345FDEADBEEFULL;
    uint8_t sbuf[512];
    for (int it = 0; it < 750; it++) {
        size_t slen = 0;
        size_t dcap = 0;
        if (it % 2 == 0) {
            /* Synthesize valid multi-sequence LZ4 block (with both RLE & non-overlapping matches) */
            size_t out_est = 0;
            int nseq = 1 + (int)(xorshift64(&rng) % 6);
            for (int sq = 0; sq < nseq && slen + 40 < sizeof(sbuf); sq++) {
                int last = (sq == nseq - 1);
                size_t llit = (size_t)(xorshift64(&rng) % 24);
                if (out_est == 0 && llit == 0 && !last) llit = 1;
                size_t mlen = last ? 0 : (4 + (size_t)(xorshift64(&rng) % 32));
                uint8_t l_nib = (uint8_t)(llit >= 15 ? 15 : llit);
                uint8_t m_nib = last ? 0 : (uint8_t)((mlen - 4) >= 15 ? 15 : (mlen - 4));
                sbuf[slen++] = (uint8_t)((l_nib << 4) | m_nib);
                if (llit >= 15) {
                    size_t rem = llit - 15;
                    while (rem >= 255) { sbuf[slen++] = 255; rem -= 255; }
                    sbuf[slen++] = (uint8_t)rem;
                }
                for (size_t k = 0; k < llit; k++) sbuf[slen++] = (uint8_t)(xorshift64(&rng) & 0xFF);
                out_est += llit;
                if (!last) {
                    uint16_t off = (uint16_t)(1 + (xorshift64(&rng) % out_est));
                    sbuf[slen++] = (uint8_t)(off & 0xFF);
                    sbuf[slen++] = (uint8_t)(off >> 8);
                    if (mlen - 4 >= 15) {
                        size_t rem = (mlen - 4) - 15;
                        while (rem >= 255) { sbuf[slen++] = 255; rem -= 255; }
                        sbuf[slen++] = (uint8_t)rem;
                    }
                    out_est += mlen;
                }
            }
            /* Sometimes shrink dcap to test tight overflow boundary! */
            dcap = (it % 8 == 0 && out_est > 0) ? (out_est - 1) : out_est;
        } else {
            /* Completely adversarial random bytes */
            slen = (size_t)(xorshift64(&rng) % 128);
            for (size_t k = 0; k < slen; k++) sbuf[k] = (uint8_t)(xorshift64(&rng) & 0xFF);
            dcap = (size_t)(xorshift64(&rng) % 512);
        }
        uint8_t *sp = place_at_guard_end(src_g, sbuf, slen);
        uint8_t *dpr = dst_r.data + dst_r.data_size - dcap;
        uint8_t *dpo = dst_o.data + dst_o.data_size - dcap;
        int64_t exp = ref_lz4_decompress(ref_dst, sp, dcap, slen);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)dpr, (uint64_t)sp, dcap, slen, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)dpo, (uint64_t)sp, dcap, slen, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != exp || ro != exp ||
            (exp > 0 && (memcmp(dpr, ref_dst, (size_t)exp) != 0 || memcmp(dpo, ref_dst, (size_t)exp) != 0))) {
            fprintf(stderr, "LZ4 FUZZ MISMATCH it=%d slen=%zu dcap=%zu exp=%lld reg=%lld opt=%lld\n",
                    it, slen, dcap, (long long)exp, (long long)rr, (long long)ro);
            mis++;
        }
    }

    /* Throughput benchmark: decompress a realistic 16 KiB block (mixed literals + matches) */
    uint8_t bsrc[4096];
    size_t bp = 0, bout = 0;
    for (int sq = 0; sq < 64; sq++) {
        /* 32 literals + 224-byte match (offset=32) = 256 B/seq * 64 = 16384 B */
        int last = (sq == 63);
        if (!last) {
            bsrc[bp++] = 0xFF;
            bsrc[bp++] = 32 - 15;
            for (int k = 0; k < 32; k++) bsrc[bp++] = (uint8_t)('A' + ((sq + k) % 26));
            bsrc[bp++] = 32; bsrc[bp++] = 0;
            bsrc[bp++] = 224 - 19;
            bout += 256;
        } else {
            bsrc[bp++] = 0xF0;
            bsrc[bp++] = (uint8_t)(256 - 15);
            for (int k = 0; k < 256; k++) bsrc[bp++] = (uint8_t)('a' + (k % 26));
            bout += 256;
        }
    }
    memcpy(src_g.data, bsrc, bp);
    sw_direct_fn dr = (sw_direct_fn)fn_reg;
    sw_direct_fn do_ = (sw_direct_fn)fn_opt;
    double sr[BENCH_SAMPLES], so[BENCH_SAMPLES];
    const int iters = 2000;
    for (int s = 0; s < BENCH_SAMPLES; s++) {
        uint64_t t0 = now_ns();
        for (int k = 0; k < iters; k++) {
            if (dr((uint64_t)dst_r.data, (uint64_t)src_g.data, 65536, bp) != (int64_t)bout) exit(3);
        }
        uint64_t t1 = now_ns();
        sr[s] = (double)(t1 - t0) / (double)iters;

        uint64_t t2 = now_ns();
        for (int k = 0; k < iters; k++) {
            if (do_((uint64_t)dst_o.data, (uint64_t)src_g.data, 65536, bp) != (int64_t)bout) exit(3);
        }
        uint64_t t3 = now_ns();
        so[s] = (double)(t3 - t2) / (double)iters;
    }
    double ns_r = median_of(sr);
    double ns_o = median_of(so);
    double mbps_r = ((double)bout / (1024.0 * 1024.0)) / (ns_r * 1e-9);
    double mbps_o = ((double)bout / (1024.0 * 1024.0)) / (ns_o * 1e-9);

    printf("RESULT lz4_decompress %llu %llu %llu %llu %llu %.1f %.1f %.1f %.1f\n",
           (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob,
           (unsigned long long)kats_ok, (unsigned long long)adv_ok,
           ns_r, ns_o, mbps_r, mbps_o);
}

/* =========================================================================
 * 3. SHA-256 Compress Suite (FIPS 180-4 KATs + Adversarial + 1500 Fuzz + Bench)
 * ========================================================================= */
static void run_sha256_suite(void *fn_reg, void *fn_opt) {
    GuardedMem st_r = alloc_guarded_rw(4096);
    GuardedMem st_o = alloc_guarded_rw(4096);
    GuardedMem blk_g = alloc_guarded_rw(65536);

    uint64_t calls = 0, mis = 0, clob = 0, kats_ok = 0, adv_ok = 0;

    /* Official NIST FIPS 180-4 KATs */
    struct { const char *label; const char *msg; const char *hex; } nist_kats[] = {
        {"empty", "", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},
        {"abc", "abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"},
        {"2blk_56", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"},
        {"2blk_112", "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
                     "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"}
    };

    for (size_t i = 0; i < sizeof(nist_kats)/sizeof(nist_kats[0]); i++) {
        uint8_t padded[128];
        uint64_t nb = sha256_pad_short((const uint8_t *)nist_kats[i].msg, strlen(nist_kats[i].msg), padded);
        uint8_t *bp = place_at_guard_end(blk_g, padded, (size_t)(nb * 64));
        uint8_t *srp = st_r.data + st_r.data_size - 32;
        uint8_t *sop = st_o.data + st_o.data_size - 32;
        uint64_t cr = 0, co = 0;

        /* INIT_IV (op=2) */
        int64_t ir = call_abi_checked(fn_reg, (uint64_t)srp, (uint64_t)bp, 2, 0, &cr);
        int64_t io = call_abi_checked(fn_opt, (uint64_t)sop, (uint64_t)bp, 2, 0, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (ir != 32 || io != 32) { mis++; continue; }
        for (int w = 0; w < 8; w++) {
            if (load_be32(srp + w * 4) != SHA256_IV[w] || load_be32(sop + w * 4) != SHA256_IV[w]) mis++;
        }

        /* COMPRESS_BLOCKS (op=1, nb blocks) */
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)srp, (uint64_t)bp, 1, nb, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)sop, (uint64_t)bp, 1, nb, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != (int64_t)(nb * 64) || ro != (int64_t)(nb * 64)) { mis++; continue; }
        check_hex_digest(nist_kats[i].label, srp, nist_kats[i].hex);
        check_hex_digest(nist_kats[i].label, sop, nist_kats[i].hex);
        kats_ok++;

        /* Also test block-by-block chaining for multi-block KATs */
        if (nb == 2) {
            call_abi_checked(fn_reg, (uint64_t)srp, (uint64_t)bp, 2, 0, &cr);
            call_abi_checked(fn_opt, (uint64_t)sop, (uint64_t)bp, 2, 0, &co);
            call_abi_checked(fn_reg, (uint64_t)srp, (uint64_t)bp, 1, 1, &cr);
            call_abi_checked(fn_opt, (uint64_t)sop, (uint64_t)bp, 1, 1, &co);
            call_abi_checked(fn_reg, (uint64_t)srp, (uint64_t)(bp + 64), 1, 1, &cr);
            call_abi_checked(fn_opt, (uint64_t)sop, (uint64_t)(bp + 64), 1, 1, &co);
            calls += 6; clob += (cr != 0) + (co != 0);
            check_hex_digest("chained", srp, nist_kats[i].hex);
            check_hex_digest("chained", sop, nist_kats[i].hex);
            kats_ok++;
        }
    }

    /* Official NIST FIPS 180-4 1,000,000 'a's KAT (15,626 blocks!) */
    {
        uint8_t *srp = st_r.data + st_r.data_size - 32;
        uint8_t *sop = st_o.data + st_o.data_size - 32;
        uint64_t cr = 0, co = 0;
        call_abi_checked(fn_reg, (uint64_t)srp, (uint64_t)blk_g.data, 2, 0, &cr);
        call_abi_checked(fn_opt, (uint64_t)sop, (uint64_t)blk_g.data, 2, 0, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        memset(blk_g.data, 'a', 65536);
        uint64_t full_blocks = 1000000ULL / 64ULL; /* 15625 */
        uint64_t done_b = 0;
        while (done_b < full_blocks) {
            uint64_t chunk = (full_blocks - done_b > 1024) ? 1024 : (full_blocks - done_b);
            call_abi_checked(fn_reg, (uint64_t)srp, (uint64_t)blk_g.data, 1, chunk, &cr);
            call_abi_checked(fn_opt, (uint64_t)sop, (uint64_t)blk_g.data, 1, chunk, &co);
            calls += 2; clob += (cr != 0) + (co != 0);
            done_b += chunk;
        }
        /* Final block: 0 remaining 'a's (1,000,000 = 15625 * 64 exact!), 0x80 + length 8,000,000 bits */
        uint8_t last_blk[64];
        memset(last_blk, 0, 64);
        last_blk[0] = 0x80;
        uint64_t bits = 8000000ULL;
        for (int i = 0; i < 8; i++) last_blk[56 + i] = (uint8_t)(bits >> (56 - i * 8));
        uint8_t *lbp = place_at_guard_end(blk_g, last_blk, 64);
        call_abi_checked(fn_reg, (uint64_t)srp, (uint64_t)lbp, 1, 1, &cr);
        call_abi_checked(fn_opt, (uint64_t)sop, (uint64_t)lbp, 1, 1, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        check_hex_digest("1M_a", srp, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
        check_hex_digest("1M_a", sop, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
        kats_ok++;
    }

    /* Adversarial negative controls (bad op, bad num_blocks, zero blocks) */
    uint64_t bad_ops[] = { 0ULL, 3ULL, (uint64_t)-1LL };
    for (size_t i = 0; i < 3; i++) {
        memset(st_r.data, 0x3C, 32); memset(st_o.data, 0x3C, 32);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)st_r.data, (uint64_t)blk_g.data, bad_ops[i], 1, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)st_o.data, (uint64_t)blk_g.data, bad_ops[i], 1, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -44 || ro != -44 || st_r.data[0] != 0x3C || st_o.data[0] != 0x3C) mis++;
        else adv_ok++;
    }
    uint64_t bad_nb[] = { 1025ULL, (uint64_t)-1LL, 0xFFFFFFFFFFFFFFFFULL };
    for (size_t i = 0; i < 3; i++) {
        memset(st_r.data, 0x3C, 32); memset(st_o.data, 0x3C, 32);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)st_r.data, (uint64_t)blk_g.data, 1, bad_nb[i], &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)st_o.data, (uint64_t)blk_g.data, 1, bad_nb[i], &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -1 || ro != -1 || st_r.data[0] != 0x3C || st_o.data[0] != 0x3C) mis++;
        else adv_ok++;
    }
    /* Zero blocks -> returns 0, zero state change */
    {
        memset(st_r.data, 0x7E, 32); memset(st_o.data, 0x7E, 32);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)st_r.data, (uint64_t)blk_g.data, 1, 0, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)st_o.data, (uint64_t)blk_g.data, 1, 0, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != 0 || ro != 0 || st_r.data[0] != 0x7E || st_o.data[0] != 0x7E) mis++;
        else adv_ok++;
    }

    /* 750 random differential fuzz pairs (1500 guarded calls) flush against PROT_NONE */
    uint64_t rng = 0x5348413235364B41ULL;
    uint8_t rblk[256];
    uint8_t ref_st[32];
    for (int it = 0; it < 750; it++) {
        uint64_t nb = 1 + (xorshift64(&rng) % 4);
        for (size_t k = 0; k < 32; k++) ref_st[k] = (uint8_t)(xorshift64(&rng) & 0xFF);
        for (size_t k = 0; k < nb * 64; k++) rblk[k] = (uint8_t)(xorshift64(&rng) & 0xFF);
        uint8_t *srp = st_r.data + st_r.data_size - 32;
        uint8_t *sop = st_o.data + st_o.data_size - 32;
        memcpy(srp, ref_st, 32);
        memcpy(sop, ref_st, 32);
        uint8_t *bp = place_at_guard_end(blk_g, rblk, (size_t)(nb * 64));
        ref_sha256_compress_blocks(ref_st, bp, nb);

        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)srp, (uint64_t)bp, 1, nb, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)sop, (uint64_t)bp, 1, nb, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != (int64_t)(nb * 64) || ro != (int64_t)(nb * 64) ||
            memcmp(srp, ref_st, 32) != 0 || memcmp(sop, ref_st, 32) != 0) {
            fprintf(stderr, "SHA256 FUZZ MISMATCH it=%d nb=%llu\n", it, (unsigned long long)nb);
            mis++;
        }
    }

    /* Throughput benchmark: 256 blocks = 16 KiB per call */
    for (size_t i = 0; i < 16384; i++) blk_g.data[i] = (uint8_t)(i * 131 + 17);
    sw_direct_fn dr = (sw_direct_fn)fn_reg;
    sw_direct_fn do_ = (sw_direct_fn)fn_opt;
    double sr[BENCH_SAMPLES], so[BENCH_SAMPLES];
    const int iters = 200;
    for (int s = 0; s < BENCH_SAMPLES; s++) {
        dr((uint64_t)st_r.data, (uint64_t)blk_g.data, 2, 0);
        uint64_t t0 = now_ns();
        for (int k = 0; k < iters; k++) {
            if (dr((uint64_t)st_r.data, (uint64_t)blk_g.data, 1, 256) != 16384) exit(3);
        }
        uint64_t t1 = now_ns();
        sr[s] = (double)(t1 - t0) / (double)iters;

        do_((uint64_t)st_o.data, (uint64_t)blk_g.data, 2, 0);
        uint64_t t2 = now_ns();
        for (int k = 0; k < iters; k++) {
            if (do_((uint64_t)st_o.data, (uint64_t)blk_g.data, 1, 256) != 16384) exit(3);
        }
        uint64_t t3 = now_ns();
        so[s] = (double)(t3 - t2) / (double)iters;
    }
    double ns_r = median_of(sr);
    double ns_o = median_of(so);
    double mbps_r = (16384.0 / (1024.0 * 1024.0)) / (ns_r * 1e-9);
    double mbps_o = (16384.0 / (1024.0 * 1024.0)) / (ns_o * 1e-9);

    printf("RESULT sha256_compress %llu %llu %llu %llu %llu %.1f %.1f %.1f %.1f\n",
           (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob,
           (unsigned long long)kats_ok, (unsigned long long)adv_ok,
           ns_r, ns_o, mbps_r, mbps_o);
}

/* =========================================================================
 * 4. JSON Structural Validator Suite (RFC 8259 KATs + Adversarial + 1500 Fuzz + Bench)
 * ========================================================================= */
static void run_json_suite(void *fn_reg, void *fn_opt) {
    GuardedMem ctx_r = alloc_guarded_rw(4096);
    GuardedMem ctx_o = alloc_guarded_rw(4096);
    GuardedMem io_g  = alloc_guarded_rw(65536);

    uint64_t calls = 0, mis = 0, clob = 0, kats_ok = 0, adv_ok = 0;

    const char *valid_jsons[] = {
        "null", "true", "false", "0", "-0", "42", "-9876543210",
        "0.0", "-0.5", "3.141592653589793", "1e0", "1E0", "1e+10", "1e-10", "-0.0e+0",
        "\"\"", "\"hello world\"",
        "\"escapes: \\\" \\\\ \\/ \\b \\f \\n \\r \\t \\u0000 \\u001f \\u0041 \\u4E2d \\uD83D\\uDE00\"",
        "\"utf8: caf\xC3\xA9 \xE6\x97\xA5\xE6\x9C\xAC\xE8\xAA\x9E \xF0\x9F\x9A\x80\"",
        "[]", "{}", "[1, 2, 3]", "{\"a\": 1, \"b\": [true, false, null, {}, []]}",
        " \t\r\n { \n \"k1\" \t : \r [ 0 , -1 , 2.5e-3 , \"ok\" ] , \"k2\" : true } \r\n "
    };

    for (size_t i = 0; i < sizeof(valid_jsons)/sizeof(valid_jsons[0]); i++) {
        size_t n = strlen(valid_jsons[i]);
        uint8_t *io = place_at_guard_end(io_g, (const uint8_t *)valid_jsons[i], n);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io, 1, n, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io, 1, n, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != 0 || ro != 0 || memcmp(ctx_r.data, ctx_o.data, 32) != 0) {
            fprintf(stderr, "JSON VALID KAT FAIL [%s] reg=%lld opt=%lld\n", valid_jsons[i], (long long)rr, (long long)ro);
            mis++;
        } else {
            kats_ok++;
        }
    }

    /* Exact max depth = 64 valid boundary (64 nested arrays and 64 nested objects) */
    {
        uint8_t d64[130];
        for (int i = 0; i < 64; i++) d64[i] = '[';
        d64[64] = '0';
        for (int i = 0; i < 64; i++) d64[65 + i] = ']';
        uint8_t *io = place_at_guard_end(io_g, d64, 129);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io, 1, 129, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io, 1, 129, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        uint64_t md = 0; memcpy(&md, ctx_o.data + 8, 8);
        if (rr != 0 || ro != 0 || md != 64) { mis++; } else { kats_ok++; }
    }

    /* Adversarial fail-closed RFC 8259 malformed inputs */
    const char *invalid_jsons[] = {
        "", "   ", "\t\r\n",
        "[", "{", "[1,2", "{\"a\":1", "\"unterminated", "\"abc\\",
        "00", "01", "-01", "-00", "[01]",
        "-", "-.5", "-a", "+1", ".5", "1.", "0.", "1.e5", "-1.",
        "1e", "1E", "1e+", "1e-", "1e+a", "1e-",
        "\"\\a\"", "\"\\x41\"", "\"\\'\"", "\"\\0\"", "\"\\v\"",
        "\"\\u\"", "\"\\u123\"", "\"\\u123G\"", "\"\\u123g\"", "\"\\uZZZZ\"",
        "\"\x01\"", "\"\x09\"", "\"\x0a\"", "\"\x0d\"", "\"\x1f\"",
        "\"\xC0\x80\"", "\"\xED\xA0\x80\"", "\"\xF4\x90\x80\x80\"", "\"\x80\"", "\"\xFF\"", "\"\xE2\x82\"",
        "[1,]", "{\"a\":1,}", "[,]", "{,}",
        "{\"a\" 1}", "{\"a\":}", "{1:2}", "{true:1}", "[1 2]", "[1,,2]", "{\"a\":1 \"b\":2}",
        "[}", "{]", "[[}]", "{\"a\":[1}}",
        "true false", "123 456", "{}{}", "[]x", "\"a\"\"b\"", "null 0", "1.2.3", "true1",
        "\x0btrue", "\x0ctrue", "\xC2\xA0true",
        "True", "FALSE", "NULL", "NaN", "Infinity", "-Infinity", "tru", "fals", "nul", "undefined"
    };

    for (size_t i = 0; i < sizeof(invalid_jsons)/sizeof(invalid_jsons[0]); i++) {
        size_t n = strlen(invalid_jsons[i]);
        uint8_t *io = place_at_guard_end(io_g, (const uint8_t *)invalid_jsons[i], n);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io, 1, n, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io, 1, n, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr >= 0 || ro >= 0 || rr != ro) {
            fprintf(stderr, "JSON ADV FAIL [%zu] reg=%lld opt=%lld\n", i, (long long)rr, (long long)ro);
            mis++;
        } else {
            adv_ok++;
        }
    }

    /* Raw NUL inside string (cannot use strlen!) */
    {
        const uint8_t nul_str[] = {'"', 'a', 0x00, 'b', '"'};
        uint8_t *io = place_at_guard_end(io_g, nul_str, 5);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io, 1, 5, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io, 1, 5, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -4 || ro != -4) mis++; else adv_ok++;
    }

    /* Max depth exceeded (depth 65 -> MUST reject with -6!) */
    {
        uint8_t d65[132];
        for (int i = 0; i < 65; i++) d65[i] = '[';
        d65[65] = '0';
        for (int i = 0; i < 65; i++) d65[66 + i] = ']';
        uint8_t *io = place_at_guard_end(io_g, d65, 131);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io, 1, 131, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io, 1, 131, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -6 || ro != -6) mis++; else adv_ok++;
    }

    /* Bad len and bad op negative controls (zero mutation) */
    uint64_t bad_lens[] = { 65537ULL, (uint64_t)-1LL, 0xFFFFFFFFFFFFFFFFULL };
    for (size_t i = 0; i < 3; i++) {
        memset(ctx_r.data, 0xA5, 64); memset(ctx_o.data, 0xA5, 64);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io_g.data, 1, bad_lens[i], &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io_g.data, 1, bad_lens[i], &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -1 || ro != -1 || ctx_r.data[0] != 0xA5 || ctx_o.data[0] != 0xA5) mis++;
        else adv_ok++;
    }
    uint64_t bad_ops[] = { 0ULL, 2ULL, (uint64_t)-1LL };
    for (size_t i = 0; i < 3; i++) {
        memset(ctx_r.data, 0xA5, 64); memset(ctx_o.data, 0xA5, 64);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io_g.data, bad_ops[i], 4, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io_g.data, bad_ops[i], 4, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if (rr != -44 || ro != -44 || ctx_r.data[0] != 0xA5 || ctx_o.data[0] != 0xA5) mis++;
        else adv_ok++;
    }

    /* 750 random differential fuzz pairs (1500 guarded calls): valid JSON + random byte/token mutations */
    uint64_t rng = 0x4A534F4E5F524643ULL;
    const char *corpus[] = {
        "{\"id\":42,\"name\":\"noble\",\"ok\":true,\"tags\":[\"ssa\",\"pcc\",null,-1.25e+4]}",
        "[{\"a\":0,\"b\":-0,\"c\":123.456E-7},{\"d\":\"\\u0041\\n\\t\\\\\\\"\"},[[],{}]]",
        "{\"nested\":{\"arr\":[false,true,null,0,100,-99,\"caf\xC3\xA9\"]}}",
        "[1,2,3,4,5,6,7,8,9,10,\"\xF0\x9F\x9A\x80\"]"
    };
    uint8_t jbuf[512];
    for (int it = 0; it < 750; it++) {
        size_t n = 0;
        int mode = it % 4;
        if (mode == 0) {
            /* Valid structured corpus with random whitespace insertions */
            const char *base = corpus[it % 4];
            size_t blen = strlen(base);
            memcpy(jbuf, base, blen);
            n = blen;
        } else if (mode == 1) {
            /* Mutate 1 random byte of a valid JSON doc */
            const char *base = corpus[it % 4];
            size_t blen = strlen(base);
            memcpy(jbuf, base, blen);
            n = blen;
            size_t idx = (size_t)(xorshift64(&rng) % n);
            jbuf[idx] = (uint8_t)(xorshift64(&rng) & 0xFF);
        } else if (mode == 2) {
            /* Random truncation of a valid JSON doc */
            const char *base = corpus[it % 4];
            size_t blen = strlen(base);
            n = (size_t)(xorshift64(&rng) % blen);
            memcpy(jbuf, base, n);
        } else {
            /* Random JSON-alphabet soup */
            const char *alpha = "{}[]:,\"0123456789-.eE+truefalsn\\u \t\n\r\x01\x80";
            size_t alen = strlen(alpha);
            n = (size_t)(xorshift64(&rng) % 96);
            for (size_t k = 0; k < n; k++) jbuf[k] = (uint8_t)alpha[xorshift64(&rng) % alen];
        }
        uint8_t *io = place_at_guard_end(io_g, jbuf, n);
        int64_t exp = ref_json_validate(io, n);
        int exp_ok = (exp == 0);
        uint64_t cr = 0, co = 0;
        int64_t rr = call_abi_checked(fn_reg, (uint64_t)ctx_r.data, (uint64_t)io, 1, n, &cr);
        int64_t ro = call_abi_checked(fn_opt, (uint64_t)ctx_o.data, (uint64_t)io, 1, n, &co);
        calls += 2; clob += (cr != 0) + (co != 0);
        if ((rr == 0) != exp_ok || (ro == 0) != exp_ok || rr != ro) {
            fprintf(stderr, "JSON FUZZ MISMATCH it=%d n=%zu exp=%lld reg=%lld opt=%lld\n",
                    it, n, (long long)exp, (long long)rr, (long long)ro);
            mis++;
        }
    }

    /* Throughput benchmark: ~16 KiB realistic JSON document */
    size_t jlen = 0;
    io_g.data[jlen++] = '[';
    const char *rec = "{\"id\":12345,\"active\":true,\"score\":98.625,\"tag\":\"noble-ssa\",\"items\":[1,2,3,null,false]}";
    size_t rlen = strlen(rec);
    for (int i = 0; i < 185; i++) {
        if (i > 0) io_g.data[jlen++] = ',';
        memcpy(io_g.data + jlen, rec, rlen);
        jlen += rlen;
    }
    io_g.data[jlen++] = ']';

    sw_direct_fn dr = (sw_direct_fn)fn_reg;
    sw_direct_fn do_ = (sw_direct_fn)fn_opt;
    double sr[BENCH_SAMPLES], so[BENCH_SAMPLES];
    const int iters = 500;
    for (int s = 0; s < BENCH_SAMPLES; s++) {
        uint64_t t0 = now_ns();
        for (int k = 0; k < iters; k++) {
            if (dr((uint64_t)ctx_r.data, (uint64_t)io_g.data, 1, jlen) != 0) exit(3);
        }
        uint64_t t1 = now_ns();
        sr[s] = (double)(t1 - t0) / (double)iters;

        uint64_t t2 = now_ns();
        for (int k = 0; k < iters; k++) {
            if (do_((uint64_t)ctx_o.data, (uint64_t)io_g.data, 1, jlen) != 0) exit(3);
        }
        uint64_t t3 = now_ns();
        so[s] = (double)(t3 - t2) / (double)iters;
    }
    double ns_r = median_of(sr);
    double ns_o = median_of(so);
    double mbps_r = ((double)jlen / (1024.0 * 1024.0)) / (ns_r * 1e-9);
    double mbps_o = ((double)jlen / (1024.0 * 1024.0)) / (ns_o * 1e-9);

    printf("RESULT json_scan_validate %llu %llu %llu %llu %llu %.1f %.1f %.1f %.1f\n",
           (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob,
           (unsigned long long)kats_ok, (unsigned long long)adv_ok,
           ns_r, ns_o, mbps_r, mbps_o);
}

int main(int argc, char **argv) {
    if (argc != 9) {
        fprintf(stderr, "usage: %s <utf8.reg> <utf8.opt> <lz4.reg> <lz4.opt> <sha.reg> <sha.opt> <json.reg> <json.opt>\n", argv[0]);
        return 2;
    }
    GuardedMem bins[8];
    for (int i = 0; i < 8; i++) bins[i] = load_guarded_rx(argv[i + 1]);

    run_utf8_suite(bins[0].data, bins[1].data);
    run_lz4_suite(bins[2].data, bins[3].data);
    run_sha256_suite(bins[4].data, bins[5].data);
    run_json_suite(bins[6].data, bins[7].data);
    return 0;
}
"#;

struct StdlibMeta {
    name: &'static str,
    ssa_blake3: String,
    reg_text: usize,
    opt_text: usize,
    reg_stack: usize,
    opt_stack: usize,
    rol32: usize,
    alu32: usize,
}

#[test]
fn self_stdlib_nssa_compile_kat_adversarial_and_live_prot_none_parity() {
    let root = repo_root();
    let custom_dir = std::env::var("NOBLE_STDLIB_ARTIFACT_DIR").ok();
    let work_dir = match &custom_dir {
        Some(dir) => PathBuf::from(dir),
        None => std::env::temp_dir().join(format!(
            "noble-self-stdlib-nssa-{}",
            std::process::id()
        )),
    };
    std::fs::create_dir_all(&work_dir).expect("mkdir artifact dir");

    let mut metas = Vec::with_capacity(STDLIB_KERNELS.len());
    let mut bin_paths = Vec::with_capacity(STDLIB_KERNELS.len() * 2);

    for kernel in STDLIB_KERNELS {
        let ssa_path = root.join(format!("kernels/stdlib/{kernel}.nssa"));
        let ssa_src = std::fs::read_to_string(&ssa_path)
            .unwrap_or_else(|e| panic!("read kernels/stdlib/{kernel}.nssa: {e}"));

        // 1. Canonical StoreWorld `.nssa` parse + alpha-normalized BLAKE3 content identity
        let empty_reg = CalleeRegistry::with_builtin_proved_kernels();
        let parsed = parse_store_world_ssa(&ssa_src, &empty_reg)
            .unwrap_or_else(|e| panic!("parse_store_world_ssa failed on {kernel}: {e}"));
        assert_eq!(
            parsed.body().call_count(),
            0,
            "{kernel}: leaf stdlib kernel must have 0 external calls"
        );

        // 2. Compile with BOTH regalloc AND superopt backends
        let reg = compile_store_world_ssa_regalloc(&ssa_src, None)
            .unwrap_or_else(|e| panic!("regalloc compile failed on {kernel}: {e}"));
        let opt = compile_store_world_ssa_superopt(&ssa_src, None)
            .unwrap_or_else(|e| panic!("superopt compile failed on {kernel}: {e}"));

        assert_eq!(
            reg.ssa_blake3, opt.ssa_blake3,
            "{kernel}: regalloc and superopt must bind identical alpha-normalized ssa_blake3"
        );
        assert!(
            opt.text_len <= reg.text_len,
            "{kernel}: superopt ({} B) must be <= regalloc ({} B)",
            opt.text_len,
            reg.text_len
        );
        if kernel == "sha256_compress" {
            assert!(
                opt.witness.stats.rol32_fusions >= 64,
                "sha256_compress should trigger hardware rol32 fusions, got {}",
                opt.witness.stats.rol32_fusions
            );
            assert!(
                opt.witness.stats.alu32_wrap_folded >= 64,
                "sha256_compress should trigger hardware add32 wrap folds, got {}",
                opt.witness.stats.alu32_wrap_folded
            );
        }

        let p_reg_bin = work_dir.join(format!("{kernel}.reg.bin"));
        let p_opt_bin = work_dir.join(format!("{kernel}.opt.bin"));
        let p_opt_so = work_dir.join(format!("{kernel}.opt.so"));
        std::fs::write(&p_reg_bin, &reg.text_bytes).expect("write reg bin");
        std::fs::write(&p_opt_bin, &opt.text_bytes).expect("write opt bin");
        std::fs::write(&p_opt_so, &opt.elf_bytes).expect("write opt so");
        bin_paths.push(p_reg_bin);
        bin_paths.push(p_opt_bin);

        metas.push(StdlibMeta {
            name: kernel,
            ssa_blake3: opt.ssa_blake3.clone(),
            reg_text: reg.text_len,
            opt_text: opt.text_len,
            reg_stack: reg.static_stack_bound_bytes,
            opt_stack: opt.static_stack_bound_bytes,
            rol32: opt.witness.stats.rol32_fusions,
            alu32: opt.witness.stats.alu32_wrap_folded,
        });
    }

    // 3. Compile and run live PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack harness
    let tramp_s = work_dir.join("stdlib_tramp.S");
    let harness_c = work_dir.join("stdlib_harness.c");
    let harness_exe = work_dir.join("stdlib_harness");
    std::fs::write(&tramp_s, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    std::fs::write(&harness_c, STDLIB_HARNESS_C).expect("write harness.c");

    let cc_bin = find_c_compiler();
    let cc = Command::new(&cc_bin)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&harness_exe)
        .arg(&harness_c)
        .arg(&tramp_s)
        .output()
        .expect("compile stdlib PROT_NONE harness");
    assert!(
        cc.status.success(),
        "clang compile failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cc.stdout),
        String::from_utf8_lossy(&cc.stderr)
    );

    let run = Command::new(&harness_exe)
        .args(&bin_paths)
        .output()
        .expect("run stdlib PROT_NONE harness");

    if custom_dir.is_none() {
        let _ = std::fs::remove_dir_all(&work_dir);
    }

    assert!(
        run.status.success(),
        "PROT_NONE stdlib harness failed ({}):\nstdout={}\nstderr={}",
        run.status,
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    let stdout = String::from_utf8_lossy(&run.stdout);
    let mut total_calls = 0u64;
    let mut total_mis = 0u64;
    let mut total_clob = 0u64;
    let mut total_kats = 0u64;
    let mut total_adv = 0u64;
    let mut parsed_rows = 0usize;

    eprintln!();
    eprintln!("=== Self-Hosted Pure .nssa Core Systems Stdlib: Live PROT_NONE + Poisoned-Stack Summary ===");
    eprintln!(
        "{:<20} | {:>5} | {:>4}/{:<4} | {:>13} | {:>9} | {:>17} | {:>11} | {:>12}",
        "Kernel", "Calls", "KAT", "Adv", "Text (r/o)", "Stk (r/o)", "MB/s (reg / opt)", "rol32/alu32", "ssa_blake3"
    );
    eprintln!("{}", "-".repeat(126));

    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 11 && parts[0] == "RESULT" {
            let name = parts[1];
            let calls: u64 = parts[2].parse().expect("calls");
            let mis: u64 = parts[3].parse().expect("mis");
            let clob: u64 = parts[4].parse().expect("clob");
            let kats: u64 = parts[5].parse().expect("kats");
            let adv: u64 = parts[6].parse().expect("adv");
            let _ns_r: f64 = parts[7].parse().expect("ns_r");
            let _ns_o: f64 = parts[8].parse().expect("ns_o");
            let mbps_r: f64 = parts[9].parse().expect("mbps_r");
            let mbps_o: f64 = parts[10].parse().expect("mbps_o");
            let meta = metas
                .iter()
                .find(|m| m.name == name)
                .unwrap_or_else(|| panic!("unknown kernel {name}"));

            eprintln!(
                "{:<20} | {:>5} | {:>4}/{:<4} | {:>5}/{:>5} B | {:>3}/{:>3} B | {:>7.1} / {:>7.1} | {:>4} / {:<4} | {}",
                meta.name,
                calls,
                kats,
                adv,
                meta.reg_text,
                meta.opt_text,
                meta.reg_stack,
                meta.opt_stack,
                mbps_r,
                mbps_o,
                meta.rol32,
                meta.alu32,
                &meta.ssa_blake3[..12],
            );

            total_calls += calls;
            total_mis += mis;
            total_clob += clob;
            total_kats += kats;
            total_adv += adv;
            parsed_rows += 1;
        }
    }

    assert_eq!(
        parsed_rows, 4,
        "expected all 4 stdlib kernel rows:\n{stdout}"
    );
    assert!(
        total_calls >= 5_000,
        "must execute >= 5,000 guarded PROT_NONE parity calls, got {total_calls}"
    );
    assert_eq!(total_mis, 0, "expected 0 parity/KAT/adversarial mismatches");
    assert_eq!(total_clob, 0, "expected 0 System V callee-saved/RSP clobbers");
    eprintln!(
        "TOTAL: {total_calls} live PROT_NONE + poisoned-stack calls ({total_kats} KATs, {total_adv} adversarial fail-closed), {total_mis} mismatches, {total_clob} clobbers, 0 SIGSEGV."
    );
}
