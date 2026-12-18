#![forbid(unsafe_code)]
//! General-Purpose Scalar Superoptimizer & `shared_ra` Regression + Live Zen 5
//! `PROT_NONE` Guarded Silicon Parity & Benchmark Suite (`Track 5`).
//!
//! Covers all 4 general-purpose `.nssa` benchmark kernels:
//! 1. `kernels/crypto/blake3_compress.nssa` (heavy register pressure, 32-bit add/rot32, copy chains)
//! 2. `kernels/crypto/adler32_swar.nssa` (64-bit loop-invariant constants, SWAR mul/shift/add)
//! 3. `kernels/search/levenshtein.nssa` (Myers bit-parallel loops, multi-word state, break_if)
//! 4. `kernels/search/literal_find.nssa` (SWAR 64-bit constants in loop, break_if, nested loops)
//!
//! Verifies:
//! - `>= 5,000` (6,000 total) live Zen 5 `PROT_NONE` guard-page + 4 KiB `0xA5A5A5A5DEADBEEF`
//!   poisoned-stack + 6-register callee-saved/RSP canary differential parity calls comparing
//!   `compile_store_world_superopt` against `compile_store_world_regalloc` (`0` mismatches,
//!   `0` SIGSEGV, `0` callee-saved clobbers).
//! - Deterministic `decode_stream_superopt` + `encode_typed_stream` bidirectional LAP roundtrip
//!   for all 4 kernels (100% compatible with `X86_64RegAllocSuperoptSem.lean`).
//! - `shared_ra` pipeline (`compile_mir_superoptimized_with_kit` + `X86_64BackendKit`) parity,
//!   roundtrip, and general scalar optimizations.
//! - Live Zen 5 `taskset -c 2` median execution timing & `.text` byte size measurements.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

use noble_isa_lap::x86_typed::{decode_stream_superopt, encode_typed_stream};
use noble_lower::shared_ra::kits::X86_64BackendKit;
use noble_lower::shared_ra::mir::{eval_mir_func, MirEvalOutcome, MirFunc};
use noble_lower::shared_ra::regalloc::RegAllocPolicy;
use noble_lower::shared_ra::superopt::{superoptimize_mir, verify_superopt_witness_integrity};
use noble_lower::shared_ra::{
    compile_mir_superoptimized_with_kit, compile_mir_with_kit, compile_store_world_with_shared_ra,
};
use noble_lower::store_world_regalloc::compile_store_world_regalloc;
use noble_lower::store_world_superopt::{
    compile_store_world_superopt, find_clang_binary, SUPEROPT_WITNESS_SCHEMA,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

const BENCH_KERNELS: [(&str, &str); 4] = [
    ("blake3_compress", "kernels/crypto/blake3_compress.nssa"),
    ("adler32_swar", "kernels/crypto/adler32_swar.nssa"),
    ("levenshtein", "kernels/search/levenshtein.nssa"),
    ("literal_find", "kernels/search/literal_find.nssa"),
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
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

const GENERAL_BENCH_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

extern uint64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef uint64_t (*sw_direct_fn)(uint64_t, uint64_t, uint64_t, uint64_t);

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

static void fill_rand(uint8_t *p, size_t n, uint64_t *rng) {
    for (size_t i = 0; i < n; i++) {
        p[i] = (uint8_t)(xorshift64(rng) & 0xFFU);
    }
}

static void write_u64_le(uint8_t *buf, size_t off, uint64_t v) { memcpy(buf + off, &v, 8); }
static void write_u32_le(uint8_t *buf, size_t off, uint32_t v) { memcpy(buf + off, &v, 4); }

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

#define BENCH_SAMPLES 15

static double median_of(double samples[BENCH_SAMPLES]) {
    qsort(samples, BENCH_SAMPLES, sizeof(double), cmp_double);
    return samples[BENCH_SAMPLES / 2];
}

static double bench_direct_median(
    sw_direct_fn fn,
    const uint8_t *init_a,
    size_t len_a,
    const uint8_t *init_b,
    size_t len_b,
    uint64_t a2,
    uint64_t a3,
    uint64_t reps,
    volatile uint64_t *sink
) {
    GuardedMem ba = alloc_guarded_rw(((len_a + 4095) / 4096) * 4096);
    GuardedMem bb = alloc_guarded_rw(((len_b + 4095) / 4096) * 4096);
    memcpy(ba.data, init_a, len_a);
    memcpy(bb.data, init_b, len_b);

    for (uint64_t w = 0; w < 64; w++) {
        *sink ^= fn((uint64_t)(uintptr_t)ba.data, (uint64_t)(uintptr_t)bb.data, a2, a3);
    }

    double samples[BENCH_SAMPLES];
    for (int s = 0; s < BENCH_SAMPLES; s++) {
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            *sink ^= fn((uint64_t)(uintptr_t)ba.data, (uint64_t)(uintptr_t)bb.data, a2, a3);
        }
        uint64_t t1 = now_ns();
        samples[s] = (double)(t1 - t0) / (double)reps;
    }
    return median_of(samples);
}

int main(int argc, char **argv) {
    /* argv[1..=8] = 4 kernels * 2 variants (regalloc, superopt) */
    if (argc != 9) {
        fprintf(stderr, "expected 8 binary paths, got %d\n", argc - 1);
        return 2;
    }

    GuardedMem bins[4][2];
    for (int k = 0; k < 4; k++) {
        for (int v = 0; v < 2; v++) {
            bins[k][v] = load_guarded_rx(argv[1 + k * 2 + v]);
        }
    }

    uint64_t rng = 0x5CA1A250E3077105ULL;
    volatile uint64_t sink = 0;

    /* 0. blake3_compress (1500 guarded calls) */
    {
        GuardedMem c_m[2], io_m[2];
        for (int v = 0; v < 2; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 1500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 128) : 0;
            size_t io_off = (i & 2) ? (4096 - 128) : 0;
            uint8_t *c0 = c_m[0].data + c_off;
            uint8_t *io0 = io_m[0].data + io_off;
            fill_rand(c0, 128, &rng);
            fill_rand(io0, 128, &rng);
            write_u32_le(c0, 40, (uint32_t)(i % 65));
            memcpy(c_m[1].data + c_off, c0, 128);
            memcpy(io_m[1].data + io_off, io0, 128);
            uint64_t op = (i % 13 == 0) ? 9 : ((i & 1) ? 1 : 2);
            uint64_t r[2], cl[2];
            for (int v = 0; v < 2; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[0][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, 0, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 128) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[1].data + io_off, 128) != 0) {
                mis++;
            }
        }
        uint8_t bc[128], bio[128];
        fill_rand(bc, 128, &rng);
        fill_rand(bio, 128, &rng);
        double m0 = bench_direct_median((sw_direct_fn)bins[0][0].data, bc, 128, bio, 128, 1, 0, 10000, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[0][1].data, bc, 128, bio, 128, 1, 0, 10000, &sink);
        printf("RESULT blake3_compress %llu %llu %llu %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1);
    }

    /* 1. adler32_swar (1500 guarded calls) */
    {
        GuardedMem c_m[2], io_m[2];
        for (int v = 0; v < 2; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(8192);
        }
        uint64_t calls = 1500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            uint64_t len;
            if (i % 50 == 0) {
                len = 1073741825ULL; /* > limit -> -1 */
            } else if (i % 7 == 0) {
                len = 4096 + (i % 128);
            } else if (i % 5 == 0) {
                len = i % 64;
            } else {
                len = (i * 97) % 4129;
            }
            size_t buf_len = (len <= 8192) ? (size_t)len : 64;
            size_t io_off = ((i & 1) && buf_len <= 8192) ? (8192 - buf_len) : 0;
            uint8_t *io0 = io_m[0].data + io_off;
            fill_rand(io0, buf_len, &rng);
            memcpy(io_m[1].data + io_off, io0, buf_len);
            uint64_t init_adler = (i % 3 == 0) ? 1 : (xorshift64(&rng) & 0xFFFFFFFFULL);
            uint64_t r[2], cl[2];
            for (int v = 0; v < 2; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[1][v].data,
                    (uint64_t)(uintptr_t)c_m[v].data,
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    init_adler, len, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1]) mis++;
        }
        uint8_t bc[64];
        uint8_t bio[4096];
        memset(bc, 0, sizeof(bc));
        fill_rand(bio, sizeof(bio), &rng);
        double m0 = bench_direct_median((sw_direct_fn)bins[1][0].data, bc, 64, bio, 4096, 1, 4096, 5000, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[1][1].data, bc, 64, bio, 4096, 1, 4096, 5000, &sink);
        printf("RESULT adler32_swar %llu %llu %llu %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1);
    }

    /* 2. levenshtein (1500 guarded calls covering m=0, m=1, 2..64, 65..128, 129..200, invalid) */
    {
        GuardedMem c_m[2], io_m[2];
        for (int v = 0; v < 2; v++) {
            c_m[v] = alloc_guarded_rw(16384);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 1500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            uint64_t m, n;
            switch (i % 8) {
                case 0: m = 0; n = i % 64; break;
                case 1: m = 1; n = 1 + (i % 64); break;
                case 2: m = 2 + (i % 30); n = m + (i % 16); break;      /* n < 48 */
                case 3: m = 2 + (i % 63); n = 48 + (i % 96); break;     /* single-word W=1 */
                case 4: m = 65 + (i % 64); n = m + (i % 80); break;     /* W=2 peeled */
                case 5: m = 129 + (i % 64); n = m + (i % 80); break;    /* W=3 generic */
                case 6: m = 20; n = 10; break;                          /* invalid m > n */
                default: m = 64; n = 128; break;
            }
            uint64_t x_off = 0;
            uint64_t y_off = 256;
            uint8_t *c0 = c_m[0].data;
            uint8_t *io0 = io_m[0].data;
            fill_rand(c0, 16384, &rng);
            write_u64_le(c0, 0, x_off);
            write_u64_le(c0, 8, y_off);
            for (size_t k = 0; k < 1024; k++) {
                io0[k] = (uint8_t)('a' + (xorshift64(&rng) % 8));
            }
            memcpy(c_m[1].data, c0, 16384);
            memcpy(io_m[1].data, io0, 1024);
            uint64_t r[2], cl[2];
            for (int v = 0; v < 2; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[2][v].data,
                    (uint64_t)(uintptr_t)c_m[v].data,
                    (uint64_t)(uintptr_t)io_m[v].data,
                    m, n, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1]) mis++;
        }
        uint8_t bc[16384];
        uint8_t bio[1024];
        memset(bc, 0, sizeof(bc));
        write_u64_le(bc, 0, 0);
        write_u64_le(bc, 8, 128);
        for (size_t k = 0; k < sizeof(bio); k++) {
            bio[k] = (uint8_t)('a' + (xorshift64(&rng) % 16));
        }
        double m0 = bench_direct_median((sw_direct_fn)bins[2][0].data, bc, 16384, bio, 1024, 48, 256, 5000, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[2][1].data, bc, 16384, bio, 1024, 48, 256, 5000, &sink);
        printf("RESULT levenshtein %llu %llu %llu %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1);
    }

    /* 3. literal_find (1500 guarded calls) */
    {
        GuardedMem c_m[2], io_m[2];
        for (int v = 0; v < 2; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(8192);
        }
        uint64_t calls = 1500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 72) : 0;
            uint64_t nlen;
            switch (i % 7) {
                case 0: nlen = 1; break;
                case 1: nlen = 2; break;
                case 2: nlen = 8; break;
                case 3: nlen = 16; break;
                case 4: nlen = 64; break;
                case 5: nlen = 0; break; /* invalid */
                default: nlen = 3 + (i % 29); break;
            }
            uint64_t hlen = (i % 41 == 0) ? 65537ULL : ((i * 131) % 2049);
            size_t buf_len = (hlen <= 8192) ? (size_t)hlen : 64;
            size_t io_off = ((i & 2) && buf_len <= 8192) ? (8192 - buf_len) : 0;
            uint8_t *c0 = c_m[0].data + c_off;
            uint8_t *io0 = io_m[0].data + io_off;
            memset(c0, 0, 72);
            write_u64_le(c0, 0, nlen);
            for (size_t k = 0; k < 64; k++) c0[8 + k] = (uint8_t)('a' + (xorshift64(&rng) % 6));
            for (size_t k = 0; k < buf_len; k++) io0[k] = (uint8_t)('a' + (xorshift64(&rng) % 6));
            if (nlen >= 1 && nlen <= 64 && buf_len >= nlen && (i % 3 != 0)) {
                size_t pos = (i * 29) % (buf_len - (size_t)nlen + 1);
                memcpy(io0 + pos, c0 + 8, (size_t)nlen);
            }
            memcpy(c_m[1].data + c_off, c0, 72);
            memcpy(io_m[1].data + io_off, io0, buf_len);
            uint64_t op = (i % 23 == 0) ? 2 : 1;
            uint64_t r[2], cl[2];
            for (int v = 0; v < 2; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[3][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, hlen, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1]) mis++;
        }
        uint8_t bc[72];
        uint8_t bio[4096];
        memset(bc, 0, sizeof(bc));
        write_u64_le(bc, 0, 8);
        memcpy(bc + 8, "ZXYWQVRP", 8);
        memset(bio, 'a', sizeof(bio));
        for (size_t k = 0; k < sizeof(bio); k += 64) {
            bio[k] = 'Z'; /* occasional false-positive first byte */
        }
        memcpy(bio + 3900, "ZXYWQVRP", 8);
        double m0 = bench_direct_median((sw_direct_fn)bins[3][0].data, bc, 72, bio, 4096, 1, 4096, 10000, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[3][1].data, bc, 72, bio, 4096, 1, 4096, 10000, &sink);
        printf("RESULT literal_find %llu %llu %llu %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1);
    }

    (void)sink;
    return 0;
}
"#;

#[test]
fn general_scalar_superopt_live_zen5_6000_calls_parity_and_bench() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-superopt-general-reg-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");

    let mut bin_paths = Vec::with_capacity(8);
    let mut meta = Vec::new();

    for (name, rel_path) in BENCH_KERNELS {
        let src = std::fs::read_to_string(root.join(rel_path))
            .unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
        let prog = parse_store_world_ssa(&src, &reg)
            .unwrap_or_else(|e| panic!("parse {name}: {}", e.message));

        let ra = compile_store_world_regalloc(&prog)
            .unwrap_or_else(|e| panic!("regalloc {name}: {}", e.message));
        let opt = compile_store_world_superopt(&prog)
            .unwrap_or_else(|e| panic!("superopt {name}: {}", e.message));

        // Mandatory data-only witness contract
        assert_eq!(opt.witness.schema, SUPEROPT_WITNESS_SCHEMA);
        let witness_json = serde_json::to_string(&opt.witness).expect("serialize witness");
        assert!(!witness_json.contains("independent_kernel_verified"));
        assert!(!witness_json.contains("theorem "));

        // Mandatory bidirectional LAP roundtrip (X86_64RegAllocSuperoptSem.lean compatibility)
        let decoded = decode_stream_superopt(&opt.text_bytes)
            .unwrap_or_else(|e| panic!("decode_stream_superopt {name}: {e}"));
        let reencoded = encode_typed_stream(&decoded)
            .unwrap_or_else(|e| panic!("encode_typed_stream {name}: {e}"));
        assert_eq!(
            reencoded, opt.text_bytes,
            "superopt LAP roundtrip mismatch on {name}"
        );

        let p_ra = tmp_dir.join(format!("{name}_ra.bin"));
        let p_opt = tmp_dir.join(format!("{name}_opt.bin"));
        std::fs::write(&p_ra, &ra.text_bytes).expect("write ra bin");
        std::fs::write(&p_opt, &opt.text_bytes).expect("write opt bin");
        bin_paths.push(p_ra);
        bin_paths.push(p_opt);

        meta.push((
            name,
            ra.text_len,
            opt.text_len,
            ra.frame_bytes,
            opt.frame_bytes,
            opt.witness.stats.clone(),
        ));
    }

    let tramp_s = tmp_dir.join("trampoline.S");
    let harness_c = tmp_dir.join("harness.c");
    let harness_bin = tmp_dir.join("general_bench");
    std::fs::write(&tramp_s, ABI_TRAMPOLINE_ASM).expect("write trampoline");
    std::fs::write(&harness_c, GENERAL_BENCH_HARNESS_C).expect("write harness");

    let clang = find_clang_binary();
    let cc_out = Command::new(&clang)
        .args(["-O2", "-Wall", "-Wextra", "-o"])
        .arg(&harness_bin)
        .arg(&harness_c)
        .arg(&tramp_s)
        .output()
        .expect("spawn clang");
    assert!(
        cc_out.status.success(),
        "clang failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    // Pin to core 2 via `taskset -c 2` when available for stable Zen 5 latency numbers.
    let run_out = match Command::new("taskset")
        .args(["-c", "2"])
        .arg(&harness_bin)
        .args(&bin_paths)
        .output()
    {
        Ok(o) => o,
        Err(_) => Command::new(&harness_bin)
            .args(&bin_paths)
            .output()
            .expect("run harness"),
    };
    let _ = std::fs::remove_dir_all(&tmp_dir);

    assert!(
        run_out.status.success(),
        "harness failed (exit {:?}):\nstdout: {}\nstderr: {}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );

    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let mut total_calls = 0u64;
    let mut total_mis = 0u64;
    let mut total_clob = 0u64;

    eprintln!("=== General Scalar Superopt Live Zen 5 PROT_NONE Report (6000 calls) ===");
    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 7 && parts[0] == "RESULT" {
            let name = parts[1];
            let calls: u64 = parts[2].parse().expect("calls");
            let mis: u64 = parts[3].parse().expect("mis");
            let clob: u64 = parts[4].parse().expect("clob");
            let ra_ns: f64 = parts[5].parse().expect("ra_ns");
            let opt_ns: f64 = parts[6].parse().expect("opt_ns");
            let &(_, ra_len, opt_len, ra_frame, opt_frame, ref stats) =
                meta.iter().find(|m| m.0 == name).expect("kernel meta");
            let red_pct = ((ra_len as f64 - opt_len as f64) * 100.0) / (ra_len as f64);
            let speedup = if opt_ns > 0.0 { ra_ns / opt_ns } else { 1.0 };
            eprintln!(
                "  {name:18} calls={calls} mis={mis} clob={clob} text: {ra_len}B -> {opt_len}B ({red_pct:+.1}%) frame: {ra_frame}B->{opt_frame}B time: {ra_ns:.1}ns -> {opt_ns:.1}ns ({speedup:.2}x) stats={stats:?}"
            );
            total_calls += calls;
            total_mis += mis;
            total_clob += clob;
        }
    }

    assert!(
        total_calls >= 5_000,
        "expected >= 5,000 guarded calls, got {total_calls}"
    );
    assert_eq!(total_mis, 0, "expected 0 parity mismatches");
    assert_eq!(total_clob, 0, "expected 0 ABI callee-saved/RSP clobbers");

    // Non-regression size ceilings vs pre-upgrade superopt baseline
    // (BEFORE: blake3=2759B, adler32=1288B, levenshtein=1886B, literal_find=966B).
    let find_opt_len = |k: &str| meta.iter().find(|m| m.0 == k).expect("meta").2;
    assert!(
        find_opt_len("blake3_compress") <= 1650,
        "blake3_compress superopt text regressed: {}B",
        find_opt_len("blake3_compress")
    );
    assert!(
        find_opt_len("adler32_swar") <= 1220,
        "adler32_swar superopt text regressed: {}B",
        find_opt_len("adler32_swar")
    );
    assert!(
        find_opt_len("levenshtein") <= 1830,
        "levenshtein superopt text regressed: {}B",
        find_opt_len("levenshtein")
    );
    assert!(
        find_opt_len("literal_find") <= 830,
        "literal_find superopt text regressed: {}B",
        find_opt_len("literal_find")
    );
}

#[test]
fn synthetic_general_scalar_peepholes_fire_and_roundtrip() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // Synthetic general-purpose `.nssa` exercising:
    // - Loop-invariant 64-bit constant hoisting (`0x7f7f7f7f7f7f7f7f`)
    // - Fused `Cmp + BreakIf` AND short-circuit `Bor(Cmp1, Cmp2) + BreakIf`
    // - `AddAddImmLea` (`(a + b) + 7`) and `Shl1AddSelf` (`(x << 1) + x -> imul x, 3`)
    // - `Add32Wrap3` (`((a + b) + c) & 0xffffffff`) and `XorRol32Imm` (`rol32(a ^ b, 13)`)
    // - `ParallelCopyPerm` (in-place 4-element swap via temporaries)
    let src = r#"
@pre writable_const 0 64
@pre readable_const 1 64
fn synth_general_scalar_kernel(buf.u8 %dst, buf.u8 %src, %n: i64, %seed: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c7 = const 7
  %c8 = const 8
  %c13 = const 13
  %c16 = const 16
  %c19 = const 19
  %c24 = const 24
  %m32 = const 0xffffffff
  %lo7 = const 0x7f7f7f7f7f7f7f7f

  let mut %a = buf.load.u32 %src, %c0
  let mut %b = buf.load.u32 %src, %c8
  let mut %c = buf.load.u32 %src, %c16
  let mut %d = buf.load.u32 %src, %c24
  let mut %acc = copy %seed

  for %i in 0..%n {
    %p1 = i64.add %i, %c1
    %p2 = i64.add %p1, %c7
    %stop1 = i64.ugt %p2, %c24
    %stop2 = i64.eq %acc, %c0
    %stop = i64.or %stop1, %stop2
    break_if %stop

    // 3-op Add32Wrap3 + XorRol32Imm
    %s1 = i64.add %a, %b
    %s2 = i64.add %s1, %c
    %a = i64.and %s2, %m32

    %xd = i64.xor %d, %a
    %xr = i64.shr %xd, %c19
    %xl = i64.shl %xd, %c13
    %xo = i64.or %xr, %xl
    %d = i64.and %xo, %m32

    // Shl1AddSelf + multi-use 64-bit loop-invariant constant
    %t2 = i64.shl %acc, %c1
    %t3 = i64.add %t2, %acc
    %m1 = i64.and %t3, %lo7
    %m2 = i64.add %m1, %lo7
    %m3 = i64.xor %m2, %lo7
    %acc = i64.xor %m3, %d

    // Parallel copy 4-cycle permutation
    %ta = copy %b
    %tb = copy %c
    %tc = copy %d
    %td = copy %a
    %a = copy %ta
    %b = copy %tb
    %c = copy %tc
    %d = copy %td

    %done_early = i64.eq %a, %c0
    break_if %done_early
  }

  buf.store.u64 %dst, %c0, %acc
  ret %acc
}
"#;
    let prog = parse_store_world_ssa(src, &reg).expect("parse synthetic kernel");
    let ra = compile_store_world_regalloc(&prog).expect("regalloc synthetic");
    let opt = compile_store_world_superopt(&prog).expect("superopt synthetic");

    assert!(
        opt.text_len < ra.text_len,
        "expected superopt ({}B) < regalloc ({}B) on synthetic kernel",
        opt.text_len,
        ra.text_len
    );
    assert!(
        opt.witness.stats.imm64_hoisted >= 1,
        "expected 64-bit loop-invariant constant hoist, stats={:?}",
        opt.witness.stats
    );
    assert!(
        opt.witness.stats.break_cmp_fused >= 2,
        "expected fused Cmp+BreakIf and Bor(Cmp1,Cmp2)+BreakIf, stats={:?}",
        opt.witness.stats
    );
    assert!(
        opt.witness.stats.rol32_fusions >= 1,
        "expected XorRol32Imm fusion, stats={:?}",
        opt.witness.stats
    );
    assert!(
        opt.witness.stats.alu32_wrap_folded >= 1,
        "expected Add32Wrap3 fusion, stats={:?}",
        opt.witness.stats
    );
    assert!(
        opt.witness.stats.parallel_copy_blocks >= 1,
        "expected ParallelCopyPerm fusion, stats={:?}",
        opt.witness.stats
    );
    assert!(
        opt.witness.stats.imm_mul_folded >= 1,
        "expected Shl1AddSelf -> imul 3 fusion, stats={:?}",
        opt.witness.stats
    );

    // Bidirectional LAP roundtrip check
    let decoded = decode_stream_superopt(&opt.text_bytes).expect("decode synthetic");
    let reencoded = encode_typed_stream(&decoded).expect("reencode synthetic");
    assert_eq!(reencoded, opt.text_bytes);

    // Also verify shared_ra lowering & MIR superopt on the same synthetic kernel
    let mir = MirFunc::from_store_world_program(&prog).expect("mir synthetic");
    let kit = X86_64BackendKit;
    let (lowered, witness) =
        compile_mir_superoptimized_with_kit(&mir, &kit, RegAllocPolicy::OptimizedLeaf, None)
            .expect("shared_ra synthetic");
    assert!(lowered.lap_roundtrip_verified);
    assert!(!witness.execution_admitted);
}

#[test]
fn shared_ra_general_kernels_lower_roundtrip_and_superopt_witness() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let kit = X86_64BackendKit;

    eprintln!("=== shared_ra General Kernel Lowering Sizes ===");
    for (name, rel_path) in BENCH_KERNELS {
        let src = std::fs::read_to_string(root.join(rel_path))
            .unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
        let prog = parse_store_world_ssa(&src, &reg)
            .unwrap_or_else(|e| panic!("parse {name}: {}", e.message));

        let mir = MirFunc::from_store_world_program(&prog)
            .unwrap_or_else(|e| panic!("mir {name}: {e}"));
        let base_lowered = compile_mir_with_kit(&mir, &kit, RegAllocPolicy::OptimizedLeaf, None)
            .unwrap_or_else(|e| panic!("shared_ra base {name}: {e}"));
        let (opt_mir, witness) = superoptimize_mir(&mir, None)
            .unwrap_or_else(|e| panic!("shared_ra superopt {name}: {e}"));
        verify_superopt_witness_integrity(&mir, &opt_mir, &witness)
            .unwrap_or_else(|e| panic!("witness verify {name}: {e}"));
        let (opt_lowered, _) =
            compile_mir_superoptimized_with_kit(&mir, &kit, RegAllocPolicy::OptimizedLeaf, None)
                .unwrap_or_else(|e| panic!("shared_ra opt lowered {name}: {e}"));
        let sw_art = compile_store_world_with_shared_ra(&prog, RegAllocPolicy::OptimizedLeaf)
            .unwrap_or_else(|e| panic!("compile_store_world_with_shared_ra {name}: {e}"));

        assert!(base_lowered.lap_roundtrip_verified);
        assert!(opt_lowered.lap_roundtrip_verified);
        assert!(sw_art.lowered.lap_roundtrip_verified);
        assert!(!witness.execution_admitted);

        eprintln!(
            "  {name:18} shared_ra_base={}B ({} insns, {} spills) shared_ra_opt={}B ({} insns, {} spills, {} rewrites)",
            base_lowered.text_bytes.len(),
            base_lowered.inst_count,
            base_lowered.alloc_result.spilled_vregs,
            opt_lowered.text_bytes.len(),
            opt_lowered.inst_count,
            opt_lowered.alloc_result.spilled_vregs,
            witness.steps.len(),
        );
    }

    // Smoke-check MIR interpreter parity on `literal_find` bad-op path.
    let lit_src = std::fs::read_to_string(root.join("kernels/search/literal_find.nssa")).unwrap();
    let lit_prog = parse_store_world_ssa(&lit_src, &reg).unwrap();
    let lit_mir = MirFunc::from_store_world_program(&lit_prog).unwrap();
    let (lit_opt, _) = superoptimize_mir(&lit_mir, None).unwrap();
    let mut mem_a = BTreeMap::new();
    let mut mem_b = BTreeMap::new();
    let res_pre = eval_mir_func(&lit_mir, &[0, 0, 99, 16], &mut mem_a, 10_000).unwrap();
    let res_post = eval_mir_func(&lit_opt, &[0, 0, 99, 16], &mut mem_b, 10_000).unwrap();
    assert_eq!(res_pre, res_post);
    assert_eq!(res_pre, MirEvalOutcome::Returned((-44i64) as u64));
}
