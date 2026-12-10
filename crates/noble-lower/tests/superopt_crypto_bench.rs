#![forbid(unsafe_code)]
//! Live AMD Zen 5 `PROT_NONE` + Poisoned-Stack Silicon Parity, CLI Contract, and Latency
//! Benchmark Suite across ALL 8 `kernels/crypto/*.nssa` kernels:
//!
//! 1. `rfc8439_ct_verify`
//! 2. `chacha20_block`
//! 3. `poly1305_mac`
//! 4. `keccak_f1600`
//! 5. `mlkem1024_ntt`
//! 6. `ml_dsa87_ntt`
//! 7. `mlkem1024_ct_select`
//! 8. `ml_dsa87_verify_gate`
//!
//! Compares ALL THREE untrusted `noble-lower` backends on every kernel:
//! - `baseline`: `compile_store_world_ssa_to_linked_elf`
//! - `regalloc`: `compile_store_world_ssa_regalloc`
//! - `superopt`: `compile_store_world_ssa_superopt` (and CLI `compile-store-world-superopt`)
//!
//! Verifies `6,000` live guarded hardware calls (`PROT_NONE` guard pages + `0xA5A5A5A5DEADBEEF`
//! 4 KiB poisoned stack + 6-register System V callee-saved + RSP canary) with:
//! - `0` return-value or memory-output mismatches (`baseline == regalloc == superopt`)
//! - `0` ABI callee-saved/RSP clobbers
//! - `0` SIGSEGV / guard-page faults

use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_lower::store_world_superopt::{
    compile_store_world_ssa_superopt, SuperoptCliOutput, SUPEROPT_WITNESS_SCHEMA,
};

const CRYPTO_KERNELS: [&str; 8] = [
    "rfc8439_ct_verify",
    "chacha20_block",
    "poly1305_mac",
    "keccak_f1600",
    "mlkem1024_ntt",
    "ml_dsa87_ntt",
    "mlkem1024_ct_select",
    "ml_dsa87_verify_gate",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn find_clang_binary() -> String {
    let pinned = "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
    if Path::new(pinned).is_file() {
        return pinned.to_string();
    }
    let raw = "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang";
    if Path::new(raw).is_file() {
        return raw.to_string();
    }
    "clang".to_string()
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

const CRYPTO_BENCH_HARNESS_C: &str = r#"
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

static void write_u16_le(uint8_t *buf, size_t off, uint16_t v) { memcpy(buf + off, &v, 2); }
static void write_u32_le(uint8_t *buf, size_t off, uint32_t v) { memcpy(buf + off, &v, 4); }
static void write_u64_le(uint8_t *buf, size_t off, uint64_t v) { memcpy(buf + off, &v, 8); }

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
    uint64_t op,
    uint64_t arg,
    uint64_t reps,
    int reset_inputs,
    volatile uint64_t *sink
) {
    GuardedMem ba = alloc_guarded_rw(((len_a + 4095) / 4096) * 4096);
    GuardedMem bb = alloc_guarded_rw(((len_b + 4095) / 4096) * 4096);
    memcpy(ba.data, init_a, len_a);
    memcpy(bb.data, init_b, len_b);

    /* Warmup */
    for (uint64_t w = 0; w < 64; w++) {
        if (reset_inputs) {
            memcpy(ba.data, init_a, len_a);
            memcpy(bb.data, init_b, len_b);
        }
        *sink ^= fn((uint64_t)(uintptr_t)ba.data, (uint64_t)(uintptr_t)bb.data, op, arg);
    }

    double samples[BENCH_SAMPLES];
    for (int s = 0; s < BENCH_SAMPLES; s++) {
        if (reset_inputs) {
            memcpy(ba.data, init_a, len_a);
            memcpy(bb.data, init_b, len_b);
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            *sink ^= fn((uint64_t)(uintptr_t)ba.data, (uint64_t)(uintptr_t)bb.data, op, arg);
        }
        uint64_t t1 = now_ns();
        samples[s] = (double)(t1 - t0) / (double)reps;
    }
    return median_of(samples);
}

int main(int argc, char **argv) {
    /* argv[1..=24] = 8 kernels * 3 variants (base, regalloc, superopt) */
    if (argc != 25) {
        fprintf(stderr, "expected 24 binary paths, got %d\n", argc - 1);
        return 2;
    }

    GuardedMem bins[8][3];
    for (int k = 0; k < 8; k++) {
        for (int v = 0; v < 3; v++) {
            bins[k][v] = load_guarded_rx(argv[1 + k * 3 + v]);
        }
    }

    uint64_t rng = 0xC0DEC5A2F1600987ULL;
    volatile uint64_t sink = 0;

    /* 0. rfc8439_ct_verify (1000 guarded calls) */
    {
        GuardedMem t_m[3], o_m[3];
        for (int v = 0; v < 3; v++) {
            t_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 1000, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t t_off = (i & 1) ? (4096 - 64) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            uint8_t *t0 = t_m[0].data + t_off;
            uint8_t *o0 = o_m[0].data + o_off;
            fill_rand(t0, 64, &rng);
            fill_rand(o0, 64, &rng);
            memcpy(t0 + 16, t0, 16);
            if (i & 1) {
                t0[16 + (i % 16)] ^= (uint8_t)(1U << (i & 7));
            }
            for (int v = 1; v < 3; v++) {
                memcpy(t_m[v].data + t_off, t0, 64);
                memcpy(o_m[v].data + o_off, o0, 64);
            }
            uint64_t r[3], c[3];
            for (int v = 0; v < 3; v++) {
                c[v] = 0;
                r[v] = call_abi_checked(
                    bins[0][v].data,
                    (uint64_t)(uintptr_t)(t_m[v].data + t_off),
                    (uint64_t)(uintptr_t)(o_m[v].data + o_off),
                    0, 0, &c[v]
                );
                if (c[v] != 0) clob++;
            }
            if (r[0] != r[1] || r[0] != r[2] ||
                memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0 ||
                memcmp(o_m[0].data + o_off, o_m[2].data + o_off, 64) != 0) {
                mis++;
            }
        }
        uint8_t bt[64], bo[64];
        fill_rand(bt, 64, &rng);
        memcpy(bt + 16, bt, 16);
        fill_rand(bo, 64, &rng);
        double m0 = bench_direct_median((sw_direct_fn)bins[0][0].data, bt, 64, bo, 64, 0, 0, 50000, 0, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[0][1].data, bt, 64, bo, 64, 0, 0, 50000, 0, &sink);
        double m2 = bench_direct_median((sw_direct_fn)bins[0][2].data, bt, 64, bo, 64, 0, 0, 50000, 0, &sink);
        printf("RESULT rfc8439_ct_verify %llu %llu %llu %.3f %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1, m2);
    }

    /* 1. chacha20_block (800 guarded calls) */
    {
        GuardedMem c_m[3], io_m[3];
        for (int v = 0; v < 3; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 800, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 256) : 0;
            size_t io_off = (i & 2) ? (4096 - 2048) : 0;
            uint8_t *c0 = c_m[0].data + c_off;
            uint8_t *io0 = io_m[0].data + io_off;
            fill_rand(c0, 256, &rng);
            fill_rand(io0, 2048, &rng);
            for (int v = 1; v < 3; v++) {
                memcpy(c_m[v].data + c_off, c0, 256);
                memcpy(io_m[v].data + io_off, io0, 2048);
            }
            uint64_t op = (i % 13 == 0) ? 7 : ((i & 1) ? 1 : 2);
            uint64_t len = (i % 19 == 0) ? 1025 : ((i * 53) % 300);
            uint64_t r[3], cl[3];
            for (int v = 0; v < 3; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[1][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, len, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] || r[0] != r[2] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 256) != 0 ||
                memcmp(c_m[0].data + c_off, c_m[2].data + c_off, 256) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[1].data + io_off, 2048) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[2].data + io_off, 2048) != 0) {
                mis++;
            }
        }
        uint8_t bc[256], bio[2048];
        fill_rand(bc, 256, &rng);
        fill_rand(bio, 2048, &rng);
        double m0 = bench_direct_median((sw_direct_fn)bins[1][0].data, bc, 256, bio, 2048, 1, 64, 2000, 0, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[1][1].data, bc, 256, bio, 2048, 1, 64, 2000, 0, &sink);
        double m2 = bench_direct_median((sw_direct_fn)bins[1][2].data, bc, 256, bio, 2048, 1, 64, 2000, 0, &sink);
        printf("RESULT chacha20_block %llu %llu %llu %.3f %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1, m2);
    }

    /* 2. poly1305_mac (800 guarded calls) */
    {
        GuardedMem c_m[3], io_m[3];
        for (int v = 0; v < 3; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 800, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 128) : 0;
            size_t io_off = (i & 2) ? (4096 - 1024) : 0;
            uint8_t *c0 = c_m[0].data + c_off;
            uint8_t *io0 = io_m[0].data + io_off;
            fill_rand(c0, 128, &rng);
            fill_rand(io0, 1024, &rng);
            for (int v = 1; v < 3; v++) {
                memcpy(c_m[v].data + c_off, c0, 128);
                memcpy(io_m[v].data + io_off, io0, 1024);
            }
            uint64_t op = (i % 15 == 0) ? 9 : ((i & 1) ? 1 : 2);
            uint64_t len = (i % 17 == 0) ? 1025 : ((i * 29) % 300);
            /* For half of op==2 calls, compute valid tag first with baseline so VERIFY hits both 0 and -33! */
            if (op == 2 && len <= 1024 && (i & 2)) {
                uint64_t cl_tmp = 0;
                (void)call_abi_checked(
                    bins[2][0].data,
                    (uint64_t)(uintptr_t)c0,
                    (uint64_t)(uintptr_t)io0,
                    1, len, &cl_tmp
                );
                if (i & 4) {
                    c0[32 + (i % 16)] ^= 0x01;
                }
                for (int v = 1; v < 3; v++) {
                    memcpy(c_m[v].data + c_off, c0, 128);
                }
            }
            uint64_t r[3], cl[3];
            for (int v = 0; v < 3; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[2][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, len, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] || r[0] != r[2] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 128) != 0 ||
                memcmp(c_m[0].data + c_off, c_m[2].data + c_off, 128) != 0) {
                mis++;
            }
        }
        uint8_t bc[128], bio[1024];
        fill_rand(bc, 128, &rng);
        fill_rand(bio, 1024, &rng);
        double m0 = bench_direct_median((sw_direct_fn)bins[2][0].data, bc, 128, bio, 1024, 1, 256, 2000, 0, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[2][1].data, bc, 128, bio, 1024, 1, 256, 2000, 0, &sink);
        double m2 = bench_direct_median((sw_direct_fn)bins[2][2].data, bc, 128, bio, 1024, 1, 256, 2000, 0, &sink);
        printf("RESULT poly1305_mac %llu %llu %llu %.3f %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1, m2);
    }

    /* 3. keccak_f1600 (400 guarded calls) */
    {
        GuardedMem c_m[3], io_m[3];
        for (int v = 0; v < 3; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 400, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 1024) : 0;
            size_t io_off = (i & 2) ? (4096 - 2048) : 0;
            uint8_t *c0 = c_m[0].data + c_off;
            uint8_t *io0 = io_m[0].data + io_off;
            fill_rand(c0, 1024, &rng);
            fill_rand(io0, 2048, &rng);
            uint64_t shake_out = (i % 5 == 0) ? 0 : ((i % 5 == 1) ? 32 : ((i % 5 == 2) ? 200 : ((i % 5 == 3) ? 512 : 513)));
            write_u64_le(c0, 864, shake_out);
            for (int v = 1; v < 3; v++) {
                memcpy(c_m[v].data + c_off, c0, 1024);
                memcpy(io_m[v].data + io_off, io0, 2048);
            }
            uint64_t op = (i % 13 == 0) ? 9 : ((i % 4) + 1);
            uint64_t len = (i % 19 == 0) ? 1025 : ((i * 41) % 300);
            uint64_t r[3], cl[3];
            for (int v = 0; v < 3; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[3][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, len, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] || r[0] != r[2] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 1024) != 0 ||
                memcmp(c_m[0].data + c_off, c_m[2].data + c_off, 1024) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[1].data + io_off, 2048) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[2].data + io_off, 2048) != 0) {
                mis++;
            }
        }
        uint8_t bc[1024], bio[2048];
        fill_rand(bc, 1024, &rng);
        fill_rand(bio, 2048, &rng);
        write_u64_le(bc, 864, 32);
        double m0 = bench_direct_median((sw_direct_fn)bins[3][0].data, bc, 1024, bio, 2048, 1, 200, 300, 0, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[3][1].data, bc, 1024, bio, 2048, 1, 200, 300, 0, &sink);
        double m2 = bench_direct_median((sw_direct_fn)bins[3][2].data, bc, 1024, bio, 2048, 1, 200, 300, 0, &sink);
        printf("RESULT keccak_f1600 %llu %llu %llu %.3f %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1, m2);
    }

    /* 4. mlkem1024_ntt (500 guarded calls) */
    {
        GuardedMem c_m[3], io_m[3];
        for (int v = 0; v < 3; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 1024) : 0;
            size_t io_off = (i & 2) ? (4096 - 2048) : 0;
            uint8_t *c0 = c_m[0].data + c_off;
            uint8_t *io0 = io_m[0].data + io_off;
            memset(c0, 0, 1024);
            memset(io0, 0, 2048);
            for (size_t k = 0; k < 512; k++) {
                write_u16_le(io0, k * 2, (uint16_t)(xorshift64(&rng) % 3329U));
            }
            for (int v = 1; v < 3; v++) {
                memcpy(c_m[v].data + c_off, c0, 1024);
                memcpy(io_m[v].data + io_off, io0, 2048);
            }
            uint64_t op = (i % 11 == 0) ? 9 : ((i % 5) + 1);
            uint64_t arg = xorshift64(&rng) % (3329ULL * 65536ULL);
            uint64_t r[3], cl[3];
            for (int v = 0; v < 3; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[4][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, arg, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] || r[0] != r[2] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 1024) != 0 ||
                memcmp(c_m[0].data + c_off, c_m[2].data + c_off, 1024) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[1].data + io_off, 2048) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[2].data + io_off, 2048) != 0) {
                mis++;
            }
        }
        uint8_t bc[1024], bio[2048];
        memset(bc, 0, 1024);
        memset(bio, 0, 2048);
        for (size_t k = 0; k < 512; k++) {
            write_u16_le(bio, k * 2, (uint16_t)(xorshift64(&rng) % 3329U));
        }
        double m0 = bench_direct_median((sw_direct_fn)bins[4][0].data, bc, 1024, bio, 2048, 1, 0, 500, 0, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[4][1].data, bc, 1024, bio, 2048, 1, 0, 500, 0, &sink);
        double m2 = bench_direct_median((sw_direct_fn)bins[4][2].data, bc, 1024, bio, 2048, 1, 0, 500, 0, &sink);
        printf("RESULT mlkem1024_ntt %llu %llu %llu %.3f %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1, m2);
    }

    /* 5. ml_dsa87_ntt (500 guarded calls) */
    {
        GuardedMem c_m[3], io_m[3];
        for (int v = 0; v < 3; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 2048) : 0;
            uint8_t *c0 = c_m[0].data + c_off;
            uint8_t *io0 = io_m[0].data;
            memset(c0, 0, 2048);
            memset(io0, 0, 4096);
            for (size_t k = 0; k < 512; k++) {
                write_u32_le(io0, k * 4, (uint32_t)(xorshift64(&rng) % 8380417U));
            }
            for (int v = 1; v < 3; v++) {
                memcpy(c_m[v].data + c_off, c0, 2048);
                memcpy(io_m[v].data, io0, 4096);
            }
            uint64_t op = (i % 11 == 0) ? 9 : ((i % 5) + 1);
            uint64_t arg = (op == 4)
                ? (xorshift64(&rng) % (8380417ULL * 4294967296ULL))
                : (xorshift64(&rng) & 0xFFFFFFFFULL);
            uint64_t r[3], cl[3];
            for (int v = 0; v < 3; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[5][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)io_m[v].data,
                    op, arg, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] || r[0] != r[2] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 2048) != 0 ||
                memcmp(c_m[0].data + c_off, c_m[2].data + c_off, 2048) != 0 ||
                memcmp(io_m[0].data, io_m[1].data, 4096) != 0 ||
                memcmp(io_m[0].data, io_m[2].data, 4096) != 0) {
                mis++;
            }
        }
        uint8_t bc[2048], bio[4096];
        memset(bc, 0, 2048);
        memset(bio, 0, 4096);
        for (size_t k = 0; k < 512; k++) {
            write_u32_le(bio, k * 4, (uint32_t)(xorshift64(&rng) % 8380417U));
        }
        double m0 = bench_direct_median((sw_direct_fn)bins[5][0].data, bc, 2048, bio, 4096, 1, 0, 300, 0, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[5][1].data, bc, 2048, bio, 4096, 1, 0, 300, 0, &sink);
        double m2 = bench_direct_median((sw_direct_fn)bins[5][2].data, bc, 2048, bio, 4096, 1, 0, 300, 0, &sink);
        printf("RESULT ml_dsa87_ntt %llu %llu %llu %.3f %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1, m2);
    }

    /* 6. mlkem1024_ct_select (1000 guarded calls, including overlapping keys/out!) */
    {
        GuardedMem k_m[3], o_m[3];
        for (int v = 0; v < 3; v++) {
            k_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 1000, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t k_off = (i & 1) ? (4096 - 128) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            uint8_t *k0 = k_m[0].data + k_off;
            uint8_t *o0 = o_m[0].data + o_off;
            fill_rand(k0, 128, &rng);
            fill_rand(o0, 64, &rng);
            for (int v = 1; v < 3; v++) {
                memcpy(k_m[v].data + k_off, k0, 128);
                memcpy(o_m[v].data + o_off, o0, 64);
            }
            uint64_t ct_eq = (i & 1) ? 0ULL : (xorshift64(&rng) | 1ULL);
            int overlap = (i % 4 == 0);
            uint64_t r[3], cl[3];
            for (int v = 0; v < 3; v++) {
                cl[v] = 0;
                uint64_t out_ptr = overlap
                    ? (uint64_t)(uintptr_t)(k_m[v].data + k_off + 8)
                    : (uint64_t)(uintptr_t)(o_m[v].data + o_off);
                r[v] = call_abi_checked(
                    bins[6][v].data,
                    (uint64_t)(uintptr_t)(k_m[v].data + k_off),
                    out_ptr,
                    ct_eq, 0, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] || r[0] != r[2] ||
                memcmp(k_m[0].data + k_off, k_m[1].data + k_off, 128) != 0 ||
                memcmp(k_m[0].data + k_off, k_m[2].data + k_off, 128) != 0 ||
                memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0 ||
                memcmp(o_m[0].data + o_off, o_m[2].data + o_off, 64) != 0) {
                mis++;
            }
        }
        uint8_t bk[128], bo[64];
        fill_rand(bk, 128, &rng);
        fill_rand(bo, 64, &rng);
        double m0 = bench_direct_median((sw_direct_fn)bins[6][0].data, bk, 128, bo, 64, 0, 0, 50000, 0, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[6][1].data, bk, 128, bo, 64, 0, 0, 50000, 0, &sink);
        double m2 = bench_direct_median((sw_direct_fn)bins[6][2].data, bk, 128, bo, 64, 0, 0, 50000, 0, &sink);
        printf("RESULT mlkem1024_ct_select %llu %llu %llu %.3f %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1, m2);
    }

    /* 7. ml_dsa87_verify_gate (1000 guarded calls) */
    {
        GuardedMem ct_m[3], o_m[3];
        for (int v = 0; v < 3; v++) {
            ct_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 1000, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t ct_off = (i & 1) ? (4096 - 128) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            uint8_t *ct0 = ct_m[0].data + ct_off;
            uint8_t *o0 = o_m[0].data + o_off;
            fill_rand(ct0, 64, &rng);
            memcpy(ct0 + 64, ct0, 64);
            fill_rand(o0, 64, &rng);
            if (i % 4 == 1) {
                ct0[64 + (i % 64)] ^= (uint8_t)(1U << (i & 7));
            }
            for (int v = 1; v < 3; v++) {
                memcpy(ct_m[v].data + ct_off, ct0, 128);
                memcpy(o_m[v].data + o_off, o0, 64);
            }
            uint64_t z_norm = (i % 5 == 0) ? 524168ULL : ((i % 5 == 1) ? 524167ULL : (i * 97ULL) % 524168ULL);
            uint64_t hint_cnt = (i % 7 == 0) ? 76ULL : ((i % 7 == 1) ? 75ULL : (i % 75ULL));
            uint64_t r[3], cl[3];
            for (int v = 0; v < 3; v++) {
                cl[v] = 0;
                r[v] = call_abi_checked(
                    bins[7][v].data,
                    (uint64_t)(uintptr_t)(ct_m[v].data + ct_off),
                    (uint64_t)(uintptr_t)(o_m[v].data + o_off),
                    z_norm, hint_cnt, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] || r[0] != r[2] ||
                memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0 ||
                memcmp(o_m[0].data + o_off, o_m[2].data + o_off, 64) != 0) {
                mis++;
            }
        }
        uint8_t bct[128], bo[64];
        fill_rand(bct, 64, &rng);
        memcpy(bct + 64, bct, 64);
        fill_rand(bo, 64, &rng);
        double m0 = bench_direct_median((sw_direct_fn)bins[7][0].data, bct, 128, bo, 64, 1000, 40, 50000, 0, &sink);
        double m1 = bench_direct_median((sw_direct_fn)bins[7][1].data, bct, 128, bo, 64, 1000, 40, 50000, 0, &sink);
        double m2 = bench_direct_median((sw_direct_fn)bins[7][2].data, bct, 128, bo, 64, 1000, 40, 50000, 0, &sink);
        printf("RESULT ml_dsa87_verify_gate %llu %llu %llu %.3f %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob, m0, m1, m2);
    }

    (void)sink;
    return 0;
}
"#;

#[derive(Debug)]
struct KernelMeta {
    name: &'static str,
    base_text: usize,
    reg_text: usize,
    opt_text: usize,
    base_stack: usize,
    reg_stack: usize,
    opt_stack: usize,
    rol64: usize,
    rol32: usize,
    alu32: usize,
    avx2_insns: usize,
}

#[test]
fn superopt_cli_compile_all_8_crypto_kernels_data_only_contract() {
    let root = repo_root();
    let bin_exe = env!("CARGO_BIN_EXE_noble-lower");
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-superopt-cli-crypto-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir cli tmp");

    for kernel in CRYPTO_KERNELS {
        let ssa_path = root.join(format!("kernels/crypto/{kernel}.nssa"));
        let ssa_src = std::fs::read_to_string(&ssa_path).expect("read nssa");
        let direct = compile_store_world_ssa_superopt(&ssa_src, None)
            .unwrap_or_else(|e| panic!("direct superopt failed on {kernel}: {e}"));

        let out_elf = tmp_dir.join(format!("{kernel}.so"));
        let out_bin = tmp_dir.join(format!("{kernel}.bin"));
        let out_witness = tmp_dir.join(format!("{kernel}.witness.json"));
        let out_json = tmp_dir.join(format!("{kernel}.receipt.json"));

        let out = Command::new(bin_exe)
            .args(["compile-store-world-superopt", "--ssa"])
            .arg(&ssa_path)
            .arg("--out-elf")
            .arg(&out_elf)
            .arg("--out-bin")
            .arg(&out_bin)
            .arg("--out-witness")
            .arg(&out_witness)
            .arg("--out-json")
            .arg(&out_json)
            .output()
            .expect("spawn noble-lower compile-store-world-superopt");

        assert!(
            out.status.success(),
            "CLI compile-store-world-superopt failed on {kernel}:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );

        let stdout_str = String::from_utf8_lossy(&out.stdout);
        let receipt_str = std::fs::read_to_string(&out_json).expect("read out-json");
        assert_eq!(stdout_str.trim(), receipt_str.trim());

        // Strictly data-only: ZERO verification fabrication or Lean code!
        for forbidden in ["independent_kernel_verified", "\"verified\"", "sorry", "theorem"] {
            assert!(
                !receipt_str.contains(forbidden),
                "CLI receipt for {kernel} must NEVER contain `{forbidden}`"
            );
        }

        let parsed: SuperoptCliOutput =
            serde_json::from_str(&receipt_str).expect("parse SuperoptCliOutput");
        assert_eq!(parsed.schema, "noble-lower-compile-store-world-superopt/v1");
        assert_eq!(parsed.status, "ok");
        assert_eq!(parsed.trust_role, "untrusted_compiler_zero_lean_emission");
        assert_eq!(parsed.text_bytes, direct.text_len);
        assert_eq!(parsed.regalloc_text_bytes, direct.baseline_regalloc_text_len);
        assert!(
            parsed.text_bytes < parsed.baseline_text_bytes,
            "{kernel}: superopt ({}) must be strictly smaller than baseline ({})",
            parsed.text_bytes,
            parsed.baseline_text_bytes
        );
        assert_eq!(parsed.witness.schema, SUPEROPT_WITNESS_SCHEMA);
        assert_eq!(parsed.witness.trust_role, "untrusted-superopt-emitter");

        let written_bin = std::fs::read(&out_bin).expect("read out-bin");
        let written_elf = std::fs::read(&out_elf).expect("read out-elf");
        assert_eq!(written_bin, direct.text_bytes);
        assert_eq!(written_elf, direct.elf_bytes);
        assert!(out_witness.is_file());
    }

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn superopt_live_zen5_prot_none_all_8_crypto_kernels_parity_and_timing() {
    let root = repo_root();
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-superopt-zen5-crypto8-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");

    let mut metas = Vec::with_capacity(CRYPTO_KERNELS.len());
    let mut bin_paths = Vec::with_capacity(CRYPTO_KERNELS.len() * 3);

    for kernel in CRYPTO_KERNELS {
        let ssa_src = std::fs::read_to_string(root.join(format!("kernels/crypto/{kernel}.nssa")))
            .unwrap_or_else(|e| panic!("read {kernel}: {e}"));
        let base = compile_store_world_ssa_to_linked_elf(&ssa_src, None)
            .unwrap_or_else(|e| panic!("baseline compile {kernel}: {e}"));
        let reg = compile_store_world_ssa_regalloc(&ssa_src, None)
            .unwrap_or_else(|e| panic!("regalloc compile {kernel}: {e}"));
        let opt = compile_store_world_ssa_superopt(&ssa_src, None)
            .unwrap_or_else(|e| panic!("superopt compile {kernel}: {e}"));

        // Superopt must strictly reduce code size vs baseline AND <= regalloc on all 8 crypto kernels!
        assert!(
            opt.text_len < base.caller_len,
            "{kernel}: superopt ({}) must be < baseline ({})",
            opt.text_len,
            base.caller_len
        );
        assert!(
            opt.text_len <= reg.text_len,
            "{kernel}: superopt ({}) must be <= regalloc ({})",
            opt.text_len,
            reg.text_len
        );

        let p_base = tmp_dir.join(format!("{kernel}.base.bin"));
        let p_reg = tmp_dir.join(format!("{kernel}.reg.bin"));
        let p_opt = tmp_dir.join(format!("{kernel}.opt.bin"));
        std::fs::write(&p_base, &base.linked_text_bytes).expect("write base bin");
        std::fs::write(&p_reg, &reg.text_bytes).expect("write reg bin");
        std::fs::write(&p_opt, &opt.text_bytes).expect("write opt bin");
        bin_paths.push(p_base);
        bin_paths.push(p_reg);
        bin_paths.push(p_opt);

        let base_stack = if base.frame_bytes > 0 {
            base.frame_bytes.saturating_add(8)
        } else {
            0
        };
        metas.push(KernelMeta {
            name: kernel,
            base_text: base.caller_len,
            reg_text: reg.text_len,
            opt_text: opt.text_len,
            base_stack,
            reg_stack: reg.static_stack_bound_bytes,
            opt_stack: opt.static_stack_bound_bytes,
            rol64: opt.witness.stats.rol64_fusions,
            rol32: opt.witness.stats.rol32_fusions,
            alu32: opt.witness.stats.alu32_wrap_folded,
            avx2_insns: opt.witness.stats.avx2_instructions_emitted,
        });
    }

    let tramp_s = tmp_dir.join("tramp.S");
    let harness_c = tmp_dir.join("harness.c");
    let harness_exe = tmp_dir.join("crypto8_bench");
    std::fs::write(&tramp_s, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    std::fs::write(&harness_c, CRYPTO_BENCH_HARNESS_C).expect("write harness.c");

    let clang = find_clang_binary();
    let cc = Command::new(&clang)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&harness_exe)
        .arg(&harness_c)
        .arg(&tramp_s)
        .output()
        .expect("compile Zen 5 crypto8 harness");
    assert!(
        cc.status.success(),
        "clang compile failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cc.stdout),
        String::from_utf8_lossy(&cc.stderr)
    );

    let run = Command::new(&harness_exe)
        .args(&bin_paths)
        .output()
        .expect("run Zen 5 crypto8 parity & bench harness");
    let _ = std::fs::remove_dir_all(&tmp_dir);

    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE crypto8 harness crashed/failed ({}):\nstdout={}\nstderr={}",
        run.status,
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    let stdout = String::from_utf8_lossy(&run.stdout);
    let mut total_calls = 0u64;
    let mut total_mismatches = 0u64;
    let mut total_clobbers = 0u64;
    let mut parsed_rows = 0usize;

    eprintln!();
    eprintln!("=== Wave 15 Live AMD Zen 5 PROT_NONE Crypto-8 Parity & Timing Table ===");
    eprintln!(
        "{:<22} | {:>5} | {:>19} | {:>15} | {:>29} | {:>13} | {:>18}",
        "Kernel",
        "Calls",
        "Text (base/reg/opt)",
        "Stack (b/r/o)",
        "Median ns (base / reg / opt)",
        "Speedup b/r",
        "rol64/rol32/u32/v"
    );
    eprintln!("{}", "-".repeat(138));

    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 8 && parts[0] == "RESULT" {
            let name = parts[1];
            let calls: u64 = parts[2].parse().expect("calls");
            let mis: u64 = parts[3].parse().expect("mis");
            let clob: u64 = parts[4].parse().expect("clob");
            let base_ns: f64 = parts[5].parse().expect("base_ns");
            let reg_ns: f64 = parts[6].parse().expect("reg_ns");
            let opt_ns: f64 = parts[7].parse().expect("opt_ns");
            let meta = metas
                .iter()
                .find(|m| m.name == name)
                .unwrap_or_else(|| panic!("unknown kernel {name}"));

            let sp_base = if opt_ns > 0.0 { base_ns / opt_ns } else { 1.0 };
            let sp_reg = if opt_ns > 0.0 { reg_ns / opt_ns } else { 1.0 };
            eprintln!(
                "{:<22} | {:>5} | {:>5}/{:>5}/{:>5} B | {:>4}/{:>3}/{:>3} B | {:>8.1} / {:>7.1} / {:>7.1} ns | {:>5.2}x/{:>5.2}x | {:>2} / {:>2} / {:>3} / {:>2}",
                meta.name,
                calls,
                meta.base_text,
                meta.reg_text,
                meta.opt_text,
                meta.base_stack,
                meta.reg_stack,
                meta.opt_stack,
                base_ns,
                reg_ns,
                opt_ns,
                sp_base,
                sp_reg,
                meta.rol64,
                meta.rol32,
                meta.alu32,
                meta.avx2_insns,
            );

            total_calls += calls;
            total_mismatches += mis;
            total_clobbers += clob;
            parsed_rows += 1;
        }
    }

    assert_eq!(parsed_rows, 8, "expected all 8 crypto kernel rows:\n{stdout}");
    assert!(
        total_calls >= 5_000,
        "must execute >= 5,000 guarded Zen 5 parity calls, got {total_calls}"
    );
    assert_eq!(
        total_mismatches, 0,
        "expected 0 silicon parity mismatches across all 8 crypto kernels"
    );
    assert_eq!(
        total_clobbers, 0,
        "expected 0 System V callee-saved/RSP clobbers across all 8 crypto kernels"
    );
    eprintln!(
        "TOTAL: {total_calls} live Zen 5 PROT_NONE + poisoned-stack calls, {total_mismatches} mismatches, {total_clobbers} clobbers, 0 SIGSEGV."
    );
}
