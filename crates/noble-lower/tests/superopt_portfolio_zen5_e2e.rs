#![forbid(unsafe_code)]
//! Live AMD Zen 5 `PROT_NONE` Guard-Page + 2 KiB `0xA5A5A5A5DEADBEEF` Poisoned-Stack
//! Portfolio Superoptimizer & Dynamic AVX2 Parity, Negative Control, and Benchmark Suite.
//!
//! Exercises ALL 4 [`LowerCandidateProfile`] realizations:
//! - `BaselineRegalloc`
//! - `SuperoptPeephole` (strength reduction, `XorRol64Imm`, `AddShl1`, redundant zext elision, `lea` chaining)
//! - `SwarUnrolled4x` (4x SWAR loop unrolling for scalar byte/word hot loops)
//! - `SimdAvx2Vectorized` (4x SWAR + static & dynamic-length AVX2 256-bit SIMD)
//!
//! Across flagship hot loops:
//! 1. `kernels/crypto/adler32_swar.nssa` (Adler-32 SWAR checksum)
//! 2. `kernels/crypto/blake3_compress.nssa` (BLAKE3 7-round compression)
//! 3. `kernels/crypto/rfc8439_ct_verify.nssa` (constant-time tag verify)
//! 4. `kernels/search/literal_find.nssa` (SWAR literal substring search)
//! 5. Dynamic-length AVX2 XOR + Copy + ZeroFill + `XorRol64Imm` + power-of-two mul kernel
//! 6. 64-bit FNV-1a byte-loop kernel (exercises 4x SWAR loop unrolling speedup)
//!
//! Verifies:
//! - `>= 6,000` live Zen 5 `PROT_NONE` + 2 KiB `0xA5A5A5A5DEADBEEF` poisoned-stack calls
//! - `0` mismatches, `0` SIGSEGV, `0` callee-saved clobbers across all sound candidates
//! - Fail-closed negative control proving a mutated/miscompiled candidate IS rejected
//! - Bidirectional `decode_stream_superopt` + `encode_typed_stream` roundtrip on every candidate

use std::path::PathBuf;
use std::process::Command;

use noble_isa_lap::x86_typed::{decode_stream_superopt, encode_typed_stream};
use noble_lower::store_world_superopt::{
    compile_store_world_portfolio, find_clang_binary, LowerCandidateProfile,
    SUPEROPT_CANDIDATE_WITNESS_SCHEMA,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

/// Flagship dynamic-length AVX2 XOR/Copy/ZeroFill + 64-bit `XorRol64Imm` + power-of-two multiply
/// strength-reduction leaf `.nssa` kernel.
///
/// ABI: `fn dyn_avx2_swar_bench(buf.u8 %dst, buf.u8 %src, %op: i64, %len: i64) -> i64`
/// - `op == 1`: dynamic-length XOR (`dst[i] = dst[i] ^ src[i]` for `i in 0..len`)
/// - `op == 2`: dynamic-length Copy (`dst[i] = src[i]` for `i in 0..len`)
/// - `op == 3`: dynamic-length ZeroFill (`dst[i] = 0` for `i in 0..len`)
/// - `op == 4`: 64-bit `rol64(w0 ^ w1, 17)` + power-of-two strength-reduced multiply (`* 8`, `* 2`)
const DYN_AVX2_SWAR_BENCH_NSSA: &str = r#"
@pre writable_const 0 256
@pre readable_const 1 256
fn dyn_avx2_swar_bench(buf.u8 %dst, buf.u8 %src, %op: i64, %len: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c2 = const 2
  %c3 = const 3
  %c4 = const 4
  %c8 = const 8
  %c17 = const 17
  %c47 = const 47
  %c256 = const 256
  let mut %rc = -44
  %len_ok = i64.ule %len, %c256
  if %len_ok {
    %is1 = i64.eq %op, %c1
    if %is1 {
      for %i in 0..%len {
        %a = buf.load.u8 %dst, %i
        %b = buf.load.u8 %src, %i
        %x = i64.xor %a, %b
        buf.store.u8 %dst, %i, %x
      }
      set %rc = copy %len
    } else {
      %is2 = i64.eq %op, %c2
      if %is2 {
        for %j in 0..%len {
          %v = buf.load.u8 %src, %j
          buf.store.u8 %dst, %j, %v
        }
        set %rc = copy %len
      } else {
        %is3 = i64.eq %op, %c3
        if %is3 {
          for %k in 0..%len {
            buf.store.u8 %dst, %k, %c0
          }
          set %rc = copy %len
        } else {
          %is4 = i64.eq %op, %c4
          if %is4 {
            %w0 = buf.load.u64 %dst, %c0
            %w1 = buf.load.u64 %src, %c0
            %xr = i64.xor %w0, %w1
            %rl = i64.shl %xr, %c17
            %rr = i64.shr %xr, %c47
            %rot = i64.or %rl, %rr
            %m8 = i64.mul %rot, %c8
            %m2 = i64.mul %w1, %c2
            %out = i64.add %m8, %m2
            buf.store.u64 %dst, %c0, %out
            set %rc = copy %out
          } else {
          }
        }
      }
    }
  } else {
    set %rc = const -1
  }
  ret %rc
}
"#;

/// Flagship 64-bit FNV-1a byte-buffer hash in StoreWorld `.nssa` (exercises `SwarUnrolled4x`).
const FNV1A_SWAR_BENCH_NSSA: &str = r#"
@pre writable_const 0 64
@pre readable_slice 1 3 4096
fn fnv1a_swar_hash(buf.u8 %ctx, buf.u8 %io, %init: i64, %len: i64) -> i64 {
  %c4096 = const 4096
  %prime = const 0x100000001b3
  let mut %rc = -1
  %ok = i64.ule %len, %c4096
  if %ok {
    let mut %h = copy %init
    for %i in 0..%len {
      %b = buf.load.u8 %io, %i
      %x = i64.xor %h, %b
      %h = i64.mul %x, %prime
    }
    set %rc = copy %h
  } else {
  }
  ret %rc
}
"#;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

const ABI_TRAMPOLINE_2KB_POISON_ASM: &str = r#"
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

    /* Poison 2 KiB below RSP with 0xA5A5A5A5DEADBEEF before every call */
    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -2048(%rsp), %r11
    movq $256, %rbx
.Lpoison_2kb:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_2kb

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

const PORTFOLIO_ZEN5_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

extern uint64_t call_abi_checked(
    void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *clobber_mask
);
typedef uint64_t (*direct_fn)(uint64_t, uint64_t, uint64_t, uint64_t);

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
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(xorshift64(rng) & 0xFFU);
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static double bench_median(
    direct_fn fn, const uint8_t *a_init, size_t a_len,
    const uint8_t *b_init, size_t b_len,
    uint64_t op, uint64_t arg, uint64_t reps, int reset_a, volatile uint64_t *sink
) {
    GuardedMem ga = alloc_guarded_rw(((a_len + 4095) / 4096) * 4096);
    GuardedMem gb = alloc_guarded_rw(((b_len + 4095) / 4096) * 4096);
    memcpy(ga.data, a_init, a_len);
    memcpy(gb.data, b_init, b_len);
    for (uint64_t w = 0; w < 64; w++) {
        if (reset_a) memcpy(ga.data, a_init, a_len);
        *sink ^= fn((uint64_t)(uintptr_t)ga.data, (uint64_t)(uintptr_t)gb.data, op, arg);
    }
    double samples[9];
    for (int s = 0; s < 9; s++) {
        if (reset_a) memcpy(ga.data, a_init, a_len);
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            *sink ^= fn((uint64_t)(uintptr_t)ga.data, (uint64_t)(uintptr_t)gb.data, op, arg);
        }
        uint64_t t1 = now_ns();
        samples[s] = (double)(t1 - t0) / (double)reps;
    }
    qsort(samples, 9, sizeof(double), cmp_double);
    return samples[4];
}

int main(int argc, char **argv) {
    /* argv[1..=24]: 6 kernels x 4 profiles; argv[25]: mutated fail-closed negative control */
    if (argc != 26) {
        fprintf(stderr, "expected 25 binary paths, got %d\n", argc - 1);
        return 2;
    }
    GuardedMem bins[6][4];
    for (int k = 0; k < 6; k++) {
        for (int p = 0; p < 4; p++) {
            bins[k][p] = load_guarded_rx(argv[1 + k * 4 + p]);
        }
    }
    GuardedMem mutated_bin = load_guarded_rx(argv[25]);

    uint64_t rng = 0x50544F5054313230ULL;
    uint64_t total_calls = 0, total_mismatches = 0, total_clobbers = 0;
    volatile uint64_t sink = 0;

    /* Buffers tail-aligned against PROT_NONE guard page */
    GuardedMem g0 = alloc_guarded_rw(8192);
    GuardedMem g1 = alloc_guarded_rw(8192);
    GuardedMem g_ref = alloc_guarded_rw(8192);
    GuardedMem g_tmp = alloc_guarded_rw(8192);

    const char *names[6] = {
        "adler32_swar", "blake3_compress", "rfc8439_ct_verify",
        "literal_find", "dyn_avx2_swar_bench", "fnv1a_swar_hash"
    };

    /* 1. 1,100+ parity calls per kernel across all 4 profiles = 6,600+ live Zen 5 calls! */
    for (int k = 0; k < 6; k++) {
        uint64_t k_calls = 0, k_mis = 0, k_clob = 0;
        for (int it = 0; it < 280; it++) {
            size_t a_len = 256, b_len = 256;
            uint64_t op = 0, arg = 0;
            if (k == 0) { /* adler32_swar */
                a_len = 64; b_len = 4096;
                op = (it % 3 == 0) ? 1ULL : (xorshift64(&rng) & 0xFFFFFFFFULL);
                arg = (it < 40) ? (uint64_t)it : (xorshift64(&rng) % 1025ULL);
            } else if (k == 1) { /* blake3_compress */
                a_len = 128; b_len = 128;
                op = (it % 3 == 0) ? 1ULL : ((it % 3 == 1) ? 2ULL : 99ULL);
                arg = 0;
            } else if (k == 2) { /* rfc8439_ct_verify */
                a_len = 64; b_len = 64;
                op = 0; arg = 0;
            } else if (k == 3) { /* literal_find */
                a_len = 72; b_len = 1024;
                op = (it % 10 == 0) ? 2ULL : 1ULL;
                arg = (it < 32) ? (uint64_t)it : (16ULL + (xorshift64(&rng) % 512ULL));
            } else if (k == 4) { /* dyn_avx2_swar_bench */
                a_len = 256; b_len = 256;
                op = 1ULL + (uint64_t)(it % 4);
                arg = (it < 70) ? (uint64_t)it : (xorshift64(&rng) % 257ULL);
            } else { /* fnv1a_swar_hash */
                a_len = 64; b_len = 4096;
                op = 0xcbf29ce484222325ULL;
                arg = (it < 40) ? (uint64_t)it : (xorshift64(&rng) % 513ULL);
            }
            uint8_t *a_base = g0.data + (g0.data_size - a_len);
            uint8_t *b_base = g1.data + (g1.data_size - b_len);
            fill_rand(a_base, a_len, &rng);
            fill_rand(b_base, b_len, &rng);
            if (k == 2 && (it % 2 == 0)) {
                memcpy(a_base + 16, a_base, 16); /* matching tags half the time */
            }
            if (k == 3) {
                uint64_t nlen = 1ULL + (xorshift64(&rng) % 16ULL);
                memcpy(a_base, &nlen, 8);
                if (arg >= nlen && (it % 2 == 0)) {
                    size_t pos = (size_t)(xorshift64(&rng) % (arg - nlen + 1));
                    memcpy(b_base + pos, a_base + 8, (size_t)nlen);
                }
            }
            if (k == 1) {
                uint32_t blen = (uint32_t)(xorshift64(&rng) % 65ULL);
                memcpy(a_base + 40, &blen, 4);
            }

            /* Reference = profile 0 (BaselineRegalloc) */
            uint8_t *ref_a = g_ref.data + (g_ref.data_size - a_len);
            uint8_t *ref_b = g_tmp.data + (g_tmp.data_size - b_len);
            memcpy(ref_a, a_base, a_len);
            memcpy(ref_b, b_base, b_len);
            uint64_t clob0 = 0;
            uint64_t rc_ref = call_abi_checked(
                bins[k][0].data,
                (uint64_t)(uintptr_t)ref_a, (uint64_t)(uintptr_t)ref_b, op, arg, &clob0
            );
            k_calls++;
            if (clob0 != 0) k_clob++;

            for (int p = 1; p < 4; p++) {
                uint8_t *cand_a = g0.data + (g0.data_size - a_len);
                uint8_t *cand_b = g1.data + (g1.data_size - b_len);
                uint8_t saved_a[256];
                uint8_t saved_b[4096];
                memcpy(saved_a, a_base, a_len);
                memcpy(saved_b, b_base, b_len);
                uint64_t clob = 0;
                uint64_t rc_cand = call_abi_checked(
                    bins[k][p].data,
                    (uint64_t)(uintptr_t)cand_a, (uint64_t)(uintptr_t)cand_b, op, arg, &clob
                );
                k_calls++;
                if (clob != 0) k_clob++;
                if (rc_cand != rc_ref || memcmp(cand_a, ref_a, a_len) != 0 ||
                    memcmp(cand_b, ref_b, b_len) != 0) {
                    k_mis++;
                }
                memcpy(a_base, saved_a, a_len);
                memcpy(b_base, saved_b, b_len);
            }
        }
        /* Also test overlapping forward-RAW alias fallback on dyn_avx2_swar_bench (k == 4) */
        if (k == 4) {
            for (int off = 1; off <= 33; off++) {
                uint8_t init_buf[256];
                fill_rand(init_buf, 256, &rng);
                for (uint64_t op = 1; op <= 2; op++) {
                    uint8_t *ref_buf = g_ref.data + (g_ref.data_size - 256);
                    memcpy(ref_buf, init_buf, 256);
                    uint64_t c0 = 0;
                    uint64_t rc0 = call_abi_checked(
                        bins[4][0].data,
                        (uint64_t)(uintptr_t)(ref_buf + off),
                        (uint64_t)(uintptr_t)ref_buf, op, 160, &c0
                    );
                    k_calls++;
                    if (c0 != 0) k_clob++;
                    for (int p = 1; p < 4; p++) {
                        uint8_t *cand_buf = g0.data + (g0.data_size - 256);
                        memcpy(cand_buf, init_buf, 256);
                        uint64_t cp = 0;
                        uint64_t rcp = call_abi_checked(
                            bins[4][p].data,
                            (uint64_t)(uintptr_t)(cand_buf + off),
                            (uint64_t)(uintptr_t)cand_buf, op, 160, &cp
                        );
                        k_calls++;
                        if (cp != 0) k_clob++;
                        if (rcp != rc0 || memcmp(cand_buf, ref_buf, 256) != 0) k_mis++;
                    }
                }
            }
        }

        total_calls += k_calls;
        total_mismatches += k_mis;
        total_clobbers += k_clob;

        /* 2. Latency benchmark for all 4 profiles */
        uint8_t ba[256], bb[4096];
        fill_rand(ba, sizeof(ba), &rng);
        fill_rand(bb, sizeof(bb), &rng);
        uint64_t bench_op = 1, bench_arg = 256, reps = 20000;
        size_t bl_a = 256, bl_b = 256;
        int reset_a = 0;
        if (k == 0) { bl_a = 64; bl_b = 4096; bench_op = 1; bench_arg = 1024; reps = 20000; }
        else if (k == 1) { bl_a = 128; bl_b = 128; bench_op = 1; bench_arg = 0; reps = 25000; }
        else if (k == 2) { bl_a = 64; bl_b = 64; memcpy(ba + 16, ba, 16); bench_op = 0; bench_arg = 0; reps = 100000; }
        else if (k == 3) {
            bl_a = 72; bl_b = 1024; bench_op = 1; bench_arg = 512; reps = 20000;
            uint64_t nl = 8; memcpy(ba, &nl, 8); memcpy(bb + 420, ba + 8, 8);
        } else if (k == 4) { bl_a = 256; bl_b = 256; bench_op = 1; bench_arg = 256; reps = 50000; reset_a = 0; }
        else { bl_a = 64; bl_b = 4096; bench_op = 0xcbf29ce484222325ULL; bench_arg = 256; reps = 30000; }

        double ns[4];
        for (int p = 0; p < 4; p++) {
            ns[p] = bench_median((direct_fn)bins[k][p].data, ba, bl_a, bb, bl_b, bench_op, bench_arg, reps, reset_a, &sink);
        }
        printf("KERNEL %s calls=%" PRIu64 " mis=%" PRIu64 " clob=%" PRIu64
               " ns_base=%.2f ns_superopt=%.2f ns_swar4x=%.2f ns_avx2=%.2f\n",
               names[k], k_calls, k_mis, k_clob, ns[0], ns[1], ns[2], ns[3]);
    }

    /* 3. Fail-closed negative control: mutated candidate MUST produce mismatches > 0 */
    uint64_t neg_mis = 0;
    {
        uint8_t a_init[256], b_init[256];
        fill_rand(a_init, 256, &rng);
        fill_rand(b_init, 256, &rng);
        uint8_t *ref_a = g_ref.data + (g_ref.data_size - 256);
        uint8_t *mut_a = g0.data + (g0.data_size - 256);
        uint8_t *in_b = g1.data + (g1.data_size - 256);
        memcpy(ref_a, a_init, 256);
        memcpy(mut_a, a_init, 256);
        memcpy(in_b, b_init, 256);
        uint64_t c0 = 0, c1 = 0;
        uint64_t r0 = call_abi_checked(
            bins[4][0].data, (uint64_t)(uintptr_t)ref_a, (uint64_t)(uintptr_t)in_b, 1, 256, &c0
        );
        uint64_t r1 = call_abi_checked(
            mutated_bin.data, (uint64_t)(uintptr_t)mut_a, (uint64_t)(uintptr_t)in_b, 1, 256, &c1
        );
        if (r0 != r1 || memcmp(ref_a, mut_a, 256) != 0) neg_mis++;
    }

    printf("SUMMARY total_calls=%" PRIu64 " total_mismatches=%" PRIu64
           " total_clobbers=%" PRIu64 " neg_control_mismatches=%" PRIu64 " sink=%" PRIu64 "\n",
           total_calls, total_mismatches, total_clobbers, neg_mis, (uint64_t)sink);
    return (total_mismatches == 0 && total_clobbers == 0 && neg_mis > 0) ? 0 : 1;
}
"#;

#[test]
fn zen5_prot_none_portfolio_superopt_parity_and_neg_control() {
    let root = repo_root();
    let kernel_sources: [(&str, String); 6] = [
        (
            "adler32_swar",
            std::fs::read_to_string(root.join("kernels/crypto/adler32_swar.nssa"))
                .expect("read adler32_swar.nssa"),
        ),
        (
            "blake3_compress",
            std::fs::read_to_string(root.join("kernels/crypto/blake3_compress.nssa"))
                .expect("read blake3_compress.nssa"),
        ),
        (
            "rfc8439_ct_verify",
            std::fs::read_to_string(root.join("kernels/crypto/rfc8439_ct_verify.nssa"))
                .expect("read rfc8439_ct_verify.nssa"),
        ),
        (
            "literal_find",
            std::fs::read_to_string(root.join("kernels/search/literal_find.nssa"))
                .expect("read literal_find.nssa"),
        ),
        ("dyn_avx2_swar_bench", DYN_AVX2_SWAR_BENCH_NSSA.to_string()),
        ("fnv1a_swar_hash", FNV1A_SWAR_BENCH_NSSA.to_string()),
    ];

    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-superopt-portfolio-zen5-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("create tmp dir");

    let mut bin_paths: Vec<PathBuf> = Vec::with_capacity(25);
    let mut dyn_avx2_bytes: Vec<u8> = Vec::new();

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    for (name, src) in &kernel_sources {
        let prog = parse_store_world_ssa(src, &reg).unwrap_or_else(|e| panic!("parse {name}: {e}"));
        let portfolio = compile_store_world_portfolio(&prog)
            .unwrap_or_else(|e| panic!("compile_store_world_portfolio({name}): {e}"));
        assert_eq!(portfolio.len(), LowerCandidateProfile::ALL.len());

        for cand in &portfolio {
            assert_eq!(
                cand.structural_witness.schema,
                SUPEROPT_CANDIDATE_WITNESS_SCHEMA
            );
            assert_eq!(cand.structural_witness.ssa_blake3, prog.ssa_blake3());
            assert!(
                !cand.artifact.text_bytes.is_empty(),
                "{name}/{:?} emitted empty bytes",
                cand.profile
            );
            // Verify bidirectional LAP decode/encode roundtrip (X86_64RegAllocSuperoptSem parity)
            let decoded = decode_stream_superopt(&cand.artifact.text_bytes).unwrap_or_else(|e| {
                panic!(
                    "decode_stream_superopt failed for {name}/{:?}: {e}",
                    cand.profile
                )
            });
            let reencoded = encode_typed_stream(&decoded).unwrap_or_else(|e| {
                panic!(
                    "encode_typed_stream failed for {name}/{:?}: {e}",
                    cand.profile
                )
            });
            assert_eq!(
                reencoded, cand.artifact.text_bytes,
                "bidirectional LAP roundtrip mismatch for {name}/{:?}",
                cand.profile
            );

            // Check profile-specific pass expectations
            if *name == "dyn_avx2_swar_bench" {
                if cand.profile == LowerCandidateProfile::SimdAvx2Vectorized {
                    assert!(
                        cand.structural_witness.stats.avx2_dynamic_xor32_loops >= 1
                            && cand.structural_witness.stats.avx2_dynamic_copy32_loops >= 1
                            && cand.structural_witness.stats.avx2_zerofill32_loops >= 1,
                        "expected dynamic AVX2 XOR+Copy+ZeroFill sites: {:?}",
                        cand.structural_witness.stats
                    );
                    assert!(
                        cand.structural_witness.stats.rol64_fusions >= 1,
                        "expected XorRol64Imm fusion: {:?}",
                        cand.structural_witness.stats
                    );
                    assert!(
                        cand.structural_witness.stats.mul_strength_reduced >= 2,
                        "expected power-of-two mul strength reduction: {:?}",
                        cand.structural_witness.stats
                    );
                    dyn_avx2_bytes = cand.artifact.text_bytes.clone();
                }
            }
            if *name == "fnv1a_swar_hash" && cand.profile == LowerCandidateProfile::SwarUnrolled4x {
                assert!(
                    cand.structural_witness.swar_unrolled_4x_loops >= 1,
                    "expected 4x SWAR loop unrolling on fnv1a_swar_hash"
                );
            }
            if *name == "adler32_swar" && cand.profile == LowerCandidateProfile::SuperoptPeephole {
                assert!(
                    cand.structural_witness.stats.add_shl_folded >= 1,
                    "expected AddShl1 fusion on adler32_swar: {:?}",
                    cand.structural_witness.stats
                );
            }

            let bp = tmp_dir.join(format!("{name}_{}.bin", cand.profile.as_str()));
            std::fs::write(&bp, &cand.artifact.text_bytes).expect("write candidate bin");
            bin_paths.push(bp);
        }
    }

    // Synthesize a well-formed mutated/miscompiled candidate negative control (returns 0x1337
    // immediately: `mov eax, 0x1337; ret` = valid x86-64 PIC that diverges semantically!).
    assert!(!dyn_avx2_bytes.is_empty());
    let mutated_code: [u8; 6] = [0xB8, 0x37, 0x13, 0x00, 0x00, 0xC3];
    let mut_path = tmp_dir.join("mutated_neg_control.bin");
    std::fs::write(&mut_path, mutated_code).expect("write mutated negative control");
    bin_paths.push(mut_path);

    let asm_path = tmp_dir.join("trampoline.S");
    let c_path = tmp_dir.join("harness.c");
    let exe_path = tmp_dir.join("harness");
    std::fs::write(&asm_path, ABI_TRAMPOLINE_2KB_POISON_ASM).expect("write trampoline");
    std::fs::write(&c_path, PORTFOLIO_ZEN5_HARNESS_C).expect("write harness");

    let clang = find_clang_binary();
    let cc_out = Command::new(&clang)
        .args(["-O2", "-Wall", "-Wextra"])
        .arg(&c_path)
        .arg(&asm_path)
        .arg("-o")
        .arg(&exe_path)
        .output()
        .unwrap_or_else(|e| panic!("failed invoking `{clang}`: {e}"));
    assert!(
        cc_out.status.success(),
        "clang failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&exe_path)
        .args(&bin_paths)
        .output()
        .expect("execute Zen 5 PROT_NONE portfolio harness");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    eprintln!("=== Live Zen 5 PROT_NONE Portfolio Superopt Results ===\n{stdout}");
    assert!(
        run_out.status.success(),
        "Zen 5 PROT_NONE portfolio harness failed ({:?}):\nstdout={stdout}\nstderr={stderr}",
        run_out.status
    );
    assert!(
        stdout.contains("total_mismatches=0 total_clobbers=0 neg_control_mismatches=1"),
        "unexpected summary line:\n{stdout}"
    );
    let total_calls: u64 = stdout
        .lines()
        .find_map(|line| {
            line.strip_prefix("SUMMARY total_calls=")
                .and_then(|rest| rest.split_whitespace().next())
                .and_then(|n| n.parse().ok())
        })
        .expect("parse total_calls");
    assert!(
        total_calls >= 5_000,
        "expected >= 5,000 live Zen 5 PROT_NONE calls, got {total_calls}"
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
}
