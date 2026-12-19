//! Bench Suite 1 — Mechanically Converted `#![no_std]` Rust -> `.nssa` Native x86-64 Benchmark.
//!
//! Converts REAL Noble `#![no_std]` TCB core functions via `noble_nostd_to_nssa::convert_nostd_file`
//! and `compile_nssa_to_x86`:
//! - `crates/noble-pcc-elf-core/src/extent_math.rs`: `is_valid_pow2_align`, `half_open_ranges_disjoint`
//! - `crates/noble-pcc-elf-core/src/interval_math.rs`: `range_end_checked`, `compute_unverified_exec_bytes`
//! - `crates/noble-pcc-elf-core/src/tcb_parsers/nssa_parser_core.rs`: `strip_comment_end`, `validate_nssa_ident`
//! - `crates/noble-pcc-core/src/execd_slot_core.rs`: `digest32_eq_ct`
//!
//! Executes each converted x86-64 binary on `PROT_NONE`-flanked `RX` pages (`>= 200,000` calls per
//! kernel in a C11 `-O3 -march=native` harness with `NIX_ENFORCE_NO_NATIVE=0`) against the REAL
//! compiled Rust `-O3` functions from `noble_pcc_elf_core` / `noble_pcc_core`, proving 100%
//! bit-exact parity (`0` mismatches, `0` callee-saved/stack clobbers, `0` SIGSEGV).

use std::collections::BTreeMap;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use noble_nostd_to_nssa::{
    compile_nssa_to_x86, convert_nostd_file, ConvertOptions, FunctionConversionStatus,
    ReturnEncoding,
};
use noble_pcc_core::execd_slot_core::digest32_eq_ct;
use noble_pcc_elf_core::extent_math::{half_open_ranges_disjoint, is_valid_pow2_align};
use noble_pcc_elf_core::interval_math::{compute_unverified_exec_bytes, range_end_checked};
use noble_pcc_elf_core::tcb_parsers::nssa_parser_core::{strip_comment_end, validate_nssa_ident};
use serde::{Deserialize, Serialize};

use crate::{probe_c_compiler, BenchSuiteError, TempDirGuard};

/// Minimum live benchmark calls per kernel required by Suite 1.
pub const MIN_NOSTD_BENCH_CALLS: u64 = 200_000;

/// Default live benchmark calls per kernel (`250,000 >= 200,000`).
pub const DEFAULT_NOSTD_BENCH_CALLS: u64 = 250_000;

/// Number of deterministic corpus vectors per kernel (power of two for fast masking).
const CORPUS_PER_KERNEL: usize = 256;

/// Configuration for Bench Suite 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NostdBenchConfig {
    pub calls_per_kernel: u64,
}

impl NostdBenchConfig {
    pub const fn full() -> Self {
        Self {
            calls_per_kernel: DEFAULT_NOSTD_BENCH_CALLS,
        }
    }
}

/// Per-kernel benchmark & bit-exact parity result for Suite 1.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NostdKernelBenchEntry {
    pub fn_name: String,
    pub source_file: String,
    pub ssa_blake3: String,
    pub x86_code_bytes: usize,
    pub x86_blake3: String,
    pub static_stack_bound_bytes: usize,
    pub parity_vectors: u64,
    pub mismatches: u64,
    pub clobbers: u64,
    pub bench_calls: u64,
    pub nssa_ns_per_call: f64,
    pub nssa_mcalls_per_sec: f64,
    pub rust_ns_per_call: f64,
    pub rust_mcalls_per_sec: f64,
    pub nssa_vs_rust_ratio: f64,
    pub checksum_u64: u64,
    pub parity_ok: bool,
}

/// Complete Bench Suite 1 report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NostdBenchReport {
    pub calls_per_kernel: u64,
    pub total_kernels: usize,
    pub total_parity_vectors: u64,
    pub total_mismatches: u64,
    pub total_clobbers: u64,
    pub total_x86_code_bytes: usize,
    pub parity_passed: bool,
    pub kernels: Vec<NostdKernelBenchEntry>,
}

/// Real Noble `#![no_std]` core targets across 4 production files (7 real `pub fn`s).
const TARGET_FILES: &[(&str, &[&str])] = &[
    (
        "crates/noble-pcc-elf-core/src/extent_math.rs",
        &["is_valid_pow2_align", "half_open_ranges_disjoint"],
    ),
    (
        "crates/noble-pcc-elf-core/src/interval_math.rs",
        &["range_end_checked", "compute_unverified_exec_bytes"],
    ),
    (
        "crates/noble-pcc-elf-core/src/tcb_parsers/nssa_parser_core.rs",
        &["strip_comment_end", "validate_nssa_ident"],
    ),
    (
        "crates/noble-pcc-core/src/execd_slot_core.rs",
        &["digest32_eq_ct"],
    ),
];

/// Deterministic xorshift64* PRNG for reproducible benchmark datasets.
struct DetRng(u64);

impl DetRng {
    const fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn next_u62(&mut self) -> u64 {
        self.next_u64() & ((1u64 << 62) - 1)
    }
}

/// System V AMD64 ABI trampoline checking all 6 callee-saved GPRs, `%rsp`,
/// pre-poisoning 8 KiB below `%rsp` with `0xA5A5A5A5DEADBEEF`, and verifying
/// the untouched poison region below `-(static_stack_bound + 128)`.
const TRAMPOLINE_ASM: &str = r#"
.text
.globl call_nssa4_abi_checked
.type call_nssa4_abi_checked, @function
call_nssa4_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -8192(%rsp), %r11
    movq $1024, %rbx
.Lbench_poison_fill:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lbench_poison_fill

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r11
    movq 0(%r11), %r10
    movq 8(%r11), %rdi
    movq 16(%r11), %rsi
    movq 24(%r11), %rdx
    movq 32(%r11), %rcx
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je 1f
    orq $1, %rcx
1:  movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je 2f
    orq $2, %rcx
2:  movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je 3f
    orq $4, %rcx
3:  movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je 4f
    orq $8, %rcx
4:  movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je 5f
    orq $16, %rcx
5:  movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je 6f
    orq $32, %rcx
6:  cmpq 8(%rsp), %rsp
    je 7f
    orq $64, %rcx
7:
    movq 0(%rsp), %r10
    movq 40(%r10), %rbx
    movabsq $0xA5A5A5A5DEADBEEF, %rdx
    leaq -8192(%rsp), %r11
    testq %rbx, %rbx
    jz .Lbench_poison_done
.Lbench_poison_check:
    cmpq %rdx, (%r11)
    je 8f
    orq $256, %rcx
8:
    addq $8, %r11
    decq %rbx
    jnz .Lbench_poison_check
.Lbench_poison_done:

    movq 0(%rsp), %r11
    movq %rcx, 48(%r11)
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_nssa4_abi_checked, .-call_nssa4_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

/// C11 guarded parity & throughput harness compiled with `-O3 -march=native`
/// (`NIX_ENFORCE_NO_NATIVE=0`).
const NOSTD_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef struct {
    void *fn;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
    uint64_t guard_qwords;
    uint64_t clobber;
} NssaCallArgs;

extern int64_t call_nssa4_abi_checked(NssaCallArgs *args);

typedef int64_t (*nssa4_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t);

typedef struct {
    void *code;
    uint8_t *base;
    size_t total_sz;
    uint64_t guard_qwords;
    char name[128];
} ExecSlot;

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} GuardBuf;

typedef struct {
    uint32_t kind;
    uint32_t b0_len;
    uint32_t b1_len;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
    int64_t expected;
    uint8_t b0[64];
    uint8_t b1[64];
} BenchVec;

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static ExecSlot load_exec_guarded(const char *name, const char *path, uint64_t static_stack_bound) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    size_t sz = (size_t)n;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_sz = ((sz + page - 1) / page) * page;
    size_t total_sz = code_sz + 2 * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap exec"); exit(2); }
    uint8_t *code = base + page;
    if (mprotect(code, code_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    if (fread(code, 1, sz, f) != sz) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(code, code_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    uint64_t margin = static_stack_bound + 128ULL;
    uint64_t gq = (margin < 8192ULL) ? ((8192ULL - margin) / 8ULL) : 0ULL;
    ExecSlot s;
    memset(&s, 0, sizeof(s));
    s.code = code;
    s.base = base;
    s.total_sz = total_sz;
    s.guard_qwords = gq;
    strncpy(s.name, name, sizeof(s.name) - 1);
    return s;
}

static GuardBuf guard_alloc_pages(size_t num_pages) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t payload_sz = num_pages * page;
    size_t total_sz = payload_sz + 2 * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap guard"); exit(2); }
    uint8_t *payload = base + page;
    if (mprotect(payload, payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    GuardBuf g = { base, payload, total_sz, payload_sz };
    return g;
}

static uint8_t *stage_ro_right_aligned(GuardBuf g, const uint8_t *src, size_t len) {
    if (len > g.payload_sz) { fprintf(stderr, "buf too large %zu\n", len); exit(2); }
    if (mprotect(g.payload, g.payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    memset(g.payload, 0xCC, g.payload_sz);
    uint8_t *ptr = g.payload + (g.payload_sz - len);
    if (len > 0) memcpy(ptr, src, len);
    if (mprotect(g.payload, g.payload_sz, PROT_READ) != 0) { perror("mprotect RO"); exit(2); }
    return ptr;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s <manifest.txt> <vectors.bin> <bench_calls>\n", argv[0]);
        return 2;
    }
    uint64_t bench_calls = strtoull(argv[3], NULL, 10);
    if (bench_calls < 200000ULL) {
        fprintf(stderr, "bench_calls must be >= 200000\n");
        return 2;
    }

    FILE *mf = fopen(argv[1], "r");
    if (!mf) { perror("open manifest"); return 2; }
    ExecSlot slots[16];
    size_t n_slots = 0;
    char line[512];
    while (fgets(line, sizeof(line), mf)) {
        char name[128];
        char path[384];
        uint64_t sb = 0;
        if (sscanf(line, "%127s %" SCNu64 " %383s", name, &sb, path) == 3) {
            if (n_slots >= 16) { fprintf(stderr, "too many slots\n"); return 2; }
            slots[n_slots++] = load_exec_guarded(name, path, sb);
        }
    }
    fclose(mf);

    BenchVec *corpus = calloc(n_slots * 256, sizeof(BenchVec));
    size_t counts[16];
    memset(counts, 0, sizeof(counts));
    if (!corpus) { perror("calloc corpus"); return 2; }

    FILE *vf = fopen(argv[2], "rb");
    if (!vf) { perror("open vectors"); return 2; }
    for (;;) {
        uint32_t hdr[4];
        if (fread(hdr, sizeof(uint32_t), 4, vf) != 4) break;
        uint64_t words[5];
        if (fread(words, sizeof(uint64_t), 5, vf) != 5) { fprintf(stderr, "trunc words\n"); return 2; }
        uint32_t fn_idx = hdr[0];
        uint32_t kind = hdr[1];
        uint32_t b0_len = hdr[2];
        uint32_t b1_len = hdr[3];
        if (fn_idx >= n_slots || counts[fn_idx] >= 256 || b0_len > 64 || b1_len > 64) {
            fprintf(stderr, "bad vector hdr\n");
            return 2;
        }
        BenchVec *v = &corpus[fn_idx * 256 + counts[fn_idx]];
        v->kind = kind;
        v->b0_len = b0_len;
        v->b1_len = b1_len;
        v->a0 = words[0];
        v->a1 = words[1];
        v->a2 = words[2];
        v->a3 = words[3];
        v->expected = (int64_t)words[4];
        if (b0_len > 0 && fread(v->b0, 1, b0_len, vf) != b0_len) { fprintf(stderr, "trunc b0\n"); return 2; }
        if (b1_len > 0 && fread(v->b1, 1, b1_len, vf) != b1_len) { fprintf(stderr, "trunc b1\n"); return 2; }
        counts[fn_idx]++;
    }
    fclose(vf);

    GuardBuf g0 = guard_alloc_pages(1);
    GuardBuf g1 = guard_alloc_pages(1);
    /* Contiguous RO slab (flanked by PROT_NONE pages) for hot benchmark loops. */
    GuardBuf bench_slab0 = guard_alloc_pages(4); /* 16 KiB */
    GuardBuf bench_slab1 = guard_alloc_pages(4); /* 16 KiB */

    for (size_t fi = 0; fi < n_slots; ++fi) {
        size_t nv = counts[fi];
        if (nv != 256) {
            fprintf(stderr, "expected 256 vectors for %s, got %zu\n", slots[fi].name, nv);
            return 2;
        }

        /* Phase A: ABI-checked + 8 KiB stack-poisoned + right-aligned PROT_NONE parity check. */
        uint64_t mismatches = 0;
        uint64_t clobbers = 0;
        for (size_t vi = 0; vi < nv; ++vi) {
            BenchVec *v = &corpus[fi * 256 + vi];
            uint64_t a0 = v->a0;
            uint64_t a1 = v->a1;
            uint64_t a2 = v->a2;
            uint64_t a3 = v->a3;
            if (v->kind == 1) {
                uint8_t *p0 = stage_ro_right_aligned(g0, v->b0, v->b0_len);
                a0 = (uint64_t)(uintptr_t)p0;
                a1 = (uint64_t)v->b0_len;
            } else if (v->kind == 2) {
                uint8_t *p0 = stage_ro_right_aligned(g0, v->b0, v->b0_len);
                uint8_t *p1 = stage_ro_right_aligned(g1, v->b1, v->b1_len);
                a0 = (uint64_t)(uintptr_t)p0;
                a1 = (uint64_t)(uintptr_t)p1;
            }
            NssaCallArgs args = { slots[fi].code, a0, a1, a2, a3, slots[fi].guard_qwords, 0 };
            int64_t got = call_nssa4_abi_checked(&args);
            if (args.clobber != 0) clobbers++;
            if (got != v->expected) mismatches++;
        }

        /* Stage all 256 vector buffers into PROT_NONE-flanked RO slabs (64 B stride). */
        if (mprotect(bench_slab0.payload, bench_slab0.payload_sz, PROT_READ | PROT_WRITE) != 0) return 2;
        if (mprotect(bench_slab1.payload, bench_slab1.payload_sz, PROT_READ | PROT_WRITE) != 0) return 2;
        memset(bench_slab0.payload, 0, bench_slab0.payload_sz);
        memset(bench_slab1.payload, 0, bench_slab1.payload_sz);
        uint64_t call_a0[256], call_a1[256], call_a2[256], call_a3[256];
        for (size_t vi = 0; vi < 256; ++vi) {
            BenchVec *v = &corpus[fi * 256 + vi];
            if (v->kind == 1) {
                uint8_t *p0 = bench_slab0.payload + vi * 64;
                if (v->b0_len > 0) memcpy(p0, v->b0, v->b0_len);
                call_a0[vi] = (uint64_t)(uintptr_t)p0;
                call_a1[vi] = (uint64_t)v->b0_len;
                call_a2[vi] = 0;
                call_a3[vi] = 0;
            } else if (v->kind == 2) {
                uint8_t *p0 = bench_slab0.payload + vi * 64;
                uint8_t *p1 = bench_slab1.payload + vi * 64;
                if (v->b0_len > 0) memcpy(p0, v->b0, v->b0_len);
                if (v->b1_len > 0) memcpy(p1, v->b1, v->b1_len);
                call_a0[vi] = (uint64_t)(uintptr_t)p0;
                call_a1[vi] = (uint64_t)(uintptr_t)p1;
                call_a2[vi] = 0;
                call_a3[vi] = 0;
            } else {
                call_a0[vi] = v->a0;
                call_a1[vi] = v->a1;
                call_a2[vi] = v->a2;
                call_a3[vi] = v->a3;
            }
        }
        if (mprotect(bench_slab0.payload, bench_slab0.payload_sz, PROT_READ) != 0) return 2;
        if (mprotect(bench_slab1.payload, bench_slab1.payload_sz, PROT_READ) != 0) return 2;

        /* Phase B: Warmed >= 200,000-call microbenchmark directly on PROT_NONE-flanked RX page. */
        nssa4_fn_t f = (nssa4_fn_t)slots[fi].code;
        volatile uint64_t warm_sink = 0;
        for (uint64_t w = 0; w < 8192; ++w) {
            size_t idx = (size_t)(w & 255ULL);
            warm_sink ^= (uint64_t)f(call_a0[idx], call_a1[idx], call_a2[idx], call_a3[idx]);
        }

        uint64_t acc = 0;
        uint64_t t0 = now_ns();
        for (uint64_t it = 0; it < bench_calls; ++it) {
            size_t idx = (size_t)(it & 255ULL);
            uint64_t r = (uint64_t)f(call_a0[idx], call_a1[idx], call_a2[idx], call_a3[idx]);
            acc = (acc * 1315423911ULL) ^ (r + it);
        }
        uint64_t dt_ns = now_ns() - t0;
        if (dt_ns == 0) dt_ns = 1;
        double ns_per_call = (double)dt_ns / (double)bench_calls;
        double mcalls_s = ((double)bench_calls / (double)dt_ns) * 1000.0;

        printf("KERNEL %s %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %.6f %.6f %" PRIu64 "\n",
            slots[fi].name, (uint64_t)nv, mismatches, clobbers, bench_calls,
            ns_per_call, mcalls_s, acc);
    }

    free(corpus);
    for (size_t i = 0; i < n_slots; ++i) munmap(slots[i].base, slots[i].total_sz);
    munmap(g0.base, g0.total_sz);
    munmap(g1.base, g1.total_sz);
    munmap(bench_slab0.base, bench_slab0.total_sz);
    munmap(bench_slab1.base, bench_slab1.total_sz);
    return 0;
}
"#;

struct KernelCorpusItem {
    kind: u32,
    a0: u64,
    a1: u64,
    a2: u64,
    a3: u64,
    b0: Vec<u8>,
    b1: Vec<u8>,
    expected: i64,
}

fn encode_result_u64<E: std::fmt::Debug>(
    res: Result<u64, E>,
    err_codes: &BTreeMap<String, i64>,
) -> Result<i64, BenchSuiteError> {
    match res {
        Ok(v) => Ok(v as i64),
        Err(e) => {
            let key = format!("{e:?}");
            err_codes.get(&key).copied().ok_or_else(|| {
                BenchSuiteError::Parity(format!("missing error code mapping for `{key}`"))
            })
        }
    }
}

fn encode_result_unit<E: std::fmt::Debug>(
    res: Result<(), E>,
    err_codes: &BTreeMap<String, i64>,
) -> Result<i64, BenchSuiteError> {
    match res {
        Ok(()) => Ok(0),
        Err(e) => {
            let key = format!("{e:?}");
            err_codes.get(&key).copied().ok_or_else(|| {
                BenchSuiteError::Parity(format!("missing error code mapping for `{key}`"))
            })
        }
    }
}

fn build_corpus_for_fn(
    fn_name: &str,
    err_codes: Option<&BTreeMap<String, i64>>,
    rng: &mut DetRng,
) -> Result<Vec<KernelCorpusItem>, BenchSuiteError> {
    let mut items = Vec::with_capacity(CORPUS_PER_KERNEL);
    match fn_name {
        "is_valid_pow2_align" => {
            for i in 0..CORPUS_PER_KERNEL {
                let v = if i < 64 {
                    1u64 << (i as u32)
                } else if i < 128 {
                    (1u64 << ((i - 64) as u32)).wrapping_add(1)
                } else if i == 128 {
                    0
                } else {
                    rng.next_u64()
                };
                items.push(KernelCorpusItem {
                    kind: 0,
                    a0: v,
                    a1: 0,
                    a2: 0,
                    a3: 0,
                    b0: Vec::new(),
                    b1: Vec::new(),
                    expected: i64::from(is_valid_pow2_align(v)),
                });
            }
        }
        "half_open_ranges_disjoint" => {
            for _ in 0..CORPUS_PER_KERNEL {
                let a0 = rng.next_u64() & 0xffff;
                let a1 = a0.saturating_add(rng.next_u64() & 0xff);
                let b0 = rng.next_u64() & 0xffff;
                let b1 = b0.saturating_add(rng.next_u64() & 0xff);
                items.push(KernelCorpusItem {
                    kind: 0,
                    a0,
                    a1,
                    a2: b0,
                    a3: b1,
                    b0: Vec::new(),
                    b1: Vec::new(),
                    expected: i64::from(half_open_ranges_disjoint(a0, a1, b0, b1)),
                });
            }
        }
        "range_end_checked" => {
            for i in 0..CORPUS_PER_KERNEL {
                let (base, len) = if i % 4 == 0 {
                    (
                        u64::MAX - (rng.next_u64() & 0xff),
                        (rng.next_u64() & 0xfff) + 256,
                    )
                } else {
                    (rng.next_u62() >> 2, rng.next_u62() >> 2)
                };
                let exp = match range_end_checked(base, len) {
                    Some(v) => v as i64,
                    None => -1,
                };
                items.push(KernelCorpusItem {
                    kind: 0,
                    a0: base,
                    a1: len,
                    a2: 0,
                    a3: 0,
                    b0: Vec::new(),
                    b1: Vec::new(),
                    expected: exp,
                });
            }
        }
        "compute_unverified_exec_bytes" => {
            let ec = err_codes.ok_or_else(|| {
                BenchSuiteError::Parity(
                    "compute_unverified_exec_bytes missing ResultScalar error map".to_string(),
                )
            })?;
            for _ in 0..CORPUS_PER_KERNEL {
                let total = rng.next_u62();
                let verified = rng.next_u62();
                let exp = encode_result_u64(compute_unverified_exec_bytes(total, verified), ec)?;
                items.push(KernelCorpusItem {
                    kind: 0,
                    a0: total,
                    a1: verified,
                    a2: 0,
                    a3: 0,
                    b0: Vec::new(),
                    b1: Vec::new(),
                    expected: exp,
                });
            }
        }
        "strip_comment_end" => {
            let fixed: [&[u8]; 8] = [
                b"",
                b"/",
                b"//",
                b"abc // comment",
                b"abc / def / ghi",
                b"fn foo(%a: i64) // end",
                b"trailing/",
                b"trailing//",
            ];
            for s in fixed {
                items.push(KernelCorpusItem {
                    kind: 1,
                    a0: 0,
                    a1: s.len() as u64,
                    a2: 0,
                    a3: 0,
                    b0: s.to_vec(),
                    b1: Vec::new(),
                    expected: strip_comment_end(s) as i64,
                });
            }
            for _ in fixed.len()..CORPUS_PER_KERNEL {
                let len = (rng.next_u64() % 48) as usize;
                let mut buf = Vec::with_capacity(len);
                for _ in 0..len {
                    let r = rng.next_u64() % 10;
                    buf.push(if r < 3 { b'/' } else { b'a' + (r as u8) });
                }
                let exp = strip_comment_end(&buf) as i64;
                items.push(KernelCorpusItem {
                    kind: 1,
                    a0: 0,
                    a1: buf.len() as u64,
                    a2: 0,
                    a3: 0,
                    b0: buf,
                    b1: Vec::new(),
                    expected: exp,
                });
            }
        }
        "validate_nssa_ident" => {
            let ec = err_codes.ok_or_else(|| {
                BenchSuiteError::Parity(
                    "validate_nssa_ident missing ResultScalar error map".to_string(),
                )
            })?;
            let fixed: [&[u8]; 8] = [
                b"",
                b"0abc",
                b"_ok_123",
                b"FooBar99",
                b"bad-char",
                b"bad.dot",
                b"a",
                b"Z_09",
            ];
            for s in fixed {
                let exp = encode_result_unit(validate_nssa_ident(s), ec)?;
                items.push(KernelCorpusItem {
                    kind: 1,
                    a0: 0,
                    a1: s.len() as u64,
                    a2: 0,
                    a3: 0,
                    b0: s.to_vec(),
                    b1: Vec::new(),
                    expected: exp,
                });
            }
            for i in fixed.len()..CORPUS_PER_KERNEL {
                let len = (rng.next_u64() % 24) as usize;
                let mut buf = Vec::with_capacity(len);
                let alphabet = if i % 2 == 0 {
                    b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789".as_slice()
                } else {
                    b"abc0123456789_-.!@#/% ".as_slice()
                };
                for _ in 0..len {
                    buf.push(alphabet[(rng.next_u64() as usize) % alphabet.len()]);
                }
                let exp = encode_result_unit(validate_nssa_ident(&buf), ec)?;
                items.push(KernelCorpusItem {
                    kind: 1,
                    a0: 0,
                    a1: buf.len() as u64,
                    a2: 0,
                    a3: 0,
                    b0: buf,
                    b1: Vec::new(),
                    expected: exp,
                });
            }
        }
        "digest32_eq_ct" => {
            for i in 0..CORPUS_PER_KERNEL {
                let mut a = [0u8; 32];
                for byte in &mut a {
                    *byte = (rng.next_u64() & 0xff) as u8;
                }
                let mut b = a;
                if i % 2 == 1 {
                    let pos = i % 32;
                    b[pos] ^= 1u8 << (pos & 7);
                }
                let exp = i64::from(digest32_eq_ct(&a, &b));
                items.push(KernelCorpusItem {
                    kind: 2,
                    a0: 0,
                    a1: 0,
                    a2: 0,
                    a3: 0,
                    b0: a.to_vec(),
                    b1: b.to_vec(),
                    expected: exp,
                });
            }
        }
        other => {
            return Err(BenchSuiteError::Config(format!(
                "unsupported nostd benchmark target `{other}`"
            )));
        }
    }
    Ok(items)
}

/// Benchmark the REAL compiled Rust function (`noble_pcc_elf_core` / `noble_pcc_core`)
/// over the exact same 256-entry corpus for `bench_calls` iterations, returning
/// `(ns_per_call, mcalls_per_sec, checksum_u64)`.
fn bench_real_rust_fn(
    fn_name: &str,
    corpus: &[KernelCorpusItem],
    err_codes: Option<&BTreeMap<String, i64>>,
    bench_calls: u64,
) -> Result<(f64, f64, u64), BenchSuiteError> {
    if corpus.len() != CORPUS_PER_KERNEL {
        return Err(BenchSuiteError::Config(format!(
            "corpus length mismatch for `{fn_name}`: {}",
            corpus.len()
        )));
    }
    let err_default = err_codes.and_then(|m| m.values().next().copied()).unwrap_or(-1);

    // Pre-extract fixed-size inputs for `digest32_eq_ct` so Rust benchmark has zero per-call slice conversion overhead.
    let mut fixed_a: [[u8; 32]; CORPUS_PER_KERNEL] = [[0u8; 32]; CORPUS_PER_KERNEL];
    let mut fixed_b: [[u8; 32]; CORPUS_PER_KERNEL] = [[0u8; 32]; CORPUS_PER_KERNEL];
    if fn_name == "digest32_eq_ct" {
        for (i, item) in corpus.iter().enumerate() {
            fixed_a[i].copy_from_slice(&item.b0);
            fixed_b[i].copy_from_slice(&item.b1);
        }
    }

    // Lookup specific error codes up front so the hot Rust loop does zero HashMap/format! work!
    let ec_invalid_ident_empty = err_codes
        .and_then(|m| m.get("EmptyIdent").copied())
        .unwrap_or(err_default);
    let ec_invalid_ident = err_codes
        .and_then(|m| m.get("InvalidIdent").copied())
        .unwrap_or(err_default);
    let ec_unverified_err = err_codes
        .and_then(|m| m.get("VerifiedExceedsTotalExec").copied())
        .unwrap_or(err_default);

    let invoke = |idx: usize| -> i64 {
        let item = &corpus[idx];
        match fn_name {
            "is_valid_pow2_align" => i64::from(is_valid_pow2_align(black_box(item.a0))),
            "half_open_ranges_disjoint" => i64::from(half_open_ranges_disjoint(
                black_box(item.a0),
                black_box(item.a1),
                black_box(item.a2),
                black_box(item.a3),
            )),
            "range_end_checked" => {
                match range_end_checked(black_box(item.a0), black_box(item.a1)) {
                    Some(v) => v as i64,
                    None => -1,
                }
            }
            "compute_unverified_exec_bytes" => {
                match compute_unverified_exec_bytes(black_box(item.a0), black_box(item.a1)) {
                    Ok(v) => v as i64,
                    Err(e) => {
                        use noble_pcc_elf_core::interval_math::IntervalCoreError;
                        match e {
                            IntervalCoreError::VerifiedExceedsTotalExec => ec_unverified_err,
                            IntervalCoreError::EmptyOrInvertedInterval
                            | IntervalCoreError::UnsortedOrUnmergedIntervals
                            | IntervalCoreError::LengthSumOverflow
                            | IntervalCoreError::RangeOverflow
                            | IntervalCoreError::RangesOverlap => err_default,
                        }
                    }
                }
            }
            "strip_comment_end" => strip_comment_end(black_box(item.b0.as_slice())) as i64,
            "validate_nssa_ident" => {
                match validate_nssa_ident(black_box(item.b0.as_slice())) {
                    Ok(()) => 0,
                    Err(e) => {
                        use noble_pcc_elf_core::tcb_parsers::nssa_parser_core::NssaParserCoreError;
                        match e {
                            NssaParserCoreError::EmptyIdent => ec_invalid_ident_empty,
                            NssaParserCoreError::InvalidIdent => ec_invalid_ident,
                            NssaParserCoreError::SourceTooLarge
                            | NssaParserCoreError::InvalidUtf8
                            | NssaParserCoreError::MissingVarPrefix
                            | NssaParserCoreError::InvalidVarName
                            | NssaParserCoreError::InvalidImmediate
                            | NssaParserCoreError::LeadingPlusForbidden
                            | NssaParserCoreError::TrailingSource
                            | NssaParserCoreError::NestingDepthExceeded
                            | NssaParserCoreError::UnmatchedCloseBrace
                            | NssaParserCoreError::UnclosedBlock
                            | NssaParserCoreError::RetNotAtTopLevel
                            | NssaParserCoreError::UnreachableAfterRet
                            | NssaParserCoreError::MissingTopLevelRet
                            | NssaParserCoreError::BreakOutsideLoop
                            | NssaParserCoreError::MalformedCallSyntax
                            | NssaParserCoreError::MissingCallHashBinding
                            | NssaParserCoreError::TooManyArgs
                            | NssaParserCoreError::ZeroSwCallArgs => err_default,
                        }
                    }
                }
            }
            "digest32_eq_ct" => {
                i64::from(digest32_eq_ct(black_box(&fixed_a[idx]), black_box(&fixed_b[idx])))
            }
            _ => 0,
        }
    };

    // Warmup
    let mut warm: u64 = 0;
    for w in 0..8192u64 {
        warm ^= invoke((w & 255) as usize) as u64;
    }
    let _ = black_box(warm);

    let mut acc: u64 = 0;
    let t0 = Instant::now();
    for it in 0..bench_calls {
        let r = invoke((it & 255) as usize) as u64;
        acc = acc.wrapping_mul(1_315_423_911) ^ r.wrapping_add(it);
    }
    let dt_ns = t0.elapsed().as_nanos().max(1) as f64;
    let _ = black_box(acc);
    let ns_per_call = dt_ns / (bench_calls as f64);
    let mcalls_per_sec = ((bench_calls as f64) / dt_ns) * 1_000.0;
    Ok((ns_per_call, mcalls_per_sec, acc))
}

struct ConvertedKernelInfo {
    fn_name: String,
    source_file: String,
    ssa_blake3: String,
    x86_bytes: Vec<u8>,
    x86_blake3: String,
    static_stack_bound_bytes: usize,
    err_codes: Option<BTreeMap<String, i64>>,
}

struct ConvertedSourceEntry {
    ssa_blake3: String,
    nssa_source: String,
    err_codes: Option<BTreeMap<String, i64>>,
}

struct ParsedCHarnessRow {
    parity_vectors: u64,
    mismatches: u64,
    clobbers: u64,
    bench_calls: u64,
    ns_per_call: f64,
    mcalls_per_sec: f64,
    checksum: u64,
}

/// Run Bench Suite 1 (Mechanically Converted `#![no_std]` Rust -> `.nssa` x86-64 vs Rust `-O3`).
pub fn run_nostd_bench_suite(
    repo_root: &Path,
    cfg: NostdBenchConfig,
) -> Result<NostdBenchReport, BenchSuiteError> {
    if cfg.calls_per_kernel < MIN_NOSTD_BENCH_CALLS {
        return Err(BenchSuiteError::Config(format!(
            "calls_per_kernel {} < required minimum {MIN_NOSTD_BENCH_CALLS}",
            cfg.calls_per_kernel
        )));
    }

    let convert_opts = ConvertOptions {
        only_fn: None,
        compile_x86: true,
        compile_wasm: false,
    };

    // 1. Convert REAL `#![no_std]` files via `noble_nostd_to_nssa::convert_nostd_file` + `compile_nssa_to_x86`.
    let mut converted: Vec<ConvertedKernelInfo> = Vec::new();
    for &(rel_path, target_fns) in TARGET_FILES {
        let full_path = repo_root.join(rel_path);
        let report = convert_nostd_file(&full_path, &convert_opts).map_err(|e| {
            BenchSuiteError::Compile(format!("convert_nostd_file `{rel_path}` failed: {e}"))
        })?;

        let mut by_name: BTreeMap<String, ConvertedSourceEntry> = BTreeMap::new();
        for status in report.functions {
            if let FunctionConversionStatus::Converted {
                fn_name,
                line: _,
                col: _,
                arity: _,
                ssa_blake3,
                nssa_source,
                abi_params: _,
                return_encoding,
                compiled: _,
            } = status
            {
                let ec = match *return_encoding {
                    ReturnEncoding::ResultScalar {
                        ok_type: _,
                        err_enum: _,
                        err_codes,
                    } => Some(err_codes),
                    ReturnEncoding::Scalar { rust_type: _ }
                    | ReturnEncoding::Unit
                    | ReturnEncoding::OptionScalar {
                        inner_type: _,
                        none_code: _,
                    } => None,
                };
                by_name.insert(
                    fn_name,
                    ConvertedSourceEntry {
                        ssa_blake3,
                        nssa_source,
                        err_codes: ec,
                    },
                );
            }
        }

        for &target_fn in target_fns {
            let ConvertedSourceEntry {
                ssa_blake3,
                nssa_source,
                err_codes,
            } = by_name.remove(target_fn).ok_or_else(|| {
                BenchSuiteError::Compile(format!(
                    "expected `{target_fn}` in `{rel_path}` to convert via noble-nostd-to-nssa"
                ))
            })?;
            let x86 = compile_nssa_to_x86(&nssa_source).map_err(|e| {
                BenchSuiteError::Compile(format!("compile_nssa_to_x86 `{target_fn}` failed: {e}"))
            })?;
            converted.push(ConvertedKernelInfo {
                fn_name: target_fn.to_string(),
                source_file: rel_path.to_string(),
                ssa_blake3,
                x86_bytes: x86.text_bytes,
                x86_blake3: x86.text_blake3,
                static_stack_bound_bytes: x86.static_stack_bound_bytes,
                err_codes,
            });
        }
    }

    // 2. Build deterministic 256-vector corpus per kernel + serialize binary manifest & vectors.
    let tmp = TempDirGuard::new("nostd-bench")?;
    let mut manifest = String::new();
    let mut vec_wire: Vec<u8> = Vec::with_capacity(256 * 1024);
    let mut corpora: Vec<Vec<KernelCorpusItem>> = Vec::with_capacity(converted.len());
    let mut rng = DetRng::new(0xB007_CAFE_5150_2026);

    for (idx, info) in converted.iter().enumerate() {
        let bin_path = tmp.path().join(format!("{}.x86_64.bin", info.fn_name));
        fs::write(&bin_path, &info.x86_bytes).map_err(|e| {
            BenchSuiteError::Io(format!("write `{}`: {e}", bin_path.display()))
        })?;
        manifest.push_str(&format!(
            "{} {} {}\n",
            info.fn_name,
            info.static_stack_bound_bytes,
            bin_path.display()
        ));

        let corpus = build_corpus_for_fn(&info.fn_name, info.err_codes.as_ref(), &mut rng)?;
        let fn_idx = u32::try_from(idx)
            .map_err(|_| BenchSuiteError::Config("kernel index overflow".to_string()))?;
        for item in &corpus {
            let b0_len = u32::try_from(item.b0.len())
                .map_err(|_| BenchSuiteError::Config("b0 len overflow".to_string()))?;
            let b1_len = u32::try_from(item.b1.len())
                .map_err(|_| BenchSuiteError::Config("b1 len overflow".to_string()))?;
            vec_wire.extend_from_slice(&fn_idx.to_le_bytes());
            vec_wire.extend_from_slice(&item.kind.to_le_bytes());
            vec_wire.extend_from_slice(&b0_len.to_le_bytes());
            vec_wire.extend_from_slice(&b1_len.to_le_bytes());
            vec_wire.extend_from_slice(&item.a0.to_le_bytes());
            vec_wire.extend_from_slice(&item.a1.to_le_bytes());
            vec_wire.extend_from_slice(&item.a2.to_le_bytes());
            vec_wire.extend_from_slice(&item.a3.to_le_bytes());
            vec_wire.extend_from_slice(&(item.expected as u64).to_le_bytes());
            vec_wire.extend_from_slice(&item.b0);
            vec_wire.extend_from_slice(&item.b1);
        }
        corpora.push(corpus);
    }

    let manifest_path = tmp.path().join("manifest.txt");
    let vectors_path = tmp.path().join("vectors.bin");
    let c_path = tmp.path().join("nostd_bench_harness.c");
    let s_path = tmp.path().join("trampoline.S");
    let exe_path = tmp.path().join("nostd_bench_harness");

    fs::write(&manifest_path, &manifest)
        .map_err(|e| BenchSuiteError::Io(format!("write manifest: {e}")))?;
    fs::write(&vectors_path, &vec_wire)
        .map_err(|e| BenchSuiteError::Io(format!("write vectors: {e}")))?;
    fs::write(&c_path, NOSTD_HARNESS_C)
        .map_err(|e| BenchSuiteError::Io(format!("write C harness: {e}")))?;
    fs::write(&s_path, TRAMPOLINE_ASM)
        .map_err(|e| BenchSuiteError::Io(format!("write trampoline S: {e}")))?;

    // 3. Compile C11 harness with `-O3 -march=native` and `NIX_ENFORCE_NO_NATIVE=0`.
    let (compiler, _ver) = probe_c_compiler()?;
    let compile_out = Command::new(&compiler)
        .env("NIX_ENFORCE_NO_NATIVE", "0")
        .args([
            "-std=c11",
            "-O3",
            "-march=native",
            "-Wall",
            "-Wextra",
            "-Werror",
        ])
        .arg(&c_path)
        .arg(&s_path)
        .arg("-o")
        .arg(&exe_path)
        .output()
        .map_err(|e| BenchSuiteError::Toolchain(format!("invoke `{compiler}`: {e}")))?;
    if !compile_out.status.success() {
        return Err(BenchSuiteError::Compile(format!(
            "nostd C11 harness compile failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        )));
    }

    // 4. Execute live PROT_NONE C11 harness on Zen 5 silicon.
    let run_out = Command::new(&exe_path)
        .arg(&manifest_path)
        .arg(&vectors_path)
        .arg(cfg.calls_per_kernel.to_string())
        .output()
        .map_err(|e| BenchSuiteError::Runner(format!("exec nostd harness: {e}")))?;
    if !run_out.status.success() {
        return Err(BenchSuiteError::Runner(format!(
            "nostd harness exited non-zero:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&run_out.stdout),
            String::from_utf8_lossy(&run_out.stderr)
        )));
    }

    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let mut parsed_c: BTreeMap<String, ParsedCHarnessRow> = BTreeMap::new();
    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 9 && parts[0] == "KERNEL" {
            let name = parts[1].to_string();
            let parity_vectors: u64 = parts[2]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse nv: {e}")))?;
            let mismatches: u64 = parts[3]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse mismatches: {e}")))?;
            let clobbers: u64 = parts[4]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse clobbers: {e}")))?;
            let bench_calls: u64 = parts[5]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse calls: {e}")))?;
            let ns_per_call: f64 = parts[6]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse ns_per_call: {e}")))?;
            let mcalls_per_sec: f64 = parts[7]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse mcalls_s: {e}")))?;
            let checksum: u64 = parts[8]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse checksum: {e}")))?;
            parsed_c.insert(
                name,
                ParsedCHarnessRow {
                    parity_vectors,
                    mismatches,
                    clobbers,
                    bench_calls,
                    ns_per_call,
                    mcalls_per_sec,
                    checksum,
                },
            );
        }
    }

    // 5. Run matching real Rust `-O3` loops and assert 100% bit-exact parity & checksum match!
    let mut entries: Vec<NostdKernelBenchEntry> = Vec::with_capacity(converted.len());
    let mut total_parity_vectors: u64 = 0;
    let mut total_mismatches: u64 = 0;
    let mut total_clobbers: u64 = 0;
    let mut total_x86_code_bytes: usize = 0;

    for (info, corpus) in converted.iter().zip(corpora.iter()) {
        let ParsedCHarnessRow {
            parity_vectors: nv,
            mismatches,
            clobbers,
            bench_calls: calls,
            ns_per_call: nssa_ns,
            mcalls_per_sec: nssa_mcalls,
            checksum: nssa_acc,
        } = parsed_c.remove(&info.fn_name).ok_or_else(|| {
            BenchSuiteError::Parse(format!(
                "missing harness output row for `{}`",
                info.fn_name
            ))
        })?;

        let (rust_ns, rust_mcalls, rust_acc) = bench_real_rust_fn(
            &info.fn_name,
            corpus,
            info.err_codes.as_ref(),
            cfg.calls_per_kernel,
        )?;

        let checksum_match = nssa_acc == rust_acc;
        let effective_mismatches = if checksum_match {
            mismatches
        } else {
            mismatches.saturating_add(1)
        };
        let parity_ok = effective_mismatches == 0 && clobbers == 0 && checksum_match;
        if !parity_ok {
            return Err(BenchSuiteError::Parity(format!(
                "nostd kernel `{}` parity failure: mismatches={effective_mismatches}, clobbers={clobbers}, nssa_acc={nssa_acc:#x}, rust_acc={rust_acc:#x}",
                info.fn_name
            )));
        }

        let ratio = if rust_ns > 0.0 {
            nssa_ns / rust_ns
        } else {
            0.0
        };

        total_parity_vectors = total_parity_vectors.saturating_add(nv);
        total_mismatches = total_mismatches.saturating_add(effective_mismatches);
        total_clobbers = total_clobbers.saturating_add(clobbers);
        total_x86_code_bytes = total_x86_code_bytes.saturating_add(info.x86_bytes.len());

        entries.push(NostdKernelBenchEntry {
            fn_name: info.fn_name.clone(),
            source_file: info.source_file.clone(),
            ssa_blake3: info.ssa_blake3.clone(),
            x86_code_bytes: info.x86_bytes.len(),
            x86_blake3: info.x86_blake3.clone(),
            static_stack_bound_bytes: info.static_stack_bound_bytes,
            parity_vectors: nv,
            mismatches: effective_mismatches,
            clobbers,
            bench_calls: calls,
            nssa_ns_per_call: nssa_ns,
            nssa_mcalls_per_sec: nssa_mcalls,
            rust_ns_per_call: rust_ns,
            rust_mcalls_per_sec: rust_mcalls,
            nssa_vs_rust_ratio: ratio,
            checksum_u64: nssa_acc,
            parity_ok,
        });
    }

    let parity_passed =
        total_mismatches == 0 && total_clobbers == 0 && entries.iter().all(|e| e.parity_ok);

    Ok(NostdBenchReport {
        calls_per_kernel: cfg.calls_per_kernel,
        total_kernels: entries.len(),
        total_parity_vectors,
        total_mismatches,
        total_clobbers,
        total_x86_code_bytes,
        parity_passed,
        kernels: entries,
    })
}
