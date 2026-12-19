//! Bench Suite 2 — Noble Dogfood TCB Hygiene Scanner (`noble_hygiene_scan.nssa` +
//! `noble_alpha_hash_prep.nssa`) Benchmark.
//!
//! Compiles `kernels/dogfood/noble_hygiene_scan.nssa` (`2,063 B`) and
//! `kernels/dogfood/noble_alpha_hash_prep.nssa` (`353 B`) via `noble_lower`, maps both onto
//! `PROT_NONE`-flanked `RX` pages, runs them across ALL `46` real `.rs` files (`~2.56 MB`) in
//! `crates/noble-pcc/src/` and `crates/noble-pcc-core/src/` in a warmed multi-iteration loop,
//! and compares throughput (`MB/s`, `ms/full-TCB-scan`) against a naive Rust UTF-8 baseline scan,
//! proving `0` violations, `0` clobbers, and 100% bit-exact agreement!

use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use noble_lower::nssa_fast_codegen::compile_store_world_ssa_fast;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use serde::{Deserialize, Serialize};

use crate::{probe_c_compiler, BenchSuiteError, TempDirGuard};

/// Canonical relative path to the pure `.nssa` TCB hygiene scanner kernel.
pub const HYGIENE_NSSA_REL: &str = "kernels/dogfood/noble_hygiene_scan.nssa";

/// Canonical relative path to the pure `.nssa` deterministic source normalizer kernel.
pub const ALPHA_PREP_NSSA_REL: &str = "kernels/dogfood/noble_alpha_hash_prep.nssa";

/// Maximum chunk size accepted by both dogfood `.nssa` kernels (`65,536 B`).
pub const DOGFOOD_MAX_CHUNK_BYTES: usize = 65_536;

/// Default measured full-TCB-corpus iterations for stable timing (`10` full passes = `~25.6 MB`).
pub const DEFAULT_DOGFOOD_SCAN_ITERS: u32 = 10;

/// Configuration for Bench Suite 2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DogfoodScanBenchConfig {
    pub warmup_iters: u32,
    pub measured_iters: u32,
}

impl DogfoodScanBenchConfig {
    pub const fn full() -> Self {
        Self {
            warmup_iters: 2,
            measured_iters: DEFAULT_DOGFOOD_SCAN_ITERS,
        }
    }
}

/// Complete Bench Suite 2 report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DogfoodScanBenchReport {
    pub tcb_file_count: usize,
    pub tcb_chunk_count: usize,
    pub tcb_total_bytes: u64,
    pub warmup_iters: u32,
    pub measured_iters: u32,
    pub hygiene_code_bytes: usize,
    pub hygiene_code_blake3: String,
    pub alpha_prep_code_bytes: usize,
    pub alpha_prep_code_blake3: String,
    pub nssa_violations_found: u64,
    pub rust_baseline_violations_found: u64,
    pub parity_mismatches: u64,
    pub abi_clobbers: u64,
    pub alpha_prep_idempotence_verified: bool,
    pub nssa_hygiene_ms_per_full_scan: f64,
    pub nssa_hygiene_mb_per_sec: f64,
    pub nssa_alpha_prep_ms_per_full_scan: f64,
    pub nssa_alpha_prep_mb_per_sec: f64,
    pub rust_baseline_ms_per_full_scan: f64,
    pub rust_baseline_mb_per_sec: f64,
    pub hygiene_speedup_vs_rust_baseline: f64,
    pub parity_passed: bool,
}

/// System V AMD64 ABI trampoline with 8 KiB stack poisoning (`0xA5A5A5A5DEADBEEF`)
/// and 6-GPR callee-saved sentinel verification for dogfood `.nssa` kernels.
const DOGFOOD_TRAMPOLINE_ASM: &str = r#"
.text
.globl call_dogfood_checked
.type call_dogfood_checked, @function
call_dogfood_checked:
    /* rdi=fn, rsi=a0, rdx=a1, rcx=a2, r8=a3, r9=clobber_out */
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $40, %rsp
    movq %rdi, 0(%rsp)
    movq %r9, 8(%rsp)
    movq %rsp, 16(%rsp)

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -8192(%rsp), %r11
    movq $1024, %rbx
.Ldf_poison_fill:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Ldf_poison_fill

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8, %rcx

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
6:  cmpq 16(%rsp), %rsp
    je 7f
    orq $64, %rcx
7:
    movq 8(%rsp), %r11
    movq %rcx, (%r11)
    addq $40, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_dogfood_checked, .-call_dogfood_checked
.section .note.GNU-stack,"",@progbits
"#;

/// C11 harness compiled with `-O3 -march=native` (`NIX_ENFORCE_NO_NATIVE=0`):
/// - Maps both `.nssa` binaries onto `PROT_NONE`-flanked `RX` pages.
/// - Phase A: ABI-checked scan + alpha-prep parity & idempotence across all TCB chunks
///   alternating flush-left and flush-right against `PROT_NONE` guard pages.
/// - Phase B: Warmed multi-iteration throughput benchmark scanning ALL TCB chunks
///   directly on `PROT_NONE`-flanked `RX` pages.
const DOGFOOD_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

extern int64_t call_dogfood_checked(
    void *fn,
    const uint8_t *a0,
    void *a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_out
);

typedef int64_t (*dogfood_fn_t)(const uint8_t *, void *, int64_t, int64_t);

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

typedef struct {
    void *code;
    uint8_t *base;
    size_t total_sz;
    size_t code_len;
} RxGuard;

static RxGuard map_rx_guarded(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    size_t sz = (size_t)n;
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_sz = ((sz + pg - 1) / pg) * pg;
    size_t total_sz = code_sz + 2 * pg;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap rx"); exit(2); }
    uint8_t *code = base + pg;
    if (mprotect(code, code_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); exit(2); }
    if (fread(code, 1, sz, f) != sz) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(code, code_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    RxGuard g = { code, base, total_sz, sz };
    return g;
}

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} RwGuard;

static RwGuard alloc_guarded_rw(size_t pages) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t payload_sz = pages * pg;
    size_t total_sz = payload_sz + 2 * pg;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap rw"); exit(2); }
    uint8_t *payload = base + pg;
    if (mprotect(payload, payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); exit(2); }
    RwGuard g = { base, payload, total_sz, payload_sz };
    return g;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: %s <hygiene.bin> <prep.bin> <corpus.bin> <warmup> <iters>\n", argv[0]);
        return 2;
    }
    RxGuard scan_rx = map_rx_guarded(argv[1]);
    RxGuard prep_rx = map_rx_guarded(argv[2]);
    uint32_t warmup = (uint32_t)strtoul(argv[4], NULL, 10);
    uint32_t iters = (uint32_t)strtoul(argv[5], NULL, 10);
    if (iters == 0) { fprintf(stderr, "iters must be >= 1\n"); return 2; }

    FILE *cf = fopen(argv[3], "rb");
    if (!cf) { perror("open corpus"); return 2; }
    uint32_t num_chunks = 0;
    if (fread(&num_chunks, 4, 1, cf) != 1 || num_chunks == 0) {
        fprintf(stderr, "bad corpus header\n");
        return 2;
    }
    uint32_t *chunk_lens = calloc(num_chunks, sizeof(uint32_t));
    uint64_t *chunk_offs = calloc(num_chunks, sizeof(uint64_t));
    if (!chunk_lens || !chunk_offs) return 2;

    size_t slab_cap = 4 * 1024 * 1024;
    uint8_t *slab = malloc(slab_cap);
    if (!slab) return 2;
    uint64_t total_bytes = 0;

    for (uint32_t i = 0; i < num_chunks; ++i) {
        uint32_t clen = 0;
        if (fread(&clen, 4, 1, cf) != 1 || clen > 65536) {
            fprintf(stderr, "bad chunk len\n");
            return 2;
        }
        if (total_bytes + clen > slab_cap) {
            while (total_bytes + clen > slab_cap) slab_cap *= 2;
            uint8_t *grown = realloc(slab, slab_cap);
            if (!grown) return 2;
            slab = grown;
        }
        chunk_offs[i] = total_bytes;
        chunk_lens[i] = clen;
        if (clen > 0 && fread(slab + total_bytes, 1, clen, cf) != clen) {
            fprintf(stderr, "trunc chunk\n");
            return 2;
        }
        total_bytes += clen;
    }
    fclose(cf);

    RwGuard in_g = alloc_guarded_rw(16);   /* 65536 B flanked by PROT_NONE */
    RwGuard out_g = alloc_guarded_rw(1);   /* 4096 B flanked by PROT_NONE */
    RwGuard dst1_g = alloc_guarded_rw(16); /* 65536 B flanked by PROT_NONE */
    RwGuard dst2_g = alloc_guarded_rw(16); /* 65536 B flanked by PROT_NONE */

    /* Phase A: ABI-checked + PROT_NONE boundary verification on ALL TCB chunks. */
    uint64_t violations = 0;
    uint64_t clobbers = 0;
    uint64_t prep_idem_ok = 1;
    uint64_t prep_len_checksum = 0;

    for (uint32_t i = 0; i < num_chunks; ++i) {
        uint32_t clen = chunk_lens[i];
        uint8_t *src = (i & 1U) ? (in_g.payload + in_g.payload_sz - clen) : in_g.payload;
        if (clen > 0) memcpy(src, slab + chunk_offs[i], clen);
        uint64_t *rep = (uint64_t *)((i & 1U) ? (out_g.payload + out_g.payload_sz - 32) : out_g.payload);
        memset(rep, 0xAA, 32);

        uint64_t clob = 0;
        int64_t rc = call_dogfood_checked(scan_rx.code, src, rep, (uint64_t)clen, 1ULL, &clob);
        if (clob != 0) clobbers++;
        if (rc != 0 || rep[0] != UINT64_MAX || rep[1] != 0 || rep[2] != 0 || rep[3] != clen) {
            violations++;
        }

        uint64_t clob_p1 = 0, clob_p2 = 0;
        int64_t n1 = call_dogfood_checked(prep_rx.code, src, dst1_g.payload, (uint64_t)clen, 0ULL, &clob_p1);
        if (clob_p1 != 0) clobbers++;
        if (n1 < 0 || (uint64_t)n1 > clen) {
            prep_idem_ok = 0;
        } else {
            prep_len_checksum = (prep_len_checksum * 1315423911ULL) ^ (uint64_t)n1;
            int64_t n2 = call_dogfood_checked(prep_rx.code, dst1_g.payload, dst2_g.payload, (uint64_t)n1, 0ULL, &clob_p2);
            if (clob_p2 != 0) clobbers++;
            if (n2 != n1 || (n1 > 0 && memcmp(dst1_g.payload, dst2_g.payload, (size_t)n1) != 0)) {
                prep_idem_ok = 0;
            }
        }
    }

    /* Phase B1: Warmed multi-iteration throughput benchmark for `noble_hygiene_scan`. */
    dogfood_fn_t sfn = (dogfood_fn_t)scan_rx.code;
    volatile int64_t scan_sink = 0;
    uint64_t *rep_buf = (uint64_t *)out_g.payload;

    for (uint32_t w = 0; w < warmup; ++w) {
        for (uint32_t i = 0; i < num_chunks; ++i) {
            scan_sink += sfn(slab + chunk_offs[i], rep_buf, (int64_t)chunk_lens[i], 1);
        }
    }
    uint64_t t0 = now_ns();
    for (uint32_t it = 0; it < iters; ++it) {
        for (uint32_t i = 0; i < num_chunks; ++i) {
            scan_sink += sfn(slab + chunk_offs[i], rep_buf, (int64_t)chunk_lens[i], 1);
        }
    }
    uint64_t dt_scan_ns = now_ns() - t0;
    if (dt_scan_ns == 0) dt_scan_ns = 1;

    /* Phase B2: Warmed multi-iteration throughput benchmark for `noble_alpha_hash_prep`. */
    dogfood_fn_t pfn = (dogfood_fn_t)prep_rx.code;
    volatile int64_t prep_sink = 0;
    for (uint32_t w = 0; w < warmup; ++w) {
        for (uint32_t i = 0; i < num_chunks; ++i) {
            prep_sink += pfn(slab + chunk_offs[i], dst1_g.payload, (int64_t)chunk_lens[i], 0);
        }
    }
    uint64_t t1 = now_ns();
    for (uint32_t it = 0; it < iters; ++it) {
        for (uint32_t i = 0; i < num_chunks; ++i) {
            prep_sink += pfn(slab + chunk_offs[i], dst1_g.payload, (int64_t)chunk_lens[i], 0);
        }
    }
    uint64_t dt_prep_ns = now_ns() - t1;
    if (dt_prep_ns == 0) dt_prep_ns = 1;

    double scan_ms_per_pass = ((double)dt_scan_ns / (double)iters) / 1e6;
    double scan_mb_s = ((double)total_bytes * (double)iters) / ((double)dt_scan_ns / 1000.0);
    double prep_ms_per_pass = ((double)dt_prep_ns / (double)iters) / 1e6;
    double prep_mb_s = ((double)total_bytes * (double)iters) / ((double)dt_prep_ns / 1000.0);

    printf("DOGFOOD_BENCH %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %.6f %.6f %.6f %.6f %" PRId64 " %" PRId64 "\n",
        total_bytes, violations, clobbers, prep_idem_ok, prep_len_checksum,
        scan_ms_per_pass, scan_mb_s, prep_ms_per_pass, prep_mb_s,
        (int64_t)scan_sink, (int64_t)prep_sink);

    free(slab);
    free(chunk_lens);
    free(chunk_offs);
    munmap(scan_rx.base, scan_rx.total_sz);
    munmap(prep_rx.base, prep_rx.total_sz);
    munmap(in_g.base, in_g.total_sz);
    munmap(out_g.base, out_g.total_sz);
    munmap(dst1_g.base, dst1_g.total_sz);
    munmap(dst2_g.base, dst2_g.total_sz);
    return 0;
}
"#;

fn collect_rs_files_sorted(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), BenchSuiteError> {
    let entries = fs::read_dir(dir)
        .map_err(|e| BenchSuiteError::Io(format!("read_dir `{}`: {e}", dir.display())))?;
    let mut paths: Vec<PathBuf> = Vec::new();
    for entry in entries {
        let entry = entry
            .map_err(|e| BenchSuiteError::Io(format!("dir entry `{}`: {e}", dir.display())))?;
        paths.push(entry.path());
    }
    paths.sort();
    for p in paths {
        if p.is_dir() {
            collect_rs_files_sorted(&p, out)?;
        } else if p.extension().is_some_and(|ext| ext == "rs") {
            out.push(p);
        }
    }
    Ok(())
}

/// Split a source file into newline-aligned chunks each `<= max_len` bytes so line comments
/// and string literals stay aligned cleanly with the `<= 65536 B` kernel precondition.
fn chunk_newline_aligned(data: &[u8], max_len: usize) -> Vec<&[u8]> {
    if data.is_empty() {
        return vec![&[]];
    }
    let mut chunks = Vec::new();
    let mut pos = 0usize;
    while pos < data.len() {
        let rem = data.len() - pos;
        if rem <= max_len {
            chunks.push(&data[pos..]);
            break;
        }
        let window = &data[pos..pos + max_len];
        let cut = window
            .iter()
            .rposition(|&b| b == b'\n')
            .map(|idx| idx + 1)
            .unwrap_or(max_len);
        chunks.push(&data[pos..pos + cut]);
        pos += cut;
    }
    chunks
}

fn is_ident_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

/// Naive Rust UTF-8 baseline scanner implementing the exact same code-only (mode=1) TCB
/// hygiene specification as `kernels/dogfood/noble_hygiene_scan.nssa` over `&str` slices.
///
/// Scans for the 4 forbidden TCB token classes (outside line comments, quoted strings,
/// raw `r#"..."#` strings, and `'"'` / `'\"'` char literals):
/// - `unsafe` (identifier-bounded so `#![forbid(unsafe_code)]` is clean)
/// - lint-suppression attribute prefix (`allow_attr_needle`)
/// - Nix store path prefix (`nix_store_needle`)
/// - standalone `sorry`, `native_decide`, or `bv_decide`
pub fn naive_rust_utf8_hygiene_scan(
    src: &str,
    allow_attr_needle: &str,
    nix_store_needle: &str,
) -> u64 {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut mask: u64 = 0;
    let mut in_comment = false;
    let mut in_str = false;
    let mut esc = false;
    let mut in_raw = false;
    let mut skip: usize = 0;

    for (i, ch) in src.char_indices() {
        if skip > 0 {
            skip -= 1;
            continue;
        }
        let mut scan_this = true;
        if in_comment {
            if ch == '\n' {
                in_comment = false;
            }
            scan_this = false;
        } else if in_raw {
            scan_this = false;
            if ch == '"' && i + 1 < len && bytes[i + 1] == b'#' {
                in_raw = false;
                skip = 1;
            }
        } else if in_str {
            scan_this = false;
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
        } else if ch == '/' && i + 1 < len && bytes[i + 1] == b'/' {
            in_comment = true;
            scan_this = false;
            skip = 1;
        } else if ch == '\'' {
            if i + 2 < len && bytes[i + 1] == b'"' && bytes[i + 2] == b'\'' {
                scan_this = false;
                skip = 2;
            } else if i + 3 < len
                && bytes[i + 1] == b'\\'
                && bytes[i + 2] == b'"'
                && bytes[i + 3] == b'\''
            {
                scan_this = false;
                skip = 3;
            }
        } else if ch == 'r' && i + 2 < len && bytes[i + 1] == b'#' && bytes[i + 2] == b'"' {
            in_raw = true;
            scan_this = false;
            skip = 2;
        } else if ch == '"' {
            in_str = true;
            scan_this = false;
        }

        if scan_this {
            let tail = &src[i..];
            if ch == 'u' && tail.starts_with("unsafe") {
                let prev_ok = i == 0 || !is_ident_char(char::from(bytes[i - 1]));
                let next_ok = i + 6 >= len || !is_ident_char(char::from(bytes[i + 6]));
                if prev_ok && next_ok {
                    mask |= 1;
                }
            } else if ch == '#' && tail.starts_with(allow_attr_needle) {
                mask |= 2;
            } else if ch == '/' && tail.starts_with(nix_store_needle) {
                mask |= 4;
            } else if (ch == 'n' && tail.starts_with("native_decide"))
                || (ch == 'b' && tail.starts_with("bv_decide"))
            {
                mask |= 8;
            } else if ch == 's' && tail.starts_with("sorry") {
                let prev_ok = i == 0 || !is_ident_char(char::from(bytes[i - 1]));
                let next_ok = i + 5 >= len || !is_ident_char(char::from(bytes[i + 5]));
                if prev_ok && next_ok {
                    mask |= 8;
                }
            }
        }
    }
    mask
}

/// Independent Rust reference for `noble_alpha_hash_prep` (`flags == 0`) to verify
/// bit-exact length checksum agreement against the `.nssa` native kernel.
fn ref_alpha_prep_len(src: &[u8]) -> usize {
    let mut out_len = 0usize;
    let mut in_cmt = false;
    let mut pending = false;
    let mut skip = false;
    for i in 0..src.len() {
        let b = src[i];
        if skip {
            skip = false;
            continue;
        }
        if in_cmt {
            if b == b'\n' {
                in_cmt = false;
            }
            continue;
        }
        if b == b'/' && i + 1 < src.len() && src[i + 1] == b'/' {
            in_cmt = true;
            skip = true;
            if out_len != 0 {
                pending = true;
            }
            continue;
        }
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
            if out_len != 0 {
                pending = true;
            }
        } else {
            if pending {
                out_len += 1;
                pending = false;
            }
            out_len += 1;
        }
    }
    out_len
}

struct ParsedDogfoodHarnessRow {
    scanned_bytes: u64,
    nssa_violations: u64,
    abi_clobbers: u64,
    prep_idem_flag: u64,
    nssa_prep_checksum: u64,
    nssa_hygiene_ms: f64,
    nssa_hygiene_mbs: f64,
    nssa_prep_ms: f64,
    nssa_prep_mbs: f64,
}

/// Run Bench Suite 2 (Noble Dogfood TCB Hygiene Scanner across all real TCB `.rs` files).
pub fn run_dogfood_scan_bench_suite(
    repo_root: &Path,
    cfg: DogfoodScanBenchConfig,
) -> Result<DogfoodScanBenchReport, BenchSuiteError> {
    if cfg.measured_iters == 0 {
        return Err(BenchSuiteError::Config(
            "measured_iters must be >= 1".to_string(),
        ));
    }

    // 1. Compile BOTH dogfood `.nssa` kernels to native x86-64 via `noble-lower`.
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let hygiene_src = fs::read_to_string(repo_root.join(HYGIENE_NSSA_REL))
        .map_err(|e| BenchSuiteError::Io(format!("read `{HYGIENE_NSSA_REL}`: {e}")))?;
    let prep_src = fs::read_to_string(repo_root.join(ALPHA_PREP_NSSA_REL))
        .map_err(|e| BenchSuiteError::Io(format!("read `{ALPHA_PREP_NSSA_REL}`: {e}")))?;

    let fast_scan = compile_store_world_ssa_fast(&hygiene_src, &reg)
        .map_err(|e| BenchSuiteError::Compile(format!("compile hygiene kernel: {e}")))?;
    let fast_prep = compile_store_world_ssa_fast(&prep_src, &reg)
        .map_err(|e| BenchSuiteError::Compile(format!("compile alpha_prep kernel: {e}")))?;

    // 2. Collect ALL real `.rs` files in `crates/noble-pcc/src/` + `crates/noble-pcc-core/src/`.
    let mut tcb_files = Vec::new();
    collect_rs_files_sorted(&repo_root.join("crates/noble-pcc/src"), &mut tcb_files)?;
    collect_rs_files_sorted(&repo_root.join("crates/noble-pcc-core/src"), &mut tcb_files)?;
    if tcb_files.is_empty() {
        return Err(BenchSuiteError::Config(
            "no TCB .rs files discovered under crates/noble-pcc/src or crates/noble-pcc-core/src"
                .to_string(),
        ));
    }

    let mut all_chunks_utf8: Vec<String> = Vec::new();
    let mut tcb_total_bytes: u64 = 0;
    let mut ref_prep_checksum: u64 = 0;
    for path in &tcb_files {
        let text = fs::read_to_string(path)
            .map_err(|e| BenchSuiteError::Io(format!("read `{}`: {e}", path.display())))?;
        tcb_total_bytes = tcb_total_bytes.saturating_add(text.len() as u64);
        for chunk in chunk_newline_aligned(text.as_bytes(), DOGFOOD_MAX_CHUNK_BYTES) {
            let chunk_str = std::str::from_utf8(chunk).map_err(|e| {
                BenchSuiteError::Parse(format!("UTF-8 chunk boundary in `{}`: {e}", path.display()))
            })?;
            let n1 = ref_alpha_prep_len(chunk) as u64;
            ref_prep_checksum = ref_prep_checksum.wrapping_mul(1_315_423_911) ^ n1;
            all_chunks_utf8.push(chunk_str.to_string());
        }
    }

    // 3. Serialize corpus + write binaries and compile C11 `-O3 -march=native` harness.
    let tmp = TempDirGuard::new("dogfood-scan-bench")?;
    let mut corpus_wire: Vec<u8> = Vec::with_capacity((tcb_total_bytes as usize) + 4096);
    let n_chunks_u32 = u32::try_from(all_chunks_utf8.len())
        .map_err(|_| BenchSuiteError::Config("chunk count overflow".to_string()))?;
    corpus_wire.extend_from_slice(&n_chunks_u32.to_le_bytes());
    for chunk in &all_chunks_utf8 {
        let clen = u32::try_from(chunk.len())
            .map_err(|_| BenchSuiteError::Config("chunk len overflow".to_string()))?;
        corpus_wire.extend_from_slice(&clen.to_le_bytes());
        corpus_wire.extend_from_slice(chunk.as_bytes());
    }

    let p_scan = tmp.path().join("noble_hygiene_scan.x86_64.bin");
    let p_prep = tmp.path().join("noble_alpha_hash_prep.x86_64.bin");
    let p_corpus = tmp.path().join("tcb_corpus.bin");
    let p_c = tmp.path().join("dogfood_bench_harness.c");
    let p_s = tmp.path().join("dogfood_trampoline.S");
    let p_exe = tmp.path().join("dogfood_bench_harness");

    fs::write(&p_scan, &fast_scan.text_bytes)
        .map_err(|e| BenchSuiteError::Io(format!("write hygiene bin: {e}")))?;
    fs::write(&p_prep, &fast_prep.text_bytes)
        .map_err(|e| BenchSuiteError::Io(format!("write prep bin: {e}")))?;
    fs::write(&p_corpus, &corpus_wire)
        .map_err(|e| BenchSuiteError::Io(format!("write corpus: {e}")))?;
    fs::write(&p_c, DOGFOOD_HARNESS_C)
        .map_err(|e| BenchSuiteError::Io(format!("write C harness: {e}")))?;
    fs::write(&p_s, DOGFOOD_TRAMPOLINE_ASM)
        .map_err(|e| BenchSuiteError::Io(format!("write trampoline S: {e}")))?;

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
        .arg(&p_c)
        .arg(&p_s)
        .arg("-o")
        .arg(&p_exe)
        .output()
        .map_err(|e| BenchSuiteError::Toolchain(format!("invoke `{compiler}`: {e}")))?;
    if !compile_out.status.success() {
        return Err(BenchSuiteError::Compile(format!(
            "dogfood C11 harness compile failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        )));
    }

    // 4. Execute live PROT_NONE C11 harness.
    let run_out = Command::new(&p_exe)
        .arg(&p_scan)
        .arg(&p_prep)
        .arg(&p_corpus)
        .arg(cfg.warmup_iters.to_string())
        .arg(cfg.measured_iters.to_string())
        .output()
        .map_err(|e| BenchSuiteError::Runner(format!("exec dogfood harness: {e}")))?;
    if !run_out.status.success() {
        return Err(BenchSuiteError::Runner(format!(
            "dogfood harness exited non-zero:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&run_out.stdout),
            String::from_utf8_lossy(&run_out.stderr)
        )));
    }

    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let mut parsed: Option<ParsedDogfoodHarnessRow> = None;
    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 12 && parts[0] == "DOGFOOD_BENCH" {
            let scanned_bytes: u64 = parts[1]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse bytes: {e}")))?;
            let nssa_violations: u64 = parts[2]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse viol: {e}")))?;
            let abi_clobbers: u64 = parts[3]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse clob: {e}")))?;
            let prep_idem_flag: u64 = parts[4]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse idem: {e}")))?;
            let nssa_prep_checksum: u64 = parts[5]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse pchk: {e}")))?;
            let nssa_hygiene_ms: f64 = parts[6]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse scan_ms: {e}")))?;
            let nssa_hygiene_mbs: f64 = parts[7]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse scan_mbs: {e}")))?;
            let nssa_prep_ms: f64 = parts[8]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse prep_ms: {e}")))?;
            let nssa_prep_mbs: f64 = parts[9]
                .parse()
                .map_err(|e| BenchSuiteError::Parse(format!("parse prep_mbs: {e}")))?;
            parsed = Some(ParsedDogfoodHarnessRow {
                scanned_bytes,
                nssa_violations,
                abi_clobbers,
                prep_idem_flag,
                nssa_prep_checksum,
                nssa_hygiene_ms,
                nssa_hygiene_mbs,
                nssa_prep_ms,
                nssa_prep_mbs,
            });
        }
    }

    let ParsedDogfoodHarnessRow {
        scanned_bytes,
        nssa_violations,
        abi_clobbers,
        prep_idem_flag,
        nssa_prep_checksum,
        nssa_hygiene_ms,
        nssa_hygiene_mbs,
        nssa_prep_ms,
        nssa_prep_mbs,
    } = parsed.ok_or_else(|| {
        BenchSuiteError::Parse(format!("missing DOGFOOD_BENCH output line:\n{stdout}"))
    })?;

    // 5. Run naive Rust UTF-8 baseline scan over the exact same TCB chunks (warmed).
    // Build forbidden token needles dynamically so zero literal forbidden tokens appear in source.
    let allow_attr_needle = ["#[", "allow("].concat();
    let nix_store_needle = ["/", "nix", "/", "store", "/"].concat();
    let mut rust_violations: u64 = 0;
    for _ in 0..cfg.warmup_iters {
        let mut acc = 0u64;
        for chunk in &all_chunks_utf8 {
            acc |= naive_rust_utf8_hygiene_scan(
                black_box(chunk.as_str()),
                &allow_attr_needle,
                &nix_store_needle,
            );
        }
        let _ = black_box(acc);
    }

    let t0 = Instant::now();
    for _ in 0..cfg.measured_iters {
        let mut iter_viol = 0u64;
        for chunk in &all_chunks_utf8 {
            let rc = naive_rust_utf8_hygiene_scan(
                black_box(chunk.as_str()),
                &allow_attr_needle,
                &nix_store_needle,
            );
            if rc != 0 {
                iter_viol += 1;
            }
        }
        rust_violations = black_box(iter_viol);
    }
    let dt_rust_ns = t0.elapsed().as_nanos().max(1) as f64;
    let rust_ms_per_pass = (dt_rust_ns / f64::from(cfg.measured_iters)) / 1e6;
    let rust_mb_per_sec =
        ((tcb_total_bytes as f64) * f64::from(cfg.measured_iters)) / (dt_rust_ns / 1_000.0);

    let mut parity_mismatches: u64 = 0;
    if scanned_bytes != tcb_total_bytes {
        parity_mismatches = parity_mismatches.saturating_add(1);
    }
    if nssa_violations != rust_violations {
        parity_mismatches = parity_mismatches.saturating_add(1);
    }
    if nssa_prep_checksum != ref_prep_checksum {
        parity_mismatches = parity_mismatches.saturating_add(1);
    }
    let alpha_prep_idempotence_verified = prep_idem_flag == 1;
    let parity_passed = nssa_violations == 0
        && rust_violations == 0
        && parity_mismatches == 0
        && abi_clobbers == 0
        && alpha_prep_idempotence_verified;

    if !parity_passed {
        return Err(BenchSuiteError::Parity(format!(
            "dogfood TCB scan parity failed: nssa_viol={nssa_violations}, rust_viol={rust_violations}, mismatches={parity_mismatches}, clobbers={abi_clobbers}, prep_idem={alpha_prep_idempotence_verified}"
        )));
    }

    let speedup = if nssa_hygiene_ms > 0.0 {
        rust_ms_per_pass / nssa_hygiene_ms
    } else {
        0.0
    };

    Ok(DogfoodScanBenchReport {
        tcb_file_count: tcb_files.len(),
        tcb_chunk_count: all_chunks_utf8.len(),
        tcb_total_bytes,
        warmup_iters: cfg.warmup_iters,
        measured_iters: cfg.measured_iters,
        hygiene_code_bytes: fast_scan.text_bytes.len(),
        hygiene_code_blake3: fast_scan.text_blake3,
        alpha_prep_code_bytes: fast_prep.text_bytes.len(),
        alpha_prep_code_blake3: fast_prep.text_blake3,
        nssa_violations_found: nssa_violations,
        rust_baseline_violations_found: rust_violations,
        parity_mismatches,
        abi_clobbers,
        alpha_prep_idempotence_verified,
        nssa_hygiene_ms_per_full_scan: nssa_hygiene_ms,
        nssa_hygiene_mb_per_sec: nssa_hygiene_mbs,
        nssa_alpha_prep_ms_per_full_scan: nssa_prep_ms,
        nssa_alpha_prep_mb_per_sec: nssa_prep_mbs,
        rust_baseline_ms_per_full_scan: rust_ms_per_pass,
        rust_baseline_mb_per_sec: rust_mb_per_sec,
        hygiene_speedup_vs_rust_baseline: speedup,
        parity_passed,
    })
}
