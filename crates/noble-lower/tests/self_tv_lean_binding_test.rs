#![forbid(unsafe_code)]
//! Rust-to-Lean Machine-Byte Binding & >= 5,000 Live AMD Zen 5 `PROT_NONE` + Poisoned-Stack
//! Fuzzing Suite for `NobleSelfTvCheckersByteProof.lean` and `kernels/verify/tv_autovec_equiv.nssa`.
//!
//! Verifies:
//! 1. Direct parsing of `verification/gpu-lower/proofs/NobleSelfTvCheckersByteProof.lean`:
//!    - Zero `sorry`, `admit`, `native_decide`, `bv_decide`, or custom `axiom` declarations.
//!    - Exact byte-for-byte equality between the 37 Lean segments (`tvAutovecSeg0..tvAutovecSeg36`,
//!      2,325 B) and live `compile_store_world_ssa_fast("kernels/verify/tv_autovec_equiv.nssa")`.
//!    - Exact byte-for-byte equality for bound prologue/epilogue byte sequences and total lengths
//!      of `tv_cfg_regalloc.nssa` (9,448 B) and `tv_peephole_equiv.nssa` (8,639 B).
//! 2. `6,000` (`>= 5,000`) live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` 4 KiB
//!    poisoned-stack + System V callee-saved/RSP canary calls against the compiled x86-64
//!    `tv_autovec_equiv.nssa` binary across randomized positive multi-record batches and all 10
//!    distinct fail-closed reject classes (`-1..-10`), asserting `0` mismatches, `0` SIGSEGV,
//!    and `0` callee-saved/RSP clobbers.
//! 3. Live Bun `wasm32` (`WebAssembly.validate` + execution) parity check on `tv_autovec_equiv.nssa`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::nssa_fast_codegen::{
    compile_store_world_ssa_fast, encode_autovec_tv_batch, verify_autovec_tv_witness_eval,
    AutoVecTvWitness, TV_AUTOVEC_HOST_ISA_AVX2,
};
use noble_lower::wasm_emit::{lower_store_world_to_wasm, WasmEmitOptions};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn work_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "noble_self_tv_lean_binding_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp workdir");
    dir
}

fn find_c_compiler() -> String {
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty()
                && (Path::new(trimmed).is_file()
                    || Command::new(trimmed)
                        .arg("--version")
                        .output()
                        .is_ok_and(|o| o.status.success()))
            {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn find_bun_binary() -> Option<String> {
    for env_key in ["NOBLE_BUN_BIN", "BUN_BIN"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty()
                && (Path::new(trimmed).is_file()
                    || Command::new(trimmed)
                        .arg("--version")
                        .output()
                        .is_ok_and(|o| o.status.success()))
            {
                return Some(trimmed.to_string());
            }
        }
    }
    if Command::new("bun")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        return Some("bun".to_string());
    }
    None
}

/// Parse `def <name> : List UInt8 := [ ... ]` directly from a Lean source file.
fn parse_lean_byte_list(lean_src: &str, def_name: &str) -> Vec<u8> {
    let needle = format!("def {def_name} : List UInt8 :=");
    let start = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in NobleSelfTvCheckersByteProof.lean"));
    let after = &lean_src[start + needle.len()..];
    let lb = after
        .find('[')
        .unwrap_or_else(|| panic!("missing `[` for `{def_name}`"));
    let rb = after[lb + 1..]
        .find(']')
        .unwrap_or_else(|| panic!("missing `]` for `{def_name}`"));
    let body = &after[lb + 1..lb + 1 + rb];
    let mut out = Vec::new();
    for raw_tok in body.split(',') {
        let tok = raw_tok.trim();
        if tok.is_empty() {
            continue;
        }
        let val = if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            u8::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid hex byte `{tok}` in `{def_name}`: {e}"))
        } else {
            tok.parse::<u8>()
                .unwrap_or_else(|e| panic!("invalid decimal byte `{tok}` in `{def_name}`: {e}"))
        };
        out.push(val);
    }
    out
}

/// Parse `def <name> : Nat := <value>` directly from a Lean source file.
fn parse_lean_nat_const(lean_src: &str, def_name: &str) -> usize {
    let needle = format!("def {def_name} : Nat :=");
    let start = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in NobleSelfTvCheckersByteProof.lean"));
    let after = lean_src[start + needle.len()..].trim_start();
    let tok = after
        .split_whitespace()
        .next()
        .unwrap_or_else(|| panic!("missing value for `{def_name}`"));
    tok.parse::<usize>()
        .unwrap_or_else(|e| panic!("invalid Nat `{tok}` for `{def_name}`: {e}"))
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

// ============================================================================
// System V Callee-Saved + RSP Canary + 4 KiB 0xA5A5A5A5DEADBEEF Poisoned Stack
// ============================================================================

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

const ZEN5_FUZZ_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern int64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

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

static void free_guarded(GuardedMem g) {
    munmap(g.base, g.data_size + 8192);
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

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static void put_u64(uint8_t *p, size_t off, uint64_t v) { memcpy(p + off, &v, 8); }
static uint64_t get_u64(const uint8_t *p, size_t off) { uint64_t v = 0; memcpy(&v, p + off, 8); return v; }

static const uint64_t AV_MAGIC = 0x4156454354563031ULL;

static void write_valid_record(uint8_t *buf, size_t idx, uint64_t variant, uint64_t *rng) {
    size_t rb = 64 + idx * 128;
    uint64_t kind = 1, stride = 1, lane = 32, op = 1;
    uint64_t mon_op = 0, mon_id = 0, mon_assoc = 0;
    uint64_t stream = 1, swar = 1, pre_br = 0;
    uint64_t cursor = (uint32_t)(xorshift64(rng) % 64);
    uint64_t in_buf = (uint32_t)(xorshift64(rng) % 16);
    uint64_t out_buf = UINT64_MAX;
    uint64_t acc = 0xFFFFFFFFULL;

    switch (variant % 7) {
        case 0: /* BYTE_SCAN 1-stream */
            kind = 1; lane = 32; op = 1; stream = 1; swar = 1; pre_br = xorshift64(rng) % 5;
            break;
        case 1: /* BYTE_SCAN 2-stream SWAR */
            kind = 1; lane = 32; op = 2; stream = 2; swar = 8; pre_br = xorshift64(rng) % 5;
            break;
        case 2: /* VEC_REDUCE ADD64 */
            kind = 2; lane = 4; op = 3; mon_op = 1; mon_id = 0; mon_assoc = 1;
            acc = (cursor + in_buf + 100) & 0xFFFFU;
            break;
        case 3: /* VEC_REDUCE ADD32 */
            kind = 2; lane = 8; op = 4; mon_op = 2; mon_id = 0; mon_assoc = 1;
            acc = (cursor + in_buf + 100) & 0xFFFFU;
            break;
        case 4: /* VEC_REDUCE XOR64 */
            kind = 2; lane = 4; op = 5; mon_op = 3; mon_id = 0; mon_assoc = 1;
            acc = (cursor + in_buf + 100) & 0xFFFFU;
            break;
        case 5: /* VEC_REDUCE AND64 */
            kind = 2; lane = 4; op = 6; mon_op = 4; mon_id = UINT64_MAX; mon_assoc = 1;
            acc = (cursor + in_buf + 100) & 0xFFFFU;
            break;
        default: /* VEC_REDUCE OR64 */
            kind = 2; lane = 4; op = 7; mon_op = 5; mon_id = 0; mon_assoc = 1;
            acc = (cursor + in_buf + 100) & 0xFFFFU;
            break;
    }

    uint64_t meta = stream | (swar << 8) | (1ULL << 16) | (32ULL << 24) |
                    ((32ULL + (xorshift64(rng) % 33ULL)) << 32) |
                    (1ULL << 40) | (0ULL << 48) | (pre_br << 56);
    uint64_t slots = (cursor & 0xFFFFFFFFULL) | ((acc & 0xFFFFFFFFULL) << 32);

    put_u64(buf, rb + 0, kind);
    put_u64(buf, rb + 8, stride);
    put_u64(buf, rb + 16, lane);
    put_u64(buf, rb + 24, op);
    put_u64(buf, rb + 32, mon_op);
    put_u64(buf, rb + 40, mon_id);
    put_u64(buf, rb + 48, mon_assoc);
    put_u64(buf, rb + 56, 0);
    put_u64(buf, rb + 64, 0);
    put_u64(buf, rb + 72, lane);
    put_u64(buf, rb + 80, in_buf);
    put_u64(buf, rb + 88, out_buf);
    put_u64(buf, rb + 96, meta);
    put_u64(buf, rb + 104, 7);
    put_u64(buf, rb + 112, slots);
    put_u64(buf, rb + 120, 0);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: zen5_fuzz tv_autovec_equiv.bin\n");
        return 2;
    }
    GuardedMem code = load_guarded_rx(argv[1]);
    GuardedMem wbuf = alloc_guarded_rw(32768);
    GuardedMem work = alloc_guarded_rw(4096);

    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    const uint64_t TOTAL = 6000;
    uint64_t pos_ok = 0;
    uint64_t neg_ok = 0;
    uint64_t neg_hist[11] = {0};
    uint64_t mismatches = 0;
    uint64_t clobbers = 0;

    for (uint64_t t = 0; t < TOTAL; t++) {
        if (mprotect(wbuf.data, 32768, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); return 2; }
        memset(wbuf.data, 0, 32768);

        uint64_t nrecs = 1 + (xorshift64(&rng) % 12ULL);
        put_u64(wbuf.data, 0, AV_MAGIC);
        put_u64(wbuf.data, 8, 1);
        put_u64(wbuf.data, 16, nrecs);
        put_u64(wbuf.data, 24, 7);
        for (uint64_t r = 0; r < nrecs; r++) {
            write_valid_record(wbuf.data, (size_t)r, t + r, &rng);
        }

        uint64_t wlen = 64 + nrecs * 128;
        uint64_t flags = 0;
        int64_t exp_rc = 1;

        /* First 2000 cases: valid multi-record batches; remaining 4000 cases: cycle all 10 reject codes */
        if (t >= 2000) {
            uint64_t cls = ((t - 2000) % 10) + 1; /* 1..10 -> expected -1..-10 */
            size_t bad_idx = (size_t)(xorshift64(&rng) % nrecs);
            size_t rb = 64 + bad_idx * 128;
            exp_rc = -(int64_t)cls;
            switch (cls) {
                case 1: /* truncated / flags / num_recs=0 */
                    if (t % 3 == 0) { wlen -= (1 + (xorshift64(&rng) % 64)); }
                    else if (t % 3 == 1) { flags = 1 + (xorshift64(&rng) % 7); }
                    else { put_u64(wbuf.data, 16, 0); }
                    break;
                case 2: /* bad magic / version / reserved */
                    if (t % 3 == 0) { put_u64(wbuf.data, 0, AV_MAGIC ^ 1ULL); }
                    else if (t % 3 == 1) { put_u64(wbuf.data, 8, 2); }
                    else { put_u64(wbuf.data, rb + 120, 1); }
                    break;
                case 3: /* bad stride / swar_step */
                    if (t % 2 == 0) { put_u64(wbuf.data, rb + 8, 2 + (xorshift64(&rng) % 7)); }
                    else {
                        uint64_t meta = get_u64(wbuf.data, rb + 96);
                        meta = (meta & ~(0xFFULL << 8)) | (4ULL << 8);
                        put_u64(wbuf.data, rb + 96, meta);
                    }
                    break;
                case 4: /* bad kind / lane width */
                    if (t % 2 == 0) { put_u64(wbuf.data, rb + 16, 16); }
                    else { put_u64(wbuf.data, rb + 0, 3); }
                    break;
                case 5: /* bad opcode / monoid */
                    if (get_u64(wbuf.data, rb + 0) == 2) {
                        if (t % 2 == 0) { put_u64(wbuf.data, rb + 48, 0); }
                        else { put_u64(wbuf.data, rb + 40, get_u64(wbuf.data, rb + 40) ^ 1ULL); }
                    } else {
                        put_u64(wbuf.data, rb + 24, 99);
                    }
                    break;
                case 6: /* loop-carried dep / acc alias */
                    put_u64(wbuf.data, rb + 56, 1 + (xorshift64(&rng) % 7));
                    break;
                case 7: /* unsafe pre-break / control-flow */
                    if (t % 2 == 0) { put_u64(wbuf.data, rb + 64, 1 + (xorshift64(&rng) % 3)); }
                    else {
                        uint64_t meta = get_u64(wbuf.data, rb + 96);
                        meta = (meta & ~(0xFFULL << 56)) | (5ULL << 56);
                        put_u64(wbuf.data, rb + 96, meta);
                    }
                    break;
                case 8: /* missing tail / bad tail_bound */
                    if (t % 2 == 0) {
                        uint64_t meta = get_u64(wbuf.data, rb + 96);
                        meta &= ~(0xFFULL << 16);
                        put_u64(wbuf.data, rb + 96, meta);
                    } else {
                        put_u64(wbuf.data, rb + 72, 16);
                    }
                    break;
                case 9: /* buffer aliasing / store */
                    if (t % 2 == 0) {
                        put_u64(wbuf.data, rb + 88, get_u64(wbuf.data, rb + 80));
                    } else {
                        uint64_t meta = get_u64(wbuf.data, rb + 96);
                        meta = (meta & ~(0xFFULL << 48)) | (1ULL << 48);
                        put_u64(wbuf.data, rb + 96, meta);
                    }
                    break;
                default: /* missing AVX2 ISA */
                    put_u64(wbuf.data, 24, 3);
                    break;
            }
        }

        if (mprotect(wbuf.data, 32768, PROT_READ) != 0) { perror("mprotect ro"); return 2; }
        memset(work.data, 0xA5, 4096);

        uint64_t clob = 0;
        int64_t got = call_abi_checked(
            code.data,
            (uint64_t)(uintptr_t)wbuf.data,
            (uint64_t)(uintptr_t)work.data,
            wlen,
            flags,
            &clob
        );
        if (clob != 0) clobbers++;
        int64_t work_rc = (int64_t)get_u64(work.data, 0);
        uint64_t work_checked = get_u64(work.data, 16);
        int ok = (got == exp_rc) && (work_rc == exp_rc) &&
                 (exp_rc == 1 ? (work_checked == nrecs) : 1);
        if (!ok) {
            fprintf(stderr, "FUZZ_MISMATCH t=%" PRIu64 " got=%" PRId64 " work_rc=%" PRId64 " exp=%" PRId64 "\n",
                    t, got, work_rc, exp_rc);
            mismatches++;
            break;
        }
        if (exp_rc == 1) {
            pos_ok++;
        } else {
            neg_ok++;
            neg_hist[(size_t)(-exp_rc)]++;
        }
    }

    printf("ZEN5_FUZZ_RESULT total=%" PRIu64 " pos=%" PRIu64 " neg=%" PRIu64 " mismatches=%" PRIu64 " clobbers=%" PRIu64 " neg_min=%" PRIu64 "\n",
           pos_ok + neg_ok, pos_ok, neg_ok, mismatches, clobbers, neg_hist[1]);
    for (int k = 1; k <= 10; k++) {
        if (neg_hist[k] < 400) {
            fprintf(stderr, "UNDERCOVERED_NEG_CLASS -%d count=%" PRIu64 "\n", k, neg_hist[k]);
            mismatches++;
        }
    }

    free_guarded(wbuf);
    free_guarded(work);
    free_guarded(code);
    return (mismatches == 0 && clobbers == 0 && pos_ok == 2000 && neg_ok == 4000) ? 0 : 1;
}
"#;

/// Strip Lean `-- ...` line comments and nested `/- ... -/` block comments for code-only scanning.
fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < bytes.len() {
        if depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            if depth == 0 {
                out.push(bytes[i] as char);
            }
            i += 1;
        }
    }
    out
}

#[test]
fn lean_byte_proof_matches_live_compiled_tv_checkers() {
    let root = repo_root();
    let lean_path = root.join("verification/gpu-lower/proofs/NobleSelfTvCheckersByteProof.lean");
    let lean_src = fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("read {}: {e}", lean_path.display()));
    let lean_code_only = strip_lean_comments(&lean_src);

    // Verify zero forbidden proof shortcuts in NobleSelfTvCheckersByteProof.lean code.
    for forbidden in ["sorry", "admit", "native_decide", "bv_decide", "\naxiom "] {
        assert!(
            !lean_code_only.contains(forbidden),
            "NobleSelfTvCheckersByteProof.lean code MUST NOT contain `{forbidden}`"
        );
    }

    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // 1. Parse all 37 segments of `tvAutovecEquivX86Bytes` and assert byte-for-byte equality
    //    with live compiled `kernels/verify/tv_autovec_equiv.nssa`.
    let mut lean_autovec_bytes = Vec::new();
    for seg_idx in 0..37usize {
        let seg = parse_lean_byte_list(&lean_src, &format!("tvAutovecSeg{seg_idx}"));
        if seg_idx < 36 {
            assert_eq!(seg.len(), 64, "tvAutovecSeg{seg_idx} must be 64 bytes");
        }
        lean_autovec_bytes.extend_from_slice(&seg);
    }
    let autovec_src = fs::read_to_string(root.join("kernels/verify/tv_autovec_equiv.nssa"))
        .expect("read tv_autovec_equiv.nssa");
    let autovec_art = compile_store_world_ssa_fast(&autovec_src, &reg)
        .expect("compile tv_autovec_equiv.nssa");
    assert_eq!(
        lean_autovec_bytes.len(),
        autovec_art.text_bytes.len(),
        "Lean tvAutovecEquivX86Bytes length mismatch vs live compiled tv_autovec_equiv.nssa"
    );
    assert_eq!(
        lean_autovec_bytes, autovec_art.text_bytes,
        "Lean tvAutovecEquivX86Bytes MUST match live compiled tv_autovec_equiv.nssa byte-for-byte"
    );

    // 2. Assert byte-for-byte equality of bound sibling checker prologues/epilogues & lengths.
    let cfg_src = fs::read_to_string(root.join("kernels/verify/tv_cfg_regalloc.nssa"))
        .expect("read tv_cfg_regalloc.nssa");
    let cfg_art = compile_store_world_ssa_fast(&cfg_src, &reg).expect("compile tv_cfg_regalloc");
    let cfg_total = parse_lean_nat_const(&lean_src, "tvCfgRegAllocTotalBytes");
    let cfg_ep_off = parse_lean_nat_const(&lean_src, "tvCfgRegAllocEpilogueOff");
    let cfg_pro = parse_lean_byte_list(&lean_src, "tvCfgRegAllocPrologueBytes");
    let cfg_epi = parse_lean_byte_list(&lean_src, "tvCfgRegAllocEpilogueBytes");
    assert_eq!(cfg_total, cfg_art.text_bytes.len());
    assert_eq!(cfg_pro.as_slice(), &cfg_art.text_bytes[..cfg_pro.len()]);
    assert_eq!(
        cfg_epi.as_slice(),
        &cfg_art.text_bytes[cfg_ep_off..cfg_ep_off + cfg_epi.len()]
    );

    let peep_src = fs::read_to_string(root.join("kernels/verify/tv_peephole_equiv.nssa"))
        .expect("read tv_peephole_equiv.nssa");
    let peep_art =
        compile_store_world_ssa_fast(&peep_src, &reg).expect("compile tv_peephole_equiv");
    let peep_total = parse_lean_nat_const(&lean_src, "tvPeepholeEquivTotalBytes");
    let peep_ep_off = parse_lean_nat_const(&lean_src, "tvPeepholeEquivEpilogueOff");
    let peep_pro = parse_lean_byte_list(&lean_src, "tvPeepholeEquivPrologueBytes");
    let peep_epi = parse_lean_byte_list(&lean_src, "tvPeepholeEquivEpilogueBytes");
    assert_eq!(peep_total, peep_art.text_bytes.len());
    assert_eq!(peep_pro.as_slice(), &peep_art.text_bytes[..peep_pro.len()]);
    assert_eq!(
        peep_epi.as_slice(),
        &peep_art.text_bytes[peep_ep_off..peep_ep_off + peep_epi.len()]
    );

    // 3. Cross-check wasm32 lowering + Bun WebAssembly.validate & execution on a valid witness.
    let prog = parse_store_world_ssa(&autovec_src, &reg).expect("parse tv_autovec_equiv.nssa");
    let sample_rec = AutoVecTvWitness {
        kind: 1,
        stride: 1,
        lane_width: 32,
        opcode: 1,
        monoid_op: 0,
        monoid_identity: 0,
        monoid_assoc_flag: 0,
        loop_carried_dep_flags: 0,
        unsafe_cf_flags: 0,
        tail_bound: 32,
        in_buf_id: 1,
        out_buf_id: u64::MAX,
        stream_count: 1,
        swar_step: 1,
        has_scalar_tail: 1,
        vec_chunk_bytes: 32,
        trip_min_vec: 32,
        disjoint_flag: 1,
        store_count: 0,
        pre_break_count: 0,
        record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
        cursor_slot: 4,
        acc_slot: u32::MAX,
    };
    let batch = encode_autovec_tv_batch(TV_AUTOVEC_HOST_ISA_AVX2, &[sample_rec]);
    assert_eq!(
        verify_autovec_tv_witness_eval(&prog, &batch).expect("eval sample batch"),
        1
    );
    let wasm_opts = WasmEmitOptions::defined_memory(1, Some(2)).expect("wasm opts");
    let wasm_art = lower_store_world_to_wasm(&prog, &wasm_opts).expect("lower to wasm");
    let bun = find_bun_binary()
        .expect("bun must be available via NOBLE_BUN_BIN, BUN_BIN, or PATH");
    let dir = work_dir("wasm_bind");
    let payload_path = dir.join("wasm_bind.json");
    let payload = serde_json::json!({
        "wasm_hex": hex_encode(&wasm_art.wasm_bytes),
        "witness_hex": hex_encode(&batch.bytes[..batch.witness_len as usize]),
        "wlen": batch.witness_len.to_string(),
    })
    .to_string();
    fs::write(&payload_path, &payload).expect("write payload");
    let out = Command::new(&bun)
        .arg("-e")
        .arg(
            r#"
const fs = require("fs");
const req = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
const toBytes = (h) => { const a = new Uint8Array(h.length / 2); for (let i = 0; i < a.length; i++) a[i] = parseInt(h.slice(i * 2, i * 2 + 2), 16); return a; };
const wb = toBytes(req.wasm_hex);
if (!WebAssembly.validate(wb)) throw new Error("invalid wasm");
const inst = new WebAssembly.Instance(new WebAssembly.Module(wb), {});
const u8 = new Uint8Array(inst.exports.memory.buffer);
u8.set(toBytes(req.witness_hex), 0);
const rc = BigInt.asIntN(64, BigInt(inst.exports.tv_autovec_equiv_check(0n, 32768n, BigInt(req.wlen), 0n)));
if (rc !== 1n) throw new Error("expected 1, got " + rc);
console.log("BIND_WASM_OK");
"#,
        )
        .arg(&payload_path)
        .output()
        .expect("run bun");
    assert!(
        out.status.success(),
        "bun binding check failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&dir);

    eprintln!(
        "LEAN_BINDING_OK: tv_autovec_equiv={}B (37/37 segs exact), tv_cfg_regalloc={}B (pro+epi exact), tv_peephole_equiv={}B (pro+epi exact), wasm32={}B",
        lean_autovec_bytes.len(),
        cfg_total,
        peep_total,
        wasm_art.wasm_bytes.len()
    );
}

#[test]
fn zen5_prot_none_6000_calls_on_tv_autovec_equiv() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let src = fs::read_to_string(root.join("kernels/verify/tv_autovec_equiv.nssa"))
        .expect("read tv_autovec_equiv.nssa");
    let prog = parse_store_world_ssa(&src, &reg).expect("parse tv_autovec_equiv.nssa");
    let art = compile_store_world_ssa_fast(&src, &reg).expect("compile tv_autovec_equiv.nssa");

    // Cross-check eval_store_world_ssa agrees on a representative positive witness.
    let base_rec = AutoVecTvWitness {
        kind: 2,
        stride: 1,
        lane_width: 4,
        opcode: 3,
        monoid_op: 1,
        monoid_identity: 0,
        monoid_assoc_flag: 1,
        loop_carried_dep_flags: 0,
        unsafe_cf_flags: 0,
        tail_bound: 4,
        in_buf_id: 1,
        out_buf_id: u64::MAX,
        stream_count: 1,
        swar_step: 1,
        has_scalar_tail: 1,
        vec_chunk_bytes: 32,
        trip_min_vec: 32,
        disjoint_flag: 1,
        store_count: 0,
        pre_break_count: 0,
        record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
        cursor_slot: 4,
        acc_slot: 5,
    };
    let pos_w = encode_autovec_tv_batch(TV_AUTOVEC_HOST_ISA_AVX2, &[base_rec]);
    assert_eq!(verify_autovec_tv_witness_eval(&prog, &pos_w).expect("eval pos"), 1);

    let dir = work_dir("zen5_fuzz");
    let bin_path = dir.join("tv_autovec_equiv.bin");
    let tramp_path = dir.join("tramp.S");
    let c_path = dir.join("zen5_fuzz.c");
    let exe_path = dir.join("zen5_fuzz");

    fs::write(&bin_path, &art.text_bytes).expect("write bin");
    fs::write(&tramp_path, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    fs::write(&c_path, ZEN5_FUZZ_HARNESS_C).expect("write zen5_fuzz.c");

    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&exe_path)
        .arg(&c_path)
        .arg(&tramp_path)
        .output()
        .expect("compile zen5_fuzz");
    assert!(
        build.status.success(),
        "zen5_fuzz compile failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(&bin_path)
        .output()
        .expect("run zen5_fuzz");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    eprintln!("zen5_fuzz stdout: {stdout}");
    if !stderr.is_empty() {
        eprintln!("zen5_fuzz stderr: {stderr}");
    }
    assert!(
        run.status.success(),
        "zen5_fuzz failed! stdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("total=6000 pos=2000 neg=4000 mismatches=0 clobbers=0"),
        "expected 6000 guarded calls with 0 mismatches & 0 clobbers, got: {stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}
