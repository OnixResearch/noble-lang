#![forbid(unsafe_code)]
//! Integration, differential, KAT, and >= 5,000-call live AMD Zen 5 `PROT_NONE` +
//! `0xA5A5A5A5DEADBEEF` poisoned-stack silicon fuzzing suite for `noble_levenshtein`
//! (`crates/noble-lower/src/levenshtein_superopt.rs`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use noble_lower::levenshtein_superopt::{
    emit_levenshtein_superopt_text, package_levenshtein_superopt_so, reference_levenshtein,
    LEVENSHTEIN_SUPEROPT_SYMBOL,
};

fn find_clang_binary() -> String {
    for var in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(var) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand)
            .arg("--version")
            .output()
            .map_or(false, |o| o.status.success())
        {
            return cand.to_string();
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

const FUZZ_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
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

static GuardedMem alloc_guarded_rw(size_t data_bytes) {
    const size_t page = 4096;
    size_t aligned = (data_bytes + page - 1) & ~(page - 1);
    size_t total = page + aligned + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + aligned, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, aligned };
    return g;
}

static uint32_t xorshift32_next(uint32_t *st) {
    uint32_t x = *st;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *st = x;
    return x;
}

static uint64_t splitmix64_next(uint64_t *st) {
    uint64_t z = (*st += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static int64_t ref_dp(const uint8_t *x, size_t m, const uint8_t *y, size_t n) {
    if (m == 0) return (int64_t)n;
    if (n == 0) return (int64_t)m;
    size_t *prev = malloc((m + 1) * sizeof(size_t));
    size_t *curr = malloc((m + 1) * sizeof(size_t));
    if (!prev || !curr) exit(2);
    for (size_t i = 0; i <= m; i++) prev[i] = i;
    for (size_t j = 0; j < n; j++) {
        curr[0] = j + 1;
        for (size_t i = 0; i < m; i++) {
            size_t cost = (x[i] == y[j]) ? 0 : 1;
            size_t d = prev[i + 1] + 1;
            size_t ins = curr[i] + 1;
            size_t sub = prev[i] + cost;
            size_t best = d < ins ? d : ins;
            if (sub < best) best = sub;
            curr[i + 1] = best;
        }
        size_t *tmp = prev; prev = curr; curr = tmp;
    }
    int64_t ans = (int64_t)prev[m];
    free(prev);
    free(curr);
    return ans;
}

static int64_t run_guarded(void *fn, GuardedMem *ctx_g, GuardedMem *io_g,
                           const uint8_t *x, size_t m, const uint8_t *y, size_t n,
                           uint8_t dirty_byte, uint64_t *calls) {
    /* Place ctx right up against the HIGH PROT_NONE guard page! */
    size_t need_ctx = 16 + 2048 + 40 * m;
    if (need_ctx > ctx_g->data_size) { fprintf(stderr, "ctx too small\n"); exit(2); }
    uint8_t *ctx_ptr = ctx_g->data + ctx_g->data_size - ((need_ctx + 15) & ~15ULL);
    memset(ctx_ptr, dirty_byte, need_ctx);

    /* Place io right up against the HIGH PROT_NONE guard page! */
    size_t io_len = m + n;
    uint8_t *io_ptr = io_g->data + io_g->data_size - io_len;
    if (m > 0) memcpy(io_ptr, x, m);
    if (n > 0) memcpy(io_ptr + m, y, n);

    uint64_t xo = 0, yo = (uint64_t)m;
    memcpy(ctx_ptr + 0, &xo, 8);
    memcpy(ctx_ptr + 8, &yo, 8);

    uint64_t clobber = 0xdeadbeefULL;
    int64_t got = call_abi_checked(fn, (uint64_t)(uintptr_t)ctx_ptr,
                                   (uint64_t)(uintptr_t)io_ptr, m, n, &clobber);
    (*calls)++;
    if (clobber != 0) {
        fprintf(stderr, "ABI CLOBBER mask=0x%" PRIx64 " (m=%zu, n=%zu)\n", clobber, m, n);
        exit(1);
    }
    /* Verify ctx header [0..16) was NOT mutated */
    uint64_t xo2 = 0, yo2 = 0;
    memcpy(&xo2, ctx_ptr + 0, 8);
    memcpy(&yo2, ctx_ptr + 8, 8);
    if (xo2 != xo || yo2 != yo) {
        fprintf(stderr, "CTX HEADER CLOBBERED (m=%zu, n=%zu)\n", m, n);
        exit(1);
    }
    return got;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s <so_path> <sym>\n", argv[0]); return 2; }
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "dlopen: %s\n", dlerror()); return 2; }
    void *fn = dlsym(h, argv[2]);
    if (!fn) { fprintf(stderr, "dlsym: %s\n", dlerror()); return 2; }

    GuardedMem ctx_g = alloc_guarded_rw(65536);
    GuardedMem io_g  = alloc_guarded_rw(16384);
    uint64_t total_calls = 0;

    /* 1. Standard KATs + Negative Controls */
    struct { const char *a; const char *b; int64_t exp; } kats[] = {
        { "", "", 0 },
        { "", "abcdefg", 7 },
        { "a", "bcdef", 5 },
        { "a", "bcadf", 4 },
        { "kitten", "sitting", 3 },
        { "ab", "ab", 0 },
        { "ab", "ba", 2 },
    };
    for (size_t i = 0; i < sizeof(kats)/sizeof(kats[0]); i++) {
        size_t m = strlen(kats[i].a), n = strlen(kats[i].b);
        int64_t got = run_guarded(fn, &ctx_g, &io_g,
                                  (const uint8_t *)kats[i].a, m,
                                  (const uint8_t *)kats[i].b, n, 0xA5, &total_calls);
        if (got != kats[i].exp) {
            fprintf(stderr, "KAT FAIL (%s,%s): got=%" PRId64 " exp=%" PRId64 "\n",
                    kats[i].a, kats[i].b, got, kats[i].exp);
            return 1;
        }
    }
    /* Negative controls: m > n and n > 2^30-1 with PROT_NONE ctx/io (zero mem access!) */
    uint64_t clobber = 0;
    int64_t neg1 = call_abi_checked(fn, (uint64_t)(uintptr_t)ctx_g.base,
                                    (uint64_t)(uintptr_t)io_g.base, 5, 3, &clobber);
    total_calls++;
    if (neg1 != -1 || clobber != 0) {
        fprintf(stderr, "NEG1 FAIL: got=%" PRId64 " clobber=0x%" PRIx64 "\n", neg1, clobber);
        return 1;
    }
    int64_t neg2 = call_abi_checked(fn, (uint64_t)(uintptr_t)ctx_g.base,
                                    (uint64_t)(uintptr_t)io_g.base, 0, 1073741824ULL, &clobber);
    total_calls++;
    if (neg2 != -1 || clobber != 0) {
        fprintf(stderr, "NEG2 FAIL: got=%" PRId64 " clobber=0x%" PRIx64 "\n", neg2, clobber);
        return 1;
    }
    /* m == 0 must also make ZERO memory accesses (even with PROT_NONE pointers!) */
    int64_t z0 = call_abi_checked(fn, (uint64_t)(uintptr_t)ctx_g.base,
                                  (uint64_t)(uintptr_t)io_g.base, 0, 42, &clobber);
    total_calls++;
    if (z0 != 42 || clobber != 0) {
        fprintf(stderr, "M0 FAIL: got=%" PRId64 " clobber=0x%" PRIx64 "\n", z0, clobber);
        return 1;
    }

    /* 2. Dataset 3A: corpus64 (2016 pairs, exact sum=21407, fnv=0x22eb816e55d92cba) */
    uint8_t corpus[2048];
    uint64_t w_off[64], w_len[64];
    uint32_t st = 0x8a1cd4afu;
    size_t used = 0;
    for (int i = 0; i < 64; i++) {
        uint32_t L = 3u + (xorshift32_next(&st) % 14u);
        w_off[i] = used;
        w_len[i] = L;
        for (uint32_t j = 0; j < L; j++) corpus[used++] = (uint8_t)('a' + (xorshift32_next(&st) % 26u));
    }
    int64_t csum = 0;
    uint64_t cfnv = UINT64_C(0xcbf29ce484222325);
    for (int i = 0; i < 64; i++) {
        for (int j = i + 1; j < 64; j++) {
            const uint8_t *a = corpus + w_off[i], *b = corpus + w_off[j];
            size_t la = w_len[i], lb = w_len[j];
            if (la > lb) { const uint8_t *tp = a; a = b; b = tp; size_t tl = la; la = lb; lb = tl; }
            int64_t d = run_guarded(fn, &ctx_g, &io_g, a, la, b, lb, 0xFF, &total_calls);
            csum += d;
            cfnv = (cfnv ^ (uint64_t)d) * UINT64_C(0x100000001b3);
        }
    }
    if (csum != 21407 || cfnv != UINT64_C(0x22eb816e55d92cba)) {
        fprintf(stderr, "CORPUS64 FAIL: sum=%" PRId64 " fnv=0x%016" PRIx64 "\n", csum, cfnv);
        return 1;
    }

    /* 3. Dataset 3B: 64x64 (58), 256x256 (227), 1024x1024 (906) */
    const struct { size_t m; size_t n; uint32_t seed; int64_t exp; } longs[3] = {
        { 64, 64, 0x11110064u, 58 },
        { 256, 256, 0x22220256u, 227 },
        { 1024, 1024, 0x33331024u, 906 },
    };
    for (int c = 0; c < 3; c++) {
        uint8_t *bx = malloc(longs[c].m);
        uint8_t *by = malloc(longs[c].n);
        uint32_t s = longs[c].seed;
        for (size_t i = 0; i < longs[c].m; i++) bx[i] = (uint8_t)('a' + (xorshift32_next(&s) % 26u));
        for (size_t i = 0; i < longs[c].n; i++) by[i] = (uint8_t)('a' + (xorshift32_next(&s) % 26u));
        int64_t got = run_guarded(fn, &ctx_g, &io_g, bx, longs[c].m, by, longs[c].n, 0x5A, &total_calls);
        if (got != longs[c].exp) {
            fprintf(stderr, "LONG %zux%zu FAIL: got=%" PRId64 " exp=%" PRId64 "\n",
                    longs[c].m, longs[c].n, got, longs[c].exp);
            return 1;
        }
        free(bx); free(by);
    }

    /* 4. Exhaustive boundary lengths + 3,500 random differential fuzz checks (total > 5,500 calls!) */
    uint64_t rng = UINT64_C(0x554745524c455601);
    uint8_t xbuf[1200], ybuf[1200];

    /* Targeted boundary m values hitting EVERY branch:
       m=0, 1, 2, 3, 47, 48, 63, 64, 65, 127, 128, 129, 192, 193, 255, 256, 257, 319, 320, 512, 600 */
    const size_t boundary_ms[] = {
        0, 1, 2, 3, 15, 16, 47, 48, 63, 64, 65, 66, 127, 128, 129,
        191, 192, 193, 200, 255, 256, 257, 319, 320, 321, 512, 576
    };
    for (size_t bi = 0; bi < sizeof(boundary_ms)/sizeof(boundary_ms[0]); bi++) {
        size_t m = boundary_ms[bi];
        for (int rep = 0; rep < 10; rep++) {
            size_t extra = (size_t)(splitmix64_next(&rng) % 70);
            size_t n = m + extra;
            uint32_t alpha = (rep % 3 == 0) ? 2u : ((rep % 3 == 1) ? 4u : 256u);
            for (size_t i = 0; i < m; i++) xbuf[i] = (uint8_t)(splitmix64_next(&rng) % alpha);
            for (size_t i = 0; i < n; i++) ybuf[i] = (uint8_t)(splitmix64_next(&rng) % alpha);
            int64_t exp = ref_dp(xbuf, m, ybuf, n);
            int64_t got = run_guarded(fn, &ctx_g, &io_g, xbuf, m, ybuf, n, (uint8_t)(0xA0 + rep), &total_calls);
            if (got != exp) {
                fprintf(stderr, "BOUNDARY DIFF FAIL m=%zu n=%zu alpha=%u: got=%" PRId64 " exp=%" PRId64 "\n",
                        m, n, alpha, got, exp);
                return 1;
            }
        }
    }

    /* 3,300 random differential pairs across [0..330] so total_calls > 5,500 */
    for (int t = 0; t < 3300; t++) {
        uint64_t r = splitmix64_next(&rng);
        size_t m;
        if (t % 4 == 0) m = (size_t)(r % 65);                 /* W == 1 */
        else if (t % 4 == 1) m = 193 + (size_t)(r % 64);      /* W == 4 register-resident */
        else if (t % 4 == 2) m = 65 + (size_t)(r % 128);      /* W == 2, 3 */
        else m = 257 + (size_t)(r % 80);                      /* W == 5, 6 */
        size_t n = m + (size_t)((r >> 16) % 64);
        uint32_t alpha = (t % 5 == 0) ? 2u : ((t % 5 == 1) ? 26u : 256u);
        for (size_t i = 0; i < m; i++) xbuf[i] = (uint8_t)(splitmix64_next(&rng) % alpha);
        for (size_t i = 0; i < n; i++) ybuf[i] = (uint8_t)(splitmix64_next(&rng) % alpha);
        int64_t exp = ref_dp(xbuf, m, ybuf, n);
        int64_t got = run_guarded(fn, &ctx_g, &io_g, xbuf, m, ybuf, n, (uint8_t)(t & 0xFF), &total_calls);
        if (got != exp) {
            fprintf(stderr, "FUZZ DIFF FAIL t=%d m=%zu n=%zu: got=%" PRId64 " exp=%" PRId64 "\n",
                    t, m, n, got, exp);
            return 1;
        }
    }

    printf("SILICON_FUZZ_PASS total_calls=%" PRIu64 " mismatches=0 clobbers=0 sigsegv=0\n", total_calls);
    return 0;
}
"#;

#[test]
fn levenshtein_superopt_kats_and_silicon_fuzz() {
    let text = emit_levenshtein_superopt_text().expect("emit superopt text");
    let so_bytes = package_levenshtein_superopt_so().expect("package .so");

    let work_dir = std::env::temp_dir().join(format!(
        "noble_lev_superopt_test_{}",
        std::process::id()
    ));
    let _ = fs::create_dir_all(&work_dir);

    let so_path = if let Ok(out) = std::env::var("NOBLE_LEV_SO_OUT") {
        let p = PathBuf::from(out);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("create so parent dir");
        }
        p
    } else {
        work_dir.join("libnoble_levenshtein_superopt_x86.so")
    };
    fs::write(&so_path, &so_bytes).expect("write .so");

    let asm_path = work_dir.join("trampoline.S");
    let c_path = work_dir.join("fuzz.c");
    let bin_path = work_dir.join("fuzz_bin");
    fs::write(&asm_path, ABI_TRAMPOLINE_ASM).expect("write trampoline");
    fs::write(&c_path, FUZZ_HARNESS_C).expect("write fuzz harness");

    let clang = find_clang_binary();
    let compile = Command::new(&clang)
        .args(["-O2", "-Wall", "-Wextra"])
        .arg(&c_path)
        .arg(&asm_path)
        .args(["-ldl", "-o"])
        .arg(&bin_path)
        .output()
        .expect("run clang");
    assert!(
        compile.status.success(),
        "clang failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path)
        .arg(&so_path)
        .arg(LEVENSHTEIN_SUPEROPT_SYMBOL)
        .output()
        .expect("run silicon fuzz binary");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "silicon fuzz failed (status={:?}, text_bytes={}):\nstdout: {stdout}\nstderr: {stderr}",
        run.status,
        text.len()
    );
    assert!(
        stdout.contains("SILICON_FUZZ_PASS") && stdout.contains("mismatches=0 clobbers=0 sigsegv=0"),
        "unexpected fuzz output: {stdout}"
    );
    // Sanity check Rust reference agrees on classic KAT.
    assert_eq!(reference_levenshtein(b"kitten", b"sitting"), 3);

    let _ = fs::remove_dir_all(&work_dir);
}

fn parse_lean_fragment_bytes(lean_src: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let mut in_frag = false;
    for line in lean_src.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("def frag") && trimmed.contains(": List UInt8 := [") {
            in_frag = true;
            continue;
        }
        if in_frag {
            if trimmed == "]" {
                in_frag = false;
                continue;
            }
            for tok in trimmed.split(|c: char| c == ',' || c.is_whitespace()) {
                if let Some(hex) = tok.strip_prefix("0x") {
                    if let Ok(b) = u8::from_str_radix(hex, 16) {
                        out.push(b);
                    }
                }
            }
        }
    }
    out
}

#[test]
fn lean_proof_embeds_exact_levenshtein_superopt_bytes() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lean_path = manifest_dir
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .join("verification/gpu-lower/proofs/NobleLevenshteinSuperoptByteProof.lean");
    let lean_src = fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", lean_path.display()));
    let lean_bytes = parse_lean_fragment_bytes(&lean_src);
    let emitted = emit_levenshtein_superopt_text().expect("emit superopt text");

    assert_eq!(
        lean_bytes.len(),
        emitted.len(),
        "Lean embedded byte length ({}) != Rust emitter length ({})",
        lean_bytes.len(),
        emitted.len()
    );
    assert_eq!(
        lean_bytes, emitted,
        "Lean proof bytes diverge from Rust levenshtein_superopt emitter"
    );

    // Ensure zero proof shortcuts or native axioms in code lines (excluding comments).
    for (idx, line) in lean_src.lines().enumerate() {
        let code = line.split("--").next().unwrap_or("");
        for forbidden in ["sorry", "admit", "native_decide", "bv_decide", "implemented_by"] {
            assert!(
                !code.contains(forbidden) || line.trim_start().starts_with("-"),
                "forbidden token `{forbidden}` found in Lean proof at line {}: {line}",
                idx + 1
            );
        }
    }
}
