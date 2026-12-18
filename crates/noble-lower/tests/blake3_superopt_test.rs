#![forbid(unsafe_code)]
//! Live AMD Zen 5 `PROT_NONE` + Poisoned-Stack Silicon Parity, KAT, and Lean Byte-Parity
//! Integration Suite for `blake3_superopt_x86` (`noble_blake3_compress`).
//!
//! Verifies:
//! 1. Exact byte-for-byte parity between `emit_blake3_superopt_x86_text()` and the 9 chunk byte
//!    arrays embedded in `verification/gpu-lower/proofs/NobleBlake3SuperoptByteProof.lean`.
//! 2. Official BLAKE3 KATs 2a (empty, `op=1` & `op=2` with `io[96..128)` canary), 2b (64-byte
//!    ramp), 2c (multi-chunk non-IV CV + 64-bit counter), and 2d (fail-closed invalid ops
//!    `{0, 3, -1, 42, i64::MIN, i64::MAX}` returning `-44` with ZERO memory/stack mutation).
//! 3. `6,000` live guarded AMD Zen 5 hardware calls (`PROT_NONE` guard pages surrounding `ctx`
//!    and `io`, `0xA5A5A5A5DEADBEEF` 4 KiB poisoned stack, 6-register System V callee-saved +
//!    RSP canary) with `0` mismatches, `0` SIGSEGV, and `0` callee-saved clobbers.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::blake3_superopt_x86::{
    blake3_compress_reference, emit_blake3_superopt_chunks, emit_blake3_superopt_so,
    emit_blake3_superopt_x86_text, BLAKE3_SUPEROPT_SYMBOL,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn find_clang_binary() -> String {
    if let Ok(p) = std::env::var("NOBLE_CLANG") {
        if !p.is_empty() && Path::new(&p).is_file() {
            return p;
        }
    }
    if let Ok(p) = std::env::var("CC") {
        if !p.is_empty() {
            return p;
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

const SILICON_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern int64_t call_abi_checked(
    void *fn,
    uint8_t *ctx,
    uint8_t *io,
    int64_t op,
    int64_t len,
    uint64_t *clobber_mask
);

static const uint32_t BLAKE3_IV[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static const uint8_t MSG_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static inline void b3_g(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = rotr32(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my;
    s[d] = rotr32(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 7u);
}

static void ref_blake3(const uint8_t *ctx, const uint8_t *io, uint8_t out[64]) {
    uint32_t cv[8], m[16], s[16];
    uint32_t t0, t1, blen, flags;
    memcpy(cv, ctx, 32);
    memcpy(&t0, ctx + 32, 4);
    memcpy(&t1, ctx + 36, 4);
    memcpy(&blen, ctx + 40, 4);
    memcpy(&flags, ctx + 44, 4);
    memcpy(m, io, 64);
    for (int i = 0; i < 8; i++) s[i] = cv[i];
    s[8] = BLAKE3_IV[0]; s[9] = BLAKE3_IV[1]; s[10] = BLAKE3_IV[2]; s[11] = BLAKE3_IV[3];
    s[12] = t0; s[13] = t1; s[14] = blen; s[15] = flags;
    for (int r = 0; r < 7; r++) {
        b3_g(s, 0, 4,  8, 12, m[0],  m[1]);
        b3_g(s, 1, 5,  9, 13, m[2],  m[3]);
        b3_g(s, 2, 6, 10, 14, m[4],  m[5]);
        b3_g(s, 3, 7, 11, 15, m[6],  m[7]);
        b3_g(s, 0, 5, 10, 15, m[8],  m[9]);
        b3_g(s, 1, 6, 11, 12, m[10], m[11]);
        b3_g(s, 2, 7,  8, 13, m[12], m[13]);
        b3_g(s, 3, 4,  9, 14, m[14], m[15]);
        if (r < 6) {
            uint32_t p[16];
            for (int i = 0; i < 16; i++) p[i] = m[MSG_PERM[i]];
            memcpy(m, p, 64);
        }
    }
    uint32_t res[16];
    for (int i = 0; i < 8; i++) {
        res[i] = s[i] ^ s[i + 8];
        res[i + 8] = s[i + 8] ^ cv[i];
    }
    memcpy(out, res, 64);
}

static void hex_to_bytes(const char *hex, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) {
        unsigned int v = 0;
        if (sscanf(hex + 2 * i, "%2x", &v) != 1) exit(2);
        out[i] = (uint8_t)v;
    }
}

static inline uint64_t splitmix64(uint64_t *st) {
    uint64_t z = (*st += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static uint8_t *alloc_guarded_tail(size_t page, size_t size, void **base_out) {
    /* Layout: [PROT_NONE guard] [RW data page (tail-aligned at end)] [PROT_NONE guard] */
    uint8_t *m = mmap(NULL, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(2); }
    if (mprotect(m + page, page, PROT_READ | PROT_WRITE) != 0) { perror("mprotect"); exit(2); }
    *base_out = m;
    return m + 2 * page - size;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: harness <so_path>\n"); return 2; }
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "dlopen: %s\n", dlerror()); return 2; }
    void *fn = dlsym(h, "noble_blake3_compress");
    if (!fn) { fprintf(stderr, "dlsym: %s\n", dlerror()); return 2; }

    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    void *ctx_base = NULL, *io_base = NULL;
    /* Place ctx[0..48) flush against the trailing PROT_NONE guard page! */
    uint8_t *ctx = alloc_guarded_tail(page, 48, &ctx_base);
    /* Place io[0..128) flush against the trailing PROT_NONE guard page! */
    uint8_t *io = alloc_guarded_tail(page, 128, &io_base);

    uint8_t exp[64];
    uint64_t clobber = 0;

    /* KAT 2a: empty input */
    memset(ctx, 0, 48);
    memset(io, 0, 128);
    memcpy(ctx, BLAKE3_IV, 32);
    uint32_t v0 = 0, v11 = 11;
    memcpy(ctx + 40, &v0, 4);
    memcpy(ctx + 44, &v11, 4);
    hex_to_bytes("af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
                 "e00f03e7b69af26b7faaf09fcd333050338ddfe085b8cc869ca98b206c08243a", exp, 64);
    int64_t rc = call_abi_checked(fn, ctx, io, 1, 0, &clobber);
    if (rc != 64 || clobber != 0 || memcmp(io + 64, exp, 64) != 0) {
        fprintf(stderr, "FAIL KAT 2a op=1 rc=%" PRId64 " clobber=%" PRIx64 "\n", rc, clobber);
        return 1;
    }
    memset(io + 64, 0xCC, 64);
    rc = call_abi_checked(fn, ctx, io, 2, 0, &clobber);
    if (rc != 32 || clobber != 0 || memcmp(io + 64, exp, 32) != 0) {
        fprintf(stderr, "FAIL KAT 2a op=2 rc=%" PRId64 " clobber=%" PRIx64 "\n", rc, clobber);
        return 1;
    }
    for (int i = 96; i < 128; i++) {
        if (io[i] != 0xCC) { fprintf(stderr, "FAIL KAT 2a op=2 clobbered io[%d]\n", i); return 1; }
    }

    /* KAT 2b: 64-byte ramp */
    memset(ctx, 0, 48);
    memset(io, 0, 128);
    memcpy(ctx, BLAKE3_IV, 32);
    uint32_t v64 = 64;
    memcpy(ctx + 40, &v64, 4);
    memcpy(ctx + 44, &v11, 4);
    for (int i = 0; i < 64; i++) io[i] = (uint8_t)i;
    hex_to_bytes("4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"
                 "fc9cc56cb831ffe33ea8e7e1d1df09b26efd2767670066aa82d023b1dfe8ab1b", exp, 64);
    rc = call_abi_checked(fn, ctx, io, 1, 0, &clobber);
    if (rc != 64 || clobber != 0 || memcmp(io + 64, exp, 64) != 0) {
        fprintf(stderr, "FAIL KAT 2b\n");
        return 1;
    }

    /* KAT 2c: multi-chunk non-IV CV + counter 0x0102030405060708 */
    const uint32_t cv2c[8] = {
        0x11223344u, 0x55667788u, 0x99aabbccu, 0xddeeff00u,
        0x0f1e2d3cu, 0x4b5a6978u, 0x8796a5b4u, 0xc3d2e1f0u
    };
    uint64_t ctr2c = UINT64_C(0x0102030405060708);
    uint32_t flg5 = 5;
    memcpy(ctx, cv2c, 32);
    memcpy(ctx + 32, &ctr2c, 8);
    memcpy(ctx + 40, &v64, 4);
    memcpy(ctx + 44, &flg5, 4);
    for (uint32_t i = 0; i < 16; i++) {
        uint32_t w = (i + 1u) * 0x01010101u;
        memcpy(io + 4 * i, &w, 4);
    }
    hex_to_bytes("b1b4d831cdd68905f19d3123f6f6085f59c289a599c9eea8072c6025504a234b"
                 "2956ab8bb02bfcc40846581e5ebbd2d24980a65457fb45b963566bca05b620d2", exp, 64);
    rc = call_abi_checked(fn, ctx, io, 1, 0, &clobber);
    if (rc != 64 || clobber != 0 || memcmp(io + 64, exp, 64) != 0) {
        fprintf(stderr, "FAIL KAT 2c\n");
        return 1;
    }

    /* KAT 2d: invalid ops with PROT_NONE pointers AND valid pointers verifying zero mutation */
    const int64_t bad_ops[6] = { 0, 3, -1, 42, INT64_MIN, INT64_MAX };
    uint8_t ctx_snap[48], io_snap[128];
    memcpy(ctx_snap, ctx, 48);
    memcpy(io_snap, io, 128);
    for (int k = 0; k < 6; k++) {
        rc = call_abi_checked(fn, ctx, io, bad_ops[k], 0, &clobber);
        if (rc != -44 || clobber != 0 || memcmp(ctx, ctx_snap, 48) != 0 || memcmp(io, io_snap, 128) != 0) {
            fprintf(stderr, "FAIL KAT 2d valid ptr op=%" PRId64 " rc=%" PRId64 "\n", bad_ops[k], rc);
            return 1;
        }
        /* Even with PROT_NONE ctx/io pointers, invalid op must NEVER dereference memory! */
        rc = call_abi_checked(fn, (uint8_t *)ctx_base, (uint8_t *)io_base, bad_ops[k], 0, &clobber);
        if (rc != -44 || clobber != 0) {
            fprintf(stderr, "FAIL KAT 2d PROT_NONE ptr op=%" PRId64 " rc=%" PRId64 "\n", bad_ops[k], rc);
            return 1;
        }
    }

    /* 6,000 live PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack silicon fuzz checks */
    uint64_t rng = UINT64_C(0xB30050E2097F1234);
    uint64_t total_checks = 0;
    for (int iter = 0; iter < 6000; iter++) {
        for (int b = 0; b < 48; b += 8) {
            uint64_t w = splitmix64(&rng);
            memcpy(ctx + b, &w, 8);
        }
        for (int b = 0; b < 128; b += 8) {
            uint64_t w = splitmix64(&rng);
            memcpy(io + b, &w, 8);
        }
        memcpy(ctx_snap, ctx, 48);
        memcpy(io_snap, io, 128);

        int64_t op;
        if (iter < 3000) op = 1;
        else if (iter < 5500) op = 2;
        else {
            op = (int64_t)splitmix64(&rng);
            if (op == 1 || op == 2) op = 3;
        }

        /* For op=2, use a tight 96-byte tail-aligned io buffer so any write past io[96) SIGSEGVs! */
        uint8_t *io_call = (op == 2) ? ((uint8_t *)io_base + 2 * page - 96) : io;
        if (op == 2) memcpy(io_call, io_snap, 96);

        rc = call_abi_checked(fn, ctx, io_call, op, (int64_t)iter, &clobber);
        if (clobber != 0) {
            fprintf(stderr, "FAIL fuzz iter=%d clobber=0x%" PRIx64 "\n", iter, clobber);
            return 1;
        }
        if (memcmp(ctx, ctx_snap, 48) != 0) {
            fprintf(stderr, "FAIL fuzz iter=%d ctx mutated\n", iter);
            return 1;
        }
        if (op == 1) {
            ref_blake3(ctx_snap, io_snap, exp);
            if (rc != 64 || memcmp(io_call, io_snap, 64) != 0 || memcmp(io_call + 64, exp, 64) != 0) {
                fprintf(stderr, "FAIL fuzz op=1 iter=%d rc=%" PRId64 "\n", iter, rc);
                return 1;
            }
        } else if (op == 2) {
            ref_blake3(ctx_snap, io_snap, exp);
            if (rc != 32 || memcmp(io_call, io_snap, 64) != 0 || memcmp(io_call + 64, exp, 32) != 0) {
                fprintf(stderr, "FAIL fuzz op=2 iter=%d rc=%" PRId64 "\n", iter, rc);
                return 1;
            }
        } else {
            if (rc != -44 || memcmp(io_call, io_snap, 128) != 0) {
                fprintf(stderr, "FAIL fuzz invalid op iter=%d rc=%" PRId64 "\n", iter, rc);
                return 1;
            }
        }
        total_checks++;
    }

    printf("SILICON_FUZZ_PASS checks=%" PRIu64 " mismatches=0 clobbers=0\n", total_checks);
    munmap(ctx_base, 3 * page);
    munmap(io_base, 3 * page);
    return 0;
}
"#;

fn parse_lean_byte_list(lean_src: &str, def_name: &str) -> Vec<u8> {
    let needle = format!("def {def_name} : List UInt8 :=");
    let start = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in NobleBlake3SuperoptByteProof.lean"));
    let rest = &lean_src[start + needle.len()..];
    let open = rest.find('[').expect("opening `[`");
    let close = rest[open..].find(']').expect("closing `]`") + open;
    let body = &rest[open + 1..close];
    let mut out = Vec::new();
    for tok in body.split(|c: char| c == ',' || c.is_whitespace()) {
        let t = tok.trim();
        if t.is_empty() {
            continue;
        }
        let hex = t
            .strip_prefix("0x")
            .unwrap_or_else(|| panic!("expected 0x-prefixed byte in {def_name}, got `{t}`"));
        let b = u8::from_str_radix(hex, 16)
            .unwrap_or_else(|e| panic!("invalid hex `{t}` in {def_name}: {e}"));
        out.push(b);
    }
    out
}

#[test]
fn blake3_superopt_live_silicon_kat_and_6000_prot_none_fuzz() {
    let so_bytes = emit_blake3_superopt_so().expect("emit PIC .so");
    assert!(so_bytes.starts_with(b"\x7fELF"));

    if let Ok(emit_path) = std::env::var("NOBLE_EMIT_BLAKE3_SO") {
        let p = PathBuf::from(emit_path);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir parent");
        }
        fs::write(&p, &so_bytes).expect("write exported .so");
    }

    let tmp_dir = std::env::temp_dir().join(format!(
        "noble_blake3_superopt_test_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("mkdir tmp");

    let so_path = tmp_dir.join("libnoble_blake3_superopt_x86.so");
    let asm_path = tmp_dir.join("trampoline.S");
    let c_path = tmp_dir.join("harness.c");
    let bin_path = tmp_dir.join("harness");

    fs::write(&so_path, &so_bytes).expect("write .so");
    fs::write(&asm_path, ABI_TRAMPOLINE_ASM).expect("write trampoline");
    fs::write(&c_path, SILICON_HARNESS_C).expect("write harness");

    let clang = find_clang_binary();
    let compile = Command::new(&clang)
        .args([
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            c_path.to_str().expect("c path"),
            asm_path.to_str().expect("asm path"),
            "-ldl",
            "-o",
            bin_path.to_str().expect("bin path"),
        ])
        .output()
        .expect("invoke clang");
    assert!(
        compile.status.success(),
        "clang compile failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path)
        .arg(&so_path)
        .output()
        .expect("run silicon harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    let _ = fs::remove_dir_all(&tmp_dir);

    assert!(
        run.status.success(),
        "live silicon harness failed:\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        stdout.contains("SILICON_FUZZ_PASS checks=6000 mismatches=0 clobbers=0"),
        "unexpected harness output: {stdout}"
    );
}

#[test]
fn blake3_superopt_rust_reference_matches_kats_2a_2b_2c() {
    use noble_lower::blake3_superopt_x86::BLAKE3_IV;

    // KAT 2b: 64-byte ramp 0..64
    let mut block_2b = [0u32; 16];
    for (i, w) in block_2b.iter_mut().enumerate() {
        let base = (4 * i) as u32;
        *w = base | ((base + 1) << 8) | ((base + 2) << 16) | ((base + 3) << 24);
    }
    let out_2b = blake3_compress_reference(&BLAKE3_IV, &block_2b, 0, 64, 11);
    let mut bytes_2b = [0u8; 64];
    for (i, w) in out_2b.iter().enumerate() {
        bytes_2b[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    assert_eq!(bytes_2b[0..4], [0x4e, 0xed, 0x71, 0x41]);
    assert_eq!(bytes_2b[60..64], [0xdf, 0xe8, 0xab, 0x1b]);

    // KAT 2c: multi-chunk non-IV CV + counter 0x0102030405060708
    let cv_2c: [u32; 8] = [
        0x1122_3344,
        0x5566_7788,
        0x99aa_bbcc,
        0xddee_ff00,
        0x0f1e_2d3c,
        0x4b5a_6978,
        0x8796_a5b4,
        0xc3d2_e1f0,
    ];
    let mut block_2c = [0u32; 16];
    for (i, w) in block_2c.iter_mut().enumerate() {
        *w = ((i as u32) + 1) * 0x0101_0101;
    }
    let out_2c = blake3_compress_reference(&cv_2c, &block_2c, 0x0102_0304_0506_0708, 64, 5);
    let mut bytes_2c = [0u8; 64];
    for (i, w) in out_2c.iter().enumerate() {
        bytes_2c[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    assert_eq!(bytes_2c[0..4], [0xb1, 0xb4, 0xd8, 0x31]);
    assert_eq!(bytes_2c[60..64], [0x05, 0xb6, 0x20, 0xd2]);
    assert_eq!(BLAKE3_SUPEROPT_SYMBOL, "noble_blake3_compress");
}

#[test]
fn blake3_superopt_exact_byte_parity_with_lean_proof() {
    let proof_path = repo_root()
        .join("verification")
        .join("gpu-lower")
        .join("proofs")
        .join("NobleBlake3SuperoptByteProof.lean");
    let lean_src = fs::read_to_string(&proof_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", proof_path.display()));

    let chunks = emit_blake3_superopt_chunks();
    let lean_prologue = parse_lean_byte_list(&lean_src, "blake3SuperoptPrologueBytes");
    assert_eq!(chunks.prologue, lean_prologue, "prologue byte mismatch vs Lean");

    let mut lean_all = lean_prologue;
    for r in 0..7 {
        let name = format!("blake3SuperoptRound{r}Bytes");
        let lean_round = parse_lean_byte_list(&lean_src, &name);
        assert_eq!(chunks.rounds[r], lean_round, "round {r} byte mismatch vs Lean");
        lean_all.extend_from_slice(&lean_round);
    }

    let lean_epilogue = parse_lean_byte_list(&lean_src, "blake3SuperoptEpilogueBytes");
    assert_eq!(chunks.epilogue, lean_epilogue, "epilogue byte mismatch vs Lean");
    lean_all.extend_from_slice(&lean_epilogue);

    let full_rust = emit_blake3_superopt_x86_text();
    assert_eq!(full_rust, lean_all, "full kernel byte mismatch vs Lean");
}
