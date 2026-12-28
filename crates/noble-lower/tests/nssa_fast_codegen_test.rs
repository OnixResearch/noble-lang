#![forbid(unsafe_code)]
//! Live AMD Zen 5 `PROT_NONE` + Poisoned-Stack Differential Parity, Generality Proof,
//! and Performance Suite for [`noble_lower::nssa_fast_codegen`].
//!
//! Verifies:
//! 1. All 4 unmodified production `.nssa` kernels compile purely from `.nssa` source via
//!    general-purpose IR passes (zero hardcoded kernel names / zero templates):
//!    - `kernels/crypto/adler32_swar.nssa` (`noble_adler32`)
//!    - `kernels/crypto/blake3_compress.nssa` (`noble_blake3_compress`)
//!    - `kernels/search/levenshtein.nssa` (`noble_levenshtein`)
//!    - `kernels/search/literal_find.nssa` (`noble_literal_find`)
//! 2. Six diverse synthetic/perturbed `.nssa` programs exercise every general compiler pass
//!    (32/64-bit rotates, `andn`, De Morgan, `Alu32`, `lea`, SIB folding, LICM, carry fusion,
//!    big-endian loads/stores, 20-live-variable Belady register pressure, `break_if` disjunctions,
//!    `iter_slot` live-out, `count_slot` mutation inside loop, variable shifts `shlx`/`shrx`)
//!    with exact semantic parity against `eval_store_world_ssa`!
//! 3. `>= 6,000` live guarded AMD Zen 5 hardware calls (`PROT_NONE` guard pages + 4 KiB
//!    `0xA5A5A5A5DEADBEEF` poisoned stack + 6-register System V callee-saved + RSP canary)
//!    with `0` mismatches, `0` ABI clobbers, and `0` SIGSEGVs!

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::nssa_fast_codegen::{compile_store_world_fast, compile_store_world_ssa_fast};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_lower::store_world_superopt::compile_store_world_ssa_superopt;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn find_clang_binary() -> String {
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(c) = std::env::var(env_key) {
            if !c.is_empty()
                && (Path::new(&c).is_file() || Command::new(&c).arg("--version").output().is_ok())
            {
                return c;
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand).arg("--version").output().is_ok() {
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

const SYNTH_SRC_1_ROT_MIX: &str = r#"
@pre writable_const 0 64
@pre writable_const 1 64
fn synth_rot_mix(buf.u8 %ctx, buf.u8 %io, %op: i64, %len: i64) -> i64 {
  %c0 = const 0
  %c4 = const 4
  %c5 = const 5
  %c7 = const 7
  %c8 = const 8
  %c12 = const 12
  %c13 = const 13
  %c16 = const 16
  %c19 = const 19
  %c25 = const 25
  %c48 = const 48
  %m32 = const 0xffffffff
  %mask64 = const 0x00ff00ff00ff00ff
  let mut %a = buf.load.u32 %ctx, %c0
  let mut %b = buf.load.u32 %ctx, %c4
  let mut %x = buf.load.u64 %io, %c0
  for %r in 0..%c5 {
    %s1 = i64.add %a, %b
    %s2 = i64.add %s1, %r
    %a = i64.and %s2, %m32
    %t = i64.xor %b, %a
    %tr = i64.shr %t, %c13
    %tl = i64.shl %t, %c19
    %to = i64.or %tr, %tl
    %b = i64.and %to, %m32
    %xe = i64.and %x, %mask64
    %xo = i64.xor %x, %xe
    %xr = i64.shr %xo, %c16
    %xl = i64.shl %xo, %c48
    %x = i64.or %xr, %xl
    %x = i64.add %x, %a
  }
  buf.store.u32 %io, %c8, %a
  buf.store.u32 %io, %c12, %b
  buf.store.u64 %io, %c16, %x
  %res = i64.xor %x, %op
  %res2 = i64.add %res, %len
  ret %res2
}
"#;

const SYNTH_SRC_2_BE_MEM: &str = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn synth_be_mem(buf.u8 %src, buf.u8 %dst, %k: i64, %n: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c2 = const 2
  %c3 = const 3
  %c4 = const 4
  %c8 = const 8
  %c16 = const 16
  %v8 = buf.load.u8 %src, %c0
  %v16 = buf.load_be.u16 %src, %c2
  %v32 = buf.load_be.u32 %src, %c4
  %v64 = buf.load_be.u64 %src, %c8
  buf.store.u8 %dst, %c0, %v8
  buf.store_be.u16 %dst, %c2, %v16
  buf.store_be.u32 %dst, %c4, %v32
  buf.store_be.u64 %dst, %c8, %v64
  %lim = i64.and %n, %c3
  let mut %acc = i64.add %v8, %v16
  %acc = i64.add %acc, %v32
  %acc = i64.xor %acc, %v64
  for %i in 0..%lim {
    %off = i64.shl %i, %c3
    %off16 = i64.add %off, %c16
    %w = buf.load.u64 %src, %off16
    %w2 = i64.xor %w, %k
    buf.store.u64 %dst, %off16, %w2
    %acc = i64.add %acc, %w2
  }
  ret %acc
}
"#;

const SYNTH_SRC_3_HIGH_PRESSURE_20: &str = r#"
@pre writable_const 0 160
@pre writable_const 1 160
fn synth_high_pressure_20(buf.u8 %ctx, buf.u8 %io, %seed: i64, %rounds: i64) -> i64 {
  %c0 = const 0
  %c3 = const 3
  %c4 = const 4
  %c8 = const 8
  %c16 = const 16
  %c24 = const 24
  %c32 = const 32
  %c40 = const 40
  %c48 = const 48
  %c56 = const 56
  %c64 = const 64
  %c72 = const 72
  %c80 = const 80
  %c88 = const 88
  %c96 = const 96
  %c104 = const 104
  %c112 = const 112
  %c120 = const 120
  %c128 = const 128
  %c136 = const 136
  %c144 = const 144
  %c152 = const 152

  let mut %s0 = buf.load.u64 %ctx, %c0
  let mut %s1 = buf.load.u64 %ctx, %c8
  let mut %s2 = buf.load.u64 %ctx, %c16
  let mut %s3 = buf.load.u64 %ctx, %c24
  let mut %s4 = buf.load.u64 %ctx, %c32
  let mut %s5 = buf.load.u64 %ctx, %c40
  let mut %s6 = buf.load.u64 %ctx, %c48
  let mut %s7 = buf.load.u64 %ctx, %c56
  let mut %s8 = buf.load.u64 %ctx, %c64
  let mut %s9 = buf.load.u64 %ctx, %c72
  let mut %s10 = buf.load.u64 %ctx, %c80
  let mut %s11 = buf.load.u64 %ctx, %c88
  let mut %s12 = buf.load.u64 %ctx, %c96
  let mut %s13 = buf.load.u64 %ctx, %c104
  let mut %s14 = buf.load.u64 %ctx, %c112
  let mut %s15 = buf.load.u64 %ctx, %c120
  let mut %s16 = buf.load.u64 %ctx, %c128
  let mut %s17 = buf.load.u64 %ctx, %c136
  let mut %s18 = buf.load.u64 %ctx, %c144
  let mut %s19 = buf.load.u64 %ctx, %c152

  for %r in 0..%c4 {
    %s0 = i64.add %s0, %s10
    %s1 = i64.xor %s1, %s11
    %s2 = i64.add %s2, %s12
    %s3 = i64.xor %s3, %s13
    %s4 = i64.add %s4, %s14
    %s5 = i64.xor %s5, %s15
    %s6 = i64.add %s6, %s16
    %s7 = i64.xor %s7, %s17
    %s8 = i64.add %s8, %s18
    %s9 = i64.xor %s9, %s19
    %s10 = i64.add %s10, %s1
    %s11 = i64.xor %s11, %s2
    %s12 = i64.add %s12, %s3
    %s13 = i64.xor %s13, %s4
    %s14 = i64.add %s14, %s5
    %s15 = i64.xor %s15, %s6
    %s16 = i64.add %s16, %s7
    %s17 = i64.xor %s17, %s8
    %s18 = i64.add %s18, %s9
    %s19 = i64.xor %s19, %s0
    %s0 = i64.xor %s0, %seed
  }

  buf.store.u64 %io, %c0, %s0
  buf.store.u64 %io, %c8, %s5
  buf.store.u64 %io, %c16, %s10
  buf.store.u64 %io, %c24, %s15
  buf.store.u64 %io, %c32, %s19

  %t0 = i64.add %s0, %s1
  %t1 = i64.add %t0, %s2
  %t2 = i64.add %t1, %s3
  %t3 = i64.add %t2, %s4
  %t4 = i64.add %t3, %s5
  %t5 = i64.add %t4, %s6
  %t6 = i64.add %t5, %s7
  %t7 = i64.add %t6, %s8
  %t8 = i64.add %t7, %s9
  %t9 = i64.add %t8, %s10
  %t10 = i64.add %t9, %s11
  %t11 = i64.add %t10, %s12
  %t12 = i64.add %t11, %s13
  %t13 = i64.add %t12, %s14
  %t14 = i64.add %t13, %s15
  %t15 = i64.add %t14, %s16
  %t16 = i64.add %t15, %s17
  %t17 = i64.add %t16, %s18
  %t18 = i64.add %t17, %s19
  %out = i64.xor %t18, %rounds
  ret %out
}
"#;

const SYNTH_SRC_4_BREAK_SHIFT_SIGNED: &str = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn synth_break_shift(buf.u8 %ctx, buf.u8 %io, %target: i64, %n: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c3 = const 3
  %c7 = const 7
  %c31 = const 31
  let mut %cnt = i64.and %n, %c31
  let mut %found = -1
  let mut %acc = 0
  let mut %last_i = 0
  for %i in 0..%cnt {
    %last_i = copy %i
    %b = buf.load.u8 %ctx, %i
    %sh = i64.and %b, %c7
    %v1 = i64.shl %b, %sh
    %v2 = i64.shr %target, %sh
    %mix = i64.xor %v1, %v2
    %acc = i64.add %acc, %mix
    %is_hit = i64.eq %b, %target
    %is_neg = i64.lt %acc, %c0
    %stop = i64.or %is_hit, %is_neg
    if %is_hit {
      %found = copy %i
    } else {
    }
    break_if %stop
  }
  buf.store.u64 %io, %c0, %acc
  %ge0 = i64.ge %found, %c0
  let mut %res = copy %acc
  if %ge0 {
    %res = i64.add %found, %last_i
  } else {
    %res = i64.xor %acc, %last_i
  }
  ret %res
}
"#;

const SYNTH_SRC_5_CARRY_LICM: &str = r#"
@pre readable_const 0 128
@pre writable_const 1 128
fn synth_carry_licm(buf.u8 %a_buf, buf.u8 %out_buf, %stride: i64, %words: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c3 = const 3
  %c7 = const 7
  %c8 = const 8
  %c64 = const 64
  %hi_mask = const 0x7f7f7f7f7f7f7f7f
  %all = const -1
  %n = i64.and %words, %c7
  %st = i64.and %stride, %c7
  %st8 = i64.shl %st, %c3
  let mut %carry = 0
  let mut %p = 0
  let mut %tag = 0
  for %k in 0..%n {
    %x = buf.load.u64 %a_buf, %p
    %p2 = i64.add %p, %st8
    %y = buf.load.u64 %a_buf, %p2
    %u = i64.add %x, %y
    %cy1 = i64.ult %u, %x
    %v = i64.add %u, %carry
    %cy2 = i64.ult %v, %u
    %carry = i64.or %cy1, %cy2
    buf.store.u64 %out_buf, %p, %v
    %q1 = i64.or %x, %hi_mask
    %z1 = i64.xor %q1, %all
    %q2 = i64.or %y, %hi_mask
    %z2 = i64.xor %q2, %all
    %z = i64.and %z1, %z2
    %tag = i64.xor %tag, %z
    %p = i64.add %p, %c8
  }
  %res = i64.add %tag, %carry
  ret %res
}
"#;

const SYNTH_SRC_6_PERTURBED_ARX: &str = r#"
@pre writable_const 0 64
@pre writable_const 1 64
fn completely_unrelated_name_xyz(buf.u8 %p0, buf.u8 %p1, %tag: i64, %extra: i64) -> i64 {
  %c0 = const 0
  %c4 = const 4
  %c6 = const 6
  %c8 = const 8
  %c12 = const 12
  %c16 = const 16
  %c20 = const 20
  %c24 = const 24
  %c28 = const 28
  %m32 = const 0xffffffff
  let mut %w0 = buf.load.u32 %p0, %c0
  let mut %w1 = buf.load.u32 %p0, %c4
  let mut %w2 = buf.load.u32 %p0, %c8
  let mut %w3 = buf.load.u32 %p0, %c12
  %k0 = buf.load.u32 %p1, %c0
  %k1 = buf.load.u32 %p1, %c4
  %k2 = buf.load.u32 %p1, %c8
  %k3 = buf.load.u32 %p1, %c12
  for %r in 0..%c6 {
    %a0 = i64.add %w0, %w1
    %a1 = i64.add %a0, %k0
    %w0 = i64.and %a1, %m32
    %d0 = i64.xor %w3, %w0
    %d0r = i64.shr %d0, %c16
    %d0l = i64.shl %d0, %c16
    %d0o = i64.or %d0r, %d0l
    %w3 = i64.and %d0o, %m32
    %c0x = i64.add %w2, %w3
    %w2 = i64.and %c0x, %m32
    %b0 = i64.xor %w1, %w2
    %b0r = i64.shr %b0, %c12
    %b0l = i64.shl %b0, %c20
    %b0o = i64.or %b0r, %b0l
    %w1 = i64.and %b0o, %m32
    %w0 = i64.add %w0, %k1
    %w0 = i64.and %w0, %m32
    %w2 = i64.xor %w2, %k2
    %w3 = i64.add %w3, %k3
    %w3 = i64.and %w3, %m32
  }
  buf.store.u32 %p1, %c16, %w0
  buf.store.u32 %p1, %c20, %w1
  buf.store.u32 %p1, %c24, %w2
  buf.store.u32 %p1, %c28, %w3
  %x0 = i64.xor %w0, %w1
  %x1 = i64.xor %w2, %w3
  %x2 = i64.xor %x0, %x1
  %x3 = i64.add %x2, %tag
  %x4 = i64.xor %x3, %extra
  ret %x4
}
"#;

const PARITY_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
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

static void fill_rand(uint8_t *p, size_t n, uint64_t *rng) {
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(xorshift64(rng) & 0xFFU);
}

static void store_u64_le(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static void verify_so_dlopen(const char *so_path, const char *sym) {
    void *h = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "dlopen(%s) failed: %s\n", so_path, dlerror()); exit(1); }
    void *fn = dlsym(h, sym);
    if (!fn) { fprintf(stderr, "dlsym(%s, %s) failed\n", so_path, sym); exit(1); }
    dlclose(h);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s <workdir>\n", argv[0]); return 2; }
    const char *dir = argv[1];
    char p_fast[512], p_ref[512], p_so[512];

    /* Verify all 4 .so files dlopen cleanly with exact exported symbols */
    const struct { const char *so; const char *sym; } sos[4] = {
        { "libnoble_nssa_adler32.so",     "noble_adler32" },
        { "libnoble_nssa_blake3.so",      "noble_blake3_compress" },
        { "libnoble_nssa_levenshtein.so", "noble_levenshtein" },
        { "libnoble_nssa_literal_find.so","noble_literal_find" },
    };
    for (int i = 0; i < 4; i++) {
        snprintf(p_so, sizeof(p_so), "%s/%s", dir, sos[i].so);
        verify_so_dlopen(p_so, sos[i].sym);
    }

    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    uint64_t total_calls = 0;
    uint64_t total_mismatches = 0;
    uint64_t total_clobbers = 0;

    /* 1. Adler-32: 1,300 guarded calls (edge lengths, chunks, streaming, negative control) */
    {
        snprintf(p_fast, sizeof(p_fast), "%s/adler32_fast.bin", dir);
        snprintf(p_ref, sizeof(p_ref), "%s/adler32_ref.bin", dir);
        GuardedMem f_rx = load_guarded_rx(p_fast);
        GuardedMem r_rx = load_guarded_rx(p_ref);
        GuardedMem ctx = alloc_guarded_rw(4096);
        GuardedMem io = alloc_guarded_rw(8192);
        for (int t = 0; t < 1300; t++) {
            uint64_t len;
            if (t == 0) len = 0;
            else if (t == 1) len = 1;
            else if (t == 2) len = 31;
            else if (t == 3) len = 32;
            else if (t == 4) len = 4096;
            else if (t == 5) len = 4097;
            else if (t == 6) len = 8192;
            else if (t == 7) len = 1073741825ULL;
            else len = xorshift64(&rng) % 8193ULL;
            size_t fill_n = len <= 8192 ? (size_t)len : 64;
            uint8_t *io_ptr = io.data + (8192 - fill_n); /* right against hi PROT_NONE guard! */
            fill_rand(io_ptr, fill_n, &rng);
            uint64_t init = (t % 5 == 0) ? 1ULL : (xorshift64(&rng) & 0xffffffffULL);
            uint64_t c1 = 0, c2 = 0;
            uint64_t r1 = call_abi_checked(f_rx.data, (uint64_t)ctx.data, (uint64_t)io_ptr, init, len, &c1);
            uint64_t r2 = call_abi_checked(r_rx.data, (uint64_t)ctx.data, (uint64_t)io_ptr, init, len, &c2);
            total_calls++;
            if (c1 || c2) total_clobbers++;
            if (r1 != r2) {
                fprintf(stderr, "MISMATCH adler32 t=%d len=%" PRIu64 " fast=0x%" PRIx64 " ref=0x%" PRIx64 "\n", t, len, r1, r2);
                total_mismatches++;
                break;
            }
        }
        free_guarded(ctx); free_guarded(io); free_guarded(f_rx); free_guarded(r_rx);
    }

    /* 2. BLAKE3: 1,300 guarded calls (op=1, op=2, invalid ops, right against PROT_NONE guard) */
    {
        snprintf(p_fast, sizeof(p_fast), "%s/blake3_fast.bin", dir);
        snprintf(p_ref, sizeof(p_ref), "%s/blake3_ref.bin", dir);
        GuardedMem f_rx = load_guarded_rx(p_fast);
        GuardedMem r_rx = load_guarded_rx(p_ref);
        GuardedMem ctx_f = alloc_guarded_rw(4096);
        GuardedMem ctx_r = alloc_guarded_rw(4096);
        GuardedMem io_f = alloc_guarded_rw(4096);
        GuardedMem io_r = alloc_guarded_rw(4096);
        uint8_t *cf = ctx_f.data + 4096 - 128;
        uint8_t *cr = ctx_r.data + 4096 - 128;
        uint8_t *ifp = io_f.data + 4096 - 128;
        uint8_t *irp = io_r.data + 4096 - 128;
        for (int t = 0; t < 1300; t++) {
            fill_rand(cf, 128, &rng);
            fill_rand(ifp, 128, &rng);
            memcpy(cr, cf, 128);
            memcpy(irp, ifp, 128);
            uint64_t op = (t % 10 == 0) ? 0ULL : ((t % 10 == 1) ? 3ULL : ((t & 1) ? 1ULL : 2ULL));
            uint64_t c1 = 0, c2 = 0;
            uint64_t r1 = call_abi_checked(f_rx.data, (uint64_t)cf, (uint64_t)ifp, op, 0, &c1);
            uint64_t r2 = call_abi_checked(r_rx.data, (uint64_t)cr, (uint64_t)irp, op, 0, &c2);
            total_calls++;
            if (c1 || c2) total_clobbers++;
            if (r1 != r2 || memcmp(cf, cr, 128) != 0 || memcmp(ifp, irp, 128) != 0) {
                fprintf(stderr, "MISMATCH blake3 t=%d op=%" PRIu64 " fast=%" PRId64 " ref=%" PRId64 "\n", t, op, (int64_t)r1, (int64_t)r2);
                total_mismatches++;
                break;
            }
        }
        free_guarded(ctx_f); free_guarded(ctx_r); free_guarded(io_f); free_guarded(io_r);
        free_guarded(f_rx); free_guarded(r_rx);
    }

    /* 3. Levenshtein: 1,300 guarded calls (m=0, m=1, W=1, W=2, W=3..6, negative control m>n) */
    {
        snprintf(p_fast, sizeof(p_fast), "%s/lev_fast.bin", dir);
        snprintf(p_ref, sizeof(p_ref), "%s/lev_ref.bin", dir);
        GuardedMem f_rx = load_guarded_rx(p_fast);
        GuardedMem r_rx = load_guarded_rx(p_ref);
        GuardedMem ctx_f = alloc_guarded_rw(32768);
        GuardedMem ctx_r = alloc_guarded_rw(32768);
        GuardedMem io = alloc_guarded_rw(4096);
        for (int t = 0; t < 1300; t++) {
            uint64_t m, n;
            if (t == 0) { m = 0; n = 0; }
            else if (t == 1) { m = 0; n = 19; }
            else if (t == 2) { m = 1; n = 15; }
            else if (t == 3) { m = 5; n = 3; } /* negative control */
            else if (t < 400) { m = 2 + (xorshift64(&rng) % 63); n = m + (xorshift64(&rng) % 80); }
            else if (t < 850) { m = 65 + (xorshift64(&rng) % 64); n = m + (xorshift64(&rng) % 100); }
            else { m = 129 + (xorshift64(&rng) % 200); n = m + (xorshift64(&rng) % 120); }
            size_t need = (size_t)(m + n);
            if (need > 4096) need = 4096;
            uint8_t *io_ptr = io.data + (4096 - need);
            fill_rand(io_ptr, need, &rng);
            for (size_t k = 0; k < need; k++) io_ptr[k] = (uint8_t)('a' + (io_ptr[k] % ((t & 1) ? 4 : 26)));
            memset(ctx_f.data, 0xA5, 32768);
            memset(ctx_r.data, 0xA5, 32768);
            store_u64_le(ctx_f.data + 0, 0);
            store_u64_le(ctx_f.data + 8, m);
            store_u64_le(ctx_r.data + 0, 0);
            store_u64_le(ctx_r.data + 8, m);
            uint64_t c1 = 0, c2 = 0;
            uint64_t r1 = call_abi_checked(f_rx.data, (uint64_t)ctx_f.data, (uint64_t)io_ptr, m, n, &c1);
            uint64_t r2 = call_abi_checked(r_rx.data, (uint64_t)ctx_r.data, (uint64_t)io_ptr, m, n, &c2);
            total_calls++;
            if (c1 || c2) total_clobbers++;
            if (r1 != r2) {
                fprintf(stderr, "MISMATCH lev t=%d m=%" PRIu64 " n=%" PRIu64 " fast=%" PRId64 " ref=%" PRId64 "\n", t, m, n, (int64_t)r1, (int64_t)r2);
                total_mismatches++;
                break;
            }
        }
        free_guarded(ctx_f); free_guarded(ctx_r); free_guarded(io);
        free_guarded(f_rx); free_guarded(r_rx);
    }

    /* 4. literal_find: 1,300 guarded calls (various needle lengths 1..64, hits, misses, DNA, bad ops/lens) */
    {
        snprintf(p_fast, sizeof(p_fast), "%s/litfind_fast.bin", dir);
        snprintf(p_ref, sizeof(p_ref), "%s/litfind_ref.bin", dir);
        GuardedMem f_rx = load_guarded_rx(p_fast);
        GuardedMem r_rx = load_guarded_rx(p_ref);
        GuardedMem ctx = alloc_guarded_rw(4096);
        GuardedMem io = alloc_guarded_rw(8192);
        uint8_t *cp = ctx.data + 4096 - 72; /* exact 72 B against PROT_NONE! */
        for (int t = 0; t < 1300; t++) {
            uint64_t len = (t == 0) ? 0 : (t == 1) ? 65537ULL : (xorshift64(&rng) % 4096ULL);
            uint64_t nlen = (t == 2) ? 0 : (t == 3) ? 65 : (1 + (xorshift64(&rng) % 64ULL));
            uint64_t op = (t == 4) ? 0 : 1;
            size_t fill_n = len <= 8192 ? (size_t)len : 64;
            uint8_t *hp = io.data + (8192 - fill_n); /* exact haystack against PROT_NONE! */
            fill_rand(hp, fill_n, &rng);
            for (size_t k = 0; k < fill_n; k++) hp[k] = (uint8_t)('a' + (hp[k] & ((t & 1) ? 3 : 15)));
            memset(cp, 0, 72);
            store_u64_le(cp, nlen);
            if (nlen >= 1 && nlen <= 64) {
                if (fill_n >= nlen && (t % 3 != 0)) {
                    size_t pos = (size_t)(xorshift64(&rng) % (fill_n - nlen + 1));
                    memcpy(cp + 8, hp + pos, (size_t)nlen);
                } else {
                    fill_rand(cp + 8, (size_t)nlen, &rng);
                    for (size_t k = 0; k < (size_t)nlen; k++) cp[8 + k] = (uint8_t)('a' + (cp[8 + k] & 3));
                }
            }
            uint64_t c1 = 0, c2 = 0;
            uint64_t r1 = call_abi_checked(f_rx.data, (uint64_t)cp, (uint64_t)hp, op, len, &c1);
            uint64_t r2 = call_abi_checked(r_rx.data, (uint64_t)cp, (uint64_t)hp, op, len, &c2);
            total_calls++;
            if (c1 || c2) total_clobbers++;
            if (r1 != r2) {
                fprintf(stderr, "MISMATCH litfind t=%d nlen=%" PRIu64 " len=%" PRIu64 " fast=%" PRId64 " ref=%" PRId64 "\n",
                        t, nlen, len, (int64_t)r1, (int64_t)r2);
                total_mismatches++;
                break;
            }
        }
        free_guarded(ctx); free_guarded(io); free_guarded(f_rx); free_guarded(r_rx);
    }

    /* 5. All 6 Synthetic .nssa kernels: 250 calls each = 1,500 calls vs regalloc (plus Rust checks vs eval_store_world_ssa!) */
    for (int s = 1; s <= 6; s++) {
        snprintf(p_fast, sizeof(p_fast), "%s/synth_%d_fast.bin", dir, s);
        snprintf(p_ref, sizeof(p_ref), "%s/synth_%d_ref.bin", dir, s);
        GuardedMem f_rx = load_guarded_rx(p_fast);
        GuardedMem r_rx = load_guarded_rx(p_ref);
        GuardedMem b0_f = alloc_guarded_rw(4096);
        GuardedMem b0_r = alloc_guarded_rw(4096);
        GuardedMem b1_f = alloc_guarded_rw(4096);
        GuardedMem b1_r = alloc_guarded_rw(4096);
        uint8_t *p0f = b0_f.data + 4096 - 256;
        uint8_t *p0r = b0_r.data + 4096 - 256;
        uint8_t *p1f = b1_f.data + 4096 - 256;
        uint8_t *p1r = b1_r.data + 4096 - 256;
        for (int t = 0; t < 250; t++) {
            fill_rand(p0f, 256, &rng);
            fill_rand(p1f, 256, &rng);
            memcpy(p0r, p0f, 256);
            memcpy(p1r, p1f, 256);
            uint64_t a2 = xorshift64(&rng);
            uint64_t a3 = xorshift64(&rng);
            if (s == 4) { a2 &= 0xFF; a3 &= 31; }
            if (s == 5) { a2 &= 7; a3 &= 7; }
            uint64_t c1 = 0, c2 = 0;
            uint64_t r1 = call_abi_checked(f_rx.data, (uint64_t)p0f, (uint64_t)p1f, a2, a3, &c1);
            uint64_t r2 = call_abi_checked(r_rx.data, (uint64_t)p0r, (uint64_t)p1r, a2, a3, &c2);
            total_calls++;
            if (c1 || c2) total_clobbers++;
            if (r1 != r2 || memcmp(p0f, p0r, 256) != 0 || memcmp(p1f, p1r, 256) != 0) {
                fprintf(stderr, "MISMATCH synth_%d t=%d fast=0x%" PRIx64 " ref=0x%" PRIx64 "\n", s, t, r1, r2);
                total_mismatches++;
                break;
            }
        }
        free_guarded(b0_f); free_guarded(b0_r); free_guarded(b1_f); free_guarded(b1_r);
        free_guarded(f_rx); free_guarded(r_rx);
    }

    printf("PARITY_RESULT calls=%" PRIu64 " mismatches=%" PRIu64 " clobbers=%" PRIu64 "\n",
           total_calls, total_mismatches, total_clobbers);
    return (total_mismatches == 0 && total_clobbers == 0 && total_calls >= 6000) ? 0 : 1;
}
"#;

#[test]
fn nssa_fast_codegen_full_parity_and_generality() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let adler_src = fs::read_to_string(root.join("kernels/crypto/adler32_swar.nssa"))
        .expect("read adler32_swar.nssa");
    let blake3_src = fs::read_to_string(root.join("kernels/crypto/blake3_compress.nssa"))
        .expect("read blake3_compress.nssa");
    let lev_src = fs::read_to_string(root.join("kernels/search/levenshtein.nssa"))
        .expect("read levenshtein.nssa");
    let lit_src = fs::read_to_string(root.join("kernels/search/literal_find.nssa"))
        .expect("read literal_find.nssa");

    let adler_fast = compile_store_world_ssa_fast(&adler_src, &reg).expect("fast adler32");
    let blake3_fast = compile_store_world_ssa_fast(&blake3_src, &reg).expect("fast blake3");
    let lev_fast = compile_store_world_ssa_fast(&lev_src, &reg).expect("fast lev");
    let lit_fast = compile_store_world_ssa_fast(&lit_src, &reg).expect("fast litfind");

    let adler_reg = compile_store_world_ssa_regalloc(&adler_src, None).expect("reg adler32");
    let blake3_reg = compile_store_world_ssa_regalloc(&blake3_src, None).expect("reg blake3");
    let lev_reg = compile_store_world_ssa_regalloc(&lev_src, None).expect("reg lev");
    let lit_reg = compile_store_world_ssa_regalloc(&lit_src, None).expect("reg litfind");

    let adler_sup = compile_store_world_ssa_superopt(&adler_src, None).expect("sup adler32");
    let blake3_sup = compile_store_world_ssa_superopt(&blake3_src, None).expect("sup blake3");
    let lev_sup = compile_store_world_ssa_superopt(&lev_src, None).expect("sup lev");
    let lit_sup = compile_store_world_ssa_superopt(&lit_src, None).expect("sup litfind");

    eprintln!(
        "=== nssa_fast_codegen compilation summary ===\n\
         adler32:     fast={}B (frame={}B, spills={}, saved={:?}) vs superopt={}B, stats={:?}\n\
         blake3:      fast={}B (frame={}B, spills={}, saved={:?}) vs superopt={}B, stats={:?}\n\
         levenshtein: fast={}B (frame={}B, spills={}, saved={:?}) vs superopt={}B, stats={:?}\n\
         litfind:     fast={}B (frame={}B, spills={}, saved={:?}) vs superopt={}B, stats={:?}",
        adler_fast.text_len,
        adler_fast.frame_bytes,
        adler_fast.stats.spilled_slots,
        adler_fast.saved_callee_regs,
        adler_sup.text_len,
        adler_fast.stats,
        blake3_fast.text_len,
        blake3_fast.frame_bytes,
        blake3_fast.stats.spilled_slots,
        blake3_fast.saved_callee_regs,
        blake3_sup.text_len,
        blake3_fast.stats,
        lev_fast.text_len,
        lev_fast.frame_bytes,
        lev_fast.stats.spilled_slots,
        lev_fast.saved_callee_regs,
        lev_sup.text_len,
        lev_fast.stats,
        lit_fast.text_len,
        lit_fast.frame_bytes,
        lit_fast.stats.spilled_slots,
        lit_fast.saved_callee_regs,
        lit_sup.text_len,
        lit_fast.stats,
    );

    // Verify genuine general-purpose optimizations fired!
    assert!(
        blake3_fast.stats.loops_unrolled >= 1,
        "BLAKE3 7-round loop must unroll"
    );
    assert!(
        blake3_fast.stats.ror32_fusions >= 200,
        "BLAKE3 32-bit rotates must fuse to rorx"
    );
    assert!(
        blake3_fast.stats.readonly_mem_folds >= 100,
        "BLAKE3 msg loads must fold into Alu32Mem"
    );
    assert!(
        adler_fast.stats.andn_fusions >= 4,
        "Adler32 x^(x&m) must fuse to andn"
    );
    assert!(
        lit_fast.stats.demorgan_fusions >= 1,
        "literal_find De Morgan must fuse"
    );
    assert!(
        lit_fast.stats.licm_hoisted >= 2,
        "literal_find LICM must hoist invariant address/bound"
    );
    assert!(
        lev_fast.stats.addr_modes_folded >= 2,
        "levenshtein SIB addressing must fold"
    );

    // Verify alpha-renaming invariance: renaming function name changes ZERO .text bytes!
    let renamed_src = blake3_src.replace(
        "fn noble_blake3_compress(",
        "fn completely_different_fn_name(",
    );
    let blake3_renamed = compile_store_world_ssa_fast(&renamed_src, &reg).expect("renamed blake3");
    assert_eq!(
        blake3_fast.text_bytes, blake3_renamed.text_bytes,
        "compiler output MUST be 100% independent of function name!"
    );

    // Compile all 6 synthetic .nssa programs + verify eval_store_world_ssa works on each!
    let synths = [
        ("synth_1", SYNTH_SRC_1_ROT_MIX),
        ("synth_2", SYNTH_SRC_2_BE_MEM),
        ("synth_3", SYNTH_SRC_3_HIGH_PRESSURE_20),
        ("synth_4", SYNTH_SRC_4_BREAK_SHIFT_SIGNED),
        ("synth_5", SYNTH_SRC_5_CARRY_LICM),
        ("synth_6", SYNTH_SRC_6_PERTURBED_ARX),
    ];

    let workdir =
        std::env::temp_dir().join(format!("noble_nssa_fast_parity_{}", std::process::id()));
    let _ = fs::remove_dir_all(&workdir);
    fs::create_dir_all(&workdir).expect("create workdir");

    fs::write(workdir.join("adler32_fast.bin"), &adler_fast.text_bytes).expect("write");
    fs::write(workdir.join("adler32_ref.bin"), &adler_reg.text_bytes).expect("write");
    fs::write(workdir.join("blake3_fast.bin"), &blake3_fast.text_bytes).expect("write");
    fs::write(workdir.join("blake3_ref.bin"), &blake3_reg.text_bytes).expect("write");
    fs::write(workdir.join("lev_fast.bin"), &lev_fast.text_bytes).expect("write");
    fs::write(workdir.join("lev_ref.bin"), &lev_reg.text_bytes).expect("write");
    fs::write(workdir.join("litfind_fast.bin"), &lit_fast.text_bytes).expect("write");
    fs::write(workdir.join("litfind_ref.bin"), &lit_reg.text_bytes).expect("write");

    fs::write(
        workdir.join("libnoble_nssa_adler32.so"),
        &adler_fast.elf_bytes,
    )
    .expect("write so");
    fs::write(
        workdir.join("libnoble_nssa_blake3.so"),
        &blake3_fast.elf_bytes,
    )
    .expect("write so");
    fs::write(
        workdir.join("libnoble_nssa_levenshtein.so"),
        &lev_fast.elf_bytes,
    )
    .expect("write so");
    fs::write(
        workdir.join("libnoble_nssa_literal_find.so"),
        &lit_fast.elf_bytes,
    )
    .expect("write so");

    // Optionally also copy built .so artifacts to caller-specified artifact directory (via env var).
    if let Some(out_dir) = std::env::var_os("NOBLE_NSSA_FAST_OUT_DIR") {
        let out_path = PathBuf::from(out_dir);
        fs::create_dir_all(&out_path).expect("create NOBLE_NSSA_FAST_OUT_DIR");
        fs::write(
            out_path.join("libnoble_nssa_adler32.so"),
            &adler_fast.elf_bytes,
        )
        .expect("write");
        fs::write(
            out_path.join("libnoble_nssa_blake3.so"),
            &blake3_fast.elf_bytes,
        )
        .expect("write");
        fs::write(
            out_path.join("libnoble_nssa_levenshtein.so"),
            &lev_fast.elf_bytes,
        )
        .expect("write");
        fs::write(
            out_path.join("libnoble_nssa_literal_find.so"),
            &lit_fast.elf_bytes,
        )
        .expect("write");
    }

    for (name, src) in synths {
        let prog = parse_store_world_ssa(src, &reg).expect("parse synth");
        let fast = compile_store_world_fast(&prog).expect("compile fast synth");
        let ref_art = compile_store_world_ssa_regalloc(src, None).expect("compile ref synth");
        eprintln!(
            "  {name}: fast={}B (frame={}B, spills={}, belady_hits={}, evicts={}) vs regalloc={}B",
            fast.text_len,
            fast.frame_bytes,
            fast.stats.spilled_slots,
            fast.stats.belady_cache_hits,
            fast.stats.belady_evictions,
            ref_art.text_len
        );
        // Quick Rust reference evaluator sanity check
        let mut mem = BTreeMap::new();
        for i in 0u64..256 {
            mem.insert(0x10000 + i, (i.wrapping_mul(37) ^ 0x5A) as u8);
            mem.insert(0x20000 + i, (i.wrapping_mul(13) ^ 0xA5) as u8);
        }
        let eval_res =
            eval_store_world_ssa(&prog, [0x10000, 0x20000, 3, 5], &mut mem).expect("eval synth");
        let _ = eval_res;

        fs::write(workdir.join(format!("{name}_fast.bin")), &fast.text_bytes).expect("write");
        fs::write(workdir.join(format!("{name}_ref.bin")), &ref_art.text_bytes).expect("write");
    }

    let asm_path = workdir.join("trampoline.S");
    let c_path = workdir.join("parity_harness.c");
    let bin_path = workdir.join("parity_harness");
    fs::write(&asm_path, ABI_TRAMPOLINE_ASM).expect("write asm");
    fs::write(&c_path, PARITY_HARNESS_C).expect("write c");

    let clang = find_clang_binary();
    let cc_out = Command::new(&clang)
        .args(["-O2", "-Wall", "-Wextra", "-o"])
        .arg(&bin_path)
        .arg(&c_path)
        .arg(&asm_path)
        .arg("-ldl")
        .output()
        .expect("run clang");
    assert!(
        cc_out.status.success(),
        "clang compile failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&bin_path)
        .arg(&workdir)
        .output()
        .expect("run parity_harness");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    eprintln!("parity stdout: {stdout}");
    if !stderr.is_empty() {
        eprintln!("parity stderr: {stderr}");
    }
    assert!(
        run_out.status.success(),
        "live PROT_NONE parity harness failed! stdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("mismatches=0 clobbers=0"),
        "expected 0 mismatches & 0 clobbers, got: {stdout}"
    );

    // Direct Rust `eval_store_world_ssa` vs live hardware execution cross-check on all 6 synths
    // PLUS 6 dedicated soundness regression programs (and 1 fail-closed parser negative control):
    //   - synth_count_mut (negative control): mutating `for` loop's own `count_slot` is rejected fail-closed by parser
    //   - synth_7_bound_copy_mut: mutates a separate copy of the loop bound while loop bound remains invariant
    //   - synth_8_licm_zero_trip: P0-1 counterexample 1 (0-trip pre-loop `let mut` must NOT be clobbered)
    //   - synth_9_licm_break_before_write: P0-1 counterexample 2 (`break_if` before invariant write)
    //   - synth_10_licm_read_before_write: P0-1 counterexample 3 (loop-carried read before invariant write)
    //   - synth_11_licm_stale_add_defs: P0-2 counterexample (`t = v + inv; v = v + 1; add/load t` + nested `IfNz` mutation)
    //   - synth_12_licm_self_add: P0-2 self-increment (`v = v + inv; r = v + 8`)
    let mut direct_checks = 0usize;
    let synth_count_mut_negative_control = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn synth_count_mut_eval(buf.u8 %src, buf.u8 %dst, %seed: i64, %n: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c15 = const 15
  let mut %cnt = i64.and %n, %c15
  let mut %acc = copy %seed
  for %i in 0..%cnt {
    %b = buf.load.u8 %src, %i
    %acc = i64.add %acc, %b
    %acc = i64.xor %acc, %cnt
    %cnt = i64.add %cnt, %c1
  }
  buf.store.u64 %dst, %c0, %acc
  %res = i64.add %acc, %cnt
  ret %res
}
"#;
    let count_mut_err = parse_store_world_ssa(synth_count_mut_negative_control, &reg)
        .expect_err("for loop mutating its own count_slot must fail closed at parse time");
    assert_eq!(count_mut_err.code, "E_SW_PARSE");
    assert!(
        count_mut_err
            .message
            .contains("must not write the loop count or iterator"),
        "unexpected parse error for count_slot mutation: {count_mut_err:?}"
    );
    let synth_bound_copy_mut = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn synth_bound_copy_mut_eval(buf.u8 %src, buf.u8 %dst, %seed: i64, %n: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c15 = const 15
  %bound = i64.and %n, %c15
  let mut %cnt = copy %bound
  let mut %acc = copy %seed
  for %i in 0..%bound {
    %b = buf.load.u8 %src, %i
    %acc = i64.add %acc, %b
    %acc = i64.xor %acc, %cnt
    %cnt = i64.add %cnt, %c1
  }
  buf.store.u64 %dst, %c0, %acc
  %res = i64.add %acc, %cnt
  ret %res
}
"#;
    let synth_licm_zero_trip = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn synth_licm_zero_trip(buf.u8 %src, buf.u8 %dst, %a: i64, %n: i64) -> i64 {
  %c10 = const 10
  %c77 = const 77
  %c7 = const 7
  %cnt = i64.and %n, %c7
  let mut %x = copy %c10
  for %i in 0..%cnt {
    %x = i64.add %a, %c77
  }
  ret %x
}
"#;
    let synth_licm_break_before_write = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn synth_licm_break_before_write(buf.u8 %src, buf.u8 %dst, %a: i64, %n: i64) -> i64 {
  %c10 = const 10
  %c1 = const 1
  %c77 = const 77
  %c7 = const 7
  %cnt = i64.and %n, %c7
  let mut %x = copy %c10
  for %i in 0..%cnt {
    %stop = i64.and %a, %c1
    break_if %stop
    %x = i64.add %a, %c77
  }
  ret %x
}
"#;
    let synth_licm_read_before_write = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn synth_licm_read_before_write(buf.u8 %src, buf.u8 %dst, %a: i64, %n: i64) -> i64 {
  %c10 = const 10
  %c77 = const 77
  %c7 = const 7
  %cnt = i64.and %n, %c7
  let mut %x = copy %c10
  let mut %sum = 0
  for %i in 0..%cnt {
    %sum = i64.add %sum, %x
    %x = i64.add %a, %c77
  }
  %res = i64.add %sum, %x
  ret %res
}
"#;
    let synth_licm_stale_add_defs = r#"
@pre readable_const 0 128
@pre writable_const 1 128
fn synth_licm_stale_add_defs(buf.u8 %src, buf.u8 %dst, %a: i64, %n: i64) -> i64 {
  %c1 = const 1
  %c7 = const 7
  %c8 = const 8
  %inv = i64.and %a, %c7
  %cnt = i64.and %n, %c7
  let mut %v = 0
  let mut %acc = 0
  for %i in 0..%cnt {
    %t1 = i64.add %v, %inv
    %v = i64.add %v, %c1
    %r1 = i64.add %t1, %c8
    %b1 = buf.load.u8 %src, %t1
    %t2 = i64.add %v, %inv
    if %a {
      %v = i64.add %v, %c1
    } else {
      %v = i64.add %v, %c1
    }
    %r2 = i64.add %t2, %c8
    %b2 = buf.load.u8 %src, %t2
    %acc = i64.add %acc, %r1
    %acc = i64.add %acc, %b1
    %acc = i64.add %acc, %r2
    %acc = i64.add %acc, %b2
  }
  ret %acc
}
"#;
    let synth_licm_self_add = r#"
@pre readable_const 0 128
@pre writable_const 1 128
fn synth_licm_self_add(buf.u8 %src, buf.u8 %dst, %a: i64, %n: i64) -> i64 {
  %c7 = const 7
  %c8 = const 8
  %inv = i64.and %a, %c7
  %cnt = i64.and %n, %c7
  let mut %v = 0
  let mut %acc = 0
  for %i in 0..%cnt {
    %v = i64.add %v, %inv
    %r = i64.add %v, %c8
    %b = buf.load.u8 %src, %v
    %acc = i64.add %acc, %r
    %acc = i64.add %acc, %b
  }
  ret %acc
}
"#;
    let direct_progs: Vec<(&str, &str)> = synths
        .iter()
        .copied()
        .chain([
            ("synth_7_bound_copy_mut", synth_bound_copy_mut),
            ("synth_8_licm_zero_trip", synth_licm_zero_trip),
            (
                "synth_9_licm_break_before_write",
                synth_licm_break_before_write,
            ),
            (
                "synth_10_licm_read_before_write",
                synth_licm_read_before_write,
            ),
            ("synth_11_licm_stale_add_defs", synth_licm_stale_add_defs),
            ("synth_12_licm_self_add", synth_licm_self_add),
        ])
        .collect();

    let eval_runner_c = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t call_abi_checked(
    void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *clobber_mask
);

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    FILE *f = fopen(argv[1], "rb");
    if (!f) return 2;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    rewind(f);
    size_t pages = (((size_t)sz + 4095) / 4096) * 4096;
    uint8_t *rx = mmap(NULL, pages, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (rx == MAP_FAILED) return 2;
    memset(rx, 0xCC, pages);
    if (fread(rx, 1, (size_t)sz, f) != (size_t)sz) return 2;
    fclose(f);
    if (mprotect(rx, pages, PROT_READ | PROT_EXEC) != 0) return 2;

    uint64_t a2 = strtoull(argv[2], NULL, 10);
    uint64_t a3 = strtoull(argv[3], NULL, 10);
    uint8_t b0[256], b1[256];
    for (int i = 0; i < 256; i++) {
        b0[i] = (uint8_t)(((i * 37) ^ 0x5A) & 0xFF);
        b1[i] = (uint8_t)(((i * 13) ^ 0xA5) & 0xFF);
    }
    uint64_t clobber = 0;
    uint64_t ret = call_abi_checked(rx, (uint64_t)b0, (uint64_t)b1, a2, a3, &clobber);
    uint64_t fnv = 0xcbf29ce484222325ULL;
    for (int i = 0; i < 256; i++) fnv = (fnv ^ b0[i]) * 0x100000001b3ULL;
    for (int i = 0; i < 256; i++) fnv = (fnv ^ b1[i]) * 0x100000001b3ULL;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", ret, fnv, clobber);
    return 0;
}
"#;
    let eval_c_path = workdir.join("eval_runner.c");
    let eval_bin_path = workdir.join("eval_runner");
    fs::write(&eval_c_path, eval_runner_c).expect("write eval_runner.c");
    let cc2 = Command::new(&clang)
        .args(["-O2", "-o"])
        .arg(&eval_bin_path)
        .arg(&eval_c_path)
        .arg(&asm_path)
        .output()
        .expect("compile eval_runner");
    assert!(cc2.status.success(), "eval_runner compile failed");

    for (name, src) in direct_progs {
        let prog = parse_store_world_ssa(src, &reg).expect("parse direct synth");
        let fast = compile_store_world_fast(&prog).expect("compile direct synth");
        let fpath = workdir.join(format!("{name}_direct.bin"));
        fs::write(&fpath, &fast.text_bytes).expect("write direct bin");

        for (a2, a3) in [(0u64, 0u64), (1, 5), (2, 4), (3, 5), (0x55, 7), (12345, 11)] {
            let mut mem = BTreeMap::new();
            for i in 0u64..256 {
                mem.insert(0x10000 + i, (i.wrapping_mul(37) ^ 0x5A) as u8);
                mem.insert(0x20000 + i, (i.wrapping_mul(13) ^ 0xA5) as u8);
            }
            let exp_ret = eval_store_world_ssa(&prog, [0x10000, 0x20000, a2, a3], &mut mem)
                .expect("eval_store_world_ssa");
            let mut exp_fnv = 0xcbf2_9ce4_8422_2325u64;
            for i in 0u64..256 {
                exp_fnv = (exp_fnv ^ u64::from(mem[&(0x10000 + i)])).wrapping_mul(0x0100_0000_01b3);
            }
            for i in 0u64..256 {
                exp_fnv = (exp_fnv ^ u64::from(mem[&(0x20000 + i)])).wrapping_mul(0x0100_0000_01b3);
            }

            let out = Command::new(&eval_bin_path)
                .arg(&fpath)
                .arg(a2.to_string())
                .arg(a3.to_string())
                .output()
                .expect("run eval_runner");
            assert!(out.status.success(), "eval_runner failed on {name}");
            let line = String::from_utf8_lossy(&out.stdout);
            let parts: Vec<u64> = line
                .split_whitespace()
                .map(|t| t.parse::<u64>().expect("parse u64"))
                .collect();
            assert_eq!(parts.len(), 3, "bad output for {name}: {line}");
            assert_eq!(parts[2], 0, "ABI clobber on {name}");
            assert_eq!(
                parts[0], exp_ret,
                "direct eval_store_world_ssa return mismatch on {name} (a2={a2}, a3={a3})"
            );
            assert_eq!(
                parts[1], exp_fnv,
                "direct eval_store_world_ssa memory FNV mismatch on {name} (a2={a2}, a3={a3})"
            );
            direct_checks += 1;
        }
    }
    eprintln!("direct eval_store_world_ssa vs live Zen 5 checks: {direct_checks}/72 PASS (0 mismatches, 0 clobbers)");

    let _ = fs::remove_dir_all(&workdir);
}
