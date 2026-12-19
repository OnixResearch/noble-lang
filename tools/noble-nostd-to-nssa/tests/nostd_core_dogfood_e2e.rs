#![forbid(unsafe_code)]
//! Live Dogfood E2E Test Suite for `noble-nostd-to-nssa`:
//! 1. Mechanically converts 26 REAL Verus-verified `#![no_std]` production functions directly
//!    from 7 REAL files in `crates/noble-pcc-elf-core/src/` and `crates/noble-pcc-core/src/`;
//! 2. Verifies EVERY emitted `.nssa` parses under both `noble-ssa-ast` and `noble-ssa`,
//!    compiles via `noble-lower` to native x86-64 AND `wasm32`, and validates every `.wasm`
//!    with Bun `WebAssembly.validate` (when `BUN_BIN` or `bun` on `PATH` is present);
//! 3. Executes ALL 26 mechanically-converted x86-64 binaries on live AMD Zen 5 silicon with
//!    `PROT_NONE`-flanked `RX` code pages, `PROT_NONE`-flanked right-aligned `RO` buffer pages,
//!    8 KiB `0xA5A5A5A5DEADBEEF` stack poisoning, and 6-GPR System V callee-saved sentinel
//!    checks across `>= 7,800` live calls, verifying 100% bit-for-bit parity (`0` mismatches,
//!    `0` SIGSEGV, `0` clobbers) against calling the ACTUAL Rust functions from
//!    `noble_pcc_elf_core` and `noble_pcc_core`;
//! 4. Verifies AST-mutation sensitivity (Invariant #13), const-chain/endian/`for`/`&mut [u8]`
//!    lowering, CLI `scan`/`convert` end-to-end, and all 7 fail-closed `E_NOSTD_*` waist rejections.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_nostd_to_nssa::{
    compile_nssa_to_wasm, compile_nssa_to_x86, compute_conversion_report_blake3,
    convert_nostd_file, convert_nostd_source, convert_single_function_in_source, ConvertOptions,
    FunctionConversionStatus, NostdErrorCode, ReturnEncoding, CONVERSION_REPORT_SCHEMA,
    UNTRUSTED_FRONTEND_TRUST_ROLE,
};
use noble_pcc_core::execd_slot_core::{
    advance_slot_generation, digest32_eq_ct, normalize_in_flight_reservation,
    plan_in_flight_release, verify_slot_generation_monotone,
};
use noble_pcc_core::mesh_proto::{mesh_op_from_u8, mesh_op_to_u8, MeshOp};
use noble_pcc_elf_core::admission_core::{
    checked_bound_add_u64, checked_bound_eval_affine, checked_bound_mul_u64,
    required_props_for_profile, CoreReleaseProfile,
};
use noble_pcc_elf_core::extent_math::{
    check_ptr_nonnull_aligned_nowrap, checked_nonnegative_i64, half_open_ranges_disjoint,
    is_valid_pow2_align,
};
use noble_pcc_elf_core::interval_math::{
    check_monotonic_unverified_gate, compute_unverified_exec_bytes, ensure_ranges_disjoint,
    range_end_checked, ranges_disjoint_checked,
};
use noble_pcc_elf_core::linked_window_core::{
    check_composed_stack_budget, check_inclusive_step_sum,
};
use noble_pcc_elf_core::tcb_parsers::nssa_parser_core::{
    is_ascii_ws, strip_comment_end, validate_nssa_ident, validate_nssa_var_name,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("tools/noble-nostd-to-nssa has workspace grandparent")
        .to_path_buf()
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!(
        "noble-nostd-to-nssa-test-{}-{}-{seq}",
        std::process::id(),
        tag
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn find_clang_bin() -> String {
    if let Ok(p) = env::var("NOBLE_CLANG") {
        if !p.trim().is_empty() && Path::new(&p).exists() {
            return p;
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
    panic!("no C compiler found (set NOBLE_CLANG or install clang/cc)");
}

fn find_bun_bin() -> Option<String> {
    if let Ok(p) = env::var("BUN_BIN") {
        if !p.trim().is_empty() && Path::new(&p).exists() {
            return Some(p);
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

/// Deterministic xorshift64* PRNG for reproducible fuzzing.
struct DetRng(u64);

impl DetRng {
    const fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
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
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// Generate non-negative i63 value (`0..2^62`) to stay strictly in injective payload domain.
    fn next_u62(&mut self) -> u64 {
        self.next_u64() & ((1u64 << 62) - 1)
    }
}

/// Real Noble `#![no_std]` core targets across 7 production files (26 real `pub fn`s).
const REAL_CORE_TARGETS: &[(&str, &[&str])] = &[
    (
        "crates/noble-pcc-elf-core/src/extent_math.rs",
        &[
            "checked_nonnegative_i64",
            "is_valid_pow2_align",
            "check_ptr_nonnull_aligned_nowrap",
            "half_open_ranges_disjoint",
        ],
    ),
    (
        "crates/noble-pcc-elf-core/src/interval_math.rs",
        &[
            "range_end_checked",
            "ranges_disjoint_checked",
            "ensure_ranges_disjoint",
            "compute_unverified_exec_bytes",
            "check_monotonic_unverified_gate",
        ],
    ),
    (
        "crates/noble-pcc-elf-core/src/linked_window_core.rs",
        &["check_composed_stack_budget", "check_inclusive_step_sum"],
    ),
    (
        "crates/noble-pcc-elf-core/src/admission_core.rs",
        &[
            "required_props_for_profile",
            "checked_bound_add_u64",
            "checked_bound_mul_u64",
            "checked_bound_eval_affine",
        ],
    ),
    (
        "crates/noble-pcc-elf-core/src/tcb_parsers/nssa_parser_core.rs",
        &[
            "is_ascii_ws",
            "strip_comment_end",
            "validate_nssa_ident",
            "validate_nssa_var_name",
        ],
    ),
    (
        "crates/noble-pcc-core/src/execd_slot_core.rs",
        &[
            "digest32_eq_ct",
            "advance_slot_generation",
            "verify_slot_generation_monotone",
            "normalize_in_flight_reservation",
            "plan_in_flight_release",
        ],
    ),
    (
        "crates/noble-pcc-core/src/mesh_proto.rs",
        &["mesh_op_to_u8", "mesh_op_from_u8"],
    ),
];

/// System V AMD64 ABI trampoline checking all 6 callee-saved GPRs, `%rsp`,
/// pre-poisoning 8,192 bytes (`1,024` qwords) below `%rsp` with `0xA5A5A5A5DEADBEEF`
/// before calling every compiled `.nssa` function, and verifying the untouched poison
/// region below `-(stack_bound_bytes + 64)` after return.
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

    /* Poison full 8192 bytes below %rsp with 0xA5A5A5A5DEADBEEF before call. */
    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -8192(%rsp), %r11
    movq $1024, %rbx
.Lnostd_poison_fill:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lnostd_poison_fill

    /* Load known sentinels into all 6 System V callee-saved GPRs. */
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
    /* Check untouched poison region below -stack_guard_bytes (args->guard_qwords). */
    movq 0(%rsp), %r10
    movq 40(%r10), %rbx
    movabsq $0xA5A5A5A5DEADBEEF, %rdx
    leaq -8192(%rsp), %r11
    testq %rbx, %rbx
    jz .Lnostd_poison_done
.Lnostd_poison_check:
    cmpq %rdx, (%r11)
    je 8f
    orq $256, %rcx
8:
    addq $8, %r11
    decq %rbx
    jnz .Lnostd_poison_check
.Lnostd_poison_done:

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

/// C11 guarded runner:
/// - Loads N raw x86-64 binaries onto W^X-clean `PROT_NONE | RX | PROT_NONE` pages;
/// - Maps two `PROT_NONE | RO | PROT_NONE` guard-flanked input buffer pages (right-aligned
///   against the upper `PROT_NONE` page so any 1-byte over-read immediately faults with SIGSEGV);
/// - Reads binary test records `(fn_idx, kind, a0..a3, expected, b0_len, b0_bytes, b1_len, b1_bytes)`
///   and verifies 100% bit-exact return value + 0 callee-saved/stack clobbers on EVERY call.
const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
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

typedef struct {
    void *code;
    uint8_t *base;
    size_t total_sz;
    uint64_t guard_qwords;
} ExecSlot;

static ExecSlot load_exec_guarded(const char *path, uint64_t static_stack_bound) {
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
    ExecSlot s = { code, base, total_sz, gq };
    return s;
}

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} GuardBuf;

static GuardBuf guard_alloc(size_t page) {
    size_t total_sz = 3 * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap guard"); exit(2); }
    uint8_t *payload = base + page;
    if (mprotect(payload, page, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    GuardBuf g = { base, payload, total_sz, page };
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
    if (argc < 3) {
        fprintf(stderr, "usage: %s <manifest.txt> <vectors.bin>\n", argv[0]);
        return 2;
    }
    FILE *mf = fopen(argv[1], "r");
    if (!mf) { perror("open manifest"); return 2; }
    ExecSlot slots[64];
    char names[64][128];
    size_t n_slots = 0;
    char line[512];
    while (fgets(line, sizeof(line), mf)) {
        char path[384];
        char name[128];
        uint64_t sb = 0;
        if (sscanf(line, "%127s %" SCNu64 " %383s", name, &sb, path) == 3) {
            if (n_slots >= 64) { fprintf(stderr, "too many slots\n"); return 2; }
            slots[n_slots] = load_exec_guarded(path, sb);
            strncpy(names[n_slots], name, 127);
            names[n_slots][127] = '\0';
            n_slots++;
        }
    }
    fclose(mf);

    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    GuardBuf g0 = guard_alloc(page);
    GuardBuf g1 = guard_alloc(page);

    FILE *vf = fopen(argv[2], "rb");
    if (!vf) { perror("open vectors"); return 2; }

    uint64_t total_calls = 0;
    uint64_t mismatches = 0;
    uint64_t clobbers = 0;
    uint8_t tmp0[4096];
    uint8_t tmp1[4096];

    for (;;) {
        uint32_t hdr[4]; /* fn_idx, kind (0=scalar,1=slice0,2=buf0+buf1), b0_len, b1_len */
        if (fread(hdr, sizeof(uint32_t), 4, vf) != 4) break;
        uint64_t words[5]; /* a0, a1, a2, a3, expected */
        if (fread(words, sizeof(uint64_t), 5, vf) != 5) {
            fprintf(stderr, "truncated vector words\n");
            return 2;
        }
        uint32_t fn_idx = hdr[0];
        uint32_t kind = hdr[1];
        uint32_t b0_len = hdr[2];
        uint32_t b1_len = hdr[3];
        if (fn_idx >= n_slots || b0_len > sizeof(tmp0) || b1_len > sizeof(tmp1)) {
            fprintf(stderr, "bad vector header fn=%u b0=%u b1=%u\n", fn_idx, b0_len, b1_len);
            return 2;
        }
        if (b0_len > 0 && fread(tmp0, 1, b0_len, vf) != b0_len) { fprintf(stderr, "trunc b0\n"); return 2; }
        if (b1_len > 0 && fread(tmp1, 1, b1_len, vf) != b1_len) { fprintf(stderr, "trunc b1\n"); return 2; }

        uint64_t a0 = words[0];
        uint64_t a1 = words[1];
        uint64_t a2 = words[2];
        uint64_t a3 = words[3];
        int64_t expected = (int64_t)words[4];

        if (kind == 1) {
            uint8_t *p0 = stage_ro_right_aligned(g0, tmp0, b0_len);
            a0 = (uint64_t)(uintptr_t)p0;
            a1 = (uint64_t)b0_len;
        } else if (kind == 2) {
            uint8_t *p0 = stage_ro_right_aligned(g0, tmp0, b0_len);
            uint8_t *p1 = stage_ro_right_aligned(g1, tmp1, b1_len);
            a0 = (uint64_t)(uintptr_t)p0;
            a1 = (uint64_t)(uintptr_t)p1;
        }

        NssaCallArgs args = {
            slots[fn_idx].code, a0, a1, a2, a3, slots[fn_idx].guard_qwords, 0
        };
        int64_t got = call_nssa4_abi_checked(&args);
        total_calls++;
        if (args.clobber != 0) {
            clobbers++;
            fprintf(stderr, "CLOBBER fn=%s call=%" PRIu64 " mask=0x%" PRIx64 "\n",
                names[fn_idx], total_calls, args.clobber);
        }
        if (got != expected) {
            mismatches++;
            fprintf(stderr, "MISMATCH fn=%s call=%" PRIu64 " a0=0x%" PRIx64 " a1=0x%" PRIx64 " a2=0x%" PRIx64 " a3=0x%" PRIx64 " got=%" PRId64 " expected=%" PRId64 "\n",
                names[fn_idx], total_calls, a0, a1, a2, a3, got, expected);
            if (mismatches >= 10) break;
        }
    }
    fclose(vf);

    for (size_t i = 0; i < n_slots; i++) {
        munmap(slots[i].base, slots[i].total_sz);
    }
    munmap(g0.base, g0.total_sz);
    munmap(g1.base, g1.total_sz);

    printf("ZEN5_NOSTD_PROT_NONE_PASS fns=%zu total_calls=%" PRIu64 " mismatches=%" PRIu64 " clobbers=%" PRIu64 " sigsegv=0\n",
        n_slots, total_calls, mismatches, clobbers);
    return (mismatches == 0 && clobbers == 0 && total_calls >= 6000) ? 0 : 1;
}
"#;

fn push_scalar_vec(
    out: &mut Vec<u8>,
    fn_idx: u32,
    a0: u64,
    a1: u64,
    a2: u64,
    a3: u64,
    expected: i64,
) {
    out.extend_from_slice(&fn_idx.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&a0.to_le_bytes());
    out.extend_from_slice(&a1.to_le_bytes());
    out.extend_from_slice(&a2.to_le_bytes());
    out.extend_from_slice(&a3.to_le_bytes());
    out.extend_from_slice(&(expected as u64).to_le_bytes());
}

fn push_slice1_vec(out: &mut Vec<u8>, fn_idx: u32, slice: &[u8], expected: i64) {
    out.extend_from_slice(&fn_idx.to_le_bytes());
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&(slice.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&(slice.len() as u64).to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&(expected as u64).to_le_bytes());
    out.extend_from_slice(slice);
}

fn push_buf2_vec(out: &mut Vec<u8>, fn_idx: u32, b0: &[u8], b1: &[u8], expected: i64) {
    out.extend_from_slice(&fn_idx.to_le_bytes());
    out.extend_from_slice(&2u32.to_le_bytes());
    out.extend_from_slice(&(b0.len() as u32).to_le_bytes());
    out.extend_from_slice(&(b1.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&(expected as u64).to_le_bytes());
    out.extend_from_slice(b0);
    out.extend_from_slice(b1);
}

fn encode_result_u64<E: std::fmt::Debug>(
    res: Result<u64, E>,
    err_codes: &BTreeMap<String, i64>,
) -> i64 {
    match res {
        Ok(v) => v as i64,
        Err(e) => {
            let key = format!("{e:?}");
            *err_codes
                .get(&key)
                .unwrap_or_else(|| panic!("missing err code for `{key}` in {err_codes:?}"))
        }
    }
}

fn encode_result_bool<E: std::fmt::Debug>(
    res: Result<bool, E>,
    err_codes: &BTreeMap<String, i64>,
) -> i64 {
    match res {
        Ok(b) => i64::from(b),
        Err(e) => {
            let key = format!("{e:?}");
            *err_codes
                .get(&key)
                .unwrap_or_else(|| panic!("missing err code for `{key}` in {err_codes:?}"))
        }
    }
}

fn encode_result_unit<E: std::fmt::Debug>(
    res: Result<(), E>,
    err_codes: &BTreeMap<String, i64>,
) -> i64 {
    match res {
        Ok(()) => 0,
        Err(e) => {
            let key = format!("{e:?}");
            *err_codes
                .get(&key)
                .unwrap_or_else(|| panic!("missing err code for `{key}` in {err_codes:?}"))
        }
    }
}

#[test]
fn test_real_noble_nostd_core_convert_and_dual_target_compile() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let opts = ConvertOptions {
        only_fn: None,
        compile_x86: true,
        compile_wasm: true,
    };

    let tmp_dir = make_temp_dir("wasm-validate");
    let mut wasm_paths: Vec<PathBuf> = Vec::new();
    let mut total_converted_real_fns = 0usize;

    for (rel_path, required_fns) in REAL_CORE_TARGETS {
        let full_path = root.join(rel_path);
        let report = convert_nostd_file(&full_path, &opts)
            .unwrap_or_else(|e| panic!("convert_nostd_file failed on {rel_path}: {e}"));

        // Strictly honest untrusted frontend metadata (Invariant #15 & #16)
        assert_eq!(report.schema, CONVERSION_REPORT_SCHEMA);
        assert_eq!(report.trust_role, UNTRUSTED_FRONTEND_TRUST_ROLE);
        assert!(!report.execution_admitted);
        assert!(!report.source_verified);
        assert_eq!(
            report.report_blake3,
            compute_conversion_report_blake3(&report),
            "report_blake3 must be deterministic and exhaustive"
        );
        assert!(
            report.stripped_verus_items >= 1,
            "{rel_path} should strip real Verus ghost items"
        );

        let mut converted_map: BTreeMap<String, String> = BTreeMap::new();
        for f in &report.functions {
            if let FunctionConversionStatus::Converted {
                fn_name,
                line: _,
                col: _,
                arity,
                ssa_blake3,
                nssa_source,
                abi_params: _,
                return_encoding: _,
                compiled,
            } = f
            {
                assert!((1..=4).contains(arity));
                // Verify both parsers agree bit-for-bit
                let ast_prog = noble_ssa_ast::parse_store_world_ssa(nssa_source)
                    .unwrap_or_else(|e| panic!("noble-ssa-ast parse failed for {fn_name}: {e}"));
                let full_prog = parse_store_world_ssa(nssa_source, &reg)
                    .unwrap_or_else(|e| panic!("noble-ssa parse failed for {fn_name}: {e}"));
                assert_eq!(ast_prog.ssa_blake3(), ssa_blake3.as_str());
                assert_eq!(full_prog.ssa_blake3(), ssa_blake3.as_str());

                let summary = compiled.as_ref().expect("compiled summary populated");
                assert!(summary.x86_text_len.unwrap_or(0) > 0);
                assert!(summary.wasm_len.unwrap_or(0) > 8);

                converted_map.insert(fn_name.clone(), nssa_source.clone());
            }
        }

        for &req_fn in *required_fns {
            let nssa = converted_map.get(req_fn).unwrap_or_else(|| {
                panic!("expected real Noble #![no_std] fn `{req_fn}` in `{rel_path}` to convert")
            });
            let x86 = compile_nssa_to_x86(nssa)
                .unwrap_or_else(|e| panic!("x86 compile failed for `{req_fn}`: {e}"));
            assert!(!x86.text_bytes.is_empty());

            let wasm = compile_nssa_to_wasm(nssa)
                .unwrap_or_else(|e| panic!("wasm compile failed for `{req_fn}`: {e}"));
            assert_eq!(&wasm.wasm_bytes[0..4], b"\0asm");
            assert_eq!(&wasm.wasm_bytes[4..8], &[1, 0, 0, 0]);
            let wp = tmp_dir.join(format!("{req_fn}.wasm"));
            fs::write(&wp, &wasm.wasm_bytes).expect("write wasm");
            wasm_paths.push(wp);
            total_converted_real_fns = total_converted_real_fns.saturating_add(1);
        }
    }

    assert_eq!(total_converted_real_fns, 26);

    // Validate EVERY emitted .wasm binary with live Bun `WebAssembly.validate` when available!
    if let Some(bun_bin) = find_bun_bin() {
        let mut script = String::from(
            "import { readFileSync } from 'node:fs';\nlet ok = 0;\nconst paths = process.argv.slice(2);\n",
        );
        script.push_str(
            "for (const p of paths) {\n\
               const bytes = readFileSync(p);\n\
               if (!WebAssembly.validate(bytes)) {\n\
                 console.error('WASM_INVALID:', p);\n\
                 process.exit(1);\n\
               }\n\
               ok++;\n\
             }\n\
             console.log('BUN_WASM_VALIDATE_PASS count=' + ok);\n",
        );
        let script_path = tmp_dir.join("validate_all.mjs");
        fs::write(&script_path, script).expect("write validate_all.mjs");
        let out = Command::new(&bun_bin)
            .arg(&script_path)
            .args(&wasm_paths)
            .output()
            .expect("run bun WebAssembly.validate");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "Bun WebAssembly.validate failed:\nstdout: {stdout}\nstderr: {stderr}"
        );
        assert!(
            stdout.contains("BUN_WASM_VALIDATE_PASS count=26"),
            "unexpected bun output: {stdout}"
        );
        eprintln!("{stdout}");
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_zen5_prot_none_poisoned_stack_differential_parity_against_real_noble_core() {
    let root = repo_root();
    let tmp_dir = make_temp_dir("zen5-parity");

    // 1. Mechanically convert & compile all 26 real Noble `#![no_std]` core functions to x86-64.
    let mut manifest = String::new();
    let mut fn_indices: BTreeMap<String, u32> = BTreeMap::new();
    let mut err_code_maps: BTreeMap<String, BTreeMap<String, i64>> = BTreeMap::new();
    let mut next_idx: u32 = 0;

    for (rel_path, fn_list) in REAL_CORE_TARGETS {
        let src = fs::read_to_string(root.join(rel_path))
            .unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
        for &fn_name in *fn_list {
            let lowered = convert_single_function_in_source(&src, fn_name)
                .unwrap_or_else(|e| panic!("convert `{fn_name}` in {rel_path}: {e}"));
            let x86 = compile_nssa_to_x86(&lowered.nssa_source)
                .unwrap_or_else(|e| panic!("x86 compile `{fn_name}`: {e}"));

            let bin_path = tmp_dir.join(format!("{fn_name}.x86_64.bin"));
            fs::write(&bin_path, &x86.text_bytes).expect("write x86 bin");
            manifest.push_str(&format!(
                "{fn_name} {} {}\n",
                x86.static_stack_bound_bytes,
                bin_path.display()
            ));

            if let ReturnEncoding::ResultScalar {
                ok_type: _,
                err_enum: _,
                err_codes,
            } = &lowered.return_encoding
            {
                err_code_maps.insert(fn_name.to_string(), err_codes.clone());
            }
            fn_indices.insert(fn_name.to_string(), next_idx);
            next_idx = next_idx.saturating_add(1);
        }
    }
    assert_eq!(next_idx, 26);

    let manifest_path = tmp_dir.join("manifest.txt");
    fs::write(&manifest_path, &manifest).expect("write manifest");

    // 2. Generate >= 7,800 differential test vectors using ACTUAL Rust calls to noble_pcc_elf_core & noble_pcc_core!
    let mut rng = DetRng::new(0x5eed_cafe_1234_5678);
    let mut vecs: Vec<u8> = Vec::with_capacity(512 * 1024);
    let mut total_vectors: usize = 0;

    // (1) extent_math::checked_nonnegative_i64 (300 vectors)
    {
        let idx = fn_indices["checked_nonnegative_i64"];
        let ec = &err_code_maps["checked_nonnegative_i64"];
        let edges: [i64; 8] = [i64::MIN, i64::MIN + 1, -1_000_000, -1, 0, 1, 42, i64::MAX];
        for x in edges {
            let exp = encode_result_u64(checked_nonnegative_i64(x), ec);
            push_scalar_vec(&mut vecs, idx, x as u64, 0, 0, 0, exp);
            total_vectors += 1;
        }
        for _ in 0..292 {
            let x = rng.next_u64() as i64;
            let exp = encode_result_u64(checked_nonnegative_i64(x), ec);
            push_scalar_vec(&mut vecs, idx, x as u64, 0, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (2) extent_math::is_valid_pow2_align (300 vectors)
    {
        let idx = fn_indices["is_valid_pow2_align"];
        for k in 0u32..64 {
            let v = 1u64 << k;
            push_scalar_vec(&mut vecs, idx, v, 0, 0, 0, i64::from(is_valid_pow2_align(v)));
            total_vectors += 1;
            let v2 = v.wrapping_add(1);
            push_scalar_vec(&mut vecs, idx, v2, 0, 0, 0, i64::from(is_valid_pow2_align(v2)));
            total_vectors += 1;
        }
        for v in [0u64, 3, 6, 12, u64::MAX, u64::MAX - 1] {
            push_scalar_vec(&mut vecs, idx, v, 0, 0, 0, i64::from(is_valid_pow2_align(v)));
            total_vectors += 1;
        }
        for _ in 0..166 {
            let v = rng.next_u64();
            push_scalar_vec(&mut vecs, idx, v, 0, 0, 0, i64::from(is_valid_pow2_align(v)));
            total_vectors += 1;
        }
    }

    // (3) extent_math::check_ptr_nonnull_aligned_nowrap (300 vectors)
    {
        let idx = fn_indices["check_ptr_nonnull_aligned_nowrap"];
        let ec = &err_code_maps["check_ptr_nonnull_aligned_nowrap"];
        let cases: [(u64, u64, u64); 10] = [
            (0, 64, 8),
            (0x1000, 64, 0),
            (0x1000, 64, 3),
            (0x1004, 64, 8),
            (0x1000, 64, 8),
            (0x1000, 0, 4096),
            (u64::MAX - 7, 16, 8), // overflow -> Err(ExtentOverflow)
            (0x2000_0000, 0x4000, 64),
            (0x2000_0001, 0x4000, 1),
            (0x4000_0000, 1024, 32),
        ];
        for (p, l, a) in cases {
            let exp = encode_result_u64(check_ptr_nonnull_aligned_nowrap(p, l, a), ec);
            push_scalar_vec(&mut vecs, idx, p, l, a, 0, exp);
            total_vectors += 1;
        }
        for i in 0..290 {
            let align = match i % 7 {
                0 => 0,
                1 => 3,
                2 => 1,
                3 => 8,
                4 => 16,
                5 => 64,
                _ => 4096,
            };
            let ptr = if i % 11 == 0 {
                0
            } else if i % 5 == 0 {
                (rng.next_u62() & !4095) | 3
            } else if i % 9 == 0 {
                !4095u64
            } else {
                (rng.next_u62() >> 4) & !4095
            };
            let len = if i % 9 == 0 {
                8192
            } else {
                rng.next_u62() & 0xffff_ffff
            };
            let exp = encode_result_u64(check_ptr_nonnull_aligned_nowrap(ptr, len, align), ec);
            push_scalar_vec(&mut vecs, idx, ptr, len, align, 0, exp);
            total_vectors += 1;
        }
    }

    // (4) extent_math::half_open_ranges_disjoint (300 vectors)
    {
        let idx = fn_indices["half_open_ranges_disjoint"];
        for _ in 0..300 {
            let a0 = rng.next_u64() & 0xffff;
            let a1 = a0.saturating_add(rng.next_u64() & 0xff);
            let b0 = rng.next_u64() & 0xffff;
            let b1 = b0.saturating_add(rng.next_u64() & 0xff);
            let exp = i64::from(half_open_ranges_disjoint(a0, a1, b0, b1));
            push_scalar_vec(&mut vecs, idx, a0, a1, b0, b1, exp);
            total_vectors += 1;
        }
    }

    // (5) interval_math::range_end_checked (300 vectors)
    {
        let idx = fn_indices["range_end_checked"];
        for i in 0..300 {
            let (base, len) = if i % 4 == 0 {
                (u64::MAX - (rng.next_u64() & 0xff), (rng.next_u64() & 0xfff) + 256)
            } else {
                (rng.next_u62() >> 2, rng.next_u62() >> 2)
            };
            let exp = match range_end_checked(base, len) {
                Some(v) => v as i64,
                None => -1,
            };
            push_scalar_vec(&mut vecs, idx, base, len, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (6) interval_math::ranges_disjoint_checked (300 vectors)
    {
        let idx = fn_indices["ranges_disjoint_checked"];
        let ec = &err_code_maps["ranges_disjoint_checked"];
        for i in 0..300 {
            let (a_base, a_len, b_base, b_len) = if i % 7 == 0 {
                (u64::MAX - 10, 20, 0, 10)
            } else if i % 7 == 1 {
                (100, 50, u64::MAX - 5, 10)
            } else {
                (
                    rng.next_u64() & 0x3ff,
                    rng.next_u64() & 0x7f,
                    rng.next_u64() & 0x3ff,
                    rng.next_u64() & 0x7f,
                )
            };
            let exp = encode_result_bool(ranges_disjoint_checked(a_base, a_len, b_base, b_len), ec);
            push_scalar_vec(&mut vecs, idx, a_base, a_len, b_base, b_len, exp);
            total_vectors += 1;
        }
    }

    // (7) interval_math::ensure_ranges_disjoint (300 vectors)
    {
        let idx = fn_indices["ensure_ranges_disjoint"];
        let ec = &err_code_maps["ensure_ranges_disjoint"];
        for i in 0..300 {
            let (a_base, a_len, b_base, b_len) = if i % 6 == 0 {
                (u64::MAX - 4, 10, 10, 5)
            } else {
                (
                    rng.next_u64() & 0x1ff,
                    rng.next_u64() & 0x7f,
                    rng.next_u64() & 0x1ff,
                    rng.next_u64() & 0x7f,
                )
            };
            let exp = encode_result_unit(ensure_ranges_disjoint(a_base, a_len, b_base, b_len), ec);
            push_scalar_vec(&mut vecs, idx, a_base, a_len, b_base, b_len, exp);
            total_vectors += 1;
        }
    }

    // (8) interval_math::compute_unverified_exec_bytes (300 vectors)
    {
        let idx = fn_indices["compute_unverified_exec_bytes"];
        let ec = &err_code_maps["compute_unverified_exec_bytes"];
        for _ in 0..300 {
            let total = rng.next_u62();
            let verified = rng.next_u62();
            let exp = encode_result_u64(compute_unverified_exec_bytes(total, verified), ec);
            push_scalar_vec(&mut vecs, idx, total, verified, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (9) interval_math::check_monotonic_unverified_gate (300 vectors)
    {
        let idx = fn_indices["check_monotonic_unverified_gate"];
        for _ in 0..300 {
            let base = rng.next_u64();
            let cur = rng.next_u64();
            let exp = i64::from(check_monotonic_unverified_gate(base, cur));
            push_scalar_vec(&mut vecs, idx, base, cur, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (10) linked_window_core::check_composed_stack_budget (300 vectors)
    {
        let idx = fn_indices["check_composed_stack_budget"];
        let ec = &err_code_maps["check_composed_stack_budget"];
        for i in 0..300 {
            let (c, k, m) = if i % 5 == 0 {
                (u64::MAX - 16, 64, 1024)
            } else {
                (rng.next_u62() >> 4, rng.next_u62() >> 4, rng.next_u62() >> 3)
            };
            let exp = encode_result_u64(check_composed_stack_budget(c, k, m), ec);
            push_scalar_vec(&mut vecs, idx, c, k, m, 0, exp);
            total_vectors += 1;
        }
    }

    // (11) linked_window_core::check_inclusive_step_sum (300 vectors)
    {
        let idx = fn_indices["check_inclusive_step_sum"];
        let ec = &err_code_maps["check_inclusive_step_sum"];
        for i in 0..300 {
            let (a, b) = match i % 6 {
                0 => (u64::MAX, 0),
                1 => (0, u64::MAX),
                2 => (u64::MAX - 5, 5), // sum == u64::MAX -> StepPlaceholderSentinel
                3 => (u64::MAX - 5, 10), // overflow -> StepSumOverflow
                _ => (rng.next_u62() >> 2, rng.next_u62() >> 2),
            };
            let exp = encode_result_u64(check_inclusive_step_sum(a, b), ec);
            push_scalar_vec(&mut vecs, idx, a, b, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (12) admission_core::required_props_for_profile (300 vectors)
    {
        let idx = fn_indices["required_props_for_profile"];
        let profiles = [
            (0u64, CoreReleaseProfile::CompilationVerified),
            (1u64, CoreReleaseProfile::SpecVerified),
            (2u64, CoreReleaseProfile::CallableCallee),
            (3u64, CoreReleaseProfile::SecretHandlingExecution),
        ];
        for i in 0..300 {
            let (disc, prof) = profiles[i % profiles.len()];
            let exp = i64::from(required_props_for_profile(prof));
            push_scalar_vec(&mut vecs, idx, disc, 0, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (13) admission_core::checked_bound_add_u64 (300 vectors)
    {
        let idx = fn_indices["checked_bound_add_u64"];
        let ec = &err_code_maps["checked_bound_add_u64"];
        for i in 0..300 {
            let (a, b) = match i % 6 {
                0 => (u64::MAX, 1),
                1 => (1, u64::MAX),
                2 => (u64::MAX - 10, 10),
                3 => (u64::MAX - 10, 20),
                _ => (rng.next_u62() >> 2, rng.next_u62() >> 2),
            };
            let exp = encode_result_u64(checked_bound_add_u64(a, b), ec);
            push_scalar_vec(&mut vecs, idx, a, b, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (14) admission_core::checked_bound_mul_u64 (300 vectors — stress-tests 64-bit overflow check!)
    {
        let idx = fn_indices["checked_bound_mul_u64"];
        let ec = &err_code_maps["checked_bound_mul_u64"];
        let mul_edges: [(u64, u64); 12] = [
            (0, 0),
            (0, u64::MAX),
            (u64::MAX, 0),
            (1, u64::MAX - 1),
            (1u64 << 32, 1u64 << 32),       // exact 2^64 overflow
            ((1u64 << 32) - 1, 1u64 << 32), // < 2^64 (Wait: >= 2^63, so skip ok>=2^63)
            (1u64 << 40, 1u64 << 24),       // overflow
            (1u64 << 31, 1u64 << 31),       // 2^62 < 2^63 Ok
            (0xffff_ffff, 0x8000_0000),     // < 2^63 Ok
            (0x1_0000_0001, 0x1_0000_0001), // overflow (both hi != 0)
            (0x3, 0x5555_5555_5555_5555),   // == u64::MAX -> PlaceholderSentinel!
            (0x5555_5555_5555_5555, 0x3),   // == u64::MAX -> PlaceholderSentinel!
        ];
        for (a, b) in mul_edges {
            // Keep Ok payloads < 2^63 (skip the 1 case where Ok >= 2^63)
            if matches!(checked_bound_mul_u64(a, b), Ok(v) if v >= (1u64 << 63)) {
                continue;
            }
            let exp = encode_result_u64(checked_bound_mul_u64(a, b), ec);
            push_scalar_vec(&mut vecs, idx, a, b, 0, 0, exp);
            total_vectors += 1;
        }
        for i in 0..289 {
            let (a, b) = match i % 5 {
                0 => (rng.next_u64(), rng.next_u64() | (1u64 << 33)), // mostly overflows
                1 => (rng.next_u64() & 0x7fff_ffff, rng.next_u64() & 0x7fff_ffff), // < 2^62 Ok
                2 => (rng.next_u64() & 0xffff_ffff, (rng.next_u64() & 0x7fff_ffff) << 1),
                3 => ((rng.next_u64() & 0xffff_ffff) | (1u64 << 32), (rng.next_u64() & 0xffff_ffff) | (1u64 << 32)),
                _ => (rng.next_u64() & 0xffff, rng.next_u64() & 0xffff_ffff),
            };
            if matches!(checked_bound_mul_u64(a, b), Ok(v) if v >= (1u64 << 63)) {
                continue;
            }
            let exp = encode_result_u64(checked_bound_mul_u64(a, b), ec);
            push_scalar_vec(&mut vecs, idx, a, b, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (15) admission_core::checked_bound_eval_affine (300 vectors)
    {
        let idx = fn_indices["checked_bound_eval_affine"];
        let ec = &err_code_maps["checked_bound_eval_affine"];
        for i in 0..300 {
            let (a, s, b) = if i % 5 == 0 {
                (1u64 << 33, 1u64 << 33, 10)
            } else if i % 5 == 1 {
                (10, 20, u64::MAX)
            } else {
                (
                    rng.next_u64() & 0x3fff_ffff,
                    rng.next_u64() & 0x3fff_ffff,
                    rng.next_u64() & 0x3fff_ffff,
                )
            };
            let exp = encode_result_u64(checked_bound_eval_affine(a, s, b), ec);
            push_scalar_vec(&mut vecs, idx, a, s, b, 0, exp);
            total_vectors += 1;
        }
    }

    // (16) nssa_parser_core::is_ascii_ws (300 vectors — covers ALL 256 u8 values + repeats)
    {
        let idx = fn_indices["is_ascii_ws"];
        for i in 0u32..300 {
            let b = (i & 0xff) as u8;
            let exp = i64::from(is_ascii_ws(b));
            push_scalar_vec(&mut vecs, idx, u64::from(b), 0, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (17) nssa_parser_core::strip_comment_end (300 vectors on PROT_NONE-guarded &[u8]!)
    {
        let idx = fn_indices["strip_comment_end"];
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
            let exp = strip_comment_end(s) as i64;
            push_slice1_vec(&mut vecs, idx, s, exp);
            total_vectors += 1;
        }
        for _ in 0..292 {
            let len = (rng.next_u64() % 64) as usize;
            let mut buf = Vec::with_capacity(len);
            for _ in 0..len {
                let r = rng.next_u64() % 10;
                buf.push(if r < 3 { b'/' } else { b'a' + (r as u8) });
            }
            let exp = strip_comment_end(&buf) as i64;
            push_slice1_vec(&mut vecs, idx, &buf, exp);
            total_vectors += 1;
        }
    }

    // (18) nssa_parser_core::validate_nssa_ident (300 vectors on PROT_NONE-guarded &[u8]!)
    {
        let idx = fn_indices["validate_nssa_ident"];
        let ec = &err_code_maps["validate_nssa_ident"];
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
            let exp = encode_result_unit(validate_nssa_ident(s), ec);
            push_slice1_vec(&mut vecs, idx, s, exp);
            total_vectors += 1;
        }
        for i in 0..292 {
            let len = (rng.next_u64() % 24) as usize;
            let mut buf = Vec::with_capacity(len);
            let alphabet = if i % 2 == 0 {
                b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789".as_slice()
            } else {
                b"abc0123456789_-.!@#/% ".as_slice()
            };
            for _ in 0..len {
                let c = alphabet[(rng.next_u64() as usize) % alphabet.len()];
                buf.push(c);
            }
            let exp = encode_result_unit(validate_nssa_ident(&buf), ec);
            push_slice1_vec(&mut vecs, idx, &buf, exp);
            total_vectors += 1;
        }
    }

    // (19) nssa_parser_core::validate_nssa_var_name (300 vectors on PROT_NONE-guarded &[u8]!)
    {
        let idx = fn_indices["validate_nssa_var_name"];
        let ec = &err_code_maps["validate_nssa_var_name"];
        let fixed: [&[u8]; 8] = [
            b"",
            b"abc",
            b"%",
            b"%x",
            b"%foo.bar_01",
            b"%bad-var",
            b"%0",
            b"%%",
        ];
        for s in fixed {
            let exp = encode_result_unit(validate_nssa_var_name(s), ec);
            push_slice1_vec(&mut vecs, idx, s, exp);
            total_vectors += 1;
        }
        for i in 0..292 {
            let len = (rng.next_u64() % 24) as usize;
            let mut buf = Vec::with_capacity(len);
            if len > 0 && i % 5 != 0 {
                buf.push(b'%');
            }
            let alphabet = if i % 2 == 0 {
                b"abcdefghijklmnopqrstuvwxyz0123456789_.".as_slice()
            } else {
                b"abc0123_.%-$ ".as_slice()
            };
            while buf.len() < len {
                buf.push(alphabet[(rng.next_u64() as usize) % alphabet.len()]);
            }
            let exp = encode_result_unit(validate_nssa_var_name(&buf), ec);
            push_slice1_vec(&mut vecs, idx, &buf, exp);
            total_vectors += 1;
        }
    }

    // (20) execd_slot_core::digest32_eq_ct (300 vectors on TWO PROT_NONE-guarded &[u8; 32]!)
    {
        let idx = fn_indices["digest32_eq_ct"];
        for bit_pos in 0..32usize {
            let mut a = [0u8; 32];
            for b in &mut a {
                *b = (rng.next_u64() & 0xff) as u8;
            }
            let mut b = a;
            // Exact equal
            push_buf2_vec(&mut vecs, idx, &a, &b, i64::from(digest32_eq_ct(&a, &b)));
            total_vectors += 1;
            // Single-bit flip at exact byte position `bit_pos`
            b[bit_pos] ^= 1u8 << (bit_pos & 7);
            push_buf2_vec(&mut vecs, idx, &a, &b, i64::from(digest32_eq_ct(&a, &b)));
            total_vectors += 1;
        }
        for i in 0..236 {
            let mut a = [0u8; 32];
            let mut b = [0u8; 32];
            for k in 0..32 {
                a[k] = (rng.next_u64() & 0xff) as u8;
                b[k] = if i % 3 == 0 {
                    a[k]
                } else {
                    (rng.next_u64() & 0xff) as u8
                };
            }
            push_buf2_vec(&mut vecs, idx, &a, &b, i64::from(digest32_eq_ct(&a, &b)));
            total_vectors += 1;
        }
    }

    // (21) execd_slot_core::advance_slot_generation (300 vectors)
    {
        let idx = fn_indices["advance_slot_generation"];
        let ec = &err_code_maps["advance_slot_generation"];
        for i in 0..300 {
            let g = if i % 10 == 0 {
                u64::MAX
            } else {
                rng.next_u62()
            };
            let exp = encode_result_u64(advance_slot_generation(g), ec);
            push_scalar_vec(&mut vecs, idx, g, 0, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (22) execd_slot_core::verify_slot_generation_monotone (300 vectors)
    {
        let idx = fn_indices["verify_slot_generation_monotone"];
        let ec = &err_code_maps["verify_slot_generation_monotone"];
        for i in 0..300 {
            let prev = rng.next_u64();
            let next = if i % 3 == 0 { prev } else { rng.next_u64() };
            let exp = encode_result_unit(verify_slot_generation_monotone(prev, next), ec);
            push_scalar_vec(&mut vecs, idx, prev, next, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (23) execd_slot_core::normalize_in_flight_reservation (300 vectors)
    {
        let idx = fn_indices["normalize_in_flight_reservation"];
        for i in 0..300 {
            let req = if i % 5 == 0 { 0 } else { rng.next_u64() };
            let exp = normalize_in_flight_reservation(req) as i64;
            push_scalar_vec(&mut vecs, idx, req, 0, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (24) execd_slot_core::plan_in_flight_release (300 vectors)
    {
        let idx = fn_indices["plan_in_flight_release"];
        let ec = &err_code_maps["plan_in_flight_release"];
        for i in 0..300 {
            let (cur, max_b, res_b) = match i % 5 {
                0 => (10, 0, 5),
                1 => (200, 100, 5),
                2 => (50, 100, 0),
                3 => (50, 100, 51),
                _ => {
                    let max_b = (rng.next_u62() & 0xffff_ffff) + 1;
                    let cur = rng.next_u64() % (max_b + 1);
                    let res_b = rng.next_u64() % (cur + 2);
                    (cur, max_b, res_b)
                }
            };
            let exp = encode_result_u64(plan_in_flight_release(cur, max_b, res_b), ec);
            push_scalar_vec(&mut vecs, idx, cur, max_b, res_b, 0, exp);
            total_vectors += 1;
        }
    }

    // (25) mesh_proto::mesh_op_to_u8 (300 vectors)
    {
        let idx = fn_indices["mesh_op_to_u8"];
        let ops = [
            (1u64, MeshOp::Ping),
            (2u64, MeshOp::KvGet),
            (3u64, MeshOp::KvSet),
            (4u64, MeshOp::FsRead),
            (5u64, MeshOp::FsWrite),
            (6u64, MeshOp::SipLoad),
            (7u64, MeshOp::SipMigrate),
            (8u64, MeshOp::CapDelegate),
        ];
        for i in 0..300 {
            let (disc, op) = ops[i % ops.len()];
            let exp = i64::from(mesh_op_to_u8(op));
            push_scalar_vec(&mut vecs, idx, disc, 0, 0, 0, exp);
            total_vectors += 1;
        }
    }

    // (26) mesh_proto::mesh_op_from_u8 (300 vectors — covers ALL 256 u8 values!)
    {
        let idx = fn_indices["mesh_op_from_u8"];
        for i in 0u32..300 {
            let b = (i & 0xff) as u8;
            let exp = match mesh_op_from_u8(b) {
                Some(op) => op as u8 as i64,
                None => -1,
            };
            push_scalar_vec(&mut vecs, idx, u64::from(b), 0, 0, 0, exp);
            total_vectors += 1;
        }
    }

    assert!(
        total_vectors >= 7_500,
        "expected >= 7,500 vectors, generated {total_vectors}"
    );
    let vec_path = tmp_dir.join("vectors.bin");
    fs::write(&vec_path, &vecs).expect("write vectors.bin");

    // 3. Compile and run the live Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack runner!
    let asm_path = tmp_dir.join("trampoline.S");
    let c_path = tmp_dir.join("harness.c");
    let exe_path = tmp_dir.join("zen5_runner");
    fs::write(&asm_path, TRAMPOLINE_ASM).expect("write trampoline.S");
    fs::write(&c_path, HARNESS_C).expect("write harness.c");

    let clang = find_clang_bin();
    let build = Command::new(&clang)
        .args(["-O2", "-std=c11", "-Wall", "-Wextra", "-o"])
        .arg(&exe_path)
        .arg(&c_path)
        .arg(&asm_path)
        .output()
        .expect("compile Zen 5 PROT_NONE harness");
    assert!(
        build.status.success(),
        "failed to compile harness with `{clang}`:\nstderr: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(&manifest_path)
        .arg(&vec_path)
        .output()
        .expect("run Zen 5 PROT_NONE harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE parity harness FAILED (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run.status
    );
    let expected_banner = format!(
        "ZEN5_NOSTD_PROT_NONE_PASS fns=26 total_calls={total_vectors} mismatches=0 clobbers=0 sigsegv=0"
    );
    assert!(
        stdout.contains(&expected_banner),
        "missing expected pass banner `{expected_banner}` in:\n{stdout}"
    );
    eprintln!("{stdout}");

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_ast_mutation_changes_nssa_and_blake3_and_const_endian_mut_slice() {
    let base_src = r#"
#![no_std]
#![forbid(unsafe_code)]

pub const SHIFT_BITS: u64 = 3;
pub const BASE_MASK: u64 = (1u64 << SHIFT_BITS) - 1;
pub const OFFSET_VAL: u64 = BASE_MASK + 10;

#[cfg(test)]
mod tests {
    #[test]
    fn ignored_test() {
        let _v = vec![1, 2, 3];
    }
}

pub fn decode_and_accumulate(buf: &[u8], limit: u64) -> u64 {
    if buf.len() < 4 {
        return 0;
    }
    let hdr = u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]) as u64;
    let mut acc: u64 = hdr.wrapping_add(OFFSET_VAL);
    for i in 0..limit {
        if i < buf.len() as u64 {
            acc = acc.wrapping_add(buf[i as usize] as u64);
        }
    }
    acc
}

pub fn write_le16_guarded(out: &mut [u8], off: usize, val: u16) -> u64 {
    if off.saturating_add(2) > out.len() {
        return 0;
    }
    out[off] = (val & 0xff) as u8;
    out[off.saturating_add(1)] = (val >> 8) as u8;
    2
}
"#;

    let orig = convert_single_function_in_source(base_src, "decode_and_accumulate")
        .expect("convert decode_and_accumulate");
    let mut_cond = base_src.replace("buf.len() < 4", "buf.len() <= 4");
    let mut_op = base_src.replace("BASE_MASK + 10", "BASE_MASK + 11");
    let mut_arith = base_src.replace("hdr.wrapping_add(OFFSET_VAL)", "hdr.wrapping_sub(OFFSET_VAL)");

    let m1 = convert_single_function_in_source(&mut_cond, "decode_and_accumulate")
        .expect("convert condition-mutated fn");
    let m2 = convert_single_function_in_source(&mut_op, "decode_and_accumulate")
        .expect("convert const-mutated fn");
    let m3 = convert_single_function_in_source(&mut_arith, "decode_and_accumulate")
        .expect("convert op-mutated fn");

    assert_ne!(orig.nssa_source, m1.nssa_source);
    assert_ne!(orig.ssa_blake3, m1.ssa_blake3);
    assert_ne!(orig.nssa_source, m2.nssa_source);
    assert_ne!(orig.ssa_blake3, m2.ssa_blake3);
    assert_ne!(orig.nssa_source, m3.nssa_source);
    assert_ne!(orig.ssa_blake3, m3.ssa_blake3);

    // Compile both functions to BOTH x86-64 AND wasm32
    let x86_dec = compile_nssa_to_x86(&orig.nssa_source).expect("compile decode x86");
    assert!(!x86_dec.text_bytes.is_empty());
    let wasm_dec = compile_nssa_to_wasm(&orig.nssa_source).expect("compile decode wasm");
    assert_eq!(&wasm_dec.wasm_bytes[0..4], b"\0asm");

    // Semantic parity on `decode_and_accumulate` via StoreWorld reference evaluator
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let dec_prog = parse_store_world_ssa(&orig.nssa_source, &reg).expect("parse dec prog");
    let sample_buf: [u8; 6] = [0x12, 0x34, 0x56, 0x78, 0x0a, 0x05];
    let mut mem = BTreeMap::new();
    for (i, &b) in sample_buf.iter().enumerate() {
        mem.insert(0x1000u64 + i as u64, b);
    }
    let eval_dec = eval_store_world_ssa(&dec_prog, [0x1000, sample_buf.len() as u64, 6, 0], &mut mem)
        .expect("eval decode_and_accumulate");
    let expected_dec = u64::from(u32::from_be_bytes([0x12, 0x34, 0x56, 0x78]))
        .wrapping_add(((1u64 << 3) - 1) + 10)
        .wrapping_add(sample_buf.iter().map(|&b| u64::from(b)).sum::<u64>());
    assert_eq!(eval_dec, expected_dec);

    let wr = convert_single_function_in_source(base_src, "write_le16_guarded")
        .expect("convert write_le16_guarded");
    assert!(wr.nssa_source.contains("@pre writable_table"));
    assert!(wr.nssa_source.contains("buf.store.u8"));
    let x86_wr = compile_nssa_to_x86(&wr.nssa_source).expect("compile write_le16 x86");
    assert!(!x86_wr.text_bytes.is_empty());
    let wasm_wr = compile_nssa_to_wasm(&wr.nssa_source).expect("compile write_le16 wasm");
    assert_eq!(&wasm_wr.wasm_bytes[0..4], b"\0asm");

    // Semantic parity on `write_le16_guarded` (verifies exact mutated bytes in StoreWorld memory)
    let wr_prog = parse_store_world_ssa(&wr.nssa_source, &reg).expect("parse wr prog");
    let mut out_mem = BTreeMap::new();
    for i in 0u64..8 {
        out_mem.insert(0x2000 + i, 0u8);
    }
    let eval_wr = eval_store_world_ssa(&wr_prog, [0x2000, 8, 2, 0xABCD], &mut out_mem)
        .expect("eval write_le16_guarded");
    assert_eq!(eval_wr, 2);
    assert_eq!(out_mem.get(&0x2002).copied(), Some(0xCD));
    assert_eq!(out_mem.get(&0x2003).copied(), Some(0xAB));
    assert_eq!(out_mem.get(&0x2004).copied(), Some(0x00));

    // Signed arithmetic shift, div/rem, min/max, and u64::from_le_bytes parity
    let extra_src = r#"
#![no_std]
pub fn signed_ops(a: i64, b: i64, shift: u64) -> i64 {
    let s = a >> (shift & 63);
    let q = if b != 0 { a / b } else { 0 };
    let r = if b != 0 { a % b } else { 0 };
    s.wrapping_add(q).wrapping_add(r).min(1_000_000).max(-1_000_000)
}
"#;
    let signed_fn = convert_single_function_in_source(extra_src, "signed_ops")
        .expect("convert signed_ops");
    let signed_prog = parse_store_world_ssa(&signed_fn.nssa_source, &reg).expect("parse signed_ops");
    for &(a, b, sh) in &[(-100i64, 7i64, 2u64), (-100, -7, 3), (250, -13, 1), (-1, 0, 5)] {
        let mut empty_mem = BTreeMap::new();
        let ev = eval_store_world_ssa(&signed_prog, [a as u64, b as u64, sh, 0], &mut empty_mem)
            .expect("eval signed_ops");
        let s = a >> (sh & 63);
        let q = if b != 0 { a / b } else { 0 };
        let r = if b != 0 { a % b } else { 0 };
        let exp = s
            .wrapping_add(q)
            .wrapping_add(r)
            .clamp(-1_000_000, 1_000_000);
        assert_eq!(ev as i64, exp, "signed_ops({a}, {b}, {sh}) mismatch");
    }
}

#[test]
fn test_fail_closed_waist_rejections_and_cli() {
    let adversarial_src = r#"
#![no_std]

pub unsafe fn bad_unsafe_fn(x: u64) -> u64 {
    x + 1
}

pub fn bad_unsafe_block(x: u64) -> u64 {
    unsafe { x + 1 }
}

pub fn bad_raw_const_ptr(p: *const u8) -> u64 {
    p as u64
}

pub fn bad_raw_mut_ptr(x: u64) -> u64 {
    let _p = x as *mut u8;
    x
}

pub fn bad_vec_alloc(x: u64) -> u64 {
    let _v = Vec::new();
    x
}

pub fn bad_box_alloc(x: u64) -> u64 {
    let _b = Box::new(x);
    x
}

pub fn bad_string_alloc(x: u64) -> u64 {
    let _s = String::new();
    x
}

pub fn bad_alloc_path(x: u64) -> u64 {
    let _v = alloc::vec::Vec::new();
    x
}

pub fn bad_direct_recursion(n: u64) -> u64 {
    if n == 0 {
        1
    } else {
        n.wrapping_mul(bad_direct_recursion(n - 1))
    }
}

pub fn bad_mutual_a(n: u64) -> u64 {
    if n == 0 { 0 } else { bad_mutual_b(n - 1) }
}

pub fn bad_mutual_b(n: u64) -> u64 {
    if n == 0 { 1 } else { bad_mutual_a(n - 1) }
}

pub fn bad_dyn_trait(x: &dyn core::fmt::Debug) -> u64 {
    0
}

pub fn bad_closure(x: u64) -> u64 {
    let f = |v: u64| v + 1;
    f(x)
}

pub fn bad_move_closure(x: u64) -> u64 {
    let f = move || x + 1;
    f()
}

pub fn bad_f64_param(x: f64) -> u64 {
    0
}

pub fn bad_f32_literal(x: u64) -> u64 {
    let _y = 1.5f32;
    x
}

pub fn bad_float_cast(x: u64) -> u64 {
    let _y = x as f64;
    x
}

pub fn bad_unbounded_while(mut x: u64) -> u64 {
    while x != 0 {
        x = x >> 1;
    }
    x
}

pub fn good_control_fn(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}
"#;

    let report = convert_nostd_source("adversarial.rs", adversarial_src, &ConvertOptions::default())
        .expect("scan adversarial module");
    assert_eq!(report.converted_count, 1);
    assert_eq!(report.rejected_count, 18);
    assert!(!report.execution_admitted);
    assert!(!report.source_verified);

    let expected_rejections: &[(&str, NostdErrorCode)] = &[
        ("bad_unsafe_fn", NostdErrorCode::UnsafeForbidden),
        ("bad_unsafe_block", NostdErrorCode::UnsafeForbidden),
        ("bad_raw_const_ptr", NostdErrorCode::RawPtrForbidden),
        ("bad_raw_mut_ptr", NostdErrorCode::RawPtrForbidden),
        ("bad_vec_alloc", NostdErrorCode::AllocForbidden),
        ("bad_box_alloc", NostdErrorCode::AllocForbidden),
        ("bad_string_alloc", NostdErrorCode::AllocForbidden),
        ("bad_alloc_path", NostdErrorCode::AllocForbidden),
        ("bad_direct_recursion", NostdErrorCode::RecursionForbidden),
        ("bad_mutual_a", NostdErrorCode::RecursionForbidden),
        ("bad_mutual_b", NostdErrorCode::RecursionForbidden),
        ("bad_dyn_trait", NostdErrorCode::HigherOrderForbidden),
        ("bad_closure", NostdErrorCode::HigherOrderForbidden),
        ("bad_move_closure", NostdErrorCode::HigherOrderForbidden),
        ("bad_f64_param", NostdErrorCode::FloatForbidden),
        ("bad_f32_literal", NostdErrorCode::FloatForbidden),
        ("bad_float_cast", NostdErrorCode::FloatForbidden),
        ("bad_unbounded_while", NostdErrorCode::UnsupportedConstruct),
    ];

    let mut status_by_name = BTreeMap::new();
    for f in &report.functions {
        match f {
            FunctionConversionStatus::Converted {
                fn_name,
                line: _,
                col: _,
                arity: _,
                ssa_blake3: _,
                nssa_source: _,
                abi_params: _,
                return_encoding: _,
                compiled: _,
            } => {
                status_by_name.insert(fn_name.clone(), Ok(()));
            }
            FunctionConversionStatus::Rejected {
                fn_name,
                line,
                col,
                code,
                reason,
            } => {
                assert!(*line >= 1 && *col >= 1);
                assert!(!reason.is_empty());
                status_by_name.insert(fn_name.clone(), Err(*code));
            }
        }
    }

    for &(name, want_code) in expected_rejections {
        let got = status_by_name
            .get(name)
            .unwrap_or_else(|| panic!("missing status for `{name}`"));
        assert_eq!(
            *got,
            Err(want_code),
            "expected `{name}` to reject with {want_code}, got {got:?}"
        );
    }
    assert_eq!(status_by_name.get("good_control_fn"), Some(&Ok(())));

    // Exercise the real CLI binary (`scan --json` and `convert --out-dir --compile-x86 --compile-wasm --json`)
    let bin = env!("CARGO_BIN_EXE_noble-nostd-to-nssa");
    let tmp_dir = make_temp_dir("cli-test");
    let in_rs = root_or_file(&tmp_dir, "good.rs", adversarial_src);
    let out_dir = tmp_dir.join("out");

    let scan_out = Command::new(bin)
        .args(["scan", &in_rs.display().to_string(), "--json"])
        .output()
        .expect("run CLI scan");
    assert!(scan_out.status.success());
    let parsed_scan: noble_nostd_to_nssa::ConversionReport =
        serde_json::from_slice(&scan_out.stdout).expect("parse CLI scan JSON");
    assert_eq!(parsed_scan.converted_count, 1);
    assert_eq!(parsed_scan.rejected_count, 18);

    let conv_out = Command::new(bin)
        .args([
            "convert",
            &in_rs.display().to_string(),
            "--out-dir",
            &out_dir.display().to_string(),
            "--fn",
            "good_control_fn",
            "--compile-x86",
            "--compile-wasm",
            "--json",
        ])
        .output()
        .expect("run CLI convert");
    assert!(
        conv_out.status.success(),
        "CLI convert failed: {}",
        String::from_utf8_lossy(&conv_out.stderr)
    );
    assert!(out_dir.join("good_control_fn.nssa").exists());
    assert!(out_dir.join("good_control_fn.x86_64.bin").exists());
    assert!(out_dir.join("good_control_fn.wasm").exists());
    assert!(out_dir.join("conversion-report.json").exists());

    // CLI convert on a forbidden function MUST fail closed (non-zero exit + exact error code)
    let bad_conv = Command::new(bin)
        .args([
            "convert",
            &in_rs.display().to_string(),
            "--out-dir",
            &out_dir.display().to_string(),
            "--fn",
            "bad_unsafe_block",
        ])
        .output()
        .expect("run CLI convert on bad_unsafe_block");
    assert!(!bad_conv.status.success());
    let bad_stderr = String::from_utf8_lossy(&bad_conv.stderr);
    assert!(
        bad_stderr.contains("E_NOSTD_UNSAFE_FORBIDDEN"),
        "expected E_NOSTD_UNSAFE_FORBIDDEN in stderr, got: {bad_stderr}"
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

fn root_or_file(dir: &Path, name: &str, content: &str) -> PathBuf {
    let p = dir.join(name);
    let mut f = fs::File::create(&p).expect("create file");
    f.write_all(content.as_bytes()).expect("write file");
    p
}
