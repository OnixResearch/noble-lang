#![forbid(unsafe_code)]
//! End-to-End Mechanical Lowering, Triple-Target Compilation, Fat `.npkg` v3 Geometry
//! Validation, and Live x86-64 `PROT_NONE` Silicon Parity Suite for `onix-mesh-core`
//! (`onix_mesh_drop_transition`, `onix_mesh_lease_approve_ttl`,
//! `onix_mesh_validate_drop_filename`).
//!
//! Verifies:
//! 1. Pure `#![no_std]` Rust functions matching `OnixResearch/onix-mesh/crates/onix-mesh-core`
//!    lower deterministically through untrusted `tools/noble-nostd-to-nssa` (`convert_nostd_source`);
//! 2. Checked-in `kernels/fleet/onix_mesh_drop_fsm.nssa` matches the mechanically lowered `.nssa`
//!    output for `onix_mesh_drop_transition` byte-for-byte;
//! 3. All 3 lowered `.nssa` modules parse identically under `noble-ssa-ast` and `noble-ssa`, and
//!    compile to ALL THREE targets:
//!    - Native `x86_64` via `compile_nssa_to_x86`
//!    - Native `aarch64` via `noble_lower::aarch64_lower::lower_nssa_to_aarch64`
//!    - Portable `wasm32` via `compile_nssa_to_wasm` (+ Bun `WebAssembly.validate` when present);
//! 4. Lowered `x86_64` + `aarch64` slices pack into a valid `NFAT` multi-ISA fat payload and pass
//!    Verus-verified `.npkg` v3 section layout & `NPTB` proof-table bijection validators in
//!    `noble-pcc-elf-core` (plus fail-closed negative controls);
//! 5. 100% bit-for-bit parity across reference Rust, StoreWorld SSA interpreter, AArch64
//!    architectural interpreter (`eval_a64_insts`), AND live x86-64 silicon execution with
//!    `PROT_NONE`-flanked `RX` code pages, `PROT_NONE`-flanked right-aligned `RO` buffer pages,
//!    8 KiB `0xA5A5A5A5DEADBEEF` stack poisoning, and 6-GPR System V callee-saved sentinel checks.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::aarch64_lower::{eval_a64_insts, lower_nssa_to_aarch64, A64EvalState};
use noble_nostd_to_nssa::{
    compile_nssa_to_wasm, compile_nssa_to_x86, compute_conversion_report_blake3,
    convert_nostd_source, convert_single_function_in_source, ConvertOptions,
    FunctionConversionStatus, CONVERSION_REPORT_SCHEMA, UNTRUSTED_FRONTEND_TRUST_ROLE,
};
use noble_pcc_elf_core::elf64_loader::{validate_isa_code_slice, TargetIsa};
use noble_pcc_elf_core::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, verify_nfat_slice_table_and_zero_gaps,
    NfatSliceEntry, NFAT_HEADER_BYTES, NFAT_MAGIC, NFAT_MAX_ALIGN16_GAP, NFAT_RECORD_BYTES,
    NFAT_SLICE_ALIGN_16,
};
use noble_pcc_elf_core::npkg_header_core::v3::{
    parse_npkg_v3_proof_table_header, validate_npkg_v3_proof_bijection,
    validate_npkg_v3_proof_table_zero_gaps, validate_npkg_v3_section_layout, NpkgV3CoreError,
    NpkgV3ProofEntryGeom, NPKG_FLAG_HAS_PROOF_TABLE, NPKG_PROOF_ENTRY_BYTES,
    NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_PROOF_TABLE_MAGIC, NPKG_V3_DEPTH_SPEC_VERIFIED,
    NPKG_V3_HEADER_SIZE, NPKG_VERSION_V3,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Pure `#![no_std]` Rust definitions matching `OnixResearch/onix-mesh/crates/onix-mesh-core`:
/// - `onix_mesh_drop_transition`: exact 6-state (`0=Offered, 1=Accepted, 2=Streaming/Transferring,
///   3=Verified, 4=Rejected/Declined, 5=Cancelled/Failed`) 36-pair transition table (7 legal,
///   29 illegal, out-of-range fail-closed `0`).
/// - `onix_mesh_lease_approve_ttl`: strict UCAN biometric lease TTL non-escalation
///   (`1 <= approved_ttl <= requested_ttl <= max_ttl` -> `approved_ttl`, else `-1`).
/// - `onix_mesh_validate_drop_filename`: fail-closed Mesh Drop basename validator
///   (`1..=255` bytes, `len <= buf.len()`, rejects exact `.` and `..`, rejects `/`, `\`,
///   NUL, ASCII control `< 0x20`, and `0x7F`; returns `0` on valid, negative code on reject).
const ONIX_MESH_NOSTD_SOURCE: &str = r#"
#![no_std]
#![forbid(unsafe_code)]

pub const DROP_STATE_OFFERED: i64 = 0;
pub const DROP_STATE_ACCEPTED: i64 = 1;
pub const DROP_STATE_STREAMING: i64 = 2;
pub const DROP_STATE_VERIFIED: i64 = 3;
pub const DROP_STATE_REJECTED: i64 = 4;
pub const DROP_STATE_CANCELLED: i64 = 5;

pub const MAX_DROP_FILENAME_BYTES: i64 = 255;

pub fn onix_mesh_drop_transition(from_state: i64, to_state: i64) -> i64 {
    if from_state == DROP_STATE_OFFERED {
        if to_state == DROP_STATE_ACCEPTED
            || to_state == DROP_STATE_REJECTED
            || to_state == DROP_STATE_CANCELLED
        {
            return 1;
        }
        return 0;
    }
    if from_state == DROP_STATE_ACCEPTED {
        if to_state == DROP_STATE_STREAMING || to_state == DROP_STATE_CANCELLED {
            return 1;
        }
        return 0;
    }
    if from_state == DROP_STATE_STREAMING {
        if to_state == DROP_STATE_VERIFIED || to_state == DROP_STATE_CANCELLED {
            return 1;
        }
        return 0;
    }
    0
}

pub fn onix_mesh_lease_approve_ttl(requested_ttl: i64, approved_ttl: i64, max_ttl: i64) -> i64 {
    if max_ttl < 1 {
        return -1;
    }
    if requested_ttl < 1 || requested_ttl > max_ttl {
        return -1;
    }
    if approved_ttl < 1 || approved_ttl > requested_ttl {
        return -1;
    }
    approved_ttl
}

pub fn onix_mesh_validate_drop_filename(buf: &[u8], len: i64) -> i64 {
    if len <= 0 || len > MAX_DROP_FILENAME_BYTES {
        return -1;
    }
    let n: usize = len as usize;
    if n > buf.len() {
        return -1;
    }
    if n == 1 {
        if buf[0] == 0x2eu8 {
            return -2;
        }
    }
    if n == 2 {
        if buf[0] == 0x2eu8 {
            if buf[1] == 0x2eu8 {
                return -3;
            }
        }
    }
    let mut status: i64 = 0;
    for i in 0..n {
        let b = buf[i];
        if b == 0x2fu8 || b == 0x5cu8 {
            status = -4;
        } else if b < 0x20u8 || b == 0x7fu8 {
            status = -5;
        }
    }
    status
}
"#;

const ONIX_MESH_FNS: [&str; 3] = [
    "onix_mesh_drop_transition",
    "onix_mesh_lease_approve_ttl",
    "onix_mesh_validate_drop_filename",
];

// Reference Rust oracles mirroring `OnixResearch/onix-mesh/crates/onix-mesh-core/src/lib.rs` 1:1.

fn ref_drop_transition(from_state: i64, to_state: i64) -> i64 {
    let legal = matches!(
        (from_state, to_state),
        (0, 1) | (0, 4) | (0, 5) | (1, 2) | (1, 5) | (2, 3) | (2, 5)
    );
    i64::from(legal)
}

fn ref_lease_approve_ttl(requested_ttl: i64, approved_ttl: i64, max_ttl: i64) -> i64 {
    if max_ttl >= 1
        && requested_ttl >= 1
        && requested_ttl <= max_ttl
        && approved_ttl >= 1
        && approved_ttl <= requested_ttl
    {
        approved_ttl
    } else {
        -1
    }
}

fn ref_validate_drop_filename_code(buf: &[u8], len: i64) -> i64 {
    if len <= 0 || len > 255 {
        return -1;
    }
    let n = len as usize;
    if n > buf.len() {
        return -1;
    }
    if n == 1 && buf[0] == b'.' {
        return -2;
    }
    if n == 2 && buf[0] == b'.' && buf[1] == b'.' {
        return -3;
    }
    let mut status = 0i64;
    for &b in &buf[..n] {
        if b == b'/' || b == b'\\' {
            status = -4;
        } else if b < 0x20 || b == 0x7f {
            status = -5;
        }
    }
    status
}

/// Exact `onix-mesh-core::validate_drop_filename` boolean predicate for cross-checking.
fn ref_onix_mesh_core_filename_ok(bytes: &[u8]) -> bool {
    if bytes.is_empty()
        || bytes.len() > 255
        || bytes == b"."
        || bytes == b".."
        || bytes.contains(&b'/')
        || bytes.contains(&b'\\')
        || bytes.iter().any(|&b| b < 0x20 || b == 0x7f)
    {
        return false;
    }
    true
}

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
        "noble-onix-mesh-e2e-{}-{}-{seq}",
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

fn build_filename_vectors() -> Vec<(Vec<u8>, i64, &'static str)> {
    let max_valid = vec![b'z'; 255];
    let oversized = vec![b'a'; 256];
    let exact_255_with_ctrl = {
        let mut v = vec![b'x'; 255];
        v[254] = 0x07;
        v
    };
    let exact_255_with_slash = {
        let mut v = vec![b'x'; 255];
        v[127] = b'/';
        v
    };
    vec![
        // Valid filenames
        (b"whiteboard.png".to_vec(), 14, "valid simple png"),
        (b"report-2026.pdf".to_vec(), 15, "valid hyphenated pdf"),
        (
            b"report 2026 (final).pdf".to_vec(),
            23,
            "valid spaces and parens",
        ),
        (
            b"..hidden-file".to_vec(),
            13,
            "valid leading double-dot name",
        ),
        (b"a..b.tar.zst".to_vec(), 12, "valid interior double-dot"),
        (b"a".to_vec(), 1, "valid 1-byte"),
        (b".a".to_vec(), 2, "valid dotfile"),
        (b"a.".to_vec(), 2, "valid trailing dot"),
        (b"...".to_vec(), 3, "valid triple dot"),
        (b"caf\xc3\xa9.png".to_vec(), 9, "valid utf-8 bytes"),
        (max_valid, 255, "valid 255-byte max"),
        // Invalid empty / oversized / bad-len
        (b"".to_vec(), 0, "empty filename"),
        (b"whiteboard.png".to_vec(), 0, "zero len on non-empty buf"),
        (b"whiteboard.png".to_vec(), -1, "negative len -1"),
        (
            b"whiteboard.png".to_vec(),
            i64::MIN,
            "negative len i64::MIN",
        ),
        (oversized.clone(), 256, "256-byte oversized filename"),
        (b"short".to_vec(), 6, "len exceeds buf.len()"),
        (b"short".to_vec(), 255, "len 255 exceeds 5-byte buf"),
        // Exact dot and double-dot
        (b".".to_vec(), 1, "single dot"),
        (b"..".to_vec(), 2, "double dot"),
        // Path separators and traversal
        (
            b"../etc/passwd".to_vec(),
            13,
            "unix traversal ../etc/passwd",
        ),
        (
            b"../secret.key".to_vec(),
            13,
            "unix traversal ../secret.key",
        ),
        (b"a/b".to_vec(), 3, "forward slash a/b"),
        (b"dir/file.txt".to_vec(), 12, "forward slash dir/file.txt"),
        (b"/etc/shadow".to_vec(), 11, "leading forward slash"),
        (b"a\\b".to_vec(), 3, "backslash a\\b"),
        (b"dir\\file.txt".to_vec(), 12, "backslash dir\\file.txt"),
        (b"..\\windows\\system32".to_vec(), 19, "windows traversal"),
        // NUL and ASCII control chars (< 0x20 and 0x7F)
        (b"foo\0bar.txt".to_vec(), 11, "embedded NUL"),
        (b"\0".to_vec(), 1, "single NUL byte"),
        (b"bell\x07.txt".to_vec(), 9, "BEL control 0x07"),
        (b"line\nbreak.txt".to_vec(), 14, "LF control 0x0A"),
        (b"cr\r.txt".to_vec(), 7, "CR control 0x0D"),
        (b"tab\t.txt".to_vec(), 8, "TAB control 0x09"),
        (b"ctrl\x1fchar.txt".to_vec(), 13, "US control 0x1F"),
        (b"del\x7fchar.txt".to_vec(), 12, "DEL control 0x7F"),
        (exact_255_with_ctrl, 255, "255-byte with control at tail"),
        (exact_255_with_slash, 255, "255-byte with slash at middle"),
        // Prefix truncation where len < buf.len() (still valid if prefix is valid)
        (
            b"whiteboard.png/bad".to_vec(),
            14,
            "valid prefix before slash",
        ),
        (b"../etc/passwd".to_vec(), 2, "truncated prefix is exact .."),
    ]
}

fn build_lease_vectors() -> Vec<(i64, i64, i64, &'static str)> {
    vec![
        // Legal exact & attenuated TTLs
        (600, 600, 3_600, "exact requested TTL"),
        (3_600, 3_600, 3_600, "exact max TTL"),
        (1, 1, 3_600, "minimum 1s TTL"),
        (1, 1, 1, "minimum 1s across all args"),
        (600, 300, 3_600, "attenuated half TTL"),
        (3_600, 1, 3_600, "attenuated from max down to 1s"),
        (120, 60, 120, "attenuated at custom max"),
        (i64::MAX, i64::MAX, i64::MAX, "max i64 boundary"),
        (i64::MAX, 42, i64::MAX, "attenuated under i64::MAX"),
        // Escalation rejected fail-closed
        (600, 601, 3_600, "escalated by 1s"),
        (600, 900, 3_600, "escalated 600 -> 900"),
        (1, 2, 3_600, "escalated 1 -> 2"),
        (600, 3_600, 3_600, "escalated to max"),
        (600, 3_601, 3_600, "escalated past max"),
        // Zero / negative TTLs rejected fail-closed
        (600, 0, 3_600, "zero approved TTL"),
        (0, 0, 3_600, "zero requested and approved TTL"),
        (0, 1, 3_600, "zero requested TTL"),
        (600, -1, 3_600, "negative approved TTL"),
        (-1, -1, 3_600, "negative requested and approved TTL"),
        (i64::MIN, i64::MIN, 3_600, "i64::MIN TTLs"),
        (600, i64::MIN, 3_600, "i64::MIN approved TTL"),
        // Over-max requested TTL rejected fail-closed
        (3_601, 3_600, 3_600, "requested over max with max approved"),
        (
            3_601,
            300,
            3_600,
            "requested over max with attenuated approved",
        ),
        (3_601, 3_601, 3_600, "both over max"),
        (i64::MAX, 1, 3_600, "i64::MAX requested over max"),
        // Invalid max_ttl rejected fail-closed
        (1, 1, 0, "zero max_ttl"),
        (1, 1, -1, "negative max_ttl"),
        (1, 1, i64::MIN, "i64::MIN max_ttl"),
    ]
}

fn align_up(n: usize, align: usize) -> usize {
    (n + align - 1) & !(align - 1)
}

/// System V AMD64 ABI trampoline checking all 6 callee-saved GPRs, `%rsp`,
/// pre-poisoning 8,192 bytes (`1,024` qwords) below `%rsp` with `0xA5A5A5A5DEADBEEF`
/// before calling every compiled `.nssa` function, and verifying the untouched poison
/// region below `-(stack_bound_bytes + 128)` after return.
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
.Lonix_poison_fill:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lonix_poison_fill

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
    /* Check untouched poison region below -(stack_bound + 128). */
    movq 0(%rsp), %r10
    movq 40(%r10), %rbx
    movabsq $0xA5A5A5A5DEADBEEF, %rdx
    leaq -8192(%rsp), %r11
    testq %rbx, %rbx
    jz .Lonix_poison_done
.Lonix_poison_check:
    cmpq %rdx, (%r11)
    je 8f
    orq $256, %rcx
8:
    addq $8, %r11
    decq %rbx
    jnz .Lonix_poison_check
.Lonix_poison_done:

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
/// - Maps a `PROT_NONE | RO | PROT_NONE` guard-flanked input buffer page (right-aligned
///   against the upper `PROT_NONE` page so any 1-byte over-read immediately faults with SIGSEGV);
/// - For `kind == 1` (`buf: &[u8], len: i64`), binds `rdi = p0`, `rsi = b0_len`, `rdx = words[2]`.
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
    ExecSlot slots[16];
    char names[16][128];
    size_t n_slots = 0;
    char line[512];
    while (fgets(line, sizeof(line), mf)) {
        char path[384];
        char name[128];
        uint64_t sb = 0;
        if (sscanf(line, "%127s %" SCNu64 " %383s", name, &sb, path) == 3) {
            if (n_slots >= 16) { fprintf(stderr, "too many slots\n"); return 2; }
            slots[n_slots] = load_exec_guarded(path, sb);
            strncpy(names[n_slots], name, 127);
            names[n_slots][127] = '\0';
            n_slots++;
        }
    }
    fclose(mf);

    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    GuardBuf g0 = guard_alloc(page);

    FILE *vf = fopen(argv[2], "rb");
    if (!vf) { perror("open vectors"); return 2; }

    uint64_t total_calls = 0;
    uint64_t mismatches = 0;
    uint64_t clobbers = 0;
    uint8_t tmp0[4096];

    for (;;) {
        uint32_t hdr[4]; /* fn_idx, kind (0=scalar,1=slice_plus_len), b0_len, reserved */
        if (fread(hdr, sizeof(uint32_t), 4, vf) != 4) break;
        uint64_t words[5]; /* a0, a1, a2, a3, expected */
        if (fread(words, sizeof(uint64_t), 5, vf) != 5) {
            fprintf(stderr, "truncated vector words\n");
            return 2;
        }
        uint32_t fn_idx = hdr[0];
        uint32_t kind = hdr[1];
        uint32_t b0_len = hdr[2];
        if (fn_idx >= n_slots || b0_len > sizeof(tmp0)) {
            fprintf(stderr, "bad vector header fn=%u b0=%u\n", fn_idx, b0_len);
            return 2;
        }
        if (b0_len > 0 && fread(tmp0, 1, b0_len, vf) != b0_len) {
            fprintf(stderr, "trunc b0\n");
            return 2;
        }

        uint64_t a0 = words[0];
        uint64_t a1 = words[1];
        uint64_t a2 = words[2];
        uint64_t a3 = words[3];
        int64_t expected = (int64_t)words[4];

        if (kind == 1) {
            uint8_t *p0 = stage_ro_right_aligned(g0, tmp0, b0_len);
            a0 = (uint64_t)(uintptr_t)p0;
            a1 = (uint64_t)b0_len;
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

    printf("ONIX_MESH_PROT_NONE_PASS fns=%zu total_calls=%" PRIu64 " mismatches=%" PRIu64 " clobbers=%" PRIu64 " sigsegv=0\n",
        n_slots, total_calls, mismatches, clobbers);
    return (mismatches == 0 && clobbers == 0 && total_calls > 0) ? 0 : 1;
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

fn push_slice_with_len_vec(
    out: &mut Vec<u8>,
    fn_idx: u32,
    slice: &[u8],
    len_arg: i64,
    expected: i64,
) {
    out.extend_from_slice(&fn_idx.to_le_bytes());
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&(slice.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&(slice.len() as u64).to_le_bytes());
    out.extend_from_slice(&(len_arg as u64).to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&(expected as u64).to_le_bytes());
    out.extend_from_slice(slice);
}

#[test]
fn test_onix_mesh_nostd_lower_determinism_and_triple_target_compile() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let opts = ConvertOptions {
        only_fn: None,
        compile_x86: true,
        compile_wasm: true,
    };

    let report1 = convert_nostd_source("onix_mesh_core_kernels.rs", ONIX_MESH_NOSTD_SOURCE, &opts)
        .expect("convert_nostd_source pass 1");
    let report2 = convert_nostd_source("onix_mesh_core_kernels.rs", ONIX_MESH_NOSTD_SOURCE, &opts)
        .expect("convert_nostd_source pass 2");

    // Strictly untrusted frontend metadata invariants
    assert_eq!(report1.schema, CONVERSION_REPORT_SCHEMA);
    assert_eq!(report1.trust_role, UNTRUSTED_FRONTEND_TRUST_ROLE);
    assert!(!report1.execution_admitted);
    assert!(!report1.source_verified);
    assert_eq!(report1.converted_count, 3);
    assert_eq!(report1.rejected_count, 0);
    assert_eq!(
        report1.report_blake3,
        compute_conversion_report_blake3(&report1)
    );
    assert_eq!(
        report1, report2,
        "mechanical lowering must be deterministic"
    );

    let mut lowered_map: BTreeMap<String, (String, String)> = BTreeMap::new();
    let tmp_dir = make_temp_dir("triple-target");
    let mut wasm_paths: Vec<PathBuf> = Vec::new();

    for status in &report1.functions {
        match status {
            FunctionConversionStatus::Converted {
                fn_name,
                arity,
                ssa_blake3,
                nssa_source,
                compiled,
                ..
            } => {
                assert!((1..=4).contains(arity));

                // Parse under BOTH `noble-ssa-ast` and `noble-ssa`
                let ast_prog = noble_ssa_ast::parse_store_world_ssa(nssa_source)
                    .unwrap_or_else(|e| panic!("noble-ssa-ast failed for {fn_name}: {e}"));
                let full_prog = parse_store_world_ssa(nssa_source, &reg)
                    .unwrap_or_else(|e| panic!("noble-ssa failed for {fn_name}: {e}"));
                assert_eq!(ast_prog.ssa_blake3(), ssa_blake3.as_str());
                assert_eq!(full_prog.ssa_blake3(), ssa_blake3.as_str());

                // 1) Native x86_64 compilation
                let x86 = compile_nssa_to_x86(nssa_source)
                    .unwrap_or_else(|e| panic!("x86_64 compile failed for {fn_name}: {e}"));
                assert!(!x86.text_bytes.is_empty());
                let summary = compiled.as_ref().expect("compiled summary present");
                assert_eq!(summary.x86_text_len, Some(x86.text_len));

                // 2) Native aarch64 compilation via `noble-lower::aarch64_lower`
                let a64 = lower_nssa_to_aarch64(&full_prog)
                    .unwrap_or_else(|e| panic!("aarch64 lower failed for {fn_name}: {e}"));
                assert!(!a64.bytes.is_empty());
                assert_eq!(
                    a64.bytes.len() % 4,
                    0,
                    "AArch64 text must be 4-byte aligned"
                );
                assert!(
                    a64.lap_roundtrip_verified,
                    "{fn_name} must pass LAP roundtrip verification"
                );
                assert!(
                    a64.aapcs64_callee_saved_audit_passed,
                    "{fn_name} must pass AAPCS64 callee-saved audit"
                );

                // 3) Portable wasm32 compilation
                let wasm = compile_nssa_to_wasm(nssa_source)
                    .unwrap_or_else(|e| panic!("wasm32 compile failed for {fn_name}: {e}"));
                assert_eq!(&wasm.wasm_bytes[0..4], b"\0asm");
                assert_eq!(&wasm.wasm_bytes[4..8], &[1, 0, 0, 0]);
                assert_eq!(summary.wasm_len, Some(wasm.wasm_bytes.len()));

                let wp = tmp_dir.join(format!("{fn_name}.wasm"));
                fs::write(&wp, &wasm.wasm_bytes).expect("write wasm");
                wasm_paths.push(wp);

                eprintln!(
                    "LOWERED {fn_name}: arity={arity} nssa_lines={} nssa_bytes={} ssa_blake3={} x86_64_bytes={} x86_stack={} aarch64_bytes={} aarch64_insts={} aarch64_stack={} wasm32_bytes={}",
                    nssa_source.lines().count(),
                    nssa_source.len(),
                    ssa_blake3,
                    x86.text_bytes.len(),
                    x86.static_stack_bound_bytes,
                    a64.byte_len,
                    a64.insts.len(),
                    a64.static_stack_bound_bytes,
                    wasm.wasm_bytes.len(),
                );

                lowered_map.insert(fn_name.clone(), (nssa_source.clone(), ssa_blake3.clone()));
            }
            FunctionConversionStatus::Rejected {
                fn_name,
                code,
                reason,
                ..
            } => {
                panic!("unexpected rejection for `{fn_name}` ({code}): {reason}");
            }
        }
    }

    for fn_name in ONIX_MESH_FNS {
        assert!(
            lowered_map.contains_key(fn_name),
            "missing converted function `{fn_name}`"
        );
    }

    // Verify checked-in canonical `kernels/fleet/onix_mesh_drop_fsm.nssa` matches byte-for-byte!
    let checked_in_path = repo_root().join("kernels/fleet/onix_mesh_drop_fsm.nssa");
    let checked_in = fs::read_to_string(&checked_in_path).unwrap_or_else(|e| {
        panic!(
            "failed to read canonical `{}`: {e}",
            checked_in_path.display()
        )
    });
    let (generated_fsm_nssa, generated_fsm_b3) = &lowered_map["onix_mesh_drop_transition"];
    assert_eq!(
        checked_in, *generated_fsm_nssa,
        "kernels/fleet/onix_mesh_drop_fsm.nssa must match mechanically lowered output byte-for-byte"
    );
    let checked_ast = noble_ssa_ast::parse_store_world_ssa(&checked_in)
        .expect("checked-in onix_mesh_drop_fsm.nssa parses under noble-ssa-ast");
    let checked_full = parse_store_world_ssa(&checked_in, &reg)
        .expect("checked-in onix_mesh_drop_fsm.nssa parses under noble-ssa");
    assert_eq!(checked_ast.ssa_blake3(), generated_fsm_b3.as_str());
    assert_eq!(checked_full.ssa_blake3(), generated_fsm_b3.as_str());

    // Validate all 3 `.wasm` outputs via Bun `WebAssembly.validate` when present
    if let Some(bun_bin) = find_bun_bin() {
        let script = "\
import { readFileSync } from 'node:fs';\n\
let ok = 0;\n\
for (const p of process.argv.slice(2)) {\n\
  if (!WebAssembly.validate(readFileSync(p))) {\n\
    console.error('WASM_INVALID:', p);\n\
    process.exit(1);\n\
  }\n\
  ok++;\n\
}\n\
console.log('ONIX_MESH_BUN_WASM_VALIDATE_PASS count=' + ok);\n";
        let script_path = tmp_dir.join("validate_wasm.mjs");
        fs::write(&script_path, script).expect("write validate_wasm.mjs");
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
        assert!(stdout.contains("ONIX_MESH_BUN_WASM_VALIDATE_PASS count=3"));
        eprintln!("{stdout}");
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_onix_mesh_fat_npkg_v3_multi_isa_geometry_validation() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // Compile all 3 lowered functions to BOTH `x86_64` and `aarch64` slices.
    let mut x86_exec_text: Vec<u8> = Vec::new();
    let mut a64_exec_text: Vec<u8> = Vec::new();
    let mut sym_stack_bounds: Vec<u32> = Vec::new();
    let mut sym_isa_wire_ids: Vec<u32> = Vec::new();

    const ISA_WIRE_X86_64_BASELINE: u32 = 1;
    const ISA_WIRE_AARCH64_NEON: u32 = 3;

    let mut x86_spans: Vec<(u64, u64)> = Vec::new();
    let mut a64_spans: Vec<(u64, u64)> = Vec::new();

    for fn_name in ONIX_MESH_FNS {
        let lowered = convert_single_function_in_source(ONIX_MESH_NOSTD_SOURCE, fn_name)
            .unwrap_or_else(|e| panic!("lower {fn_name}: {e}"));
        let full_prog = parse_store_world_ssa(&lowered.nssa_source, &reg)
            .unwrap_or_else(|e| panic!("parse {fn_name}: {e}"));
        let x86 = compile_nssa_to_x86(&lowered.nssa_source)
            .unwrap_or_else(|e| panic!("x86 compile {fn_name}: {e}"));
        let a64 = lower_nssa_to_aarch64(&full_prog)
            .unwrap_or_else(|e| panic!("aarch64 lower {fn_name}: {e}"));

        // Append x86_64 slice (16-byte aligned)
        let x86_off = x86_exec_text.len() as u64;
        x86_exec_text.extend_from_slice(&x86.text_bytes);
        x86_spans.push((x86_off, x86.text_bytes.len() as u64));
        let x86_padded = align_up(x86_exec_text.len(), 16);
        x86_exec_text.resize(x86_padded, 0x90);
        sym_stack_bounds
            .push(u32::try_from(x86.static_stack_bound_bytes).expect("x86 stack bound fits u32"));
        sym_isa_wire_ids.push(ISA_WIRE_X86_64_BASELINE);

        // Append aarch64 slice (4-byte instruction aligned)
        let a64_off = a64_exec_text.len() as u64;
        a64_exec_text.extend_from_slice(&a64.bytes);
        a64_spans.push((a64_off, a64.byte_len as u64));
        sym_stack_bounds.push(a64.static_stack_bound_bytes);
        sym_isa_wire_ids.push(ISA_WIRE_AARCH64_NEON);
    }

    // Validate every individual ISA code slice through Verus-verified `validate_isa_code_slice`
    for &(off, len) in &x86_spans {
        validate_isa_code_slice(TargetIsa::X86_64, off, len, x86_exec_text.len() as u64)
            .expect("x86_64 code slice valid");
    }
    for &(off, len) in &a64_spans {
        validate_isa_code_slice(TargetIsa::Aarch64, off, len, a64_exec_text.len() as u64)
            .expect("aarch64 code slice valid & 4-byte aligned");
    }

    // Build canonical `NFAT` multi-ISA fat payload carrying BOTH `x86_64` + `aarch64` slices
    // with strict 16-byte alignment and zero-filled padding gaps.
    let slice_count: u32 = 2;
    let dir_end = NFAT_HEADER_BYTES + (slice_count as usize) * NFAT_RECORD_BYTES;
    let x86_slice_off = align_up(dir_end, NFAT_SLICE_ALIGN_16 as usize);
    let a64_slice_off = align_up(
        x86_slice_off + x86_exec_text.len(),
        NFAT_SLICE_ALIGN_16 as usize,
    );
    let nfat_total_len = a64_slice_off + a64_exec_text.len();

    let mut nfat_payload = vec![0u8; nfat_total_len];
    nfat_payload[0..8].copy_from_slice(&NFAT_MAGIC);
    nfat_payload[8..12].copy_from_slice(&slice_count.to_le_bytes());
    nfat_payload[12..16].copy_from_slice(&0u32.to_le_bytes());

    let write_nfat_rec =
        |buf: &mut [u8], idx: usize, isa_id: u32, off: usize, slice_bytes: &[u8]| {
            let rec = NFAT_HEADER_BYTES + idx * NFAT_RECORD_BYTES;
            let digest = blake3::hash(slice_bytes);
            buf[rec..rec + 4].copy_from_slice(&isa_id.to_le_bytes());
            buf[rec + 4..rec + 8].copy_from_slice(&0u32.to_le_bytes());
            buf[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
            buf[rec + 16..rec + 24].copy_from_slice(&(slice_bytes.len() as u64).to_le_bytes());
            buf[rec + 24..rec + 32].copy_from_slice(&0u64.to_le_bytes());
            buf[rec + 32..rec + 64].copy_from_slice(digest.as_bytes());
        };

    write_nfat_rec(
        &mut nfat_payload,
        0,
        ISA_WIRE_X86_64_BASELINE,
        x86_slice_off,
        &x86_exec_text,
    );
    write_nfat_rec(
        &mut nfat_payload,
        1,
        ISA_WIRE_AARCH64_NEON,
        a64_slice_off,
        &a64_exec_text,
    );
    nfat_payload[x86_slice_off..x86_slice_off + x86_exec_text.len()]
        .copy_from_slice(&x86_exec_text);
    nfat_payload[a64_slice_off..a64_slice_off + a64_exec_text.len()]
        .copy_from_slice(&a64_exec_text);

    // Verify NFAT via Verus-verified `noble_pcc_elf_core::nld1_nfat_core`
    let hdr = parse_nfat_header(&nfat_payload).expect("valid NFAT header");
    assert_eq!(hdr.slice_count, 2);
    assert_eq!(hdr.dir_end, dir_end);
    let rec0 = parse_nfat_slice_record(&nfat_payload, 0, hdr.slice_count).expect("NFAT rec0");
    let rec1 = parse_nfat_slice_record(&nfat_payload, 1, hdr.slice_count).expect("NFAT rec1");
    let nfat_entries: [NfatSliceEntry; 2] = [rec0, rec1];
    let nfat_tbl = verify_nfat_slice_table_and_zero_gaps(
        &nfat_payload,
        hdr.dir_end,
        &nfat_entries,
        NFAT_SLICE_ALIGN_16,
        NFAT_MAX_ALIGN16_GAP,
    )
    .expect("Verus-verified NFAT fat x86_64+aarch64 slice table must pass");
    assert_eq!(
        nfat_tbl.total_slice_bytes,
        (x86_exec_text.len() + a64_exec_text.len()) as u64
    );

    // Construct `.npkg` v3 outer section layout + 6-entry (`3 fns x 2 ISAs`) `NPTB` proof table
    // and verify against Verus-verified `noble_pcc_elf_core::npkg_header_core::v3`.
    let sym_count = sym_stack_bounds.len() as u32;
    assert_eq!(sym_count, 6);

    let pt_dir_end = NPKG_PROOF_TABLE_HEADER_BYTES + (sym_count as u64) * NPKG_PROOF_ENTRY_BYTES;
    let mut pt_bytes: Vec<u8> = vec![0u8; pt_dir_end as usize];
    pt_bytes[0..8].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
    pt_bytes[8..12].copy_from_slice(&sym_count.to_le_bytes());
    pt_bytes[12..16].copy_from_slice(&0u32.to_le_bytes());

    let mut proof_geoms: Vec<NpkgV3ProofEntryGeom> = Vec::with_capacity(sym_count as usize);
    for i in 0..(sym_count as usize) {
        let aligned_off = align_up(pt_bytes.len(), 8);
        pt_bytes.resize(aligned_off, 0u8);
        // Synthetic NLD1-framed placeholder blob (96-byte NLD1 header length) for geometry verification.
        // Note: full `build_npkg_v3_bytes` + `NoStdLeanKernel` CIC replay lives in `noble-verify-core`
        // / `noble-witness-check` (not a dependency of `tools/noble-nostd-to-nssa/Cargo.toml`).
        let blob_len: usize = 96;
        let mut blob = [0u8; 96];
        blob[0..4].copy_from_slice(b"NLD1");
        blob[4..6].copy_from_slice(&1u16.to_le_bytes());
        pt_bytes.extend_from_slice(&blob);

        proof_geoms.push(NpkgV3ProofEntryGeom {
            nld1_off: aligned_off as u64,
            nld1_len: blob_len as u64,
            stack_bound_bytes: sym_stack_bounds[i],
            isa_wire_id: sym_isa_wire_ids[i],
            verification_depth: NPKG_V3_DEPTH_SPEC_VERIFIED,
        });
    }

    let pt_hdr = parse_npkg_v3_proof_table_header(&pt_bytes, sym_count).expect("valid NPTB header");
    assert_eq!(pt_hdr.entry_count, sym_count);
    assert_eq!(pt_hdr.dir_end, pt_dir_end);

    validate_npkg_v3_proof_bijection(
        pt_bytes.len() as u64,
        pt_hdr.dir_end,
        &proof_geoms,
        &sym_stack_bounds,
        &sym_isa_wire_ids,
    )
    .expect("6-entry fat x86_64+aarch64 NPTB bijection must pass");

    validate_npkg_v3_proof_table_zero_gaps(&pt_bytes, pt_hdr.dir_end, &proof_geoms)
        .expect("NPTB zero-padding gap check must pass");

    // Verify outer `.npkg` v3 section layout geometry
    let payload_off = NPKG_V3_HEADER_SIZE;
    let payload_len = nfat_payload.len() as u64;
    let exec_text_off = align_up((payload_off + payload_len) as usize, 16) as u64;
    let exec_text_len = (x86_exec_text.len() + a64_exec_text.len()) as u64;
    let proof_table_off = align_up((exec_text_off + exec_text_len) as usize, 8) as u64;
    let proof_table_len = pt_bytes.len() as u64;
    let total_len = proof_table_off + proof_table_len;

    let layout = validate_npkg_v3_section_layout(
        NPKG_VERSION_V3,
        NPKG_FLAG_HAS_PROOF_TABLE,
        NPKG_V3_DEPTH_SPEC_VERIFIED,
        total_len,
        sym_count,
        payload_off,
        payload_len,
        exec_text_off,
        exec_text_len,
        proof_table_off,
        proof_table_len,
        sym_count,
        NPKG_PROOF_ENTRY_BYTES as u32,
    )
    .expect("Verus-verified .npkg v3 outer section layout must pass");
    assert_eq!(layout.proof_table_end, total_len);

    // Fail-closed negative controls on Verus-verified `.npkg` v3 geometry:
    // 1. Legacy v2 rejected
    assert_eq!(
        validate_npkg_v3_section_layout(
            2,
            NPKG_FLAG_HAS_PROOF_TABLE,
            NPKG_V3_DEPTH_SPEC_VERIFIED,
            total_len,
            sym_count,
            payload_off,
            payload_len,
            exec_text_off,
            exec_text_len,
            proof_table_off,
            proof_table_len,
            sym_count,
            NPKG_PROOF_ENTRY_BYTES as u32,
        ),
        Err(NpkgV3CoreError::BadVersion)
    );
    // 2. Missing proof entry count mismatch rejected
    assert_eq!(
        validate_npkg_v3_section_layout(
            NPKG_VERSION_V3,
            NPKG_FLAG_HAS_PROOF_TABLE,
            NPKG_V3_DEPTH_SPEC_VERIFIED,
            total_len,
            sym_count,
            payload_off,
            payload_len,
            exec_text_off,
            exec_text_len,
            proof_table_off,
            proof_table_len,
            sym_count - 1,
            NPKG_PROOF_ENTRY_BYTES as u32,
        ),
        Err(NpkgV3CoreError::ProofCountMismatch)
    );
    // 3. Non-zero padding byte in NPTB rejected
    let mut tampered_pt = pt_bytes.clone();
    tampered_pt.push(0x01);
    assert_eq!(
        validate_npkg_v3_proof_table_zero_gaps(&tampered_pt, pt_hdr.dir_end, &proof_geoms),
        Err(NpkgV3CoreError::ProofPaddingTamper)
    );

    eprintln!(
        "ONIX_MESH_FAT_NPKG_V3_GEOM_PASS x86_slice={}B aarch64_slice={}B nfat={}B nptb={}B syms={} total_v3={}B",
        x86_exec_text.len(),
        a64_exec_text.len(),
        nfat_payload.len(),
        pt_bytes.len(),
        sym_count,
        total_len
    );
}

#[test]
fn test_onix_mesh_ssa_and_aarch64_interpreter_100pct_parity() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let mut progs = BTreeMap::new();
    let mut a64_kernels = BTreeMap::new();
    for fn_name in ONIX_MESH_FNS {
        let lowered = convert_single_function_in_source(ONIX_MESH_NOSTD_SOURCE, fn_name)
            .unwrap_or_else(|e| panic!("lower {fn_name}: {e}"));
        let prog = parse_store_world_ssa(&lowered.nssa_source, &reg)
            .unwrap_or_else(|e| panic!("parse {fn_name}: {e}"));
        let a64 =
            lower_nssa_to_aarch64(&prog).unwrap_or_else(|e| panic!("aarch64 lower {fn_name}: {e}"));
        progs.insert(fn_name, prog);
        a64_kernels.insert(fn_name, a64);
    }

    const SP_INIT: u64 = 0x0000_0000_0020_0000;
    const RET_ADDR: u64 = 0x0000_0000_0000_cafe;
    const BUF_BASE: u64 = 0x0000_0000_0040_0000;

    // 1. Exhaustive all 36 (DropState, DropState) pairs + out-of-range states
    {
        let prog = &progs["onix_mesh_drop_transition"];
        let a64 = &a64_kernels["onix_mesh_drop_transition"];

        let mut legal_count = 0usize;
        let mut illegal_count = 0usize;
        for from in 0i64..6 {
            for to in 0i64..6 {
                let expected = ref_drop_transition(from, to);
                if expected == 1 {
                    legal_count += 1;
                } else {
                    illegal_count += 1;
                }

                let mut mem = BTreeMap::new();
                let ssa_got = eval_store_world_ssa(prog, [from as u64, to as u64, 0, 0], &mut mem)
                    .expect("eval_store_world_ssa drop_transition")
                    as i64;
                assert_eq!(ssa_got, expected, "SSA mismatch for ({from}, {to})");

                let st = A64EvalState::aapcs64_entry(&[from as u64, to as u64], SP_INIT, RET_ADDR);
                let out =
                    eval_a64_insts(&a64.insts, st, 10_000).expect("eval_a64_insts drop_transition");
                assert!(out.halted);
                assert_eq!(out.sp, SP_INIT);
                assert_eq!(
                    out.regs[0] as i64, expected,
                    "A64 mismatch for ({from}, {to})"
                );
            }
        }
        assert_eq!(legal_count, 7);
        assert_eq!(illegal_count, 29);
        assert_eq!(legal_count + illegal_count, 36);

        // Out-of-range states MUST fail closed to `0`
        let oob_states = [i64::MIN, -100, -1, 6, 7, 255, i64::MAX];
        for &s in &oob_states {
            for &other in &[0i64, 1, 2, 3, 4, 5, s] {
                for &(from, to) in &[(s, other), (other, s)] {
                    let mut mem = BTreeMap::new();
                    let ssa_got =
                        eval_store_world_ssa(prog, [from as u64, to as u64, 0, 0], &mut mem)
                            .expect("SSA oob drop_transition") as i64;
                    assert_eq!(ssa_got, 0, "SSA oob must fail closed for ({from}, {to})");

                    let st =
                        A64EvalState::aapcs64_entry(&[from as u64, to as u64], SP_INIT, RET_ADDR);
                    let out =
                        eval_a64_insts(&a64.insts, st, 10_000).expect("A64 oob drop_transition");
                    assert!(out.halted);
                    assert_eq!(
                        out.regs[0] as i64, 0,
                        "A64 oob must fail closed for ({from}, {to})"
                    );
                }
            }
        }
    }

    // 2. Lease non-escalation vectors
    {
        let prog = &progs["onix_mesh_lease_approve_ttl"];
        let a64 = &a64_kernels["onix_mesh_lease_approve_ttl"];

        for (req, app, max_ttl, label) in build_lease_vectors() {
            let expected = ref_lease_approve_ttl(req, app, max_ttl);

            let mut mem = BTreeMap::new();
            let ssa_got =
                eval_store_world_ssa(prog, [req as u64, app as u64, max_ttl as u64, 0], &mut mem)
                    .expect("SSA lease_approve_ttl") as i64;
            assert_eq!(ssa_got, expected, "SSA lease mismatch ({label})");

            let st = A64EvalState::aapcs64_entry(
                &[req as u64, app as u64, max_ttl as u64],
                SP_INIT,
                RET_ADDR,
            );
            let out = eval_a64_insts(&a64.insts, st, 10_000).expect("A64 lease_approve_ttl");
            assert!(out.halted);
            assert_eq!(out.sp, SP_INIT);
            assert_eq!(out.regs[0] as i64, expected, "A64 lease mismatch ({label})");
        }
    }

    // 3. Exhaustive `validate_drop_filename` vectors
    {
        let prog = &progs["onix_mesh_validate_drop_filename"];
        let a64 = &a64_kernels["onix_mesh_validate_drop_filename"];

        for (bytes, len_arg, label) in build_filename_vectors() {
            let expected = ref_validate_drop_filename_code(&bytes, len_arg);
            if len_arg >= 0 && (len_arg as usize) <= bytes.len() {
                let slice_ok = ref_onix_mesh_core_filename_ok(&bytes[..len_arg as usize]);
                assert_eq!(
                    expected == 0,
                    slice_ok,
                    "oracle parity mismatch with onix-mesh-core for `{label}`"
                );
            } else {
                assert!(expected < 0, "invalid len must reject for `{label}`");
            }

            let mut mem = BTreeMap::new();
            for (i, &b) in bytes.iter().enumerate() {
                mem.insert(BUF_BASE + i as u64, b);
            }
            let ssa_got = eval_store_world_ssa(
                prog,
                [BUF_BASE, bytes.len() as u64, len_arg as u64, 0],
                &mut mem,
            )
            .expect("SSA validate_drop_filename") as i64;
            assert_eq!(ssa_got, expected, "SSA filename mismatch ({label})");

            let mut st = A64EvalState::aapcs64_entry(
                &[BUF_BASE, bytes.len() as u64, len_arg as u64],
                SP_INIT,
                RET_ADDR,
            );
            st.write_bytes(BUF_BASE, &bytes);
            let out = eval_a64_insts(&a64.insts, st, 100_000).expect("A64 validate_drop_filename");
            assert!(out.halted);
            assert_eq!(out.sp, SP_INIT);
            assert_eq!(
                out.regs[0] as i64, expected,
                "A64 filename mismatch ({label})"
            );
        }
    }
}

#[test]
fn test_onix_mesh_live_x86_64_prot_none_silicon_parity() {
    let tmp_dir = make_temp_dir("x86-prot-none-parity");

    // 1. Mechanically lower & compile all 3 functions to native x86-64.
    let mut manifest = String::new();
    let mut fn_indices: BTreeMap<&'static str, u32> = BTreeMap::new();

    for (idx, &fn_name) in ONIX_MESH_FNS.iter().enumerate() {
        let lowered = convert_single_function_in_source(ONIX_MESH_NOSTD_SOURCE, fn_name)
            .unwrap_or_else(|e| panic!("lower {fn_name}: {e}"));
        let x86 = compile_nssa_to_x86(&lowered.nssa_source)
            .unwrap_or_else(|e| panic!("x86 compile {fn_name}: {e}"));
        let bin_path = tmp_dir.join(format!("{fn_name}.x86_64.bin"));
        fs::write(&bin_path, &x86.text_bytes).expect("write x86 bin");
        manifest.push_str(&format!(
            "{fn_name} {} {}\n",
            x86.static_stack_bound_bytes,
            bin_path.display()
        ));
        fn_indices.insert(fn_name, idx as u32);
    }

    let manifest_path = tmp_dir.join("manifest.txt");
    fs::write(&manifest_path, &manifest).expect("write manifest");

    // 2. Serialize all differential vectors for live x86-64 silicon execution.
    let mut vecs: Vec<u8> = Vec::with_capacity(64 * 1024);
    let mut total_vectors: usize = 0;

    // (a) All 36 (DropState, DropState) pairs + out-of-range states
    {
        let idx = fn_indices["onix_mesh_drop_transition"];
        for from in 0i64..6 {
            for to in 0i64..6 {
                let exp = ref_drop_transition(from, to);
                push_scalar_vec(&mut vecs, idx, from as u64, to as u64, 0, 0, exp);
                total_vectors += 1;
            }
        }
        for &oob in &[i64::MIN, -100, -1, 6, 7, 255, i64::MAX] {
            for &other in &[0i64, 1, 2, 3, 4, 5, oob] {
                push_scalar_vec(&mut vecs, idx, oob as u64, other as u64, 0, 0, 0);
                total_vectors += 1;
                push_scalar_vec(&mut vecs, idx, other as u64, oob as u64, 0, 0, 0);
                total_vectors += 1;
            }
        }
    }

    // (b) Exhaustive UCAN lease non-escalation vectors
    {
        let idx = fn_indices["onix_mesh_lease_approve_ttl"];
        for (req, app, max_ttl, _) in build_lease_vectors() {
            let exp = ref_lease_approve_ttl(req, app, max_ttl);
            push_scalar_vec(
                &mut vecs,
                idx,
                req as u64,
                app as u64,
                max_ttl as u64,
                0,
                exp,
            );
            total_vectors += 1;
        }
    }

    // (c) Exhaustive `validate_drop_filename` vectors + all 256 single-byte filenames!
    {
        let idx = fn_indices["onix_mesh_validate_drop_filename"];
        for (bytes, len_arg, _) in build_filename_vectors() {
            let exp = ref_validate_drop_filename_code(&bytes, len_arg);
            push_slice_with_len_vec(&mut vecs, idx, &bytes, len_arg, exp);
            total_vectors += 1;
        }
        // Exhaustively test every single possible byte value `0x00..=0xFF` as a 1-byte filename
        // right-aligned against the upper `PROT_NONE` guard page!
        for b in 0u8..=255u8 {
            let slice = [b];
            let exp = ref_validate_drop_filename_code(&slice, 1);
            assert_eq!(exp == 0, ref_onix_mesh_core_filename_ok(&slice));
            push_slice_with_len_vec(&mut vecs, idx, &slice, 1, exp);
            total_vectors += 1;
        }
    }

    let vec_path = tmp_dir.join("vectors.bin");
    fs::write(&vec_path, &vecs).expect("write vectors.bin");

    // 3. Compile and run the live PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack runner!
    let asm_path = tmp_dir.join("trampoline.S");
    let c_path = tmp_dir.join("harness.c");
    let exe_path = tmp_dir.join("onix_mesh_runner");
    fs::write(&asm_path, TRAMPOLINE_ASM).expect("write trampoline.S");
    fs::write(&c_path, HARNESS_C).expect("write harness.c");

    let clang = find_clang_bin();
    let build = Command::new(&clang)
        .args(["-O2", "-std=c11", "-Wall", "-Wextra", "-o"])
        .arg(&exe_path)
        .arg(&c_path)
        .arg(&asm_path)
        .output()
        .expect("compile PROT_NONE harness");
    assert!(
        build.status.success(),
        "failed to compile harness with `{clang}`:\nstderr: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(&manifest_path)
        .arg(&vec_path)
        .output()
        .expect("run PROT_NONE harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "PROT_NONE silicon parity harness FAILED (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run.status
    );
    let expected_banner = format!(
        "ONIX_MESH_PROT_NONE_PASS fns=3 total_calls={total_vectors} mismatches=0 clobbers=0 sigsegv=0"
    );
    assert!(
        stdout.contains(&expected_banner),
        "missing expected pass banner `{expected_banner}` in:\n{stdout}"
    );
    eprintln!("{stdout}");

    let _ = fs::remove_dir_all(&tmp_dir);
}
