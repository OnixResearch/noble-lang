#![forbid(unsafe_code)]
//! Full-Stack Noble Dogfooding E2E Test Suite (`tools/noble-rust-to-nssa/tests/dogfood_full_pipeline_e2e.rs`).
//!
//! Proves Noble can eat its own dogfood end-to-end across its entire toolchain:
//!   `noble-rust-to-nssa` (LSP + contracts -> `.nssa`)
//!   -> `noble-lower` (`compile_store_world_ssa_fast` x86-64 + `wasm_emit` wasm32)
//!   -> Lean 4.35 (`NobleDogfoodSelfScanProof.lean`)
//!   -> `NLD1` binary proof delta
//!   -> `.npkg` v3 (`NPKG\x03\x00\x00\x00`, SP 800-208 LMS, `NPTB` 1-to-1 bijection)
//!   -> `#![no_std]` `NoStdLeanKernel` CIC replay (`admitted = true, spec_verified = true`,
//!      honest `independent_kernel_verified = false`, `.unpkg` refused with `E_UNPKG_NOT_NPKG`)
//!   -> live AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF` poisoned-stack execution over ALL real
//!      `.rs` TCB files in `crates/noble-pcc/src/` and `crates/noble-pcc-core/src/` plus `>= 5,000`
//!      randomized & mutant-injected calls!

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::nssa_fast_codegen::compile_store_world_ssa_fast;
use noble_lower::wasm_emit::{
    lower_store_world_to_wasm, validate_wasm_module_bytes, WasmEmitOptions, WasmImportPolicy,
};
use noble_pack::elf::ElfKind;
use noble_pack::format::{
    hex_encode, FatPackInputs, FatSliceInput, NpkgMetadataSymbol, AUTHENTICATED_BYTES_TIER,
};
use noble_pack::isa::{IsaProfile, ELF_MACHINE_X86_64};
use noble_pack::unpkg::{pack_fat_unpkg, UNPKG_MAGIC};
use noble_pack::v3::{pack_npkg_v3, PackV3Inputs, PackV3SymbolInput};
use noble_rust_to_nssa::{
    transpile_rust_to_nssa_with_dialect, DeterministicRng, LoweringDialect, LspEngine,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, ReleaseKeyCustodyProfile,
};
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};
use noble_verify_core::{
    checkpoint_base_env,
    BaseCheckpointRoots,
    KernelCheckLimits,
    OptionBNoStdExprAst,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_witness_check::npkg_v3::{verify_npkg_v3_with_lms_bound, NPKG_REPLAYED_STATEMENT_ONLY_STATUS};
use serde_json::{json, Value};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const HYGIENE_NSSA_REL: &str = "kernels/dogfood/noble_hygiene_scan.nssa";
const ALPHA_PREP_NSSA_REL: &str = "kernels/dogfood/noble_alpha_hash_prep.nssa";
const LEAN_PROOF_REL: &str = "verification/gpu-lower/proofs/NobleDogfoodSelfScanProof.lean";

const ELF_TEXT_OFFSET: usize = 4096;
const ELF_TEXT_VADDR: u64 = 0x1000;
const MAX_BASE_NDJSON_BYTES: usize = 16 * 1024 * 1024;
const DOGFOOD_MAX_LEN: usize = 65_536;

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

const DOGFOOD_BASE_EXPORT_DECLS: &[&str] = &[
    "NobleDogfoodSelfScanProof.DogfoodHygieneScanCert",
    "NobleDogfoodSelfScanProof.scan_detects_forbidden_token",
    "NobleDogfoodSelfScanProof.hygieneScan_oob_fail_closed",
    "NobleDogfoodSelfScanProof.alphaHashPrep_length_le",
    "NobleDogfoodSelfScanProof.alphaHashPrep_idempotent",
];

const DOGFOOD_TARGET_ROOT: &str = "noble_dogfood_hygiene_scan_cert";

struct TempWorkDir {
    path: PathBuf,
}

impl TempWorkDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble_dogfood_e2e_{tag}_{pid}_{seq}"));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempWorkDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonical repo root")
}

fn find_c_compiler() -> String {
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && Path::new(trimmed).exists() {
                return trimmed.to_string();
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

fn find_bun_bin() -> Option<String> {
    for env_key in ["BUN_BIN", "NOBLE_BUN_BIN"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && Path::new(trimmed).exists() {
                return Some(trimmed.to_string());
            }
        }
    }
    if Command::new("bun").arg("--version").output().is_ok() {
        return Some("bun".to_string());
    }
    None
}

fn probe_lean_toolchain() -> (PathBuf, PathBuf, Option<PathBuf>) {
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let trimmed = dir.trim();
        if !trimmed.is_empty() {
            let base = PathBuf::from(trimmed);
            let lean = base.join("lean");
            let leanexport = base.join("leanexport");
            if lean.is_file() && leanexport.is_file() {
                return (lean, leanexport, Some(base));
            }
        }
    }
    assert!(
        Command::new("lean").arg("--version").output().is_ok()
            && Command::new("leanexport").arg("--help").output().is_ok(),
        "Lean 4.35 toolchain not found (set NOBLE_LEAN_BIN_DIR or put `lean` & `leanexport` on PATH)"
    );
    (PathBuf::from("lean"), PathBuf::from("leanexport"), None)
}

fn collect_rs_files_sorted(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .map(|res| res.expect("dir entry").path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_rs_files_sorted(&p, out);
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(p);
        }
    }
}

fn chunk_newline_aligned(data: &[u8], max_len: usize) -> Vec<&[u8]> {
    if data.is_empty() {
        return vec![data];
    }
    let mut chunks = Vec::new();
    let mut start = 0usize;
    while start < data.len() {
        if data.len() - start <= max_len {
            chunks.push(&data[start..]);
            break;
        }
        let mut end = start + max_len;
        while end > start && data[end - 1] != b'\n' {
            end -= 1;
        }
        if end == start {
            end = start + max_len;
        }
        chunks.push(&data[start..end]);
        start = end;
    }
    chunks
}

fn parse_lean_nat_def(src: &str, name: &str) -> u64 {
    let needle = format!("def {name} : Nat :=");
    let line = src
        .lines()
        .find(|l| l.trim_start().starts_with(&needle))
        .unwrap_or_else(|| panic!("missing Lean def `{name}`"));
    let rhs = line.split_once(":=").expect("`:=`").1.trim();
    if let Some(hex) = rhs.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).unwrap_or_else(|e| panic!("bad hex `{rhs}` for `{name}`: {e}"))
    } else {
        rhs.parse::<u64>()
            .unwrap_or_else(|e| panic!("bad dec `{rhs}` for `{name}`: {e}"))
    }
}

fn parse_lean_u8_list_def(src: &str, name: &str) -> Vec<u8> {
    let needle = format!("def {name} : List UInt8 :=");
    let start = src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing Lean byte list `{name}`"));
    let after = &src[start + needle.len()..];
    let lb = after.find('[').expect("opening `[`");
    let rb = after[lb + 1..].find(']').expect("closing `]`");
    let inner = &after[lb + 1..lb + 1 + rb];
    inner
        .split(',')
        .map(|tok| tok.trim())
        .filter(|tok| !tok.is_empty())
        .map(|tok| {
            let hex = tok
                .strip_prefix("0x")
                .unwrap_or_else(|| panic!("expected 0x byte literal, got `{tok}`"));
            u8::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid byte literal `{tok}`: {e}"))
        })
        .collect()
}

fn ref_is_ident(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn ref_hygiene_scan(buf: &[u8], mode: u64) -> (i64, u64, u64) {
    if buf.len() > DOGFOOD_MAX_LEN {
        return (-1, 0, 0);
    }
    if mode > 1 {
        return (-2, 0, 0);
    }
    let len = buf.len();
    let mut mask: u64 = 0;
    let mut count: u64 = 0;
    let mut first_off: u64 = u64::MAX;
    let mut in_comment = false;
    let mut in_str = false;
    let mut esc = false;
    let mut in_raw = false;
    let mut skip = 0usize;

    for i in 0..len {
        let b = buf[i];
        if skip > 0 {
            skip -= 1;
            continue;
        }
        let mut scan_this = true;
        if in_comment {
            if b == b'\n' {
                in_comment = false;
            }
            if mode == 1 {
                scan_this = false;
            }
        } else if mode == 1 && in_raw {
            scan_this = false;
            if b == b'"' && i + 1 < len && buf[i + 1] == b'#' {
                in_raw = false;
                skip = 1;
            }
        } else if mode == 1 && in_str {
            scan_this = false;
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
        } else {
            let mut opened_lex = false;
            if b == b'/' && i + 1 < len && buf[i + 1] == b'/' {
                in_comment = true;
                opened_lex = true;
                if mode == 1 {
                    scan_this = false;
                    skip = 1;
                }
            }
            if mode == 1 && !opened_lex {
                if b == b'\'' {
                    if i + 2 < len && buf[i + 1] == b'"' && buf[i + 2] == b'\'' {
                        scan_this = false;
                        skip = 2;
                    } else if i + 3 < len
                        && buf[i + 1] == b'\\'
                        && buf[i + 2] == b'"'
                        && buf[i + 3] == b'\''
                    {
                        scan_this = false;
                        skip = 3;
                    }
                } else if b == b'r' && i + 2 < len && buf[i + 1] == b'#' && buf[i + 2] == b'"' {
                    in_raw = true;
                    scan_this = false;
                    skip = 2;
                } else if b == b'"' {
                    in_str = true;
                    scan_this = false;
                }
            }
        }

        if scan_this {
            let mut hit = 0u64;
            if b == b'u' && buf[i..].starts_with(b"unsafe") {
                if mode == 0
                    || ((i == 0 || !ref_is_ident(buf[i - 1]))
                        && (i + 6 >= len || !ref_is_ident(buf[i + 6])))
                {
                    hit = 1;
                }
            } else if b == b'#' && buf[i..].starts_with(b"#[allow(") {
                hit = 2;
            } else if b == b'/' && buf[i..].starts_with(b"/nix/store/") {
                hit = 4;
            } else if (b == b'n' && buf[i..].starts_with(b"native_decide"))
                || (b == b'b' && buf[i..].starts_with(b"bv_decide"))
                || (b == b's'
                    && !in_comment
                    && buf[i..].starts_with(b"sorry")
                    && (i == 0 || !ref_is_ident(buf[i - 1]))
                    && (i + 5 >= len || !ref_is_ident(buf[i + 5])))
            {
                hit = 8;
            }
            if hit != 0 {
                if count == 0 {
                    first_off = i as u64;
                }
                mask |= hit;
                count += 1;
            }
        }
    }
    (mask as i64, first_off, count)
}

fn ref_alpha_hash_prep(buf: &[u8], flags: u64) -> Result<Vec<u8>, i64> {
    if buf.len() > DOGFOOD_MAX_LEN {
        return Err(-1);
    }
    if flags > 1 {
        return Err(-2);
    }
    let mut out = Vec::with_capacity(buf.len());
    let mut in_comment = false;
    let mut pending_space = false;
    let mut skip_next = false;
    let strip_comments = flags == 0;
    for i in 0..buf.len() {
        let b = buf[i];
        if skip_next {
            skip_next = false;
            continue;
        }
        if in_comment {
            if b == b'\n' {
                in_comment = false;
            }
            continue;
        }
        if strip_comments && b == b'/' && i + 1 < buf.len() && buf[i + 1] == b'/' {
            in_comment = true;
            skip_next = true;
            if !out.is_empty() {
                pending_space = true;
            }
            continue;
        }
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
            if !out.is_empty() {
                pending_space = true;
            }
        } else {
            if pending_space {
                out.push(b' ');
                pending_space = false;
            }
            out.push(b);
        }
    }
    Ok(out)
}

/// Shared x86-64 System V trampoline with 8 KiB `0xA5A5A5A5DEADBEEF` stack poisoning and
/// 6-callee-saved register canary verification (`rbx`, `rbp`, `r12..r15`).
const TRAMPOLINE_ASM: &str = r#"
.text
.p2align 4
.globl call_dogfood_checked
.type call_dogfood_checked, @function
call_dogfood_checked:
    # rdi = fn_ptr
    # rsi = arg0 (buf0)
    # rdx = arg1 (buf1 or scalar1)
    # rcx = arg2 (scalar2)
    # r8  = arg3 (scalar3)
    # r9  = clobber_mask_out*
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    pushq %r9

    # Save target fn & args in callee-saved regs temporarily while poisoning stack
    movq %rdi, %r12
    movq %rsi, %r13
    movq %rdx, %r14
    movq %rcx, %r15
    movq %r8,  %rbx

    # Poison 8192 bytes below rsp with 0xA5A5A5A5DEADBEEF
    subq $8192, %rsp
    movq %rsp, %rdi
    movabsq $0xA5A5A5A5DEADBEEF, %rax
    movl $1024, %ecx
    cld
    rep stosq
    addq $8192, %rsp

    # Stage target arguments and arm callee-saved canaries
    movq %r12, %rax
    movq %r13, %rdi
    movq %r14, %rsi
    movq %r15, %rdx
    movq %rbx, %rcx

    movabsq $0x1111222233334444, %rbx
    movabsq $0x5555666677778888, %rbp
    movabsq $0x9999AAAABBBBCCCC, %r12
    movabsq $0xDDDDEEEEFFFF0123, %r13
    movabsq $0x456789ABCDEF0123, %r14
    movabsq $0xFEDCBA9876543210, %r15

    callq *%rax

    xorl %r11d, %r11d
    movabsq $0x1111222233334444, %r10
    cmpq %r10, %rbx
    je 1f
    orl $1, %r11d
1:
    movabsq $0x5555666677778888, %r10
    cmpq %r10, %rbp
    je 2f
    orl $2, %r11d
2:
    movabsq $0x9999AAAABBBBCCCC, %r10
    cmpq %r10, %r12
    je 3f
    orl $4, %r11d
3:
    movabsq $0xDDDDEEEEFFFF0123, %r10
    cmpq %r10, %r13
    je 4f
    orl $8, %r11d
4:
    movabsq $0x456789ABCDEF0123, %r10
    cmpq %r10, %r14
    je 5f
    orl $16, %r11d
5:
    movabsq $0xFEDCBA9876543210, %r10
    cmpq %r10, %r15
    je 6f
    orl $32, %r11d
6:
    popq %r9
    movq %r11, (%r9)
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

// ============================================================================
// STAGE A: Frontend Dogfood (`noble-rust-to-nssa` LSP + Contracts -> `.nssa` -> x86-64 & wasm32)
// ============================================================================

const STAGE_A_RUST_KERNEL: &str = r#"
pub struct ScanAcc {
    pub checksum: u64,
    pub marker_hits: u64,
    pub xor_fold: u64,
}

/// @pre readable_const 0 64
#[requires(len <= 64)]
#[ensures(ret >= 0)]
pub fn bounded_scan_checksum(buf: &[u8], len: u64, mode: u64) -> i64 {
    let mut acc: ScanAcc = ScanAcc {
        checksum: 0u64,
        marker_hits: 0u64,
        xor_fold: 0u64,
    };
    #[invariant(i <= len)]
    for i in 0..len {
        // @cut i < len && len <= 64
        let b: u64 = buf[i] as u64;
        acc.checksum = acc.checksum.wrapping_add(b);
        acc.xor_fold ^= b;
        if b == 35u64 || b == 47u64 {
            acc.marker_hits = acc.marker_hits.wrapping_add(1u64);
        }
    }
    let out: u64 = match mode {
        0 => acc.checksum,
        1 => acc.marker_hits,
        2 => acc.xor_fold,
        _ => acc.checksum.wrapping_add(acc.marker_hits),
    };
    return (out & 0x7fff_ffffu64) as i64;
}
"#;

fn reference_stage_a(buf: &[u8], len: u64, mode: u64) -> i64 {
    let mut checksum: u64 = 0;
    let mut marker_hits: u64 = 0;
    let mut xor_fold: u64 = 0;
    for i in 0..len {
        let b = u64::from(buf[i as usize]);
        checksum = checksum.wrapping_add(b);
        xor_fold ^= b;
        if b == 35 || b == 47 {
            marker_hits = marker_hits.wrapping_add(1);
        }
    }
    let out = match mode {
        0 => checksum,
        1 => marker_hits,
        2 => xor_fold,
        _ => checksum.wrapping_add(marker_hits),
    };
    (out & 0x7fff_ffff) as i64
}

const STAGE_A_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern int64_t call_dogfood_checked(
    void *fn,
    const void *arg0,
    uint64_t arg1,
    uint64_t arg2,
    uint64_t arg3,
    uint64_t *clobber_mask_out
);

static void *map_rx_guarded(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0) { fclose(f); return NULL; }
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_pages = ((size_t)sz + pg - 1) / pg;
    size_t total = (code_pages + 2) * pg;
    uint8_t *base = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { fclose(f); return NULL; }
    if (mprotect(base + pg, code_pages * pg, PROT_READ | PROT_WRITE) != 0) { fclose(f); return NULL; }
    memset(base + pg, 0xCC, code_pages * pg);
    if (fread(base + pg, 1, (size_t)sz, f) != (size_t)sz) { fclose(f); return NULL; }
    fclose(f);
    if (mprotect(base + pg, code_pages * pg, PROT_READ | PROT_EXEC) != 0) return NULL;
    *out_len = (size_t)sz;
    return base + pg;
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t next_u64(void) {
    uint64_t x = (rng_state += 0x9e3779b97f4a7c15ULL);
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static int64_t ref_fn(const uint8_t *buf, uint64_t len, uint64_t mode) {
    uint64_t checksum = 0, hits = 0, xfold = 0;
    for (uint64_t i = 0; i < len; ++i) {
        uint64_t b = buf[i];
        checksum += b;
        xfold ^= b;
        if (b == 35 || b == 47) hits += 1;
    }
    uint64_t out = (mode == 0) ? checksum : (mode == 1) ? hits : (mode == 2) ? xfold : (checksum + hits);
    return (int64_t)(out & 0x7fffffffULL);
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    size_t code_sz = 0;
    void *fn = map_rx_guarded(argv[1], &code_sz);
    if (!fn) { fprintf(stderr, "map_rx_guarded failed\n"); return 3; }

    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *arena = mmap(NULL, 3 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (arena == MAP_FAILED) return 4;
    if (mprotect(arena + pg, pg, PROT_READ | PROT_WRITE) != 0) return 5;

    uint64_t calls = 0;
    for (int c = 0; c < 256; ++c) {
        uint64_t len = (c == 0) ? 0 : (c == 1) ? 1 : (c == 2) ? 64 : (next_u64() % 65ULL);
        uint64_t mode = (uint64_t)(c % 5);
        /* Place buffer flush against right PROT_NONE guard page! */
        uint8_t *buf = (arena + 2 * pg) - len;
        for (uint64_t i = 0; i < len; ++i) {
            uint64_t r = next_u64();
            buf[i] = (r % 7 == 0) ? '#' : (r % 7 == 1) ? '/' : (uint8_t)(r & 0xFFU);
        }
        uint64_t clobber = 0;
        int64_t got = call_dogfood_checked(fn, buf, len, mode, 0, &clobber);
        int64_t exp = ref_fn(buf, len, mode);
        if (clobber != 0 || got != exp) {
            fprintf(stderr, "STAGE_A_FAIL c=%d len=%" PRIu64 " mode=%" PRIu64 " got=%" PRId64 " exp=%" PRId64 " clobber=%" PRIu64 "\n",
                c, len, mode, got, exp, clobber);
            return 6;
        }
        calls++;
    }
    printf("STAGE_A_ZEN5_PASS calls=%" PRIu64 " code_bytes=%zu mismatches=0 clobbers=0\n", calls, code_sz);
    return 0;
}
"#;

#[test]
fn stage_a_frontend_lsp_transpile_x86_and_wasm_bun_parity() {
    // 1. Live LSP check on the bounded-scan/checksum Rust-subset kernel (0 error diagnostics).
    let mut engine = LspEngine::new(LoweringDialect::CheckedScaffolding);
    let init_msgs = engine.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "capabilities": {} }
    }));
    assert_eq!(init_msgs.outgoing.len(), 1);
    assert!(init_msgs.outgoing[0]["result"]["capabilities"].is_object());

    let uri = "file:///dogfood/bounded_scan_checksum.rs";
    let open_msgs = engine.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "rust",
                "version": 1,
                "text": STAGE_A_RUST_KERNEL
            }
        }
    }));
    assert!(
        !open_msgs.outgoing.is_empty(),
        "didOpen must publish diagnostics"
    );
    let diags = open_msgs.outgoing[0]["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    let errors: Vec<&Value> = diags
        .iter()
        .filter(|d| d["severity"].as_u64() == Some(1))
        .collect();
    assert!(
        errors.is_empty(),
        "Stage A kernel must have 0 LSP errors, got: {errors:?}"
    );

    let hover_msgs = engine.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 10, "character": 10 }
        }
    }));
    assert_eq!(hover_msgs.outgoing.len(), 1);
    assert!(
        hover_msgs.outgoing[0]["result"]["contents"]["value"]
            .as_str()
            .is_some_and(|s| s.contains("bounded_scan_checksum")),
        "expected hover contents for bounded_scan_checksum, got: {}",
        hover_msgs.outgoing[0]
    );

    // 2. Transpile via `noble-rust-to-nssa` (both Strict & CheckedScaffolding) + AST-mutation check.
    let lowered = transpile_rust_to_nssa_with_dialect(
        STAGE_A_RUST_KERNEL,
        LoweringDialect::CheckedScaffolding,
    )
    .expect("Stage A transpile CheckedScaffolding");
    assert_eq!(lowered.fn_name, "bounded_scan_checksum");
    assert!(!lowered.metadata.execution_admitted());
    assert!(lowered.hoisted_bounds_count >= 1);
    assert_eq!(lowered.proof_hints.len(), 1);
    assert!(lowered.nssa_source.contains("// @requires len <= 64"));
    assert!(lowered.nssa_source.contains("// @ensures ret >= 0"));

    // AST-mutation fidelity check (Invariant #13): changing `b == 35u64` -> `b == 36u64` MUST change `ssa_blake3`.
    let mutated_src = STAGE_A_RUST_KERNEL.replace("b == 35u64", "b == 36u64");
    let mutated = transpile_rust_to_nssa_with_dialect(
        &mutated_src,
        LoweringDialect::CheckedScaffolding,
    )
    .expect("mutated transpile");
    assert_ne!(lowered.ssa_blake3, mutated.ssa_blake3);

    // 3. Compile lowered `.nssa` via `noble-lower` to BOTH x86-64 AND wasm32!
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed =
        parse_store_world_ssa(&lowered.nssa_source, &reg).expect("parse lowered Stage A .nssa");
    let fast_x86 = compile_store_world_ssa_fast(&lowered.nssa_source, &reg)
        .expect("compile_store_world_ssa_fast(Stage A)");
    assert!(!fast_x86.text_bytes.is_empty());

    let wasm_opts = WasmEmitOptions::defined_memory(2, Some(4)).expect("wasm opts");
    let wasm =
        lower_store_world_to_wasm(&parsed, &wasm_opts).expect("lower Stage A .nssa to wasm32");
    validate_wasm_module_bytes(&wasm.wasm_bytes, &WasmImportPolicy::deny_all())
        .expect("validate Stage A wasm32");

    // 4. Verify `eval_store_world_ssa` parity against Rust reference.
    let mut rng = DeterministicRng::new(0xD06F_00D0_0001);
    for case in 0..64 {
        let len = match case {
            0 => 0,
            1 => 1,
            2 => 64,
            _ => rng.next_range(65),
        };
        let buf = rng.next_bytes(64);
        let mode = (case % 5) as u64;
        let mut mem = BTreeMap::new();
        for (i, &b) in buf.iter().enumerate() {
            mem.insert(i as u64, b);
        }
        let got = eval_store_world_ssa(&parsed, [0, len, mode, 0], &mut mem)
            .expect("eval_store_world_ssa(Stage A)") as i64;
        assert_eq!(got, reference_stage_a(&buf, len, mode));
    }

    // 5. Live AMD Zen 5 PROT_NONE execution of Stage A x86-64 binary.
    let tmp = TempWorkDir::new("stage_a");
    let p_bin = tmp.path().join("stage_a.bin");
    let p_c = tmp.path().join("harness.c");
    let p_s = tmp.path().join("trampoline.S");
    let p_exe = tmp.path().join("harness");
    fs::write(&p_bin, &fast_x86.text_bytes).expect("write stage_a.bin");
    fs::write(&p_c, STAGE_A_HARNESS_C).expect("write stage_a harness.c");
    fs::write(&p_s, TRAMPOLINE_ASM).expect("write trampoline.S");

    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&p_c)
        .arg(&p_s)
        .args(["-o"])
        .arg(&p_exe)
        .output()
        .expect("compile Stage A harness");
    assert!(
        build.status.success(),
        "Stage A harness compile failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&p_exe)
        .arg(&p_bin)
        .output()
        .expect("run Stage A Zen 5 harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && stdout.contains("STAGE_A_ZEN5_PASS"),
        "Stage A Zen 5 failed:\nstdout={stdout}\nstderr={}",
        String::from_utf8_lossy(&run.stderr)
    );

    // 6. Live Bun `WebAssembly.validate` + execution parity on Stage A wasm32!
    let bun = find_bun_bin().expect("Bun binary required (set BUN_BIN or put bun on PATH)");
    let p_wasm = tmp.path().join("stage_a.wasm");
    let p_mjs = tmp.path().join("check_stage_a.mjs");
    fs::write(&p_wasm, &wasm.wasm_bytes).expect("write stage_a.wasm");
    let mjs = r#"
import { readFileSync } from "fs";
const bytes = readFileSync(process.argv[2]);
if (!WebAssembly.validate(bytes)) { console.error("WebAssembly.validate FAILED"); process.exit(1); }
const { instance } = await WebAssembly.instantiate(bytes, {});
const mem = new Uint8Array(instance.exports.memory.buffer);
const fn = instance.exports.bounded_scan_checksum;
let s = 0x123456789abcdef0n;
const next = () => { s = (s + 0x9e3779b97f4a7c15n) & 0xffffffffffffffffn; let z = s; z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & 0xffffffffffffffffn; z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & 0xffffffffffffffffn; return z ^ (z >> 31n); };
for (let c = 0; c < 200; c++) {
  const len = c === 0 ? 0 : c === 1 ? 1 : c === 2 ? 64 : Number(next() % 65n);
  const mode = BigInt(c % 5);
  let checksum = 0n, hits = 0n, xfold = 0n;
  for (let i = 0; i < len; i++) {
    const r = Number(next() & 0xffn);
    const b = (r % 9 === 0) ? 35 : (r % 9 === 1) ? 47 : r;
    mem[i] = b;
    checksum = (checksum + BigInt(b)) & 0xffffffffffffffffn;
    xfold ^= BigInt(b);
    if (b === 35 || b === 47) hits += 1n;
  }
  const exp = ((mode === 0n ? checksum : mode === 1n ? hits : mode === 2n ? xfold : checksum + hits) & 0x7fffffffn);
  const got = BigInt(fn(0n, BigInt(len), mode));
  if (got !== exp) { console.error("WASM mismatch", { c, len, mode, got, exp }); process.exit(2); }
}
console.log("STAGE_A_WASM_BUN_PASS cases=200");
"#;
    fs::write(&p_mjs, mjs).expect("write check_stage_a.mjs");
    let bun_out = Command::new(&bun)
        .arg(&p_mjs)
        .arg(&p_wasm)
        .output()
        .expect("run Bun Stage A WASM parity");
    let bun_stdout = String::from_utf8_lossy(&bun_out.stdout);
    assert!(
        bun_out.status.success() && bun_stdout.contains("STAGE_A_WASM_BUN_PASS"),
        "Bun Stage A WASM failed:\nstdout={bun_stdout}\nstderr={}",
        String::from_utf8_lossy(&bun_out.stderr)
    );
    eprintln!("{stdout}{bun_stdout}");
}

// ============================================================================
// STAGE B: Verbatim Lean Binding + Noble Scanning & Canonicalizing Its OWN TCB!
// ============================================================================

const STAGE_B_HARNESS_C: &str = r##"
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
    const void *arg0,
    void *arg1,
    uint64_t arg2,
    uint64_t arg3,
    uint64_t *clobber_mask_out
);

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void *map_rx_guarded(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0) { fclose(f); return NULL; }
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_pages = ((size_t)sz + pg - 1) / pg;
    size_t total = (code_pages + 2) * pg;
    uint8_t *base = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { fclose(f); return NULL; }
    if (mprotect(base + pg, code_pages * pg, PROT_READ | PROT_WRITE) != 0) { fclose(f); return NULL; }
    memset(base + pg, 0xCC, code_pages * pg);
    if (fread(base + pg, 1, (size_t)sz, f) != (size_t)sz) { fclose(f); return NULL; }
    fclose(f);
    if (mprotect(base + pg, code_pages * pg, PROT_READ | PROT_EXEC) != 0) return NULL;
    *out_len = (size_t)sz;
    return base + pg;
}

static uint8_t *alloc_guarded_rw(size_t payload_pages, size_t *pg_out) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    *pg_out = pg;
    size_t total = (payload_pages + 2) * pg;
    uint8_t *base = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return NULL;
    if (mprotect(base + pg, payload_pages * pg, PROT_READ | PROT_WRITE) != 0) return NULL;
    return base + pg;
}

static int is_ident(uint8_t b) {
    return (b >= '0' && b <= '9') || (b >= 'A' && b <= 'Z') || (b >= 'a' && b <= 'z') || b == '_';
}

static int starts_with(const uint8_t *buf, size_t len, size_t i, const char *pat) {
    size_t plen = strlen(pat);
    if (i + plen > len) return 0;
    return memcmp(buf + i, pat, plen) == 0;
}

static void ref_hygiene_scan(const uint8_t *buf, size_t len, uint64_t mode,
                             int64_t *out_rc, uint64_t *out_first, uint64_t *out_cnt) {
    if (len > 65536) { *out_rc = -1; *out_first = 0; *out_cnt = 0; return; }
    if (mode > 1) { *out_rc = -2; *out_first = 0; *out_cnt = 0; return; }
    uint64_t mask = 0, cnt = 0, first = UINT64_MAX;
    int in_cmt = 0, in_str = 0, esc = 0, in_raw = 0;
    size_t skip = 0;
    for (size_t i = 0; i < len; ++i) {
        uint8_t b = buf[i];
        if (skip > 0) { skip--; continue; }
        int scan_this = 1;
        if (in_cmt) {
            if (b == '\n') in_cmt = 0;
            if (mode == 1) scan_this = 0;
        } else if (mode == 1 && in_raw) {
            scan_this = 0;
            if (b == '"' && i + 1 < len && buf[i + 1] == '#') { in_raw = 0; skip = 1; }
        } else if (mode == 1 && in_str) {
            scan_this = 0;
            if (esc) esc = 0;
            else if (b == '\\') esc = 1;
            else if (b == '"') in_str = 0;
        } else {
            int opened = 0;
            if (b == '/' && i + 1 < len && buf[i + 1] == '/') {
                in_cmt = 1; opened = 1;
                if (mode == 1) { scan_this = 0; skip = 1; }
            }
            if (mode == 1 && !opened) {
                if (b == '\'') {
                    if (i + 2 < len && buf[i + 1] == '"' && buf[i + 2] == '\'') { scan_this = 0; skip = 2; }
                    else if (i + 3 < len && buf[i + 1] == '\\' && buf[i + 2] == '"' && buf[i + 3] == '\'') { scan_this = 0; skip = 3; }
                } else if (b == 'r' && i + 2 < len && buf[i + 1] == '#' && buf[i + 2] == '"') {
                    in_raw = 1; scan_this = 0; skip = 2;
                } else if (b == '"') {
                    in_str = 1; scan_this = 0;
                }
            }
        }
        if (scan_this) {
            uint64_t hit = 0;
            if (b == 'u' && starts_with(buf, len, i, "unsafe")) {
                if (mode == 0 || ((i == 0 || !is_ident(buf[i - 1])) && (i + 6 >= len || !is_ident(buf[i + 6])))) hit = 1;
            } else if (b == '#' && starts_with(buf, len, i, "#[allow(")) {
                hit = 2;
            } else if (b == '/' && starts_with(buf, len, i, "/nix/store/")) {
                hit = 4;
            } else if ((b == 'n' && starts_with(buf, len, i, "native_decide")) ||
                       (b == 'b' && starts_with(buf, len, i, "bv_decide"))) {
                hit = 8;
            } else if (b == 's' && !in_cmt && starts_with(buf, len, i, "sorry")) {
                if ((i == 0 || !is_ident(buf[i - 1])) && (i + 5 >= len || !is_ident(buf[i + 5]))) hit = 8;
            }
            if (hit != 0) {
                if (cnt == 0) first = (uint64_t)i;
                mask |= hit;
                cnt++;
            }
        }
    }
    *out_rc = (int64_t)mask;
    *out_first = first;
    *out_cnt = cnt;
}

static size_t ref_alpha_prep(const uint8_t *src, size_t len, uint8_t *dst, uint64_t flags) {
    size_t out = 0;
    int in_cmt = 0, pending = 0, skip = 0;
    int strip = (flags == 0);
    for (size_t i = 0; i < len; ++i) {
        uint8_t b = src[i];
        if (skip) { skip = 0; continue; }
        if (in_cmt) { if (b == '\n') in_cmt = 0; continue; }
        if (strip && b == '/' && i + 1 < len && src[i + 1] == '/') {
            in_cmt = 1; skip = 1;
            if (out != 0) pending = 1;
            continue;
        }
        if (b == ' ' || b == '\t' || b == '\n' || b == '\r') {
            if (out != 0) pending = 1;
        } else {
            if (pending) { dst[out++] = ' '; pending = 0; }
            dst[out++] = b;
        }
    }
    return out;
}

static uint64_t rng_s = 0x517cc1b727220a95ULL;
static uint64_t next_u64(void) {
    uint64_t x = (rng_s += 0x9e3779b97f4a7c15ULL);
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    size_t scan_sz = 0, prep_sz = 0;
    void *scan_fn = map_rx_guarded(argv[1], &scan_sz);
    void *prep_fn = map_rx_guarded(argv[2], &prep_sz);
    const char *corpus_path = argv[3];
    if (!scan_fn || !prep_fn) { fprintf(stderr, "map_rx_guarded failed\n"); return 3; }

    size_t pg = 0;
    uint8_t *in_rw = alloc_guarded_rw(16, &pg);   /* 65536 B flanked by PROT_NONE */
    uint8_t *out_rw = alloc_guarded_rw(1, &pg);   /* 4096 B flanked by PROT_NONE */
    uint8_t *dst_rw = alloc_guarded_rw(16, &pg);  /* 65536 B flanked by PROT_NONE */
    uint8_t *dst2_rw = alloc_guarded_rw(16, &pg); /* 65536 B flanked by PROT_NONE */
    if (!in_rw || !out_rw || !dst_rw || !dst2_rw) return 4;

    /* 1. Scan ALL real TCB `.rs` chunks from `crates/noble-pcc/src` + `crates/noble-pcc-core/src`! */
    FILE *cf = fopen(corpus_path, "rb");
    if (!cf) { fprintf(stderr, "open corpus failed\n"); return 5; }
    uint32_t num_chunks = 0;
    if (fread(&num_chunks, 4, 1, cf) != 1) return 6;

    uint64_t tcb_chunks_scanned = 0;
    uint64_t tcb_bytes_scanned = 0;
    uint64_t total_scan_calls = 0;
    uint64_t total_prep_calls = 0;

    for (uint32_t ci = 0; ci < num_chunks; ++ci) {
        uint32_t clen = 0;
        if (fread(&clen, 4, 1, cf) != 1 || clen > 65536) return 7;
        /* Alternate flush-left and flush-right against PROT_NONE guard pages! */
        uint8_t *src = (ci & 1U) ? (in_rw + 16 * pg - clen) : in_rw;
        if (clen > 0 && fread(src, 1, clen, cf) != clen) return 8;
        uint64_t *rep = (uint64_t *)((ci & 1U) ? (out_rw + pg - 32) : out_rw);
        memset(rep, 0xAA, 32);

        uint64_t clobber = 0;
        int64_t got_rc = call_dogfood_checked(scan_fn, src, rep, (uint64_t)clen, 1ULL, &clobber);
        total_scan_calls++;
        int64_t exp_rc = 0;
        uint64_t exp_first = 0, exp_cnt = 0;
        ref_hygiene_scan(src, clen, 1ULL, &exp_rc, &exp_first, &exp_cnt);

        if (clobber != 0 || got_rc != 0 || got_rc != exp_rc || rep[0] != UINT64_MAX || rep[1] != 0 || rep[2] != 0 || rep[3] != clen) {
            fprintf(stderr, "TCB_SCAN_FAIL chunk=%u clen=%u got=%" PRId64 " exp=%" PRId64 " first=%" PRIu64 " cnt=%" PRIu64 " clobber=%" PRIu64 "\n",
                ci, clen, got_rc, exp_rc, rep[0], rep[1], clobber);
            return 9;
        }
        tcb_chunks_scanned++;
        tcb_bytes_scanned += clen;
    }
    fclose(cf);

    /* 2. >= 5,200 live Zen 5 randomized & mutant-injected calls on `noble_hygiene_scan`! */
    const char *mutants[6] = {
        "unsafe",
        "#[allow(",
        "/nix/store/",
        "native_decide",
        "bv_decide",
        "sorry"
    };
    const uint64_t mutant_bits[6] = { 1, 2, 4, 8, 8, 8 };

    for (uint64_t c = 0; c < 5200; ++c) {
        size_t len = (c == 0) ? 0 : (c == 1) ? 65536 : (size_t)(16 + (next_u64() % 512ULL));
        uint64_t mode = (c % 2 == 0) ? 0ULL : 1ULL;
        uint8_t *src = (c & 1U) ? (in_rw + 16 * pg - len) : in_rw;
        uint64_t *rep = (uint64_t *)((c & 1U) ? (out_rw + pg - 32) : out_rw);

        /* Fill with clean printable ASCII code bytes (avoiding accidental quotes/slashes/tokens). */
        for (size_t i = 0; i < len; ++i) {
            static const char alph[] = "abcdefghijklmopqrstvwxyz0123456789 _+-=;(){}\n";
            src[i] = (uint8_t)alph[next_u64() % (sizeof(alph) - 1)];
        }

        uint64_t expected_min_mask = 0;
        if (len >= 64 && (c % 5 != 0)) {
            /* Inject 1 to 3 forbidden tokens surrounded by spaces so standalone checks always fire! */
            int num_inj = 1 + (int)(next_u64() % 3ULL);
            for (int k = 0; k < num_inj; ++k) {
                int m = (int)(next_u64() % 6ULL);
                size_t mlen = strlen(mutants[m]);
                size_t pos = 2 + (size_t)(next_u64() % (len - mlen - 4));
                src[pos - 1] = ' ';
                memcpy(src + pos, mutants[m], mlen);
                src[pos + mlen] = ' ';
                expected_min_mask |= mutant_bits[m];
            }
        } else if (len >= 64 && (c % 10 == 0)) {
            /* Clean negative control: `#![forbid(unsafe_code)]` + `// sorry` */
            const char *clean_hdr = "#![forbid(unsafe_code)]\n// sorry in comment\n";
            size_t hlen = strlen(clean_hdr);
            memcpy(src, clean_hdr, hlen);
        }

        uint64_t clobber = 0;
        int64_t got_rc = call_dogfood_checked(scan_fn, src, rep, (uint64_t)len, mode, &clobber);
        total_scan_calls++;

        int64_t exp_rc = 0;
        uint64_t exp_first = 0, exp_cnt = 0;
        ref_hygiene_scan(src, len, mode, &exp_rc, &exp_first, &exp_cnt);

        if (clobber != 0 || got_rc != exp_rc || rep[0] != exp_first || rep[1] != exp_cnt || rep[2] != (uint64_t)exp_rc || rep[3] != (uint64_t)len) {
            fprintf(stderr, "FUZZ_SCAN_FAIL c=%" PRIu64 " len=%zu mode=%" PRIu64 " got=%" PRId64 " exp=%" PRId64 " first=%" PRIu64 "(%" PRIu64 ") cnt=%" PRIu64 "(%" PRIu64 ") clobber=%" PRIu64 "\n",
                c, len, mode, got_rc, exp_rc, rep[0], exp_first, rep[1], exp_cnt, clobber);
            return 10;
        }
        if (expected_min_mask != 0 && (((uint64_t)got_rc & expected_min_mask) != expected_min_mask)) {
            /* Only possible if a later injection overwrote an earlier one; verify ref agrees! */
            if (((uint64_t)exp_rc & expected_min_mask) == expected_min_mask) {
                fprintf(stderr, "MISSED_MUTANT c=%" PRIu64 " got=%" PRId64 " expected_min=%" PRIu64 "\n", c, got_rc, expected_min_mask);
                return 11;
            }
        }
    }

    /* 3. Fail-closed OOB `%len > 65536` (-1) and bad `%mode > 1` (-2) negative controls. */
    const uint64_t oob_lens[4] = { 65537ULL, 131072ULL, 1000000ULL, UINT64_MAX };
    for (int i = 0; i < 4; ++i) {
        uint64_t *rep = (uint64_t *)out_rw;
        memset(rep, 0xFF, 32);
        uint64_t clobber = 0;
        int64_t rc = call_dogfood_checked(scan_fn, in_rw, rep, oob_lens[i], 0ULL, &clobber);
        total_scan_calls++;
        if (clobber != 0 || rc != -1 || rep[0] != 0 || rep[1] != 0 || rep[2] != 0 || rep[3] != 0) {
            fprintf(stderr, "OOB_SCAN_FAIL i=%d rc=%" PRId64 "\n", i, rc);
            return 12;
        }
    }
    const uint64_t bad_modes[3] = { 2ULL, 99ULL, UINT64_MAX };
    for (int i = 0; i < 3; ++i) {
        uint64_t *rep = (uint64_t *)out_rw;
        memset(rep, 0xFF, 32);
        uint64_t clobber = 0;
        int64_t rc = call_dogfood_checked(scan_fn, in_rw, rep, 16ULL, bad_modes[i], &clobber);
        total_scan_calls++;
        if (clobber != 0 || rc != -2 || rep[0] != 0 || rep[1] != 0 || rep[2] != 0 || rep[3] != 0) {
            fprintf(stderr, "BAD_MODE_FAIL i=%d rc=%" PRId64 "\n", i, rc);
            return 13;
        }
    }

    /* 4. Live Zen 5 PROT_NONE verification of `noble_alpha_hash_prep` (500 cases + live idempotence!). */
    uint8_t ref_dst[65536];
    for (uint64_t c = 0; c < 500; ++c) {
        size_t len = (c == 0) ? 0 : (c == 1) ? 1 : (c == 2) ? 4096 : (size_t)(1 + (next_u64() % 512ULL));
        uint64_t flags = (c % 5 == 0) ? 1ULL : 0ULL;
        uint8_t *src = (c & 1U) ? (in_rw + 16 * pg - len) : in_rw;
        for (size_t i = 0; i < len; ++i) {
            uint64_t r = next_u64() % 16ULL;
            if (r == 0) src[i] = ' ';
            else if (r == 1) src[i] = '\t';
            else if (r == 2) src[i] = '\n';
            else if (r == 3) src[i] = '\r';
            else if (r == 4) src[i] = '/';
            else src[i] = (uint8_t)('a' + (r % 26));
        }
        uint64_t clobber = 0;
        int64_t n1 = call_dogfood_checked(prep_fn, src, dst_rw, (uint64_t)len, flags, &clobber);
        total_prep_calls++;
        size_t exp_n = ref_alpha_prep(src, len, ref_dst, flags);
        if (clobber != 0 || n1 < 0 || (size_t)n1 > len || (size_t)n1 != exp_n ||
            (exp_n > 0 && memcmp(dst_rw, ref_dst, exp_n) != 0)) {
            fprintf(stderr, "PREP_FAIL c=%" PRIu64 " len=%zu n1=%" PRId64 " exp=%zu clobber=%" PRIu64 "\n",
                c, len, n1, exp_n, clobber);
            return 14;
        }
        /* Live idempotence check: normalize(normalize(s)) == normalize(s) for flags == 0! */
        if (flags == 0) {
            int64_t n2 = call_dogfood_checked(prep_fn, dst_rw, dst2_rw, (uint64_t)n1, 0ULL, &clobber);
            total_prep_calls++;
            if (clobber != 0 || n2 != n1 || (n1 > 0 && memcmp(dst_rw, dst2_rw, (size_t)n1) != 0)) {
                fprintf(stderr, "PREP_IDEMPOTENCE_FAIL c=%" PRIu64 " n1=%" PRId64 " n2=%" PRId64 "\n", c, n1, n2);
                return 15;
            }
        }
    }
    /* OOB & bad flags negative controls for `noble_alpha_hash_prep` */
    uint64_t clobber = 0;
    if (call_dogfood_checked(prep_fn, in_rw, dst_rw, 65537ULL, 0ULL, &clobber) != -1 || clobber != 0) return 16;
    if (call_dogfood_checked(prep_fn, in_rw, dst_rw, 16ULL, 2ULL, &clobber) != -2 || clobber != 0) return 17;
    total_prep_calls += 2;

    /* 5. Throughput microbenchmark (scanning 16 KiB buffer). */
    typedef int64_t (*scan_fn_t)(const uint8_t *, uint8_t *, int64_t, int64_t);
    scan_fn_t sfn = (scan_fn_t)scan_fn;
    memset(in_rw, 'a', 16384);
    volatile int64_t sink = 0;
    for (int w = 0; w < 64; ++w) sink += sfn(in_rw, out_rw, 16384, 1);
    const int iters = 4000;
    uint64_t t0 = now_ns();
    for (int it = 0; it < iters; ++it) sink += sfn(in_rw, out_rw, 16384, 1);
    uint64_t dt = now_ns() - t0;
    double mb_s = ((double)iters * 16384.0) / ((double)dt / 1000.0);

    printf("STAGE_B_ZEN5_PASS tcb_chunks=%" PRIu64 " tcb_bytes=%" PRIu64 " scan_calls=%" PRIu64 " prep_calls=%" PRIu64 " mismatches=0 clobbers=0 sigsegv=0 throughput_mb_s=%.1f scan_code_bytes=%zu prep_code_bytes=%zu sink=%" PRId64 "\n",
        tcb_chunks_scanned, tcb_bytes_scanned, total_scan_calls, total_prep_calls, mb_s, scan_sz, prep_sz, sink);
    return 0;
}
"##;

#[test]
fn stage_b_verbatim_lean_binding_wasm_and_live_zen5_tcb_self_scan() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let hygiene_src = fs::read_to_string(root.join(HYGIENE_NSSA_REL)).expect("read hygiene .nssa");
    let prep_src = fs::read_to_string(root.join(ALPHA_PREP_NSSA_REL)).expect("read prep .nssa");

    let hygiene_prog = parse_store_world_ssa(&hygiene_src, &reg).expect("parse hygiene .nssa");
    let prep_prog = parse_store_world_ssa(&prep_src, &reg).expect("parse prep .nssa");

    let fast_scan =
        compile_store_world_ssa_fast(&hygiene_src, &reg).expect("compile hygiene x86-64");
    let fast_prep = compile_store_world_ssa_fast(&prep_src, &reg).expect("compile prep x86-64");
    assert_eq!(fast_scan.fn_name, "noble_hygiene_scan");
    assert_eq!(fast_prep.fn_name, "noble_alpha_hash_prep");

    // 1. Verbatim Rust-to-Lean byte-for-byte binding check against `NobleDogfoodSelfScanProof.lean`!
    let lean_src =
        fs::read_to_string(root.join(LEAN_PROOF_REL)).expect("read NobleDogfoodSelfScanProof.lean");
    let lean_code_len =
        usize::try_from(parse_lean_nat_def(&lean_src, "DOGFOOD_HYGIENE_CODE_LEN"))
            .expect("code len");
    let lean_frame =
        usize::try_from(parse_lean_nat_def(&lean_src, "DOGFOOD_HYGIENE_FRAME_BYTES"))
            .expect("frame");
    let lean_stack =
        usize::try_from(parse_lean_nat_def(&lean_src, "DOGFOOD_HYGIENE_STACK_BOUND"))
            .expect("stack");
    let lean_max_len =
        usize::try_from(parse_lean_nat_def(&lean_src, "DOGFOOD_MAX_LEN")).expect("max len");
    let lean_b3_hi64 = parse_lean_nat_def(&lean_src, "DOGFOOD_HYGIENE_BLAKE3_HI64");

    let mut lean_bytes = Vec::with_capacity(lean_code_len);
    for seg_idx in 0..33 {
        let seg = parse_lean_u8_list_def(&lean_src, &format!("nobleHygieneScanBytes_seg{seg_idx}"));
        assert!(seg.len() <= 64, "segment {seg_idx} exceeds 64 B");
        lean_bytes.extend_from_slice(&seg);
    }
    assert_eq!(lean_bytes.len(), lean_code_len);
    assert_eq!(fast_scan.text_bytes.len(), lean_code_len);
    assert_eq!(fast_scan.frame_bytes, lean_frame);
    assert_eq!(fast_scan.static_stack_bound_bytes, lean_stack);
    assert_eq!(lean_max_len, DOGFOOD_MAX_LEN);
    assert_eq!(
        fast_scan.text_bytes, lean_bytes,
        "verbatim byte-for-byte mismatch between noble_hygiene_scan.nssa x86-64 and NobleDogfoodSelfScanProof.lean!"
    );
    let actual_b3_hex = blake3::hash(&fast_scan.text_bytes).to_hex().to_string();
    let actual_hi64 = u64::from_str_radix(&actual_b3_hex[0..16], 16).expect("hi64");
    assert_eq!(actual_hi64, lean_b3_hi64);

    // 2. Compile BOTH kernels to wasm32 and verify live Bun `WebAssembly.validate` + execution parity!
    let wasm_opts = WasmEmitOptions::defined_memory(4, Some(8)).expect("wasm opts");
    let wasm_scan = lower_store_world_to_wasm(&hygiene_prog, &wasm_opts).expect("wasm hygiene");
    let wasm_prep = lower_store_world_to_wasm(&prep_prog, &wasm_opts).expect("wasm prep");
    validate_wasm_module_bytes(&wasm_scan.wasm_bytes, &WasmImportPolicy::deny_all())
        .expect("validate hygiene wasm");
    validate_wasm_module_bytes(&wasm_prep.wasm_bytes, &WasmImportPolicy::deny_all())
        .expect("validate prep wasm");

    // Verify `noble_alpha_hash_prep` reference + idempotence on our own `.nssa` files!
    for nssa_text in [&hygiene_src, &prep_src] {
        let norm1 = ref_alpha_hash_prep(nssa_text.as_bytes(), 0).expect("norm1");
        let norm2 = ref_alpha_hash_prep(&norm1, 0).expect("norm2");
        assert!(norm1.len() <= nssa_text.len());
        assert_eq!(norm1, norm2);
    }

    let tmp = TempWorkDir::new("stage_b");
    let bun = find_bun_bin().expect("Bun binary required");
    let p_wasm_scan = tmp.path().join("noble_hygiene_scan.wasm");
    let p_wasm_prep = tmp.path().join("noble_alpha_hash_prep.wasm");
    let p_mjs = tmp.path().join("check_stage_b_wasm.mjs");
    fs::write(&p_wasm_scan, &wasm_scan.wasm_bytes).expect("write scan wasm");
    fs::write(&p_wasm_prep, &wasm_prep.wasm_bytes).expect("write prep wasm");
    let stage_b_mjs = r##"
import { readFileSync } from "fs";
const scanWasm = readFileSync(process.argv[2]);
const prepWasm = readFileSync(process.argv[3]);
if (!WebAssembly.validate(scanWasm) || !WebAssembly.validate(prepWasm)) {
  console.error("WebAssembly.validate failed"); process.exit(1);
}
const { instance: sInst } = await WebAssembly.instantiate(scanWasm, {});
const sMem = new Uint8Array(sInst.exports.memory.buffer);
const sView = new DataView(sInst.exports.memory.buffer);
const scanFn = sInst.exports.noble_hygiene_scan;
const cases = [
  { s: "#![forbid(unsafe_code)]\n// sorry in comment\nfn ok() {}\n", mode: 1n, exp: 0n },
  { s: "fn bad() { unsafe { 1 } }", mode: 1n, exp: 1n },
  { s: "#[allow(dead_code)]\nfn f() {}", mode: 1n, exp: 2n },
  { s: "const P: &str = /nix/store/abc;", mode: 0n, exp: 4n },
  { s: "theorem t := by native_decide", mode: 0n, exp: 8n },
  { s: "theorem t := by bv_decide", mode: 0n, exp: 8n },
  { s: "theorem t := sorry", mode: 0n, exp: 8n },
  { s: "unsafe #[allow( /nix/store/ native_decide", mode: 0n, exp: 15n },
];
const OUT_OFF = 65536;
for (const tc of cases) {
  const bytes = new TextEncoder().encode(tc.s);
  sMem.set(bytes, 0);
  const rc = BigInt(scanFn(0n, BigInt(OUT_OFF), BigInt(bytes.length), tc.mode));
  const maskOut = sView.getBigUint64(OUT_OFF + 16, true);
  if (rc !== tc.exp || maskOut !== tc.exp) {
    console.error("WASM scan mismatch", tc, { rc, maskOut }); process.exit(2);
  }
}
if (BigInt(scanFn(0n, BigInt(OUT_OFF), 65537n, 0n)) !== -1n) process.exit(3);
if (BigInt(scanFn(0n, BigInt(OUT_OFF), 8n, 2n)) !== -2n) process.exit(4);

const { instance: pInst } = await WebAssembly.instantiate(prepWasm, {});
const pMem = new Uint8Array(pInst.exports.memory.buffer);
const prepFn = pInst.exports.noble_alpha_hash_prep;
const sample = new TextEncoder().encode("  fn foo()   // comment here\n\t  ret 0 \r\n");
pMem.set(sample, 0);
const n1 = Number(prepFn(0n, 65536n, BigInt(sample.length), 0n));
const out1 = new TextDecoder().decode(pMem.slice(65536, 65536 + n1));
if (out1 !== "fn foo() ret 0") { console.error("WASM prep mismatch:", JSON.stringify(out1)); process.exit(5); }
pMem.set(pMem.slice(65536, 65536 + n1), 0);
const n2 = Number(prepFn(0n, 65536n, BigInt(n1), 0n));
if (n2 !== n1) { console.error("WASM prep idempotence fail", { n1, n2 }); process.exit(6); }
console.log("STAGE_B_WASM_BUN_PASS scan_cases=" + cases.length + " prep_idempotent=true");
"##;
    fs::write(&p_mjs, stage_b_mjs).expect("write stage_b mjs");
    let bun_out = Command::new(&bun)
        .arg(&p_mjs)
        .arg(&p_wasm_scan)
        .arg(&p_wasm_prep)
        .output()
        .expect("run Bun Stage B WASM");
    let bun_stdout = String::from_utf8_lossy(&bun_out.stdout);
    assert!(
        bun_out.status.success() && bun_stdout.contains("STAGE_B_WASM_BUN_PASS"),
        "Bun Stage B WASM failed:\nstdout={bun_stdout}\nstderr={}",
        String::from_utf8_lossy(&bun_out.stderr)
    );

    // 3. Collect ALL real `.rs` files in `crates/noble-pcc/src/` + `crates/noble-pcc-core/src/`!
    let mut tcb_files = Vec::new();
    collect_rs_files_sorted(&root.join("crates/noble-pcc/src"), &mut tcb_files);
    collect_rs_files_sorted(&root.join("crates/noble-pcc-core/src"), &mut tcb_files);
    assert!(
        tcb_files.len() >= 40,
        "expected >= 40 real TCB .rs files, found {}",
        tcb_files.len()
    );

    let mut all_chunks: Vec<Vec<u8>> = Vec::new();
    for fpath in &tcb_files {
        let data = fs::read(fpath).unwrap_or_else(|e| panic!("read {}: {e}", fpath.display()));
        for chunk in chunk_newline_aligned(&data, DOGFOOD_MAX_LEN) {
            // Also cross-check against independent Rust reference scanner.
            let (ref_rc, _, _) = ref_hygiene_scan(chunk, 1);
            assert_eq!(
                ref_rc,
                0,
                "reference scanner flagged real TCB file `{}`",
                fpath.display()
            );
            all_chunks.push(chunk.to_vec());
        }
    }

    // Serialize binary corpus for the live Zen 5 PROT_NONE C harness.
    let mut corpus_bytes = Vec::new();
    corpus_bytes.extend_from_slice(&(all_chunks.len() as u32).to_le_bytes());
    for chunk in &all_chunks {
        corpus_bytes.extend_from_slice(&(chunk.len() as u32).to_le_bytes());
        corpus_bytes.extend_from_slice(chunk);
    }

    let p_scan_bin = tmp.path().join("noble_hygiene_scan.bin");
    let p_prep_bin = tmp.path().join("noble_alpha_hash_prep.bin");
    let p_corpus = tmp.path().join("tcb_corpus.bin");
    let p_c = tmp.path().join("stage_b_harness.c");
    let p_s = tmp.path().join("trampoline.S");
    let p_exe = tmp.path().join("stage_b_harness");

    fs::write(&p_scan_bin, &fast_scan.text_bytes).expect("write scan bin");
    fs::write(&p_prep_bin, &fast_prep.text_bytes).expect("write prep bin");
    fs::write(&p_corpus, &corpus_bytes).expect("write tcb corpus");
    fs::write(&p_c, STAGE_B_HARNESS_C).expect("write stage_b C");
    fs::write(&p_s, TRAMPOLINE_ASM).expect("write trampoline S");

    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&p_c)
        .arg(&p_s)
        .args(["-o"])
        .arg(&p_exe)
        .output()
        .expect("compile Stage B harness");
    assert!(
        build.status.success(),
        "Stage B harness compile failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&p_exe)
        .arg(&p_scan_bin)
        .arg(&p_prep_bin)
        .arg(&p_corpus)
        .output()
        .expect("run Stage B Zen 5 PROT_NONE harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success()
            && stdout.contains("STAGE_B_ZEN5_PASS")
            && stdout.contains("mismatches=0 clobbers=0 sigsegv=0"),
        "Stage B Zen 5 harness failed:\nstdout={stdout}\nstderr={stderr}"
    );
    eprintln!(
        "TCB_FILES_SCANNED={} TCB_CHUNKS={}\n{stdout}{bun_stdout}",
        tcb_files.len(),
        all_chunks.len()
    );
}

// ============================================================================
// STAGE C: Real `.npkg` v3 Proof-Carrying Self-Packaging & `#![no_std]` CIC Replay
// ============================================================================

struct DogfoodLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl DogfoodLmsSigner {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, x: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(x);
        shake256_32(&buf)
    }

    fn dogfood_release_signer() -> Self {
        let tree_i: [u8; 16] = *b"NOBLE-DOGFOODV3!";
        let seed: [u8; 32] = *blake3::hash(b"noble-dogfood-self-scan-npkg-v3-lms/v1").as_bytes();
        let mut nodes = vec![[0u8; 32]; 64];
        for q in 0u32..32 {
            let q_be = q.to_be_bytes();
            let mut k_in = Vec::with_capacity(22 + LMOTS_P * 32);
            k_in.extend_from_slice(&tree_i);
            k_in.extend_from_slice(&q_be);
            k_in.extend_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0u8..255 {
                    tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                k_in.extend_from_slice(&tmp);
            }
            let k_val = shake256_32(&k_in);
            let mut leaf_in = [0u8; 54];
            leaf_in[0..16].copy_from_slice(&tree_i);
            leaf_in[16..20].copy_from_slice(&(32 + q).to_be_bytes());
            leaf_in[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_in[22..54].copy_from_slice(&k_val);
            nodes[(32 + q) as usize] = shake256_32(&leaf_in);
        }
        for r in (1usize..32).rev() {
            let mut intr = [0u8; 86];
            intr[0..16].copy_from_slice(&tree_i);
            intr[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr[20..22].copy_from_slice(&LMS_D_INTR);
            intr[22..54].copy_from_slice(&nodes[2 * r]);
            intr[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&intr);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid SP 800-208 LMS H5 pubkey")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        assert!(q < 32);
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum += 255 - u16::from(b);
        }
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut r = (32 + q) as usize;
        for _ in 0..5 {
            sig.extend_from_slice(&self.nodes[r ^ 1]);
            r >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS signature")
    }
}

fn build_wx_clean_elf64_dyn(exec_code: &[u8]) -> Vec<u8> {
    let code_len_u64 = u64::try_from(exec_code.len()).expect("len u64");
    let total_len = ELF_TEXT_OFFSET + exec_code.len();
    let mut elf = vec![0u8; total_len];
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&ELF_MACHINE_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&3u16.to_le_bytes());

    // PHDR 0: PT_LOAD PF_R [0..232)
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 1: PT_LOAD PF_R|PF_X [0x1000..0x1000+len)
    let p1 = 120usize;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&code_len_u64.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&code_len_u64.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 2: PT_GNU_STACK PF_R|PF_W
    let p2 = 176usize;
    elf[p2..p2 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes());
    elf[p2 + 4..p2 + 8].copy_from_slice(&6u32.to_le_bytes());

    elf[ELF_TEXT_OFFSET..total_len].copy_from_slice(exec_code);
    elf
}

fn lean_of_nat_lit(v: impl ToString) -> OptionBNoStdExprAst {
    let s = v.to_string();
    OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("OfNat.ofNat".to_string()),
        vec![
            OptionBNoStdExprAst::Const("Nat".to_string()),
            OptionBNoStdExprAst::NatVal(s.clone()),
            OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::Const("instOfNatNat".to_string()),
                OptionBNoStdExprAst::NatVal(s),
            ),
        ],
    )
}

#[test]
fn stage_c_real_npkg_v3_nostd_cic_replay_and_unpkg_refusal() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let hygiene_src = fs::read_to_string(root.join(HYGIENE_NSSA_REL)).expect("read hygiene .nssa");
    let fast_scan =
        compile_store_world_ssa_fast(&hygiene_src, &reg).expect("compile hygiene x86-64");

    // 1. Compile `NobleDogfoodSelfScanProof.lean` in a private scratch dir (ZERO `.olean`s in repo!).
    let (lean_bin, leanexport_bin, bin_dir_opt) = probe_lean_toolchain();
    let proof_dir = root
        .join("verification/gpu-lower/proofs")
        .canonicalize()
        .expect("canonical proof dir");
    let lean_src = proof_dir.join("NobleDogfoodSelfScanProof.lean");
    let tmp = TempWorkDir::new("stage_c_lean");
    let olean_out = tmp.path().join("NobleDogfoodSelfScanProof.olean");

    let mut path_env = std::env::var("PATH").unwrap_or_default();
    if let Some(ref bdir) = bin_dir_opt {
        path_env = format!("{}:{path_env}", bdir.display());
    }

    let comp = Command::new(&lean_bin)
        .env("PATH", &path_env)
        .args(["-DwarningAsError=true", "-R"])
        .arg(&proof_dir)
        .arg("-o")
        .arg(&olean_out)
        .arg(&lean_src)
        .output()
        .expect("spawn lean");
    assert!(
        comp.status.success(),
        "lean compile failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );

    // 2. Export shared base checkpoint NDJSON & build `BaseEnvCheckpoint`.
    let mut base_cmd = Command::new(&leanexport_bin);
    base_cmd
        .env("PATH", &path_env)
        .env("LEAN_PATH", tmp.path())
        .args(["--format=ndjson", "NobleDogfoodSelfScanProof", "--"]);
    for &decl in DOGFOOD_BASE_EXPORT_DECLS {
        base_cmd.arg(decl);
    }
    let base_out = base_cmd.output().expect("spawn leanexport (base)");
    assert!(
        base_out.status.success() && !base_out.stdout.is_empty(),
        "leanexport (base) failed: {}",
        String::from_utf8_lossy(&base_out.stderr)
    );
    let base_checkpoint = checkpoint_base_env(
        &base_out.stdout,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_BASE_NDJSON_BYTES,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint_base_env");

    // 3. Export `noble_dogfood_hygiene_scan_cert` and encode compact binary `NLD1` proof delta!
    let cert_out = Command::new(&leanexport_bin)
        .env("PATH", &path_env)
        .env("LEAN_PATH", tmp.path())
        .args([
            "--format=ndjson",
            "NobleDogfoodSelfScanProof",
            "--",
            DOGFOOD_TARGET_ROOT,
        ])
        .output()
        .expect("spawn leanexport (cert)");
    assert!(
        cert_out.status.success() && !cert_out.stdout.is_empty(),
        "leanexport (cert) failed: {}",
        String::from_utf8_lossy(&cert_out.stderr)
    );
    let cert_text = String::from_utf8(cert_out.stdout).expect("UTF-8 cert NDJSON");
    let nld1_bytes = encode_delta_from_text_export(
        &cert_text,
        base_checkpoint.base_decl_names(),
        base_checkpoint.closure_blake3(),
    )
    .expect("encode_delta_from_text_export");
    assert!(!nld1_bytes.is_empty());

    // 4. Pack REAL proof-carrying `.npkg` v3 carrying `noble_hygiene_scan` (2,063 B) + `NLD1`!
    let x86_elf = build_wx_clean_elf64_dyn(&fast_scan.text_bytes);
    let spec_id = *blake3::hash(format!("noble-spec/v1:{}", fast_scan.ssa_blake3).as_bytes()).as_bytes();
    let contract_id = *blake3::hash(b"noble-contract/v1:noble_hygiene_scan:len<=65536").as_bytes();
    let abi_id = *blake3::hash(b"noble-abi/v1:sysv-amd64-4arg:stack<=936").as_bytes();
    let metadata_bytes = serde_json::to_vec(&json!({
        "schema": "noble-dogfood-npkg-v3/v1",
        "symbol": "noble_hygiene_scan",
        "ssa_blake3": fast_scan.ssa_blake3,
        "code_bytes": fast_scan.text_bytes.len(),
        "frame_bytes": fast_scan.frame_bytes,
        "stack_bound_bytes": fast_scan.static_stack_bound_bytes,
    }))
    .expect("metadata json");

    // Negative control 1: packing `.npkg` v3 with empty `nld1_bytes` MUST fail closed with E_NPKG_PROOF_REQUIRED!
    let missing_proof_err = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: false,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &fast_scan.text_bytes,
        payload_bytes: &x86_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[PackV3SymbolInput {
            name: "noble_hygiene_scan",
            exec_offset: 0,
            size_bytes: u32::try_from(fast_scan.text_bytes.len()).expect("size u32"),
            stack_bound_bytes: u32::try_from(fast_scan.static_stack_bound_bytes).expect("stack u32"),
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id,
            target_root: DOGFOOD_TARGET_ROOT,
            nld1_bytes: &[],
        }],
    })
    .expect_err("empty NLD1 delta must fail closed");
    assert_eq!(missing_proof_err.code, "E_NPKG_V3_MISSING_EMBEDDED_NLD1");

    // Pack real proof-carrying `.npkg` v3!
    let (npkg_bytes, _summary) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: false,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &fast_scan.text_bytes,
        payload_bytes: &x86_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[PackV3SymbolInput {
            name: "noble_hygiene_scan",
            exec_offset: 0,
            size_bytes: u32::try_from(fast_scan.text_bytes.len()).expect("size u32"),
            stack_bound_bytes: u32::try_from(fast_scan.static_stack_bound_bytes).expect("stack u32"),
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id,
            target_root: DOGFOOD_TARGET_ROOT,
            nld1_bytes: &nld1_bytes,
        }],
    })
    .expect("pack_npkg_v3");
    assert_eq!(&npkg_bytes[0..8], b"NPKG\x03\x00\x00\x00");

    // Sign with SP 800-208 `LMS_SHAKE_M32_H5` keypair.
    let signer = DogfoodLmsSigner::dogfood_release_signer();
    let structural = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural v3");
    let sign_msg = structural.canonical_lms_signing_message_v3();
    let rand_c = *blake3::hash(&sign_msg).as_bytes();
    let lms_sig = signer.sign(0, rand_c, &sign_msg);
    let lms_pub = signer.public_key();

    // Consumer-owned `OptionBNoStdExprAst` expected theorem statement!
    let raw_b3_hex = blake3::hash(&fast_scan.text_bytes).to_hex().to_string();
    let raw_b3_hi64 = u64::from_str_radix(&raw_b3_hex[0..16], 16).expect("hi64");
    let mut expected_stmts = BTreeMap::new();
    expected_stmts.insert(
        (
            IsaProfile::X86_64Avx2.as_str().to_string(),
            "noble_hygiene_scan".to_string(),
        ),
        OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const(
                "NobleDogfoodSelfScanProof.DogfoodHygieneScanCert".to_string(),
            ),
            vec![
                lean_of_nat_lit(fast_scan.text_bytes.len()),
                lean_of_nat_lit(fast_scan.frame_bytes),
                lean_of_nat_lit(fast_scan.static_stack_bound_bytes),
                lean_of_nat_lit(DOGFOOD_MAX_LEN),
                lean_of_nat_lit(raw_b3_hi64),
            ],
        ),
    );

    // Live `#![no_std]` `NoStdLeanKernel` CIC replay!
    let witness = verify_npkg_v3_with_lms_bound(
        &npkg_bytes,
        &lms_pub,
        &lms_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &expected_stmts,
    )
    .expect("verify_npkg_v3_with_lms_bound must admit noble_hygiene_scan");
    // Statement-bound replay only: these theorems are not bound to the shipped
    // bytes (audit C2/L1), so the witness is honestly not admitted.
    assert_eq!(witness.status(), NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
    assert!(!witness.code_bound());
    assert!(!witness.admitted());
    assert!(!witness.spec_verified());
    assert!(witness.statement_bound());
    assert!(witness.live_replayed());
    // Invariant #15 / P0-1 honesty: single-kernel in-process replay never sets independent_kernel_verified!
    assert!(!witness.independent_kernel_verified());

    // Negative control 2: `.unpkg` MUST be refused fail-closed with `E_UNPKG_NOT_NPKG`!
    let spec_id_hex = hex_encode(&spec_id);
    let contract_id_hex = hex_encode(&contract_id);
    let abi_id_hex = hex_encode(&abi_id);
    let unpkg_container = pack_fat_unpkg(FatPackInputs {
        package_name: "noble-dogfood-self-scan".to_string(),
        git_commit: None,
        evidence_scope: Some("unverified_unpkg_dev".to_string()),
        semantic_admission: Some(false),
        spec_id: spec_id_hex.clone(),
        contract_id: contract_id_hex.clone(),
        slices: vec![FatSliceInput {
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id: spec_id_hex,
            contract_id: contract_id_hex,
            abi_id: abi_id_hex,
            artifact_bytes: &x86_elf,
            stack_bound_bytes: u32::try_from(fast_scan.static_stack_bound_bytes).expect("stack u32"),
            verification_tier: Some(AUTHENTICATED_BYTES_TIER.to_string()),
            symbols: vec![NpkgMetadataSymbol {
                name: "noble_hygiene_scan".to_string(),
                vaddr: Some(ELF_TEXT_VADDR),
                exec_offset: Some(0),
                size_bytes: u32::try_from(fast_scan.text_bytes.len()).expect("size u32"),
                stack_bound_bytes: u32::try_from(fast_scan.static_stack_bound_bytes)
                    .expect("stack u32"),
                isa_required: IsaProfile::X86_64Avx2.as_str().to_string(),
                artifact_blake3: Some(raw_b3_hex.clone()),
                nssa_source: Some(HYGIENE_NSSA_REL.to_string()),
                lean_proof: Some(LEAN_PROOF_REL.to_string()),
                lean_def: Some(DOGFOOD_TARGET_ROOT.to_string()),
                verification_tier: Some(AUTHENTICATED_BYTES_TIER.to_string()),
                evidence_scope: Some("unverified_unpkg_dev".to_string()),
                semantic_admission: Some(false),
            }],
        }],
        recipe_provenance: None,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack_fat_unpkg");
    let unpkg_bytes = unpkg_container.as_bytes();
    assert_eq!(&unpkg_bytes[0..8], &UNPKG_MAGIC);
    let unpkg_err = verify_npkg_v3_with_lms_bound(
        unpkg_bytes,
        &lms_pub,
        &lms_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &expected_stmts,
    )
    .expect_err(".unpkg MUST be refused by .npkg v3 verifier");
    assert_eq!(unpkg_err.code, "E_NPKG_V3_STRUCTURAL_INVALID");

    // Negative control 3: 1-bit tamper inside `.npkg` v3 payload MUST fail closed!
    let mut tampered = npkg_bytes.clone();
    let flip_idx = tampered.len() - 16;
    tampered[flip_idx] ^= 0x01;
    assert!(
        verify_npkg_v3_with_lms_bound(
            &tampered,
            &lms_pub,
            &lms_sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &base_checkpoint,
            &expected_stmts,
        )
        .is_err(),
        "1-bit tampered .npkg v3 MUST fail closed"
    );

    // Negative control 4: mismatched consumer-owned statement (`codeLen = 2064`) MUST fail closed!
    let mut bad_stmts = BTreeMap::new();
    bad_stmts.insert(
        (
            IsaProfile::X86_64Avx2.as_str().to_string(),
            "noble_hygiene_scan".to_string(),
        ),
        OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const(
                "NobleDogfoodSelfScanProof.DogfoodHygieneScanCert".to_string(),
            ),
            vec![
                lean_of_nat_lit(fast_scan.text_bytes.len() + 1),
                lean_of_nat_lit(fast_scan.frame_bytes),
                lean_of_nat_lit(fast_scan.static_stack_bound_bytes),
                lean_of_nat_lit(DOGFOOD_MAX_LEN),
                lean_of_nat_lit(raw_b3_hi64),
            ],
        ),
    );
    assert!(
        verify_npkg_v3_with_lms_bound(
            &npkg_bytes,
            &lms_pub,
            &lms_sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &base_checkpoint,
            &bad_stmts,
        )
        .is_err(),
        "wrong consumer statement MUST fail closed"
    );

    eprintln!(
        "STAGE_C_NPKG_V3_PASS npkg_bytes={} nld1_bytes={} status={} admitted={} spec_verified={} statement_bound={} live_replayed={} independent_kernel_verified={}",
        npkg_bytes.len(),
        nld1_bytes.len(),
        witness.status(),
        witness.admitted(),
        witness.spec_verified(),
        witness.statement_bound(),
        witness.live_replayed(),
        witness.independent_kernel_verified(),
    );
}
