#![forbid(unsafe_code)]
//! Fleet Security TCB E2E Suite: `rising_tide_promotion_gate` (Fat `x86_64` + `aarch64` `.npkg` v3).
//!
//! Compiles `kernels/fleet/rising_tide_promotion_gate.nssa` (6-arg SysV AMD64 `rdi..r9` + AAPCS64
//! `x0..x5`) to BOTH `x86_64` and `aarch64` via `noble-lower`, packs a real fat multi-ISA `.npkg`
//! v3 container, validates it against `FleetAdmissionPolicy` and `verify_npkg_v3_structural_bytes`,
//! and proves 100% 4-way execution parity across:
//!   1. Reference Rust oracle implementing the exact fail-closed Rising Tide promotion gate spec
//!   2. `eval_store_world_ssa_args` (StoreWorld SSA 6-arg reference interpreter)
//!   3. Live compiled `x86_64` native machine code under `PROT_NONE`-guarded `mmap(RX)` +
//!      8 KiB poisoned stack + full System V AMD64 6-register callee-saved canary audit
//!   4. Compiled `aarch64` native machine code via `eval_a64_insts` (ARMv8-A architectural
//!      interpreter over AAPCS64 `x0..x5` -> `x0`)
//!
//! Coverage:
//!   - All 6 return codes (`0`, `-1`, `-2`, `-3`, `-4`, `-5`)
//!   - Hardware break-glass override with non-empty `non_claims` (`0`) vs empty `non_claims` (`-4`)
//!   - Anti-substitution rejection (`-2`) even when `hardware_override == 1`
//!   - Exact precedence matrix across all 6 inputs (including non-boolean `hardware_override`
//!     values `2`, `0xFFFF_FFFF_FFFF_FFFF`, high-bit 64-bit masks, and all `64 × 64 = 4,096`
//!     combinations of 6-bit `(required_mask, verified_mask)`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::aarch64_lower::{eval_a64_insts, lower_nssa_to_aarch64, A64EvalState};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_pack::elf::ElfKind;
use noble_pack::fleet_bundles::{
    assert_non_tautology_for_tier, build_fat_nfat_payload, compute_fleet_bundle_abi_id,
    compute_fleet_bundle_contract_id, compute_fleet_bundle_spec_id, find_fleet_kernel_by_symbol,
    validate_fleet_bundle_admission, FleetAdmissionPolicy, FleetBundleId, ProofProvenanceTier,
    E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN,
};
use noble_pack::isa::{IsaProfile, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64};
use noble_pack::v3::{pack_npkg_v3, PackV3Inputs, PackV3SymbolInput};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa_args, parse_store_world_ssa};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::{
    checkpoint_base_env,
    BaseCheckpointRoots,
    KernelCheckLimits,
};
use noble_verify_ext::encode_delta_from_text_export;

const RISING_TIDE_NSSA_REL: &str = "kernels/fleet/rising_tide_promotion_gate.nssa";
const RISING_TIDE_SYM: &str = "rising_tide_promotion_gate";

// Exact fail-closed decision codes
const ALLOW: i64 = 0;
const E_MISSING_REQUIRED_PROVENANCE: i64 = -1;
const E_PROVENANCE_SUBSTITUTION: i64 = -2;
const E_STALE_RECEIPT: i64 = -3;
const E_EMPTY_NON_CLAIMS: i64 = -4;
const E_EMPTY_REQUIRED_MASK: i64 = -5;
const E_INVALID_FLAG: i64 = -6;

const ELF_TEXT_OFFSET: usize = 4096;
const ELF_TEXT_VADDR: u64 = 0x1000;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempWorkDir {
    path: PathBuf,
}

impl TempWorkDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "noble_rising_tide_v3_{tag}_{}_{seq}",
            std::process::id()
        ));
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

/// Canonical Rust reference oracle for `rising_tide_promotion_gate`.
fn oracle_rising_tide_promotion_gate(
    required_mask: u64,
    verified_mask: u64,
    substituted_mask: u64,
    stale_mask: u64,
    empty_non_claims: u64,
    hardware_override: u64,
) -> i64 {
    if empty_non_claims > 1 || hardware_override > 1 {
        E_INVALID_FLAG
    } else if empty_non_claims != 0 {
        E_EMPTY_NON_CLAIMS
    } else if substituted_mask != 0 {
        E_PROVENANCE_SUBSTITUTION
    } else if hardware_override == 1 {
        ALLOW
    } else if stale_mask != 0 {
        E_STALE_RECEIPT
    } else if required_mask == 0 {
        E_EMPTY_REQUIRED_MASK
    } else if (verified_mask & required_mask) != required_mask {
        E_MISSING_REQUIRED_PROVENANCE
    } else {
        ALLOW
    }
}

#[derive(Clone, Copy, Debug)]
struct GateVector {
    label: &'static str,
    args: [u64; 6],
    expected: i64,
}

impl GateVector {
    const fn new(label: &'static str, args: [u64; 6], expected: i64) -> Self {
        Self {
            label,
            args,
            expected,
        }
    }
}

/// System V AMD64 assembly trampoline exercising ALL 6 integer argument registers
/// (`rdi, rsi, rdx, rcx, r8, r9`) with 8 KiB stack poison and full callee-saved canary audit
/// (`rbx, rbp, r12, r13, r14, r15`).
const RISING_TIDE_TRAMPOLINE_ASM: &str = r#"
.text
.globl call_rising_tide_checked
.type call_rising_tide_checked, @function
call_rising_tide_checked:
    /* System V AMD64 entry:
       rdi = fn_ptr
       rsi = const uint64_t args[6]
       rdx = uint64_t *clobber_mask_out
       7 pushes (+ 8 B return addr = 64 B) keeps %rsp 16-byte aligned before callq. */
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    pushq %rdx

    movq %rdi, %r12
    movq %rsi, %r13

    /* Poison 8 KiB below %rsp to expose any uninitialized stack read */
    subq $8192, %rsp
    movq %rsp, %rdi
    movabsq $0xA5A5A5A5DEADBEEF, %rax
    movl $1024, %ecx
    cld
    rep stosq
    addq $8192, %rsp

    /* Load fn_ptr into %rax and ALL 6 SysV AMD64 argument registers from args[0..6] */
    movq %r12, %rax
    movq 0(%r13),  %rdi
    movq 8(%r13),  %rsi
    movq 16(%r13), %rdx
    movq 24(%r13), %rcx
    movq 32(%r13), %r8
    movq 40(%r13), %r9

    /* Seed deterministic 64-bit canaries in all 6 callee-saved registers */
    movabsq $0x1111222233334444, %rbx
    movabsq $0x5555666677778888, %rbp
    movabsq $0x9999AAAABBBBCCCC, %r12
    movabsq $0xDDDDEEEEFFFF0123, %r13
    movabsq $0x456789ABCDEF0123, %r14
    movabsq $0xFEDCBA9876543210, %r15

    callq *%rax

    /* Audit every callee-saved register against its exact canary */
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
.size call_rising_tide_checked, .-call_rising_tide_checked
.section .note.GNU-stack,"",@progbits
"#;

/// C99 `PROT_NONE`-guarded `mmap(RX)` live runner executing compiled `x86_64` code over all
/// 6-arg binary vectors (48 B in: `u64 args[6]`; 16 B out: `i64 ret`, `u64 clobber_mask`).
const RISING_TIDE_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern int64_t call_rising_tide_checked(
    void *fn,
    const uint64_t args[6],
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

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    size_t code_sz = 0;
    void *fn = map_rx_guarded(argv[1], &code_sz);
    if (!fn) { fprintf(stderr, "map_rx_guarded failed\n"); return 3; }

    FILE *fin = fopen(argv[2], "rb");
    if (!fin) { fprintf(stderr, "open input vectors failed\n"); return 4; }
    FILE *fout = fopen(argv[3], "wb");
    if (!fout) { fclose(fin); fprintf(stderr, "open output results failed\n"); return 5; }

    uint64_t args[6];
    while (fread(args, sizeof(uint64_t), 6, fin) == 6) {
        uint64_t clobber = 0;
        int64_t ret = call_rising_tide_checked(fn, args, &clobber);
        uint8_t out_rec[16];
        memcpy(out_rec, &ret, 8);
        memcpy(out_rec + 8, &clobber, 8);
        if (fwrite(out_rec, 1, sizeof(out_rec), fout) != sizeof(out_rec)) return 6;
    }

    fclose(fin);
    fclose(fout);
    return 0;
}
"#;

fn run_live_x86_64_batch(code_bytes: &[u8], vectors: &[[u64; 6]]) -> Vec<(i64, u64)> {
    let tmp = TempWorkDir::new("x86_live");
    let bin_path = tmp.path().join("rising_tide_promotion_gate.x86_64.bin");
    let asm_path = tmp.path().join("trampoline.S");
    let c_path = tmp.path().join("harness.c");
    let exe_path = tmp.path().join("rising_tide_runner");
    let in_path = tmp.path().join("cases.in.bin");
    let out_path = tmp.path().join("cases.out.bin");

    fs::write(&bin_path, code_bytes).expect("write x86_64 bin");
    fs::write(&asm_path, RISING_TIDE_TRAMPOLINE_ASM).expect("write trampoline.S");
    fs::write(&c_path, RISING_TIDE_HARNESS_C).expect("write harness.c");

    let mut in_buf = Vec::with_capacity(vectors.len() * 48);
    for args in vectors {
        for word in args {
            in_buf.extend_from_slice(&word.to_le_bytes());
        }
    }
    fs::write(&in_path, &in_buf).expect("write input vectors");

    let cc = find_c_compiler();
    let comp = Command::new(&cc)
        .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&c_path)
        .arg(&asm_path)
        .arg("-o")
        .arg(&exe_path)
        .output()
        .expect("compile x86_64 live harness");
    assert!(
        comp.status.success(),
        "C harness compile failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(&bin_path)
        .arg(&in_path)
        .arg(&out_path)
        .output()
        .expect("execute live x86_64 rising_tide_promotion_gate harness");
    assert!(
        run.status.success(),
        "live x86_64 runner failed (exit={:?}):\nstdout:\n{}\nstderr:\n{}",
        run.status.code(),
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    let out_buf = fs::read(&out_path).expect("read harness outputs");
    assert_eq!(out_buf.len(), vectors.len() * 16);

    let mut results = Vec::with_capacity(vectors.len());
    for chunk in out_buf.chunks_exact(16) {
        let ret = i64::from_le_bytes(chunk[0..8].try_into().expect("ret"));
        let clobber = u64::from_le_bytes(chunk[8..16].try_into().expect("clobber"));
        results.push((ret, clobber));
    }
    results
}

fn build_wx_clean_elf64_dyn(e_machine: u16, exec_code: &[u8]) -> Vec<u8> {
    let code_len_u64 = u64::try_from(exec_code.len()).expect("len u64");
    let total_len = ELF_TEXT_OFFSET + exec_code.len();
    let mut elf = vec![0u8; total_len];
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&3u16.to_le_bytes());

    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = 120usize;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&code_len_u64.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&code_len_u64.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p2 = 176usize;
    elf[p2..p2 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes());
    elf[p2 + 4..p2 + 8].copy_from_slice(&6u32.to_le_bytes());

    elf[ELF_TEXT_OFFSET..total_len].copy_from_slice(exec_code);
    elf
}

fn discover_lean_435_toolchain() -> (PathBuf, PathBuf, String) {
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        if !dir.trim().is_empty() {
            candidates.push(PathBuf::from(dir).join("lean"));
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let home_path = PathBuf::from(home);
        candidates.push(home_path.join(".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"));
        candidates.push(home_path.join(".elan/bin/lean"));
    }
    if let Some(path_os) = std::env::var_os("PATH") {
        for entry in std::env::split_paths(&path_os) {
            candidates.push(entry.join("lean"));
        }
    }
    let lean_bin = candidates
        .into_iter()
        .find(|p| p.is_file())
        .expect("locate Lean 4.35 binary");
    let bin_dir = lean_bin.parent().expect("lean parent dir");
    let path_env = format!(
        "{}:{}",
        bin_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let sysroot_out = Command::new(&lean_bin)
        .arg("--print-prefix")
        .env("PATH", &path_env)
        .output()
        .expect("lean --print-prefix");
    assert!(sysroot_out.status.success());
    let sysroot = PathBuf::from(String::from_utf8_lossy(&sysroot_out.stdout).trim());
    (lean_bin, sysroot, path_env)
}

/// Exports the REAL Lean 4.35 `NLD1` proof delta for
/// `FleetRisingTideProof.promotion_gate_admitted_sound` via `DirectNld1Export.lean`.
/// Never fabricates a `∀ P : Prop, P → P` tautology!
fn export_real_rising_tide_lean_nld1(root: &Path, target_root: &str) -> Vec<u8> {
    let (lean_bin, sysroot, path_env) = discover_lean_435_toolchain();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let exporter_lean = root.join("tools/noble-nld1-export/DirectNld1Export.lean");
    let tmp = TempWorkDir::new("real_lean_nld1");
    let tmp_str = tmp.path().to_str().expect("utf8 tmp dir");

    let olean_out = tmp.path().join("FleetRisingTideProof.olean");
    let comp = Command::new(&lean_bin)
        .arg("-R")
        .arg(&proofs_dir)
        .arg("-o")
        .arg(&olean_out)
        .arg(proofs_dir.join("FleetRisingTideProof.lean"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", tmp_str)
        .env("LEAN_SYSROOT", &sysroot)
        .output()
        .expect("compile FleetRisingTideProof.lean");
    assert!(
        comp.status.success(),
        "compile FleetRisingTideProof.lean failed:\n{}\n{}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );

    let out_nld1 = tmp.path().join("rising_tide_real.nld1");
    let exp = Command::new(&lean_bin)
        .arg("--run")
        .arg(&exporter_lean)
        .arg("FleetRisingTideProof")
        .arg("-o")
        .arg(&out_nld1)
        .arg("--")
        .arg(target_root)
        .env("PATH", &path_env)
        .env("LEAN_PATH", tmp_str)
        .env("LEAN_SYSROOT", &sysroot)
        .output()
        .expect("run DirectNld1Export on FleetRisingTideProof");
    assert!(
        exp.status.success(),
        "DirectNld1Export failed:\n{}\n{}",
        String::from_utf8_lossy(&exp.stdout),
        String::from_utf8_lossy(&exp.stderr)
    );
    fs::read(&out_nld1).expect("read exported real Lean NLD1")
}

/// Negative-control helper ONLY: constructs a synthetic `∀ P : Prop, P → P` tautology NLD1
/// labeled with `target_root` so we can assert `FleetAdmissionPolicy::production` REJECTS it!
fn build_forbidden_tautology_nld1_for_negative_control(target_root: &str) -> Vec<u8> {
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"RisingTideGateStructuralBase\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint structural base env");
    let base_decls: BTreeSet<String> = ["RisingTideGateStructuralBase".to_string()]
        .into_iter()
        .collect();
    let mut full = String::from(base_ndjson);
    let mut prev_id = 0u32;
    for (next_id, seg) in (10u32..).zip(target_root.split('.')) {
        full.push_str(&format!(
            "{{\"in\":{next_id},\"str\":{{\"pre\":{prev_id},\"str\":\"{seg}\"}}}}\n"
        ));
        prev_id = next_id;
    }
    full.push_str("{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n");
    full.push_str(&format!(
        "{{\"thm\":{{\"levelParams\":[],\"name\":{prev_id},\"type\":4,\"value\":7}}}}\n"
    ));
    encode_delta_from_text_export(&full, &base_decls, checkpoint.closure_blake3())
        .expect("encode forbidden tautology NLD1 for negative control")
}

#[test]
fn rising_tide_promotion_gate_4way_dual_isa_oracle_parity_and_exhaustive_vectors() {
    let root = repo_root();
    let ssa_src = fs::read_to_string(root.join(RISING_TIDE_NSSA_REL))
        .expect("read rising_tide_promotion_gate.nssa");

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(&ssa_src, &reg).expect("parse rising_tide_promotion_gate");
    assert_eq!(parsed.fn_name(), RISING_TIDE_SYM);
    assert_eq!(parsed.arity(), 6);

    // Compile to BOTH x86_64 (System V AMD64) and aarch64 (AAPCS64).
    let x86_art = compile_store_world_ssa_regalloc(&ssa_src, None)
        .expect("x86_64 lower rising_tide_promotion_gate");
    assert!(!x86_art.text_bytes.is_empty());

    let a64_art = lower_nssa_to_aarch64(&parsed).expect("aarch64 lower rising_tide_promotion_gate");
    assert!(a64_art.lap_roundtrip_verified);
    assert!(a64_art.aapcs64_callee_saved_audit_passed);
    assert_eq!(a64_art.bytes.len() % 4, 0);

    // 1. Named domain vectors exercising all 6 return codes & exact precedence rules.
    let named_vectors = [
        // ALLOW (0) — normal exact match & superset match
        GateVector::new("allow_exact_all_6_classes", [0x3F, 0x3F, 0, 0, 0, 0], ALLOW),
        GateVector::new("allow_single_bit_0", [0x01, 0x01, 0, 0, 0, 0], ALLOW),
        GateVector::new("allow_single_bit_5", [0x20, 0x20, 0, 0, 0, 0], ALLOW),
        GateVector::new("allow_superset_verified", [0x0D, 0x3F, 0, 0, 0, 0], ALLOW),
        GateVector::new(
            "allow_high_u64_bit_63",
            [1u64 << 63, (1u64 << 63) | 0x3F, 0, 0, 0, 0],
            ALLOW,
        ),
        GateVector::new("allow_all_64_bits", [u64::MAX, u64::MAX, 0, 0, 0, 0], ALLOW),
        // ALLOW (0) — hardware-signed break-glass override with non-empty non_claims & zero substitution
        GateVector::new(
            "allow_override_clean_with_missing_prov",
            [0x3F, 0x00, 0, 0, 0, 1],
            ALLOW,
        ),
        GateVector::new(
            "allow_override_clean_with_stale_and_empty_req",
            [0x00, 0x00, 0, 0x3F, 0, 1],
            ALLOW,
        ),
        // E_INVALID_FLAG (-6) — S3 hardening: non-boolean empty_non_claims >= 2 or hardware_override >= 2
        GateVector::new(
            "deny_invalid_empty_non_claims_2",
            [0x3F, 0x3F, 0, 0, 2, 0],
            E_INVALID_FLAG,
        ),
        GateVector::new(
            "deny_invalid_empty_non_claims_msb",
            [0x00, 0x00, 0xFF, 0xFF, 1u64 << 63, 1],
            E_INVALID_FLAG,
        ),
        GateVector::new(
            "deny_invalid_hardware_override_2",
            [0x3F, 0x3F, 0, 0, 0, 2],
            E_INVALID_FLAG,
        ),
        GateVector::new(
            "deny_invalid_hardware_override_u64_max",
            [0x3F, 0x3F, 0, 0x01, 0, u64::MAX],
            E_INVALID_FLAG,
        ),
        // E_EMPTY_NON_CLAIMS (-4) — forbidden EVEN ON BREAK-GLASS and substitution!
        GateVector::new(
            "deny_empty_non_claims_normal",
            [0x3F, 0x3F, 0, 0, 1, 0],
            E_EMPTY_NON_CLAIMS,
        ),
        GateVector::new(
            "deny_empty_non_claims_even_with_override",
            [0x3F, 0x3F, 0, 0, 1, 1],
            E_EMPTY_NON_CLAIMS,
        ),
        GateVector::new(
            "deny_empty_non_claims_beats_substitution_and_override",
            [0x00, 0x00, 0xFF, 0xFF, 1, 1],
            E_EMPTY_NON_CLAIMS,
        ),
        // E_PROVENANCE_SUBSTITUTION (-2) — second precedence, forbidden EVEN ON BREAK-GLASS!
        GateVector::new(
            "deny_substitution_normal",
            [0x3F, 0x3F, 0x01, 0, 0, 0],
            E_PROVENANCE_SUBSTITUTION,
        ),
        GateVector::new(
            "deny_substitution_even_with_override",
            [0x3F, 0x3F, 0x04, 0, 0, 1],
            E_PROVENANCE_SUBSTITUTION,
        ),
        GateVector::new(
            "deny_substitution_beats_stale_and_empty_req",
            [0x00, 0x00, 1u64 << 63, 0x3F, 0, 0],
            E_PROVENANCE_SUBSTITUTION,
        ),
        // E_STALE_RECEIPT (-3) — rejected without override
        GateVector::new(
            "deny_stale_normal",
            [0x3F, 0x3F, 0, 0x01, 0, 0],
            E_STALE_RECEIPT,
        ),
        GateVector::new(
            "deny_stale_beats_empty_req",
            [0x00, 0x00, 0, 1u64 << 63, 0, 0],
            E_STALE_RECEIPT,
        ),
        // E_EMPTY_REQUIRED_MASK (-5) — fail-closed on empty requirement set
        GateVector::new(
            "deny_empty_required_mask",
            [0x00, 0x3F, 0, 0, 0, 0],
            E_EMPTY_REQUIRED_MASK,
        ),
        // E_MISSING_REQUIRED_PROVENANCE (-1) — partial or disjoint verified mask
        GateVector::new(
            "deny_missing_all_provenance",
            [0x3F, 0x00, 0, 0, 0, 0],
            E_MISSING_REQUIRED_PROVENANCE,
        ),
        GateVector::new(
            "deny_missing_single_bit_5",
            [0x3F, 0x1F, 0, 0, 0, 0],
            E_MISSING_REQUIRED_PROVENANCE,
        ),
        GateVector::new(
            "deny_missing_high_bit_63",
            [1u64 << 63, 0x7FFF_FFFF_FFFF_FFFF, 0, 0, 0, 0],
            E_MISSING_REQUIRED_PROVENANCE,
        ),
    ];

    // Confirm all 7 distinct decision codes (-6..=0) are explicitly represented.
    let mut seen_codes = std::collections::BTreeSet::new();
    for v in &named_vectors {
        let oracle = oracle_rising_tide_promotion_gate(
            v.args[0], v.args[1], v.args[2], v.args[3], v.args[4], v.args[5],
        );
        assert_eq!(oracle, v.expected, "oracle mismatch on `{}`", v.label);
        seen_codes.insert(v.expected);
    }
    assert_eq!(
        seen_codes.into_iter().collect::<Vec<_>>(),
        vec![-6, -5, -4, -3, -2, -1, 0],
        "must cover all 7 decision codes (-6..=0)"
    );

    // 2. Build full exhaustive vector batch:
    //    - All named vectors
    //    - Full Cartesian product over precedence flags:
    //      required ∈ {0, 0x05, 0x3F} × verified ∈ {0, 0x05, 0x3F} × sub ∈ {0, 1}
    //      × stale ∈ {0, 1} × empty_nc ∈ {0, 1} × override ∈ {0, 1, 2} = 216 cases
    //    - Full exhaustive 6-bit mask sweep: all 64 × 64 = 4,096 `(required_mask, verified_mask)`
    //      pairs with clean flags!
    let mut all_vectors: Vec<[u64; 6]> = Vec::with_capacity(named_vectors.len() + 216 + 4096);
    for v in &named_vectors {
        all_vectors.push(v.args);
    }
    for &req in &[0u64, 0x05, 0x3F] {
        for &ver in &[0u64, 0x05, 0x3F] {
            for &sub in &[0u64, 1] {
                for &stale in &[0u64, 1] {
                    for &enc in &[0u64, 1] {
                        for &ovr in &[0u64, 1, 2] {
                            all_vectors.push([req, ver, sub, stale, enc, ovr]);
                        }
                    }
                }
            }
        }
    }
    for req in 0u64..64 {
        for ver in 0u64..64 {
            all_vectors.push([req, ver, 0, 0, 0, 0]);
        }
    }

    // 3. Execute live x86_64 native machine code across ALL 4,336 vectors!
    let x86_live = run_live_x86_64_batch(&x86_art.text_bytes, &all_vectors);
    assert_eq!(x86_live.len(), all_vectors.len());

    // 4. Verify 4-way exact parity (Oracle == SSA Interpreter == Live x86_64 == AArch64 Emulator)
    //    across ALL 4,336 vectors!
    let mut mem = BTreeMap::new();
    for (idx, args) in all_vectors.iter().enumerate() {
        let exp =
            oracle_rising_tide_promotion_gate(args[0], args[1], args[2], args[3], args[4], args[5]);

        let ssa_ret = eval_store_world_ssa_args(&parsed, args, &mut mem)
            .expect("eval_store_world_ssa_args") as i64;
        assert_eq!(
            ssa_ret, exp,
            "SSA interpreter mismatch at vector #{idx} args={args:?}"
        );
        assert!(mem.is_empty(), "pure scalar kernel must not touch memory");

        let (x86_ret, clobber_mask) = x86_live[idx];
        assert_eq!(
            clobber_mask, 0,
            "x86_64 callee-saved register clobber mask={clobber_mask:#x} at vector #{idx}"
        );
        assert_eq!(
            x86_ret, exp,
            "live x86_64 mismatch at vector #{idx} args={args:?}"
        );

        let a64_entry = A64EvalState::aapcs64_entry(args, 0x0000_7FFF_F000_1000, 0xDEAD_BEEF);
        let a64_end = eval_a64_insts(&a64_art.insts, a64_entry, 4096).expect("eval_a64_insts");
        assert!(a64_end.halted, "aarch64 kernel must halt via RET");
        let a64_ret = a64_end.regs[0] as i64;
        assert_eq!(
            a64_ret, exp,
            "aarch64 evaluator mismatch at vector #{idx} args={args:?}"
        );
    }

    // 5. Verify dual-ISA fat `.npkg` v3 emission & FleetAdmissionPolicy structural parity.
    let catalog_spec = find_fleet_kernel_by_symbol(RISING_TIDE_SYM)
        .expect("rising_tide_promotion_gate registered in FLEET_TCB_KERNELS");
    assert_eq!(catalog_spec.bundle, FleetBundleId::DecisionAntiLockoutTcb);
    assert_eq!(catalog_spec.nssa_rel_path, RISING_TIDE_NSSA_REL);

    let sym_spec_id = catalog_spec.compute_symbol_spec_id(ssa_src.as_bytes());
    let bundle_spec_id = compute_fleet_bundle_spec_id(
        FleetBundleId::DecisionAntiLockoutTcb,
        &[(RISING_TIDE_SYM, sym_spec_id)],
    );
    let contract_id = compute_fleet_bundle_contract_id(FleetBundleId::DecisionAntiLockoutTcb);
    let abi_id = compute_fleet_bundle_abi_id(FleetBundleId::DecisionAntiLockoutTcb);

    let mut fat_exec = x86_art.text_bytes.clone();
    let pad = (4096 - (fat_exec.len() % 4096)) % 4096;
    fat_exec.resize(fat_exec.len() + pad, 0x00);
    let a64_offset = fat_exec.len() as u32;
    fat_exec.extend_from_slice(&a64_art.bytes);

    let x86_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_X86_64, &x86_art.text_bytes);
    let a64_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_AARCH64, &a64_art.bytes);
    let nfat = build_fat_nfat_payload(&[
        (IsaProfile::X86_64Avx2, &x86_elf),
        (IsaProfile::Aarch64Neon, &a64_elf),
    ])
    .expect("build dual-ISA NFAT payload");

    // Export REAL Lean 4.35 NLD1 proof delta for `FleetRisingTideProof.promotion_gate_admitted_sound`
    // (NEVER a fabricated `∀ P : Prop, P → P` tautology!).
    let target_root = "FleetRisingTideProof.promotion_gate_admitted_sound";
    let real_nld1 = export_real_rising_tide_lean_nld1(&root, target_root);
    assert_non_tautology_for_tier(
        target_root,
        IsaProfile::X86_64Avx2,
        &real_nld1,
        ProofProvenanceTier::ModelOnlyUnlinked,
        None,
    )
    .expect("real Lean NLD1 proof delta must pass anti-tautology guard");

    let syms = [
        PackV3SymbolInput {
            name: RISING_TIDE_SYM,
            exec_offset: 0,
            size_bytes: x86_art.text_bytes.len() as u32,
            stack_bound_bytes: u32::try_from(x86_art.static_stack_bound_bytes).expect("u32"),
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id: sym_spec_id,
            target_root,
            nld1_bytes: &real_nld1,
        },
        PackV3SymbolInput {
            name: RISING_TIDE_SYM,
            exec_offset: a64_offset,
            size_bytes: a64_art.bytes.len() as u32,
            stack_bound_bytes: a64_art.static_stack_bound_bytes,
            isa_profile: IsaProfile::Aarch64Neon,
            spec_id: sym_spec_id,
            target_root,
            nld1_bytes: &real_nld1,
        },
    ];
    let (npkg_bytes, _) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id: bundle_spec_id,
        contract_id,
        abi_id,
        metadata_bytes:
            br#"{"schema":"npkg-v3-fleet-tcb/v1","symbol":"rising_tide_promotion_gate","proof":"real-lean-4.35-nld1"}"#,
        exec_text_bytes: &fat_exec,
        payload_bytes: &nfat,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("pack fat rising_tide_promotion_gate .npkg v3");

    let prod_pk = [0x42u8; 56];
    let policy = FleetAdmissionPolicy::production(FleetBundleId::DecisionAntiLockoutTcb)
        .with_required_symbols([RISING_TIDE_SYM]);
    let verdict = validate_fleet_bundle_admission(&npkg_bytes, Some(&prod_pk), &policy)
        .expect("fat rising_tide_promotion_gate .npkg v3 with real Lean NLD1 passes FleetAdmissionPolicy::production");
    assert!(verdict.structural_policy_passed());
    assert!(verdict.live_cic_replay_required());
    assert_eq!(verdict.symbol_count(), 2);
    assert_eq!(verdict.nld1_entry_count(), 2);

    // Negative control (S3 anti-tautology guard): fabricating a `∀ P : Prop, P → P` tautology
    // labeled `FleetRisingTideProof.promotion_gate_admitted_sound` MUST be rejected fail-closed!
    let fake_tautology_nld1 = build_forbidden_tautology_nld1_for_negative_control(target_root);
    let tier_err = assert_non_tautology_for_tier(
        target_root,
        IsaProfile::X86_64Avx2,
        &fake_tautology_nld1,
        ProofProvenanceTier::MachineByteCodeBound,
        None,
    )
    .expect_err("synthetic ∀ P, P → P tautology MUST NOT be tagged MachineByteCodeBound");
    assert_eq!(tier_err.code, E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN);

    let fake_syms = [
        PackV3SymbolInput {
            name: RISING_TIDE_SYM,
            exec_offset: 0,
            size_bytes: x86_art.text_bytes.len() as u32,
            stack_bound_bytes: u32::try_from(x86_art.static_stack_bound_bytes).expect("u32"),
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id: sym_spec_id,
            target_root,
            nld1_bytes: &fake_tautology_nld1,
        },
        PackV3SymbolInput {
            name: RISING_TIDE_SYM,
            exec_offset: a64_offset,
            size_bytes: a64_art.bytes.len() as u32,
            stack_bound_bytes: a64_art.static_stack_bound_bytes,
            isa_profile: IsaProfile::Aarch64Neon,
            spec_id: sym_spec_id,
            target_root,
            nld1_bytes: &fake_tautology_nld1,
        },
    ];
    let (fake_npkg, _) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id: bundle_spec_id,
        contract_id,
        abi_id,
        metadata_bytes:
            br#"{"schema":"npkg-v3-fleet-tcb/v1","symbol":"rising_tide_promotion_gate"}"#,
        exec_text_bytes: &fat_exec,
        payload_bytes: &nfat,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &fake_syms,
    })
    .expect("pack fake tautology negative-control container");
    let fake_err = validate_fleet_bundle_admission(&fake_npkg, Some(&prod_pk), &policy)
        .expect_err("FleetAdmissionPolicy::production MUST reject synthetic tautology NLD1");
    assert_eq!(fake_err.code, E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN);

    let structural = verify_npkg_v3_structural_bytes(&npkg_bytes)
        .expect("verify_npkg_v3_structural_bytes on rising_tide_promotion_gate .npkg v3");
    assert!(structural.is_fat_multi_isa());
    assert_eq!(structural.fat_slices().len(), 2);
    assert_eq!(structural.symbols().len(), 2);
    assert_eq!(structural.proof_entries().len(), 2);

    eprintln!(
        "RISING_TIDE_4WAY_PARITY_PASS vectors={} x86_bytes={} a64_bytes={} npkg_bytes={}",
        all_vectors.len(),
        x86_art.text_bytes.len(),
        a64_art.bytes.len(),
        npkg_bytes.len(),
    );
}
