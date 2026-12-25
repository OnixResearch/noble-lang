#![forbid(unsafe_code)]
//! Live Stage-0-Admitted `.npkg` v3 Capability Trampoline E2E Suite (Wave 20 Track 1).
//!
//! Compiles `kernels/os/noble_cap_shell_step.nssa` via `noble-lower` (`superopt` AND `regalloc`)
//! to real native x86-64 machine bytes, packages both into real Lean-4.35-proved, code-bound
//! `.npkg` v3 containers, admits and RX-seals them strictly through Stage 0
//! (`admit_stage0_shell_step_kernel` -> `noble_embed::stage1_store_boot::admit_stage1_tcb_kernel`)
//! inside `PROT_NONE`-bracketed W^X RX pages + hardware `PROT_READ` `%io`, and executes all 4
//! positive capability ops plus adversarial confinement & 1-bit code-tamper refusal live on host
//! x86-64 silicon with ZERO unverified Rust fallback.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use noble_embed::spec_hotswap::{
    RevocableExecMemoryPort, RevocableInMemoryExecPort, RevocableRxState,
};
use noble_embed::stage1_store_boot::{
    admit_stage1_tcb_kernel, Stage1CallArgs, Stage1DispatchPolicy, Stage1SealedExec4ArgPort,
    Stage1TcbRole, E_STAGE1_TCB_IO_MUTATED, E_STAGE1_TCB_SEAL_STATE_INVALID,
};
use noble_embed::EmbedError;
use noble_execd::cap_trampoline::{
    CapEffectOp, CapGrantTable, CapStepOutcome, CapabilityHost, GrantedCapHandle, CAP_OP_ALL_BITS,
    CAP_OP_READ_BIT, CAP_OP_SEAL_STAGE1_BIT, CAP_OP_STAT_BIT, CAP_OP_WRITE_OUT_BIT,
    E_CAP_PERMISSION_DENIED, KERNEL_OP_STEP, SHELL_CTX_BYTES, SHELL_IO_BYTES,
};
use noble_execd::cap_trampoline_npkg::{
    admit_stage0_shell_step_kernel, run_stage0_admitted_shell_step, Stage0AdmittedShellStepKernel,
    CAP_SHELL_STEP_SYMBOL, E_CAP_NPKG_SYMBOL_MISMATCH,
};
use noble_execd::error::Failure;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
    E_NPKG_V3_CODE_BINDING_MISMATCH,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::ports::{
    ExecMemoryError, ExecMemoryPort, ExecRegionId, SealedExecRegion, WxPageState,
};
use noble_verify_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

static TEMP_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

const VERB_STORE_READ: u8 = 1;
const VERB_STORE_STATUS: u8 = 2;
const VERB_STAGE1_DISPATCH: u8 = 3;
const VERB_EMIT_REPORT: u8 = 4;

const CAP_SHELL_LEAN_CODE_DEF: &str = "CapShellNpkg.capShellCode";
const CAP_SHELL_LEAN_PRED_NAME: &str = "CapShellNpkg.capShellX86PicRetSafe";
const CAP_SHELL_LEAN_TARGET_ROOT: &str = "CapShellNpkg.cap_shell_x86_pic_ret_safe";

const CAP_SHELL_LEAN_BASE_SRC: &str = r#"
def capShellBaseChunkEndsRet : List UInt8 → Bool
  | [] => false
  | [b] => b == 0xC3
  | _ :: rest => capShellBaseChunkEndsRet rest

def capShellBaseAnchor : List (List UInt8) → Bool
  | [] => false
  | [c] => capShellBaseChunkEndsRet c
  | c :: rest =>
    match c with
    | [] => false
    | _ :: _ => capShellBaseAnchor rest

theorem cap_shell_base_anchor_thm : capShellBaseAnchor [[0x55], [0xC3]] = true := by rfl
"#;

const CAP_SHELL_LEAN_SEM_SRC: &str = r#"
namespace CapShellNpkg

def chunkEndsRet : List UInt8 → Bool
  | [] => false
  | [b] => b == 0xC3
  | _ :: rest => chunkEndsRet rest

def capShellX86PicRetSafe : List (List UInt8) → Bool
  | [] => false
  | [c] => chunkEndsRet c
  | c :: rest =>
    match c with
    | [] => false
    | _ :: _ => capShellX86PicRetSafe rest

"#;

/// Hosted W^X native x86-64 4-arg StoreWorld executor C runner.
///
/// Maps code into a `PROT_NONE`-bracketed `mmap(RW) -> 0xCC fill -> memcpy -> mprotect(R|X)`
/// page, `%ctx` into a `PROT_NONE`-bracketed `PROT_READ | PROT_WRITE` page, and `%io` into a
/// `PROT_NONE`-bracketed hardware read-only `PROT_READ` page so any unauthorized write to `%io`
/// traps immediately in silicon.
const NATIVE_X86_RUNNER_C_SRC: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*sw4_fn)(uint8_t *, uint8_t *, int64_t, int64_t);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_pages;
    size_t total;
} GuardedMap;

static int read_exact(void *dst, size_t n) {
    uint8_t *p = (uint8_t *)dst;
    size_t got = 0;
    while (got < n) {
        ssize_t r = read(STDIN_FILENO, p + got, n - got);
        if (r <= 0) return -1;
        got += (size_t)r;
    }
    return 0;
}

static int write_exact(const void *src, size_t n) {
    const uint8_t *p = (const uint8_t *)src;
    size_t sent = 0;
    while (sent < n) {
        ssize_t w = write(STDOUT_FILENO, p + sent, n - sent);
        if (w <= 0) return -1;
        sent += (size_t)w;
    }
    return 0;
}

static GuardedMap alloc_guarded_rw(size_t byte_len) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    if (page < 4096) page = 4096;
    size_t data_pages = ((byte_len + page - 1) / page) * page;
    if (data_pages == 0) data_pages = page;
    size_t total = page + data_pages + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMap g = { b, b + page, data_pages, total };
    return g;
}

int main(void) {
    uint64_t hdr[5];
    if (read_exact(hdr, sizeof(hdr)) != 0) {
        fprintf(stderr, "failed reading runner header\n");
        return 3;
    }
    uint64_t code_len = hdr[0];
    uint64_t ctx_len = hdr[1];
    uint64_t io_len = hdr[2];
    int64_t op = (int64_t)hdr[3];
    int64_t arg = (int64_t)hdr[4];
    if (code_len == 0 || code_len > 262144 || ctx_len > 65536 || io_len > 65536) {
        fprintf(stderr, "invalid runner lengths\n");
        return 4;
    }

    GuardedMap code_m = alloc_guarded_rw((size_t)code_len);
    memset(code_m.data, 0xCC, code_m.data_pages);
    if (read_exact(code_m.data, (size_t)code_len) != 0) return 5;
    if (mprotect(code_m.data, code_m.data_pages, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect rx");
        return 6;
    }

    GuardedMap ctx_m = alloc_guarded_rw((size_t)ctx_len);
    if (ctx_len > 0 && read_exact(ctx_m.data, (size_t)ctx_len) != 0) return 7;

    GuardedMap io_m = alloc_guarded_rw((size_t)io_len);
    if (io_len > 0 && read_exact(io_m.data, (size_t)io_len) != 0) return 8;
    if (mprotect(io_m.data, io_m.data_pages, PROT_READ) != 0) {
        perror("mprotect ro io");
        return 9;
    }

    sw4_fn fn = (sw4_fn)(uintptr_t)code_m.data;
    int64_t rc = fn(ctx_m.data, io_m.data, op, arg);

    if (write_exact(&rc, sizeof(rc)) != 0) return 10;
    if (ctx_len > 0 && write_exact(ctx_m.data, (size_t)ctx_len) != 0) return 11;
    if (io_len > 0 && write_exact(io_m.data, (size_t)io_len) != 0) return 12;

    munmap(io_m.base, io_m.total);
    munmap(ctx_m.base, ctx_m.total);
    munmap(code_m.base, code_m.total);
    return 0;
}
"#;

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        let seq = TEMP_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("{prefix}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn find_lean_and_export_bins() -> (PathBuf, PathBuf) {
    let mut dirs = Vec::new();
    if let Some(d) = env::var_os("NOBLE_LEAN_BIN_DIR") {
        if !d.is_empty() {
            dirs.push(PathBuf::from(d));
        }
    }
    if let Some(d) = env::var_os("NOBLE_TOOLCHAIN_DIR") {
        if !d.is_empty() {
            let root = PathBuf::from(d);
            dirs.push(root.join("bin"));
            dirs.push(root);
        }
    }
    if let Some(p) = env::var_os("PATH") {
        dirs.extend(env::split_paths(&p));
    }
    for dir in dirs {
        let lean = dir.join("lean");
        let exp = dir.join("leanexport");
        if lean.is_file() && exp.is_file() {
            return (lean, exp);
        }
    }
    panic!("pinned Lean 4.35 `lean` and `leanexport` not found on NOBLE_LEAN_BIN_DIR or PATH");
}

fn resolve_cc() -> String {
    for key in ["NOBLE_CLANG", "NOBLE_HOST_CC", "CC"] {
        if let Ok(val) = env::var(key) {
            if !val.is_empty()
                && (Path::new(&val).is_file()
                    || Command::new(&val).arg("--version").output().is_ok())
            {
                return val;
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

fn run_noble_lower(root: &Path, args: &[&str]) -> std::process::Output {
    if let Ok(target_dir) = env::var("CARGO_TARGET_DIR") {
        let prebuilt = PathBuf::from(target_dir).join("debug/noble-lower");
        if prebuilt.is_file() {
            return Command::new(prebuilt)
                .args(args)
                .output()
                .expect("run prebuilt noble-lower");
        }
    }
    let root_prebuilt = root.join("target/debug/noble-lower");
    if root_prebuilt.is_file() {
        return Command::new(root_prebuilt)
            .args(args)
            .output()
            .expect("run workspace noble-lower");
    }
    let mut cmd = Command::new("cargo");
    cmd.arg("--offline")
        .arg("run")
        .arg("--manifest-path")
        .arg(root.join("Cargo.toml"))
        .args(["-p", "noble-lower", "--bin", "noble-lower", "--"])
        .args(args);
    cmd.output().expect("cargo run noble-lower")
}

fn native_x86_runner_bin() -> &'static Path {
    static RUNNER: OnceLock<PathBuf> = OnceLock::new();
    RUNNER
        .get_or_init(|| {
            let pid = std::process::id();
            let digest = blake3::hash(NATIVE_X86_RUNNER_C_SRC.as_bytes());
            let dir = env::temp_dir().join(format!(
                "noble-cap-trampoline-x86-runner-{pid}-{}",
                &digest.to_hex()[..12]
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).expect("create native x86 runner temp dir");
            let c_path = dir.join("runner.c");
            let bin_path = dir.join("runner");
            fs::write(&c_path, NATIVE_X86_RUNNER_C_SRC).expect("write runner.c");
            let cc = resolve_cc();
            let out = Command::new(&cc)
                .args(["-O2", "-Wall", "-Wextra"])
                .arg(&c_path)
                .arg("-o")
                .arg(&bin_path)
                .output()
                .unwrap_or_else(|e| panic!("spawn C compiler `{cc}`: {e}"));
            assert!(
                out.status.success(),
                "C compiler failed building native x86 runner:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            bin_path
        })
        .as_path()
}

fn format_flat_u8_list_for_lean(chunk: &[u8]) -> String {
    let mut s = String::with_capacity(chunk.len().saturating_mul(6).saturating_add(4));
    s.push('[');
    for (i, b) in chunk.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&format!("0x{b:02X}"));
    }
    s.push(']');
    s
}

fn format_chunked_u8_let_tails_for_lean(bytes: &[u8]) -> String {
    let chunks: Vec<&[u8]> = bytes.chunks(128).collect();
    let groups: Vec<&[&[u8]]> = chunks.chunks(16).collect();
    if groups.len() <= 1 {
        let mut out = String::from("[");
        for (ci, c) in chunks.iter().enumerate() {
            if ci > 0 {
                out.push_str(", ");
            }
            out.push_str(&format_flat_u8_list_for_lean(c));
        }
        out.push(']');
        return out;
    }

    let mut out = String::with_capacity(bytes.len().saturating_mul(7).saturating_add(512));
    for gi in (1..groups.len()).rev() {
        let tail_ref = if gi + 1 == groups.len() {
            "([] : List (List UInt8))".to_string()
        } else {
            format!("t{}", gi + 1)
        };
        out.push_str(&format!("  let t{gi} : List (List UInt8) :=\n    "));
        for c in groups[gi] {
            out.push_str(&format_flat_u8_list_for_lean(c));
            out.push_str(" :: ");
        }
        out.push_str(&tail_ref);
        out.push('\n');
    }
    out.push_str("  ");
    for c in groups[0] {
        out.push_str(&format_flat_u8_list_for_lean(c));
        out.push_str(" :: ");
    }
    out.push_str("t1");
    out
}

fn cap_shell_expected_stmt() -> OptionBNoStdExprAst {
    let c = |n: &str| OptionBNoStdExprAst::Const(String::from(n));
    OptionBNoStdExprAst::app_chain(
        c("Eq"),
        vec![
            c("Bool"),
            OptionBNoStdExprAst::app(c(CAP_SHELL_LEAN_PRED_NAME), c(CAP_SHELL_LEAN_CODE_DEF)),
            c("Bool.true"),
        ],
    )
}

fn compile_and_export_lean(
    lean_bin: &Path,
    leanexport_bin: &Path,
    work_dir: &Path,
    module_name: &str,
    src: &str,
    roots: &[&str],
) -> String {
    let lean_path = work_dir.join(format!("{module_name}.lean"));
    let olean_path = work_dir.join(format!("{module_name}.olean"));
    fs::write(&lean_path, src).expect("write Lean module");

    let lean_dir = lean_bin.parent().expect("lean parent dir");
    let combined_path = format!(
        "{}:{}",
        lean_dir.display(),
        env::var("PATH").unwrap_or_default()
    );

    let compile_out = Command::new(lean_bin)
        .env("PATH", &combined_path)
        .env("LEAN_PATH", work_dir)
        .arg("-R")
        .arg(work_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .output()
        .expect("spawn Lean 4.35");
    assert!(
        compile_out.status.success(),
        "Lean 4.35 compile failed for `{module_name}`:\n{}\n{}",
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr)
    );

    let mut exp = Command::new(leanexport_bin);
    exp.env("PATH", &combined_path)
        .env("LEAN_PATH", work_dir)
        .arg(module_name)
        .arg("--");
    for r in roots {
        exp.arg(r);
    }
    let exp_out = exp.output().expect("spawn leanexport");
    assert!(
        exp_out.status.success(),
        "leanexport failed for `{module_name}`:\n{}",
        String::from_utf8_lossy(&exp_out.stderr)
    );
    String::from_utf8(exp_out.stdout).expect("leanexport stdout utf8")
}

struct CompiledVariant {
    label: &'static str,
    ssa_blake3: String,
    exec_bytes: Vec<u8>,
    elf_bytes: Vec<u8>,
    stack_bound_bytes: u32,
}

fn compile_shell_variants(root: &Path) -> (CompiledVariant, CompiledVariant) {
    let tmp = TempDirGuard::new("noble-cap-shell-npkg-compile");
    let nssa_path = root.join("kernels/os/noble_cap_shell_step.nssa");
    assert!(
        nssa_path.is_file(),
        "missing kernel: {}",
        nssa_path.display()
    );
    let nssa_s = nssa_path.to_str().expect("utf8 nssa path");

    let super_bin = tmp.path().join("superopt.bin");
    let super_elf = tmp.path().join("superopt.so");
    let reg_bin = tmp.path().join("regalloc.bin");
    let reg_elf = tmp.path().join("regalloc.so");

    let out_super = run_noble_lower(
        root,
        &[
            "compile-store-world-superopt",
            "--ssa",
            nssa_s,
            "--out-bin",
            super_bin.to_str().expect("utf8 super bin"),
            "--out-elf",
            super_elf.to_str().expect("utf8 super elf"),
        ],
    );
    assert!(
        out_super.status.success(),
        "compile-store-world-superopt failed:\n{}\n{}",
        String::from_utf8_lossy(&out_super.stdout),
        String::from_utf8_lossy(&out_super.stderr)
    );
    let super_json: serde_json::Value =
        serde_json::from_slice(&out_super.stdout).expect("parse superopt json");
    assert_eq!(super_json["fn_name"].as_str(), Some(CAP_SHELL_STEP_SYMBOL));
    let super_ssa = super_json["ssa_blake3"]
        .as_str()
        .expect("superopt ssa_blake3")
        .to_string();
    assert_eq!(super_ssa.len(), 64);
    let super_stack = u32::try_from(
        super_json["static_stack_bound_bytes"]
            .as_u64()
            .expect("superopt static_stack_bound_bytes"),
    )
    .expect("superopt stack fits u32");
    let super_exec = fs::read(&super_bin).expect("read superopt.bin");
    let super_elf_bytes = fs::read(&super_elf).expect("read superopt.so");
    assert!(!super_exec.is_empty());
    assert_eq!(super_exec.last().copied(), Some(0xC3));
    assert_eq!(&super_elf_bytes[0..4], b"\x7fELF");

    let out_reg = run_noble_lower(
        root,
        &[
            "compile-store-world-regalloc",
            "--ssa",
            nssa_s,
            "--out-bin",
            reg_bin.to_str().expect("utf8 reg bin"),
            "--out-elf",
            reg_elf.to_str().expect("utf8 reg elf"),
        ],
    );
    assert!(
        out_reg.status.success(),
        "compile-store-world-regalloc failed:\n{}\n{}",
        String::from_utf8_lossy(&out_reg.stdout),
        String::from_utf8_lossy(&out_reg.stderr)
    );
    let reg_json: serde_json::Value =
        serde_json::from_slice(&out_reg.stdout).expect("parse regalloc json");
    let reg_ssa = reg_json["ssa_blake3"]
        .as_str()
        .expect("regalloc ssa_blake3")
        .to_string();
    assert_eq!(
        reg_ssa, super_ssa,
        "superopt and regalloc must hash identical alpha-normalized ssa_blake3"
    );
    let reg_stack = u32::try_from(
        reg_json["static_stack_bound_bytes"]
            .as_u64()
            .expect("regalloc static_stack_bound_bytes"),
    )
    .expect("regalloc stack fits u32");
    let reg_exec = fs::read(&reg_bin).expect("read regalloc.bin");
    let reg_elf_bytes = fs::read(&reg_elf).expect("read regalloc.so");
    assert!(!reg_exec.is_empty());
    assert_eq!(reg_exec.last().copied(), Some(0xC3));
    assert_eq!(&reg_elf_bytes[0..4], b"\x7fELF");
    assert_ne!(
        super_exec, reg_exec,
        "superopt and regalloc x86-64 binaries must be distinct"
    );

    (
        CompiledVariant {
            label: "superopt",
            ssa_blake3: super_ssa,
            exec_bytes: super_exec,
            elf_bytes: super_elf_bytes,
            stack_bound_bytes: super_stack,
        },
        CompiledVariant {
            label: "regalloc",
            ssa_blake3: reg_ssa,
            exec_bytes: reg_exec,
            elf_bytes: reg_elf_bytes,
            stack_bound_bytes: reg_stack,
        },
    )
}

struct PackagedCapShellKernel {
    label: &'static str,
    ssa_blake3: String,
    exec_bytes: Vec<u8>,
    npkg_bytes: Vec<u8>,
    nld1_bytes: Vec<u8>,
}

struct CapShellNpkgFixture {
    checkpoint: BaseEnvCheckpoint,
    limits: KernelCheckLimits,
    meaning_pin: [u8; 32],
    superopt: PackagedCapShellKernel,
    regalloc: PackagedCapShellKernel,
    tampered_superopt_npkg: Vec<u8>,
    wrong_symbol_npkg: Vec<u8>,
}

impl CapShellNpkgFixture {
    fn get() -> &'static Self {
        static FIXTURE: OnceLock<CapShellNpkgFixture> = OnceLock::new();
        FIXTURE.get_or_init(Self::build)
    }

    fn policy_maps(
        &self,
        symbol_name: &str,
    ) -> (
        BTreeMap<(String, String), OptionBNoStdExprAst>,
        BTreeMap<(String, String), DeltaCodeBinding>,
    ) {
        let key = (
            String::from(NpkgCoreIsaProfile::X86_64Avx2.as_str()),
            String::from(symbol_name),
        );
        let mut stmts = BTreeMap::new();
        let mut bindings = BTreeMap::new();
        stmts.insert(key.clone(), cap_shell_expected_stmt());
        bindings.insert(
            key,
            DeltaCodeBinding {
                code_def: String::from(CAP_SHELL_LEAN_CODE_DEF),
                code_layout: ByteListLayout::ChunkedListU8,
                meaning_closure_blake3: self.meaning_pin,
            },
        );
        (stmts, bindings)
    }

    fn build() -> Self {
        let root = repo_root();
        let (superopt_v, regalloc_v) = compile_shell_variants(&root);
        let (lean_bin, leanexport_bin) = find_lean_and_export_bins();
        let work_guard = TempDirGuard::new("noble-cap-shell-npkg-lean");
        let work_dir = work_guard.path();

        let limits = KernelCheckLimits {
            max_steps: 50_000_000,
            max_depth: 4096,
            max_expr_nodes: 4_000_000,
            max_decls: 100_000,
        };

        let base_ndjson = compile_and_export_lean(
            &lean_bin,
            &leanexport_bin,
            work_dir,
            "CapShellBase",
            CAP_SHELL_LEAN_BASE_SRC,
            &["capShellBaseAnchor", "cap_shell_base_anchor_thm"],
        );
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint CapShellBase");

        let spec_src = format!(
            "import CapShellBase\n\
             {CAP_SHELL_LEAN_SEM_SRC}\
             def capShellCode : List (List UInt8) := []\n\
             end CapShellNpkg\n"
        );
        let spec_ndjson = compile_and_export_lean(
            &lean_bin,
            &leanexport_bin,
            work_dir,
            "CapShellSpec",
            &spec_src,
            &[CAP_SHELL_LEAN_PRED_NAME, CAP_SHELL_LEAN_CODE_DEF],
        );
        let spec_nld1 = encode_delta_from_text_export(
            &spec_ndjson,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .expect("encode CapShellSpec NLD1");
        let meaning_pin = derive_delta_meaning_closure_blake3(
            &checkpoint,
            &spec_nld1,
            &cap_shell_expected_stmt(),
            CAP_SHELL_LEAN_CODE_DEF,
            ByteListLayout::ChunkedListU8,
            limits,
        )
        .expect("derive cap shell consumer meaning pin");

        let super_elf_copy = superopt_v.elf_bytes.clone();
        let super_stack = superopt_v.stack_bound_bytes;

        let specs = [
            ("CapShellProofSuperopt", 0x71u8, superopt_v),
            ("CapShellProofRegalloc", 0x72u8, regalloc_v),
        ];

        let mut built: Vec<PackagedCapShellKernel> = std::thread::scope(|scope| {
            let handles: Vec<_> = specs
                .into_iter()
                .map(|(mod_name, tag, variant)| {
                    let lean_bin = &lean_bin;
                    let leanexport_bin = &leanexport_bin;
                    let checkpoint = &checkpoint;
                    scope.spawn(move || {
                        let proof_src = format!(
                            "import CapShellBase\n\
                             set_option maxRecDepth 65536\n\
                             set_option maxHeartbeats 8000000\n\
                             {CAP_SHELL_LEAN_SEM_SRC}\
                             noncomputable def capShellCode : List (List UInt8) :=\n\
                             {}\n\n\
                             theorem cap_shell_x86_pic_ret_safe : capShellX86PicRetSafe capShellCode = true := by rfl\n\
                             end CapShellNpkg\n",
                            format_chunked_u8_let_tails_for_lean(&variant.exec_bytes)
                        );
                        let proof_ndjson = compile_and_export_lean(
                            lean_bin,
                            leanexport_bin,
                            work_dir,
                            mod_name,
                            &proof_src,
                            &[CAP_SHELL_LEAN_TARGET_ROOT],
                        );
                        let nld1_bytes = encode_delta_from_text_export(
                            &proof_ndjson,
                            checkpoint.base_decl_names(),
                            checkpoint.closure_blake3(),
                        )
                        .unwrap_or_else(|e| panic!("encode NLD1 for {mod_name}: {e}"));
                        let syms = [NpkgV3BuildSymbol {
                            name: CAP_SHELL_STEP_SYMBOL,
                            exec_offset: 0,
                            size_bytes: u32::try_from(variant.exec_bytes.len())
                                .expect("exec len fits u32"),
                            stack_bound_bytes: variant.stack_bound_bytes,
                            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                            spec_id: [tag; 32],
                            target_root: CAP_SHELL_LEAN_TARGET_ROOT,
                            nld1_bytes: &nld1_bytes,
                        }];
                        let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
                            layout: NpkgFatLayoutMode::SingleIsa,
                            elf_kind: NpkgElfKind::Dyn,
                            spec_id: [tag; 32],
                            contract_id: [tag.wrapping_add(1); 32],
                            abi_id: [tag.wrapping_add(2); 32],
                            metadata_bytes: b"{\"kernel\":\"noble_cap_shell_step\"}",
                            exec_text_bytes: &variant.exec_bytes,
                            payload_bytes: &variant.elf_bytes,
                            witness_bytes: &[],
                            approval_bytes: &[],
                            symbols: &syms,
                        })
                        .unwrap_or_else(|e| panic!("build .npkg v3 for {mod_name}: {e}"));
                        PackagedCapShellKernel {
                            label: variant.label,
                            ssa_blake3: variant.ssa_blake3,
                            exec_bytes: variant.exec_bytes,
                            npkg_bytes,
                            nld1_bytes,
                        }
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("join Lean proof build thread"))
                .collect()
        });

        let regalloc = built.pop().expect("regalloc");
        let superopt = built.pop().expect("superopt");

        // Build a 1-bit code-tampered `.npkg` v3 carrying the original Lean proof (`nld1_bytes`)
        // with structurally consistent outer hashes AND matching tampered ELF `.text` bytes so
        // the tamper reaches Stage-0's code-binding check and MUST fail closed with
        // `E_NPKG_V3_CODE_BINDING_MISMATCH`.
        let mut tampered_exec = superopt.exec_bytes.clone();
        tampered_exec[0] ^= 0x01;
        let mut tampered_elf = super_elf_copy.clone();
        let elf_text_pos = tampered_elf
            .windows(superopt.exec_bytes.len())
            .position(|w| w == superopt.exec_bytes.as_slice())
            .expect("locate superopt exec_bytes inside ELF64 payload");
        tampered_elf[elf_text_pos] ^= 0x01;
        let tampered_syms = [NpkgV3BuildSymbol {
            name: CAP_SHELL_STEP_SYMBOL,
            exec_offset: 0,
            size_bytes: u32::try_from(tampered_exec.len()).expect("tampered len fits u32"),
            stack_bound_bytes: super_stack,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [0x73u8; 32],
            target_root: CAP_SHELL_LEAN_TARGET_ROOT,
            nld1_bytes: &superopt.nld1_bytes,
        }];
        let tampered_superopt_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x73u8; 32],
            contract_id: [0x74u8; 32],
            abi_id: [0x75u8; 32],
            metadata_bytes: b"{\"kernel\":\"noble_cap_shell_step_tampered\"}",
            exec_text_bytes: &tampered_exec,
            payload_bytes: &tampered_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &tampered_syms,
        })
        .expect("build 1-bit code-tampered .npkg v3");

        // Build a valid `.npkg` v3 exporting a different symbol name to verify symbol binding.
        let wrong_syms = [NpkgV3BuildSymbol {
            name: "unrelated_stage1_kernel_exec",
            exec_offset: 0,
            size_bytes: u32::try_from(superopt.exec_bytes.len()).expect("len fits u32"),
            stack_bound_bytes: super_stack,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [0x76u8; 32],
            target_root: CAP_SHELL_LEAN_TARGET_ROOT,
            nld1_bytes: &superopt.nld1_bytes,
        }];
        let wrong_symbol_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x76u8; 32],
            contract_id: [0x77u8; 32],
            abi_id: [0x78u8; 32],
            metadata_bytes: b"{\"kernel\":\"wrong_symbol\"}",
            exec_text_bytes: &superopt.exec_bytes,
            payload_bytes: &super_elf_copy,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &wrong_syms,
        })
        .expect("build wrong-symbol .npkg v3");

        Self {
            checkpoint,
            limits,
            meaning_pin,
            superopt,
            regalloc,
            tampered_superopt_npkg,
            wrong_symbol_npkg,
        }
    }
}

/// Live native x86-64 sealed RX execution port backed by [`RevocableInMemoryExecPort`] and
/// the `PROT_NONE`-guarded W^X native x86-64 runner (with hardware `PROT_READ` `%io`).
#[derive(Debug)]
struct NativeX86CapShellPort {
    inner: RevocableInMemoryExecPort,
}

impl NativeX86CapShellPort {
    const fn new(max_total_bytes: usize) -> Self {
        Self {
            inner: RevocableInMemoryExecPort::new(max_total_bytes),
        }
    }

    fn active_rx_region_count(&self) -> usize {
        self.inner.active_rx_region_count()
    }

    fn revocable_state(&self, id: ExecRegionId) -> Option<RevocableRxState> {
        self.inner.revocable_state(id)
    }
}

impl ExecMemoryPort for NativeX86CapShellPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        self.inner.alloc_rw_pages(byte_len)
    }

    fn write_code(
        &mut self,
        region: ExecRegionId,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ExecMemoryError> {
        self.inner.write_code(region, offset, bytes)
    }

    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError> {
        self.inner.seal_rx_and_flush(region)
    }

    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError> {
        self.inner.region_state(region)
    }
}

impl RevocableExecMemoryPort for NativeX86CapShellPort {
    fn revoke_rx_region(&mut self, region: SealedExecRegion) -> Result<(), ExecMemoryError> {
        self.inner.revoke_rx_region(region)
    }

    fn active_rx_region_count(&self) -> usize {
        self.inner.active_rx_region_count()
    }
}

impl Stage1SealedExec4ArgPort for NativeX86CapShellPort {
    fn invoke_sealed_4arg(
        &self,
        region: SealedExecRegion,
        symbol_offset: usize,
        symbol_size: usize,
        args: &mut Stage1CallArgs<'_>,
    ) -> Result<i64, EmbedError> {
        let bytes = self
            .inner
            .read_sealed_bytes(region.region_id())
            .map_err(|e| EmbedError::new(e.code, e.message))?;
        if *blake3::hash(bytes).as_bytes() != region.code_blake3() {
            return Err(EmbedError::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "sealed RX region digest mismatch at live dispatch time",
            ));
        }
        let end = symbol_offset.checked_add(symbol_size).ok_or_else(|| {
            EmbedError::new("E_STAGE1_TCB_SYMBOL_OOB", "symbol dispatch range overflow")
        })?;
        let code_slice = bytes.get(symbol_offset..end).ok_or_else(|| {
            EmbedError::new("E_STAGE1_TCB_SYMBOL_OOB", "symbol slice out of bounds")
        })?;

        let runner = native_x86_runner_bin();
        let mut child = Command::new(runner)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| {
                EmbedError::new(
                    "E_STAGE1_NATIVE_EXEC_SPAWN",
                    format!("spawn native x86 runner failed: {e}"),
                )
            })?;

        {
            let mut stdin = child.stdin.take().expect("piped stdin");
            let code_len_u64 = u64::try_from(code_slice.len()).expect("code len u64");
            let ctx_len_u64 = u64::try_from(args.buf0.len()).expect("ctx len u64");
            let io_len_u64 = u64::try_from(args.buf1.len()).expect("io len u64");
            stdin
                .write_all(&code_len_u64.to_le_bytes())
                .expect("write code_len");
            stdin
                .write_all(&ctx_len_u64.to_le_bytes())
                .expect("write ctx_len");
            stdin
                .write_all(&io_len_u64.to_le_bytes())
                .expect("write io_len");
            stdin.write_all(&args.op.to_le_bytes()).expect("write op");
            stdin.write_all(&args.arg.to_le_bytes()).expect("write arg");
            stdin.write_all(code_slice).expect("write code bytes");
            stdin.write_all(args.buf0).expect("write ctx bytes");
            stdin.write_all(args.buf1).expect("write io bytes");
        }

        let mut stdout = child.stdout.take().expect("piped stdout");
        let mut rc_buf = [0u8; 8];
        let read_rc_ok = stdout.read_exact(&mut rc_buf).is_ok();
        let mut out_ctx = vec![0u8; args.buf0.len()];
        let mut out_io = vec![0u8; args.buf1.len()];
        let read_ctx_ok = read_rc_ok && stdout.read_exact(&mut out_ctx).is_ok();
        let read_io_ok = read_ctx_ok && stdout.read_exact(&mut out_io).is_ok();

        let status = child.wait_with_output().expect("wait native x86 runner");
        if !status.status.success() || !read_io_ok {
            return Err(EmbedError::new(
                "E_STAGE1_NATIVE_EXEC_TRAP",
                format!(
                    "native x86-64 execution failed ({}): {}",
                    status.status,
                    String::from_utf8_lossy(&status.stderr)
                ),
            ));
        }

        args.buf0.copy_from_slice(&out_ctx);
        args.buf1.copy_from_slice(&out_io);
        Ok(i64::from_le_bytes(rc_buf))
    }
}

/// Negative-control port wrapper that intentionally mutates `%io[0]` after execution.
struct MutatingIoPort {
    inner: NativeX86CapShellPort,
}

impl ExecMemoryPort for MutatingIoPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        self.inner.alloc_rw_pages(byte_len)
    }

    fn write_code(
        &mut self,
        region: ExecRegionId,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ExecMemoryError> {
        self.inner.write_code(region, offset, bytes)
    }

    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError> {
        self.inner.seal_rx_and_flush(region)
    }

    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError> {
        self.inner.region_state(region)
    }
}

impl Stage1SealedExec4ArgPort for MutatingIoPort {
    fn invoke_sealed_4arg(
        &self,
        region: SealedExecRegion,
        symbol_offset: usize,
        symbol_size: usize,
        args: &mut Stage1CallArgs<'_>,
    ) -> Result<i64, EmbedError> {
        let rc = self
            .inner
            .invoke_sealed_4arg(region, symbol_offset, symbol_size, args)?;
        args.buf1[0] ^= 0xFF;
        Ok(rc)
    }
}

struct InMemoryCapHost {
    store: BTreeMap<Vec<u8>, Vec<u8>>,
    reports: Vec<(u16, Vec<u8>)>,
    sealed: Vec<(u16, Vec<u8>)>,
    call_count: usize,
}

impl InMemoryCapHost {
    fn new() -> Self {
        let mut store = BTreeMap::new();
        store.insert(
            b"store/manifest.json".to_vec(),
            b"{\"tier\":\"T1_NATIVE_BYTES\"}".to_vec(),
        );
        store.insert(
            b"pkgs/stage1.npkg".to_vec(),
            b"NPKG-STAGE1-PAYLOAD".to_vec(),
        );
        Self {
            store,
            reports: Vec::new(),
            sealed: Vec::new(),
            call_count: 0,
        }
    }
}

impl CapabilityHost for InMemoryCapHost {
    fn cap_read(&mut self, cap: &GrantedCapHandle, key: &[u8]) -> Result<Vec<u8>, Failure> {
        assert!(cap.permits(CapEffectOp::CapRead));
        self.call_count += 1;
        self.store
            .get(key)
            .cloned()
            .ok_or_else(|| Failure::new("E_HOST_NOT_FOUND", "key not found"))
    }

    fn cap_write_out(&mut self, cap: &GrantedCapHandle, payload: &[u8]) -> Result<usize, Failure> {
        assert!(cap.permits(CapEffectOp::CapWriteOut));
        self.call_count += 1;
        self.reports.push((cap.slot(), payload.to_vec()));
        Ok(payload.len())
    }

    fn cap_stat(&mut self, cap: &GrantedCapHandle, key: &[u8]) -> Result<u64, Failure> {
        assert!(cap.permits(CapEffectOp::CapStat));
        self.call_count += 1;
        let val = self
            .store
            .get(key)
            .ok_or_else(|| Failure::new("E_HOST_NOT_FOUND", "key not found"))?;
        Ok(u64::try_from(val.len()).expect("len fits u64"))
    }

    fn cap_seal_stage1(&mut self, cap: &GrantedCapHandle, key: &[u8]) -> Result<[u8; 32], Failure> {
        assert!(cap.permits(CapEffectOp::CapSealStage1));
        self.call_count += 1;
        self.sealed.push((cap.slot(), key.to_vec()));
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"noble-stage1-seal/v1");
        hasher.update(&cap.slot().to_le_bytes());
        hasher.update(key);
        Ok(*hasher.finalize().as_bytes())
    }
}

fn encode_frame(verb: u8, cap_slot: u16, path: &[u8]) -> ([u8; SHELL_IO_BYTES], i64) {
    let mut io = [0u8; SHELL_IO_BYTES];
    io[0] = verb;
    io[1..3].copy_from_slice(&cap_slot.to_le_bytes());
    io[3] = u8::try_from(path.len()).expect("path len fits u8");
    io[4..4 + path.len()].copy_from_slice(path);
    (
        io,
        i64::try_from(4 + path.len()).expect("frame len fits i64"),
    )
}

fn pinned_auth(npkg: &[u8]) -> NpkgV3Auth<'static> {
    let st = verify_npkg_v3_structural_bytes(npkg).expect("structural v3");
    NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*st.spec_id()),
        expected_exec_text_blake3: Some(*st.exec_text_blake3()),
        expected_artifact_blake3: Some(*st.artifact_blake3()),
    }
}

fn admit_shell_pkg<P: Stage1SealedExec4ArgPort>(
    fx: &CapShellNpkgFixture,
    port: &mut P,
    npkg_bytes: &[u8],
) -> Result<noble_embed::stage1_store_boot::Stage1AdmittedKernelHandle, Failure> {
    let auth = pinned_auth(npkg_bytes);
    let (stmts, bindings) = fx.policy_maps(CAP_SHELL_STEP_SYMBOL);
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    admit_stage0_shell_step_kernel(
        port,
        Stage1TcbRole::CicPolicyGate,
        npkg_bytes,
        &auth,
        &policy,
    )
}

#[test]
fn stage0_admitted_npkg_v3_noble_cap_shell_step_runs_live_through_trampoline() {
    let fx = CapShellNpkgFixture::get();
    assert_eq!(fx.superopt.ssa_blake3, fx.regalloc.ssa_blake3);
    assert_ne!(fx.superopt.exec_bytes, fx.regalloc.exec_bytes);

    let mut grants = CapGrantTable::empty();
    grants.grant(1, CAP_OP_READ_BIT).expect("grant read slot 1");
    grants
        .grant(2, CAP_OP_STAT_BIT)
        .expect("grant status slot 2");
    grants
        .grant(0x0105, CAP_OP_SEAL_STAGE1_BIT)
        .expect("grant stage1 slot 0x0105");
    grants
        .grant(4, CAP_OP_WRITE_OUT_BIT)
        .expect("grant report slot 4");

    let mut ctx_snapshots_per_variant: Vec<Vec<[u8; SHELL_CTX_BYTES]>> = Vec::new();

    for pkg in [&fx.superopt, &fx.regalloc] {
        let mut port = NativeX86CapShellPort::new(256 * 1024);
        let handle = admit_shell_pkg(fx, &mut port, &pkg.npkg_bytes)
            .unwrap_or_else(|e| panic!("Stage-0 admission failed for {}: {e}", pkg.label));
        assert_eq!(handle.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
        assert!(!handle.policy().allows_rust_fallback());
        assert_eq!(handle.symbol_name(), CAP_SHELL_STEP_SYMBOL);
        assert_eq!(handle.verus_genesis_witness_count(), 1);
        assert_eq!(port.active_rx_region_count(), 1);

        let mut kernel = Stage0AdmittedShellStepKernel::from_stage0_handle(handle, &port)
            .expect("wrap Stage-0 handle");
        assert_eq!(kernel.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
        let mut host = InMemoryCapHost::new();
        let mut snapshots = Vec::new();

        // 1. StoreRead -> CapRead
        let mut ctx = [0xAAu8; SHELL_CTX_BYTES];
        let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"store/manifest.json");
        let out = run_stage0_admitted_shell_step(
            &mut kernel,
            &mut host,
            &grants,
            &mut ctx,
            &io,
            KERNEL_OP_STEP,
            in_len,
        )
        .expect("StoreRead succeeds live from .npkg v3");
        assert_eq!(
            out,
            CapStepOutcome::Read {
                slot: 1,
                data: b"{\"tier\":\"T1_NATIVE_BYTES\"}".to_vec(),
            }
        );
        assert!(ctx[24 + b"store/manifest.json".len()..88]
            .iter()
            .all(|&b| b == 0));
        snapshots.push(ctx);

        // 2. StoreStatus -> CapStat
        ctx.fill(0xAA);
        let (io, in_len) = encode_frame(VERB_STORE_STATUS, 2, b"pkgs/stage1.npkg");
        let out = run_stage0_admitted_shell_step(
            &mut kernel,
            &mut host,
            &grants,
            &mut ctx,
            &io,
            KERNEL_OP_STEP,
            in_len,
        )
        .expect("StoreStatus succeeds live from .npkg v3");
        assert_eq!(
            out,
            CapStepOutcome::Stat {
                slot: 2,
                byte_len: 19,
            }
        );
        snapshots.push(ctx);

        // 3. Stage1Dispatch -> CapSealStage1 (16-bit LE slot 0x0105)
        ctx.fill(0xAA);
        let (io, in_len) = encode_frame(VERB_STAGE1_DISPATCH, 0x0105, b"pkgs/stage1.npkg");
        let out = run_stage0_admitted_shell_step(
            &mut kernel,
            &mut host,
            &grants,
            &mut ctx,
            &io,
            KERNEL_OP_STEP,
            in_len,
        )
        .expect("Stage1Dispatch succeeds live from .npkg v3");
        let mut expected_hasher = blake3::Hasher::new();
        expected_hasher.update(b"noble-stage1-seal/v1");
        expected_hasher.update(&0x0105u16.to_le_bytes());
        expected_hasher.update(b"pkgs/stage1.npkg");
        assert_eq!(
            out,
            CapStepOutcome::SealedStage1 {
                slot: 0x0105,
                digest: *expected_hasher.finalize().as_bytes(),
            }
        );
        assert_eq!(host.sealed, vec![(0x0105, b"pkgs/stage1.npkg".to_vec())]);
        snapshots.push(ctx);

        // 4. EmitReport -> CapWriteOut (max 64-byte payload)
        ctx.fill(0xAA);
        let max_payload = [b'R'; 64];
        let (io, in_len) = encode_frame(VERB_EMIT_REPORT, 4, &max_payload);
        let out = run_stage0_admitted_shell_step(
            &mut kernel,
            &mut host,
            &grants,
            &mut ctx,
            &io,
            KERNEL_OP_STEP,
            in_len,
        )
        .expect("EmitReport succeeds live from .npkg v3");
        assert_eq!(
            out,
            CapStepOutcome::WroteOut {
                slot: 4,
                bytes_written: 64,
            }
        );
        assert_eq!(host.reports, vec![(4, max_payload.to_vec())]);
        snapshots.push(ctx);

        // 5. Empty EmitReport succeeds cleanly.
        ctx.fill(0xAA);
        let (io, in_len) = encode_frame(VERB_EMIT_REPORT, 4, b"");
        let out = run_stage0_admitted_shell_step(
            &mut kernel,
            &mut host,
            &grants,
            &mut ctx,
            &io,
            KERNEL_OP_STEP,
            in_len,
        )
        .expect("empty EmitReport succeeds live from .npkg v3");
        assert_eq!(
            out,
            CapStepOutcome::WroteOut {
                slot: 4,
                bytes_written: 0,
            }
        );
        assert_eq!(host.call_count, 5);
        snapshots.push(ctx);

        let handle = kernel.into_handle();
        let region = handle.sealed_region();
        port.revoke_rx_region(region)
            .expect("revoke sealed RX region cleanly");
        assert_eq!(
            port.revocable_state(region.region_id()),
            Some(RevocableRxState::GuardUnmapped)
        );
        assert_eq!(port.active_rx_region_count(), 0);

        ctx_snapshots_per_variant.push(snapshots);
    }

    assert_eq!(
        ctx_snapshots_per_variant[0], ctx_snapshots_per_variant[1],
        "superopt and regalloc .npkg v3 runs must produce bit-identical %ctx across all ops"
    );
}

#[test]
fn stage0_npkg_v3_cap_trampoline_adversarial_confinement_and_tamper_refusal() {
    let fx = CapShellNpkgFixture::get();

    let mut grants = CapGrantTable::empty();
    grants
        .grant(1, CAP_OP_ALL_BITS)
        .expect("grant all ops on slot 1");
    grants
        .grant(2, CAP_OP_READ_BIT)
        .expect("grant read-only on slot 2");

    // 1. Live adversarial confinement across BOTH superopt and regalloc `.npkg` v3 variants.
    for pkg in [&fx.superopt, &fx.regalloc] {
        let mut port = NativeX86CapShellPort::new(256 * 1024);
        let handle = admit_shell_pkg(fx, &mut port, &pkg.npkg_bytes)
            .unwrap_or_else(|e| panic!("Stage-0 admission failed for {}: {e}", pkg.label));
        let mut kernel = Stage0AdmittedShellStepKernel::from_stage0_handle(handle, &port)
            .expect("wrap Stage-0 handle");
        let mut host = InMemoryCapHost::new();

        for (verb, path, expected_rc, label) in [
            (
                VERB_STORE_READ,
                b"../etc/passwd".as_slice(),
                -3i64,
                "traversal",
            ),
            (
                VERB_STORE_READ,
                b"/etc/shadow".as_slice(),
                -3i64,
                "absolute path",
            ),
            (
                VERB_STORE_READ,
                b"ok\0hidden".as_slice(),
                -3i64,
                "NUL injection",
            ),
            (
                99u8,
                b"store/manifest.json".as_slice(),
                -2i64,
                "unknown verb 99",
            ),
        ] {
            let mut ctx = [0xAAu8; SHELL_CTX_BYTES];
            let (io, in_len) = encode_frame(verb, 1, path);
            let out = run_stage0_admitted_shell_step(
                &mut kernel,
                &mut host,
                &grants,
                &mut ctx,
                &io,
                KERNEL_OP_STEP,
                in_len,
            )
            .unwrap_or_else(|e| panic!("kernel must deny {label} cleanly: {e}"));
            assert_eq!(
                out,
                CapStepOutcome::Denied {
                    kernel_rc: expected_rc,
                    effect_op: CapEffectOp::DenyForbidden,
                },
                "{} failed adversarial denial for {label}",
                pkg.label
            );
            assert!(ctx[24..88].iter().all(|&b| b == 0));
        }

        // Ungranted slot (99) -> E_CAP_PERMISSION_DENIED
        let mut ctx = [0xAAu8; SHELL_CTX_BYTES];
        let (io, in_len) = encode_frame(VERB_STORE_READ, 99, b"store/manifest.json");
        let err = run_stage0_admitted_shell_step(
            &mut kernel,
            &mut host,
            &grants,
            &mut ctx,
            &io,
            KERNEL_OP_STEP,
            in_len,
        )
        .expect_err("ungranted slot must fail closed");
        assert_eq!(err.code(), E_CAP_PERMISSION_DENIED);

        // Insufficient ops_mask (slot 2 has READ only) -> E_CAP_PERMISSION_DENIED
        for verb in [VERB_STORE_STATUS, VERB_STAGE1_DISPATCH, VERB_EMIT_REPORT] {
            ctx.fill(0xAA);
            let (io, in_len) = encode_frame(verb, 2, b"pkgs/stage1.npkg");
            let err = run_stage0_admitted_shell_step(
                &mut kernel,
                &mut host,
                &grants,
                &mut ctx,
                &io,
                KERNEL_OP_STEP,
                in_len,
            )
            .expect_err("insufficient ops_mask must fail closed");
            assert_eq!(err.code(), E_CAP_PERMISSION_DENIED);
        }

        assert_eq!(
            host.call_count, 0,
            "{}: adversarial confinement must invoke ZERO host capabilities",
            pkg.label
        );
    }

    // 2. 1-bit tamper of `.npkg` v3 code bytes MUST fail closed at Stage-0 admission with
    //    `E_NPKG_V3_CODE_BINDING_MISMATCH` BEFORE any page is ever mapped RX!
    let mut tamper_port = NativeX86CapShellPort::new(256 * 1024);
    let tamper_err = admit_shell_pkg(fx, &mut tamper_port, &fx.tampered_superopt_npkg)
        .expect_err("1-bit tampered .npkg v3 code bytes must fail closed");
    assert_eq!(tamper_err.code(), E_NPKG_V3_CODE_BINDING_MISMATCH);
    assert_eq!(
        tamper_port.active_rx_region_count(),
        0,
        "tampered .npkg v3 must never map or seal any RX page"
    );

    // 3. Read-only `%io` mutation negative control -> E_STAGE1_TCB_IO_MUTATED, 0 host calls.
    let mut mut_port = MutatingIoPort {
        inner: NativeX86CapShellPort::new(256 * 1024),
    };
    let mut_handle =
        admit_shell_pkg(fx, &mut mut_port, &fx.superopt.npkg_bytes).expect("admit for io mut test");
    let mut mut_kernel = Stage0AdmittedShellStepKernel::from_stage0_handle(mut_handle, &mut_port)
        .expect("wrap for io mut test");
    let mut mut_host = InMemoryCapHost::new();
    let mut ctx = [0xAAu8; SHELL_CTX_BYTES];
    let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"store/manifest.json");
    let io_err = run_stage0_admitted_shell_step(
        &mut mut_kernel,
        &mut mut_host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect_err("mutated %io must fail closed");
    assert_eq!(io_err.code(), E_STAGE1_TCB_IO_MUTATED);
    assert_eq!(mut_host.call_count, 0);
    assert!(ctx.iter().all(|&b| b == 0));

    // 4. Wrong-symbol Stage-0 handle MUST be rejected by `from_stage0_handle`.
    let mut wrong_port = NativeX86CapShellPort::new(256 * 1024);
    let wrong_auth = pinned_auth(&fx.wrong_symbol_npkg);
    let (wrong_stmts, wrong_bindings) = fx.policy_maps("unrelated_stage1_kernel_exec");
    let wrong_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &wrong_stmts,
        symbol_bindings: &wrong_bindings,
        limits: fx.limits,
    };
    let wrong_handle = admit_stage1_tcb_kernel(
        &mut wrong_port,
        Stage1TcbRole::CicPolicyGate,
        "unrelated_stage1_kernel_exec",
        &fx.wrong_symbol_npkg,
        &wrong_auth,
        &wrong_policy,
    )
    .expect("admit wrong-symbol fixture");
    let sym_err = Stage0AdmittedShellStepKernel::from_stage0_handle(wrong_handle, &wrong_port)
        .expect_err("wrong symbol must fail closed");
    assert_eq!(sym_err.code(), E_CAP_NPKG_SYMBOL_MISMATCH);

    // 5. Revoked RX region MUST be rejected by `from_stage0_handle`.
    let mut rev_port = NativeX86CapShellPort::new(256 * 1024);
    let rev_handle =
        admit_shell_pkg(fx, &mut rev_port, &fx.superopt.npkg_bytes).expect("admit for revoke test");
    rev_port
        .revoke_rx_region(rev_handle.sealed_region())
        .expect("revoke rx region");
    let rev_err = Stage0AdmittedShellStepKernel::from_stage0_handle(rev_handle, &rev_port)
        .expect_err("revoked RX region must fail closed");
    assert_eq!(rev_err.code(), E_STAGE1_TCB_SEAL_STATE_INVALID);
}
