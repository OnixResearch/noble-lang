#![forbid(unsafe_code)]
//! Live Stage-1 `.nssa` 16-Kernel TCB Admission Gate + Pure `.nssa` Agent Firewall + Pure `.nssa`
//! CAS Store-Routing & Subtyping Policy Kernel E2E Suite (`.npkg` v3, `StrictNpkgV3Only`, ZERO
//! Rust Fallback).
//!
//! Compiles ALL 16 Stage-1 `.nssa` TCB kernels (`tcb_npkg_v3_header_check`,
//! `tcb_nld1_header_check`, `tcb_cic_policy_gate`, `tcb_lms_envelope_gate`,
//! `tcb_nssa_definit_gate`, `tcb_elf_pvh_gate`, `tcb_wx_seal_gate`, `tcb_manifest_pin_gate`,
//! `tcb_linked_subsumption_gate`, `tcb_option_b_custody_gate`, `tcb_resource_bound_gate`,
//! `tcb_sandbox_policy_gate`, `tcb_wasm_t2_admit_gate`, `tcb_receipt_quorum_gate`,
//! `tcb_pilot_binding_gate`, `tcb_os_roles_gate`) PLUS
//! `kernels/os/noble_firewall_step.nssa` AND `kernels/os/noble_store_route_step.nssa` (`baseline`
//! AND `regalloc`) via `noble-lower` into real x86-64 machine bytes, packages each into a real
//! Lean-4.35-proved, code-bound `.npkg` v3 container, admits and RX-seals them strictly through
//! Stage 0 (`admit_stage1_tcb_kernel`), executes live admission, firewall, and CAS store-routing
//! evaluation on host x86-64 silicon inside `PROT_NONE`-bracketed W^X RX pages + hardware
//! `PROT_READ` `%io`, atomically W^X hot-swaps both `noble_firewall_step` and
//! `noble_store_route_step` (`baseline -> regalloc`, revoking displaced RX regions to
//! `GuardUnmapped`), and proves 1-bit RX code tamper refusals.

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
    admit_stage1_tcb_kernel, Stage1CallArgs, Stage1DispatchPolicy, Stage1LinkedSubsumptionInput,
    Stage1LmsEnvelopeInput, Stage1ManifestPinInput, Stage1NssaDefInitInput,
    Stage1OptionBCustodyInput, Stage1OsRolesInput, Stage1PilotBindingInput,
    Stage1ReceiptQuorumInput, Stage1ResourceBoundInput, Stage1SandboxPolicyInput,
    Stage1SealedExec4ArgPort, Stage1TcbRole, Stage1WasmT2AdmitInput, Stage1WxSealInput,
    E_STAGE1_TCB_IO_MUTATED, E_STAGE1_TCB_KERNEL_NOT_ADMITTED, E_STAGE1_TCB_SEAL_STATE_INVALID,
    STAGE1_LMS_ENVELOPE_MAGIC, STAGE1_MANIFEST_ISA_AARCH64, STAGE1_MANIFEST_ISA_X86_64,
    STAGE1_MANIFEST_PIN_SCHEMA_V2, STAGE1_NSSA_DEFINIT_MAGIC, STAGE1_OPTION_B_DEPTH_SPEC_VERIFIED,
    STAGE1_OPTION_B_NANODA_STACK_BYTES, STAGE1_OPTION_B_STMT_AUTHORITY_CONSUMER_OWNED,
    STAGE1_OPTION_B_STMT_AUTHORITY_LEGACY_CALLER_SUPPLIED,
    STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT, STAGE1_OS_ROLES_DMA_DOUBLE_FETCH_BIT,
    STAGE1_OS_ROLES_DMA_VOLATILE_BIT, STAGE1_OS_ROLES_PERMIT_AUTHORITY_BOUND_BIT,
    STAGE1_OS_ROLES_PERMIT_CONSUMES_BIT, STAGE1_OS_ROLES_SCHEMA_V2, STAGE1_PILOT_BINDING_SCHEMA_V1,
    STAGE1_PILOT_ISA_WASM32, STAGE1_PILOT_ISA_X86_64, STAGE1_PILOT_PROFILE_STATIC_PVH,
    STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE, STAGE1_PILOT_TIER_T1_NATIVE_BYTES,
    STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE, STAGE1_RECEIPT_DEPTH_COMPILATION_VERIFIED,
    STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED, STAGE1_RECEIPT_PERMITTED_AXIOM_MASK,
    STAGE1_RECEIPT_PROV_MEASURED_NO_SMT, STAGE1_RECEIPT_QUORUM_PARANOID_BIT,
    STAGE1_RECEIPT_QUORUM_REQUIRED_MASK, STAGE1_RECEIPT_Z3_NULL, STAGE1_RESOURCE_MAX_CALL_DEPTH,
    STAGE1_RESOURCE_MAX_CODE_BYTES, STAGE1_RESOURCE_MAX_STACK_BYTES,
    STAGE1_RESOURCE_MAX_STEP_BUDGET, STAGE1_SANDBOX_ISO_HAS_STAGED_BASE,
    STAGE1_SANDBOX_ISO_NETWORK_DISABLED, STAGE1_SANDBOX_ISO_REQUIRED_BASE_MASK,
    STAGE1_SANDBOX_MOUNT_BASE, STAGE1_SANDBOX_MOUNT_IN, STAGE1_SANDBOX_MOUNT_NIX_STORE,
    STAGE1_SANDBOX_MOUNT_TMP, STAGE1_SANDBOX_MOUNT_WORK, STAGE1_SANDBOX_STAGE_DIR_MODE,
    STAGE1_SANDBOX_STAGE_FILE_MODE, STAGE1_WASM_T2_IMPORT_POLICY_DENY_ALL, STAGE1_WASM_T2_MAGIC_LE,
    STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP, STAGE1_WASM_T2_TIER_HOST_JIT,
    STAGE1_WASM_T2_TIER_VERIFIED_INTERP, STAGE1_WASM_T2_VERSION_LE, STAGE1_WX_PROT_RWX,
    STAGE1_WX_PROT_RX, STAGE1_WX_STATE_REVOKED, STAGE1_WX_STATE_RX_CLEAN,
    STAGE1_WX_STATE_STAGED_RW,
};
use noble_embed::EmbedError;
use noble_execd::stage1_admit_gate::{
    admit_stage0_firewall_kernel, admit_stage0_store_router_kernel, CicBudgetPolicyInput,
    CicDeltaBindingPolicyInput, CicOverlayPolicyInput, ExecdStage1AdmissionGate,
    FirewallDenyReason, FirewallEvalOutcome, FirewallPolicyConfig, FirewallRequest,
    Stage1AdmissionEnvelope, Stage1AdmittedFirewallKernel, Stage1AdmittedStoreRouterKernel,
    StoreRouteCandidate, StoreRouteDenyReason, StoreRouteOutcome, E_FIREWALL_NPKG_SYMBOL_MISMATCH,
    E_STAGE1_GATE_CIC_BUDGET_REJECTED, E_STAGE1_GATE_CIC_DELTA_REJECTED,
    E_STAGE1_GATE_CIC_OVERLAY_REJECTED, E_STAGE1_GATE_ELF_PVH_REJECTED,
    E_STAGE1_GATE_LINKED_SUBSUMPTION_REJECTED, E_STAGE1_GATE_LMS_ENVELOPE_REJECTED,
    E_STAGE1_GATE_MANIFEST_PIN_REJECTED, E_STAGE1_GATE_NLD1_HEADER_REJECTED,
    E_STAGE1_GATE_NPKG_V3_HEADER_REJECTED, E_STAGE1_GATE_NSSA_DEFINIT_REJECTED,
    E_STAGE1_GATE_OPTION_B_CUSTODY_REJECTED, E_STAGE1_GATE_OS_ROLES_REJECTED,
    E_STAGE1_GATE_PILOT_BINDING_REJECTED, E_STAGE1_GATE_RECEIPT_QUORUM_REJECTED,
    E_STAGE1_GATE_RESOURCE_BOUND_REJECTED, E_STAGE1_GATE_SANDBOX_POLICY_REJECTED,
    E_STAGE1_GATE_WASM_T2_ADMIT_REJECTED, E_STAGE1_GATE_WX_SEAL_REJECTED,
    E_STORE_ROUTER_NPKG_SYMBOL_MISMATCH, FIREWALL_STEP_SYMBOL, STORE_ROUTER_CTX_BYTES,
    STORE_ROUTER_IO_BYTES, STORE_ROUTER_REQ_BYTES, STORE_ROUTER_REQ_MAGIC,
    STORE_ROUTER_STEP_SYMBOL,
};
use noble_pcc_core::binary_delta_core::{NLD1_MAGIC, NLD1_VERSION};
use noble_pcc_core::npkg_header_core::NPKG_PROOF_TABLE_MAGIC;
use noble_pcc_core::tcb_parsers::lean_kernel_policy_core::CIC_PERMITTED_AXIOM_MASK;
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

const ACTION_FS_READ: u64 = 1 << 0;
const ACTION_FS_WRITE: u64 = 1 << 1;
const ACTION_NET_EGRESS: u64 = 1 << 2;
const ACTION_STAGE1_EXEC: u64 = 1 << 3;

const EGRESS_CLASS_TLS: u64 = 1 << 0;
const EGRESS_CLASS_DNS: u64 = 1 << 1;

const FW_LEAN_CODE_DEF: &str = "Stage1FirewallNpkg.kernelCode";
const FW_LEAN_PRED_NAME: &str = "Stage1FirewallNpkg.kernelX86PicRetSafe";
const FW_LEAN_TARGET_ROOT: &str = "Stage1FirewallNpkg.kernel_x86_pic_ret_safe";

const FW_LEAN_BASE_SRC: &str = r#"
def fwBaseChunkEndsRet : List UInt8 → Bool
  | [] => false
  | [b] => b == 0xC3
  | _ :: rest => fwBaseChunkEndsRet rest

def fwBaseAnchor : List (List UInt8) → Bool
  | [] => false
  | [c] => fwBaseChunkEndsRet c
  | c :: rest =>
    match c with
    | [] => false
    | _ :: _ => fwBaseAnchor rest

theorem fw_base_anchor_thm : fwBaseAnchor [[0x55], [0xC3]] = true := by rfl
"#;

const FW_LEAN_SEM_SRC: &str = r#"
namespace Stage1FirewallNpkg

def chunkEndsRet : List UInt8 → Bool
  | [] => false
  | [b] => b == 0xC3
  | _ :: rest => chunkEndsRet rest

def kernelX86PicRetSafe : List (List UInt8) → Bool
  | [] => false
  | [c] => chunkEndsRet c
  | c :: rest =>
    match c with
    | [] => false
    | _ :: _ => kernelX86PicRetSafe rest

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
                .stdin(Stdio::null())
                .output()
                .expect("run prebuilt noble-lower");
        }
    }
    let root_prebuilt = root.join("target/debug/noble-lower");
    if root_prebuilt.is_file() {
        return Command::new(root_prebuilt)
            .args(args)
            .stdin(Stdio::null())
            .output()
            .expect("run workspace noble-lower");
    }
    Command::new("cargo")
        .arg("--offline")
        .arg("run")
        .arg("--manifest-path")
        .arg(root.join("Cargo.toml"))
        .args(["-p", "noble-lower", "--bin", "noble-lower", "--"])
        .args(args)
        .stdin(Stdio::null())
        .output()
        .expect("cargo run noble-lower")
}

fn native_x86_runner_bin() -> &'static Path {
    static RUNNER: OnceLock<PathBuf> = OnceLock::new();
    RUNNER
        .get_or_init(|| {
            let pid = std::process::id();
            let digest = blake3::hash(NATIVE_X86_RUNNER_C_SRC.as_bytes());
            let dir = env::temp_dir().join(format!(
                "noble-stage1-fw-x86-runner-{pid}-{}",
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

fn expected_stmt() -> OptionBNoStdExprAst {
    let c = |n: &str| OptionBNoStdExprAst::Const(String::from(n));
    OptionBNoStdExprAst::app_chain(
        c("Eq"),
        vec![
            c("Bool"),
            OptionBNoStdExprAst::app(c(FW_LEAN_PRED_NAME), c(FW_LEAN_CODE_DEF)),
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

struct LoweredKernel {
    ssa_blake3: String,
    exec_bytes: Vec<u8>,
    elf_bytes: Vec<u8>,
    stack_bound_bytes: u32,
}

fn lower_nssa_kernel(
    root: &Path,
    tmp: &Path,
    rel_nssa: &str,
    fn_name: &str,
    use_regalloc: bool,
    stem: &str,
) -> LoweredKernel {
    let nssa_path = root.join(rel_nssa);
    assert!(
        nssa_path.is_file(),
        "missing kernel: {}",
        nssa_path.display()
    );
    let nssa_s = nssa_path.to_str().expect("utf8 nssa path");
    let bin_path = tmp.join(format!("{stem}.bin"));
    let elf_path = tmp.join(format!("{stem}.so"));
    let subcmd = if use_regalloc {
        "compile-store-world-regalloc"
    } else {
        "compile-store-world"
    };
    let out = run_noble_lower(
        root,
        &[
            subcmd,
            "--ssa",
            nssa_s,
            "--fn-name",
            fn_name,
            "--out-bin",
            bin_path.to_str().expect("utf8 bin path"),
            "--out-elf",
            elf_path.to_str().expect("utf8 elf path"),
        ],
    );
    assert!(
        out.status.success(),
        "{subcmd} failed for {rel_nssa}:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse lower json");
    let (ssa_blake3, stack_u64) = if use_regalloc {
        (
            json["ssa_blake3"]
                .as_str()
                .expect("regalloc ssa_blake3")
                .to_string(),
            json["static_stack_bound_bytes"]
                .as_u64()
                .expect("regalloc static_stack_bound_bytes"),
        )
    } else {
        (
            json["artifact"]["ssa_blake3"]
                .as_str()
                .expect("baseline ssa_blake3")
                .to_string(),
            json["artifact"]["static_stack_bound_bytes"]
                .as_u64()
                .expect("baseline static_stack_bound_bytes"),
        )
    };
    let exec_bytes = fs::read(&bin_path).expect("read lowered .bin");
    let elf_bytes = fs::read(&elf_path).expect("read lowered .so");
    assert!(!exec_bytes.is_empty());
    assert_eq!(exec_bytes.last().copied(), Some(0xC3));
    assert_eq!(&elf_bytes[0..4], b"\x7fELF");
    LoweredKernel {
        ssa_blake3,
        exec_bytes,
        elf_bytes,
        stack_bound_bytes: u32::try_from(stack_u64).expect("stack bound fits u32"),
    }
}

struct PackagedKernel {
    role: Stage1TcbRole,
    symbol_name: &'static str,
    ssa_blake3: String,
    exec_bytes: Vec<u8>,
    stack_bound_bytes: u32,
    npkg_bytes: Vec<u8>,
    nld1_bytes: Vec<u8>,
}

struct Stage1FirewallFixture {
    checkpoint: BaseEnvCheckpoint,
    limits: KernelCheckLimits,
    meaning_pin: [u8; 32],
    npkg_hdr: PackagedKernel,
    nld1_hdr: PackagedKernel,
    cic_gate: PackagedKernel,
    lms_gate: PackagedKernel,
    nssa_definit: PackagedKernel,
    elf_pvh_gate: PackagedKernel,
    wx_seal_gate: PackagedKernel,
    manifest_pin_gate: PackagedKernel,
    linked_subsumption_gate: PackagedKernel,
    option_b_custody_gate: PackagedKernel,
    resource_bound_gate: PackagedKernel,
    sandbox_policy_gate: PackagedKernel,
    wasm_t2_admit_gate: PackagedKernel,
    receipt_quorum_gate: PackagedKernel,
    pilot_binding_gate: PackagedKernel,
    os_roles_gate: PackagedKernel,
    fw_baseline: PackagedKernel,
    fw_regalloc: PackagedKernel,
    router_baseline: PackagedKernel,
    router_regalloc: PackagedKernel,
    tampered_fw_npkg: Vec<u8>,
    wrong_symbol_fw_npkg: Vec<u8>,
    tampered_router_npkg: Vec<u8>,
    wrong_symbol_router_npkg: Vec<u8>,
}

impl Stage1FirewallFixture {
    fn get() -> &'static Self {
        static FIXTURE: OnceLock<Stage1FirewallFixture> = OnceLock::new();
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
        stmts.insert(key.clone(), expected_stmt());
        bindings.insert(
            key,
            DeltaCodeBinding {
                code_def: String::from(FW_LEAN_CODE_DEF),
                code_layout: ByteListLayout::ChunkedListU8,
                meaning_closure_blake3: self.meaning_pin,
            },
        );
        (stmts, bindings)
    }

    fn build() -> Self {
        let root = repo_root();
        let lower_tmp = TempDirGuard::new("noble-w24-lower");
        let lower_dir = lower_tmp.path();

        let lowered_specs = [
            (
                "Stage1FwNpkgHdr",
                Stage1TcbRole::NpkgV3HeaderCheck,
                Stage1TcbRole::NpkgV3HeaderCheck.default_symbol_name(),
                0x81u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_npkg_v3_header_check.nssa",
                    Stage1TcbRole::NpkgV3HeaderCheck.default_symbol_name(),
                    false,
                    "tcb_npkg_v3_header_check",
                ),
            ),
            (
                "Stage1FwNld1Hdr",
                Stage1TcbRole::Nld1HeaderCheck,
                Stage1TcbRole::Nld1HeaderCheck.default_symbol_name(),
                0x82u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_nld1_header_check.nssa",
                    Stage1TcbRole::Nld1HeaderCheck.default_symbol_name(),
                    false,
                    "tcb_nld1_header_check",
                ),
            ),
            (
                "Stage1FwCicGate",
                Stage1TcbRole::CicPolicyGate,
                Stage1TcbRole::CicPolicyGate.default_symbol_name(),
                0x83u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_cic_policy_gate.nssa",
                    Stage1TcbRole::CicPolicyGate.default_symbol_name(),
                    false,
                    "tcb_cic_policy_gate",
                ),
            ),
            (
                "Stage1FwLmsGate",
                Stage1TcbRole::LmsEnvelopeGate,
                Stage1TcbRole::LmsEnvelopeGate.default_symbol_name(),
                0x84u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_lms_envelope_gate.nssa",
                    Stage1TcbRole::LmsEnvelopeGate.default_symbol_name(),
                    false,
                    "tcb_lms_envelope_gate",
                ),
            ),
            (
                "Stage1FwDefInit",
                Stage1TcbRole::NssaDefInitGate,
                Stage1TcbRole::NssaDefInitGate.default_symbol_name(),
                0x85u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_nssa_definit_gate.nssa",
                    Stage1TcbRole::NssaDefInitGate.default_symbol_name(),
                    false,
                    "tcb_nssa_definit_gate",
                ),
            ),
            (
                "Stage1FwElfPvh",
                Stage1TcbRole::ElfPvhGate,
                Stage1TcbRole::ElfPvhGate.default_symbol_name(),
                0x86u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_elf_pvh_gate.nssa",
                    Stage1TcbRole::ElfPvhGate.default_symbol_name(),
                    false,
                    "tcb_elf_pvh_gate",
                ),
            ),
            (
                "Stage1FwWxSeal",
                Stage1TcbRole::WxSealGate,
                Stage1TcbRole::WxSealGate.default_symbol_name(),
                0x97u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_wx_seal_gate.nssa",
                    Stage1TcbRole::WxSealGate.default_symbol_name(),
                    false,
                    "tcb_wx_seal_gate",
                ),
            ),
            (
                "Stage1FwManifestPin",
                Stage1TcbRole::ManifestPinGate,
                Stage1TcbRole::ManifestPinGate.default_symbol_name(),
                0x98u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_manifest_pin_gate.nssa",
                    Stage1TcbRole::ManifestPinGate.default_symbol_name(),
                    false,
                    "tcb_manifest_pin_gate",
                ),
            ),
            (
                "Stage1FwLinkedSubsumption",
                Stage1TcbRole::LinkedSubsumptionGate,
                Stage1TcbRole::LinkedSubsumptionGate.default_symbol_name(),
                0x99u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_linked_subsumption_gate.nssa",
                    Stage1TcbRole::LinkedSubsumptionGate.default_symbol_name(),
                    false,
                    "tcb_linked_subsumption_gate",
                ),
            ),
            (
                "Stage1FwOptionBCustody",
                Stage1TcbRole::OptionBCustodyGate,
                Stage1TcbRole::OptionBCustodyGate.default_symbol_name(),
                0x9Au8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_option_b_custody_gate.nssa",
                    Stage1TcbRole::OptionBCustodyGate.default_symbol_name(),
                    false,
                    "tcb_option_b_custody_gate",
                ),
            ),
            (
                "Stage1FwResourceBound",
                Stage1TcbRole::ResourceBoundGate,
                Stage1TcbRole::ResourceBoundGate.default_symbol_name(),
                0x9Bu8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_resource_bound_gate.nssa",
                    Stage1TcbRole::ResourceBoundGate.default_symbol_name(),
                    false,
                    "tcb_resource_bound_gate",
                ),
            ),
            (
                "Stage1FwSandboxPolicy",
                Stage1TcbRole::SandboxPolicyGate,
                Stage1TcbRole::SandboxPolicyGate.default_symbol_name(),
                0x9Cu8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_sandbox_policy_gate.nssa",
                    Stage1TcbRole::SandboxPolicyGate.default_symbol_name(),
                    false,
                    "tcb_sandbox_policy_gate",
                ),
            ),
            (
                "Stage1FwWasmT2Admit",
                Stage1TcbRole::WasmT2AdmitGate,
                Stage1TcbRole::WasmT2AdmitGate.default_symbol_name(),
                0x9Du8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_wasm_t2_admit_gate.nssa",
                    Stage1TcbRole::WasmT2AdmitGate.default_symbol_name(),
                    false,
                    "tcb_wasm_t2_admit_gate",
                ),
            ),
            (
                "Stage1FwReceiptQuorum",
                Stage1TcbRole::ReceiptQuorumGate,
                Stage1TcbRole::ReceiptQuorumGate.default_symbol_name(),
                0x9Eu8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_receipt_quorum_gate.nssa",
                    Stage1TcbRole::ReceiptQuorumGate.default_symbol_name(),
                    false,
                    "tcb_receipt_quorum_gate",
                ),
            ),
            (
                "Stage1FwPilotBinding",
                Stage1TcbRole::PilotBindingGate,
                Stage1TcbRole::PilotBindingGate.default_symbol_name(),
                0x9Fu8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_pilot_binding_gate.nssa",
                    Stage1TcbRole::PilotBindingGate.default_symbol_name(),
                    false,
                    "tcb_pilot_binding_gate",
                ),
            ),
            (
                "Stage1FwOsRoles",
                Stage1TcbRole::OsRolesGate,
                Stage1TcbRole::OsRolesGate.default_symbol_name(),
                0xA0u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/verify/tcb_os_roles_gate.nssa",
                    Stage1TcbRole::OsRolesGate.default_symbol_name(),
                    false,
                    "tcb_os_roles_gate",
                ),
            ),
            (
                "Stage1FwBaseline",
                Stage1TcbRole::CicPolicyGate,
                FIREWALL_STEP_SYMBOL,
                0x87u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/os/noble_firewall_step.nssa",
                    FIREWALL_STEP_SYMBOL,
                    false,
                    "noble_firewall_step_baseline",
                ),
            ),
            (
                "Stage1FwRegalloc",
                Stage1TcbRole::CicPolicyGate,
                FIREWALL_STEP_SYMBOL,
                0x88u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/os/noble_firewall_step.nssa",
                    FIREWALL_STEP_SYMBOL,
                    true,
                    "noble_firewall_step_regalloc",
                ),
            ),
            (
                "Stage1RouterBaseline",
                Stage1TcbRole::CicPolicyGate,
                STORE_ROUTER_STEP_SYMBOL,
                0x89u8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/os/noble_store_route_step.nssa",
                    STORE_ROUTER_STEP_SYMBOL,
                    false,
                    "noble_store_route_step_baseline",
                ),
            ),
            (
                "Stage1RouterRegalloc",
                Stage1TcbRole::CicPolicyGate,
                STORE_ROUTER_STEP_SYMBOL,
                0x8Au8,
                lower_nssa_kernel(
                    &root,
                    lower_dir,
                    "kernels/os/noble_store_route_step.nssa",
                    STORE_ROUTER_STEP_SYMBOL,
                    true,
                    "noble_store_route_step_regalloc",
                ),
            ),
        ];

        let fw_base_elf_copy = lowered_specs[16].4.elf_bytes.clone();
        let fw_base_stack = lowered_specs[16].4.stack_bound_bytes;
        let router_base_elf_copy = lowered_specs[18].4.elf_bytes.clone();
        let router_base_stack = lowered_specs[18].4.stack_bound_bytes;

        let (lean_bin, leanexport_bin) = find_lean_and_export_bins();
        let lean_tmp = TempDirGuard::new("noble-w24-lean");
        let work_dir = lean_tmp.path();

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
            "Stage1FwBase",
            FW_LEAN_BASE_SRC,
            &["fwBaseAnchor", "fw_base_anchor_thm"],
        );
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint Stage1FwBase");

        let spec_src = format!(
            "import Stage1FwBase\n\
             {FW_LEAN_SEM_SRC}\
             def kernelCode : List (List UInt8) := []\n\
             end Stage1FirewallNpkg\n"
        );
        let spec_ndjson = compile_and_export_lean(
            &lean_bin,
            &leanexport_bin,
            work_dir,
            "Stage1FwSpec",
            &spec_src,
            &[FW_LEAN_PRED_NAME, FW_LEAN_CODE_DEF],
        );
        let spec_nld1 = encode_delta_from_text_export(
            &spec_ndjson,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .expect("encode Stage1FwSpec NLD1");
        let meaning_pin = derive_delta_meaning_closure_blake3(
            &checkpoint,
            &spec_nld1,
            &expected_stmt(),
            FW_LEAN_CODE_DEF,
            ByteListLayout::ChunkedListU8,
            limits,
        )
        .expect("derive consumer meaning pin");

        // Compile all 12 Lean 4.35 code-bound proofs in parallel.
        let mut built: Vec<PackagedKernel> = std::thread::scope(|scope| {
            let handles: Vec<_> = lowered_specs
                .into_iter()
                .map(|(mod_name, role, sym_name, tag, lowered)| {
                    let lean_bin = &lean_bin;
                    let leanexport_bin = &leanexport_bin;
                    let checkpoint = &checkpoint;
                    scope.spawn(move || {
                        let proof_src = format!(
                            "import Stage1FwBase\n\
                             set_option maxRecDepth 65536\n\
                             set_option maxHeartbeats 8000000\n\
                             {FW_LEAN_SEM_SRC}\
                             noncomputable def kernelCode : List (List UInt8) :=\n\
                             {}\n\n\
                             theorem kernel_x86_pic_ret_safe : kernelX86PicRetSafe kernelCode = true := by rfl\n\
                             end Stage1FirewallNpkg\n",
                            format_chunked_u8_let_tails_for_lean(&lowered.exec_bytes)
                        );
                        let proof_ndjson = compile_and_export_lean(
                            lean_bin,
                            leanexport_bin,
                            work_dir,
                            mod_name,
                            &proof_src,
                            &[FW_LEAN_TARGET_ROOT],
                        );
                        let nld1_bytes = encode_delta_from_text_export(
                            &proof_ndjson,
                            checkpoint.base_decl_names(),
                            checkpoint.closure_blake3(),
                        )
                        .unwrap_or_else(|e| panic!("encode NLD1 for {mod_name}: {e}"));
                        let syms = [NpkgV3BuildSymbol {
                            name: sym_name,
                            exec_offset: 0,
                            size_bytes: u32::try_from(lowered.exec_bytes.len())
                                .expect("exec len fits u32"),
                            stack_bound_bytes: lowered.stack_bound_bytes,
                            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                            spec_id: [tag; 32],
                            target_root: FW_LEAN_TARGET_ROOT,
                            nld1_bytes: &nld1_bytes,
                        }];
                        let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
                            layout: NpkgFatLayoutMode::SingleIsa,
                            elf_kind: NpkgElfKind::Dyn,
                            spec_id: [tag; 32],
                            contract_id: [tag.wrapping_add(1); 32],
                            abi_id: [tag.wrapping_add(2); 32],
                            metadata_bytes: b"{\"wave\":\"26-track2-stage1-router-firewall\"}",
                            exec_text_bytes: &lowered.exec_bytes,
                            payload_bytes: &lowered.elf_bytes,
                            witness_bytes: &[],
                            approval_bytes: &[],
                            symbols: &syms,
                        })
                        .unwrap_or_else(|e| panic!("build .npkg v3 for {mod_name}: {e}"));
                        PackagedKernel {
                            role,
                            symbol_name: sym_name,
                            ssa_blake3: lowered.ssa_blake3,
                            exec_bytes: lowered.exec_bytes,
                            stack_bound_bytes: lowered.stack_bound_bytes,
                            npkg_bytes,
                            nld1_bytes,
                        }
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("join Lean build thread"))
                .collect()
        });

        let router_regalloc = built.pop().expect("router_regalloc");
        let router_baseline = built.pop().expect("router_baseline");
        let fw_regalloc = built.pop().expect("fw_regalloc");
        let fw_baseline = built.pop().expect("fw_baseline");
        let os_roles_gate = built.pop().expect("os_roles_gate");
        let pilot_binding_gate = built.pop().expect("pilot_binding_gate");
        let receipt_quorum_gate = built.pop().expect("receipt_quorum_gate");
        let wasm_t2_admit_gate = built.pop().expect("wasm_t2_admit_gate");
        let sandbox_policy_gate = built.pop().expect("sandbox_policy_gate");
        let resource_bound_gate = built.pop().expect("resource_bound_gate");
        let option_b_custody_gate = built.pop().expect("option_b_custody_gate");
        let linked_subsumption_gate = built.pop().expect("linked_subsumption_gate");
        let manifest_pin_gate = built.pop().expect("manifest_pin_gate");
        let wx_seal_gate = built.pop().expect("wx_seal_gate");
        let elf_pvh_gate = built.pop().expect("elf_pvh_gate");
        let nssa_definit = built.pop().expect("nssa_definit");
        let lms_gate = built.pop().expect("lms_gate");
        let cic_gate = built.pop().expect("cic_gate");
        let nld1_hdr = built.pop().expect("nld1_hdr");
        let npkg_hdr = built.pop().expect("npkg_hdr");

        // Build a 1-bit RX code-tampered `.npkg` v3 for `noble_firewall_step` carrying the
        // original Lean proof (`fw_baseline.nld1_bytes`) with matching tampered ELF `.text`.
        let mut tampered_exec = fw_baseline.exec_bytes.clone();
        tampered_exec[0] ^= 0x01;
        let mut tampered_elf = fw_base_elf_copy.clone();
        let elf_text_pos = tampered_elf
            .windows(fw_baseline.exec_bytes.len())
            .position(|w| w == fw_baseline.exec_bytes.as_slice())
            .expect("locate baseline firewall exec_bytes inside ELF64 payload");
        tampered_elf[elf_text_pos] ^= 0x01;
        let tampered_syms = [NpkgV3BuildSymbol {
            name: FIREWALL_STEP_SYMBOL,
            exec_offset: 0,
            size_bytes: u32::try_from(tampered_exec.len()).expect("len fits u32"),
            stack_bound_bytes: fw_base_stack,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [0x8Bu8; 32],
            target_root: FW_LEAN_TARGET_ROOT,
            nld1_bytes: &fw_baseline.nld1_bytes,
        }];
        let tampered_fw_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x8Bu8; 32],
            contract_id: [0x8Cu8; 32],
            abi_id: [0x8Du8; 32],
            metadata_bytes: b"{\"kernel\":\"noble_firewall_step_tampered\"}",
            exec_text_bytes: &tampered_exec,
            payload_bytes: &tampered_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &tampered_syms,
        })
        .expect("build 1-bit tampered firewall .npkg v3");

        let wrong_syms = [NpkgV3BuildSymbol {
            name: "unrelated_firewall_symbol",
            exec_offset: 0,
            size_bytes: u32::try_from(fw_baseline.exec_bytes.len()).expect("len fits u32"),
            stack_bound_bytes: fw_base_stack,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [0x8Eu8; 32],
            target_root: FW_LEAN_TARGET_ROOT,
            nld1_bytes: &fw_baseline.nld1_bytes,
        }];
        let wrong_symbol_fw_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x8Eu8; 32],
            contract_id: [0x8Fu8; 32],
            abi_id: [0x90u8; 32],
            metadata_bytes: b"{\"kernel\":\"wrong_symbol\"}",
            exec_text_bytes: &fw_baseline.exec_bytes,
            payload_bytes: &fw_base_elf_copy,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &wrong_syms,
        })
        .expect("build wrong-symbol firewall .npkg v3");

        // Build a 1-bit RX code-tampered `.npkg` v3 for `noble_store_route_step` carrying the
        // original Lean proof (`router_baseline.nld1_bytes`) with matching tampered ELF `.text`.
        let mut tampered_router_exec = router_baseline.exec_bytes.clone();
        tampered_router_exec[0] ^= 0x01;
        let mut tampered_router_elf = router_base_elf_copy.clone();
        let router_text_pos = tampered_router_elf
            .windows(router_baseline.exec_bytes.len())
            .position(|w| w == router_baseline.exec_bytes.as_slice())
            .expect("locate baseline store-router exec_bytes inside ELF64 payload");
        tampered_router_elf[router_text_pos] ^= 0x01;
        let tampered_router_syms = [NpkgV3BuildSymbol {
            name: STORE_ROUTER_STEP_SYMBOL,
            exec_offset: 0,
            size_bytes: u32::try_from(tampered_router_exec.len()).expect("len fits u32"),
            stack_bound_bytes: router_base_stack,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [0x91u8; 32],
            target_root: FW_LEAN_TARGET_ROOT,
            nld1_bytes: &router_baseline.nld1_bytes,
        }];
        let tampered_router_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x91u8; 32],
            contract_id: [0x92u8; 32],
            abi_id: [0x93u8; 32],
            metadata_bytes: b"{\"kernel\":\"noble_store_route_step_tampered\"}",
            exec_text_bytes: &tampered_router_exec,
            payload_bytes: &tampered_router_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &tampered_router_syms,
        })
        .expect("build 1-bit tampered store-router .npkg v3");

        let wrong_router_syms = [NpkgV3BuildSymbol {
            name: "unrelated_router_symbol",
            exec_offset: 0,
            size_bytes: u32::try_from(router_baseline.exec_bytes.len()).expect("len fits u32"),
            stack_bound_bytes: router_base_stack,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [0x94u8; 32],
            target_root: FW_LEAN_TARGET_ROOT,
            nld1_bytes: &router_baseline.nld1_bytes,
        }];
        let wrong_symbol_router_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x94u8; 32],
            contract_id: [0x95u8; 32],
            abi_id: [0x96u8; 32],
            metadata_bytes: b"{\"kernel\":\"wrong_router_symbol\"}",
            exec_text_bytes: &router_baseline.exec_bytes,
            payload_bytes: &router_base_elf_copy,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &wrong_router_syms,
        })
        .expect("build wrong-symbol store-router .npkg v3");

        Self {
            checkpoint,
            limits,
            meaning_pin,
            npkg_hdr,
            nld1_hdr,
            cic_gate,
            lms_gate,
            nssa_definit,
            elf_pvh_gate,
            wx_seal_gate,
            manifest_pin_gate,
            linked_subsumption_gate,
            option_b_custody_gate,
            resource_bound_gate,
            sandbox_policy_gate,
            wasm_t2_admit_gate,
            receipt_quorum_gate,
            pilot_binding_gate,
            os_roles_gate,
            fw_baseline,
            fw_regalloc,
            router_baseline,
            router_regalloc,
            tampered_fw_npkg,
            wrong_symbol_fw_npkg,
            tampered_router_npkg,
            wrong_symbol_router_npkg,
        }
    }
}

#[derive(Debug)]
struct NativeX86Stage1FirewallPort {
    inner: RevocableInMemoryExecPort,
}

impl NativeX86Stage1FirewallPort {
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

impl ExecMemoryPort for NativeX86Stage1FirewallPort {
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

impl RevocableExecMemoryPort for NativeX86Stage1FirewallPort {
    fn revoke_rx_region(&mut self, region: SealedExecRegion) -> Result<(), ExecMemoryError> {
        self.inner.revoke_rx_region(region)
    }

    fn active_rx_region_count(&self) -> usize {
        self.inner.active_rx_region_count()
    }
}

impl Stage1SealedExec4ArgPort for NativeX86Stage1FirewallPort {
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

struct MutatingIoPort {
    inner: NativeX86Stage1FirewallPort,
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

fn pinned_auth(npkg: &[u8]) -> NpkgV3Auth<'static> {
    let st = verify_npkg_v3_structural_bytes(npkg).expect("structural v3");
    NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*st.spec_id()),
        expected_exec_text_blake3: Some(*st.exec_text_blake3()),
        expected_artifact_blake3: Some(*st.artifact_blake3()),
    }
}

fn install_tcb_pkg<P: Stage1SealedExec4ArgPort>(
    fx: &Stage1FirewallFixture,
    gate: &mut ExecdStage1AdmissionGate,
    port: &mut P,
    pkg: &PackagedKernel,
) {
    let auth = pinned_auth(&pkg.npkg_bytes);
    let (stmts, bindings) = fx.policy_maps(pkg.symbol_name);
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    gate.admit_and_install_tcb_role(
        port,
        pkg.role,
        pkg.symbol_name,
        &pkg.npkg_bytes,
        &auth,
        &policy,
    )
    .unwrap_or_else(|e| panic!("Stage-0 admission failed for {}: {e}", pkg.role));
}

fn admit_firewall_pkg<P: Stage1SealedExec4ArgPort>(
    fx: &Stage1FirewallFixture,
    port: &mut P,
    npkg_bytes: &[u8],
) -> Result<noble_embed::stage1_store_boot::Stage1AdmittedKernelHandle, noble_execd::error::Failure>
{
    let auth = pinned_auth(npkg_bytes);
    let (stmts, bindings) = fx.policy_maps(FIREWALL_STEP_SYMBOL);
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    admit_stage0_firewall_kernel(
        port,
        Stage1TcbRole::CicPolicyGate,
        npkg_bytes,
        &auth,
        &policy,
    )
}

fn admit_store_router_pkg<P: Stage1SealedExec4ArgPort>(
    fx: &Stage1FirewallFixture,
    port: &mut P,
    npkg_bytes: &[u8],
) -> Result<noble_embed::stage1_store_boot::Stage1AdmittedKernelHandle, noble_execd::error::Failure>
{
    let auth = pinned_auth(npkg_bytes);
    let (stmts, bindings) = fx.policy_maps(STORE_ROUTER_STEP_SYMBOL);
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    admit_stage0_store_router_kernel(
        port,
        Stage1TcbRole::CicPolicyGate,
        npkg_bytes,
        &auth,
        &policy,
    )
}

fn write_u16_le(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn write_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn write_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn encode_uleb128(mut v: u64) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
    out
}

fn build_valid_npkg_v3_header_wire() -> Vec<u8> {
    let mut buf = vec![0u8; 352];
    buf[0..4].copy_from_slice(b"NPK3");
    write_u32_le(&mut buf, 4, 3); // version
    write_u32_le(&mut buf, 8, 0x01); // x86_64
    write_u32_le(&mut buf, 12, 2); // sym_count
    write_u32_le(&mut buf, 16, 2); // proof_count
    write_u32_le(&mut buf, 20, 0); // reserved
    write_u64_le(&mut buf, 24, 64); // sym_table_off
    write_u64_le(&mut buf, 32, 128); // nptb_off
    write_u64_le(&mut buf, 40, 256); // exec_region_off
    write_u64_le(&mut buf, 48, 96); // exec_region_len
                                    // sym table: (256, 32), (288, 64)
    write_u64_le(&mut buf, 64, 256);
    write_u64_le(&mut buf, 72, 32);
    write_u64_le(&mut buf, 80, 288);
    write_u64_le(&mut buf, 88, 64);
    // NPTB header at 128
    buf[128..136].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
    write_u32_le(&mut buf, 136, 2);
    write_u32_le(&mut buf, 140, 0);
    buf
}

fn build_valid_nld1_header_wire() -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&NLD1_MAGIC);
    out.extend_from_slice(&NLD1_VERSION.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&[0x42u8; 32]);
    out.extend_from_slice(&encode_uleb128(3)); // section_count
    out.extend_from_slice(&encode_uleb128(19)); // node_count
    out.extend_from_slice(&encode_uleb128(16)); // payload_len
    out.resize(out.len() + 16, 0xAB);
    out
}

fn valid_cic_budget() -> CicBudgetPolicyInput {
    CicBudgetPolicyInput {
        fuel: 4_000_000,
        arena_nodes: 262_144,
        max_whnf_depth: 512,
        max_universe_level: 16,
    }
}

fn valid_cic_overlay() -> CicOverlayPolicyInput {
    CicOverlayPolicyInput {
        root_is_monomorphic_thm: true,
        has_sorry: false,
        has_native_axiom: false,
        observed_axiom_mask: CIC_PERMITTED_AXIOM_MASK,
        base_closure_nonzero: true,
        overlay_root_nonzero: true,
        overlay_shadows_base: false,
    }
}

fn valid_cic_delta() -> CicDeltaBindingPolicyInput {
    CicDeltaBindingPolicyInput {
        code_len: 1392,
        expected_code_nonzero: true,
        meaning_closure_nonzero: true,
        code_digest_eq: true,
        meaning_closure_eq: true,
        statement_eq: true,
    }
}

fn valid_lms_envelope() -> Stage1LmsEnvelopeInput {
    let artifact = [0xA5u8; 32];
    Stage1LmsEnvelopeInput {
        magic: STAGE1_LMS_ENVELOPE_MAGIC,
        op_flags: 0b111,
        tree_height: 10,
        leaf_index_q: 7,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        artifact_blake3: artifact,
        expected_artifact_blake3: artifact,
    }
}

fn valid_nssa_definit() -> Stage1NssaDefInitInput {
    Stage1NssaDefInitInput {
        magic: STAGE1_NSSA_DEFINIT_MAGIC,
        buf_param_count: 2,
        scalar_param_count: 2,
        buffers_first_flag: 1,
        defined_before_mask: 0x0F,
        then_defined_mask: 0x3F,
        else_defined_mask: 0x5F,
        claimed_join_mask: 0x1F,
        read_mask: 0x15,
        max_nesting_depth: 6,
        stmt_after_ret_flag: 0,
    }
}

fn prod_firewall_policy(byte_budget_limit: u64, max_ops: u64) -> FirewallPolicyConfig {
    FirewallPolicyConfig {
        prod_mode: true,
        allowed_action_mask: ACTION_FS_READ
            | ACTION_FS_WRITE
            | ACTION_NET_EGRESS
            | ACTION_STAGE1_EXEC,
        allowed_egress_class_mask: EGRESS_CLASS_TLS | EGRESS_CLASS_DNS,
        allowed_egress_ports: [443, 8443, 53, 0],
        byte_budget_limit,
        max_ops,
    }
}

fn nominal_local_req<'a>(path: &'a [u8], req_bytes: u64) -> FirewallRequest<'a> {
    FirewallRequest {
        action_class_bit: ACTION_FS_READ,
        dev_key_flag: false,
        key_digest_prefix: 0x9E37_79B9_7F4A_7C15,
        grant_rights_mask: 0x00FF,
        req_rights_mask: 0x0003,
        egress_class_mask: 0,
        egress_port: 0,
        req_bytes,
        path,
    }
}

fn build_valid_static_pvh_elf64_wire() -> Vec<u8> {
    let mut elf = vec![0u8; 320];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    write_u16_le(&mut elf, 16, 2); // ET_EXEC
    write_u16_le(&mut elf, 18, 62); // EM_X86_64
    write_u32_le(&mut elf, 20, 1); // e_version
    write_u64_le(&mut elf, 24, 0x0020_0000); // e_entry
    write_u64_le(&mut elf, 32, 64); // e_phoff
    write_u16_le(&mut elf, 52, 64); // e_ehsize
    write_u16_le(&mut elf, 54, 56); // e_phentsize
    write_u16_le(&mut elf, 56, 2); // e_phnum

    // Phdr 0: PF_R | PF_X PT_LOAD identity-mapped at 0x200000
    let p0 = 64;
    write_u32_le(&mut elf, p0, 1); // PT_LOAD
    write_u32_le(&mut elf, p0 + 4, 5); // PF_R | PF_X
    write_u64_le(&mut elf, p0 + 8, 192); // p_offset
    write_u64_le(&mut elf, p0 + 16, 0x0020_0000); // p_vaddr
    write_u64_le(&mut elf, p0 + 24, 0x0020_0000); // p_paddr == p_vaddr
    write_u64_le(&mut elf, p0 + 32, 64); // p_filesz
    write_u64_le(&mut elf, p0 + 40, 64); // p_memsz

    // Phdr 1: PF_R | PF_W PT_LOAD identity-mapped at 0x201000 (physically disjoint)
    let p1 = 120;
    write_u32_le(&mut elf, p1, 1); // PT_LOAD
    write_u32_le(&mut elf, p1 + 4, 6); // PF_R | PF_W
    write_u64_le(&mut elf, p1 + 8, 256); // p_offset
    write_u64_le(&mut elf, p1 + 16, 0x0020_1000); // p_vaddr
    write_u64_le(&mut elf, p1 + 24, 0x0020_1000); // p_paddr == p_vaddr
    write_u64_le(&mut elf, p1 + 32, 64); // p_filesz
    write_u64_le(&mut elf, p1 + 40, 128); // p_memsz
    elf
}

fn valid_wx_seal() -> Stage1WxSealInput {
    let digest = [0xC3u8; 32];
    Stage1WxSealInput {
        cur_state: STAGE1_WX_STATE_STAGED_RW,
        next_state: STAGE1_WX_STATE_RX_CLEAN,
        has_seal_permit: 1,
        has_tlb_flush_witness: 0,
        has_icache_flush_witness: 1,
        prot_flags: STAGE1_WX_PROT_RX,
        page_addr: 0x0040_0000,
        region_len: 8_192,
        sym_off: 64,
        sym_len: 512,
        expected_rx_digest: digest,
        actual_rx_digest: digest,
    }
}

fn valid_manifest_pin() -> Stage1ManifestPinInput {
    let mut prev_key = [0x10u8; 32];
    let mut cur_key = [0x10u8; 32];
    prev_key[31] = 0x01;
    cur_key[31] = 0x02;
    Stage1ManifestPinInput {
        schema_version: STAGE1_MANIFEST_PIN_SCHEMA_V2,
        host_isa_id: STAGE1_MANIFEST_ISA_X86_64,
        pkg_isa_id: STAGE1_MANIFEST_ISA_X86_64,
        entry_count: 8,
        require_strict_order: 1,
        prev_key_hash: prev_key,
        cur_key_hash: cur_key,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        artifact_blake3: [0x44u8; 32],
    }
}

fn valid_linked_subsumption() -> Stage1LinkedSubsumptionInput {
    let spec = [0xA5u8; 32];
    Stage1LinkedSubsumptionInput {
        old_gen: 1,
        new_gen: 2,
        old_stack_bytes: 512,
        new_stack_bytes: 256,
        call_depth: 3,
        max_call_depth: 8,
        old_ct_tier: 1,
        new_ct_tier: 2,
        isa_req_mask: 0x03,
        isa_host_mask: 0x07,
        callee_window_off: 128,
        callee_window_len: 384,
        region_len: 4_096,
        old_spec_id: spec,
        new_spec_id: spec,
    }
}

fn valid_option_b_custody() -> Stage1OptionBCustodyInput {
    Stage1OptionBCustodyInput {
        nanoda_stack_bytes: STAGE1_OPTION_B_NANODA_STACK_BYTES,
        nanoda_decls: 5_350,
        con_ron_decls: 5_350,
        con_ron_jobs: 1,
        paranoid_passed: 1,
        statement_authority_tag: STAGE1_OPTION_B_STMT_AUTHORITY_CONSUMER_OWNED,
        verification_depth_tag: STAGE1_OPTION_B_DEPTH_SPEC_VERIFIED,
        unpermitted_axiom_count: 0,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        ssa_blake3: [0x44u8; 32],
        artifact_blake3: [0x55u8; 32],
        export_blake3: [0x66u8; 32],
    }
}

fn valid_resource_bound() -> Stage1ResourceBoundInput {
    Stage1ResourceBoundInput {
        caller_steps: 2_048,
        callee_steps: 512,
        max_step_budget: STAGE1_RESOURCE_MAX_STEP_BUDGET,
        old_step_bound: 4_096,
        caller_stack_bytes: 256,
        callee_stack_bytes: 128,
        max_stack_bytes: STAGE1_RESOURCE_MAX_STACK_BYTES,
        old_stack_bound: 512,
        heap_alloc_bytes: 0,
        heap_alloc_ops: 0,
        caller_call_depth: 2,
        callee_call_depth: 1,
        max_call_depth: STAGE1_RESOURCE_MAX_CALL_DEPTH,
        old_call_depth_bound: 4,
        code_bytes: 2_048,
        max_code_bytes: STAGE1_RESOURCE_MAX_CODE_BYTES,
        contract_id: [0x5Au8; 32],
    }
}

fn valid_sandbox_policy() -> Stage1SandboxPolicyInput {
    Stage1SandboxPolicyInput {
        isolation_flags: STAGE1_SANDBOX_ISO_REQUIRED_BASE_MASK | STAGE1_SANDBOX_ISO_HAS_STAGED_BASE,
        seccomp_bpf_bytes: 552,
        ro_mount_mask: STAGE1_SANDBOX_MOUNT_NIX_STORE
            | STAGE1_SANDBOX_MOUNT_BASE
            | STAGE1_SANDBOX_MOUNT_IN,
        rw_mount_mask: STAGE1_SANDBOX_MOUNT_WORK | STAGE1_SANDBOX_MOUNT_TMP,
        stage_dir_mode: STAGE1_SANDBOX_STAGE_DIR_MODE,
        stage_file_mode: STAGE1_SANDBOX_STAGE_FILE_MODE,
        cpu_seconds_cap: 60,
        ram_bytes_cap: 8 * 1024 * 1024 * 1024,
        work_tmpfs_bytes_cap: 256 * 1024 * 1024,
        out_tmpfs_bytes_cap: 192 * 1024 * 1024,
        wall_timeout_ms: 60_000,
        max_export_bytes: 128 * 1024 * 1024,
        nproc_cap: 64,
        lean_path_entry_count: 2,
        forbidden_env_count: 0,
        base_closure_blake3: [0x11u8; 32],
        seccomp_bpf_blake3: [0x22u8; 32],
        sandbox_policy_blake3: [0x33u8; 32],
        stage_manifest_blake3: [0x44u8; 32],
    }
}

fn valid_wasm_t2_admit() -> Stage1WasmT2AdmitInput {
    Stage1WasmT2AdmitInput {
        wasm_magic: STAGE1_WASM_T2_MAGIC_LE,
        wasm_version: STAGE1_WASM_T2_VERSION_LE,
        module_len: 1_024,
        execution_tier: STAGE1_WASM_T2_TIER_VERIFIED_INTERP,
        residual_mask: STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP,
        import_policy_tag: STAGE1_WASM_T2_IMPORT_POLICY_DENY_ALL,
        rogue_import_count: 0,
        lms_verified: 1,
        is_dev_ci_pubkey: 0,
        lms_tree_height: 10,
        lms_leaf_index_q: 7,
        nanoda_stack_bytes: STAGE1_OPTION_B_NANODA_STACK_BYTES,
        export_name_len: 16,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        artifact_blake3: [0x33u8; 32],
        lms_pubkey_blake3: [0x44u8; 32],
        module_raw_blake3: [0x55u8; 32],
        statement_blake3: [0x66u8; 32],
    }
}

fn valid_receipt_quorum() -> Stage1ReceiptQuorumInput {
    Stage1ReceiptQuorumInput {
        nanoda_stack_bytes: STAGE1_OPTION_B_NANODA_STACK_BYTES,
        required_depth_rank: STAGE1_RECEIPT_DEPTH_COMPILATION_VERIFIED,
        observed_depth_rank: STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED,
        quorum_flags: STAGE1_RECEIPT_QUORUM_REQUIRED_MASK,
        observed_axiom_mask: STAGE1_RECEIPT_PERMITTED_AXIOM_MASK,
        forbidden_axiom_flags: 0,
        con_ron_jobs: 1,
        nanoda_decls: 5_350,
        con_ron_decls: 5_350,
        vermilion_all_fully_verified: 1,
        vermilion_z3_usage_tag: STAGE1_RECEIPT_Z3_NULL,
        vermilion_provenance_tag: STAGE1_RECEIPT_PROV_MEASURED_NO_SMT,
        vermilion_zero_smt_modules_empty: 0,
        vermilion_total_obligations: 5_477,
        vermilion_passed_obligations: 5_477,
        vermilion_audited_functions: 1_024,
        vermilion_audited_obligations: 5_477,
        artifact_blake3: [0x11u8; 32],
        claim_id: [0x22u8; 32],
        source_closure_blake3: [0x33u8; 32],
        base_closure_blake3: [0x44u8; 32],
        export_blake3: [0x55u8; 32],
        receipt_blake3: [0x66u8; 32],
        lean_toolchain_pin_sha256: [0x77u8; 32],
        semantics_pin_blake3: [0x88u8; 32],
    }
}

fn valid_pilot_binding() -> Stage1PilotBindingInput {
    Stage1PilotBindingInput {
        schema_version: STAGE1_PILOT_BINDING_SCHEMA_V1,
        pilot_profile_tag: STAGE1_PILOT_PROFILE_STATIC_PVH,
        host_isa_wire_id: STAGE1_PILOT_ISA_X86_64,
        pkg_isa_wire_id: STAGE1_PILOT_ISA_X86_64,
        verification_tier: STAGE1_PILOT_TIER_T1_NATIVE_BYTES,
        residual_mask: STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE,
        isa_required_mask: 0x03,
        isa_host_mask: 0x07,
        fragment_count: 16,
        extent_len_bytes: 2_048,
        epilogue_offset: 2_040,
        consumer_stmt_bound: 1,
        dossier_frozen_flag: 1,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        impl_cert_blake3: [0x44u8; 32],
        artifact_blake3: [0x55u8; 32],
        core_sem_id: [0x66u8; 32],
        target_sem_id: [0x77u8; 32],
        checker_id: [0x88u8; 32],
    }
}

fn valid_os_roles() -> Stage1OsRolesInput {
    Stage1OsRolesInput {
        role_schema_v2: STAGE1_OS_ROLES_SCHEMA_V2,
        buf_param_count: 2,
        scalar_param_count: 2,
        buffers_first_flag: 1,
        world_in_count: 1,
        world_out_count: 1,
        world_alias_flags: 0,
        dma_typestate_flags: STAGE1_OS_ROLES_DMA_VOLATILE_BIT
            | STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT,
        raw_ptr_escape_count: 0,
        heap_alloc_flag: 0,
        frame_bytes: 512,
        callee_count: 4,
        call_depth: 2,
        permit_linear_flags: STAGE1_OS_ROLES_PERMIT_CONSUMES_BIT
            | STAGE1_OS_ROLES_PERMIT_AUTHORITY_BOUND_BIT,
        defined_mask: 0x00FF,
        read_mask: 0x003F,
        init_param_mask: 0x000F,
        sw_import_id: [0x11u8; 32],
        prog_merkle_blake3: [0x22u8; 32],
        contract_blake3: [0x33u8; 32],
        effects_blake3: [0x44u8; 32],
        authority_import_id: [0x55u8; 32],
    }
}

#[test]
fn stage1_execd_admission_gate_live_sixteen_tcb_kernels_and_fail_closed_controls() {
    let fx = Stage1FirewallFixture::get();
    let mut port = NativeX86Stage1FirewallPort::new(1024 * 1024);
    let mut gate = ExecdStage1AdmissionGate::new();

    assert_eq!(gate.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert!(!gate.policy().allows_rust_fallback());
    assert!(!gate.all_sixteen_roles_admitted());

    let valid_npkg_hdr = build_valid_npkg_v3_header_wire();
    let valid_nld1_hdr = build_valid_nld1_header_wire();
    let valid_elf_pvh = build_valid_static_pvh_elf64_wire();
    let valid_env = Stage1AdmissionEnvelope {
        npkg_v3_header_wire: &valid_npkg_hdr,
        nld1_header_wire: &valid_nld1_hdr,
        cic_budget: valid_cic_budget(),
        cic_overlay: valid_cic_overlay(),
        cic_delta: valid_cic_delta(),
        lms_envelope: valid_lms_envelope(),
        nssa_definit: valid_nssa_definit(),
        elf_pvh_image_wire: &valid_elf_pvh,
        wx_seal: valid_wx_seal(),
        manifest_pin: valid_manifest_pin(),
        linked_subsumption: valid_linked_subsumption(),
        option_b_custody: valid_option_b_custody(),
        resource_bound: valid_resource_bound(),
        sandbox_policy: valid_sandbox_policy(),
        wasm_t2_admit: valid_wasm_t2_admit(),
        receipt_quorum: valid_receipt_quorum(),
        pilot_binding: valid_pilot_binding(),
        os_roles: valid_os_roles(),
    };

    // 1. Fail closed until ALL 16 Stage-1 `.nssa` TCB roles are admitted (ZERO Rust fallback!).
    let sixteen_pkgs = [
        &fx.npkg_hdr,
        &fx.nld1_hdr,
        &fx.cic_gate,
        &fx.lms_gate,
        &fx.nssa_definit,
        &fx.elf_pvh_gate,
        &fx.wx_seal_gate,
        &fx.manifest_pin_gate,
        &fx.linked_subsumption_gate,
        &fx.option_b_custody_gate,
        &fx.resource_bound_gate,
        &fx.sandbox_policy_gate,
        &fx.wasm_t2_admit_gate,
        &fx.receipt_quorum_gate,
        &fx.pilot_binding_gate,
        &fx.os_roles_gate,
    ];
    for (idx, pkg) in sixteen_pkgs.iter().enumerate() {
        let missing_err = gate
            .gate_incoming_envelope(&port, &valid_env)
            .expect_err("incomplete Stage-1 TCB gate must fail closed with zero Rust fallback");
        assert_eq!(missing_err.code(), E_STAGE1_TCB_KERNEL_NOT_ADMITTED);
        install_tcb_pkg(fx, &mut gate, &mut port, pkg);
        assert_eq!(gate.installed_count(), idx + 1);
    }
    assert!(gate.all_sixteen_roles_admitted());
    assert_eq!(port.active_rx_region_count(), 16);

    // 2. Valid envelope PASSES all 16 Stage-1 `.nssa` TCB kernels live on x86-64 silicon!
    let verdict = gate
        .gate_incoming_envelope(&port, &valid_env)
        .expect("valid envelope must pass all 16 Stage-1 TCB kernels live on silicon");
    assert_eq!(verdict.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert_eq!(verdict.npkg_sym_count(), 2);
    assert_eq!(verdict.npkg_total_rx_bytes(), 96);
    assert_eq!(verdict.nld1_decl_count(), 3);
    assert_eq!(verdict.nld1_node_count(), 19);
    assert_eq!(verdict.nld1_payload_off(), 43);
    assert_eq!(verdict.lms_tree_height(), 10);
    assert_eq!(verdict.lms_leaf_index_q(), 7);
    assert_eq!(verdict.nssa_claimed_join_mask(), 0x1F);
    assert_eq!(verdict.nssa_total_params(), 4);
    assert_eq!(verdict.elf_pt_load_count(), 2);
    assert_eq!(verdict.elf_rx_load_count(), 1);
    assert_eq!(verdict.elf_entry_vaddr(), 0x0020_0000);
    assert_eq!(verdict.wx_next_state(), u64::from(STAGE1_WX_STATE_RX_CLEAN));
    assert_eq!(verdict.wx_region_pages(), 2);
    assert_eq!(verdict.wx_sym_end(), 576);
    assert_eq!(verdict.manifest_entry_count(), 8);
    assert_eq!(verdict.manifest_host_isa_id(), STAGE1_MANIFEST_ISA_X86_64);
    assert_eq!(verdict.manifest_verified_flag(), 1);
    assert_eq!(verdict.linked_new_gen(), 2);
    assert_eq!(verdict.linked_new_stack_bytes(), 256);
    assert_eq!(verdict.linked_call_depth(), 3);
    assert_eq!(verdict.option_b_nanoda_decls(), 5_350);
    assert_eq!(verdict.option_b_con_ron_decls(), 5_350);
    assert_eq!(verdict.option_b_con_ron_jobs(), 1);
    assert_eq!(verdict.resource_composed_steps(), 2_560);
    assert_eq!(verdict.resource_composed_stack_bytes(), 384);
    assert_eq!(verdict.resource_composed_call_depth(), 3);
    assert_eq!(verdict.sandbox_cpu_seconds_cap(), 60);
    assert_eq!(verdict.sandbox_wall_timeout_ms(), 60_000);
    assert_eq!(
        verdict.sandbox_ro_mount_mask(),
        u64::from(
            STAGE1_SANDBOX_MOUNT_NIX_STORE | STAGE1_SANDBOX_MOUNT_BASE | STAGE1_SANDBOX_MOUNT_IN
        )
    );
    assert_eq!(verdict.wasm_t2_module_len(), 1_024);
    assert_eq!(
        verdict.wasm_t2_execution_tier(),
        u64::from(STAGE1_WASM_T2_TIER_VERIFIED_INTERP)
    );
    assert_eq!(
        verdict.wasm_t2_required_residual_mask(),
        u64::from(STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP)
    );
    assert_eq!(
        verdict.receipt_observed_depth_rank(),
        u64::from(STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED)
    );
    assert_eq!(verdict.receipt_con_ron_decls(), 5_350);
    assert_eq!(verdict.receipt_vermilion_audited_obligations(), 5_477);
    assert_eq!(
        verdict.pilot_verification_tier(),
        u64::from(STAGE1_PILOT_TIER_T1_NATIVE_BYTES)
    );
    assert_eq!(
        verdict.pilot_host_isa_wire_id(),
        u64::from(STAGE1_PILOT_ISA_X86_64)
    );
    assert_eq!(
        verdict.pilot_required_residual_mask(),
        u64::from(STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE)
    );
    assert_eq!(verdict.os_roles_total_arity(), 4);
    assert_eq!(verdict.os_roles_callee_count(), 4);
    assert_eq!(verdict.os_roles_defined_mask(), 0x00FF);
    assert_ne!(verdict.verdict_blake3(), &[0u8; 32]);

    // 3a. Corrupt `.npkg` v3 header magic ("NPK2") -> E_STAGE1_GATE_NPKG_V3_HEADER_REJECTED.
    let mut bad_npkg_hdr = valid_npkg_hdr.clone();
    bad_npkg_hdr[0..4].copy_from_slice(b"NPK2");
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                npkg_v3_header_wire: &bad_npkg_hdr,
                ..valid_env
            },
        )
        .expect_err("corrupt .npkg v3 magic must fail closed live on silicon");
    assert_eq!(err.code(), E_STAGE1_GATE_NPKG_V3_HEADER_REJECTED);

    // 3b. Bad `NLD1` magic ("NLD0") -> E_STAGE1_GATE_NLD1_HEADER_REJECTED.
    let mut bad_nld1_hdr = valid_nld1_hdr.clone();
    bad_nld1_hdr[0..4].copy_from_slice(b"NLD0");
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                nld1_header_wire: &bad_nld1_hdr,
                ..valid_env
            },
        )
        .expect_err("bad NLD1 magic must fail closed live on silicon");
    assert_eq!(err.code(), E_STAGE1_GATE_NLD1_HEADER_REJECTED);

    // 3c. CIC zero replay fuel -> E_STAGE1_GATE_CIC_BUDGET_REJECTED.
    let mut bad_budget = valid_cic_budget();
    bad_budget.fuel = 0;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                cic_budget: bad_budget,
                ..valid_env
            },
        )
        .expect_err("zero CIC replay fuel must fail closed live on silicon");
    assert_eq!(err.code(), E_STAGE1_GATE_CIC_BUDGET_REJECTED);

    // 3d. Unpermitted axiom bit (0x08) & sorryAx -> E_STAGE1_GATE_CIC_OVERLAY_REJECTED.
    let mut bad_axiom = valid_cic_overlay();
    bad_axiom.observed_axiom_mask = 0x08;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                cic_overlay: bad_axiom,
                ..valid_env
            },
        )
        .expect_err("unpermitted axiom bit must fail closed live on silicon");
    assert_eq!(err.code(), E_STAGE1_GATE_CIC_OVERLAY_REJECTED);

    let mut sorry_overlay = valid_cic_overlay();
    sorry_overlay.has_sorry = true;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                cic_overlay: sorry_overlay,
                ..valid_env
            },
        )
        .expect_err("sorryAx must fail closed live on silicon");
    assert_eq!(err.code(), E_STAGE1_GATE_CIC_OVERLAY_REJECTED);

    // 3e. CIC delta code-digest mismatch -> E_STAGE1_GATE_CIC_DELTA_REJECTED.
    let mut bad_delta = valid_cic_delta();
    bad_delta.code_digest_eq = false;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                cic_delta: bad_delta,
                ..valid_env
            },
        )
        .expect_err("delta code-digest mismatch must fail closed live on silicon");
    assert_eq!(err.code(), E_STAGE1_GATE_CIC_DELTA_REJECTED);

    // 3f. Forged LMS envelope (dev-CI key flag AND 1-bit artifact digest mismatch).
    let mut dev_lms = valid_lms_envelope();
    dev_lms.op_flags = 0b101;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                lms_envelope: dev_lms,
                ..valid_env
            },
        )
        .expect_err("dev-CI LMS envelope must fail closed live on silicon");
    assert_eq!(err.code(), E_STAGE1_GATE_LMS_ENVELOPE_REJECTED);

    let mut forged_lms = valid_lms_envelope();
    forged_lms.expected_artifact_blake3[0] ^= 0x01;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                lms_envelope: forged_lms,
                ..valid_env
            },
        )
        .expect_err("forged LMS artifact digest must fail closed live on silicon");
    assert_eq!(err.code(), E_STAGE1_GATE_LMS_ENVELOPE_REJECTED);

    // 3g. Undefined SSA variable read -> E_STAGE1_GATE_NSSA_DEFINIT_REJECTED.
    let mut undef_ssa = valid_nssa_definit();
    undef_ssa.read_mask = 0x20; // bit 5 not in claimed_join_mask (0x1F)
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                nssa_definit: undef_ssa,
                ..valid_env
            },
        )
        .expect_err("undefined SSA variable must fail closed live on silicon");
    assert_eq!(err.code(), E_STAGE1_GATE_NSSA_DEFINIT_REJECTED);

    // 3h. Static-PVH ELF64 adversarial controls live on 6th Stage-1 TCB kernel (`ElfPvhGate`):
    //     ET_DYN, W+X segment, p_paddr != p_vaddr (Invariant #8), and physical overlap!
    let mut dyn_elf = valid_elf_pvh.clone();
    write_u16_le(&mut dyn_elf, 16, 3); // ET_DYN forbidden
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                elf_pvh_image_wire: &dyn_elf,
                ..valid_env
            },
        )
        .expect_err("ET_DYN ELF64 must fail closed live on ElfPvhGate");
    assert_eq!(err.code(), E_STAGE1_GATE_ELF_PVH_REJECTED);

    let mut wx_elf = valid_elf_pvh.clone();
    write_u32_le(&mut wx_elf, 64 + 4, 7); // PF_R | PF_W | PF_X forbidden
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                elf_pvh_image_wire: &wx_elf,
                ..valid_env
            },
        )
        .expect_err("W+X PT_LOAD must fail closed live on ElfPvhGate");
    assert_eq!(err.code(), E_STAGE1_GATE_ELF_PVH_REJECTED);

    let mut alias_paddr_elf = valid_elf_pvh.clone();
    write_u64_le(&mut alias_paddr_elf, 120 + 24, 0x0020_2000); // p_paddr != p_vaddr
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                elf_pvh_image_wire: &alias_paddr_elf,
                ..valid_env
            },
        )
        .expect_err("p_paddr != p_vaddr must fail closed live on ElfPvhGate");
    assert_eq!(err.code(), E_STAGE1_GATE_ELF_PVH_REJECTED);

    let mut overlap_elf = valid_elf_pvh.clone();
    write_u64_le(&mut overlap_elf, 120 + 16, 0x0020_0020); // overlaps [0x200000, 0x200040)
    write_u64_le(&mut overlap_elf, 120 + 24, 0x0020_0020);
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                elf_pvh_image_wire: &overlap_elf,
                ..valid_env
            },
        )
        .expect_err("overlapping physical PT_LOADs must fail closed live on ElfPvhGate");
    assert_eq!(err.code(), E_STAGE1_GATE_ELF_PVH_REJECTED);

    // 3i. W^X seal state-machine adversarial controls live on 7th Stage-1 TCB kernel (`WxSealGate`):
    //     W+X prot_flags, missing seal permit, 1-bit RX digest mismatch, Revoked resurrection!
    let mut rwx_wx = valid_wx_seal();
    rwx_wx.prot_flags = STAGE1_WX_PROT_RWX;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                wx_seal: rwx_wx,
                ..valid_env
            },
        )
        .expect_err("W+X prot_flags must fail closed live on WxSealGate");
    assert_eq!(err.code(), E_STAGE1_GATE_WX_SEAL_REJECTED);

    let mut no_permit_wx = valid_wx_seal();
    no_permit_wx.has_seal_permit = 0;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                wx_seal: no_permit_wx,
                ..valid_env
            },
        )
        .expect_err("missing seal permit must fail closed live on WxSealGate");
    assert_eq!(err.code(), E_STAGE1_GATE_WX_SEAL_REJECTED);

    let mut bad_digest_wx = valid_wx_seal();
    bad_digest_wx.actual_rx_digest[31] ^= 0x01;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                wx_seal: bad_digest_wx,
                ..valid_env
            },
        )
        .expect_err("1-bit RX digest mismatch must fail closed live on WxSealGate");
    assert_eq!(err.code(), E_STAGE1_GATE_WX_SEAL_REJECTED);

    let mut resurrect_wx = valid_wx_seal();
    resurrect_wx.cur_state = STAGE1_WX_STATE_REVOKED;
    resurrect_wx.next_state = STAGE1_WX_STATE_RX_CLEAN;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                wx_seal: resurrect_wx,
                ..valid_env
            },
        )
        .expect_err("Revoked -> RxClean resurrection must fail closed live on WxSealGate");
    assert_eq!(err.code(), E_STAGE1_GATE_WX_SEAL_REJECTED);

    // 3j. Pinned-spec-manifest v2 adversarial controls live on 8th Stage-1 TCB kernel
    //     (`ManifestPinGate`): bad schema, cross-ISA mismatch, zero spec_id, order violation!
    let mut bad_schema_mp = valid_manifest_pin();
    bad_schema_mp.schema_version = 1;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                manifest_pin: bad_schema_mp,
                ..valid_env
            },
        )
        .expect_err("schema v1 manifest must fail closed live on ManifestPinGate");
    assert_eq!(err.code(), E_STAGE1_GATE_MANIFEST_PIN_REJECTED);

    let mut cross_isa_mp = valid_manifest_pin();
    cross_isa_mp.pkg_isa_id = STAGE1_MANIFEST_ISA_AARCH64;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                manifest_pin: cross_isa_mp,
                ..valid_env
            },
        )
        .expect_err("cross-ISA package must fail closed live on ManifestPinGate");
    assert_eq!(err.code(), E_STAGE1_GATE_MANIFEST_PIN_REJECTED);

    let mut zero_spec_mp = valid_manifest_pin();
    zero_spec_mp.spec_id = [0u8; 32];
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                manifest_pin: zero_spec_mp,
                ..valid_env
            },
        )
        .expect_err("zero spec_id must fail closed live on ManifestPinGate");
    assert_eq!(err.code(), E_STAGE1_GATE_MANIFEST_PIN_REJECTED);

    let mut bad_order_mp = valid_manifest_pin();
    bad_order_mp.cur_key_hash = bad_order_mp.prev_key_hash;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                manifest_pin: bad_order_mp,
                ..valid_env
            },
        )
        .expect_err("duplicate manifest key order must fail closed live on ManifestPinGate");
    assert_eq!(err.code(), E_STAGE1_GATE_MANIFEST_PIN_REJECTED);

    // 3k. Linked-callee subsumption adversarial controls live on 9th Stage-1 TCB kernel
    //     (`LinkedSubsumptionGate`): non-monotonic gen, stack regression, spec_id drift,
    //     unsupported host ISA, OOB callee window!
    let mut bad_gen_ls = valid_linked_subsumption();
    bad_gen_ls.new_gen = bad_gen_ls.old_gen;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                linked_subsumption: bad_gen_ls,
                ..valid_env
            },
        )
        .expect_err("non-monotonic generation must fail closed live on LinkedSubsumptionGate");
    assert_eq!(err.code(), E_STAGE1_GATE_LINKED_SUBSUMPTION_REJECTED);

    let mut bad_stack_ls = valid_linked_subsumption();
    bad_stack_ls.new_stack_bytes = bad_stack_ls.old_stack_bytes + 16;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                linked_subsumption: bad_stack_ls,
                ..valid_env
            },
        )
        .expect_err("stack bound regression must fail closed live on LinkedSubsumptionGate");
    assert_eq!(err.code(), E_STAGE1_GATE_LINKED_SUBSUMPTION_REJECTED);

    let mut drift_spec_ls = valid_linked_subsumption();
    drift_spec_ls.new_spec_id[0] ^= 0x01;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                linked_subsumption: drift_spec_ls,
                ..valid_env
            },
        )
        .expect_err("1-bit spec_id drift must fail closed live on LinkedSubsumptionGate");
    assert_eq!(err.code(), E_STAGE1_GATE_LINKED_SUBSUMPTION_REJECTED);

    let mut bad_isa_ls = valid_linked_subsumption();
    bad_isa_ls.isa_req_mask = 0x10;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                linked_subsumption: bad_isa_ls,
                ..valid_env
            },
        )
        .expect_err("unsupported host ISA must fail closed live on LinkedSubsumptionGate");
    assert_eq!(err.code(), E_STAGE1_GATE_LINKED_SUBSUMPTION_REJECTED);

    // 3l. Option B triple-kernel custody adversarial controls live on 10th Stage-1 TCB kernel
    //     (`OptionBCustodyGate`): non-8MiB nanoda stack, LegacyCallerSupplied statement authority,
    //     non-SpecVerified depth, unpermitted axiom, paranoid_passed=0, zero digest!
    let mut bad_stack_ob = valid_option_b_custody();
    bad_stack_ob.nanoda_stack_bytes = 4_194_304;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                option_b_custody: bad_stack_ob,
                ..valid_env
            },
        )
        .expect_err("non-8MiB nanoda stack must fail closed live on OptionBCustodyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_OPTION_B_CUSTODY_REJECTED);

    let mut legacy_auth_ob = valid_option_b_custody();
    legacy_auth_ob.statement_authority_tag = STAGE1_OPTION_B_STMT_AUTHORITY_LEGACY_CALLER_SUPPLIED;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                option_b_custody: legacy_auth_ob,
                ..valid_env
            },
        )
        .expect_err("LegacyCallerSupplied authority must fail closed live on OptionBCustodyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_OPTION_B_CUSTODY_REJECTED);

    let mut bad_depth_ob = valid_option_b_custody();
    bad_depth_ob.verification_depth_tag = 1;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                option_b_custody: bad_depth_ob,
                ..valid_env
            },
        )
        .expect_err("non-SpecVerified depth must fail closed live on OptionBCustodyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_OPTION_B_CUSTODY_REJECTED);

    let mut bad_axiom_ob = valid_option_b_custody();
    bad_axiom_ob.unpermitted_axiom_count = 1;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                option_b_custody: bad_axiom_ob,
                ..valid_env
            },
        )
        .expect_err("unpermitted axiom must fail closed live on OptionBCustodyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_OPTION_B_CUSTODY_REJECTED);

    let mut zero_export_ob = valid_option_b_custody();
    zero_export_ob.export_blake3 = [0u8; 32];
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                option_b_custody: zero_export_ob,
                ..valid_env
            },
        )
        .expect_err("zero export_blake3 must fail closed live on OptionBCustodyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_OPTION_B_CUSTODY_REJECTED);

    // 3m. StoreWorld resource-bound adversarial controls live on 11th Stage-1 TCB kernel
    //     (`ResourceBoundGate`): hot-path heap alloc, step budget exceeded, non-monotonic stack
    //     regression, unaligned stack frame, zero contract_id!
    let mut bad_heap_rb = valid_resource_bound();
    bad_heap_rb.heap_alloc_bytes = 64;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                resource_bound: bad_heap_rb,
                ..valid_env
            },
        )
        .expect_err("hot-path heap allocation must fail closed live on ResourceBoundGate");
    assert_eq!(err.code(), E_STAGE1_GATE_RESOURCE_BOUND_REJECTED);

    let mut bad_steps_rb = valid_resource_bound();
    bad_steps_rb.old_step_bound = 2_000;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                resource_bound: bad_steps_rb,
                ..valid_env
            },
        )
        .expect_err(
            "non-monotonic step bound regression must fail closed live on ResourceBoundGate",
        );
    assert_eq!(err.code(), E_STAGE1_GATE_RESOURCE_BOUND_REJECTED);

    let mut bad_align_rb = valid_resource_bound();
    bad_align_rb.caller_stack_bytes = 260;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                resource_bound: bad_align_rb,
                ..valid_env
            },
        )
        .expect_err("unaligned stack frame must fail closed live on ResourceBoundGate");
    assert_eq!(err.code(), E_STAGE1_GATE_RESOURCE_BOUND_REJECTED);

    let mut zero_contract_rb = valid_resource_bound();
    zero_contract_rb.contract_id = [0u8; 32];
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                resource_bound: zero_contract_rb,
                ..valid_env
            },
        )
        .expect_err("zero contract_id must fail closed live on ResourceBoundGate");
    assert_eq!(err.code(), E_STAGE1_GATE_RESOURCE_BOUND_REJECTED);

    // 3n. Option B OS sandbox isolation adversarial controls live on 12th Stage-1 TCB kernel
    //     (`SandboxPolicyGate`): network enabled, RO/RW mount overlap, writable stage dir mode,
    //     forbidden env var, zero base_closure_blake3!
    let mut net_enabled_sb = valid_sandbox_policy();
    net_enabled_sb.isolation_flags &= !STAGE1_SANDBOX_ISO_NETWORK_DISABLED;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                sandbox_policy: net_enabled_sb,
                ..valid_env
            },
        )
        .expect_err("enabled network namespace must fail closed live on SandboxPolicyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_SANDBOX_POLICY_REJECTED);

    let mut mount_overlap_sb = valid_sandbox_policy();
    mount_overlap_sb.rw_mount_mask |= STAGE1_SANDBOX_MOUNT_IN;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                sandbox_policy: mount_overlap_sb,
                ..valid_env
            },
        )
        .expect_err("RO/RW mount overlap must fail closed live on SandboxPolicyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_SANDBOX_POLICY_REJECTED);

    let mut writable_stage_sb = valid_sandbox_policy();
    writable_stage_sb.stage_dir_mode = 0o700;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                sandbox_policy: writable_stage_sb,
                ..valid_env
            },
        )
        .expect_err("writable stage_dir_mode must fail closed live on SandboxPolicyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_SANDBOX_POLICY_REJECTED);

    let mut forbid_env_sb = valid_sandbox_policy();
    forbid_env_sb.forbidden_env_count = 1;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                sandbox_policy: forbid_env_sb,
                ..valid_env
            },
        )
        .expect_err("forbidden env var must fail closed live on SandboxPolicyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_SANDBOX_POLICY_REJECTED);

    let mut zero_base_sb = valid_sandbox_policy();
    zero_base_sb.base_closure_blake3 = [0u8; 32];
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                sandbox_policy: zero_base_sb,
                ..valid_env
            },
        )
        .expect_err("zero base_closure_blake3 must fail closed live on SandboxPolicyGate");
    assert_eq!(err.code(), E_STAGE1_GATE_SANDBOX_POLICY_REJECTED);

    // 3o. WASM T2 admission adversarial controls live on 13th Stage-1 TCB kernel
    //     (`WasmT2AdmitGate`): HostJit missing HostJit residual bit, rogue import, dev-CI LMS key!
    let mut bad_jit_wasm = valid_wasm_t2_admit();
    bad_jit_wasm.execution_tier = STAGE1_WASM_T2_TIER_HOST_JIT;
    bad_jit_wasm.residual_mask = STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                wasm_t2_admit: bad_jit_wasm,
                ..valid_env
            },
        )
        .expect_err("HostJit without HostJit residual disclosure must fail closed");
    assert_eq!(err.code(), E_STAGE1_GATE_WASM_T2_ADMIT_REJECTED);

    let mut rogue_imp_wasm = valid_wasm_t2_admit();
    rogue_imp_wasm.rogue_import_count = 1;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                wasm_t2_admit: rogue_imp_wasm,
                ..valid_env
            },
        )
        .expect_err("rogue WASM import must fail closed live on WasmT2AdmitGate");
    assert_eq!(err.code(), E_STAGE1_GATE_WASM_T2_ADMIT_REJECTED);

    let mut dev_key_wasm = valid_wasm_t2_admit();
    dev_key_wasm.is_dev_ci_pubkey = 1;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                wasm_t2_admit: dev_key_wasm,
                ..valid_env
            },
        )
        .expect_err("dev-CI LMS key must fail closed live on WasmT2AdmitGate");
    assert_eq!(err.code(), E_STAGE1_GATE_WASM_T2_ADMIT_REJECTED);

    // 3p. Option B ReleaseReceipt quorum adversarial controls live on 14th Stage-1 TCB kernel
    //     (`ReceiptQuorumGate`): missing paranoid bit, unpermitted axiom, Vermilion mismatch!
    let mut no_paranoid_rq = valid_receipt_quorum();
    no_paranoid_rq.quorum_flags &= !STAGE1_RECEIPT_QUORUM_PARANOID_BIT;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                receipt_quorum: no_paranoid_rq,
                ..valid_env
            },
        )
        .expect_err("missing leanchecker-paranoid quorum bit must fail closed");
    assert_eq!(err.code(), E_STAGE1_GATE_RECEIPT_QUORUM_REJECTED);

    let mut bad_axiom_rq = valid_receipt_quorum();
    bad_axiom_rq.observed_axiom_mask = 0x08;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                receipt_quorum: bad_axiom_rq,
                ..valid_env
            },
        )
        .expect_err("unpermitted Lean axiom must fail closed live on ReceiptQuorumGate");
    assert_eq!(err.code(), E_STAGE1_GATE_RECEIPT_QUORUM_REJECTED);

    let mut bad_verm_rq = valid_receipt_quorum();
    bad_verm_rq.vermilion_passed_obligations = 5_000;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                receipt_quorum: bad_verm_rq,
                ..valid_env
            },
        )
        .expect_err("incomplete Vermilion obligations must fail closed live on ReceiptQuorumGate");
    assert_eq!(err.code(), E_STAGE1_GATE_RECEIPT_QUORUM_REJECTED);

    // 3q. 4-layer pilot binding adversarial controls live on 15th Stage-1 TCB kernel
    //     (`PilotBindingGate`): host/pkg ISA mismatch, dishonest tier, unfrozen dossier, zero spec!
    let mut bad_isa_pb = valid_pilot_binding();
    bad_isa_pb.pkg_isa_wire_id = STAGE1_PILOT_ISA_WASM32;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                pilot_binding: bad_isa_pb,
                ..valid_env
            },
        )
        .expect_err("host/pkg ISA wire-ID mismatch must fail closed live on PilotBindingGate");
    assert_eq!(err.code(), E_STAGE1_GATE_PILOT_BINDING_REJECTED);

    let mut bad_tier_pb = valid_pilot_binding();
    bad_tier_pb.verification_tier = STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                pilot_binding: bad_tier_pb,
                ..valid_env
            },
        )
        .expect_err("dishonest verification tier must fail closed live on PilotBindingGate");
    assert_eq!(err.code(), E_STAGE1_GATE_PILOT_BINDING_REJECTED);

    let mut unfrozen_pb = valid_pilot_binding();
    unfrozen_pb.dossier_frozen_flag = 0;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                pilot_binding: unfrozen_pb,
                ..valid_env
            },
        )
        .expect_err("unfrozen dossier must fail closed live on PilotBindingGate");
    assert_eq!(err.code(), E_STAGE1_GATE_PILOT_BINDING_REJECTED);

    let mut zero_spec_pb = valid_pilot_binding();
    zero_spec_pb.spec_id = [0u8; 32];
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                pilot_binding: zero_spec_pb,
                ..valid_env
            },
        )
        .expect_err("zero spec_id must fail closed live on PilotBindingGate");
    assert_eq!(err.code(), E_STAGE1_GATE_PILOT_BINDING_REJECTED);

    // 3r. `.nssa` `os_roles` & v2 `SwImportId` adversarial controls live on 16th Stage-1 TCB kernel
    //     (`OsRolesGate`): World ownership drop, DMA double-fetch, raw pointer escape, zero SwId!
    let mut bad_world_or = valid_os_roles();
    bad_world_or.world_out_count = 0;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                os_roles: bad_world_or,
                ..valid_env
            },
        )
        .expect_err("dropped linear World output must fail closed live on OsRolesGate");
    assert_eq!(err.code(), E_STAGE1_GATE_OS_ROLES_REJECTED);

    let mut bad_dma_or = valid_os_roles();
    bad_dma_or.dma_typestate_flags |= STAGE1_OS_ROLES_DMA_DOUBLE_FETCH_BIT;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                os_roles: bad_dma_or,
                ..valid_env
            },
        )
        .expect_err("DMA double-fetch must fail closed live on OsRolesGate");
    assert_eq!(err.code(), E_STAGE1_GATE_OS_ROLES_REJECTED);

    let mut bad_ptr_or = valid_os_roles();
    bad_ptr_or.raw_ptr_escape_count = 1;
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                os_roles: bad_ptr_or,
                ..valid_env
            },
        )
        .expect_err("raw pointer escape must fail closed live on OsRolesGate");
    assert_eq!(err.code(), E_STAGE1_GATE_OS_ROLES_REJECTED);

    let mut zero_sw_or = valid_os_roles();
    zero_sw_or.sw_import_id = [0u8; 32];
    let err = gate
        .gate_incoming_envelope(
            &port,
            &Stage1AdmissionEnvelope {
                os_roles: zero_sw_or,
                ..valid_env
            },
        )
        .expect_err("zero sw_import_id must fail closed live on OsRolesGate");
    assert_eq!(err.code(), E_STAGE1_GATE_OS_ROLES_REJECTED);

    // 4. Read-only `%io` mutation negative control -> E_STAGE1_TCB_IO_MUTATED.
    let mut mut_port = MutatingIoPort {
        inner: NativeX86Stage1FirewallPort::new(1024 * 1024),
    };
    let mut mut_gate = ExecdStage1AdmissionGate::new();
    for pkg in sixteen_pkgs {
        install_tcb_pkg(fx, &mut mut_gate, &mut mut_port, pkg);
    }
    let io_err = mut_gate
        .gate_incoming_envelope(&mut_port, &valid_env)
        .expect_err("mutated %io must fail closed");
    assert_eq!(io_err.code(), E_STAGE1_TCB_IO_MUTATED);
}

fn assert_all_adversarial_denials_on_live_silicon(
    fw: &mut Stage1AdmittedFirewallKernel,
    port: &NativeX86Stage1FirewallPort,
    expected_remaining: u64,
    expected_gen: u64,
) {
    let oversized_path = [b'a'; 65];
    let cases: &[(&str, FirewallRequest<'_>, FirewallDenyReason)] = &[
        (
            "dev-key in prod",
            FirewallRequest {
                dev_key_flag: true,
                ..nominal_local_req(b"store/manifest.json", 64)
            },
            FirewallDenyReason::DevKeyInProd,
        ),
        (
            "zero key digest prefix in prod",
            FirewallRequest {
                key_digest_prefix: 0,
                ..nominal_local_req(b"store/manifest.json", 64)
            },
            FirewallDenyReason::DevKeyInProd,
        ),
        (
            "disallowed action class",
            FirewallRequest {
                action_class_bit: 1 << 7,
                ..nominal_local_req(b"store/manifest.json", 64)
            },
            FirewallDenyReason::ActionNotAllowed,
        ),
        (
            "capability escalation",
            FirewallRequest {
                grant_rights_mask: 0x0003,
                req_rights_mask: 0x0007,
                ..nominal_local_req(b"store/manifest.json", 64)
            },
            FirewallDenyReason::CapEscalation,
        ),
        (
            "zero capability request",
            FirewallRequest {
                req_rights_mask: 0,
                ..nominal_local_req(b"store/manifest.json", 64)
            },
            FirewallDenyReason::CapEscalation,
        ),
        (
            "path traversal ../etc/passwd",
            nominal_local_req(b"../etc/passwd", 64),
            FirewallDenyReason::PathConfinement,
        ),
        (
            "absolute path /etc/shadow",
            nominal_local_req(b"/etc/shadow", 64),
            FirewallDenyReason::PathConfinement,
        ),
        (
            "NUL byte smuggling",
            nominal_local_req(b"store/ok\0hidden", 64),
            FirewallDenyReason::PathConfinement,
        ),
        (
            "backslash escape",
            nominal_local_req(b"store\\escape", 64),
            FirewallDenyReason::PathConfinement,
        ),
        (
            "non-ASCII path byte",
            nominal_local_req(b"store/\xFFbad", 64),
            FirewallDenyReason::PathConfinement,
        ),
        (
            "oversized path > 64 B",
            nominal_local_req(&oversized_path, 64),
            FirewallDenyReason::BadFrame,
        ),
        (
            "denied egress port 22",
            FirewallRequest {
                action_class_bit: ACTION_NET_EGRESS,
                egress_class_mask: EGRESS_CLASS_TLS,
                egress_port: 22,
                ..nominal_local_req(b"net/ssh", 64)
            },
            FirewallDenyReason::EgressNotAllowed,
        ),
        (
            "denied egress class bit",
            FirewallRequest {
                action_class_bit: ACTION_NET_EGRESS,
                egress_class_mask: 1 << 5,
                egress_port: 443,
                ..nominal_local_req(b"net/raw", 64)
            },
            FirewallDenyReason::EgressNotAllowed,
        ),
        (
            "egress port without class bit",
            FirewallRequest {
                action_class_bit: ACTION_NET_EGRESS,
                egress_class_mask: 0,
                egress_port: 443,
                ..nominal_local_req(b"net/no-class", 64)
            },
            FirewallDenyReason::EgressNotAllowed,
        ),
        (
            "budget exhaustion (+1 byte over)",
            nominal_local_req(b"store/large.bin", expected_remaining + 1),
            FirewallDenyReason::BudgetExhausted,
        ),
        (
            "budget u64 overflow guard",
            nominal_local_req(b"store/overflow.bin", u64::MAX),
            FirewallDenyReason::BudgetExhausted,
        ),
    ];

    for (label, req, expected_reason) in cases {
        let outcome = fw
            .evaluate_firewall_request(port, req)
            .unwrap_or_else(|e| panic!("firewall must deny `{label}` cleanly: {e}"));
        match outcome {
            FirewallEvalOutcome::Deny(d) => {
                assert_eq!(
                    d.reason, *expected_reason,
                    "wrong deny reason for `{label}`"
                );
                assert_eq!(
                    d.raw_rc,
                    i64::try_from(expected_reason.as_u64()).expect("fits i64")
                );
                assert_eq!(
                    d.remaining_budget, expected_remaining,
                    "DENY must never consume byte budget (`{label}`)"
                );
                assert_eq!(d.generation, expected_gen);
            }
            FirewallEvalOutcome::Allow(_) => {
                panic!("adversarial vector `{label}` MUST NOT be allowed!")
            }
        }
        assert_eq!(fw.remaining_budget().expect("rem"), expected_remaining);
    }
}

#[test]
fn stage1_firewall_npkg_v3_live_silicon_and_atomic_wx_hotswap_baseline_to_regalloc() {
    let fx = Stage1FirewallFixture::get();
    assert_eq!(fx.fw_baseline.ssa_blake3, fx.fw_regalloc.ssa_blake3);
    assert_ne!(fx.fw_baseline.exec_bytes, fx.fw_regalloc.exec_bytes);
    assert!(
        fx.fw_regalloc.exec_bytes.len() < fx.fw_baseline.exec_bytes.len(),
        "regalloc ({} B) must shrink baseline ({} B)",
        fx.fw_regalloc.exec_bytes.len(),
        fx.fw_baseline.exec_bytes.len()
    );

    let mut port = NativeX86Stage1FirewallPort::new(512 * 1024);
    let base_handle = admit_firewall_pkg(fx, &mut port, &fx.fw_baseline.npkg_bytes)
        .expect("admit baseline noble_firewall_step .npkg v3");
    assert_eq!(base_handle.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert_eq!(port.active_rx_region_count(), 1);
    let old_region = base_handle.sealed_region();

    let policy_cfg = prod_firewall_policy(1024, 8);
    let mut fw = Stage1AdmittedFirewallKernel::from_stage0_handle(base_handle, &port, &policy_cfg)
        .expect("wrap baseline firewall handle");
    assert_eq!(fw.generation(), 1);
    assert_eq!(fw.remaining_budget().expect("rem"), 1024);

    // Positive ALLOW #1 (local read) on baseline silicon.
    let allow1 = fw
        .evaluate_firewall_request(&port, &nominal_local_req(b"store/manifest.json", 256))
        .expect("baseline ALLOW #1");
    match allow1 {
        FirewallEvalOutcome::Allow(permit) => {
            assert_eq!(permit.generation(), 1);
            assert_eq!(permit.charged_bytes(), 256);
            assert_eq!(permit.remaining_budget(), 768);
            assert_eq!(permit.action_class_bit(), ACTION_FS_READ);
            assert_ne!(permit.request_blake3(), &[0u8; 32]);
        }
        FirewallEvalOutcome::Deny(d) => panic!("expected ALLOW #1, got DENY: {d:?}"),
    }

    // Positive ALLOW #2 (explicitly permitted HTTPS egress port 443) on baseline silicon.
    let egress_ok_req = FirewallRequest {
        action_class_bit: ACTION_NET_EGRESS,
        egress_class_mask: EGRESS_CLASS_TLS,
        egress_port: 443,
        ..nominal_local_req(b"api/v1/attest", 128)
    };
    let allow2 = fw
        .evaluate_firewall_request(&port, &egress_ok_req)
        .expect("baseline ALLOW #2");
    match allow2 {
        FirewallEvalOutcome::Allow(permit) => {
            assert_eq!(permit.generation(), 1);
            assert_eq!(permit.charged_bytes(), 128);
            assert_eq!(permit.remaining_budget(), 640);
            assert_eq!(permit.egress_port(), 443);
        }
        FirewallEvalOutcome::Deny(d) => panic!("expected ALLOW #2, got DENY: {d:?}"),
    }

    // All 16 adversarial DENY vectors on baseline silicon (budget stays 640!).
    assert_all_adversarial_denials_on_live_silicon(&mut fw, &port, 640, 1);
    assert_eq!(fw.allowed_op_count().expect("ops"), 2);
    assert_eq!(fw.denied_op_count().expect("denied"), 16);

    // Atomic W^X Hot-Swap: baseline -> regalloc (proves generation 1 -> 2 & old RX revocation!).
    let reg_handle = admit_firewall_pkg(fx, &mut port, &fx.fw_regalloc.npkg_bytes)
        .expect("admit regalloc noble_firewall_step .npkg v3");
    assert_eq!(port.active_rx_region_count(), 2);
    let new_region = reg_handle.sealed_region();

    let swap_receipt = fw
        .hot_swap_firewall_kernel(&mut port, reg_handle)
        .expect("atomic W^X hot-swap baseline -> regalloc");
    assert_eq!(swap_receipt.generation(), 2);
    assert!(swap_receipt.old_region_revoked());
    assert_eq!(swap_receipt.old_sealed_region(), old_region);
    assert_eq!(swap_receipt.new_sealed_region(), new_region);
    assert_ne!(
        swap_receipt.old_exec_text_blake3(),
        swap_receipt.new_exec_text_blake3()
    );
    assert_eq!(
        port.revocable_state(old_region.region_id()),
        Some(RevocableRxState::GuardUnmapped),
        "displaced baseline RX page must be immediately revoked to GuardUnmapped"
    );
    assert_eq!(port.active_rx_region_count(), 1);
    assert_eq!(fw.generation(), 2);
    // Monotonic accounting MUST NOT reset across hot-swap!
    assert_eq!(fw.remaining_budget().expect("rem after swap"), 640);
    assert_eq!(fw.spent_bytes().expect("spent after swap"), 384);
    assert_eq!(fw.allowed_op_count().expect("ops after swap"), 2);

    // Re-run positive ALLOW + all 16 adversarial DENY vectors on live regalloc silicon!
    let allow3 = fw
        .evaluate_firewall_request(
            &port,
            &FirewallRequest {
                action_class_bit: ACTION_NET_EGRESS,
                egress_class_mask: EGRESS_CLASS_DNS,
                egress_port: 53,
                ..nominal_local_req(b"dns/resolve", 240)
            },
        )
        .expect("regalloc ALLOW #3");
    match allow3 {
        FirewallEvalOutcome::Allow(permit) => {
            assert_eq!(permit.generation(), 2);
            assert_eq!(permit.charged_bytes(), 240);
            assert_eq!(permit.remaining_budget(), 400);
            assert_eq!(permit.egress_port(), 53);
        }
        FirewallEvalOutcome::Deny(d) => panic!("expected ALLOW #3 on regalloc, got DENY: {d:?}"),
    }

    assert_all_adversarial_denials_on_live_silicon(&mut fw, &port, 400, 2);

    // Drain remaining 400 bytes exactly -> ALLOW, then 1 more byte -> DENY BudgetExhausted.
    let drain = fw
        .evaluate_firewall_request(&port, &nominal_local_req(b"store/final.bin", 400))
        .expect("drain exact remaining budget");
    match drain {
        FirewallEvalOutcome::Allow(p) => assert_eq!(p.remaining_budget(), 0),
        FirewallEvalOutcome::Deny(d) => panic!("exact drain must ALLOW, got {d:?}"),
    }
    let post_drain = fw
        .evaluate_firewall_request(&port, &nominal_local_req(b"store/over.bin", 1))
        .expect("post-drain 1 byte");
    assert!(matches!(
        post_drain,
        FirewallEvalOutcome::Deny(d) if d.reason == FirewallDenyReason::BudgetExhausted
    ));

    // Bit-identical `%ctx` parity between fresh baseline and fresh regalloc runs.
    let mut ctx_snapshots = Vec::new();
    for pkg in [&fx.fw_baseline, &fx.fw_regalloc] {
        let mut p = NativeX86Stage1FirewallPort::new(256 * 1024);
        let h = admit_firewall_pkg(fx, &mut p, &pkg.npkg_bytes).expect("admit for parity");
        let mut k =
            Stage1AdmittedFirewallKernel::from_stage0_handle(h, &p, &prod_firewall_policy(500, 2))
                .expect("wrap for parity");
        let _ = k
            .evaluate_firewall_request(&p, &nominal_local_req(b"a/b.txt", 100))
            .expect("op1");
        let _ = k
            .evaluate_firewall_request(&p, &nominal_local_req(b"../escape", 10))
            .expect("deny1");
        let _ = k
            .evaluate_firewall_request(&p, &nominal_local_req(b"c/d.txt", 50))
            .expect("op2");
        // 3rd op hits rate limit max_ops == 2 -> BudgetExhausted!
        let rate_limited = k
            .evaluate_firewall_request(&p, &nominal_local_req(b"e/f.txt", 1))
            .expect("rate limit op3");
        assert!(matches!(
            rate_limited,
            FirewallEvalOutcome::Deny(d) if d.reason == FirewallDenyReason::BudgetExhausted
        ));
        ctx_snapshots.push(*k.ctx_snapshot());
    }
    assert_eq!(
        ctx_snapshots[0], ctx_snapshots[1],
        "baseline and regalloc noble_firewall_step must produce bit-identical %ctx state"
    );
}

#[test]
fn stage1_firewall_tamper_wrong_symbol_io_mutation_and_revoked_region_refusals() {
    let fx = Stage1FirewallFixture::get();

    // 1. 1-bit RX code tamper MUST fail closed at Stage-0 admission with
    //    `E_NPKG_V3_CODE_BINDING_MISMATCH` BEFORE mapping any RX page!
    let mut tamper_port = NativeX86Stage1FirewallPort::new(256 * 1024);
    let tamper_err = admit_firewall_pkg(fx, &mut tamper_port, &fx.tampered_fw_npkg)
        .expect_err("1-bit tampered firewall .npkg v3 must fail closed");
    assert_eq!(tamper_err.code(), E_NPKG_V3_CODE_BINDING_MISMATCH);
    assert_eq!(
        tamper_port.active_rx_region_count(),
        0,
        "tampered firewall .npkg v3 must map ZERO RX pages"
    );

    // 2. Wrong-symbol Stage-0 handle MUST be rejected by `from_stage0_handle`.
    let mut wrong_port = NativeX86Stage1FirewallPort::new(256 * 1024);
    let wrong_auth = pinned_auth(&fx.wrong_symbol_fw_npkg);
    let (wrong_stmts, wrong_bindings) = fx.policy_maps("unrelated_firewall_symbol");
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
        "unrelated_firewall_symbol",
        &fx.wrong_symbol_fw_npkg,
        &wrong_auth,
        &wrong_policy,
    )
    .expect("admit wrong-symbol fixture");
    let sym_err = Stage1AdmittedFirewallKernel::from_stage0_handle(
        wrong_handle,
        &wrong_port,
        &prod_firewall_policy(1024, 4),
    )
    .expect_err("wrong symbol must fail closed");
    assert_eq!(sym_err.code(), E_FIREWALL_NPKG_SYMBOL_MISMATCH);

    // 3. Read-only `%io` mutation negative control -> E_STAGE1_TCB_IO_MUTATED, `%ctx` unchanged.
    let mut mut_port = MutatingIoPort {
        inner: NativeX86Stage1FirewallPort::new(256 * 1024),
    };
    let mut_handle = admit_firewall_pkg(fx, &mut mut_port, &fx.fw_baseline.npkg_bytes)
        .expect("admit for io mut test");
    let mut mut_fw = Stage1AdmittedFirewallKernel::from_stage0_handle(
        mut_handle,
        &mut_port,
        &prod_firewall_policy(1024, 4),
    )
    .expect("wrap for io mut test");
    let ctx_before = *mut_fw.ctx_snapshot();
    let io_err = mut_fw
        .evaluate_firewall_request(&mut_port, &nominal_local_req(b"store/a.txt", 64))
        .expect_err("mutated %io must fail closed");
    assert_eq!(io_err.code(), E_STAGE1_TCB_IO_MUTATED);
    assert_eq!(
        mut_fw.ctx_snapshot(),
        &ctx_before,
        "%io violation must not commit state changes to %ctx"
    );

    // 4. Revoked RX region MUST be rejected by `from_stage0_handle`.
    let mut rev_port = NativeX86Stage1FirewallPort::new(256 * 1024);
    let rev_handle = admit_firewall_pkg(fx, &mut rev_port, &fx.fw_baseline.npkg_bytes)
        .expect("admit for revoke test");
    rev_port
        .revoke_rx_region(rev_handle.sealed_region())
        .expect("revoke rx region");
    let rev_err = Stage1AdmittedFirewallKernel::from_stage0_handle(
        rev_handle,
        &rev_port,
        &prod_firewall_policy(1024, 4),
    )
    .expect_err("revoked RX region must fail closed");
    assert_eq!(rev_err.code(), E_STAGE1_TCB_SEAL_STATE_INVALID);
}

fn nominal_hotswap_candidate(
    cand_gen: u64,
    spec_id: [u8; 32],
    stack_bound: u64,
    ct_tier: u64,
    dep_closure_hash: [u8; 32],
    code_bytes: u64,
) -> StoreRouteCandidate {
    StoreRouteCandidate {
        cand_gen,
        cand_spec_id: spec_id,
        cand_stack_bound: stack_bound,
        cand_ct_tier: ct_tier,
        cand_dep_closure_hash: dep_closure_hash,
        cand_code_bytes: code_bytes,
        max_code_bytes: 8192,
        is_hotswap: true,
        old_revoked: true,
    }
}

fn assert_all_store_router_denials_on_live_silicon(
    router: &mut Stage1AdmittedStoreRouterKernel,
    port: &NativeX86Stage1FirewallPort,
    active_gen: u64,
    active_spec_id: [u8; 32],
    active_stack_bound: u64,
    active_ct_tier: u64,
    active_dep_hash: [u8; 32],
    expected_route_count: u64,
    expected_router_gen: u64,
) {
    let mut drifted_spec = active_spec_id;
    drifted_spec[31] ^= 0x01;
    let dep_next = [0xC3u8; 32];
    let base_valid = nominal_hotswap_candidate(
        active_gen + 1,
        active_spec_id,
        active_stack_bound,
        active_ct_tier,
        dep_next,
        1550,
    );

    let cases: &[(&str, StoreRouteCandidate, StoreRouteDenyReason)] = &[
        (
            "zero cand_spec_id",
            StoreRouteCandidate {
                cand_spec_id: [0u8; 32],
                ..base_valid
            },
            StoreRouteDenyReason::ZeroSpecId,
        ),
        (
            "1-bit spec_id drift on hot-swap",
            StoreRouteCandidate {
                cand_spec_id: drifted_spec,
                ..base_valid
            },
            StoreRouteDenyReason::SpecDrift,
        ),
        (
            "generation replay (cand_gen == active_gen)",
            StoreRouteCandidate {
                cand_gen: active_gen,
                ..base_valid
            },
            StoreRouteDenyReason::GenRollback,
        ),
        (
            "generation rollback (cand_gen < active_gen)",
            StoreRouteCandidate {
                cand_gen: active_gen - 1,
                ..base_valid
            },
            StoreRouteDenyReason::GenRollback,
        ),
        (
            "stack budget regression (+1 byte)",
            StoreRouteCandidate {
                cand_stack_bound: active_stack_bound + 1,
                ..base_valid
            },
            StoreRouteDenyReason::StackRegression,
        ),
        (
            "constant-time tier downgrade (-1 tier)",
            StoreRouteCandidate {
                cand_ct_tier: active_ct_tier - 1,
                ..base_valid
            },
            StoreRouteDenyReason::CtDowngrade,
        ),
        (
            "zero code bytes",
            StoreRouteCandidate {
                cand_code_bytes: 0,
                ..base_valid
            },
            StoreRouteDenyReason::CodeSizeBounds,
        ),
        (
            "code bytes exceeding max_code_bytes",
            StoreRouteCandidate {
                cand_code_bytes: 8193,
                max_code_bytes: 8192,
                ..base_valid
            },
            StoreRouteDenyReason::CodeSizeBounds,
        ),
        (
            "zero max_code_bytes",
            StoreRouteCandidate {
                max_code_bytes: 0,
                ..base_valid
            },
            StoreRouteDenyReason::CodeSizeBounds,
        ),
        (
            "unrevoked incumbent RX generation on hot-swap",
            StoreRouteCandidate {
                old_revoked: false,
                ..base_valid
            },
            StoreRouteDenyReason::OldNotRevoked,
        ),
        (
            "zero dependency closure hash (dep-cut tamper)",
            StoreRouteCandidate {
                cand_dep_closure_hash: [0u8; 32],
                ..base_valid
            },
            StoreRouteDenyReason::ZeroDepClosure,
        ),
        (
            "is_hotswap=false spoof on active slot",
            StoreRouteCandidate {
                is_hotswap: false,
                cand_spec_id: drifted_spec,
                ..base_valid
            },
            StoreRouteDenyReason::BadFrame,
        ),
    ];

    for (label, cand, expected_reason) in cases {
        let outcome = router
            .evaluate_route_candidate(port, cand)
            .unwrap_or_else(|e| panic!("store router must deny `{label}` cleanly: {e}"));
        match outcome {
            StoreRouteOutcome::Deny(d) => {
                assert_eq!(
                    d.reason, *expected_reason,
                    "wrong store-router deny reason for `{label}`"
                );
                assert_eq!(
                    d.raw_rc,
                    i64::try_from(expected_reason.as_u64()).expect("fits i64")
                );
                assert_eq!(d.active_gen, active_gen);
                assert_eq!(d.active_stack_bound, active_stack_bound);
                assert_eq!(d.active_ct_tier, active_ct_tier);
                assert_eq!(d.router_generation, expected_router_gen);
            }
            StoreRouteOutcome::Admit(_) => {
                panic!("adversarial store-route vector `{label}` MUST NOT be admitted!");
            }
        }
        assert_eq!(router.active_gen().expect("gen"), active_gen);
        assert_eq!(router.active_spec_id().expect("spec"), active_spec_id);
        assert_eq!(
            router.active_stack_bound().expect("stack"),
            active_stack_bound
        );
        assert_eq!(router.active_ct_tier().expect("ct"), active_ct_tier);
        assert_eq!(
            router.active_dep_closure_hash().expect("dep"),
            active_dep_hash
        );
        assert_eq!(router.route_count().expect("routes"), expected_route_count);
    }
}

#[test]
fn stage1_store_router_npkg_v3_live_silicon_and_atomic_wx_hotswap_baseline_to_regalloc() {
    let fx = Stage1FirewallFixture::get();
    assert_eq!(fx.router_baseline.ssa_blake3, fx.router_regalloc.ssa_blake3);
    assert_ne!(fx.router_baseline.exec_bytes, fx.router_regalloc.exec_bytes);
    assert!(
        fx.router_regalloc.exec_bytes.len() < fx.router_baseline.exec_bytes.len(),
        "store-router regalloc ({} B) must shrink baseline ({} B)",
        fx.router_regalloc.exec_bytes.len(),
        fx.router_baseline.exec_bytes.len()
    );
    assert!(
        fx.router_regalloc.stack_bound_bytes < fx.router_baseline.stack_bound_bytes,
        "store-router regalloc stack ({} B) must shrink baseline stack ({} B)",
        fx.router_regalloc.stack_bound_bytes,
        fx.router_baseline.stack_bound_bytes
    );

    let mut port = NativeX86Stage1FirewallPort::new(512 * 1024);
    let base_handle = admit_store_router_pkg(fx, &mut port, &fx.router_baseline.npkg_bytes)
        .expect("admit baseline noble_store_route_step .npkg v3");
    assert_eq!(base_handle.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert_eq!(port.active_rx_region_count(), 1);
    let old_region = base_handle.sealed_region();

    let mut router = Stage1AdmittedStoreRouterKernel::from_stage0_handle(base_handle, &port)
        .expect("wrap baseline store-router handle");
    assert_eq!(router.generation(), 1);
    assert_eq!(router.active_gen().expect("init gen"), 0);
    assert_eq!(router.route_count().expect("init routes"), 0);

    let frozen_spec = [0x5Au8; 32];
    let dep_v1 = [0xA1u8; 32];
    let dep_v2 = [0xB2u8; 32];
    let dep_v3 = [0xC3u8; 32];

    // Fail-closed initial control: is_hotswap=true on empty slot -> BadFrame.
    let bad_empty_hs = router
        .evaluate_route_candidate(
            &port,
            &nominal_hotswap_candidate(1, frozen_spec, 1024, 2, dep_v1, 4046),
        )
        .expect("evaluate is_hotswap=true on empty slot");
    assert!(matches!(
        bad_empty_hs,
        StoreRouteOutcome::Deny(d) if d.reason == StoreRouteDenyReason::BadFrame
    ));

    // Fail-closed initial control: cand_gen == 0 on initial install -> GenRollback.
    let bad_zero_gen = router
        .evaluate_route_candidate(
            &port,
            &StoreRouteCandidate {
                cand_gen: 0,
                cand_spec_id: frozen_spec,
                cand_stack_bound: 1024,
                cand_ct_tier: 2,
                cand_dep_closure_hash: dep_v1,
                cand_code_bytes: 4046,
                max_code_bytes: 8192,
                is_hotswap: false,
                old_revoked: false,
            },
        )
        .expect("evaluate cand_gen=0 on initial install");
    assert!(matches!(
        bad_zero_gen,
        StoreRouteOutcome::Deny(d) if d.reason == StoreRouteDenyReason::GenRollback
    ));

    // Positive initial route install (gen=1, stack=1024, ct=2) on baseline silicon.
    let init_outcome = router
        .evaluate_route_candidate(
            &port,
            &StoreRouteCandidate {
                cand_gen: 1,
                cand_spec_id: frozen_spec,
                cand_stack_bound: 1024,
                cand_ct_tier: 2,
                cand_dep_closure_hash: dep_v1,
                cand_code_bytes: 4046,
                max_code_bytes: 8192,
                is_hotswap: false,
                old_revoked: false,
            },
        )
        .expect("baseline initial route install");
    match init_outcome {
        StoreRouteOutcome::Admit(permit) => {
            assert_eq!(permit.router_generation(), 1);
            assert_eq!(permit.admitted_gen(), 1);
            assert_eq!(permit.spec_id(), &frozen_spec);
            assert_eq!(permit.stack_bound_bytes(), 1024);
            assert_eq!(permit.ct_tier(), 2);
            assert_eq!(permit.dep_closure_hash(), &dep_v1);
            assert_eq!(permit.code_bytes(), 4046);
            assert_eq!(permit.route_count(), 1);
            assert!(!permit.is_hotswap());
            assert_ne!(permit.request_blake3(), &[0u8; 32]);
        }
        StoreRouteOutcome::Deny(d) => panic!("expected initial ADMIT_ROUTE, got DENY: {d:?}"),
    }

    // All 12 adversarial routing/subtyping/downgrade/spec-drift/dep-cut controls on baseline silicon!
    assert_all_store_router_denials_on_live_silicon(
        &mut router,
        &port,
        1,
        frozen_spec,
        1024,
        2,
        dep_v1,
        1,
        1,
    );

    // Positive refinement hot-swap #1 (gen=2, tighter stack=512, higher ct=3) on baseline silicon.
    let swap1 = router
        .evaluate_route_candidate(
            &port,
            &nominal_hotswap_candidate(2, frozen_spec, 512, 3, dep_v2, 2048),
        )
        .expect("baseline refinement hot-swap #1");
    match swap1 {
        StoreRouteOutcome::Admit(permit) => {
            assert_eq!(permit.router_generation(), 1);
            assert_eq!(permit.admitted_gen(), 2);
            assert_eq!(permit.stack_bound_bytes(), 512);
            assert_eq!(permit.ct_tier(), 3);
            assert_eq!(permit.dep_closure_hash(), &dep_v2);
            assert_eq!(permit.code_bytes(), 2048);
            assert_eq!(permit.route_count(), 2);
            assert!(permit.is_hotswap());
        }
        StoreRouteOutcome::Deny(d) => panic!("expected swap1 ADMIT_ROUTE, got DENY: {d:?}"),
    }
    assert_eq!(router.denied_count().expect("denied before swap"), 14);

    // Atomic W^X Hot-Swap of the router kernel itself: baseline -> regalloc!
    let reg_handle = admit_store_router_pkg(fx, &mut port, &fx.router_regalloc.npkg_bytes)
        .expect("admit regalloc noble_store_route_step .npkg v3");
    assert_eq!(port.active_rx_region_count(), 2);
    let new_region = reg_handle.sealed_region();

    let swap_receipt = router
        .hot_swap_router_kernel(&mut port, reg_handle)
        .expect("atomic W^X hot-swap router baseline -> regalloc");
    assert_eq!(swap_receipt.generation(), 2);
    assert!(swap_receipt.old_region_revoked());
    assert_eq!(swap_receipt.old_sealed_region(), old_region);
    assert_eq!(swap_receipt.new_sealed_region(), new_region);
    assert_ne!(
        swap_receipt.old_exec_text_blake3(),
        swap_receipt.new_exec_text_blake3()
    );
    assert_eq!(
        port.revocable_state(old_region.region_id()),
        Some(RevocableRxState::GuardUnmapped),
        "displaced baseline router RX page must be immediately revoked to GuardUnmapped"
    );
    assert_eq!(port.active_rx_region_count(), 1);
    assert_eq!(router.generation(), 2);
    // Active CAS slot state MUST be preserved monotonically across router hot-swap!
    assert_eq!(router.active_gen().expect("gen after swap"), 2);
    assert_eq!(
        router.active_spec_id().expect("spec after swap"),
        frozen_spec
    );
    assert_eq!(router.active_stack_bound().expect("stack after swap"), 512);
    assert_eq!(router.active_ct_tier().expect("ct after swap"), 3);
    assert_eq!(
        router.active_dep_closure_hash().expect("dep after swap"),
        dep_v2
    );
    assert_eq!(router.route_count().expect("routes after swap"), 2);

    // Positive refinement hot-swap #2 (gen=3, tighter stack=240, equal ct=3) on LIVE REGALLOC silicon!
    let swap2 = router
        .evaluate_route_candidate(
            &port,
            &nominal_hotswap_candidate(3, frozen_spec, 240, 3, dep_v3, 1550),
        )
        .expect("regalloc refinement hot-swap #2");
    match swap2 {
        StoreRouteOutcome::Admit(permit) => {
            assert_eq!(permit.router_generation(), 2);
            assert_eq!(permit.admitted_gen(), 3);
            assert_eq!(permit.stack_bound_bytes(), 240);
            assert_eq!(permit.ct_tier(), 3);
            assert_eq!(permit.dep_closure_hash(), &dep_v3);
            assert_eq!(permit.code_bytes(), 1550);
            assert_eq!(permit.route_count(), 3);
            assert!(permit.is_hotswap());
        }
        StoreRouteOutcome::Deny(d) => panic!("expected swap2 ADMIT_ROUTE on regalloc, got {d:?}"),
    }

    // Re-run all 12 adversarial routing/subtyping controls on live regalloc silicon!
    assert_all_store_router_denials_on_live_silicon(
        &mut router,
        &port,
        3,
        frozen_spec,
        240,
        3,
        dep_v3,
        3,
        2,
    );
    assert_eq!(router.active_code_bytes().expect("code bytes"), 1550);
    assert_eq!(router.denied_count().expect("total denied"), 26);

    // Bit-identical `%ctx` parity between fresh baseline and fresh regalloc runs.
    let mut ctx_snapshots = Vec::new();
    for pkg in [&fx.router_baseline, &fx.router_regalloc] {
        let mut p = NativeX86Stage1FirewallPort::new(256 * 1024);
        let h = admit_store_router_pkg(fx, &mut p, &pkg.npkg_bytes).expect("admit for parity");
        let mut k =
            Stage1AdmittedStoreRouterKernel::from_stage0_handle(h, &p).expect("wrap for parity");
        let _ = k
            .evaluate_route_candidate(
                &p,
                &StoreRouteCandidate {
                    cand_gen: 1,
                    cand_spec_id: frozen_spec,
                    cand_stack_bound: 1024,
                    cand_ct_tier: 2,
                    cand_dep_closure_hash: dep_v1,
                    cand_code_bytes: 4046,
                    max_code_bytes: 8192,
                    is_hotswap: false,
                    old_revoked: false,
                },
            )
            .expect("init route");
        let _ = k
            .evaluate_route_candidate(
                &p,
                &nominal_hotswap_candidate(2, [0x99u8; 32], 512, 3, dep_v2, 1550),
            )
            .expect("deny drift");
        let _ = k
            .evaluate_route_candidate(
                &p,
                &nominal_hotswap_candidate(2, frozen_spec, 240, 3, dep_v2, 1550),
            )
            .expect("valid swap");
        ctx_snapshots.push(*k.ctx_snapshot());
    }
    assert_eq!(
        ctx_snapshots[0], ctx_snapshots[1],
        "baseline and regalloc noble_store_route_step must produce bit-identical %ctx state"
    );
}

#[test]
fn stage1_store_router_tamper_wrong_symbol_bad_op_io_mutation_and_revoked_refusals() {
    let fx = Stage1FirewallFixture::get();

    // 1. 1-bit RX code tamper MUST fail closed at Stage-0 admission with
    //    `E_NPKG_V3_CODE_BINDING_MISMATCH` BEFORE mapping any RX page!
    let mut tamper_port = NativeX86Stage1FirewallPort::new(256 * 1024);
    let tamper_err = admit_store_router_pkg(fx, &mut tamper_port, &fx.tampered_router_npkg)
        .expect_err("1-bit tampered store-router .npkg v3 must fail closed");
    assert_eq!(tamper_err.code(), E_NPKG_V3_CODE_BINDING_MISMATCH);
    assert_eq!(
        tamper_port.active_rx_region_count(),
        0,
        "tampered store-router .npkg v3 must map ZERO RX pages"
    );

    // 2. Wrong-symbol Stage-0 handle MUST be rejected by `from_stage0_handle`.
    let mut wrong_port = NativeX86Stage1FirewallPort::new(256 * 1024);
    let wrong_auth = pinned_auth(&fx.wrong_symbol_router_npkg);
    let (wrong_stmts, wrong_bindings) = fx.policy_maps("unrelated_router_symbol");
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
        "unrelated_router_symbol",
        &fx.wrong_symbol_router_npkg,
        &wrong_auth,
        &wrong_policy,
    )
    .expect("admit wrong-symbol router fixture");
    let sym_err = Stage1AdmittedStoreRouterKernel::from_stage0_handle(wrong_handle, &wrong_port)
        .expect_err("wrong router symbol must fail closed");
    assert_eq!(sym_err.code(), E_STORE_ROUTER_NPKG_SYMBOL_MISMATCH);

    // 3. Read-only `%io` mutation negative control -> E_STAGE1_TCB_IO_MUTATED, `%ctx` unchanged.
    let mut mut_port = MutatingIoPort {
        inner: NativeX86Stage1FirewallPort::new(256 * 1024),
    };
    let mut_handle = admit_store_router_pkg(fx, &mut mut_port, &fx.router_baseline.npkg_bytes)
        .expect("admit router for io mut test");
    let mut mut_router = Stage1AdmittedStoreRouterKernel::from_stage0_handle(mut_handle, &mut_port)
        .expect("wrap router for io mut test");
    let ctx_before = *mut_router.ctx_snapshot();
    let io_err = mut_router
        .evaluate_route_candidate(
            &mut_port,
            &StoreRouteCandidate {
                cand_gen: 1,
                cand_spec_id: [0x11u8; 32],
                cand_stack_bound: 512,
                cand_ct_tier: 2,
                cand_dep_closure_hash: [0x22u8; 32],
                cand_code_bytes: 1550,
                max_code_bytes: 8192,
                is_hotswap: false,
                old_revoked: false,
            },
        )
        .expect_err("mutated %io must fail closed");
    assert_eq!(io_err.code(), E_STAGE1_TCB_IO_MUTATED);
    assert_eq!(
        mut_router.ctx_snapshot(),
        &ctx_before,
        "%io violation must not commit state changes to %ctx"
    );

    // 4. Revoked RX region MUST be rejected by `from_stage0_handle`.
    let mut rev_port = NativeX86Stage1FirewallPort::new(256 * 1024);
    let rev_handle = admit_store_router_pkg(fx, &mut rev_port, &fx.router_baseline.npkg_bytes)
        .expect("admit router for revoke test");
    rev_port
        .revoke_rx_region(rev_handle.sealed_region())
        .expect("revoke router rx region");
    let rev_err = Stage1AdmittedStoreRouterKernel::from_stage0_handle(rev_handle, &rev_port)
        .expect_err("revoked router RX region must fail closed");
    assert_eq!(rev_err.code(), E_STAGE1_TCB_SEAL_STATE_INVALID);

    // 5. Direct silicon verification of DENY_BAD_OP (1) and truncated frame DENY_BAD_FRAME (2).
    let mut raw_port = NativeX86Stage1FirewallPort::new(256 * 1024);
    let raw_handle = admit_store_router_pkg(fx, &mut raw_port, &fx.router_regalloc.npkg_bytes)
        .expect("admit regalloc router for raw op/len controls");
    let mut ctx = [0u8; STORE_ROUTER_CTX_BYTES];
    let mut io = [0u8; STORE_ROUTER_IO_BYTES];
    io[0..8].copy_from_slice(&STORE_ROUTER_REQ_MAGIC.to_le_bytes());
    let mut bad_op_args = Stage1CallArgs {
        buf0: &mut ctx,
        buf1: &mut io,
        op: 99,
        arg: i64::try_from(STORE_ROUTER_REQ_BYTES).expect("fits i64"),
    };
    let bad_op_rc = raw_port
        .invoke_sealed_4arg(
            raw_handle.sealed_region(),
            raw_handle.symbol_exec_offset(),
            raw_handle.symbol_size_bytes(),
            &mut bad_op_args,
        )
        .expect("raw bad_op invoke");
    assert_eq!(
        bad_op_rc,
        i64::try_from(StoreRouteDenyReason::BadOp.as_u64()).expect("fits i64")
    );

    let mut bad_len_args = Stage1CallArgs {
        buf0: &mut ctx,
        buf1: &mut io,
        op: 1,
        arg: 64,
    };
    let bad_len_rc = raw_port
        .invoke_sealed_4arg(
            raw_handle.sealed_region(),
            raw_handle.symbol_exec_offset(),
            raw_handle.symbol_size_bytes(),
            &mut bad_len_args,
        )
        .expect("raw bad_len invoke");
    assert_eq!(
        bad_len_rc,
        i64::try_from(StoreRouteDenyReason::BadFrame.as_u64()).expect("fits i64")
    );
}
