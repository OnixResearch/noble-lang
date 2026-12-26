#![cfg(feature = "std")]
#![forbid(unsafe_code)]
//! Live Stage-0 -> Stage-1 Self-Hosted `.npkg` v3 TCB Kernel Cutover E2E Tests.
//!
//! Compiles Noble's 18 real Stage-1 `.nssa` TCB kernels (`kernels/verify/tcb_cic_policy_gate.nssa`,
//! `kernels/verify/tcb_npkg_v3_header_check.nssa`, `kernels/verify/tcb_nld1_header_check.nssa`,
//! `kernels/verify/tcb_lms_envelope_gate.nssa`, `kernels/verify/tcb_nssa_definit_gate.nssa`,
//! `kernels/verify/tcb_elf_pvh_gate.nssa`, `kernels/verify/tcb_wx_seal_gate.nssa`,
//! `kernels/verify/tcb_manifest_pin_gate.nssa`, `kernels/verify/tcb_linked_subsumption_gate.nssa`,
//! `kernels/verify/tcb_option_b_custody_gate.nssa`, `kernels/verify/tcb_resource_bound_gate.nssa`,
//! `kernels/verify/tcb_sandbox_policy_gate.nssa`, `kernels/verify/tcb_wasm_t2_admit_gate.nssa`,
//! `kernels/verify/tcb_receipt_quorum_gate.nssa`, `kernels/verify/tcb_pilot_binding_gate.nssa`,
//! `kernels/verify/tcb_os_roles_gate.nssa`, `kernels/verify/tcb_claim_registry_gate.nssa`,
//! `kernels/verify/tcb_binary_delta_gate.nssa`) via `noble-lower` into real x86-64 machine
//! bytes, packages each into a real Lean-4.35-proved, code-bound `.npkg` v3 container, admits and
//! RX-seals all 18 through Stage 0 (`admit_stage1_tcb_kernel`) into ONE
//! `Stage1SelfHostedTcbRegistry`, and executes the sealed native x86-64 machine bytes live on the
//! host CPU with 100% parity against Verus and reference specifications (ZERO Rust fallback).

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use noble_embed::spec_hotswap::{
    RevocableExecMemoryPort, RevocableInMemoryExecPort, RevocableRxState,
    E_EXEC_MEM_ALREADY_REVOKED,
};
use noble_embed::stage1_store_boot::{
    admit_stage1_tcb_kernel, encode_stage1_binary_delta, encode_stage1_claim_registry,
    encode_stage1_linked_subsumption, encode_stage1_lms_envelope, encode_stage1_manifest_pin,
    encode_stage1_nssa_definit, encode_stage1_option_b_custody, encode_stage1_os_roles,
    encode_stage1_pilot_binding, encode_stage1_receipt_quorum, encode_stage1_resource_bound,
    encode_stage1_sandbox_policy, encode_stage1_wasm_t2_admit, encode_stage1_wx_seal,
    Stage1BinaryDeltaInput, Stage1BinaryDeltaSummary, Stage1CallArgs, Stage1ClaimRegistryInput,
    Stage1ClaimRegistrySummary, Stage1DispatchPolicy, Stage1ElfPvhSummary,
    Stage1LinkedSubsumptionInput, Stage1LinkedSubsumptionSummary, Stage1LmsEnvelopeInput,
    Stage1ManifestPinInput, Stage1ManifestPinSummary, Stage1NssaDefInitInput,
    Stage1OptionBCustodyInput, Stage1OptionBCustodySummary, Stage1OsRolesInput,
    Stage1OsRolesSummary, Stage1PilotBindingInput, Stage1PilotBindingSummary,
    Stage1ReceiptQuorumInput, Stage1ReceiptQuorumSummary, Stage1ResourceBoundInput,
    Stage1ResourceBoundSummary, Stage1SandboxPolicyInput, Stage1SandboxPolicySummary,
    Stage1SealedExec4ArgPort, Stage1SelfHostedTcbRegistry, Stage1TcbRole, Stage1WasmT2AdmitInput,
    Stage1WasmT2AdmitSummary, Stage1WxSealInput, Stage1WxSealSummary, E_STAGE1_TCB_INPUT_TOO_LARGE,
    E_STAGE1_TCB_IO_MUTATED, E_STAGE1_TCB_KERNEL_NOT_ADMITTED, E_STAGE1_TCB_SEAL_STATE_INVALID,
    STAGE1_BINARY_DELTA_HEADER_BYTES, STAGE1_BINARY_DELTA_MAGIC_LE, STAGE1_BINARY_DELTA_MAX_DECLS,
    STAGE1_BINARY_DELTA_MAX_EXPRS, STAGE1_BINARY_DELTA_MAX_LEVELS, STAGE1_BINARY_DELTA_MAX_NAMES,
    STAGE1_BINARY_DELTA_MAX_RECURSION_DEPTH, STAGE1_BINARY_DELTA_MAX_STRINGS,
    STAGE1_BINARY_DELTA_MAX_ULEB_HDR_BYTES, STAGE1_BINARY_DELTA_MAX_ULEB_WIDTH,
    STAGE1_BINARY_DELTA_MAX_WIRE_BYTES, STAGE1_BINARY_DELTA_MIN_ULEB_HDR_BYTES,
    STAGE1_BINARY_DELTA_VERSION_V1, STAGE1_CLAIM_DAG_CYCLE_BIT, STAGE1_CLAIM_DAG_MISSING_DEP_BIT,
    STAGE1_CLAIM_DAG_SELF_DEP_BIT, STAGE1_CLAIM_KIND_BYTE_REFINEMENT,
    STAGE1_CLAIM_KIND_IMAGE_COMPOSITION, STAGE1_CLAIM_KIND_MODEL_THEOREM,
    STAGE1_CLAIM_KIND_OBSERVED_RUN, STAGE1_CLAIM_KIND_SOURCE_PROPERTY, STAGE1_CLAIM_MAX_DAG_DEPTH,
    STAGE1_CLAIM_MAX_DEPS, STAGE1_CLAIM_MAX_NODES, STAGE1_CLAIM_MAX_OBLIGATIONS,
    STAGE1_CLAIM_MAX_VERSION, STAGE1_CLAIM_PROV_ASSUMED, STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED,
    STAGE1_CLAIM_PROV_OBSERVED_ONLY, STAGE1_CLAIM_REGISTRY_SCHEMA_V2,
    STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT, STAGE1_CLAIM_VERMILION_VALID_MASK,
    STAGE1_CLAIM_VERMILION_Z3_INVOKED_BIT, STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT,
    STAGE1_LINKED_SUBSUMPTION_MAX_CALL_DEPTH, STAGE1_LMS_ENVELOPE_MAGIC,
    STAGE1_MANIFEST_ISA_AARCH64, STAGE1_MANIFEST_ISA_RISCV64, STAGE1_MANIFEST_ISA_X86_64,
    STAGE1_MANIFEST_MAX_ENTRIES, STAGE1_MANIFEST_PIN_SCHEMA_V2, STAGE1_NSSA_DEFINIT_MAGIC,
    STAGE1_OPTION_B_DEPTH_SPEC_VERIFIED, STAGE1_OPTION_B_MAX_CON_RON_JOBS,
    STAGE1_OPTION_B_NANODA_STACK_BYTES, STAGE1_OPTION_B_STMT_AUTHORITY_CONSUMER_OWNED,
    STAGE1_OPTION_B_STMT_AUTHORITY_LEGACY_CALLER_SUPPLIED,
    STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT, STAGE1_OS_ROLES_DMA_DOUBLE_FETCH_BIT,
    STAGE1_OS_ROLES_DMA_VALID_MASK, STAGE1_OS_ROLES_DMA_VOLATILE_BIT, STAGE1_OS_ROLES_MAX_ARITY,
    STAGE1_OS_ROLES_MAX_CALLEE_COUNT, STAGE1_OS_ROLES_MAX_CALL_DEPTH,
    STAGE1_OS_ROLES_MAX_FRAME_BYTES, STAGE1_OS_ROLES_PERMIT_AUTHORITY_BOUND_BIT,
    STAGE1_OS_ROLES_PERMIT_CONSUMES_BIT, STAGE1_OS_ROLES_PERMIT_REUSED_FORGED_BIT,
    STAGE1_OS_ROLES_PERMIT_VALID_MASK, STAGE1_OS_ROLES_SCHEMA_V2, STAGE1_PILOT_BINDING_SCHEMA_V1,
    STAGE1_PILOT_ISA_AARCH64, STAGE1_PILOT_ISA_RISCV64, STAGE1_PILOT_ISA_WASM32,
    STAGE1_PILOT_ISA_X86_64, STAGE1_PILOT_MAX_EXTENT_BYTES, STAGE1_PILOT_MAX_FRAGMENTS,
    STAGE1_PILOT_PROFILE_DYNAMIC_SO, STAGE1_PILOT_PROFILE_PORTABLE_WASM_T2,
    STAGE1_PILOT_PROFILE_RTL_HARDWARE, STAGE1_PILOT_PROFILE_STATIC_PVH,
    STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE, STAGE1_PILOT_REQUIRED_RESIDUAL_T1_RTL,
    STAGE1_PILOT_REQUIRED_RESIDUAL_T2_WASM, STAGE1_PILOT_RESIDUAL_COLD_FFI_GLUE,
    STAGE1_PILOT_RESIDUAL_CPU_SILICON, STAGE1_PILOT_RESIDUAL_MICROARCH_OOO,
    STAGE1_PILOT_RESIDUAL_VALID_MASK, STAGE1_PILOT_RESIDUAL_VERIFIER_BINS,
    STAGE1_PILOT_TIER_T1_NATIVE_BYTES, STAGE1_PILOT_TIER_T1_RTL_HARDWARE,
    STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE, STAGE1_RECEIPT_DEPTH_COMPILATION_VERIFIED,
    STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED, STAGE1_RECEIPT_DEPTH_STATEMENT_CHECKED,
    STAGE1_RECEIPT_PERMITTED_AXIOM_MASK, STAGE1_RECEIPT_PROV_MEASURED_NO_SMT,
    STAGE1_RECEIPT_PROV_MEASURED_SMT, STAGE1_RECEIPT_PROV_UNKNOWN,
    STAGE1_RECEIPT_QUORUM_CONSUMER_AUTH_BIT, STAGE1_RECEIPT_QUORUM_CON_RON_BIT,
    STAGE1_RECEIPT_QUORUM_LEAN435_BIT, STAGE1_RECEIPT_QUORUM_NANODA_BIT,
    STAGE1_RECEIPT_QUORUM_PARANOID_BIT, STAGE1_RECEIPT_QUORUM_REQUIRED_MASK,
    STAGE1_RECEIPT_QUORUM_TOOL_PINS_BIT, STAGE1_RECEIPT_Z3_FALSE, STAGE1_RECEIPT_Z3_NULL,
    STAGE1_RECEIPT_Z3_TRUE, STAGE1_RESOURCE_MAX_CALL_DEPTH, STAGE1_RESOURCE_MAX_CODE_BYTES,
    STAGE1_RESOURCE_MAX_STACK_BYTES, STAGE1_RESOURCE_MAX_STEP_BUDGET,
    STAGE1_SANDBOX_ISO_CAPS_DROPPED, STAGE1_SANDBOX_ISO_ENV_CLEARED,
    STAGE1_SANDBOX_ISO_HAS_STAGED_BASE, STAGE1_SANDBOX_ISO_LEAN_PATH_ORDERED,
    STAGE1_SANDBOX_ISO_NETWORK_DISABLED, STAGE1_SANDBOX_ISO_REQUIRED_BASE_MASK,
    STAGE1_SANDBOX_ISO_SECCOMP_ACTIVE, STAGE1_SANDBOX_ISO_USERNS_DISABLED,
    STAGE1_SANDBOX_ISO_VALID_MASK, STAGE1_SANDBOX_MAX_CPU_SECONDS, STAGE1_SANDBOX_MAX_EXPORT_BYTES,
    STAGE1_SANDBOX_MAX_NPROC, STAGE1_SANDBOX_MAX_RAM_BYTES, STAGE1_SANDBOX_MAX_SECCOMP_BPF_BYTES,
    STAGE1_SANDBOX_MAX_TMPFS_BYTES, STAGE1_SANDBOX_MAX_WALL_TIMEOUT_MS, STAGE1_SANDBOX_MOUNT_BASE,
    STAGE1_SANDBOX_MOUNT_IN, STAGE1_SANDBOX_MOUNT_NIX_STORE, STAGE1_SANDBOX_MOUNT_OUT,
    STAGE1_SANDBOX_MOUNT_PROTECTED_RO_MASK, STAGE1_SANDBOX_MOUNT_TMP,
    STAGE1_SANDBOX_MOUNT_VALID_MASK, STAGE1_SANDBOX_MOUNT_WORK, STAGE1_SANDBOX_STAGE_DIR_MODE,
    STAGE1_SANDBOX_STAGE_FILE_MODE, STAGE1_WASM_T2_IMPORT_POLICY_DENY_ALL,
    STAGE1_WASM_T2_IMPORT_POLICY_ENV_MEM_ONLY, STAGE1_WASM_T2_MAGIC_LE,
    STAGE1_WASM_T2_MAX_EXPORT_NAME_LEN, STAGE1_WASM_T2_MAX_MODULE_BYTES,
    STAGE1_WASM_T2_MIN_MODULE_BYTES, STAGE1_WASM_T2_REQUIRED_MASK_HOST_JIT,
    STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP, STAGE1_WASM_T2_RESIDUAL_CPU_SILICON,
    STAGE1_WASM_T2_RESIDUAL_MICROARCH, STAGE1_WASM_T2_RESIDUAL_VALID_MASK,
    STAGE1_WASM_T2_RESIDUAL_VERIFIED_INTERP, STAGE1_WASM_T2_RESIDUAL_VERIFIER_BINS,
    STAGE1_WASM_T2_TIER_HOST_JIT, STAGE1_WASM_T2_TIER_VERIFIED_INTERP, STAGE1_WASM_T2_VERSION_LE,
    STAGE1_WX_MAX_REGION_BYTES, STAGE1_WX_PROT_NONE, STAGE1_WX_PROT_RW, STAGE1_WX_PROT_RWX,
    STAGE1_WX_PROT_RX, STAGE1_WX_PROT_WX, STAGE1_WX_STATE_REVOKED, STAGE1_WX_STATE_RX_CLEAN,
    STAGE1_WX_STATE_STAGED_RW, STAGE1_WX_STATE_UNMAPPED,
};
use noble_embed::EmbedError;
use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_pcc_elf_core::binary_delta_core::{
    decode_uleb128_bounded, verify_nld1_header_envelope, NLD1_HEADER_BYTES, NLD1_MAGIC,
    NLD1_VERSION, ULEB128_MAX_BYTES_U64,
};
use noble_pcc_elf_core::npkg_header_core::{
    parse_npkg_v3_proof_table_header, validate_npkg_file_sections_disjoint,
    validate_single_executable_container_magic, NPKG_PROOF_TABLE_MAGIC,
};
use noble_pcc_elf_core::tcb_parsers::lean_kernel_policy_core::{
    verify_cic_delta_binding_policy, verify_cic_overlay_axiom_policy,
    verify_cic_replay_budget_policy, CoreCicPolicyError, CIC_MAX_ARENA_NODES, CIC_MAX_FUEL,
    CIC_MAX_SYMBOL_BYTES, CIC_MAX_UNIVERSE_LEVEL, CIC_MAX_WHNF_DEPTH, CIC_PERMITTED_AXIOM_MASK,
};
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

const STAGE1_LEAN_CODE_DEF: &str = "Stage1Cutover.stage1Code";
const STAGE1_LEAN_PRED_NAME: &str = "Stage1Cutover.stage1X86PicRetSafe";
const STAGE1_LEAN_TARGET_ROOT: &str = "Stage1Cutover.stage1_x86_pic_ret_safe";

const STAGE1_LEAN_BASE_SRC: &str = r#"
def stage1BaseChunkEndsRet : List UInt8 → Bool
  | [] => false
  | [b] => b == 0xC3
  | _ :: rest => stage1BaseChunkEndsRet rest

def stage1BaseAnchor : List (List UInt8) → Bool
  | [] => false
  | [c] => stage1BaseChunkEndsRet c
  | c :: rest =>
    match c with
    | [] => false
    | _ :: _ => stage1BaseAnchor rest

theorem stage1_base_anchor_thm : stage1BaseAnchor [[0x55], [0xC3]] = true := by rfl
"#;

const STAGE1_LEAN_SEM_SRC: &str = r#"
namespace Stage1Cutover

def chunkEndsRet : List UInt8 → Bool
  | [] => false
  | [b] => b == 0xC3
  | _ :: rest => chunkEndsRet rest

def stage1X86PicRetSafe : List (List UInt8) → Bool
  | [] => false
  | [c] => chunkEndsRet c
  | c :: rest =>
    match c with
    | [] => false
    | _ :: _ => stage1X86PicRetSafe rest

"#;

/// Hosted W^X native x86-64 4-arg StoreWorld executor C runner.
///
/// Maps code into a `PROT_NONE`-bracketed `mmap(RW) -> memcpy -> mprotect(PROT_READ | PROT_EXEC)`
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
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

fn find_c_compiler() -> PathBuf {
    if let Some(cc) = env::var_os("CC") {
        if !cc.is_empty() {
            return PathBuf::from(cc);
        }
    }
    PathBuf::from("cc")
}

fn native_x86_runner_bin() -> &'static Path {
    static RUNNER: OnceLock<PathBuf> = OnceLock::new();
    RUNNER
        .get_or_init(|| {
            let pid = std::process::id();
            let digest = blake3::hash(NATIVE_X86_RUNNER_C_SRC.as_bytes());
            let dir = env::temp_dir().join(format!(
                "noble-stage1-x86-runner-{pid}-{}",
                &digest.to_hex()[..12]
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).expect("create native x86 runner temp dir");
            let c_path = dir.join("runner.c");
            let bin_path = dir.join("runner");
            fs::write(&c_path, NATIVE_X86_RUNNER_C_SRC).expect("write runner.c");
            let cc = find_c_compiler();
            let out = Command::new(&cc)
                .arg("-O2")
                .arg("-Wall")
                .arg("-Wextra")
                .arg(&c_path)
                .arg("-o")
                .arg(&bin_path)
                .output()
                .unwrap_or_else(|e| panic!("spawn C compiler `{}`: {e}", cc.display()));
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

fn stage1_expected_stmt() -> OptionBNoStdExprAst {
    let c = |n: &str| OptionBNoStdExprAst::Const(String::from(n));
    OptionBNoStdExprAst::app_chain(
        c("Eq"),
        vec![
            c("Bool"),
            OptionBNoStdExprAst::app(c(STAGE1_LEAN_PRED_NAME), c(STAGE1_LEAN_CODE_DEF)),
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

struct PackagedStage1Kernel {
    role: Stage1TcbRole,
    symbol_name: &'static str,
    stack_bound_bytes: usize,
    exec_bytes: Vec<u8>,
    npkg_bytes: Vec<u8>,
    nld1_bytes: Vec<u8>,
}

struct Stage1CutoverFixture {
    checkpoint: BaseEnvCheckpoint,
    limits: KernelCheckLimits,
    meaning_pin: [u8; 32],
    cic_v1: PackagedStage1Kernel,
    cic_v2_regalloc: PackagedStage1Kernel,
    npkg_v3_hdr: PackagedStage1Kernel,
    nld1_hdr: PackagedStage1Kernel,
    lms_env_v1: PackagedStage1Kernel,
    lms_env_v2_regalloc: PackagedStage1Kernel,
    nssa_definit_v1: PackagedStage1Kernel,
    nssa_definit_v2_regalloc: PackagedStage1Kernel,
    elf_pvh_v1: PackagedStage1Kernel,
    elf_pvh_v2_regalloc: PackagedStage1Kernel,
    wx_seal_v1: PackagedStage1Kernel,
    wx_seal_v2_regalloc: PackagedStage1Kernel,
    manifest_pin_v1: PackagedStage1Kernel,
    manifest_pin_v2_regalloc: PackagedStage1Kernel,
    linked_subsumption_v1: PackagedStage1Kernel,
    linked_subsumption_v2_regalloc: PackagedStage1Kernel,
    option_b_custody_v1: PackagedStage1Kernel,
    option_b_custody_v2_regalloc: PackagedStage1Kernel,
    resource_bound_v1: PackagedStage1Kernel,
    resource_bound_v2_regalloc: PackagedStage1Kernel,
    sandbox_policy_v1: PackagedStage1Kernel,
    sandbox_policy_v2_regalloc: PackagedStage1Kernel,
    wasm_t2_admit_v1: PackagedStage1Kernel,
    wasm_t2_admit_v2_regalloc: PackagedStage1Kernel,
    receipt_quorum_v1: PackagedStage1Kernel,
    receipt_quorum_v2_regalloc: PackagedStage1Kernel,
    pilot_binding_v1: PackagedStage1Kernel,
    pilot_binding_v2_regalloc: PackagedStage1Kernel,
    os_roles_v1: PackagedStage1Kernel,
    os_roles_v2_regalloc: PackagedStage1Kernel,
    claim_registry_v1: PackagedStage1Kernel,
    claim_registry_v2_regalloc: PackagedStage1Kernel,
    binary_delta_v1: PackagedStage1Kernel,
    binary_delta_v2_regalloc: PackagedStage1Kernel,
}

impl Stage1CutoverFixture {
    fn get() -> &'static Self {
        static FIXTURE: OnceLock<Stage1CutoverFixture> = OnceLock::new();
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
        stmts.insert(key.clone(), stage1_expected_stmt());
        bindings.insert(
            key,
            DeltaCodeBinding {
                code_def: String::from(STAGE1_LEAN_CODE_DEF),
                code_layout: ByteListLayout::ChunkedListU8,
                meaning_closure_blake3: self.meaning_pin,
            },
        );
        (stmts, bindings)
    }

    fn build() -> Self {
        let root = repo_root();
        let cic_src = fs::read_to_string(root.join("kernels/verify/tcb_cic_policy_gate.nssa"))
            .expect("read tcb_cic_policy_gate.nssa");
        let npkg_src =
            fs::read_to_string(root.join("kernels/verify/tcb_npkg_v3_header_check.nssa"))
                .expect("read tcb_npkg_v3_header_check.nssa");
        let nld1_src = fs::read_to_string(root.join("kernels/verify/tcb_nld1_header_check.nssa"))
            .expect("read tcb_nld1_header_check.nssa");
        let lms_env_src =
            fs::read_to_string(root.join("kernels/verify/tcb_lms_envelope_gate.nssa"))
                .expect("read tcb_lms_envelope_gate.nssa");
        let nssa_definit_src =
            fs::read_to_string(root.join("kernels/verify/tcb_nssa_definit_gate.nssa"))
                .expect("read tcb_nssa_definit_gate.nssa");
        let elf_pvh_src = fs::read_to_string(root.join("kernels/verify/tcb_elf_pvh_gate.nssa"))
            .expect("read tcb_elf_pvh_gate.nssa");
        let wx_seal_src = fs::read_to_string(root.join("kernels/verify/tcb_wx_seal_gate.nssa"))
            .expect("read tcb_wx_seal_gate.nssa");
        let manifest_pin_src =
            fs::read_to_string(root.join("kernels/verify/tcb_manifest_pin_gate.nssa"))
                .expect("read tcb_manifest_pin_gate.nssa");
        let linked_subsumption_src =
            fs::read_to_string(root.join("kernels/verify/tcb_linked_subsumption_gate.nssa"))
                .expect("read tcb_linked_subsumption_gate.nssa");
        let option_b_custody_src =
            fs::read_to_string(root.join("kernels/verify/tcb_option_b_custody_gate.nssa"))
                .expect("read tcb_option_b_custody_gate.nssa");
        let resource_bound_src =
            fs::read_to_string(root.join("kernels/verify/tcb_resource_bound_gate.nssa"))
                .expect("read tcb_resource_bound_gate.nssa");
        let sandbox_policy_src =
            fs::read_to_string(root.join("kernels/verify/tcb_sandbox_policy_gate.nssa"))
                .expect("read tcb_sandbox_policy_gate.nssa");
        let wasm_t2_admit_src =
            fs::read_to_string(root.join("kernels/verify/tcb_wasm_t2_admit_gate.nssa"))
                .expect("read tcb_wasm_t2_admit_gate.nssa");
        let receipt_quorum_src =
            fs::read_to_string(root.join("kernels/verify/tcb_receipt_quorum_gate.nssa"))
                .expect("read tcb_receipt_quorum_gate.nssa");
        let pilot_binding_src =
            fs::read_to_string(root.join("kernels/verify/tcb_pilot_binding_gate.nssa"))
                .expect("read tcb_pilot_binding_gate.nssa");
        let os_roles_src = fs::read_to_string(root.join("kernels/verify/tcb_os_roles_gate.nssa"))
            .expect("read tcb_os_roles_gate.nssa");
        let claim_registry_src =
            fs::read_to_string(root.join("kernels/verify/tcb_claim_registry_gate.nssa"))
                .expect("read tcb_claim_registry_gate.nssa");
        let binary_delta_src =
            fs::read_to_string(root.join("kernels/verify/tcb_binary_delta_gate.nssa"))
                .expect("read tcb_binary_delta_gate.nssa");

        // Compile all 18 Stage-1 TCB `.nssa` kernels to real native x86-64 machine bytes via
        // `noble-lower` (+ register-allocated v2 of `tcb_cic_policy_gate`,
        // `tcb_lms_envelope_gate`, `tcb_nssa_definit_gate`, `tcb_elf_pvh_gate`,
        // `tcb_wx_seal_gate`, `tcb_manifest_pin_gate`, `tcb_linked_subsumption_gate`,
        // `tcb_option_b_custody_gate`, `tcb_resource_bound_gate`, `tcb_sandbox_policy_gate`,
        // `tcb_wasm_t2_admit_gate`, `tcb_receipt_quorum_gate`, `tcb_pilot_binding_gate`,
        // `tcb_os_roles_gate`, `tcb_claim_registry_gate`, and `tcb_binary_delta_gate` for live
        // atomic W^X hot-swap!).
        let cic_v1_art = compile_store_world_ssa_to_linked_elf(
            &cic_src,
            Some(Stage1TcbRole::CicPolicyGate.default_symbol_name()),
        )
        .expect("lower tcb_cic_policy_gate baseline x86-64");
        let cic_v2_art = compile_store_world_ssa_regalloc(
            &cic_src,
            Some(Stage1TcbRole::CicPolicyGate.default_symbol_name()),
        )
        .expect("lower tcb_cic_policy_gate regalloc x86-64");
        let npkg_art = compile_store_world_ssa_to_linked_elf(
            &npkg_src,
            Some(Stage1TcbRole::NpkgV3HeaderCheck.default_symbol_name()),
        )
        .expect("lower tcb_npkg_v3_header_check x86-64");
        let nld1_art = compile_store_world_ssa_to_linked_elf(
            &nld1_src,
            Some(Stage1TcbRole::Nld1HeaderCheck.default_symbol_name()),
        )
        .expect("lower tcb_nld1_header_check x86-64");
        let lms_env_v1_art = compile_store_world_ssa_to_linked_elf(
            &lms_env_src,
            Some(Stage1TcbRole::LmsEnvelopeGate.default_symbol_name()),
        )
        .expect("lower tcb_lms_envelope_gate baseline x86-64");
        let lms_env_v2_art = compile_store_world_ssa_regalloc(
            &lms_env_src,
            Some(Stage1TcbRole::LmsEnvelopeGate.default_symbol_name()),
        )
        .expect("lower tcb_lms_envelope_gate regalloc x86-64");
        let nssa_definit_v1_art = compile_store_world_ssa_to_linked_elf(
            &nssa_definit_src,
            Some(Stage1TcbRole::NssaDefInitGate.default_symbol_name()),
        )
        .expect("lower tcb_nssa_definit_gate baseline x86-64");
        let nssa_definit_v2_art = compile_store_world_ssa_regalloc(
            &nssa_definit_src,
            Some(Stage1TcbRole::NssaDefInitGate.default_symbol_name()),
        )
        .expect("lower tcb_nssa_definit_gate regalloc x86-64");
        let elf_pvh_v1_art = compile_store_world_ssa_to_linked_elf(
            &elf_pvh_src,
            Some(Stage1TcbRole::ElfPvhGate.default_symbol_name()),
        )
        .expect("lower tcb_elf_pvh_gate baseline x86-64");
        let elf_pvh_v2_art = compile_store_world_ssa_regalloc(
            &elf_pvh_src,
            Some(Stage1TcbRole::ElfPvhGate.default_symbol_name()),
        )
        .expect("lower tcb_elf_pvh_gate regalloc x86-64");
        let wx_seal_v1_art = compile_store_world_ssa_to_linked_elf(
            &wx_seal_src,
            Some(Stage1TcbRole::WxSealGate.default_symbol_name()),
        )
        .expect("lower tcb_wx_seal_gate baseline x86-64");
        let wx_seal_v2_art = compile_store_world_ssa_regalloc(
            &wx_seal_src,
            Some(Stage1TcbRole::WxSealGate.default_symbol_name()),
        )
        .expect("lower tcb_wx_seal_gate regalloc x86-64");
        let manifest_pin_v1_art = compile_store_world_ssa_to_linked_elf(
            &manifest_pin_src,
            Some(Stage1TcbRole::ManifestPinGate.default_symbol_name()),
        )
        .expect("lower tcb_manifest_pin_gate baseline x86-64");
        let manifest_pin_v2_art = compile_store_world_ssa_regalloc(
            &manifest_pin_src,
            Some(Stage1TcbRole::ManifestPinGate.default_symbol_name()),
        )
        .expect("lower tcb_manifest_pin_gate regalloc x86-64");
        let linked_subsumption_v1_art = compile_store_world_ssa_to_linked_elf(
            &linked_subsumption_src,
            Some(Stage1TcbRole::LinkedSubsumptionGate.default_symbol_name()),
        )
        .expect("lower tcb_linked_subsumption_gate baseline x86-64");
        let linked_subsumption_v2_art = compile_store_world_ssa_regalloc(
            &linked_subsumption_src,
            Some(Stage1TcbRole::LinkedSubsumptionGate.default_symbol_name()),
        )
        .expect("lower tcb_linked_subsumption_gate regalloc x86-64");
        let option_b_custody_v1_art = compile_store_world_ssa_to_linked_elf(
            &option_b_custody_src,
            Some(Stage1TcbRole::OptionBCustodyGate.default_symbol_name()),
        )
        .expect("lower tcb_option_b_custody_gate baseline x86-64");
        let option_b_custody_v2_art = compile_store_world_ssa_regalloc(
            &option_b_custody_src,
            Some(Stage1TcbRole::OptionBCustodyGate.default_symbol_name()),
        )
        .expect("lower tcb_option_b_custody_gate regalloc x86-64");
        let resource_bound_v1_art = compile_store_world_ssa_to_linked_elf(
            &resource_bound_src,
            Some(Stage1TcbRole::ResourceBoundGate.default_symbol_name()),
        )
        .expect("lower tcb_resource_bound_gate baseline x86-64");
        let resource_bound_v2_art = compile_store_world_ssa_regalloc(
            &resource_bound_src,
            Some(Stage1TcbRole::ResourceBoundGate.default_symbol_name()),
        )
        .expect("lower tcb_resource_bound_gate regalloc x86-64");
        let sandbox_policy_v1_art = compile_store_world_ssa_to_linked_elf(
            &sandbox_policy_src,
            Some(Stage1TcbRole::SandboxPolicyGate.default_symbol_name()),
        )
        .expect("lower tcb_sandbox_policy_gate baseline x86-64");
        let sandbox_policy_v2_art = compile_store_world_ssa_regalloc(
            &sandbox_policy_src,
            Some(Stage1TcbRole::SandboxPolicyGate.default_symbol_name()),
        )
        .expect("lower tcb_sandbox_policy_gate regalloc x86-64");
        let wasm_t2_admit_v1_art = compile_store_world_ssa_to_linked_elf(
            &wasm_t2_admit_src,
            Some(Stage1TcbRole::WasmT2AdmitGate.default_symbol_name()),
        )
        .expect("lower tcb_wasm_t2_admit_gate baseline x86-64");
        let wasm_t2_admit_v2_art = compile_store_world_ssa_regalloc(
            &wasm_t2_admit_src,
            Some(Stage1TcbRole::WasmT2AdmitGate.default_symbol_name()),
        )
        .expect("lower tcb_wasm_t2_admit_gate regalloc x86-64");
        let receipt_quorum_v1_art = compile_store_world_ssa_to_linked_elf(
            &receipt_quorum_src,
            Some(Stage1TcbRole::ReceiptQuorumGate.default_symbol_name()),
        )
        .expect("lower tcb_receipt_quorum_gate baseline x86-64");
        let receipt_quorum_v2_art = compile_store_world_ssa_regalloc(
            &receipt_quorum_src,
            Some(Stage1TcbRole::ReceiptQuorumGate.default_symbol_name()),
        )
        .expect("lower tcb_receipt_quorum_gate regalloc x86-64");
        let pilot_binding_v1_art = compile_store_world_ssa_to_linked_elf(
            &pilot_binding_src,
            Some(Stage1TcbRole::PilotBindingGate.default_symbol_name()),
        )
        .expect("lower tcb_pilot_binding_gate baseline x86-64");
        let pilot_binding_v2_art = compile_store_world_ssa_regalloc(
            &pilot_binding_src,
            Some(Stage1TcbRole::PilotBindingGate.default_symbol_name()),
        )
        .expect("lower tcb_pilot_binding_gate regalloc x86-64");
        let os_roles_v1_art = compile_store_world_ssa_to_linked_elf(
            &os_roles_src,
            Some(Stage1TcbRole::OsRolesGate.default_symbol_name()),
        )
        .expect("lower tcb_os_roles_gate baseline x86-64");
        let os_roles_v2_art = compile_store_world_ssa_regalloc(
            &os_roles_src,
            Some(Stage1TcbRole::OsRolesGate.default_symbol_name()),
        )
        .expect("lower tcb_os_roles_gate regalloc x86-64");
        let claim_registry_v1_art = compile_store_world_ssa_to_linked_elf(
            &claim_registry_src,
            Some(Stage1TcbRole::ClaimRegistryGate.default_symbol_name()),
        )
        .expect("lower tcb_claim_registry_gate baseline x86-64");
        let claim_registry_v2_art = compile_store_world_ssa_regalloc(
            &claim_registry_src,
            Some(Stage1TcbRole::ClaimRegistryGate.default_symbol_name()),
        )
        .expect("lower tcb_claim_registry_gate regalloc x86-64");
        let binary_delta_v1_art = compile_store_world_ssa_to_linked_elf(
            &binary_delta_src,
            Some(Stage1TcbRole::BinaryDeltaGate.default_symbol_name()),
        )
        .expect("lower tcb_binary_delta_gate baseline x86-64");
        let binary_delta_v2_art = compile_store_world_ssa_regalloc(
            &binary_delta_src,
            Some(Stage1TcbRole::BinaryDeltaGate.default_symbol_name()),
        )
        .expect("lower tcb_binary_delta_gate regalloc x86-64");

        assert_ne!(
            cic_v1_art.linked_text_bytes, cic_v2_art.text_bytes,
            "baseline vs regalloc CicPolicyGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            lms_env_v1_art.linked_text_bytes, lms_env_v2_art.text_bytes,
            "baseline vs regalloc LmsEnvelopeGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            nssa_definit_v1_art.linked_text_bytes, nssa_definit_v2_art.text_bytes,
            "baseline vs regalloc NssaDefInitGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            elf_pvh_v1_art.linked_text_bytes, elf_pvh_v2_art.text_bytes,
            "baseline vs regalloc ElfPvhGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            wx_seal_v1_art.linked_text_bytes, wx_seal_v2_art.text_bytes,
            "baseline vs regalloc WxSealGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            manifest_pin_v1_art.linked_text_bytes, manifest_pin_v2_art.text_bytes,
            "baseline vs regalloc ManifestPinGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            linked_subsumption_v1_art.linked_text_bytes, linked_subsumption_v2_art.text_bytes,
            "baseline vs regalloc LinkedSubsumptionGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            option_b_custody_v1_art.linked_text_bytes, option_b_custody_v2_art.text_bytes,
            "baseline vs regalloc OptionBCustodyGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            resource_bound_v1_art.linked_text_bytes, resource_bound_v2_art.text_bytes,
            "baseline vs regalloc ResourceBoundGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            sandbox_policy_v1_art.linked_text_bytes, sandbox_policy_v2_art.text_bytes,
            "baseline vs regalloc SandboxPolicyGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            wasm_t2_admit_v1_art.linked_text_bytes, wasm_t2_admit_v2_art.text_bytes,
            "baseline vs regalloc WasmT2AdmitGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            receipt_quorum_v1_art.linked_text_bytes, receipt_quorum_v2_art.text_bytes,
            "baseline vs regalloc ReceiptQuorumGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            pilot_binding_v1_art.linked_text_bytes, pilot_binding_v2_art.text_bytes,
            "baseline vs regalloc PilotBindingGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            os_roles_v1_art.linked_text_bytes, os_roles_v2_art.text_bytes,
            "baseline vs regalloc OsRolesGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            claim_registry_v1_art.linked_text_bytes, claim_registry_v2_art.text_bytes,
            "baseline vs regalloc ClaimRegistryGate binaries must be distinct for live hot-swap"
        );
        assert_ne!(
            binary_delta_v1_art.linked_text_bytes, binary_delta_v2_art.text_bytes,
            "baseline vs regalloc BinaryDeltaGate binaries must be distinct for live hot-swap"
        );

        let (lean_bin, leanexport_bin) = find_lean_and_export_bins();
        let pid = std::process::id();
        let work_dir = env::temp_dir().join(format!("noble-stage1-cutover-lean-{pid}"));
        let _ = fs::remove_dir_all(&work_dir);
        fs::create_dir_all(&work_dir).expect("create Lean work dir");

        let limits = KernelCheckLimits {
            max_steps: 50_000_000,
            max_depth: 4096,
            max_expr_nodes: 4_000_000,
            max_decls: 100_000,
        };

        let base_ndjson = compile_and_export_lean(
            &lean_bin,
            &leanexport_bin,
            &work_dir,
            "Stage1CutoverBase",
            STAGE1_LEAN_BASE_SRC,
            &["stage1BaseAnchor", "stage1_base_anchor_thm"],
        );
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint Stage1CutoverBase");

        // Compile neutral consumer spec module (`stage1Code := []`) to derive consumer meaning pin.
        let spec_src = format!(
            "import Stage1CutoverBase\n\
             {STAGE1_LEAN_SEM_SRC}\
             def stage1Code : List (List UInt8) := []\n\
             end Stage1Cutover\n"
        );
        let spec_ndjson = compile_and_export_lean(
            &lean_bin,
            &leanexport_bin,
            &work_dir,
            "Stage1CutoverSpec",
            &spec_src,
            &[STAGE1_LEAN_PRED_NAME, STAGE1_LEAN_CODE_DEF],
        );
        let spec_nld1 = encode_delta_from_text_export(
            &spec_ndjson,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .expect("encode Stage1CutoverSpec NLD1");
        let meaning_pin = derive_delta_meaning_closure_blake3(
            &checkpoint,
            &spec_nld1,
            &stage1_expected_stmt(),
            STAGE1_LEAN_CODE_DEF,
            ByteListLayout::ChunkedListU8,
            limits,
        )
        .expect("derive consumer meaning closure pin");

        let specs = [
            (
                "Stage1ProofCicV1",
                Stage1TcbRole::CicPolicyGate,
                Stage1TcbRole::CicPolicyGate.default_symbol_name(),
                0x61u8,
                cic_v1_art.static_stack_bound_bytes,
                cic_v1_art.linked_text_bytes,
                cic_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofCicV2",
                Stage1TcbRole::CicPolicyGate,
                Stage1TcbRole::CicPolicyGate.default_symbol_name(),
                0x62u8,
                cic_v2_art.static_stack_bound_bytes,
                cic_v2_art.text_bytes,
                cic_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofNpkgHdr",
                Stage1TcbRole::NpkgV3HeaderCheck,
                Stage1TcbRole::NpkgV3HeaderCheck.default_symbol_name(),
                0x63u8,
                npkg_art.static_stack_bound_bytes,
                npkg_art.linked_text_bytes,
                npkg_art.elf_bytes,
            ),
            (
                "Stage1ProofNld1Hdr",
                Stage1TcbRole::Nld1HeaderCheck,
                Stage1TcbRole::Nld1HeaderCheck.default_symbol_name(),
                0x64u8,
                nld1_art.static_stack_bound_bytes,
                nld1_art.linked_text_bytes,
                nld1_art.elf_bytes,
            ),
            (
                "Stage1ProofLmsEnvV1",
                Stage1TcbRole::LmsEnvelopeGate,
                Stage1TcbRole::LmsEnvelopeGate.default_symbol_name(),
                0x65u8,
                lms_env_v1_art.static_stack_bound_bytes,
                lms_env_v1_art.linked_text_bytes,
                lms_env_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofLmsEnvV2",
                Stage1TcbRole::LmsEnvelopeGate,
                Stage1TcbRole::LmsEnvelopeGate.default_symbol_name(),
                0x66u8,
                lms_env_v2_art.static_stack_bound_bytes,
                lms_env_v2_art.text_bytes,
                lms_env_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofNssaDefInitV1",
                Stage1TcbRole::NssaDefInitGate,
                Stage1TcbRole::NssaDefInitGate.default_symbol_name(),
                0x67u8,
                nssa_definit_v1_art.static_stack_bound_bytes,
                nssa_definit_v1_art.linked_text_bytes,
                nssa_definit_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofNssaDefInitV2",
                Stage1TcbRole::NssaDefInitGate,
                Stage1TcbRole::NssaDefInitGate.default_symbol_name(),
                0x68u8,
                nssa_definit_v2_art.static_stack_bound_bytes,
                nssa_definit_v2_art.text_bytes,
                nssa_definit_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofElfPvhV1",
                Stage1TcbRole::ElfPvhGate,
                Stage1TcbRole::ElfPvhGate.default_symbol_name(),
                0x69u8,
                elf_pvh_v1_art.static_stack_bound_bytes,
                elf_pvh_v1_art.linked_text_bytes,
                elf_pvh_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofElfPvhV2",
                Stage1TcbRole::ElfPvhGate,
                Stage1TcbRole::ElfPvhGate.default_symbol_name(),
                0x6Au8,
                elf_pvh_v2_art.static_stack_bound_bytes,
                elf_pvh_v2_art.text_bytes,
                elf_pvh_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofWxSealV1",
                Stage1TcbRole::WxSealGate,
                Stage1TcbRole::WxSealGate.default_symbol_name(),
                0x6Bu8,
                wx_seal_v1_art.static_stack_bound_bytes,
                wx_seal_v1_art.linked_text_bytes,
                wx_seal_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofWxSealV2",
                Stage1TcbRole::WxSealGate,
                Stage1TcbRole::WxSealGate.default_symbol_name(),
                0x6Cu8,
                wx_seal_v2_art.static_stack_bound_bytes,
                wx_seal_v2_art.text_bytes,
                wx_seal_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofManifestPinV1",
                Stage1TcbRole::ManifestPinGate,
                Stage1TcbRole::ManifestPinGate.default_symbol_name(),
                0x6Du8,
                manifest_pin_v1_art.static_stack_bound_bytes,
                manifest_pin_v1_art.linked_text_bytes,
                manifest_pin_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofManifestPinV2",
                Stage1TcbRole::ManifestPinGate,
                Stage1TcbRole::ManifestPinGate.default_symbol_name(),
                0x6Eu8,
                manifest_pin_v2_art.static_stack_bound_bytes,
                manifest_pin_v2_art.text_bytes,
                manifest_pin_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofLinkedSubsumptionV1",
                Stage1TcbRole::LinkedSubsumptionGate,
                Stage1TcbRole::LinkedSubsumptionGate.default_symbol_name(),
                0x6Fu8,
                linked_subsumption_v1_art.static_stack_bound_bytes,
                linked_subsumption_v1_art.linked_text_bytes,
                linked_subsumption_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofLinkedSubsumptionV2",
                Stage1TcbRole::LinkedSubsumptionGate,
                Stage1TcbRole::LinkedSubsumptionGate.default_symbol_name(),
                0x70u8,
                linked_subsumption_v2_art.static_stack_bound_bytes,
                linked_subsumption_v2_art.text_bytes,
                linked_subsumption_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofOptionBCustodyV1",
                Stage1TcbRole::OptionBCustodyGate,
                Stage1TcbRole::OptionBCustodyGate.default_symbol_name(),
                0x71u8,
                option_b_custody_v1_art.static_stack_bound_bytes,
                option_b_custody_v1_art.linked_text_bytes,
                option_b_custody_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofOptionBCustodyV2",
                Stage1TcbRole::OptionBCustodyGate,
                Stage1TcbRole::OptionBCustodyGate.default_symbol_name(),
                0x72u8,
                option_b_custody_v2_art.static_stack_bound_bytes,
                option_b_custody_v2_art.text_bytes,
                option_b_custody_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofResourceBoundV1",
                Stage1TcbRole::ResourceBoundGate,
                Stage1TcbRole::ResourceBoundGate.default_symbol_name(),
                0x73u8,
                resource_bound_v1_art.static_stack_bound_bytes,
                resource_bound_v1_art.linked_text_bytes,
                resource_bound_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofResourceBoundV2",
                Stage1TcbRole::ResourceBoundGate,
                Stage1TcbRole::ResourceBoundGate.default_symbol_name(),
                0x74u8,
                resource_bound_v2_art.static_stack_bound_bytes,
                resource_bound_v2_art.text_bytes,
                resource_bound_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofSandboxPolicyV1",
                Stage1TcbRole::SandboxPolicyGate,
                Stage1TcbRole::SandboxPolicyGate.default_symbol_name(),
                0x75u8,
                sandbox_policy_v1_art.static_stack_bound_bytes,
                sandbox_policy_v1_art.linked_text_bytes,
                sandbox_policy_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofSandboxPolicyV2",
                Stage1TcbRole::SandboxPolicyGate,
                Stage1TcbRole::SandboxPolicyGate.default_symbol_name(),
                0x76u8,
                sandbox_policy_v2_art.static_stack_bound_bytes,
                sandbox_policy_v2_art.text_bytes,
                sandbox_policy_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofWasmT2AdmitV1",
                Stage1TcbRole::WasmT2AdmitGate,
                Stage1TcbRole::WasmT2AdmitGate.default_symbol_name(),
                0x77u8,
                wasm_t2_admit_v1_art.static_stack_bound_bytes,
                wasm_t2_admit_v1_art.linked_text_bytes,
                wasm_t2_admit_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofWasmT2AdmitV2",
                Stage1TcbRole::WasmT2AdmitGate,
                Stage1TcbRole::WasmT2AdmitGate.default_symbol_name(),
                0x78u8,
                wasm_t2_admit_v2_art.static_stack_bound_bytes,
                wasm_t2_admit_v2_art.text_bytes,
                wasm_t2_admit_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofReceiptQuorumV1",
                Stage1TcbRole::ReceiptQuorumGate,
                Stage1TcbRole::ReceiptQuorumGate.default_symbol_name(),
                0x79u8,
                receipt_quorum_v1_art.static_stack_bound_bytes,
                receipt_quorum_v1_art.linked_text_bytes,
                receipt_quorum_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofReceiptQuorumV2",
                Stage1TcbRole::ReceiptQuorumGate,
                Stage1TcbRole::ReceiptQuorumGate.default_symbol_name(),
                0x7Au8,
                receipt_quorum_v2_art.static_stack_bound_bytes,
                receipt_quorum_v2_art.text_bytes,
                receipt_quorum_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofPilotBindingV1",
                Stage1TcbRole::PilotBindingGate,
                Stage1TcbRole::PilotBindingGate.default_symbol_name(),
                0x7Bu8,
                pilot_binding_v1_art.static_stack_bound_bytes,
                pilot_binding_v1_art.linked_text_bytes,
                pilot_binding_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofPilotBindingV2",
                Stage1TcbRole::PilotBindingGate,
                Stage1TcbRole::PilotBindingGate.default_symbol_name(),
                0x7Cu8,
                pilot_binding_v2_art.static_stack_bound_bytes,
                pilot_binding_v2_art.text_bytes,
                pilot_binding_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofOsRolesV1",
                Stage1TcbRole::OsRolesGate,
                Stage1TcbRole::OsRolesGate.default_symbol_name(),
                0x7Du8,
                os_roles_v1_art.static_stack_bound_bytes,
                os_roles_v1_art.linked_text_bytes,
                os_roles_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofOsRolesV2",
                Stage1TcbRole::OsRolesGate,
                Stage1TcbRole::OsRolesGate.default_symbol_name(),
                0x7Eu8,
                os_roles_v2_art.static_stack_bound_bytes,
                os_roles_v2_art.text_bytes,
                os_roles_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofClaimRegistryV1",
                Stage1TcbRole::ClaimRegistryGate,
                Stage1TcbRole::ClaimRegistryGate.default_symbol_name(),
                0x7Fu8,
                claim_registry_v1_art.static_stack_bound_bytes,
                claim_registry_v1_art.linked_text_bytes,
                claim_registry_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofClaimRegistryV2",
                Stage1TcbRole::ClaimRegistryGate,
                Stage1TcbRole::ClaimRegistryGate.default_symbol_name(),
                0x80u8,
                claim_registry_v2_art.static_stack_bound_bytes,
                claim_registry_v2_art.text_bytes,
                claim_registry_v2_art.elf_bytes,
            ),
            (
                "Stage1ProofBinaryDeltaV1",
                Stage1TcbRole::BinaryDeltaGate,
                Stage1TcbRole::BinaryDeltaGate.default_symbol_name(),
                0x81u8,
                binary_delta_v1_art.static_stack_bound_bytes,
                binary_delta_v1_art.linked_text_bytes,
                binary_delta_v1_art.elf_bytes,
            ),
            (
                "Stage1ProofBinaryDeltaV2",
                Stage1TcbRole::BinaryDeltaGate,
                Stage1TcbRole::BinaryDeltaGate.default_symbol_name(),
                0x82u8,
                binary_delta_v2_art.static_stack_bound_bytes,
                binary_delta_v2_art.text_bytes,
                binary_delta_v2_art.elf_bytes,
            ),
        ];

        // Compile all 34 code-bound Lean 4.35 proofs in parallel.
        let mut built: Vec<PackagedStage1Kernel> = std::thread::scope(|scope| {
            let handles: Vec<_> = specs
                .into_iter()
                .map(
                    |(mod_name, role, sym_name, tag, stack_bound, exec_bytes, elf_bytes)| {
                        let lean_bin = &lean_bin;
                        let leanexport_bin = &leanexport_bin;
                        let work_dir = &work_dir;
                        let checkpoint = &checkpoint;
                        scope.spawn(move || {
                            let proof_src = format!(
                                "import Stage1CutoverBase\n\
                                 set_option maxRecDepth 65536\n\
                                 set_option maxHeartbeats 8000000\n\
                                 {STAGE1_LEAN_SEM_SRC}\
                                 noncomputable def stage1Code : List (List UInt8) :=\n\
                                 {}\n\n\
                                 theorem stage1_x86_pic_ret_safe : stage1X86PicRetSafe stage1Code = true := by rfl\n\
                                 end Stage1Cutover\n",
                                format_chunked_u8_let_tails_for_lean(&exec_bytes)
                            );
                            let proof_ndjson = compile_and_export_lean(
                                lean_bin,
                                leanexport_bin,
                                work_dir,
                                mod_name,
                                &proof_src,
                                &[STAGE1_LEAN_TARGET_ROOT],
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
                                size_bytes: u32::try_from(exec_bytes.len())
                                    .expect("exec bytes fit u32"),
                                stack_bound_bytes: u32::try_from(stack_bound)
                                    .expect("stack bound fits u32"),
                                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                                spec_id: [tag; 32],
                                target_root: STAGE1_LEAN_TARGET_ROOT,
                                nld1_bytes: &nld1_bytes,
                            }];
                            let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
                                layout: NpkgFatLayoutMode::SingleIsa,
                                elf_kind: NpkgElfKind::Dyn,
                                spec_id: [tag; 32],
                                contract_id: [tag.wrapping_add(1); 32],
                                abi_id: [tag.wrapping_add(2); 32],
                                metadata_bytes: b"{\"stage\":\"stage1-tcb-live-cutover\"}",
                                exec_text_bytes: &exec_bytes,
                                payload_bytes: &elf_bytes,
                                witness_bytes: &[],
                                approval_bytes: &[],
                                symbols: &syms,
                            })
                            .unwrap_or_else(|e| panic!("build .npkg v3 for {mod_name}: {e}"));
                            PackagedStage1Kernel {
                                role,
                                symbol_name: sym_name,
                                stack_bound_bytes: stack_bound,
                                exec_bytes,
                                npkg_bytes,
                                nld1_bytes,
                            }
                        })
                    },
                )
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("join Lean proof build thread"))
                .collect()
        });

        let _ = fs::remove_dir_all(&work_dir);

        let binary_delta_v2_regalloc = built.pop().expect("binary_delta_v2_regalloc");
        let binary_delta_v1 = built.pop().expect("binary_delta_v1");
        let claim_registry_v2_regalloc = built.pop().expect("claim_registry_v2_regalloc");
        let claim_registry_v1 = built.pop().expect("claim_registry_v1");
        let os_roles_v2_regalloc = built.pop().expect("os_roles_v2_regalloc");
        let os_roles_v1 = built.pop().expect("os_roles_v1");
        let pilot_binding_v2_regalloc = built.pop().expect("pilot_binding_v2_regalloc");
        let pilot_binding_v1 = built.pop().expect("pilot_binding_v1");
        let receipt_quorum_v2_regalloc = built.pop().expect("receipt_quorum_v2_regalloc");
        let receipt_quorum_v1 = built.pop().expect("receipt_quorum_v1");
        let wasm_t2_admit_v2_regalloc = built.pop().expect("wasm_t2_admit_v2_regalloc");
        let wasm_t2_admit_v1 = built.pop().expect("wasm_t2_admit_v1");
        let sandbox_policy_v2_regalloc = built.pop().expect("sandbox_policy_v2_regalloc");
        let sandbox_policy_v1 = built.pop().expect("sandbox_policy_v1");
        let resource_bound_v2_regalloc = built.pop().expect("resource_bound_v2_regalloc");
        let resource_bound_v1 = built.pop().expect("resource_bound_v1");
        let option_b_custody_v2_regalloc = built.pop().expect("option_b_custody_v2_regalloc");
        let option_b_custody_v1 = built.pop().expect("option_b_custody_v1");
        let linked_subsumption_v2_regalloc = built.pop().expect("linked_subsumption_v2_regalloc");
        let linked_subsumption_v1 = built.pop().expect("linked_subsumption_v1");
        let manifest_pin_v2_regalloc = built.pop().expect("manifest_pin_v2_regalloc");
        let manifest_pin_v1 = built.pop().expect("manifest_pin_v1");
        let wx_seal_v2_regalloc = built.pop().expect("wx_seal_v2_regalloc");
        let wx_seal_v1 = built.pop().expect("wx_seal_v1");
        let elf_pvh_v2_regalloc = built.pop().expect("elf_pvh_v2_regalloc");
        let elf_pvh_v1 = built.pop().expect("elf_pvh_v1");
        let nssa_definit_v2_regalloc = built.pop().expect("nssa_definit_v2_regalloc");
        let nssa_definit_v1 = built.pop().expect("nssa_definit_v1");
        let lms_env_v2_regalloc = built.pop().expect("lms_env_v2_regalloc");
        let lms_env_v1 = built.pop().expect("lms_env_v1");
        let nld1_hdr = built.pop().expect("nld1_hdr");
        let npkg_v3_hdr = built.pop().expect("npkg_v3_hdr");
        let cic_v2_regalloc = built.pop().expect("cic_v2_regalloc");
        let cic_v1 = built.pop().expect("cic_v1");

        Self {
            checkpoint,
            limits,
            meaning_pin,
            cic_v1,
            cic_v2_regalloc,
            npkg_v3_hdr,
            nld1_hdr,
            lms_env_v1,
            lms_env_v2_regalloc,
            nssa_definit_v1,
            nssa_definit_v2_regalloc,
            elf_pvh_v1,
            elf_pvh_v2_regalloc,
            wx_seal_v1,
            wx_seal_v2_regalloc,
            manifest_pin_v1,
            manifest_pin_v2_regalloc,
            linked_subsumption_v1,
            linked_subsumption_v2_regalloc,
            option_b_custody_v1,
            option_b_custody_v2_regalloc,
            resource_bound_v1,
            resource_bound_v2_regalloc,
            sandbox_policy_v1,
            sandbox_policy_v2_regalloc,
            wasm_t2_admit_v1,
            wasm_t2_admit_v2_regalloc,
            receipt_quorum_v1,
            receipt_quorum_v2_regalloc,
            pilot_binding_v1,
            pilot_binding_v2_regalloc,
            os_roles_v1,
            os_roles_v2_regalloc,
            claim_registry_v1,
            claim_registry_v2_regalloc,
            binary_delta_v1,
            binary_delta_v2_regalloc,
        }
    }
}

/// Live native x86-64 sealed RX execution port backed by [`RevocableInMemoryExecPort`] and
/// the `PROT_NONE`-guarded W^X native x86-64 runner.
struct NativeX86Stage1Port {
    inner: RevocableInMemoryExecPort,
}

impl NativeX86Stage1Port {
    const fn new(max_total_bytes: usize) -> Self {
        Self {
            inner: RevocableInMemoryExecPort::new(max_total_bytes),
        }
    }

    fn active_rx_region_count(&self) -> usize {
        self.inner.active_rx_region_count()
    }

    fn revoked_rx_region_count(&self) -> usize {
        self.inner.revoked_rx_region_count()
    }

    fn revocable_state(&self, id: ExecRegionId) -> Option<RevocableRxState> {
        self.inner.revocable_state(id)
    }

    fn read_sealed_bytes(&self, id: ExecRegionId) -> Result<&[u8], ExecMemoryError> {
        self.inner.read_sealed_bytes(id)
    }
}

impl ExecMemoryPort for NativeX86Stage1Port {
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

impl RevocableExecMemoryPort for NativeX86Stage1Port {
    fn revoke_rx_region(&mut self, region: SealedExecRegion) -> Result<(), ExecMemoryError> {
        self.inner.revoke_rx_region(region)
    }

    fn active_rx_region_count(&self) -> usize {
        self.inner.active_rx_region_count()
    }
}

impl Stage1SealedExec4ArgPort for NativeX86Stage1Port {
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

/// Negative-control port wrapper that intentionally mutates `%io[0]` after execution to prove
/// `Stage1SelfHostedTcbRegistry`'s typed dispatchers reject read-only `%io` corruption.
struct MutatingIoPort {
    inner: NativeX86Stage1Port,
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

fn admit_packaged_kernel<M: ExecMemoryPort>(
    fx: &Stage1CutoverFixture,
    port: &mut M,
    pkg: &PackagedStage1Kernel,
) -> noble_embed::stage1_store_boot::Stage1AdmittedKernelHandle {
    let auth = pinned_auth(&pkg.npkg_bytes);
    let (stmts, bindings) = fx.policy_maps(pkg.symbol_name);
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    admit_stage1_tcb_kernel(
        port,
        pkg.role,
        pkg.symbol_name,
        &pkg.npkg_bytes,
        &auth,
        &policy,
    )
    .unwrap_or_else(|e| panic!("Stage-0 admission failed for {}: {e}", pkg.role))
}

fn write_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn write_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn core_cic_err_to_rc(err: CoreCicPolicyError) -> i64 {
    match err {
        CoreCicPolicyError::ZeroFuel => -1,
        CoreCicPolicyError::FuelExceeded => -2,
        CoreCicPolicyError::ZeroArenaNodes => -3,
        CoreCicPolicyError::ArenaNodesExceeded => -4,
        CoreCicPolicyError::ZeroWhnfDepth => -5,
        CoreCicPolicyError::WhnfDepthExceeded => -6,
        CoreCicPolicyError::UniverseLevelExceeded => -7,
        CoreCicPolicyError::NonMonomorphicRoot => -10,
        CoreCicPolicyError::ForbiddenSorryAxiom => -11,
        CoreCicPolicyError::ForbiddenNativeAxiom => -12,
        CoreCicPolicyError::UnpermittedAxiomBit => -13,
        CoreCicPolicyError::ZeroBaseClosureDigest => -14,
        CoreCicPolicyError::ZeroOverlayRootDigest => -15,
        CoreCicPolicyError::OverlayShadowsBase => -16,
        CoreCicPolicyError::EmptyCodeBytes => -20,
        CoreCicPolicyError::CodeBytesExceeded => -21,
        CoreCicPolicyError::ZeroExpectedCodeDigest => -22,
        CoreCicPolicyError::ZeroMeaningClosureDigest => -23,
        CoreCicPolicyError::CodeDigestMismatch => -24,
        CoreCicPolicyError::MeaningClosureMismatch => -25,
        CoreCicPolicyError::StatementMismatch => -26,
    }
}

fn verify_all_cic_policy_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) {
    // --- op == 0: replay budget policy (positive + all 7 CoreCicPolicyError variants) ---
    let budget_vectors: &[(u64, u64, u32, u32)] = &[
        (1, 1, 1, 0),
        (
            CIC_MAX_FUEL,
            CIC_MAX_ARENA_NODES,
            CIC_MAX_WHNF_DEPTH,
            CIC_MAX_UNIVERSE_LEVEL,
        ),
        (4_000_000, 262_144, 512, 16),
        (0, 1, 1, 0),                          // ZeroFuel (-1)
        (CIC_MAX_FUEL + 1, 1, 1, 0),           // FuelExceeded (-2)
        (1, 0, 1, 0),                          // ZeroArenaNodes (-3)
        (1, CIC_MAX_ARENA_NODES + 1, 1, 0),    // ArenaNodesExceeded (-4)
        (1, 1, 0, 0),                          // ZeroWhnfDepth (-5)
        (1, 1, CIC_MAX_WHNF_DEPTH + 1, 0),     // WhnfDepthExceeded (-6)
        (1, 1, 1, CIC_MAX_UNIVERSE_LEVEL + 1), // UniverseLevelExceeded (-7)
    ];
    for &(fuel, arena, whnf, univ) in budget_vectors {
        let mut pod = [0u8; 128];
        write_u64_le(&mut pod, 0, fuel);
        write_u64_le(&mut pod, 8, arena);
        write_u32_le(&mut pod, 16, whnf);
        write_u32_le(&mut pod, 20, univ);

        let expected = match verify_cic_replay_budget_policy(fuel, arena, whnf, univ) {
            Ok(_) => 0,
            Err(e) => core_cic_err_to_rc(e),
        };
        let actual = registry
            .dispatch_cic_policy_gate(port, 0, &pod)
            .expect("live sealed RX dispatch_cic_policy_gate(op=0)");
        assert_eq!(
            actual, expected,
            "CicPolicyGate budget parity mismatch for ({fuel},{arena},{whnf},{univ})"
        );
    }

    // --- op == 1: overlay/axiom isolation (positive + all 7 CoreCicPolicyError variants) ---
    let overlay_vectors: &[(bool, bool, bool, u32, bool, bool, bool)] = &[
        (true, false, false, 0x00, true, true, false),
        (
            true,
            false,
            false,
            CIC_PERMITTED_AXIOM_MASK,
            true,
            true,
            false,
        ),
        (false, false, false, 0x07, true, true, false), // NonMonomorphicRoot (-10)
        (true, true, false, 0x07, true, true, false),   // ForbiddenSorryAxiom (-11)
        (true, false, true, 0x07, true, true, false),   // ForbiddenNativeAxiom (-12)
        (true, false, false, 0x08, true, true, false),  // UnpermittedAxiomBit (-13)
        (true, false, false, 0x07, false, true, false), // ZeroBaseClosureDigest (-14)
        (true, false, false, 0x07, true, false, false), // ZeroOverlayRootDigest (-15)
        (true, false, false, 0x07, true, true, true),   // OverlayShadowsBase (-16)
    ];
    for &(root_mono, has_sorry, has_native, mask, base_nz, overlay_nz, shadows) in overlay_vectors {
        let mut pod = [0u8; 128];
        write_u32_le(&mut pod, 0, u32::from(root_mono));
        write_u32_le(&mut pod, 4, u32::from(has_sorry));
        write_u32_le(&mut pod, 8, u32::from(has_native));
        write_u32_le(&mut pod, 12, mask);
        write_u32_le(&mut pod, 16, u32::from(base_nz));
        write_u32_le(&mut pod, 20, u32::from(overlay_nz));
        write_u32_le(&mut pod, 24, u32::from(shadows));

        let expected = match verify_cic_overlay_axiom_policy(
            root_mono, has_sorry, has_native, mask, base_nz, overlay_nz, shadows,
        ) {
            Ok(_) => 0,
            Err(e) => core_cic_err_to_rc(e),
        };
        let actual = registry
            .dispatch_cic_policy_gate(port, 1, &pod)
            .expect("live sealed RX dispatch_cic_policy_gate(op=1)");
        assert_eq!(
            actual, expected,
            "CicPolicyGate overlay parity mismatch for mask=0x{mask:x}, sorry={has_sorry}"
        );
    }

    // --- op == 2: delta-binding admission (positive + all 7 CoreCicPolicyError variants) ---
    let delta_vectors: &[(u64, bool, bool, bool, bool, bool)] = &[
        (1, true, true, true, true, true),
        (CIC_MAX_SYMBOL_BYTES, true, true, true, true, true),
        (0, true, true, true, true, true), // EmptyCodeBytes (-20)
        (CIC_MAX_SYMBOL_BYTES + 1, true, true, true, true, true), // CodeBytesExceeded (-21)
        (64, false, true, true, true, true), // ZeroExpectedCodeDigest (-22)
        (64, true, false, true, true, true), // ZeroMeaningClosureDigest (-23)
        (64, true, true, false, true, true), // CodeDigestMismatch (-24)
        (64, true, true, true, false, true), // MeaningClosureMismatch (-25)
        (64, true, true, true, true, false), // StatementMismatch (-26)
    ];
    for &(code_len, exp_nz, mean_nz, code_eq, mean_eq, stmt_eq) in delta_vectors {
        let mut pod = [0u8; 128];
        write_u64_le(&mut pod, 0, code_len);
        write_u32_le(&mut pod, 8, u32::from(exp_nz));
        write_u32_le(&mut pod, 12, u32::from(mean_nz));
        write_u32_le(&mut pod, 16, u32::from(code_eq));
        write_u32_le(&mut pod, 20, u32::from(mean_eq));
        write_u32_le(&mut pod, 24, u32::from(stmt_eq));

        let expected = match verify_cic_delta_binding_policy(
            code_len, exp_nz, mean_nz, code_eq, mean_eq, stmt_eq,
        ) {
            Ok(_) => 0,
            Err(e) => core_cic_err_to_rc(e),
        };
        let actual = registry
            .dispatch_cic_policy_gate(port, 2, &pod)
            .expect("live sealed RX dispatch_cic_policy_gate(op=2)");
        assert_eq!(
            actual, expected,
            "CicPolicyGate delta parity mismatch for len={code_len}, code_eq={code_eq}"
        );
    }

    // Invalid opcode fails closed with -44.
    let zero_pod = [0u8; 128];
    let bad_op_rc = registry
        .dispatch_cic_policy_gate(port, 99, &zero_pod)
        .expect("live sealed RX dispatch_cic_policy_gate(op=99)");
    assert_eq!(bad_op_rc, -44);
}

#[derive(Clone)]
struct NpkgV3HeaderFixture {
    magic: [u8; 4],
    version: u32,
    isa_mask: u32,
    sym_count: u32,
    proof_count: u32,
    sym_table_off: u64,
    nptb_off: u64,
    nptb_magic: [u8; 8],
    nptb_entry_count: u32,
    nptb_reserved: u32,
    exec_region_off: u64,
    exec_region_len: u64,
    symbols: Vec<(u64, u64)>,
    pkg_len: usize,
}

impl NpkgV3HeaderFixture {
    fn valid_two_symbols() -> Self {
        Self {
            magic: *b"NPK3",
            version: 3,
            isa_mask: 0x01,
            sym_count: 2,
            proof_count: 2,
            sym_table_off: 64,
            nptb_off: 128,
            nptb_magic: NPKG_PROOF_TABLE_MAGIC,
            nptb_entry_count: 2,
            nptb_reserved: 0,
            exec_region_off: 256,
            exec_region_len: 96,
            symbols: vec![(256, 32), (288, 64)],
            pkg_len: 352,
        }
    }

    fn encode(&self) -> Vec<u8> {
        let mut buf = vec![0u8; self.pkg_len];
        if buf.len() >= 4 {
            buf[0..4].copy_from_slice(&self.magic);
        }
        if buf.len() >= 56 {
            write_u32_le(&mut buf, 4, self.version);
            write_u32_le(&mut buf, 8, self.isa_mask);
            write_u32_le(&mut buf, 12, self.sym_count);
            write_u32_le(&mut buf, 16, self.proof_count);
            write_u32_le(&mut buf, 20, 0);
            write_u64_le(&mut buf, 24, self.sym_table_off);
            write_u64_le(&mut buf, 32, self.nptb_off);
            write_u64_le(&mut buf, 40, self.exec_region_off);
            write_u64_le(&mut buf, 48, self.exec_region_len);
        }
        if let Ok(nptb_start) = usize::try_from(self.nptb_off) {
            if nptb_start.checked_add(16).is_some_and(|e| e <= buf.len()) {
                buf[nptb_start..nptb_start + 8].copy_from_slice(&self.nptb_magic);
                write_u32_le(&mut buf, nptb_start + 8, self.nptb_entry_count);
                write_u32_le(&mut buf, nptb_start + 12, self.nptb_reserved);
            }
        }
        if let Ok(sym_start) = usize::try_from(self.sym_table_off) {
            for (i, &(off, len)) in self.symbols.iter().enumerate() {
                if let Some(pos) = sym_start.checked_add(i * 16) {
                    if pos.checked_add(16).is_some_and(|e| e <= buf.len()) {
                        write_u64_le(&mut buf, pos, off);
                        write_u64_le(&mut buf, pos + 8, len);
                    }
                }
            }
        }
        buf
    }
}

fn encode_uleb128(mut v: u64) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
    out
}

fn build_nld1_stream(
    magic: [u8; 4],
    version: u16,
    flags: u16,
    base_digest: [u8; 32],
    uleb_tail: &[u8],
    payload_bytes: usize,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(40 + uleb_tail.len() + payload_bytes);
    out.extend_from_slice(&magic);
    out.extend_from_slice(&version.to_le_bytes());
    out.extend_from_slice(&flags.to_le_bytes());
    out.extend_from_slice(&base_digest);
    out.extend_from_slice(uleb_tail);
    out.resize(out.len() + payload_bytes, 0xCC);
    out
}

fn valid_lms_envelope_input(tree_height: u64, leaf_index_q: u64) -> Stage1LmsEnvelopeInput {
    let artifact = [0xA5u8; 32];
    Stage1LmsEnvelopeInput {
        magic: STAGE1_LMS_ENVELOPE_MAGIC,
        op_flags: 0b111,
        tree_height,
        leaf_index_q,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        artifact_blake3: artifact,
        expected_artifact_blake3: artifact,
    }
}

fn reference_lms_envelope_gate(input: &Stage1LmsEnvelopeInput) -> (i64, u64, u64) {
    if input.magic != STAGE1_LMS_ENVELOPE_MAGIC {
        return (-1, 0, 0);
    }
    if (input.op_flags & 1) == 0 {
        return (-2, 0, 0);
    }
    if (input.op_flags & 2) == 0 {
        return (-3, 0, 0);
    }
    if (input.op_flags & 4) == 0 || input.op_flags != 7 {
        return (-4, 0, 0);
    }
    let max_q = match input.tree_height {
        5 => 32u64,
        10 => 1024u64,
        _ => return (-5, 0, 0),
    };
    if input.leaf_index_q >= max_q {
        return (-6, 0, 0);
    }
    if input.spec_id == [0u8; 32] {
        return (-7, 0, 0);
    }
    if input.contract_id == [0u8; 32] {
        return (-8, 0, 0);
    }
    if input.abi_id == [0u8; 32] {
        return (-9, 0, 0);
    }
    if input.artifact_blake3 == [0u8; 32] {
        return (-10, 0, 0);
    }
    if input.expected_artifact_blake3 != input.artifact_blake3 {
        return (-11, 0, 0);
    }
    (0, input.tree_height, input.leaf_index_q)
}

fn verify_all_lms_envelope_gate_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) -> usize {
    let mut vectors: Vec<(&'static str, Stage1LmsEnvelopeInput, i64)> = Vec::new();

    // Positive boundary & nominal vectors (`rc == 0`, verifying decision header [0..24)).
    vectors.push(("valid H=5 q=0", valid_lms_envelope_input(5, 0), 0));
    vectors.push(("valid H=5 q=31", valid_lms_envelope_input(5, 31), 0));
    vectors.push(("valid H=10 q=0", valid_lms_envelope_input(10, 0), 0));
    vectors.push(("valid H=10 q=42", valid_lms_envelope_input(10, 42), 0));
    vectors.push(("valid H=10 q=1023", valid_lms_envelope_input(10, 1023), 0));

    // -1: bad magic (zero, 1-bit flip, v1 magic).
    let mut bad_magic_flip = valid_lms_envelope_input(5, 1);
    bad_magic_flip.magic ^= 1;
    vectors.push(("bad magic 1-bit flip", bad_magic_flip, -1));
    let mut bad_magic_zero = valid_lms_envelope_input(10, 1);
    bad_magic_zero.magic = 0;
    vectors.push(("bad magic zero", bad_magic_zero, -1));
    let mut bad_magic_v1 = valid_lms_envelope_input(10, 1);
    bad_magic_v1.magic = 0x4C4D_5345_5631_0001;
    vectors.push(("bad magic v1", bad_magic_v1, -1));

    // -2: unverified LMS signature (bit 0 clear).
    let mut bad_sig = valid_lms_envelope_input(5, 2);
    bad_sig.op_flags = 0b110;
    vectors.push(("unverified LMS sig (flags=6)", bad_sig, -2));
    let mut bad_sig_zero = valid_lms_envelope_input(5, 2);
    bad_sig_zero.op_flags = 0;
    vectors.push(("unverified LMS sig (flags=0)", bad_sig_zero, -2));

    // -3: dev-CI pubkey firewall (bit 1 clear).
    let mut bad_devci = valid_lms_envelope_input(5, 3);
    bad_devci.op_flags = 0b101;
    vectors.push(("dev-CI pubkey firewall (flags=5)", bad_devci, -3));

    // -4: unadmitted flag (bit 2 clear) or unknown upper flag bits set.
    let mut bad_admit = valid_lms_envelope_input(10, 4);
    bad_admit.op_flags = 0b011;
    vectors.push(("unadmitted flag (flags=3)", bad_admit, -4));
    let mut bad_extra_bits = valid_lms_envelope_input(10, 4);
    bad_extra_bits.op_flags = 0b1111;
    vectors.push(("unknown upper op_flags bits (flags=15)", bad_extra_bits, -4));

    // -5: invalid tree_height (must be 5 or 10).
    for bad_h in [0u64, 4, 6, 9, 11, 15, u64::MAX] {
        let mut v = valid_lms_envelope_input(5, 0);
        v.tree_height = bad_h;
        vectors.push(("invalid tree_height", v, -5));
    }

    // -6: leaf_index_q out of bounds (>= 32 for H=5, >= 1024 for H=10, unsigned u64::MAX).
    vectors.push(("H=5 leaf_index_q=32", valid_lms_envelope_input(5, 32), -6));
    vectors.push((
        "H=5 leaf_index_q=u64::MAX",
        valid_lms_envelope_input(5, u64::MAX),
        -6,
    ));
    vectors.push((
        "H=10 leaf_index_q=1024",
        valid_lms_envelope_input(10, 1024),
        -6,
    ));
    vectors.push((
        "H=10 leaf_index_q=u64::MAX",
        valid_lms_envelope_input(10, u64::MAX),
        -6,
    ));

    // -7: zero spec_id.
    let mut zero_spec = valid_lms_envelope_input(5, 7);
    zero_spec.spec_id = [0u8; 32];
    vectors.push(("zero spec_id", zero_spec, -7));

    // -8: zero contract_id.
    let mut zero_contract = valid_lms_envelope_input(5, 8);
    zero_contract.contract_id = [0u8; 32];
    vectors.push(("zero contract_id", zero_contract, -8));

    // -9: zero abi_id.
    let mut zero_abi = valid_lms_envelope_input(10, 9);
    zero_abi.abi_id = [0u8; 32];
    vectors.push(("zero abi_id", zero_abi, -9));

    // -10: zero artifact_blake3 (both matching-zero and mismatched expected).
    let mut zero_art = valid_lms_envelope_input(10, 10);
    zero_art.artifact_blake3 = [0u8; 32];
    zero_art.expected_artifact_blake3 = [0u8; 32];
    vectors.push(("zero artifact_blake3 (both zero)", zero_art, -10));
    let mut zero_art_mismatch = valid_lms_envelope_input(10, 10);
    zero_art_mismatch.artifact_blake3 = [0u8; 32];
    vectors.push((
        "zero artifact_blake3 (priority over -11)",
        zero_art_mismatch,
        -10,
    ));

    // -11: expected_artifact_blake3 mismatch across all 4 u64 words (bytes 0, 8, 16, 31).
    for byte_idx in [0usize, 8, 16, 31] {
        let mut mismatch = valid_lms_envelope_input(10, 11);
        mismatch.expected_artifact_blake3[byte_idx] ^= 0x01;
        vectors.push(("artifact_blake3 1-bit mismatch", mismatch, -11));
    }

    // Priority checks: earlier fields dominate later failures.
    let mut prio_magic = valid_lms_envelope_input(5, 999);
    prio_magic.magic = 0;
    prio_magic.op_flags = 0;
    prio_magic.artifact_blake3 = [0u8; 32];
    vectors.push(("priority magic over flags/leaf/artifact", prio_magic, -1));

    let mut prio_height = valid_lms_envelope_input(7, 9999);
    prio_height.spec_id = [0u8; 32];
    vectors.push(("priority height over leaf/spec", prio_height, -5));

    for (label, input, expected_rc) in &vectors {
        let expected = reference_lms_envelope_gate(input);
        assert_eq!(expected.0, *expected_rc, "reference table sanity: {label}");
        let actual = registry
            .dispatch_stage1_lms_envelope_gate(port, input)
            .unwrap_or_else(|e| {
                panic!("live sealed RX dispatch_stage1_lms_envelope_gate ({label}): {e}")
            });
        assert_eq!(
            actual, expected,
            "LmsEnvelopeGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw StoreWorld ABI negative controls: invalid op (-44) and out-of-bounds %in_len (-1).
    let raw_env = encode_stage1_lms_envelope(&valid_lms_envelope_input(5, 1));
    let raw_cases: &[(&str, i64, i64, i64)] = &[
        ("bad op=1", 1, 256, -44),
        ("short in_len=255", 0, 255, -1),
        ("oversized in_len=513", 0, 513, -1),
        ("negative in_len=-1", 0, -1, -1),
    ];
    for &(label, op, in_len, expected_rc) in raw_cases {
        let mut out = [0u8; 64];
        let mut io = [0u8; 512];
        io[..256].copy_from_slice(&raw_env);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut io,
            op,
            arg: in_len,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::LmsEnvelopeGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw LmsEnvelopeGate call ({label}): {e}"));
        assert_eq!(rc, expected_rc, "raw LmsEnvelopeGate mismatch ({label})");
        assert_eq!(
            i64::from_le_bytes(out[0..8].try_into().expect("8B status")),
            expected_rc,
            "raw LmsEnvelopeGate %out[0..8) status mismatch ({label})"
        );
        assert_eq!(&out[8..24], &[0u8; 16], "error must zero height/leaf");
    }

    vectors.len() + raw_cases.len()
}

fn valid_nssa_definit_input(
    buf_param_count: u64,
    scalar_param_count: u64,
    defined_before_mask: u64,
    then_defined_mask: u64,
    else_defined_mask: u64,
    read_mask: u64,
    max_nesting_depth: u64,
) -> Stage1NssaDefInitInput {
    Stage1NssaDefInitInput {
        magic: STAGE1_NSSA_DEFINIT_MAGIC,
        buf_param_count,
        scalar_param_count,
        buffers_first_flag: 1,
        defined_before_mask,
        then_defined_mask,
        else_defined_mask,
        claimed_join_mask: then_defined_mask & else_defined_mask,
        read_mask,
        max_nesting_depth,
        stmt_after_ret_flag: 0,
    }
}

fn reference_nssa_definit_gate(input: &Stage1NssaDefInitInput) -> (i64, u64, u64) {
    if input.magic != STAGE1_NSSA_DEFINIT_MAGIC {
        return (-1, 0, 0);
    }
    if !(1..=4).contains(&input.buf_param_count) {
        return (-2, 0, 0);
    }
    if input.scalar_param_count > 4 {
        return (-3, 0, 0);
    }
    let total_params = input.buf_param_count + input.scalar_param_count;
    if total_params > 6 {
        return (-3, 0, 0);
    }
    if input.buffers_first_flag != 1 {
        return (-4, 0, 0);
    }
    if (input.then_defined_mask & input.defined_before_mask) != input.defined_before_mask {
        return (-5, 0, 0);
    }
    if (input.else_defined_mask & input.defined_before_mask) != input.defined_before_mask {
        return (-6, 0, 0);
    }
    let actual_join = input.then_defined_mask & input.else_defined_mask;
    if input.claimed_join_mask != actual_join {
        return (-7, 0, 0);
    }
    if (input.read_mask & !input.claimed_join_mask) != 0 {
        return (-8, 0, 0);
    }
    if input.max_nesting_depth > 32 {
        return (-9, 0, 0);
    }
    if input.stmt_after_ret_flag != 0 {
        return (-10, 0, 0);
    }
    (0, input.claimed_join_mask, total_params)
}

fn verify_all_nssa_definit_gate_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) -> usize {
    let mut vectors: Vec<(&'static str, Stage1NssaDefInitInput, i64)> = Vec::new();

    // Positive boundary & nominal vectors (`rc == 0`, verifying decision header [0..24)).
    vectors.push((
        "valid minimal buf=1 scalar=0 depth=0",
        valid_nssa_definit_input(1, 0, 0x01, 0x03, 0x05, 0x01, 0),
        0,
    ));
    vectors.push((
        "valid nominal buf=2 scalar=2 join=0x1F",
        valid_nssa_definit_input(2, 2, 0x0F, 0x3F, 0x5F, 0x15, 4),
        0,
    ));
    vectors.push((
        "valid max buf=4 scalar=2 total=6 depth=32",
        valid_nssa_definit_input(4, 2, 0x00FF, 0x0FFF, 0xF0FF, 0x00FF, 32),
        0,
    ));
    vectors.push((
        "valid max scalar buf=2 scalar=4 msb bit63",
        valid_nssa_definit_input(
            2,
            4,
            0,
            0x8000_0000_0000_0000,
            0x8000_0000_0000_0000,
            0x8000_0000_0000_0000,
            1,
        ),
        0,
    ));
    vectors.push((
        "valid empty masks read=0",
        valid_nssa_definit_input(1, 1, 0, 0, 0, 0, 0),
        0,
    ));
    vectors.push((
        "valid full u64::MAX masks",
        valid_nssa_definit_input(3, 3, u64::MAX, u64::MAX, u64::MAX, u64::MAX, 32),
        0,
    ));

    // -1: bad magic (1-bit flip, zero, wrong version).
    let mut bad_magic_flip = valid_nssa_definit_input(2, 2, 0x0F, 0x1F, 0x1F, 0x0F, 2);
    bad_magic_flip.magic ^= 1;
    vectors.push(("bad magic 1-bit flip", bad_magic_flip, -1));
    let mut bad_magic_zero = valid_nssa_definit_input(2, 2, 0x0F, 0x1F, 0x1F, 0x0F, 2);
    bad_magic_zero.magic = 0;
    vectors.push(("bad magic zero", bad_magic_zero, -1));
    let mut bad_magic_v2 = valid_nssa_definit_input(2, 2, 0x0F, 0x1F, 0x1F, 0x0F, 2);
    bad_magic_v2.magic = 0x4E53_5341_4449_0002;
    vectors.push(("bad magic version 2", bad_magic_v2, -1));

    // -2: bad buf_param_count (0, 5, u64::MAX).
    for bad_buf in [0u64, 5, u64::MAX] {
        vectors.push((
            "bad buf_param_count",
            valid_nssa_definit_input(bad_buf, 1, 0x01, 0x01, 0x01, 0x01, 1),
            -2,
        ));
    }

    // -3: bad scalar_param_count (> 4, u64::MAX wrap trap) or total_params > 6.
    for (label, buf_c, scalar_c) in [
        ("scalar_param_count=5 (total=6)", 1u64, 5u64),
        (
            "scalar_param_count=u64::MAX wraparound trap",
            1u64,
            u64::MAX,
        ),
        ("total_params=7 (3+4)", 3u64, 4u64),
        ("total_params=7 (4+3)", 4u64, 3u64),
        ("total_params=8 (4+4)", 4u64, 4u64),
    ] {
        vectors.push((
            label,
            valid_nssa_definit_input(buf_c, scalar_c, 0x01, 0x01, 0x01, 0x01, 1),
            -3,
        ));
    }

    // -4: buffers_first_flag != 1 (0, 2, u64::MAX).
    for bad_flag in [0u64, 2, u64::MAX] {
        let mut v = valid_nssa_definit_input(2, 2, 0x0F, 0x0F, 0x0F, 0x0F, 2);
        v.buffers_first_flag = bad_flag;
        vectors.push(("buffers_first violation", v, -4));
    }

    // -5: then_defined_mask not a superset of defined_before_mask.
    let mut bad_then_lsb = valid_nssa_definit_input(2, 2, 0x0F, 0x0E, 0x0F, 0x0E, 2);
    bad_then_lsb.claimed_join_mask = 0x0E;
    vectors.push(("then missing before bit 0", bad_then_lsb, -5));
    let mut bad_then_msb = valid_nssa_definit_input(
        2,
        2,
        0x8000_0000_0000_0001,
        0x0000_0000_0000_0001,
        0x8000_0000_0000_0001,
        0x0000_0000_0000_0001,
        2,
    );
    bad_then_msb.claimed_join_mask = 0x0000_0000_0000_0001;
    vectors.push(("then missing before bit 63", bad_then_msb, -5));

    // -6: else_defined_mask not a superset of defined_before_mask.
    let mut bad_else_lsb = valid_nssa_definit_input(2, 2, 0x0F, 0x0F, 0x0E, 0x0E, 2);
    bad_else_lsb.claimed_join_mask = 0x0E;
    vectors.push(("else missing before bit 0", bad_else_lsb, -6));
    let mut bad_else_msb = valid_nssa_definit_input(
        2,
        2,
        0x8000_0000_0000_0001,
        0x8000_0000_0000_0001,
        0x0000_0000_0000_0001,
        0x0000_0000_0000_0001,
        2,
    );
    bad_else_msb.claimed_join_mask = 0x0000_0000_0000_0001;
    vectors.push(("else missing before bit 63", bad_else_msb, -6));

    // -7: claimed_join_mask != (then & else) (union over-claim, under-claim, spurious bit).
    let mut bad_join_union = valid_nssa_definit_input(2, 2, 0x0F, 0x1F, 0x2F, 0x0F, 2);
    bad_join_union.claimed_join_mask = 0x3F;
    vectors.push(("claimed_join over-claimed union", bad_join_union, -7));
    let mut bad_join_under = valid_nssa_definit_input(2, 2, 0x0F, 0x1F, 0x1F, 0x0F, 2);
    bad_join_under.claimed_join_mask = 0x0F;
    vectors.push(("claimed_join under-claimed", bad_join_under, -7));
    let mut bad_join_spurious = valid_nssa_definit_input(2, 2, 0x0F, 0x0F, 0x0F, 0x0F, 2);
    bad_join_spurious.claimed_join_mask = 0x8000_0000_0000_000F;
    vectors.push(("claimed_join spurious msb bit", bad_join_spurious, -7));

    // -8: use-before-def ((read_mask & !claimed_join_mask) != 0).
    vectors.push((
        "read branch-local only defined in then",
        valid_nssa_definit_input(2, 2, 0x0F, 0x1F, 0x0F, 0x10, 2),
        -8,
    ));
    vectors.push((
        "read branch-local only defined in else",
        valid_nssa_definit_input(2, 2, 0x0F, 0x0F, 0x2F, 0x20, 2),
        -8,
    ));
    vectors.push((
        "read completely undefined msb slot",
        valid_nssa_definit_input(2, 2, 0x0F, 0x0F, 0x0F, 0x8000_0000_0000_000F, 2),
        -8,
    ));

    // -9: max_nesting_depth > 32 (33, 64, u64::MAX).
    for bad_depth in [33u64, 64, u64::MAX] {
        vectors.push((
            "max_nesting_depth exceeded",
            valid_nssa_definit_input(2, 2, 0x0F, 0x0F, 0x0F, 0x0F, bad_depth),
            -9,
        ));
    }

    // -10: stmt_after_ret_flag != 0 (1, 2, u64::MAX).
    for bad_ret in [1u64, 2, u64::MAX] {
        let mut v = valid_nssa_definit_input(2, 2, 0x0F, 0x0F, 0x0F, 0x0F, 4);
        v.stmt_after_ret_flag = bad_ret;
        vectors.push(("stmt_after_ret_flag nonzero", v, -10));
    }

    // Priority ordering checks: earlier errors strictly dominate later errors.
    let mut prio_magic = valid_nssa_definit_input(0, 99, 0xFF, 0, 0, u64::MAX, 99);
    prio_magic.magic = 0;
    prio_magic.buffers_first_flag = 0;
    prio_magic.stmt_after_ret_flag = 1;
    vectors.push(("priority -1 magic over all", prio_magic, -1));

    let mut prio_buf = valid_nssa_definit_input(0, u64::MAX, 0x0F, 0, 0, 0xFF, 99);
    prio_buf.buffers_first_flag = 0;
    vectors.push(("priority -2 buf over total/flag", prio_buf, -2));

    let mut prio_then = valid_nssa_definit_input(2, 2, 0x0F, 0x01, 0x01, 0xFF, 99);
    prio_then.claimed_join_mask = 0xFF;
    vectors.push(("priority -5 then over else/join/read/depth", prio_then, -5));

    let mut prio_join = valid_nssa_definit_input(2, 2, 0x0F, 0x1F, 0x2F, 0xFF, 99);
    prio_join.claimed_join_mask = 0x3F;
    prio_join.stmt_after_ret_flag = 1;
    vectors.push(("priority -7 join over read/depth/ret", prio_join, -7));

    for (label, input, expected_rc) in &vectors {
        let expected = reference_nssa_definit_gate(input);
        assert_eq!(expected.0, *expected_rc, "reference table sanity: {label}");
        let actual = registry
            .dispatch_stage1_nssa_definit_gate(port, input)
            .unwrap_or_else(|e| {
                panic!("live sealed RX dispatch_stage1_nssa_definit_gate ({label}): {e}")
            });
        assert_eq!(
            actual, expected,
            "NssaDefInitGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw StoreWorld ABI controls: invalid op (-44), out-of-bounds %in_len (-1), and max %in_len=512 (0).
    let raw_frame =
        encode_stage1_nssa_definit(&valid_nssa_definit_input(2, 2, 0x0F, 0x3F, 0x5F, 0x15, 4));
    let raw_cases: &[(&str, i64, i64, i64, u64, u64)] = &[
        ("bad op=1", 1, 128, -44, 0, 0),
        ("bad op=-1", -1, 128, -44, 0, 0),
        ("short in_len=127", 0, 127, -1, 0, 0),
        ("oversized in_len=513", 0, 513, -1, 0, 0),
        ("negative in_len=-1", 0, -1, -1, 0, 0),
        ("max valid in_len=512", 0, 512, 0, 0x1F, 4),
    ];
    for &(label, op, in_len, expected_rc, exp_join, exp_total) in raw_cases {
        let mut out = [0u8; 64];
        let mut io = [0u8; 512];
        io[..128].copy_from_slice(&raw_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut io,
            op,
            arg: in_len,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::NssaDefInitGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw NssaDefInitGate call ({label}): {e}"));
        assert_eq!(rc, expected_rc, "raw NssaDefInitGate mismatch ({label})");
        assert_eq!(
            i64::from_le_bytes(out[0..8].try_into().expect("8B status")),
            expected_rc,
            "raw NssaDefInitGate %out[0..8) status mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B join")),
            exp_join,
            "raw NssaDefInitGate %out[8..16) join mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B total")),
            exp_total,
            "raw NssaDefInitGate %out[16..24) total_params mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

#[derive(Clone, Copy)]
struct Elf64PhdrSpec {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_paddr: u64,
    p_filesz: u64,
    p_memsz: u64,
}

fn build_static_pvh_elf64(
    e_type: u16,
    e_machine: u16,
    e_entry: u64,
    e_phoff: u64,
    phdrs: &[Elf64PhdrSpec],
    total_len: usize,
) -> Vec<u8> {
    let mut buf = vec![0u8; total_len];
    if buf.len() >= 64 {
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&e_type.to_le_bytes());
        buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        write_u32_le(&mut buf, 20, 1); // e_version
        write_u64_le(&mut buf, 24, e_entry);
        write_u64_le(&mut buf, 32, e_phoff);
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        buf[56..58].copy_from_slice(&u16::try_from(phdrs.len()).expect("phnum u16").to_le_bytes());
    }
    if let Ok(ph_base) = usize::try_from(e_phoff) {
        for (i, p) in phdrs.iter().enumerate() {
            if let Some(off) = ph_base.checked_add(i * 56) {
                if off.checked_add(56).is_some_and(|e| e <= buf.len()) {
                    write_u32_le(&mut buf, off, p.p_type);
                    write_u32_le(&mut buf, off + 4, p.p_flags);
                    write_u64_le(&mut buf, off + 8, p.p_offset);
                    write_u64_le(&mut buf, off + 16, p.p_vaddr);
                    write_u64_le(&mut buf, off + 24, p.p_paddr);
                    write_u64_le(&mut buf, off + 32, p.p_filesz);
                    write_u64_le(&mut buf, off + 40, p.p_memsz);
                }
            }
        }
    }
    buf
}

fn valid_static_pvh_elf64() -> Vec<u8> {
    let phdrs = [
        Elf64PhdrSpec {
            p_type: 1,  // PT_LOAD
            p_flags: 5, // PF_R | PF_X
            p_offset: 256,
            p_vaddr: 0x0010_0000,
            p_paddr: 0x0010_0000,
            p_filesz: 128,
            p_memsz: 0x1000,
        },
        Elf64PhdrSpec {
            p_type: 1,  // PT_LOAD
            p_flags: 6, // PF_R | PF_W
            p_offset: 384,
            p_vaddr: 0x0010_2000,
            p_paddr: 0x0010_2000,
            p_filesz: 64,
            p_memsz: 0x1000,
        },
    ];
    build_static_pvh_elf64(2, 62, 0x0010_0000, 64, &phdrs, 512)
}

fn verify_all_elf_pvh_gate_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) -> usize {
    let mut vectors: Vec<(&'static str, Vec<u8>, Stage1ElfPvhSummary)> = Vec::new();

    // Positive: x86_64, aarch64, riscv64 valid static-PVH ELF64.
    let valid_x86 = valid_static_pvh_elf64();
    vectors.push((
        "valid x86_64 2-segment static-PVH ELF64",
        valid_x86.clone(),
        Stage1ElfPvhSummary {
            status: 0,
            pt_load_count: 2,
            rx_load_count: 1,
            entry_vaddr: 0x0010_0000,
        },
    ));
    let mut valid_arm = valid_x86.clone();
    valid_arm[18..20].copy_from_slice(&183u16.to_le_bytes());
    vectors.push((
        "valid aarch64 static-PVH ELF64",
        valid_arm,
        Stage1ElfPvhSummary {
            status: 0,
            pt_load_count: 2,
            rx_load_count: 1,
            entry_vaddr: 0x0010_0000,
        },
    ));
    let mut valid_rv = valid_x86.clone();
    valid_rv[18..20].copy_from_slice(&243u16.to_le_bytes());
    vectors.push((
        "valid riscv64 static-PVH ELF64",
        valid_rv,
        Stage1ElfPvhSummary {
            status: 0,
            pt_load_count: 2,
            rx_load_count: 1,
            entry_vaddr: 0x0010_0000,
        },
    ));

    let err_sum = |status: i64| Stage1ElfPvhSummary {
        status,
        pt_load_count: 0,
        rx_load_count: 0,
        entry_vaddr: 0,
    };

    // Error 1: truncated (< 64 B).
    vectors.push(("truncated 63 B", vec![0u8; 63], err_sum(1)));

    // Error 2: bad ELF magic.
    let mut bad_magic = valid_x86.clone();
    bad_magic[0] = b'X';
    vectors.push(("bad ELF magic", bad_magic, err_sum(2)));

    // Error 3: bad EI_CLASS (ELF32).
    let mut bad_class = valid_x86.clone();
    bad_class[4] = 1;
    vectors.push(("bad EI_CLASS=1", bad_class, err_sum(3)));

    // Error 4: ET_DYN rejected (must be ET_EXEC=2).
    let mut bad_dyn = valid_x86.clone();
    bad_dyn[16..18].copy_from_slice(&3u16.to_le_bytes());
    vectors.push(("ET_DYN rejected", bad_dyn, err_sum(4)));

    // Error 5: unsupported e_machine.
    let mut bad_mach = valid_x86.clone();
    bad_mach[18..20].copy_from_slice(&40u16.to_le_bytes());
    vectors.push(("unsupported e_machine=40", bad_mach, err_sum(5)));

    // Error 6: bad e_ehsize.
    let mut bad_eh = valid_x86.clone();
    bad_eh[52..54].copy_from_slice(&52u16.to_le_bytes());
    vectors.push(("bad e_ehsize=52", bad_eh, err_sum(6)));

    // Error 7: e_phnum == 0 and e_phnum == 17.
    let mut bad_ph0 = valid_x86.clone();
    bad_ph0[56..58].copy_from_slice(&0u16.to_le_bytes());
    vectors.push(("e_phnum=0", bad_ph0, err_sum(7)));
    let mut bad_ph17 = valid_x86.clone();
    bad_ph17[56..58].copy_from_slice(&17u16.to_le_bytes());
    vectors.push(("e_phnum=17", bad_ph17, err_sum(7)));

    // Error 8: PHDR table out of bounds.
    let mut bad_phoff = valid_x86.clone();
    write_u64_le(&mut bad_phoff, 32, 480);
    vectors.push(("e_phoff OOB", bad_phoff, err_sum(8)));

    // Error 9: forbidden PT_DYNAMIC (2) / PT_INTERP (3).
    let dyn_phdr = build_static_pvh_elf64(
        2,
        62,
        0x0010_0000,
        64,
        &[Elf64PhdrSpec {
            p_type: 2,
            p_flags: 4,
            p_offset: 256,
            p_vaddr: 0x0010_0000,
            p_paddr: 0x0010_0000,
            p_filesz: 32,
            p_memsz: 32,
        }],
        512,
    );
    vectors.push(("forbidden PT_DYNAMIC", dyn_phdr, err_sum(9)));

    // Error 10: p_filesz > p_memsz.
    let bad_ext = build_static_pvh_elf64(
        2,
        62,
        0x0010_0000,
        64,
        &[Elf64PhdrSpec {
            p_type: 1,
            p_flags: 5,
            p_offset: 256,
            p_vaddr: 0x0010_0000,
            p_paddr: 0x0010_0000,
            p_filesz: 128,
            p_memsz: 64,
        }],
        512,
    );
    vectors.push(("PT_LOAD filesz > memsz", bad_ext, err_sum(10)));

    // Error 11: W^X violation (PF_R | PF_W | PF_X = 7).
    let bad_wx = build_static_pvh_elf64(
        2,
        62,
        0x0010_0000,
        64,
        &[Elf64PhdrSpec {
            p_type: 1,
            p_flags: 7,
            p_offset: 256,
            p_vaddr: 0x0010_0000,
            p_paddr: 0x0010_0000,
            p_filesz: 64,
            p_memsz: 0x1000,
        }],
        512,
    );
    vectors.push(("PT_LOAD W+X violation", bad_wx, err_sum(11)));

    // Error 12: identity-mapping violation (p_paddr != p_vaddr, Invariant #8).
    let bad_id = build_static_pvh_elf64(
        2,
        62,
        0x0010_0000,
        64,
        &[Elf64PhdrSpec {
            p_type: 1,
            p_flags: 5,
            p_offset: 256,
            p_vaddr: 0x0010_0000,
            p_paddr: 0x0020_0000,
            p_filesz: 64,
            p_memsz: 0x1000,
        }],
        512,
    );
    vectors.push(("PT_LOAD p_paddr != p_vaddr", bad_id, err_sum(12)));

    // Error 13: pairwise physical overlap (Invariant #8).
    let bad_ovl = build_static_pvh_elf64(
        2,
        62,
        0x0010_0000,
        64,
        &[
            Elf64PhdrSpec {
                p_type: 1,
                p_flags: 5,
                p_offset: 256,
                p_vaddr: 0x0010_0000,
                p_paddr: 0x0010_0000,
                p_filesz: 64,
                p_memsz: 0x2000,
            },
            Elf64PhdrSpec {
                p_type: 1,
                p_flags: 6,
                p_offset: 320,
                p_vaddr: 0x0010_1000,
                p_paddr: 0x0010_1000,
                p_filesz: 64,
                p_memsz: 0x1000,
            },
        ],
        512,
    );
    vectors.push(("PT_LOAD pairwise physical overlap", bad_ovl, err_sum(13)));

    // Error 14: missing executable PF_X PT_LOAD segment.
    let no_rx = build_static_pvh_elf64(
        2,
        62,
        0x0010_0000,
        64,
        &[Elf64PhdrSpec {
            p_type: 1,
            p_flags: 6,
            p_offset: 256,
            p_vaddr: 0x0010_0000,
            p_paddr: 0x0010_0000,
            p_filesz: 64,
            p_memsz: 0x1000,
        }],
        512,
    );
    vectors.push(("zero PF_X PT_LOAD", no_rx, err_sum(14)));

    for (label, elf_bytes, expected) in &vectors {
        let actual = registry
            .dispatch_stage1_elf_pvh_gate(port, elf_bytes)
            .unwrap_or_else(|e| {
                panic!("live sealed RX dispatch_stage1_elf_pvh_gate ({label}): {e}")
            });
        assert_eq!(
            actual, *expected,
            "ElfPvhGate live silicon parity mismatch for `{label}`"
        );
    }

    // Oversized input (> 4096 B) fails closed before invoking sealed RX code.
    let too_big = vec![0u8; 4097];
    let err = registry
        .dispatch_stage1_elf_pvh_gate(port, &too_big)
        .expect_err("oversized ELF image must fail closed");
    assert_eq!(err.code, E_STAGE1_TCB_INPUT_TOO_LARGE);

    vectors.len() + 1
}

fn valid_wx_seal_input_stage_rw() -> Stage1WxSealInput {
    Stage1WxSealInput {
        cur_state: STAGE1_WX_STATE_UNMAPPED,
        next_state: STAGE1_WX_STATE_STAGED_RW,
        has_seal_permit: 0,
        has_tlb_flush_witness: 0,
        has_icache_flush_witness: 0,
        prot_flags: STAGE1_WX_PROT_RW,
        page_addr: 0x0040_0000,
        region_len: 8192,
        sym_off: 64,
        sym_len: 512,
        expected_rx_digest: [0u8; 32],
        actual_rx_digest: [0u8; 32],
    }
}

fn valid_wx_seal_input_rx_clean() -> Stage1WxSealInput {
    let digest = [0x5Au8; 32];
    Stage1WxSealInput {
        cur_state: STAGE1_WX_STATE_STAGED_RW,
        next_state: STAGE1_WX_STATE_RX_CLEAN,
        has_seal_permit: 1,
        has_tlb_flush_witness: 0,
        has_icache_flush_witness: 1,
        prot_flags: STAGE1_WX_PROT_RX,
        page_addr: 0x0040_0000,
        region_len: 8192,
        sym_off: 64,
        sym_len: 512,
        expected_rx_digest: digest,
        actual_rx_digest: digest,
    }
}

fn valid_wx_seal_input_revoke() -> Stage1WxSealInput {
    Stage1WxSealInput {
        cur_state: STAGE1_WX_STATE_RX_CLEAN,
        next_state: STAGE1_WX_STATE_REVOKED,
        has_seal_permit: 0,
        has_tlb_flush_witness: 1,
        has_icache_flush_witness: 0,
        prot_flags: STAGE1_WX_PROT_NONE,
        page_addr: 0x0040_0000,
        region_len: 8192,
        sym_off: 64,
        sym_len: 512,
        expected_rx_digest: [0u8; 32],
        actual_rx_digest: [0u8; 32],
    }
}

fn reference_wx_seal_gate(input: &Stage1WxSealInput) -> Stage1WxSealSummary {
    let err = |status: i64| Stage1WxSealSummary {
        status,
        next_state: 0,
        region_pages: 0,
        sym_end: 0,
    };
    let is_wx_both = (input.prot_flags & 6) == 6;
    let prot_unknown = input.prot_flags > 7;
    let rw_with_x = input.next_state == STAGE1_WX_STATE_STAGED_RW && (input.prot_flags & 4) != 0;
    let rx_with_w = input.next_state == STAGE1_WX_STATE_RX_CLEAN && (input.prot_flags & 2) != 0;
    let rev_with_prot = input.next_state == STAGE1_WX_STATE_REVOKED && input.prot_flags != 0;
    if is_wx_both || prot_unknown || rw_with_x || rx_with_w || rev_with_prot {
        return err(2);
    }
    if input.cur_state > 3 || input.next_state > 3 {
        return err(3);
    }
    if input.cur_state == STAGE1_WX_STATE_REVOKED {
        return err(4);
    }
    let legal = matches!(
        (input.cur_state, input.next_state),
        (STAGE1_WX_STATE_UNMAPPED, STAGE1_WX_STATE_STAGED_RW)
            | (STAGE1_WX_STATE_STAGED_RW, STAGE1_WX_STATE_RX_CLEAN)
            | (STAGE1_WX_STATE_RX_CLEAN, STAGE1_WX_STATE_REVOKED)
    );
    if !legal {
        return err(5);
    }
    if input.has_seal_permit > 1
        || (input.cur_state == STAGE1_WX_STATE_STAGED_RW
            && input.next_state == STAGE1_WX_STATE_RX_CLEAN
            && input.has_seal_permit != 1)
    {
        return err(6);
    }
    if input.has_icache_flush_witness > 1
        || (input.cur_state == STAGE1_WX_STATE_STAGED_RW
            && input.next_state == STAGE1_WX_STATE_RX_CLEAN
            && input.has_icache_flush_witness != 1)
    {
        return err(7);
    }
    if input.has_tlb_flush_witness > 1
        || (input.cur_state == STAGE1_WX_STATE_RX_CLEAN
            && input.next_state == STAGE1_WX_STATE_REVOKED
            && input.has_tlb_flush_witness != 1)
    {
        return err(8);
    }
    if input.page_addr == 0 || (input.page_addr & 4095) != 0 {
        return err(9);
    }
    if input.region_len == 0
        || (input.region_len & 4095) != 0
        || input.region_len > STAGE1_WX_MAX_REGION_BYTES
        || input.page_addr.checked_add(input.region_len).is_none()
    {
        return err(10);
    }
    let Some(sym_end) = input.sym_off.checked_add(input.sym_len) else {
        return err(11);
    };
    if input.sym_len == 0 || sym_end > input.region_len {
        return err(11);
    }
    if input.next_state == STAGE1_WX_STATE_RX_CLEAN
        && (input.expected_rx_digest == [0u8; 32]
            || input.expected_rx_digest != input.actual_rx_digest)
    {
        return err(12);
    }
    Stage1WxSealSummary {
        status: 0,
        next_state: u64::from(input.next_state),
        region_pages: input.region_len >> 12,
        sym_end,
    }
}

fn verify_all_wx_seal_gate_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) -> usize {
    let mut vectors: Vec<(&'static str, Stage1WxSealInput, i64)> = Vec::new();

    // Positive legal transitions: 0->1 (Unmapped->StagedRw), 1->2 (StagedRw->RxClean), 2->3 (RxClean->Revoked).
    vectors.push((
        "valid 0->1 Unmapped->StagedRw",
        valid_wx_seal_input_stage_rw(),
        0,
    ));
    vectors.push((
        "valid 1->2 StagedRw->RxClean",
        valid_wx_seal_input_rx_clean(),
        0,
    ));
    vectors.push((
        "valid 2->3 RxClean->Revoked",
        valid_wx_seal_input_revoke(),
        0,
    ));
    let mut max_region = valid_wx_seal_input_rx_clean();
    max_region.region_len = STAGE1_WX_MAX_REGION_BYTES;
    max_region.sym_off = STAGE1_WX_MAX_REGION_BYTES - 4096;
    max_region.sym_len = 4096;
    vectors.push(("valid 1->2 max 16MiB exact boundary", max_region, 0));

    // Error 2: W+X (WX=6, RWX=7), unknown prot_flags (8), X on StagedRw, W on RxClean, non-zero on Revoked.
    for (label, mut v, prot) in [
        (
            "W+X (WX=6) forbidden",
            valid_wx_seal_input_rx_clean(),
            STAGE1_WX_PROT_WX,
        ),
        (
            "W+X (RWX=7) forbidden",
            valid_wx_seal_input_rx_clean(),
            STAGE1_WX_PROT_RWX,
        ),
        ("unknown prot_flags=8", valid_wx_seal_input_stage_rw(), 8u32),
        (
            "X bit on StagedRw",
            valid_wx_seal_input_stage_rw(),
            STAGE1_WX_PROT_RX,
        ),
        (
            "W bit on RxClean",
            valid_wx_seal_input_rx_clean(),
            STAGE1_WX_PROT_RW,
        ),
        (
            "non-zero prot on Revoked",
            valid_wx_seal_input_revoke(),
            1u32,
        ),
    ] {
        v.prot_flags = prot;
        vectors.push((label, v, 2));
    }

    // Error 3: invalid state encoding (> 3).
    let mut bad_cur = valid_wx_seal_input_stage_rw();
    bad_cur.cur_state = 4;
    vectors.push(("invalid cur_state=4", bad_cur, 3));
    let mut bad_next = valid_wx_seal_input_stage_rw();
    bad_next.next_state = 9;
    bad_next.prot_flags = 0;
    vectors.push(("invalid next_state=9", bad_next, 3));

    // Error 4: forbidden resurrection from Revoked (3 -> 0, 1, 2, 3).
    for (label, target, prot) in [
        (
            "resurrect Revoked->Unmapped",
            STAGE1_WX_STATE_UNMAPPED,
            STAGE1_WX_PROT_NONE,
        ),
        (
            "resurrect Revoked->StagedRw",
            STAGE1_WX_STATE_STAGED_RW,
            STAGE1_WX_PROT_RW,
        ),
        (
            "resurrect Revoked->RxClean",
            STAGE1_WX_STATE_RX_CLEAN,
            STAGE1_WX_PROT_RX,
        ),
        (
            "resurrect Revoked->Revoked",
            STAGE1_WX_STATE_REVOKED,
            STAGE1_WX_PROT_NONE,
        ),
    ] {
        let mut v = valid_wx_seal_input_rx_clean();
        v.cur_state = STAGE1_WX_STATE_REVOKED;
        v.next_state = target;
        v.prot_flags = prot;
        vectors.push((label, v, 4));
    }

    // Error 5: illegal transitions including StagedRw->Revoked shortcut, Unmapped->RxClean, RxClean->StagedRw.
    for (label, cur, next, prot) in [
        (
            "StagedRw->Revoked shortcut",
            STAGE1_WX_STATE_STAGED_RW,
            STAGE1_WX_STATE_REVOKED,
            STAGE1_WX_PROT_NONE,
        ),
        (
            "Unmapped->RxClean skip",
            STAGE1_WX_STATE_UNMAPPED,
            STAGE1_WX_STATE_RX_CLEAN,
            STAGE1_WX_PROT_RX,
        ),
        (
            "Unmapped->Revoked skip",
            STAGE1_WX_STATE_UNMAPPED,
            STAGE1_WX_STATE_REVOKED,
            STAGE1_WX_PROT_NONE,
        ),
        (
            "RxClean->StagedRw downgrade",
            STAGE1_WX_STATE_RX_CLEAN,
            STAGE1_WX_STATE_STAGED_RW,
            STAGE1_WX_PROT_RW,
        ),
        (
            "StagedRw->StagedRw self",
            STAGE1_WX_STATE_STAGED_RW,
            STAGE1_WX_STATE_STAGED_RW,
            STAGE1_WX_PROT_RW,
        ),
        (
            "RxClean->RxClean self",
            STAGE1_WX_STATE_RX_CLEAN,
            STAGE1_WX_STATE_RX_CLEAN,
            STAGE1_WX_PROT_RX,
        ),
    ] {
        let mut v = valid_wx_seal_input_rx_clean();
        v.cur_state = cur;
        v.next_state = next;
        v.prot_flags = prot;
        vectors.push((label, v, 5));
    }

    // Error 6: missing seal permit on StagedRw->RxClean or non-boolean > 1.
    let mut no_permit = valid_wx_seal_input_rx_clean();
    no_permit.has_seal_permit = 0;
    vectors.push(("missing seal permit on 1->2", no_permit, 6));
    let mut bad_permit = valid_wx_seal_input_stage_rw();
    bad_permit.has_seal_permit = 2;
    vectors.push(("invalid seal permit=2", bad_permit, 6));

    // Error 7: missing icache flush witness on StagedRw->RxClean or non-boolean > 1.
    let mut no_icache = valid_wx_seal_input_rx_clean();
    no_icache.has_icache_flush_witness = 0;
    vectors.push(("missing icache flush witness on 1->2", no_icache, 7));

    // Error 8: missing TLB flush witness on RxClean->Revoked or non-boolean > 1.
    let mut no_tlb = valid_wx_seal_input_revoke();
    no_tlb.has_tlb_flush_witness = 0;
    vectors.push(("missing TLB flush witness on 2->3", no_tlb, 8));

    // Error 9: invalid page_addr (0 or unaligned).
    let mut zero_addr = valid_wx_seal_input_rx_clean();
    zero_addr.page_addr = 0;
    vectors.push(("zero page_addr", zero_addr, 9));
    let mut unaligned_addr = valid_wx_seal_input_rx_clean();
    unaligned_addr.page_addr = 0x0040_0001;
    vectors.push(("unaligned page_addr", unaligned_addr, 9));

    // Error 10: invalid region_len (0, unaligned, > 16 MiB, page_addr + region_len overflow).
    let mut zero_len = valid_wx_seal_input_rx_clean();
    zero_len.region_len = 0;
    vectors.push(("zero region_len", zero_len, 10));
    let mut unaligned_len = valid_wx_seal_input_rx_clean();
    unaligned_len.region_len = 4097;
    vectors.push(("unaligned region_len", unaligned_len, 10));
    let mut over_16m = valid_wx_seal_input_rx_clean();
    over_16m.region_len = STAGE1_WX_MAX_REGION_BYTES + 4096;
    vectors.push(("region_len > 16 MiB", over_16m, 10));
    let mut addr_ovf = valid_wx_seal_input_rx_clean();
    addr_ovf.page_addr = u64::MAX - 4095;
    addr_ovf.region_len = 8192;
    vectors.push(("page_addr + region_len u64 overflow", addr_ovf, 10));

    // Error 11: invalid symbol bounds (sym_len == 0, sym_off + sym_len overflow, > region_len).
    let mut zero_sym = valid_wx_seal_input_rx_clean();
    zero_sym.sym_len = 0;
    vectors.push(("zero sym_len", zero_sym, 11));
    let mut oob_sym = valid_wx_seal_input_rx_clean();
    oob_sym.sym_off = 8000;
    oob_sym.sym_len = 512;
    vectors.push(("sym_off + sym_len > region_len", oob_sym, 11));
    let mut ovf_sym = valid_wx_seal_input_rx_clean();
    ovf_sym.sym_off = u64::MAX - 15;
    ovf_sym.sym_len = 32;
    vectors.push(("sym_off + sym_len u64 overflow", ovf_sym, 11));

    // Error 12: RxClean digest failure (zero digest or 1-bit flip in each u64 word).
    let mut zero_dig = valid_wx_seal_input_rx_clean();
    zero_dig.expected_rx_digest = [0u8; 32];
    zero_dig.actual_rx_digest = [0u8; 32];
    vectors.push(("zero RxClean expected_rx_digest", zero_dig, 12));
    for byte_idx in [0usize, 8, 16, 31] {
        let mut mismatch = valid_wx_seal_input_rx_clean();
        mismatch.actual_rx_digest[byte_idx] ^= 0x01;
        vectors.push(("RxClean digest 1-bit mismatch", mismatch, 12));
    }

    for (label, input, expected_status) in &vectors {
        let expected = reference_wx_seal_gate(input);
        assert_eq!(
            expected.status, *expected_status,
            "reference WxSealGate sanity: {label}"
        );
        let actual = registry
            .dispatch_stage1_wx_seal_gate(port, input)
            .unwrap_or_else(|e| {
                panic!("live sealed RX dispatch_stage1_wx_seal_gate ({label}): {e}")
            });
        assert_eq!(
            actual, expected,
            "WxSealGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw StoreWorld ABI controls: in_len out of bounds (127, 513, -1 -> 1) and max valid 512 (-> 0).
    let raw_frame = encode_stage1_wx_seal(&valid_wx_seal_input_rx_clean());
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("short in_len=127", 127, 1, 0, 0, 0),
        ("oversized in_len=513", 513, 1, 0, 0, 0),
        ("negative in_len=-1", -1, 1, 0, 0, 0),
        ("max valid in_len=512", 512, 0, 2, 2, 576),
    ];
    for &(label, in_len, exp_rc, exp_next, exp_pages, exp_end) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..128].copy_from_slice(&raw_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::WxSealGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw WxSealGate call ({label}): {e}"));
        assert_eq!(rc, exp_rc, "raw WxSealGate status mismatch ({label})");
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B next_state")),
            exp_next,
            "raw WxSealGate next_state mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B pages")),
            exp_pages,
            "raw WxSealGate region_pages mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B sym_end")),
            exp_end,
            "raw WxSealGate sym_end mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_manifest_pin_input(
    isa: u64,
    entry_count: u64,
    strict_order: u64,
) -> Stage1ManifestPinInput {
    let mut prev = [0x10u8; 32];
    let mut cur = [0x10u8; 32];
    prev[31] = 0x10;
    cur[31] = 0x11;
    Stage1ManifestPinInput {
        schema_version: STAGE1_MANIFEST_PIN_SCHEMA_V2,
        host_isa_id: isa,
        pkg_isa_id: isa,
        entry_count,
        require_strict_order: strict_order,
        prev_key_hash: prev,
        cur_key_hash: cur,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        artifact_blake3: [0x44u8; 32],
    }
}

fn reference_manifest_pin_gate(input: &Stage1ManifestPinInput) -> Stage1ManifestPinSummary {
    let err = |status: i64| Stage1ManifestPinSummary {
        status,
        entry_count: 0,
        host_isa_id: 0,
        verified_flag: 0,
    };
    if input.schema_version != STAGE1_MANIFEST_PIN_SCHEMA_V2 {
        return err(2);
    }
    if !(1..=3).contains(&input.host_isa_id) {
        return err(3);
    }
    if input.pkg_isa_id != input.host_isa_id {
        return err(4);
    }
    if !(1..=STAGE1_MANIFEST_MAX_ENTRIES).contains(&input.entry_count) {
        return err(5);
    }
    if input.spec_id == [0u8; 32] {
        return err(6);
    }
    if input.contract_id == [0u8; 32] {
        return err(7);
    }
    if input.abi_id == [0u8; 32] {
        return err(8);
    }
    if input.artifact_blake3 == [0u8; 32] {
        return err(9);
    }
    if input.require_strict_order > 1
        || (input.require_strict_order == 1 && !(input.prev_key_hash < input.cur_key_hash))
    {
        return err(10);
    }
    Stage1ManifestPinSummary {
        status: 0,
        entry_count: input.entry_count,
        host_isa_id: input.host_isa_id,
        verified_flag: 1,
    }
}

fn verify_all_manifest_pin_gate_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) -> usize {
    let mut vectors: Vec<(&'static str, Stage1ManifestPinInput, i64)> = Vec::new();

    // Positive: all 3 ISAs, entry bounds 1 & 64, require_strict_order=0 and =1, endianness trap.
    vectors.push((
        "valid x86_64 count=1 strict=0",
        valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 1, 0),
        0,
    ));
    vectors.push((
        "valid x86_64 count=8 strict=1 byte31 asc",
        valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 8, 1),
        0,
    ));
    vectors.push((
        "valid aarch64 count=64 strict=1",
        valid_manifest_pin_input(STAGE1_MANIFEST_ISA_AARCH64, STAGE1_MANIFEST_MAX_ENTRIES, 1),
        0,
    ));
    vectors.push((
        "valid riscv64 count=12 strict=1",
        valid_manifest_pin_input(STAGE1_MANIFEST_ISA_RISCV64, 12, 1),
        0,
    ));

    // Endianness trap: prev=[0x01, 0xFF, 0..] < cur=[0x02, 0x00, 0..] lexicographically!
    let mut endian_asc = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    endian_asc.prev_key_hash = [0u8; 32];
    endian_asc.prev_key_hash[0] = 0x01;
    endian_asc.prev_key_hash[1] = 0xFF;
    endian_asc.cur_key_hash = [0u8; 32];
    endian_asc.cur_key_hash[0] = 0x02;
    endian_asc.cur_key_hash[1] = 0x00;
    vectors.push(("valid endianness trap [01,FF] < [02,00]", endian_asc, 0));

    // High-bit unsigned byte trap: prev[0]=0x7F < cur[0]=0x80!
    let mut msb_asc = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    msb_asc.prev_key_hash = [0x7Fu8; 32];
    msb_asc.cur_key_hash = [0x80u8; 32];
    vectors.push(("valid unsigned byte 0x7F < 0x80", msb_asc, 0));

    // Strict order disabled allows equal keys (first entry in manifest).
    let mut first_entry_eq = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 1, 0);
    first_entry_eq.prev_key_hash = [0xAAu8; 32];
    first_entry_eq.cur_key_hash = [0xAAu8; 32];
    vectors.push((
        "valid first entry require_strict_order=0 equal keys",
        first_entry_eq,
        0,
    ));

    // Error 2: bad schema_version (0, 1, 3).
    for bad_ver in [0u64, 1, 3, u64::MAX] {
        let mut v = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
        v.schema_version = bad_ver;
        vectors.push(("bad schema_version", v, 2));
    }

    // Error 3: invalid host_isa_id (0, 4, u64::MAX).
    for bad_isa in [0u64, 4, u64::MAX] {
        let mut v = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
        v.host_isa_id = bad_isa;
        v.pkg_isa_id = bad_isa;
        vectors.push(("invalid host_isa_id", v, 3));
    }

    // Error 4: host_isa_id != pkg_isa_id (cross-ISA mismatch).
    let mut cross_isa = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    cross_isa.pkg_isa_id = STAGE1_MANIFEST_ISA_AARCH64;
    vectors.push(("cross-ISA x86_64 vs aarch64", cross_isa, 4));

    // Error 5: invalid entry_count (0, 65, u64::MAX).
    for bad_cnt in [0u64, 65, u64::MAX] {
        let mut v = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
        v.entry_count = bad_cnt;
        vectors.push(("invalid entry_count", v, 5));
    }

    // Error 6..=9: zero 4-layer identity digests.
    let mut zero_spec = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    zero_spec.spec_id = [0u8; 32];
    vectors.push(("zero spec_id", zero_spec, 6));

    let mut zero_contract = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    zero_contract.contract_id = [0u8; 32];
    vectors.push(("zero contract_id", zero_contract, 7));

    let mut zero_abi = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    zero_abi.abi_id = [0u8; 32];
    vectors.push(("zero abi_id", zero_abi, 8));

    let mut zero_art = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    zero_art.artifact_blake3 = [0u8; 32];
    vectors.push(("zero artifact_blake3", zero_art, 9));

    // Error 10: duplicate key, descending key, endianness descending trap, or require_strict_order > 1.
    let mut dup_key = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    dup_key.cur_key_hash = dup_key.prev_key_hash;
    vectors.push(("duplicate key under strict order", dup_key, 10));

    let mut desc_byte31 = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    desc_byte31.prev_key_hash[31] = 0x12;
    desc_byte31.cur_key_hash[31] = 0x11;
    vectors.push(("descending byte31 under strict order", desc_byte31, 10));

    let mut endian_desc = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1);
    endian_desc.prev_key_hash = [0u8; 32];
    endian_desc.prev_key_hash[0] = 0x02;
    endian_desc.prev_key_hash[1] = 0x00;
    endian_desc.cur_key_hash = [0u8; 32];
    endian_desc.cur_key_hash[0] = 0x01;
    endian_desc.cur_key_hash[1] = 0xFF;
    vectors.push((
        "descending endianness trap [02,00] > [01,FF]",
        endian_desc,
        10,
    ));

    let mut bad_order_flag = valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 2);
    bad_order_flag.require_strict_order = 2;
    vectors.push(("invalid require_strict_order=2", bad_order_flag, 10));

    for (label, input, expected_status) in &vectors {
        let expected = reference_manifest_pin_gate(input);
        assert_eq!(
            expected.status, *expected_status,
            "reference ManifestPinGate sanity: {label}"
        );
        let actual = registry
            .dispatch_stage1_manifest_pin_gate(port, input)
            .unwrap_or_else(|e| {
                panic!("live sealed RX dispatch_stage1_manifest_pin_gate ({label}): {e}")
            });
        assert_eq!(
            actual, expected,
            "ManifestPinGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw StoreWorld ABI controls: in_len out of bounds (255, 513, -1 -> 1) and max valid 512 (-> 0).
    let raw_frame =
        encode_stage1_manifest_pin(&valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 8, 1));
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("short in_len=255", 255, 1, 0, 0, 0),
        ("oversized in_len=513", 513, 1, 0, 0, 0),
        ("negative in_len=-1", -1, 1, 0, 0, 0),
        ("max valid in_len=512", 512, 0, 8, 1, 1),
    ];
    for &(label, in_len, exp_rc, exp_cnt, exp_isa, exp_valid) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..256].copy_from_slice(&raw_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::ManifestPinGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw ManifestPinGate call ({label}): {e}"));
        assert_eq!(rc, exp_rc, "raw ManifestPinGate status mismatch ({label})");
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B entries")),
            exp_cnt,
            "raw ManifestPinGate entry_count mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B isa")),
            exp_isa,
            "raw ManifestPinGate host_isa_id mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B valid")),
            exp_valid,
            "raw ManifestPinGate verified_flag mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_linked_subsumption_input() -> Stage1LinkedSubsumptionInput {
    Stage1LinkedSubsumptionInput {
        old_gen: 1,
        new_gen: 2,
        old_stack_bytes: 256,
        new_stack_bytes: 192,
        call_depth: 3,
        max_call_depth: 8,
        old_ct_tier: 1,
        new_ct_tier: 2,
        isa_req_mask: 0x0000_0005,
        isa_host_mask: 0x0000_000F,
        callee_window_off: 64,
        callee_window_len: 512,
        region_len: 4096,
        old_spec_id: [0xA5u8; 32],
        new_spec_id: [0xA5u8; 32],
    }
}

fn reference_linked_subsumption_gate(
    input: &Stage1LinkedSubsumptionInput,
) -> Stage1LinkedSubsumptionSummary {
    let err = |status: i64| Stage1LinkedSubsumptionSummary {
        status,
        new_gen: 0,
        new_stack_bytes: 0,
        call_depth: 0,
    };
    if input.new_gen <= input.old_gen {
        return err(2);
    }
    if input.new_stack_bytes > input.old_stack_bytes {
        return err(3);
    }
    if input.max_call_depth > STAGE1_LINKED_SUBSUMPTION_MAX_CALL_DEPTH {
        return err(4);
    }
    if input.call_depth > input.max_call_depth {
        return err(5);
    }
    if input.new_ct_tier < input.old_ct_tier {
        return err(6);
    }
    if input.old_spec_id == [0u8; 32] {
        return err(7);
    }
    if input.old_spec_id != input.new_spec_id {
        return err(8);
    }
    if (input.isa_req_mask & !input.isa_host_mask) != 0 {
        return err(9);
    }
    let Some(win_end) = input
        .callee_window_off
        .checked_add(u64::from(input.callee_window_len))
    else {
        return err(10);
    };
    if input.callee_window_len == 0 || win_end > u64::from(input.region_len) {
        return err(10);
    }
    Stage1LinkedSubsumptionSummary {
        status: 0,
        new_gen: input.new_gen,
        new_stack_bytes: u64::from(input.new_stack_bytes),
        call_depth: u64::from(input.call_depth),
    }
}

fn verify_all_linked_subsumption_gate_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) -> usize {
    let mut vectors: Vec<(&'static str, Stage1LinkedSubsumptionInput, i64)> = Vec::new();

    // Positive: standard subsumption, tight bounds, leaf depth 0, max depth 16, u64::MAX gen.
    vectors.push((
        "valid standard upgrade",
        valid_linked_subsumption_input(),
        0,
    ));

    let mut equal_bounds = valid_linked_subsumption_input();
    equal_bounds.old_stack_bytes = 128;
    equal_bounds.new_stack_bytes = 128;
    equal_bounds.old_ct_tier = 2;
    equal_bounds.new_ct_tier = 2;
    equal_bounds.isa_req_mask = 0xFFFF_FFFF;
    equal_bounds.isa_host_mask = 0xFFFF_FFFF;
    equal_bounds.callee_window_off = 3584;
    equal_bounds.callee_window_len = 512;
    equal_bounds.region_len = 4096;
    vectors.push(("valid exact tight bounds", equal_bounds, 0));

    let mut leaf_zero = valid_linked_subsumption_input();
    leaf_zero.call_depth = 0;
    leaf_zero.max_call_depth = 0;
    leaf_zero.old_stack_bytes = 0;
    leaf_zero.new_stack_bytes = 0;
    leaf_zero.isa_req_mask = 0;
    leaf_zero.isa_host_mask = 0;
    vectors.push(("valid leaf depth 0 and zero stack", leaf_zero, 0));

    let mut max_depth_16 = valid_linked_subsumption_input();
    max_depth_16.call_depth = STAGE1_LINKED_SUBSUMPTION_MAX_CALL_DEPTH;
    max_depth_16.max_call_depth = STAGE1_LINKED_SUBSUMPTION_MAX_CALL_DEPTH;
    max_depth_16.old_gen = u64::MAX - 1;
    max_depth_16.new_gen = u64::MAX;
    vectors.push(("valid max depth 16 and u64::MAX gen", max_depth_16, 0));

    // Error 2: generation monotonicity violated (new_gen <= old_gen).
    let mut same_gen = valid_linked_subsumption_input();
    same_gen.old_gen = 7;
    same_gen.new_gen = 7;
    vectors.push(("new_gen == old_gen", same_gen, 2));

    let mut rollback_gen = valid_linked_subsumption_input();
    rollback_gen.old_gen = 10;
    rollback_gen.new_gen = 9;
    vectors.push(("new_gen < old_gen rollback", rollback_gen, 2));

    let mut wrap_gen = valid_linked_subsumption_input();
    wrap_gen.old_gen = u64::MAX;
    wrap_gen.new_gen = 0;
    vectors.push(("u64::MAX -> 0 gen wrap", wrap_gen, 2));

    // Error 3: stack subsumption violated (new_stack_bytes > old_stack_bytes).
    let mut stack_reg = valid_linked_subsumption_input();
    stack_reg.old_stack_bytes = 256;
    stack_reg.new_stack_bytes = 257;
    vectors.push(("new_stack_bytes > old_stack_bytes", stack_reg, 3));

    // Error 4: max_call_depth > 16.
    let mut max_depth_oob = valid_linked_subsumption_input();
    max_depth_oob.max_call_depth = STAGE1_LINKED_SUBSUMPTION_MAX_CALL_DEPTH + 1;
    vectors.push(("max_call_depth=17 > 16", max_depth_oob, 4));

    // Error 5: call_depth > max_call_depth.
    let mut depth_oob = valid_linked_subsumption_input();
    depth_oob.call_depth = 9;
    depth_oob.max_call_depth = 8;
    vectors.push(("call_depth > max_call_depth", depth_oob, 5));

    // Error 6: constant-time tier regression (new_ct_tier < old_ct_tier).
    let mut ct_reg = valid_linked_subsumption_input();
    ct_reg.old_ct_tier = 2;
    ct_reg.new_ct_tier = 1;
    vectors.push(("ct_tier regression 2 -> 1", ct_reg, 6));

    // Error 7: zero old_spec_id ([0u8; 32]).
    let mut zero_spec = valid_linked_subsumption_input();
    zero_spec.old_spec_id = [0u8; 32];
    zero_spec.new_spec_id = [0u8; 32];
    vectors.push(("zero old_spec_id", zero_spec, 7));

    // Error 8: 1-bit flip in new_spec_id across each u64 word.
    for byte_idx in [0usize, 8, 16, 31] {
        let mut mismatch = valid_linked_subsumption_input();
        mismatch.new_spec_id[byte_idx] ^= 0x01;
        vectors.push(("new_spec_id 1-bit mismatch", mismatch, 8));
    }

    // Error 9: unsupported host ISA bit ((isa_req_mask & !isa_host_mask) != 0).
    let mut bad_isa_bit = valid_linked_subsumption_input();
    bad_isa_bit.isa_req_mask = 0x0000_0015;
    bad_isa_bit.isa_host_mask = 0x0000_000F;
    vectors.push(("missing host ISA bit 4", bad_isa_bit, 9));

    let mut bad_isa_hi = valid_linked_subsumption_input();
    bad_isa_hi.isa_req_mask = 0x8000_0000;
    bad_isa_hi.isa_host_mask = 0x7FFF_FFFF;
    vectors.push(("missing host ISA high bit 31", bad_isa_hi, 9));

    // Error 10: callee_window_len == 0, > region_len, or u64 overflow.
    let mut zero_win = valid_linked_subsumption_input();
    zero_win.callee_window_len = 0;
    vectors.push(("zero callee_window_len", zero_win, 10));

    let mut oob_win = valid_linked_subsumption_input();
    oob_win.callee_window_off = 3840;
    oob_win.callee_window_len = 512;
    oob_win.region_len = 4096;
    vectors.push(("callee_window_off + len > region_len", oob_win, 10));

    let mut ovf_win = valid_linked_subsumption_input();
    ovf_win.callee_window_off = u64::MAX - 7;
    ovf_win.callee_window_len = 16;
    ovf_win.region_len = 4096;
    vectors.push(("callee_window_off + len u64 wraparound", ovf_win, 10));

    for (label, input, expected_status) in &vectors {
        let expected = reference_linked_subsumption_gate(input);
        assert_eq!(
            expected.status, *expected_status,
            "reference LinkedSubsumptionGate sanity: {label}"
        );
        let actual = registry
            .dispatch_stage1_linked_subsumption_gate(port, input)
            .unwrap_or_else(|e| {
                panic!("live sealed RX dispatch_stage1_linked_subsumption_gate ({label}): {e}")
            });
        assert_eq!(
            actual, expected,
            "LinkedSubsumptionGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw StoreWorld ABI controls: in_len out of bounds (127, 513, -1 -> 1) and max valid 512 (-> 0).
    let raw_frame = encode_stage1_linked_subsumption(&valid_linked_subsumption_input());
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("short in_len=127", 127, 1, 0, 0, 0),
        ("oversized in_len=513", 513, 1, 0, 0, 0),
        ("negative in_len=-1", -1, 1, 0, 0, 0),
        ("max valid in_len=512", 512, 0, 2, 192, 3),
    ];
    for &(label, in_len, exp_rc, exp_gen, exp_stack, exp_depth) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..128].copy_from_slice(&raw_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::LinkedSubsumptionGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw LinkedSubsumptionGate call ({label}): {e}"));
        assert_eq!(
            rc, exp_rc,
            "raw LinkedSubsumptionGate status mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B new_gen")),
            exp_gen,
            "raw LinkedSubsumptionGate new_gen mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B new_stack")),
            exp_stack,
            "raw LinkedSubsumptionGate new_stack_bytes mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B call_depth")),
            exp_depth,
            "raw LinkedSubsumptionGate call_depth mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_option_b_custody_input(
    nanoda_decls: u64,
    con_ron_decls: u64,
    con_ron_jobs: u64,
) -> Stage1OptionBCustodyInput {
    Stage1OptionBCustodyInput {
        nanoda_stack_bytes: STAGE1_OPTION_B_NANODA_STACK_BYTES,
        nanoda_decls,
        con_ron_decls,
        con_ron_jobs,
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

fn reference_option_b_custody_gate(
    input: &Stage1OptionBCustodyInput,
) -> Stage1OptionBCustodySummary {
    let err = |status: i64| Stage1OptionBCustodySummary {
        status,
        nanoda_decls: 0,
        con_ron_decls: 0,
        con_ron_jobs: 0,
    };
    if input.nanoda_stack_bytes != STAGE1_OPTION_B_NANODA_STACK_BYTES {
        return err(2);
    }
    if input.nanoda_decls == 0 {
        return err(3);
    }
    if input.con_ron_decls == 0 {
        return err(4);
    }
    if !(1..=STAGE1_OPTION_B_MAX_CON_RON_JOBS).contains(&input.con_ron_jobs) {
        return err(5);
    }
    if input.paranoid_passed != 1 {
        return err(6);
    }
    if input.statement_authority_tag != STAGE1_OPTION_B_STMT_AUTHORITY_CONSUMER_OWNED {
        return err(7);
    }
    if input.verification_depth_tag != STAGE1_OPTION_B_DEPTH_SPEC_VERIFIED {
        return err(8);
    }
    if input.unpermitted_axiom_count != 0 {
        return err(9);
    }
    if input.spec_id == [0u8; 32] || input.contract_id == [0u8; 32] {
        return err(10);
    }
    if input.abi_id == [0u8; 32] || input.ssa_blake3 == [0u8; 32] {
        return err(11);
    }
    if input.artifact_blake3 == [0u8; 32] || input.export_blake3 == [0u8; 32] {
        return err(12);
    }
    Stage1OptionBCustodySummary {
        status: 0,
        nanoda_decls: input.nanoda_decls,
        con_ron_decls: input.con_ron_decls,
        con_ron_jobs: input.con_ron_jobs,
    }
}

fn verify_all_option_b_custody_gate_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) -> usize {
    let mut vectors: Vec<(&'static str, Stage1OptionBCustodyInput, i64)> = Vec::new();

    // Positive: con_ron_jobs in [1, 8], large decl counts, single high-byte non-zero digests.
    vectors.push((
        "valid triple-kernel jobs=1",
        valid_option_b_custody_input(42_000, 42_000, 1),
        0,
    ));
    vectors.push((
        "valid triple-kernel jobs=4",
        valid_option_b_custody_input(128_500, 128_500, 4),
        0,
    ));
    vectors.push((
        "valid triple-kernel jobs=8 max",
        valid_option_b_custody_input(512_000, 512_000, STAGE1_OPTION_B_MAX_CON_RON_JOBS),
        0,
    ));

    let mut min_tail_bit = valid_option_b_custody_input(1, 1, 1);
    let mut tail_only = [0u8; 32];
    tail_only[31] = 0x80;
    min_tail_bit.spec_id = tail_only;
    min_tail_bit.contract_id = tail_only;
    min_tail_bit.abi_id = tail_only;
    min_tail_bit.ssa_blake3 = tail_only;
    min_tail_bit.artifact_blake3 = tail_only;
    min_tail_bit.export_blake3 = tail_only;
    vectors.push(("valid single high-bit non-zero digests", min_tail_bit, 0));

    // Error 2: nanoda_stack_bytes != 8_388_608.
    for bad_stack in [0u64, 8_388_607, 8_388_609, 16_777_216] {
        let mut v = valid_option_b_custody_input(1000, 1000, 1);
        v.nanoda_stack_bytes = bad_stack;
        vectors.push(("invalid nanoda_stack_bytes", v, 2));
    }

    // Error 3: nanoda_decls == 0.
    vectors.push((
        "zero nanoda_decls",
        valid_option_b_custody_input(0, 1000, 1),
        3,
    ));

    // Error 4: con_ron_decls == 0.
    vectors.push((
        "zero con_ron_decls",
        valid_option_b_custody_input(1000, 0, 1),
        4,
    ));

    // Error 5: con_ron_jobs outside 1..=8.
    for bad_jobs in [0u64, 9, u64::MAX] {
        vectors.push((
            "invalid con_ron_jobs",
            valid_option_b_custody_input(1000, 1000, bad_jobs),
            5,
        ));
    }

    // Error 6: paranoid_passed != 1.
    for bad_p in [0u64, 2, u64::MAX] {
        let mut v = valid_option_b_custody_input(1000, 1000, 1);
        v.paranoid_passed = bad_p;
        vectors.push(("paranoid_passed != 1", v, 6));
    }

    // Error 7: statement_authority_tag != 1 (rejects LegacyCallerSupplied = 0 & unknown).
    for bad_auth in [
        STAGE1_OPTION_B_STMT_AUTHORITY_LEGACY_CALLER_SUPPLIED,
        2,
        u64::MAX,
    ] {
        let mut v = valid_option_b_custody_input(1000, 1000, 1);
        v.statement_authority_tag = bad_auth;
        vectors.push(("non-ConsumerOwned statement_authority_tag", v, 7));
    }

    // Error 8: verification_depth_tag != 2 (strict SpecVerified ONLY).
    for bad_depth in [0u64, 1, 3, u64::MAX] {
        let mut v = valid_option_b_custody_input(1000, 1000, 1);
        v.verification_depth_tag = bad_depth;
        vectors.push(("non-SpecVerified verification_depth_tag", v, 8));
    }

    // Error 9: unpermitted_axiom_count != 0.
    for bad_ax in [1u64, 3, u64::MAX] {
        let mut v = valid_option_b_custody_input(1000, 1000, 1);
        v.unpermitted_axiom_count = bad_ax;
        vectors.push(("unpermitted_axiom_count != 0", v, 9));
    }

    // Error 10: zero spec_id or zero contract_id.
    let mut zero_spec = valid_option_b_custody_input(1000, 1000, 1);
    zero_spec.spec_id = [0u8; 32];
    vectors.push(("zero spec_id", zero_spec, 10));

    let mut zero_contract = valid_option_b_custody_input(1000, 1000, 1);
    zero_contract.contract_id = [0u8; 32];
    vectors.push(("zero contract_id", zero_contract, 10));

    // Error 11: zero abi_id or zero ssa_blake3.
    let mut zero_abi = valid_option_b_custody_input(1000, 1000, 1);
    zero_abi.abi_id = [0u8; 32];
    vectors.push(("zero abi_id", zero_abi, 11));

    let mut zero_ssa = valid_option_b_custody_input(1000, 1000, 1);
    zero_ssa.ssa_blake3 = [0u8; 32];
    vectors.push(("zero ssa_blake3", zero_ssa, 11));

    // Error 12: zero artifact_blake3 or zero export_blake3.
    let mut zero_art = valid_option_b_custody_input(1000, 1000, 1);
    zero_art.artifact_blake3 = [0u8; 32];
    vectors.push(("zero artifact_blake3", zero_art, 12));

    let mut zero_exp = valid_option_b_custody_input(1000, 1000, 1);
    zero_exp.export_blake3 = [0u8; 32];
    vectors.push(("zero export_blake3", zero_exp, 12));

    for (label, input, expected_status) in &vectors {
        let expected = reference_option_b_custody_gate(input);
        assert_eq!(
            expected.status, *expected_status,
            "reference OptionBCustodyGate sanity: {label}"
        );
        let actual = registry
            .dispatch_stage1_option_b_custody_gate(port, input)
            .unwrap_or_else(|e| {
                panic!("live sealed RX dispatch_stage1_option_b_custody_gate ({label}): {e}")
            });
        assert_eq!(
            actual, expected,
            "OptionBCustodyGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw StoreWorld ABI controls: in_len out of bounds (255, 513, -1 -> 1) and max valid 512 (-> 0).
    let raw_frame =
        encode_stage1_option_b_custody(&valid_option_b_custody_input(99_000, 99_001, 4));
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("short in_len=255", 255, 1, 0, 0, 0),
        ("oversized in_len=513", 513, 1, 0, 0, 0),
        ("negative in_len=-1", -1, 1, 0, 0, 0),
        ("max valid in_len=512", 512, 0, 99_000, 99_001, 4),
    ];
    for &(label, in_len, exp_rc, exp_nanoda, exp_con_ron, exp_jobs) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..256].copy_from_slice(&raw_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::OptionBCustodyGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw OptionBCustodyGate call ({label}): {e}"));
        assert_eq!(
            rc, exp_rc,
            "raw OptionBCustodyGate status mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B nanoda_decls")),
            exp_nanoda,
            "raw OptionBCustodyGate nanoda_decls mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B con_ron_decls")),
            exp_con_ron,
            "raw OptionBCustodyGate con_ron_decls mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B con_ron_jobs")),
            exp_jobs,
            "raw OptionBCustodyGate con_ron_jobs mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_resource_bound_input() -> Stage1ResourceBoundInput {
    Stage1ResourceBoundInput {
        caller_steps: 2_048,
        callee_steps: 512,
        max_step_budget: 65_536,
        old_step_bound: 4_096,
        caller_stack_bytes: 256,
        callee_stack_bytes: 128,
        max_stack_bytes: 4_096,
        old_stack_bound: 512,
        heap_alloc_bytes: 0,
        heap_alloc_ops: 0,
        caller_call_depth: 2,
        callee_call_depth: 1,
        max_call_depth: 8,
        old_call_depth_bound: 4,
        code_bytes: 1_095,
        max_code_bytes: 65_536,
        contract_id: [0x5Au8; 32],
    }
}

fn reference_resource_bound_gate(input: &Stage1ResourceBoundInput) -> Stage1ResourceBoundSummary {
    let err = |status: i64| Stage1ResourceBoundSummary {
        status,
        composed_steps: 0,
        composed_stack_bytes: 0,
        composed_call_depth: 0,
    };
    if input.heap_alloc_bytes != 0 || input.heap_alloc_ops != 0 {
        return err(2);
    }
    if input.caller_steps == 0
        || input.max_step_budget == 0
        || input.max_step_budget > STAGE1_RESOURCE_MAX_STEP_BUDGET
    {
        return err(3);
    }
    let Some(composed_steps) = input.caller_steps.checked_add(input.callee_steps) else {
        return err(4);
    };
    if composed_steps > input.max_step_budget {
        return err(4);
    }
    if input.old_step_bound == 0 || composed_steps > input.old_step_bound {
        return err(5);
    }
    if ((input.caller_stack_bytes | input.callee_stack_bytes | input.max_stack_bytes) & 15) != 0
        || input.max_stack_bytes > STAGE1_RESOURCE_MAX_STACK_BYTES
    {
        return err(6);
    }
    let composed_stack = u64::from(input.caller_stack_bytes) + u64::from(input.callee_stack_bytes);
    if composed_stack > u64::from(input.max_stack_bytes) {
        return err(7);
    }
    if composed_stack > u64::from(input.old_stack_bound) {
        return err(8);
    }
    if input.max_call_depth > STAGE1_RESOURCE_MAX_CALL_DEPTH {
        return err(9);
    }
    let composed_depth = u64::from(input.caller_call_depth) + u64::from(input.callee_call_depth);
    if composed_depth > u64::from(input.max_call_depth)
        || composed_depth > u64::from(input.old_call_depth_bound)
    {
        return err(10);
    }
    if input.code_bytes == 0
        || input.max_code_bytes == 0
        || input.max_code_bytes > STAGE1_RESOURCE_MAX_CODE_BYTES
        || input.code_bytes > input.max_code_bytes
    {
        return err(11);
    }
    if input.contract_id == [0u8; 32] {
        return err(12);
    }
    Stage1ResourceBoundSummary {
        status: 0,
        composed_steps,
        composed_stack_bytes: composed_stack,
        composed_call_depth: composed_depth,
    }
}

fn verify_all_resource_bound_gate_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) -> usize {
    let mut vectors: Vec<(&'static str, Stage1ResourceBoundInput, i64)> = Vec::new();

    // Positive: standard linked composition, leaf zero-stack/zero-depth, tight ceiling bounds.
    vectors.push((
        "valid standard composed resource bounds",
        valid_resource_bound_input(),
        0,
    ));

    let mut leaf_zero = valid_resource_bound_input();
    leaf_zero.caller_steps = 1;
    leaf_zero.callee_steps = 0;
    leaf_zero.max_step_budget = 1;
    leaf_zero.old_step_bound = 1;
    leaf_zero.caller_stack_bytes = 0;
    leaf_zero.callee_stack_bytes = 0;
    leaf_zero.max_stack_bytes = 0;
    leaf_zero.old_stack_bound = 0;
    leaf_zero.caller_call_depth = 0;
    leaf_zero.callee_call_depth = 0;
    leaf_zero.max_call_depth = 0;
    leaf_zero.old_call_depth_bound = 0;
    leaf_zero.code_bytes = 1;
    leaf_zero.max_code_bytes = 1;
    vectors.push(("valid minimal leaf zero-stack/zero-depth", leaf_zero, 0));

    let mut max_tight = valid_resource_bound_input();
    max_tight.caller_steps = STAGE1_RESOURCE_MAX_STEP_BUDGET - 4096;
    max_tight.callee_steps = 4096;
    max_tight.max_step_budget = STAGE1_RESOURCE_MAX_STEP_BUDGET;
    max_tight.old_step_bound = STAGE1_RESOURCE_MAX_STEP_BUDGET;
    max_tight.caller_stack_bytes = 32_768;
    max_tight.callee_stack_bytes = 32_768;
    max_tight.max_stack_bytes = STAGE1_RESOURCE_MAX_STACK_BYTES;
    max_tight.old_stack_bound = STAGE1_RESOURCE_MAX_STACK_BYTES;
    max_tight.caller_call_depth = 10;
    max_tight.callee_call_depth = 6;
    max_tight.max_call_depth = STAGE1_RESOURCE_MAX_CALL_DEPTH;
    max_tight.old_call_depth_bound = STAGE1_RESOURCE_MAX_CALL_DEPTH;
    max_tight.code_bytes = STAGE1_RESOURCE_MAX_CODE_BYTES;
    max_tight.max_code_bytes = STAGE1_RESOURCE_MAX_CODE_BYTES;
    let mut high_bit_contract = [0u8; 32];
    high_bit_contract[31] = 0x80;
    max_tight.contract_id = high_bit_contract;
    vectors.push(("valid exact hard ceiling bounds", max_tight, 0));

    // Error 2: zero-heap-allocation violated.
    let mut heap_bytes = valid_resource_bound_input();
    heap_bytes.heap_alloc_bytes = 1;
    vectors.push(("non-zero heap_alloc_bytes", heap_bytes, 2));

    let mut heap_ops = valid_resource_bound_input();
    heap_ops.heap_alloc_ops = 1;
    vectors.push(("non-zero heap_alloc_ops", heap_ops, 2));

    // Error 3: invalid step budget or zero caller_steps.
    let mut zero_caller = valid_resource_bound_input();
    zero_caller.caller_steps = 0;
    vectors.push(("zero caller_steps", zero_caller, 3));

    let mut zero_budget = valid_resource_bound_input();
    zero_budget.max_step_budget = 0;
    vectors.push(("zero max_step_budget", zero_budget, 3));

    let mut oob_budget = valid_resource_bound_input();
    oob_budget.max_step_budget = STAGE1_RESOURCE_MAX_STEP_BUDGET + 1;
    vectors.push(("max_step_budget exceeds 16M cap", oob_budget, 3));

    // Error 4: composed step overflow or > max_step_budget.
    let mut step_overflow = valid_resource_bound_input();
    step_overflow.caller_steps = u64::MAX - 7;
    step_overflow.callee_steps = 16;
    vectors.push(("caller_steps + callee_steps u64 wrap", step_overflow, 4));

    let mut step_gt_budget = valid_resource_bound_input();
    step_gt_budget.caller_steps = 60_000;
    step_gt_budget.callee_steps = 5_537;
    step_gt_budget.max_step_budget = 65_536;
    step_gt_budget.old_step_bound = 100_000;
    vectors.push(("composed steps > max_step_budget", step_gt_budget, 4));

    // Error 5: step-bound monotonicity violated.
    let mut zero_old_step = valid_resource_bound_input();
    zero_old_step.old_step_bound = 0;
    vectors.push(("zero old_step_bound", zero_old_step, 5));

    let mut step_regress = valid_resource_bound_input();
    step_regress.old_step_bound = 2_559; // composed = 2560
    vectors.push(("composed steps > old_step_bound", step_regress, 5));

    // Error 6: stack alignment or max_stack_bytes > 65_536.
    let mut unaligned_caller = valid_resource_bound_input();
    unaligned_caller.caller_stack_bytes = 264;
    vectors.push(("unaligned caller_stack_bytes", unaligned_caller, 6));

    let mut unaligned_callee = valid_resource_bound_input();
    unaligned_callee.callee_stack_bytes = 132;
    vectors.push(("unaligned callee_stack_bytes", unaligned_callee, 6));

    let mut unaligned_max = valid_resource_bound_input();
    unaligned_max.max_stack_bytes = 4_104;
    vectors.push(("unaligned max_stack_bytes", unaligned_max, 6));

    let mut stack_cap_oob = valid_resource_bound_input();
    stack_cap_oob.max_stack_bytes = STAGE1_RESOURCE_MAX_STACK_BYTES + 16;
    vectors.push(("max_stack_bytes > 64 KiB cap", stack_cap_oob, 6));

    // Error 7: composed static stack > max_stack_bytes.
    let mut stack_gt_max = valid_resource_bound_input();
    stack_gt_max.caller_stack_bytes = 2_048;
    stack_gt_max.callee_stack_bytes = 2_064;
    stack_gt_max.max_stack_bytes = 4_096;
    stack_gt_max.old_stack_bound = 8_192;
    vectors.push(("composed stack > max_stack_bytes", stack_gt_max, 7));

    // Error 8: static stack monotonicity violated.
    let mut stack_regress = valid_resource_bound_input();
    stack_regress.old_stack_bound = 368; // composed = 384
    vectors.push(("composed stack > old_stack_bound", stack_regress, 8));

    // Error 9: max_call_depth > 16.
    let mut max_depth_oob = valid_resource_bound_input();
    max_depth_oob.max_call_depth = STAGE1_RESOURCE_MAX_CALL_DEPTH + 1;
    vectors.push(("max_call_depth=17 > 16", max_depth_oob, 9));

    // Error 10: composed callee depth > max_call_depth or > old_call_depth_bound.
    let mut depth_gt_max = valid_resource_bound_input();
    depth_gt_max.caller_call_depth = 6;
    depth_gt_max.callee_call_depth = 3;
    depth_gt_max.max_call_depth = 8;
    depth_gt_max.old_call_depth_bound = 10;
    vectors.push(("composed depth > max_call_depth", depth_gt_max, 10));

    let mut depth_regress = valid_resource_bound_input();
    depth_regress.old_call_depth_bound = 2; // composed = 3
    vectors.push(("composed depth > old_call_depth_bound", depth_regress, 10));

    // Error 11: code-size bounds.
    let mut zero_code = valid_resource_bound_input();
    zero_code.code_bytes = 0;
    vectors.push(("zero code_bytes", zero_code, 11));

    let mut zero_max_code = valid_resource_bound_input();
    zero_max_code.max_code_bytes = 0;
    vectors.push(("zero max_code_bytes", zero_max_code, 11));

    let mut oob_max_code = valid_resource_bound_input();
    oob_max_code.max_code_bytes = STAGE1_RESOURCE_MAX_CODE_BYTES + 1;
    vectors.push(("max_code_bytes > 256 KiB cap", oob_max_code, 11));

    let mut code_gt_max = valid_resource_bound_input();
    code_gt_max.code_bytes = 65_537;
    code_gt_max.max_code_bytes = 65_536;
    vectors.push(("code_bytes > max_code_bytes", code_gt_max, 11));

    // Error 12: zero contract_id.
    let mut zero_contract = valid_resource_bound_input();
    zero_contract.contract_id = [0u8; 32];
    vectors.push(("zero contract_id", zero_contract, 12));

    for (label, input, expected_status) in &vectors {
        let expected = reference_resource_bound_gate(input);
        assert_eq!(
            expected.status, *expected_status,
            "reference ResourceBoundGate sanity: {label}"
        );
        let actual = registry
            .dispatch_stage1_resource_bound_gate(port, input)
            .unwrap_or_else(|e| {
                panic!("live sealed RX dispatch_stage1_resource_bound_gate ({label}): {e}")
            });
        assert_eq!(
            actual, expected,
            "ResourceBoundGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw StoreWorld ABI controls: in_len out of bounds (127, 513, -1 -> 1) and max valid 512 (-> 0).
    let raw_frame = encode_stage1_resource_bound(&valid_resource_bound_input());
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("short in_len=127", 127, 1, 0, 0, 0),
        ("oversized in_len=513", 513, 1, 0, 0, 0),
        ("negative in_len=-1", -1, 1, 0, 0, 0),
        ("max valid in_len=512", 512, 0, 2_560, 384, 3),
    ];
    for &(label, in_len, exp_rc, exp_steps, exp_stack, exp_depth) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..128].copy_from_slice(&raw_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::ResourceBoundGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw ResourceBoundGate call ({label}): {e}"));
        assert_eq!(
            rc, exp_rc,
            "raw ResourceBoundGate status mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B composed_steps")),
            exp_steps,
            "raw ResourceBoundGate composed_steps mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B composed_stack")),
            exp_stack,
            "raw ResourceBoundGate composed_stack mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B composed_depth")),
            exp_depth,
            "raw ResourceBoundGate composed_depth mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_sandbox_policy_input(has_staged_base: bool) -> Stage1SandboxPolicyInput {
    let isolation_flags = STAGE1_SANDBOX_ISO_REQUIRED_BASE_MASK
        | if has_staged_base {
            STAGE1_SANDBOX_ISO_HAS_STAGED_BASE
        } else {
            0
        };
    let ro_mount_mask = STAGE1_SANDBOX_MOUNT_NIX_STORE
        | STAGE1_SANDBOX_MOUNT_IN
        | if has_staged_base {
            STAGE1_SANDBOX_MOUNT_BASE
        } else {
            0
        };
    Stage1SandboxPolicyInput {
        isolation_flags,
        seccomp_bpf_bytes: 552,
        ro_mount_mask,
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
        lean_path_entry_count: if has_staged_base { 2 } else { 1 },
        forbidden_env_count: 0,
        base_closure_blake3: [0x11u8; 32],
        seccomp_bpf_blake3: [0x22u8; 32],
        sandbox_policy_blake3: [0x33u8; 32],
        stage_manifest_blake3: [0x44u8; 32],
    }
}

fn reference_sandbox_policy_gate(input: &Stage1SandboxPolicyInput) -> Stage1SandboxPolicySummary {
    let err = |status: i64| Stage1SandboxPolicySummary {
        status,
        cpu_seconds_cap: 0,
        wall_timeout_ms: 0,
        ro_mount_mask: 0,
    };
    let core_req = STAGE1_SANDBOX_ISO_NETWORK_DISABLED
        | STAGE1_SANDBOX_ISO_USERNS_DISABLED
        | STAGE1_SANDBOX_ISO_CAPS_DROPPED;
    if input.isolation_flags > STAGE1_SANDBOX_ISO_VALID_MASK
        || (input.isolation_flags & core_req) != core_req
    {
        return err(2);
    }
    if (input.isolation_flags & STAGE1_SANDBOX_ISO_ENV_CLEARED) == 0
        || input.forbidden_env_count != 0
    {
        return err(3);
    }
    if (input.isolation_flags & STAGE1_SANDBOX_ISO_SECCOMP_ACTIVE) == 0
        || input.seccomp_bpf_bytes == 0
        || input.seccomp_bpf_bytes > STAGE1_SANDBOX_MAX_SECCOMP_BPF_BYTES
        || (input.seccomp_bpf_bytes & 7) != 0
    {
        return err(4);
    }
    if (input.ro_mount_mask | input.rw_mount_mask) > STAGE1_SANDBOX_MOUNT_VALID_MASK {
        return err(5);
    }
    if (input.ro_mount_mask & input.rw_mount_mask) != 0 {
        return err(6);
    }
    if (input.rw_mount_mask & STAGE1_SANDBOX_MOUNT_PROTECTED_RO_MASK) != 0 {
        return err(7);
    }
    let has_staged_base = (input.isolation_flags & STAGE1_SANDBOX_ISO_HAS_STAGED_BASE) != 0;
    if (input.ro_mount_mask & STAGE1_SANDBOX_MOUNT_NIX_STORE) == 0
        || (input.rw_mount_mask & STAGE1_SANDBOX_MOUNT_TMP) == 0
        || (has_staged_base && (input.ro_mount_mask & STAGE1_SANDBOX_MOUNT_BASE) == 0)
    {
        return err(8);
    }
    if input.stage_dir_mode != STAGE1_SANDBOX_STAGE_DIR_MODE
        || input.stage_file_mode != STAGE1_SANDBOX_STAGE_FILE_MODE
    {
        return err(9);
    }
    let expected_lp = if has_staged_base { 2 } else { 1 };
    if (input.isolation_flags & STAGE1_SANDBOX_ISO_LEAN_PATH_ORDERED) == 0
        || input.lean_path_entry_count != expected_lp
    {
        return err(10);
    }
    if input.cpu_seconds_cap == 0
        || input.cpu_seconds_cap > STAGE1_SANDBOX_MAX_CPU_SECONDS
        || input.ram_bytes_cap == 0
        || input.ram_bytes_cap > STAGE1_SANDBOX_MAX_RAM_BYTES
        || input.nproc_cap == 0
        || input.nproc_cap > STAGE1_SANDBOX_MAX_NPROC
    {
        return err(11);
    }
    if input.work_tmpfs_bytes_cap == 0
        || input.work_tmpfs_bytes_cap > STAGE1_SANDBOX_MAX_TMPFS_BYTES
        || input.out_tmpfs_bytes_cap == 0
        || input.out_tmpfs_bytes_cap > STAGE1_SANDBOX_MAX_TMPFS_BYTES
        || input.wall_timeout_ms == 0
        || input.wall_timeout_ms > STAGE1_SANDBOX_MAX_WALL_TIMEOUT_MS
        || input.max_export_bytes == 0
        || input.max_export_bytes > STAGE1_SANDBOX_MAX_EXPORT_BYTES
    {
        return err(12);
    }
    if input.base_closure_blake3 == [0u8; 32] || input.seccomp_bpf_blake3 == [0u8; 32] {
        return err(13);
    }
    if input.sandbox_policy_blake3 == [0u8; 32] || input.stage_manifest_blake3 == [0u8; 32] {
        return err(14);
    }
    Stage1SandboxPolicySummary {
        status: 0,
        cpu_seconds_cap: input.cpu_seconds_cap,
        wall_timeout_ms: input.wall_timeout_ms,
        ro_mount_mask: u64::from(input.ro_mount_mask),
    }
}

fn verify_all_sandbox_policy_gate_vectors<P: Stage1SealedExec4ArgPort>(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &P,
) -> usize {
    let mut vectors: Vec<(&'static str, Stage1SandboxPolicyInput, i64)> = Vec::new();

    // Positive: stage-1 with staged base, stage-2 (/work RO, /out RW), no staged base, max caps.
    vectors.push((
        "valid stage-1 with staged base",
        valid_sandbox_policy_input(true),
        0,
    ));
    vectors.push((
        "valid without staged base",
        valid_sandbox_policy_input(false),
        0,
    ));

    let mut stage2 = valid_sandbox_policy_input(true);
    stage2.ro_mount_mask =
        STAGE1_SANDBOX_MOUNT_NIX_STORE | STAGE1_SANDBOX_MOUNT_BASE | STAGE1_SANDBOX_MOUNT_WORK;
    stage2.rw_mount_mask = STAGE1_SANDBOX_MOUNT_OUT | STAGE1_SANDBOX_MOUNT_TMP;
    vectors.push(("valid stage-2 export (/work RO, /out RW)", stage2, 0));

    let mut max_caps = valid_sandbox_policy_input(true);
    max_caps.seccomp_bpf_bytes = STAGE1_SANDBOX_MAX_SECCOMP_BPF_BYTES;
    max_caps.cpu_seconds_cap = STAGE1_SANDBOX_MAX_CPU_SECONDS;
    max_caps.ram_bytes_cap = STAGE1_SANDBOX_MAX_RAM_BYTES;
    max_caps.work_tmpfs_bytes_cap = STAGE1_SANDBOX_MAX_TMPFS_BYTES;
    max_caps.out_tmpfs_bytes_cap = STAGE1_SANDBOX_MAX_TMPFS_BYTES;
    max_caps.wall_timeout_ms = STAGE1_SANDBOX_MAX_WALL_TIMEOUT_MS;
    max_caps.max_export_bytes = STAGE1_SANDBOX_MAX_EXPORT_BYTES;
    max_caps.nproc_cap = STAGE1_SANDBOX_MAX_NPROC;
    let mut tail_only = [0u8; 32];
    tail_only[31] = 0x80;
    max_caps.base_closure_blake3 = tail_only;
    max_caps.seccomp_bpf_blake3 = tail_only;
    max_caps.sandbox_policy_blake3 = tail_only;
    max_caps.stage_manifest_blake3 = tail_only;
    vectors.push(("valid exact maximum quotas & high-bit digests", max_caps, 0));

    // Error 2: isolation flags violation.
    let mut net_on = valid_sandbox_policy_input(true);
    net_on.isolation_flags &= !STAGE1_SANDBOX_ISO_NETWORK_DISABLED;
    vectors.push(("network namespace not disabled", net_on, 2));

    let mut userns_on = valid_sandbox_policy_input(true);
    userns_on.isolation_flags &= !STAGE1_SANDBOX_ISO_USERNS_DISABLED;
    vectors.push(("userns not disabled", userns_on, 2));

    let mut caps_kept = valid_sandbox_policy_input(true);
    caps_kept.isolation_flags &= !STAGE1_SANDBOX_ISO_CAPS_DROPPED;
    vectors.push(("capabilities not dropped", caps_kept, 2));

    let mut unknown_iso = valid_sandbox_policy_input(true);
    unknown_iso.isolation_flags |= 0x80;
    vectors.push(("unknown isolation flag bit", unknown_iso, 2));

    // Error 3: clean env violation.
    let mut dirty_env = valid_sandbox_policy_input(true);
    dirty_env.isolation_flags &= !STAGE1_SANDBOX_ISO_ENV_CLEARED;
    vectors.push(("env_clear not active", dirty_env, 3));

    let mut forbid_env = valid_sandbox_policy_input(true);
    forbid_env.forbidden_env_count = 1;
    vectors.push(("forbidden env var present", forbid_env, 3));

    // Error 4: cBPF seccomp inactive or bad length.
    let mut no_seccomp = valid_sandbox_policy_input(true);
    no_seccomp.isolation_flags &= !STAGE1_SANDBOX_ISO_SECCOMP_ACTIVE;
    vectors.push(("seccomp inactive", no_seccomp, 4));

    let mut zero_bpf = valid_sandbox_policy_input(true);
    zero_bpf.seccomp_bpf_bytes = 0;
    vectors.push(("zero seccomp_bpf_bytes", zero_bpf, 4));

    let mut unaligned_bpf = valid_sandbox_policy_input(true);
    unaligned_bpf.seccomp_bpf_bytes = 556;
    vectors.push(("unaligned seccomp_bpf_bytes", unaligned_bpf, 4));

    let mut oversized_bpf = valid_sandbox_policy_input(true);
    oversized_bpf.seccomp_bpf_bytes = STAGE1_SANDBOX_MAX_SECCOMP_BPF_BYTES + 8;
    vectors.push(("oversized seccomp_bpf_bytes", oversized_bpf, 4));

    // Error 5: unknown bwrap mount bit outside 0x3F.
    let mut bad_mount_bit = valid_sandbox_policy_input(true);
    bad_mount_bit.ro_mount_mask |= 0x40;
    vectors.push(("unknown mount bit in ro_mount_mask", bad_mount_bit, 5));

    // Error 6: RO/RW mount overlap.
    let mut mount_overlap = valid_sandbox_policy_input(true);
    mount_overlap.ro_mount_mask |= STAGE1_SANDBOX_MOUNT_WORK;
    vectors.push(("RO/RW mount overlap on /work", mount_overlap, 6));

    // Error 7: protected RO mount marked writable.
    let mut prot_in_rw = valid_sandbox_policy_input(false);
    prot_in_rw.ro_mount_mask = STAGE1_SANDBOX_MOUNT_NIX_STORE;
    prot_in_rw.rw_mount_mask =
        STAGE1_SANDBOX_MOUNT_IN | STAGE1_SANDBOX_MOUNT_WORK | STAGE1_SANDBOX_MOUNT_TMP;
    vectors.push(("protected /in mount marked RW", prot_in_rw, 7));

    // Error 8: mandatory mount missing (/nix/store RO, /tmp RW, or /base RO when staged).
    let mut miss_nix = valid_sandbox_policy_input(true);
    miss_nix.ro_mount_mask &= !STAGE1_SANDBOX_MOUNT_NIX_STORE;
    vectors.push(("missing mandatory /nix/store RO", miss_nix, 8));

    let mut miss_tmp = valid_sandbox_policy_input(true);
    miss_tmp.rw_mount_mask &= !STAGE1_SANDBOX_MOUNT_TMP;
    vectors.push(("missing mandatory /tmp RW", miss_tmp, 8));

    let mut miss_base = valid_sandbox_policy_input(true);
    miss_base.ro_mount_mask &= !STAGE1_SANDBOX_MOUNT_BASE;
    vectors.push(("missing /base RO when staged", miss_base, 8));

    // Error 9: invalid staging permissions (not 0o500 / 0o400).
    let mut bad_dir_mode = valid_sandbox_policy_input(true);
    bad_dir_mode.stage_dir_mode = 0o700;
    vectors.push(("writable stage_dir_mode 0o700", bad_dir_mode, 9));

    let mut bad_file_mode = valid_sandbox_policy_input(true);
    bad_file_mode.stage_file_mode = 0o600;
    vectors.push(("writable stage_file_mode 0o600", bad_file_mode, 9));

    // Error 10: invalid LEAN_PATH order or arity.
    let mut bad_lp_order = valid_sandbox_policy_input(true);
    bad_lp_order.isolation_flags &= !STAGE1_SANDBOX_ISO_LEAN_PATH_ORDERED;
    vectors.push(("reversed LEAN_PATH order", bad_lp_order, 10));

    let mut bad_lp_cnt = valid_sandbox_policy_input(true);
    bad_lp_cnt.lean_path_entry_count = 1;
    vectors.push(("LEAN_PATH count=1 with staged base", bad_lp_cnt, 10));

    // Error 11: invalid CPU / RAM / nproc caps.
    let mut zero_cpu = valid_sandbox_policy_input(true);
    zero_cpu.cpu_seconds_cap = 0;
    vectors.push(("zero cpu_seconds_cap", zero_cpu, 11));

    let mut oob_ram = valid_sandbox_policy_input(true);
    oob_ram.ram_bytes_cap = STAGE1_SANDBOX_MAX_RAM_BYTES + 1;
    vectors.push(("ram_bytes_cap > 64 GiB", oob_ram, 11));

    let mut oob_nproc = valid_sandbox_policy_input(true);
    oob_nproc.nproc_cap = STAGE1_SANDBOX_MAX_NPROC + 1;
    vectors.push(("nproc_cap > 65536", oob_nproc, 11));

    // Error 12: invalid tmpfs / wall_timeout / max_export_bytes caps.
    let mut oob_work_tmpfs = valid_sandbox_policy_input(true);
    oob_work_tmpfs.work_tmpfs_bytes_cap = STAGE1_SANDBOX_MAX_TMPFS_BYTES + 1;
    vectors.push(("work_tmpfs_bytes_cap > 4 GiB", oob_work_tmpfs, 12));

    let mut zero_wall = valid_sandbox_policy_input(true);
    zero_wall.wall_timeout_ms = 0;
    vectors.push(("zero wall_timeout_ms", zero_wall, 12));

    let mut oob_export = valid_sandbox_policy_input(true);
    oob_export.max_export_bytes = STAGE1_SANDBOX_MAX_EXPORT_BYTES + 1;
    vectors.push(("max_export_bytes > 512 MiB", oob_export, 12));

    // Error 13: zero base_closure_blake3 or seccomp_bpf_blake3.
    let mut zero_base_dig = valid_sandbox_policy_input(true);
    zero_base_dig.base_closure_blake3 = [0u8; 32];
    vectors.push(("zero base_closure_blake3", zero_base_dig, 13));

    let mut zero_sec_dig = valid_sandbox_policy_input(true);
    zero_sec_dig.seccomp_bpf_blake3 = [0u8; 32];
    vectors.push(("zero seccomp_bpf_blake3", zero_sec_dig, 13));

    // Error 14: zero sandbox_policy_blake3 or stage_manifest_blake3.
    let mut zero_pol_dig = valid_sandbox_policy_input(true);
    zero_pol_dig.sandbox_policy_blake3 = [0u8; 32];
    vectors.push(("zero sandbox_policy_blake3", zero_pol_dig, 14));

    let mut zero_man_dig = valid_sandbox_policy_input(true);
    zero_man_dig.stage_manifest_blake3 = [0u8; 32];
    vectors.push(("zero stage_manifest_blake3", zero_man_dig, 14));

    for (label, input, expected_status) in &vectors {
        let expected = reference_sandbox_policy_gate(input);
        assert_eq!(
            expected.status, *expected_status,
            "reference SandboxPolicyGate sanity: {label}"
        );
        let actual = registry
            .dispatch_stage1_sandbox_policy_gate(port, input)
            .unwrap_or_else(|e| {
                panic!("live sealed RX dispatch_stage1_sandbox_policy_gate ({label}): {e}")
            });
        assert_eq!(
            actual, expected,
            "SandboxPolicyGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw StoreWorld ABI controls: in_len out of bounds (255, 513, -1 -> 1) and max valid 512 (-> 0).
    let raw_frame = encode_stage1_sandbox_policy(&valid_sandbox_policy_input(true));
    let expected_ro = u64::from(
        STAGE1_SANDBOX_MOUNT_NIX_STORE | STAGE1_SANDBOX_MOUNT_BASE | STAGE1_SANDBOX_MOUNT_IN,
    );
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("short in_len=255", 255, 1, 0, 0, 0),
        ("oversized in_len=513", 513, 1, 0, 0, 0),
        ("negative in_len=-1", -1, 1, 0, 0, 0),
        ("max valid in_len=512", 512, 0, 60, 60_000, expected_ro),
    ];
    for &(label, in_len, exp_rc, exp_cpu, exp_wall, exp_ro) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..256].copy_from_slice(&raw_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::SandboxPolicyGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw SandboxPolicyGate call ({label}): {e}"));
        assert_eq!(
            rc, exp_rc,
            "raw SandboxPolicyGate status mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B cpu_seconds_cap")),
            exp_cpu,
            "raw SandboxPolicyGate cpu_seconds_cap mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B wall_timeout_ms")),
            exp_wall,
            "raw SandboxPolicyGate wall_timeout_ms mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B ro_mount_mask")),
            exp_ro,
            "raw SandboxPolicyGate ro_mount_mask mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_wasm_t2_admit_input(host_jit: bool) -> Stage1WasmT2AdmitInput {
    Stage1WasmT2AdmitInput {
        wasm_magic: STAGE1_WASM_T2_MAGIC_LE,
        wasm_version: STAGE1_WASM_T2_VERSION_LE,
        module_len: 13_214,
        execution_tier: if host_jit {
            STAGE1_WASM_T2_TIER_HOST_JIT
        } else {
            STAGE1_WASM_T2_TIER_VERIFIED_INTERP
        },
        residual_mask: if host_jit {
            STAGE1_WASM_T2_REQUIRED_MASK_HOST_JIT | STAGE1_WASM_T2_RESIDUAL_MICROARCH
        } else {
            STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP | STAGE1_WASM_T2_RESIDUAL_VERIFIED_INTERP
        },
        import_policy_tag: STAGE1_WASM_T2_IMPORT_POLICY_DENY_ALL,
        rogue_import_count: 0,
        lms_verified: 1,
        is_dev_ci_pubkey: 0,
        lms_tree_height: 10,
        lms_leaf_index_q: 42,
        nanoda_stack_bytes: STAGE1_OPTION_B_NANODA_STACK_BYTES,
        export_name_len: 20,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        artifact_blake3: [0x33u8; 32],
        lms_pubkey_blake3: [0x44u8; 32],
        module_raw_blake3: [0x55u8; 32],
        statement_blake3: [0x66u8; 32],
    }
}

fn reference_wasm_t2_admit_gate(
    input: &Stage1WasmT2AdmitInput,
    in_len: i64,
) -> Stage1WasmT2AdmitSummary {
    let fail = |status: i64| Stage1WasmT2AdmitSummary {
        status,
        module_len: 0,
        execution_tier: 0,
        required_residual_mask: 0,
    };
    let in_len_u = u64::from_le_bytes(in_len.to_le_bytes());
    if !(256..=512).contains(&in_len_u) {
        return fail(1);
    }
    if input.wasm_magic != STAGE1_WASM_T2_MAGIC_LE {
        return fail(2);
    }
    if input.wasm_version != STAGE1_WASM_T2_VERSION_LE {
        return fail(3);
    }
    if input.module_len < STAGE1_WASM_T2_MIN_MODULE_BYTES
        || input.module_len > STAGE1_WASM_T2_MAX_MODULE_BYTES
    {
        return fail(4);
    }
    let req_mask = match input.execution_tier {
        STAGE1_WASM_T2_TIER_VERIFIED_INTERP => STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP,
        STAGE1_WASM_T2_TIER_HOST_JIT => STAGE1_WASM_T2_REQUIRED_MASK_HOST_JIT,
        _ => return fail(5),
    };
    if input.residual_mask > STAGE1_WASM_T2_RESIDUAL_VALID_MASK
        || (input.residual_mask & req_mask) != req_mask
    {
        return fail(6);
    }
    if input.import_policy_tag > STAGE1_WASM_T2_IMPORT_POLICY_ENV_MEM_ONLY
        || input.rogue_import_count != 0
    {
        return fail(7);
    }
    if input.is_dev_ci_pubkey != 0 {
        return fail(8);
    }
    let max_q = match input.lms_tree_height {
        5 => 32u32,
        10 => 1_024u32,
        15 => 32_768u32,
        20 => 1_048_576u32,
        _ => 0u32,
    };
    if input.lms_verified != 1 || max_q == 0 || input.lms_leaf_index_q >= max_q {
        return fail(9);
    }
    if input.nanoda_stack_bytes != STAGE1_OPTION_B_NANODA_STACK_BYTES
        || input.export_name_len == 0
        || input.export_name_len > STAGE1_WASM_T2_MAX_EXPORT_NAME_LEN
    {
        return fail(10);
    }
    if input.spec_id == [0u8; 32] {
        return fail(11);
    }
    if input.contract_id == [0u8; 32] {
        return fail(12);
    }
    if input.artifact_blake3 == [0u8; 32] {
        return fail(13);
    }
    if input.lms_pubkey_blake3 == [0u8; 32]
        || input.module_raw_blake3 == [0u8; 32]
        || input.statement_blake3 == [0u8; 32]
    {
        return fail(14);
    }
    Stage1WasmT2AdmitSummary {
        status: 0,
        module_len: input.module_len,
        execution_tier: u64::from(input.execution_tier),
        required_residual_mask: u64::from(req_mask),
    }
}

fn verify_all_wasm_t2_admit_gate_vectors(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &NativeX86Stage1Port,
) -> usize {
    let valid_jit = valid_wasm_t2_admit_input(true);
    let valid_interp = valid_wasm_t2_admit_input(false);

    let mut vectors: Vec<(&str, Stage1WasmT2AdmitInput, i64)> = vec![
        ("valid HostJit H10 DenyAll", valid_jit, 0),
        ("valid VerifiedInterp H10 DenyAll", valid_interp, 0),
    ];

    let mut min_mod = valid_interp;
    min_mod.module_len = STAGE1_WASM_T2_MIN_MODULE_BYTES;
    min_mod.residual_mask = STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP;
    min_mod.import_policy_tag = STAGE1_WASM_T2_IMPORT_POLICY_ENV_MEM_ONLY;
    min_mod.lms_tree_height = 5;
    min_mod.lms_leaf_index_q = 31;
    min_mod.export_name_len = 1;
    vectors.push(("valid min 8B H5 EnvMemoryOnly", min_mod, 0));

    let mut max_mod = valid_jit;
    max_mod.module_len = STAGE1_WASM_T2_MAX_MODULE_BYTES;
    max_mod.residual_mask = STAGE1_WASM_T2_RESIDUAL_VALID_MASK;
    max_mod.lms_tree_height = 20;
    max_mod.lms_leaf_index_q = 1_048_575;
    max_mod.export_name_len = STAGE1_WASM_T2_MAX_EXPORT_NAME_LEN;
    vectors.push(("valid max 16MiB H20 full mask", max_mod, 0));

    let mut h15_valid = valid_jit;
    h15_valid.lms_tree_height = 15;
    h15_valid.lms_leaf_index_q = 32_767;
    vectors.push(("valid H15 max leaf", h15_valid, 0));

    // Error 2: bad WASM magic
    let mut bad_magic = valid_jit;
    bad_magic.wasm_magic = 0x464C_457F; // "\x7fELF"
    vectors.push(("bad magic ELF -> 2", bad_magic, 2));

    let mut flip_magic = valid_interp;
    flip_magic.wasm_magic ^= 0x01;
    vectors.push(("1-bit magic flip -> 2", flip_magic, 2));

    // Error 3: bad WASM version
    let mut bad_ver0 = valid_jit;
    bad_ver0.wasm_version = 0;
    vectors.push(("version 0 -> 3", bad_ver0, 3));

    let mut bad_ver2 = valid_interp;
    bad_ver2.wasm_version = 2;
    vectors.push(("version 2 -> 3", bad_ver2, 3));

    // Error 4: module_len out of bounds
    let mut short_mod = valid_jit;
    short_mod.module_len = 7;
    vectors.push(("module_len 7 < 8 -> 4", short_mod, 4));

    let mut big_mod = valid_jit;
    big_mod.module_len = STAGE1_WASM_T2_MAX_MODULE_BYTES + 1;
    vectors.push(("module_len > 16MiB -> 4", big_mod, 4));

    // Error 5: invalid execution tier
    let mut tier0 = valid_jit;
    tier0.execution_tier = 0;
    vectors.push(("tier 0 -> 5", tier0, 5));

    let mut tier3 = valid_jit;
    tier3.execution_tier = 3;
    vectors.push(("tier 3 -> 5", tier3, 5));

    // Error 6: ResidualAssumption disclosure gaps or unknown bits
    let mut jit_omit_jit = valid_jit;
    jit_omit_jit.residual_mask = STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP;
    vectors.push(("HostJit omits HostWasmJit residual -> 6", jit_omit_jit, 6));

    let mut interp_omit_cpu = valid_interp;
    interp_omit_cpu.residual_mask = STAGE1_WASM_T2_RESIDUAL_VERIFIER_BINS;
    vectors.push(("VerifiedInterp omits CPU residual -> 6", interp_omit_cpu, 6));

    let mut interp_omit_bins = valid_interp;
    interp_omit_bins.residual_mask = STAGE1_WASM_T2_RESIDUAL_CPU_SILICON;
    vectors.push((
        "VerifiedInterp omits verifier bins -> 6",
        interp_omit_bins,
        6,
    ));

    let mut unknown_res = valid_jit;
    unknown_res.residual_mask = STAGE1_WASM_T2_REQUIRED_MASK_HOST_JIT | 0x20;
    vectors.push(("unknown residual bit 0x20 -> 6", unknown_res, 6));

    // Error 7: import policy or rogue imports
    let mut bad_pol = valid_jit;
    bad_pol.import_policy_tag = 2;
    vectors.push(("unknown import policy 2 -> 7", bad_pol, 7));

    let mut rogue_imp = valid_interp;
    rogue_imp.rogue_import_count = 1;
    vectors.push(("rogue_import_count 1 -> 7", rogue_imp, 7));

    // Error 8: dev-CI LMS pubkey forbidden
    let mut dev_ci = valid_jit;
    dev_ci.is_dev_ci_pubkey = 1;
    vectors.push(("dev-CI LMS pubkey -> 8", dev_ci, 8));

    // Error 9: LMS unverified, bad height, or exhausted leaf_index_q
    let mut lms_unver = valid_jit;
    lms_unver.lms_verified = 0;
    vectors.push(("lms_verified 0 -> 9", lms_unver, 9));

    let mut bad_h = valid_jit;
    bad_h.lms_tree_height = 7;
    vectors.push(("invalid LMS height 7 -> 9", bad_h, 9));

    let mut oob_q5 = min_mod;
    oob_q5.lms_leaf_index_q = 32;
    vectors.push(("H5 leaf_index_q == 32 -> 9", oob_q5, 9));

    let mut oob_q10 = valid_jit;
    oob_q10.lms_leaf_index_q = 1_024;
    vectors.push(("H10 leaf_index_q == 1024 -> 9", oob_q10, 9));

    let mut oob_q15 = h15_valid;
    oob_q15.lms_leaf_index_q = 32_768;
    vectors.push(("H15 leaf_index_q == 32768 -> 9", oob_q15, 9));

    let mut oob_q20 = max_mod;
    oob_q20.lms_leaf_index_q = 1_048_576;
    vectors.push(("H20 leaf_index_q == 1048576 -> 9", oob_q20, 9));

    // Error 10: nanoda stack or export_name_len
    let mut bad_stack = valid_jit;
    bad_stack.nanoda_stack_bytes = 4_194_304;
    vectors.push(("nanoda stack 4MiB != 8MiB -> 10", bad_stack, 10));

    let mut empty_exp = valid_jit;
    empty_exp.export_name_len = 0;
    vectors.push(("empty export name -> 10", empty_exp, 10));

    let mut long_exp = valid_jit;
    long_exp.export_name_len = STAGE1_WASM_T2_MAX_EXPORT_NAME_LEN + 1;
    vectors.push(("export name > 128 -> 10", long_exp, 10));

    // Errors 11..14: zero custody digests
    let mut zero_spec = valid_jit;
    zero_spec.spec_id = [0u8; 32];
    vectors.push(("zero spec_id -> 11", zero_spec, 11));

    let mut zero_contract = valid_jit;
    zero_contract.contract_id = [0u8; 32];
    vectors.push(("zero contract_id -> 12", zero_contract, 12));

    let mut zero_art = valid_jit;
    zero_art.artifact_blake3 = [0u8; 32];
    vectors.push(("zero artifact_blake3 -> 13", zero_art, 13));

    let mut zero_pk = valid_jit;
    zero_pk.lms_pubkey_blake3 = [0u8; 32];
    vectors.push(("zero lms_pubkey_blake3 -> 14", zero_pk, 14));

    let mut zero_raw = valid_jit;
    zero_raw.module_raw_blake3 = [0u8; 32];
    vectors.push(("zero module_raw_blake3 -> 14", zero_raw, 14));

    let mut zero_stmt = valid_jit;
    zero_stmt.statement_blake3 = [0u8; 32];
    vectors.push(("zero statement_blake3 -> 14", zero_stmt, 14));

    // Priority check: magic (2) overrides dev-CI (8) & zero artifact (13)
    let mut prio = valid_jit;
    prio.wasm_magic = 0;
    prio.is_dev_ci_pubkey = 1;
    prio.artifact_blake3 = [0u8; 32];
    vectors.push(("priority magic(2) > devci(8) > art(13)", prio, 2));

    for (label, input, expected_status) in &vectors {
        let ref_out = reference_wasm_t2_admit_gate(input, 256);
        assert_eq!(
            ref_out.status, *expected_status,
            "reference WasmT2AdmitGate sanity: {label}"
        );
        let live_out = registry
            .dispatch_stage1_wasm_t2_admit_gate(port, input)
            .unwrap_or_else(|e| panic!("live WasmT2AdmitGate dispatch failed ({label}): {e}"));
        assert_eq!(
            live_out, ref_out,
            "WasmT2AdmitGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw in_len boundary tests (< 256, negative, > 512 -> 1; 512 -> 0)
    let valid_frame = encode_stage1_wasm_t2_admit(&valid_jit);
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("in_len 255 -> 1", 255, 1, 0, 0, 0),
        ("in_len -1 -> 1", -1, 1, 0, 0, 0),
        ("in_len 513 -> 1", 513, 1, 0, 0, 0),
        (
            "in_len 512 -> 0",
            512,
            0,
            valid_jit.module_len,
            u64::from(STAGE1_WASM_T2_TIER_HOST_JIT),
            u64::from(STAGE1_WASM_T2_REQUIRED_MASK_HOST_JIT),
        ),
    ];
    for &(label, in_len, exp_rc, exp_len, exp_tier, exp_mask) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..256].copy_from_slice(&valid_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::WasmT2AdmitGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw WasmT2AdmitGate call ({label}): {e}"));
        assert_eq!(rc, exp_rc, "raw WasmT2AdmitGate status mismatch ({label})");
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B module_len")),
            exp_len,
            "raw WasmT2AdmitGate module_len mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B execution_tier")),
            exp_tier,
            "raw WasmT2AdmitGate execution_tier mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B required_residual_mask")),
            exp_mask,
            "raw WasmT2AdmitGate required_residual_mask mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_receipt_quorum_input() -> Stage1ReceiptQuorumInput {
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
        vermilion_z3_usage_tag: STAGE1_RECEIPT_Z3_TRUE,
        vermilion_provenance_tag: STAGE1_RECEIPT_PROV_MEASURED_SMT,
        vermilion_zero_smt_modules_empty: 1,
        vermilion_total_obligations: 3_083,
        vermilion_passed_obligations: 3_083,
        vermilion_audited_functions: 912,
        vermilion_audited_obligations: 3_083,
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

fn reference_receipt_quorum_gate(
    input: &Stage1ReceiptQuorumInput,
    in_len: i64,
) -> Stage1ReceiptQuorumSummary {
    let fail = |status: i64| Stage1ReceiptQuorumSummary {
        status,
        observed_depth_rank: 0,
        con_ron_decls: 0,
        vermilion_audited_obligations: 0,
    };
    let in_len_u = u64::from_le_bytes(in_len.to_le_bytes());
    if !(384..=512).contains(&in_len_u) {
        return fail(1);
    }
    if input.nanoda_stack_bytes != STAGE1_OPTION_B_NANODA_STACK_BYTES {
        return fail(2);
    }
    if !(1..=3).contains(&input.required_depth_rank)
        || !(1..=3).contains(&input.observed_depth_rank)
        || input.observed_depth_rank < input.required_depth_rank
    {
        return fail(3);
    }
    if input.quorum_flags != STAGE1_RECEIPT_QUORUM_REQUIRED_MASK {
        return fail(4);
    }
    if input.nanoda_decls == 0
        || input.con_ron_decls == 0
        || input.con_ron_jobs == 0
        || u64::from(input.con_ron_jobs) > STAGE1_OPTION_B_MAX_CON_RON_JOBS
    {
        return fail(5);
    }
    if input.observed_axiom_mask > STAGE1_RECEIPT_PERMITTED_AXIOM_MASK
        || input.forbidden_axiom_flags != 0
    {
        return fail(6);
    }
    let z3_is_true = input.vermilion_z3_usage_tag == STAGE1_RECEIPT_Z3_TRUE;
    let z3_is_some = input.vermilion_z3_usage_tag != STAGE1_RECEIPT_Z3_NULL;
    let prov_is_smt = input.vermilion_provenance_tag == STAGE1_RECEIPT_PROV_MEASURED_SMT;
    let prov_is_nosmt = input.vermilion_provenance_tag == STAGE1_RECEIPT_PROV_MEASURED_NO_SMT;
    let prov_is_unk = input.vermilion_provenance_tag == STAGE1_RECEIPT_PROV_UNKNOWN;
    if input.vermilion_all_fully_verified > 1
        || input.vermilion_zero_smt_modules_empty > 1
        || input.vermilion_z3_usage_tag > STAGE1_RECEIPT_Z3_TRUE
        || !(1..=3).contains(&input.vermilion_provenance_tag)
        || input.vermilion_passed_obligations > input.vermilion_total_obligations
        || input.vermilion_audited_obligations > input.vermilion_passed_obligations
        || (z3_is_true != prov_is_smt)
        || (prov_is_nosmt && (z3_is_some || input.vermilion_zero_smt_modules_empty != 0))
        || (prov_is_unk && z3_is_some)
    {
        return fail(7);
    }
    if input.vermilion_all_fully_verified == 1
        && (input.vermilion_total_obligations == 0
            || input.vermilion_audited_functions == 0
            || input.vermilion_audited_functions > input.vermilion_total_obligations
            || input.vermilion_passed_obligations != input.vermilion_total_obligations
            || input.vermilion_audited_obligations != input.vermilion_total_obligations)
    {
        return fail(8);
    }
    if input.artifact_blake3 == [0u8; 32] || input.claim_id == [0u8; 32] {
        return fail(9);
    }
    if input.source_closure_blake3 == [0u8; 32] || input.base_closure_blake3 == [0u8; 32] {
        return fail(10);
    }
    if input.export_blake3 == [0u8; 32] || input.receipt_blake3 == [0u8; 32] {
        return fail(11);
    }
    if input.lean_toolchain_pin_sha256 == [0u8; 32] {
        return fail(12);
    }
    if input.semantics_pin_blake3 == [0u8; 32] {
        return fail(13);
    }
    Stage1ReceiptQuorumSummary {
        status: 0,
        observed_depth_rank: u64::from(input.observed_depth_rank),
        con_ron_decls: input.con_ron_decls,
        vermilion_audited_obligations: input.vermilion_audited_obligations,
    }
}

fn verify_all_receipt_quorum_gate_vectors(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &NativeX86Stage1Port,
) -> usize {
    let valid = valid_receipt_quorum_input();

    let mut vectors: Vec<(&str, Stage1ReceiptQuorumInput, i64)> =
        vec![("valid SpecVerified SMT full Vermilion", valid, 0)];

    let mut valid_nosmt = valid;
    valid_nosmt.required_depth_rank = STAGE1_RECEIPT_DEPTH_STATEMENT_CHECKED;
    valid_nosmt.observed_depth_rank = STAGE1_RECEIPT_DEPTH_STATEMENT_CHECKED;
    valid_nosmt.observed_axiom_mask = 0;
    valid_nosmt.con_ron_jobs = 8;
    valid_nosmt.vermilion_z3_usage_tag = STAGE1_RECEIPT_Z3_NULL;
    valid_nosmt.vermilion_provenance_tag = STAGE1_RECEIPT_PROV_MEASURED_NO_SMT;
    valid_nosmt.vermilion_zero_smt_modules_empty = 0;
    vectors.push(("valid NoSmt zero-axiom StatementChecked", valid_nosmt, 0));

    let mut valid_partial = valid;
    valid_partial.required_depth_rank = STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED;
    valid_partial.observed_depth_rank = STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED;
    valid_partial.vermilion_all_fully_verified = 0;
    valid_partial.vermilion_z3_usage_tag = STAGE1_RECEIPT_Z3_NULL;
    valid_partial.vermilion_provenance_tag = STAGE1_RECEIPT_PROV_UNKNOWN;
    valid_partial.vermilion_passed_obligations = 2_000;
    valid_partial.vermilion_audited_obligations = 1_500;
    vectors.push(("valid partial Unknown Vermilion", valid_partial, 0));

    // Error 2: nanoda_stack_bytes != 8 MiB
    let mut bad_stack = valid;
    bad_stack.nanoda_stack_bytes = 16_777_216;
    vectors.push(("nanoda stack 16MiB != 8MiB -> 2", bad_stack, 2));

    // Error 3: VerificationDepth ladder violations
    let mut depth_regress = valid;
    depth_regress.required_depth_rank = STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED;
    depth_regress.observed_depth_rank = STAGE1_RECEIPT_DEPTH_COMPILATION_VERIFIED;
    vectors.push(("depth regression 2 < 3 -> 3", depth_regress, 3));

    let mut depth_zero = valid;
    depth_zero.required_depth_rank = 0;
    vectors.push(("required_depth_rank 0 -> 3", depth_zero, 3));

    let mut depth_four = valid;
    depth_four.observed_depth_rank = 4;
    vectors.push(("observed_depth_rank 4 -> 3", depth_four, 3));

    // Error 4: missing triple-kernel quorum bits or unknown flag
    for (label, bit) in [
        (
            "missing lean4.35 bit -> 4",
            STAGE1_RECEIPT_QUORUM_LEAN435_BIT,
        ),
        ("missing nanoda bit -> 4", STAGE1_RECEIPT_QUORUM_NANODA_BIT),
        (
            "missing con-ron bit -> 4",
            STAGE1_RECEIPT_QUORUM_CON_RON_BIT,
        ),
        (
            "missing paranoid bit -> 4",
            STAGE1_RECEIPT_QUORUM_PARANOID_BIT,
        ),
        (
            "missing tool pins bit -> 4",
            STAGE1_RECEIPT_QUORUM_TOOL_PINS_BIT,
        ),
        (
            "missing consumer auth bit -> 4",
            STAGE1_RECEIPT_QUORUM_CONSUMER_AUTH_BIT,
        ),
    ] {
        let mut q = valid;
        q.quorum_flags &= !bit;
        vectors.push((label, q, 4));
    }
    let mut extra_q = valid;
    extra_q.quorum_flags |= 0x40;
    vectors.push(("unknown quorum bit 0x40 -> 4", extra_q, 4));

    // Error 5: decl counts / con_ron_jobs
    let mut zero_nd = valid;
    zero_nd.nanoda_decls = 0;
    vectors.push(("zero nanoda_decls -> 5", zero_nd, 5));

    let mut zero_cd = valid;
    zero_cd.con_ron_decls = 0;
    vectors.push(("zero con_ron_decls -> 5", zero_cd, 5));

    let mut zero_jobs = valid;
    zero_jobs.con_ron_jobs = 0;
    vectors.push(("zero con_ron_jobs -> 5", zero_jobs, 5));

    let mut too_many_jobs = valid;
    too_many_jobs.con_ron_jobs = 9;
    vectors.push(("con_ron_jobs 9 > 8 -> 5", too_many_jobs, 5));

    // Error 6: unpermitted axiom mask or sorry/native axiom
    let mut unperm_ax = valid;
    unperm_ax.observed_axiom_mask = 0x08;
    vectors.push(("unpermitted axiom bit 0x08 -> 6", unperm_ax, 6));

    let mut sorry_ax = valid;
    sorry_ax.forbidden_axiom_flags = 1;
    vectors.push(("sorryAx forbidden flag -> 6", sorry_ax, 6));

    // Error 7: Vermilion tag / provenance / obligation monotonicity violations
    let mut z3_false = valid;
    z3_false.vermilion_z3_usage_tag = STAGE1_RECEIPT_Z3_FALSE;
    vectors.push(("vermilion z3_usage False -> 7", z3_false, 7));

    let mut z3_smt_disagree = valid;
    z3_smt_disagree.vermilion_z3_usage_tag = STAGE1_RECEIPT_Z3_NULL;
    vectors.push(("SMT provenance with Null z3 -> 7", z3_smt_disagree, 7));

    let mut nosmt_empty = valid_nosmt;
    nosmt_empty.vermilion_zero_smt_modules_empty = 1;
    vectors.push(("NoSmt with empty zero_smt_modules -> 7", nosmt_empty, 7));

    let mut passed_gt = valid;
    passed_gt.vermilion_passed_obligations = passed_gt.vermilion_total_obligations + 1;
    vectors.push(("passed_obligations > total -> 7", passed_gt, 7));

    let mut aud_gt = valid;
    aud_gt.vermilion_audited_obligations = aud_gt.vermilion_passed_obligations + 1;
    vectors.push(("audited_obligations > passed -> 7", aud_gt, 7));

    // Error 8: Vermilion all_target_modules_fully_verified == 1 vacuous/partial violations
    let mut vacuous_zero_obls = valid;
    vacuous_zero_obls.vermilion_total_obligations = 0;
    vacuous_zero_obls.vermilion_passed_obligations = 0;
    vacuous_zero_obls.vermilion_audited_obligations = 0;
    vectors.push((
        "vacuous all_fully_verified with 0 obls -> 8",
        vacuous_zero_obls,
        8,
    ));

    let mut vacuous_zero_fns = valid;
    vacuous_zero_fns.vermilion_audited_functions = 0;
    vectors.push((
        "vacuous all_fully_verified with 0 fns -> 8",
        vacuous_zero_fns,
        8,
    ));

    let mut partial_passed = valid;
    partial_passed.vermilion_passed_obligations = partial_passed.vermilion_total_obligations - 1;
    partial_passed.vermilion_audited_obligations = partial_passed.vermilion_passed_obligations;
    vectors.push((
        "partial passed under all_fully_verified -> 8",
        partial_passed,
        8,
    ));

    let mut partial_audited = valid;
    partial_audited.vermilion_audited_obligations = partial_audited.vermilion_total_obligations - 1;
    vectors.push((
        "partial audited under all_fully_verified -> 8",
        partial_audited,
        8,
    ));

    // Errors 9..13: 6 digests + 2 pins zero checks
    let mut zero_art = valid;
    zero_art.artifact_blake3 = [0u8; 32];
    vectors.push(("zero artifact_blake3 -> 9", zero_art, 9));

    let mut zero_claim = valid;
    zero_claim.claim_id = [0u8; 32];
    vectors.push(("zero claim_id -> 9", zero_claim, 9));

    let mut zero_src = valid;
    zero_src.source_closure_blake3 = [0u8; 32];
    vectors.push(("zero source_closure_blake3 -> 10", zero_src, 10));

    let mut zero_base = valid;
    zero_base.base_closure_blake3 = [0u8; 32];
    vectors.push(("zero base_closure_blake3 -> 10", zero_base, 10));

    let mut zero_exp = valid;
    zero_exp.export_blake3 = [0u8; 32];
    vectors.push(("zero export_blake3 -> 11", zero_exp, 11));

    let mut zero_rcp = valid;
    zero_rcp.receipt_blake3 = [0u8; 32];
    vectors.push(("zero receipt_blake3 -> 11", zero_rcp, 11));

    let mut zero_tool_pin = valid;
    zero_tool_pin.lean_toolchain_pin_sha256 = [0u8; 32];
    vectors.push(("zero lean_toolchain_pin_sha256 -> 12", zero_tool_pin, 12));

    let mut zero_sem_pin = valid;
    zero_sem_pin.semantics_pin_blake3 = [0u8; 32];
    vectors.push(("zero semantics_pin_blake3 -> 13", zero_sem_pin, 13));

    // Priority check: stack (2) overrides quorum (4) and zero pin (13)
    let mut prio = valid;
    prio.nanoda_stack_bytes = 0;
    prio.quorum_flags = 0;
    prio.semantics_pin_blake3 = [0u8; 32];
    vectors.push(("priority stack(2) > quorum(4) > pin(13)", prio, 2));

    for (label, input, expected_status) in &vectors {
        let ref_out = reference_receipt_quorum_gate(input, 384);
        assert_eq!(
            ref_out.status, *expected_status,
            "reference ReceiptQuorumGate sanity: {label}"
        );
        let live_out = registry
            .dispatch_stage1_receipt_quorum_gate(port, input)
            .unwrap_or_else(|e| panic!("live ReceiptQuorumGate dispatch failed ({label}): {e}"));
        assert_eq!(
            live_out, ref_out,
            "ReceiptQuorumGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw in_len boundary tests (< 384, negative, > 512 -> 1; 512 -> 0)
    let valid_frame = encode_stage1_receipt_quorum(&valid);
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("in_len 383 -> 1", 383, 1, 0, 0, 0),
        ("in_len -1 -> 1", -1, 1, 0, 0, 0),
        ("in_len 513 -> 1", 513, 1, 0, 0, 0),
        (
            "in_len 512 -> 0",
            512,
            0,
            u64::from(valid.observed_depth_rank),
            valid.con_ron_decls,
            valid.vermilion_audited_obligations,
        ),
    ];
    for &(label, in_len, exp_rc, exp_depth, exp_decls, exp_obls) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..384].copy_from_slice(&valid_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::ReceiptQuorumGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw ReceiptQuorumGate call ({label}): {e}"));
        assert_eq!(
            rc, exp_rc,
            "raw ReceiptQuorumGate status mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B observed_depth_rank")),
            exp_depth,
            "raw ReceiptQuorumGate observed_depth_rank mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B con_ron_decls")),
            exp_decls,
            "raw ReceiptQuorumGate con_ron_decls mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(
                out[16..24]
                    .try_into()
                    .expect("8B vermilion_audited_obligations")
            ),
            exp_obls,
            "raw ReceiptQuorumGate vermilion_audited_obligations mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_pilot_binding_input(tier: u32) -> Stage1PilotBindingInput {
    let (pilot_profile_tag, host_isa_wire_id, residual_mask) = match tier {
        STAGE1_PILOT_TIER_T1_RTL_HARDWARE => (
            STAGE1_PILOT_PROFILE_RTL_HARDWARE,
            STAGE1_PILOT_ISA_X86_64,
            STAGE1_PILOT_REQUIRED_RESIDUAL_T1_RTL | STAGE1_PILOT_RESIDUAL_MICROARCH_OOO,
        ),
        STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE => (
            STAGE1_PILOT_PROFILE_PORTABLE_WASM_T2,
            STAGE1_PILOT_ISA_WASM32,
            STAGE1_PILOT_REQUIRED_RESIDUAL_T2_WASM | STAGE1_PILOT_RESIDUAL_COLD_FFI_GLUE,
        ),
        _ => (
            STAGE1_PILOT_PROFILE_STATIC_PVH,
            STAGE1_PILOT_ISA_X86_64,
            STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE | STAGE1_PILOT_RESIDUAL_MICROARCH_OOO,
        ),
    };
    Stage1PilotBindingInput {
        schema_version: STAGE1_PILOT_BINDING_SCHEMA_V1,
        pilot_profile_tag,
        host_isa_wire_id,
        pkg_isa_wire_id: host_isa_wire_id,
        verification_tier: tier,
        residual_mask,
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

fn reference_pilot_binding_gate(
    input: &Stage1PilotBindingInput,
    in_len: i64,
) -> Stage1PilotBindingSummary {
    let fail = |status: i64| Stage1PilotBindingSummary {
        status,
        verification_tier: 0,
        host_isa_wire_id: 0,
        required_residual_mask: 0,
    };
    let in_len_u = u64::from_le_bytes(in_len.to_le_bytes());
    if !(320..=512).contains(&in_len_u) {
        return fail(1);
    }
    if input.schema_version != STAGE1_PILOT_BINDING_SCHEMA_V1
        || !(1..=4).contains(&input.pilot_profile_tag)
    {
        return fail(2);
    }
    if !(1..=4).contains(&input.host_isa_wire_id) || input.pkg_isa_wire_id != input.host_isa_wire_id
    {
        return fail(3);
    }
    let tier_honest = match input.verification_tier {
        STAGE1_PILOT_TIER_T1_NATIVE_BYTES => {
            matches!(
                input.pilot_profile_tag,
                STAGE1_PILOT_PROFILE_STATIC_PVH | STAGE1_PILOT_PROFILE_DYNAMIC_SO
            ) && (1..=3).contains(&input.host_isa_wire_id)
        }
        STAGE1_PILOT_TIER_T1_RTL_HARDWARE => {
            input.pilot_profile_tag == STAGE1_PILOT_PROFILE_RTL_HARDWARE
                && (1..=3).contains(&input.host_isa_wire_id)
        }
        STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE => {
            input.pilot_profile_tag == STAGE1_PILOT_PROFILE_PORTABLE_WASM_T2
                && input.host_isa_wire_id == STAGE1_PILOT_ISA_WASM32
        }
        _ => false,
    };
    if !tier_honest {
        return fail(4);
    }
    let req_mask = match input.verification_tier {
        STAGE1_PILOT_TIER_T1_RTL_HARDWARE => STAGE1_PILOT_REQUIRED_RESIDUAL_T1_RTL,
        STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE => STAGE1_PILOT_REQUIRED_RESIDUAL_T2_WASM,
        _ => STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE,
    };
    if input.residual_mask > STAGE1_PILOT_RESIDUAL_VALID_MASK
        || (input.residual_mask & req_mask) != req_mask
    {
        return fail(5);
    }
    if input.isa_required_mask == 0
        || input.isa_host_mask == 0
        || (input.isa_required_mask & input.isa_host_mask) != input.isa_required_mask
    {
        return fail(6);
    }
    if input.fragment_count == 0
        || input.fragment_count > STAGE1_PILOT_MAX_FRAGMENTS
        || input.extent_len_bytes == 0
        || input.extent_len_bytes > STAGE1_PILOT_MAX_EXTENT_BYTES
        || input.epilogue_offset >= input.extent_len_bytes
    {
        return fail(7);
    }
    if input.consumer_stmt_bound != 1 || input.dossier_frozen_flag != 1 {
        return fail(8);
    }
    if input.spec_id == [0u8; 32] {
        return fail(9);
    }
    if input.contract_id == [0u8; 32] {
        return fail(10);
    }
    if input.abi_id == [0u8; 32] {
        return fail(11);
    }
    if input.impl_cert_blake3 == [0u8; 32] {
        return fail(12);
    }
    if input.artifact_blake3 == [0u8; 32] || input.core_sem_id == [0u8; 32] {
        return fail(13);
    }
    if input.target_sem_id == [0u8; 32] || input.checker_id == [0u8; 32] {
        return fail(14);
    }
    Stage1PilotBindingSummary {
        status: 0,
        verification_tier: u64::from(input.verification_tier),
        host_isa_wire_id: u64::from(input.host_isa_wire_id),
        required_residual_mask: u64::from(req_mask),
    }
}

fn verify_all_pilot_binding_gate_vectors(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &NativeX86Stage1Port,
) -> usize {
    let valid_t1_nat = valid_pilot_binding_input(STAGE1_PILOT_TIER_T1_NATIVE_BYTES);
    let valid_t1_rtl = valid_pilot_binding_input(STAGE1_PILOT_TIER_T1_RTL_HARDWARE);
    let valid_t2_wasm = valid_pilot_binding_input(STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE);

    let mut vectors: Vec<(&str, Stage1PilotBindingInput, i64)> = vec![
        ("valid T1_NATIVE_BYTES StaticPvh x86_64", valid_t1_nat, 0),
        ("valid T1_RTL_HARDWARE RtlHardware x86_64", valid_t1_rtl, 0),
        (
            "valid T2_PORTABLE_BYTECODE PortableWasmT2 wasm32",
            valid_t2_wasm,
            0,
        ),
    ];

    let mut valid_arm_so = valid_t1_nat;
    valid_arm_so.pilot_profile_tag = STAGE1_PILOT_PROFILE_DYNAMIC_SO;
    valid_arm_so.host_isa_wire_id = STAGE1_PILOT_ISA_AARCH64;
    valid_arm_so.pkg_isa_wire_id = STAGE1_PILOT_ISA_AARCH64;
    valid_arm_so.residual_mask = STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE;
    valid_arm_so.fragment_count = 1;
    valid_arm_so.extent_len_bytes = 1;
    valid_arm_so.epilogue_offset = 0;
    vectors.push((
        "valid T1_NATIVE_BYTES DynamicSo aarch64 min geom",
        valid_arm_so,
        0,
    ));

    let mut valid_rv_max = valid_t1_nat;
    valid_rv_max.host_isa_wire_id = STAGE1_PILOT_ISA_RISCV64;
    valid_rv_max.pkg_isa_wire_id = STAGE1_PILOT_ISA_RISCV64;
    valid_rv_max.residual_mask = STAGE1_PILOT_RESIDUAL_VALID_MASK;
    valid_rv_max.fragment_count = STAGE1_PILOT_MAX_FRAGMENTS;
    valid_rv_max.extent_len_bytes = STAGE1_PILOT_MAX_EXTENT_BYTES;
    valid_rv_max.epilogue_offset = STAGE1_PILOT_MAX_EXTENT_BYTES - 1;
    let mut high_bit_dig = [0u8; 32];
    high_bit_dig[31] = 0x80;
    valid_rv_max.spec_id = high_bit_dig;
    valid_rv_max.impl_cert_blake3 = high_bit_dig;
    valid_rv_max.checker_id = high_bit_dig;
    vectors.push((
        "valid T1_NATIVE_BYTES riscv64 max geom + high-bit digests",
        valid_rv_max,
        0,
    ));

    // Error 2: bad schema_version or pilot_profile_tag
    let mut bad_schema0 = valid_t1_nat;
    bad_schema0.schema_version = 0;
    vectors.push(("schema_version 0 -> 2", bad_schema0, 2));

    let mut bad_schema2 = valid_t1_nat;
    bad_schema2.schema_version = 2;
    vectors.push(("schema_version 2 -> 2", bad_schema2, 2));

    let mut bad_prof0 = valid_t1_nat;
    bad_prof0.pilot_profile_tag = 0;
    vectors.push(("pilot_profile_tag 0 -> 2", bad_prof0, 2));

    let mut bad_prof5 = valid_t1_nat;
    bad_prof5.pilot_profile_tag = 5;
    vectors.push(("pilot_profile_tag 5 -> 2", bad_prof5, 2));

    // Error 3: invalid host ISA or host/package mismatch
    let mut bad_isa0 = valid_t1_nat;
    bad_isa0.host_isa_wire_id = 0;
    bad_isa0.pkg_isa_wire_id = 0;
    vectors.push(("host_isa_wire_id 0 -> 3", bad_isa0, 3));

    let mut bad_isa5 = valid_t1_nat;
    bad_isa5.host_isa_wire_id = 5;
    bad_isa5.pkg_isa_wire_id = 5;
    vectors.push(("host_isa_wire_id 5 -> 3", bad_isa5, 3));

    let mut isa_mismatch = valid_t1_nat;
    isa_mismatch.pkg_isa_wire_id = STAGE1_PILOT_ISA_AARCH64;
    vectors.push(("pkg_isa != host_isa -> 3", isa_mismatch, 3));

    // Error 4: invalid tier or tier/profile/ISA dishonesty
    let mut bad_tier0 = valid_t1_nat;
    bad_tier0.verification_tier = 0;
    vectors.push(("verification_tier 0 -> 4", bad_tier0, 4));

    let mut bad_tier4 = valid_t1_nat;
    bad_tier4.verification_tier = 4;
    vectors.push(("verification_tier 4 (T3) -> 4", bad_tier4, 4));

    let mut lie_wasm_as_t1 = valid_t2_wasm;
    lie_wasm_as_t1.verification_tier = STAGE1_PILOT_TIER_T1_NATIVE_BYTES;
    vectors.push((
        "dishonest T1_NATIVE_BYTES on wasm32/PortableWasmT2 -> 4",
        lie_wasm_as_t1,
        4,
    ));

    let mut lie_rtl_as_t1_nat = valid_t1_rtl;
    lie_rtl_as_t1_nat.verification_tier = STAGE1_PILOT_TIER_T1_NATIVE_BYTES;
    vectors.push((
        "dishonest T1_NATIVE_BYTES on RtlHardware -> 4",
        lie_rtl_as_t1_nat,
        4,
    ));

    let mut lie_x86_as_t2 = valid_t1_nat;
    lie_x86_as_t2.verification_tier = STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE;
    vectors.push((
        "dishonest T2_PORTABLE_BYTECODE on x86_64 StaticPvh -> 4",
        lie_x86_as_t2,
        4,
    ));

    // Error 5: ResidualAssumption disclosure gaps or unknown bits
    let mut t1_miss_cpu = valid_t1_nat;
    t1_miss_cpu.residual_mask = STAGE1_PILOT_RESIDUAL_VERIFIER_BINS;
    vectors.push(("T1_NATIVE omits CPU_SILICON -> 5", t1_miss_cpu, 5));

    let mut t1_miss_bins = valid_t1_nat;
    t1_miss_bins.residual_mask = STAGE1_PILOT_RESIDUAL_CPU_SILICON;
    vectors.push(("T1_NATIVE omits VERIFIER_BINS -> 5", t1_miss_bins, 5));

    let mut rtl_miss_synth = valid_t1_rtl;
    rtl_miss_synth.residual_mask = STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE;
    vectors.push((
        "T1_RTL_HARDWARE omits HARDWARE_SYNTH_RTL -> 5",
        rtl_miss_synth,
        5,
    ));

    let mut wasm_miss_jit = valid_t2_wasm;
    wasm_miss_jit.residual_mask = STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE;
    vectors.push((
        "T2_PORTABLE_BYTECODE omits HOST_WASM_JIT -> 5",
        wasm_miss_jit,
        5,
    ));

    let mut unknown_res = valid_t1_nat;
    unknown_res.residual_mask = STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE | 0x40;
    vectors.push(("unknown residual bit 0x40 -> 5", unknown_res, 5));

    // Error 6: ISA capability subset violations
    let mut zero_req_cap = valid_t1_nat;
    zero_req_cap.isa_required_mask = 0;
    vectors.push(("zero isa_required_mask -> 6", zero_req_cap, 6));

    let mut zero_host_cap = valid_t1_nat;
    zero_host_cap.isa_host_mask = 0;
    vectors.push(("zero isa_host_mask -> 6", zero_host_cap, 6));

    let mut missing_host_cap = valid_t1_nat;
    missing_host_cap.isa_required_mask = 0x1F;
    missing_host_cap.isa_host_mask = 0x07;
    vectors.push((
        "isa_required not subset of isa_host -> 6",
        missing_host_cap,
        6,
    ));

    // Error 7: pilot image geometry bounds
    let mut zero_frags = valid_t1_nat;
    zero_frags.fragment_count = 0;
    vectors.push(("fragment_count 0 -> 7", zero_frags, 7));

    let mut oob_frags = valid_t1_nat;
    oob_frags.fragment_count = STAGE1_PILOT_MAX_FRAGMENTS + 1;
    vectors.push(("fragment_count > 4096 -> 7", oob_frags, 7));

    let mut zero_ext = valid_t1_nat;
    zero_ext.extent_len_bytes = 0;
    vectors.push(("extent_len_bytes 0 -> 7", zero_ext, 7));

    let mut oob_ext = valid_t1_nat;
    oob_ext.extent_len_bytes = STAGE1_PILOT_MAX_EXTENT_BYTES + 1;
    vectors.push(("extent_len_bytes > 16MiB -> 7", oob_ext, 7));

    let mut oob_epi = valid_t1_nat;
    oob_epi.epilogue_offset = valid_t1_nat.extent_len_bytes;
    vectors.push(("epilogue_offset == extent_len_bytes -> 7", oob_epi, 7));

    // Error 8: consumer statement binding or frozen dossier separation
    let mut unbound_stmt = valid_t1_nat;
    unbound_stmt.consumer_stmt_bound = 0;
    vectors.push(("consumer_stmt_bound 0 -> 8", unbound_stmt, 8));

    let mut unfrozen_dossier = valid_t1_nat;
    unfrozen_dossier.dossier_frozen_flag = 0;
    vectors.push(("dossier_frozen_flag 0 -> 8", unfrozen_dossier, 8));

    // Errors 9..=14: zero 4-layer & pilot-profile digests
    let mut zero_spec = valid_t1_nat;
    zero_spec.spec_id = [0u8; 32];
    vectors.push(("zero spec_id -> 9", zero_spec, 9));

    let mut zero_contract = valid_t1_nat;
    zero_contract.contract_id = [0u8; 32];
    vectors.push(("zero contract_id -> 10", zero_contract, 10));

    let mut zero_abi = valid_t1_nat;
    zero_abi.abi_id = [0u8; 32];
    vectors.push(("zero abi_id -> 11", zero_abi, 11));

    let mut zero_impl = valid_t1_nat;
    zero_impl.impl_cert_blake3 = [0u8; 32];
    vectors.push(("zero impl_cert_blake3 -> 12", zero_impl, 12));

    let mut zero_art = valid_t1_nat;
    zero_art.artifact_blake3 = [0u8; 32];
    vectors.push(("zero artifact_blake3 -> 13", zero_art, 13));

    let mut zero_core_sem = valid_t1_nat;
    zero_core_sem.core_sem_id = [0u8; 32];
    vectors.push(("zero core_sem_id -> 13", zero_core_sem, 13));

    let mut zero_tgt_sem = valid_t1_nat;
    zero_tgt_sem.target_sem_id = [0u8; 32];
    vectors.push(("zero target_sem_id -> 14", zero_tgt_sem, 14));

    let mut zero_chk = valid_t1_nat;
    zero_chk.checker_id = [0u8; 32];
    vectors.push(("zero checker_id -> 14", zero_chk, 14));

    // Priority check: schema(2) overrides tier(4) and zero checker_id(14)
    let mut prio = valid_t1_nat;
    prio.schema_version = 9;
    prio.verification_tier = 9;
    prio.checker_id = [0u8; 32];
    vectors.push(("priority schema(2) > tier(4) > checker(14)", prio, 2));

    for (label, input, expected_status) in &vectors {
        let ref_out = reference_pilot_binding_gate(input, 320);
        assert_eq!(
            ref_out.status, *expected_status,
            "reference PilotBindingGate sanity: {label}"
        );
        let live_out = registry
            .dispatch_stage1_pilot_binding_gate(port, input)
            .unwrap_or_else(|e| panic!("live PilotBindingGate dispatch failed ({label}): {e}"));
        assert_eq!(
            live_out, ref_out,
            "PilotBindingGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw in_len boundary tests (< 320, negative, > 512 -> 1; 512 -> 0)
    let valid_frame = encode_stage1_pilot_binding(&valid_t1_nat);
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("in_len 319 -> 1", 319, 1, 0, 0, 0),
        ("in_len -1 -> 1", -1, 1, 0, 0, 0),
        ("in_len 513 -> 1", 513, 1, 0, 0, 0),
        (
            "in_len 512 -> 0",
            512,
            0,
            u64::from(STAGE1_PILOT_TIER_T1_NATIVE_BYTES),
            u64::from(STAGE1_PILOT_ISA_X86_64),
            u64::from(STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE),
        ),
    ];
    for &(label, in_len, exp_rc, exp_tier, exp_isa, exp_mask) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..320].copy_from_slice(&valid_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::PilotBindingGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw PilotBindingGate call ({label}): {e}"));
        assert_eq!(rc, exp_rc, "raw PilotBindingGate status mismatch ({label})");
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B verification_tier")),
            exp_tier,
            "raw PilotBindingGate verification_tier mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B host_isa_wire_id")),
            exp_isa,
            "raw PilotBindingGate host_isa_wire_id mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B required_residual_mask")),
            exp_mask,
            "raw PilotBindingGate required_residual_mask mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_os_roles_input(consumes_permit: bool, has_dma: bool) -> Stage1OsRolesInput {
    Stage1OsRolesInput {
        role_schema_v2: STAGE1_OS_ROLES_SCHEMA_V2,
        buf_param_count: 2,
        scalar_param_count: 2,
        buffers_first_flag: 1,
        world_in_count: 1,
        world_out_count: 1,
        world_alias_flags: 0,
        dma_typestate_flags: if has_dma {
            STAGE1_OS_ROLES_DMA_VOLATILE_BIT | STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT
        } else {
            0
        },
        raw_ptr_escape_count: 0,
        heap_alloc_flag: 0,
        frame_bytes: 512,
        callee_count: 4,
        call_depth: 2,
        permit_linear_flags: if consumes_permit {
            STAGE1_OS_ROLES_PERMIT_CONSUMES_BIT | STAGE1_OS_ROLES_PERMIT_AUTHORITY_BOUND_BIT
        } else {
            0
        },
        defined_mask: 0x00FF,
        read_mask: 0x003F,
        init_param_mask: 0x000F,
        sw_import_id: [0x11u8; 32],
        prog_merkle_blake3: [0x22u8; 32],
        contract_blake3: [0x33u8; 32],
        effects_blake3: [0x44u8; 32],
        authority_import_id: if consumes_permit {
            [0x55u8; 32]
        } else {
            [0u8; 32]
        },
    }
}

fn reference_os_roles_gate(input: &Stage1OsRolesInput, in_len: i64) -> Stage1OsRolesSummary {
    let fail = |status: i64| Stage1OsRolesSummary {
        status,
        total_arity: 0,
        callee_count: 0,
        defined_mask: 0,
    };
    let in_len_u = u64::from_le_bytes(in_len.to_le_bytes());
    if !(256..=512).contains(&in_len_u) {
        return fail(1);
    }
    if input.role_schema_v2 != STAGE1_OS_ROLES_SCHEMA_V2 {
        return fail(2);
    }
    let total_arity = u64::from(input.buf_param_count) + u64::from(input.scalar_param_count);
    if input.buf_param_count == 0
        || total_arity > u64::from(STAGE1_OS_ROLES_MAX_ARITY)
        || input.buffers_first_flag != 1
    {
        return fail(3);
    }
    if input.world_in_count != 1 || input.world_out_count != 1 || input.world_alias_flags != 0 {
        return fail(4);
    }
    let dma_unk = input.dma_typestate_flags > STAGE1_OS_ROLES_DMA_VALID_MASK;
    let dma_df = (input.dma_typestate_flags & STAGE1_OS_ROLES_DMA_DOUBLE_FETCH_BIT) != 0;
    let dma_vol = (input.dma_typestate_flags & STAGE1_OS_ROLES_DMA_VOLATILE_BIT) != 0;
    let dma_val = (input.dma_typestate_flags & STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT) != 0;
    if dma_unk || dma_df || (dma_vol && !dma_val) {
        return fail(5);
    }
    if input.raw_ptr_escape_count != 0 || input.heap_alloc_flag != 0 {
        return fail(6);
    }
    if input.frame_bytes > STAGE1_OS_ROLES_MAX_FRAME_BYTES || (input.frame_bytes & 15) != 0 {
        return fail(7);
    }
    if input.callee_count > STAGE1_OS_ROLES_MAX_CALLEE_COUNT
        || input.call_depth > STAGE1_OS_ROLES_MAX_CALL_DEPTH
    {
        return fail(8);
    }
    let perm_unk = input.permit_linear_flags > STAGE1_OS_ROLES_PERMIT_VALID_MASK;
    let perm_forg = (input.permit_linear_flags & STAGE1_OS_ROLES_PERMIT_REUSED_FORGED_BIT) != 0;
    let perm_cons = (input.permit_linear_flags & STAGE1_OS_ROLES_PERMIT_CONSUMES_BIT) != 0;
    let perm_auth = (input.permit_linear_flags & STAGE1_OS_ROLES_PERMIT_AUTHORITY_BOUND_BIT) != 0;
    if perm_unk
        || perm_forg
        || (perm_cons && (!perm_auth || input.authority_import_id == [0u8; 32]))
    {
        return fail(9);
    }
    if input.defined_mask == 0
        || input.init_param_mask == 0
        || (input.init_param_mask & input.defined_mask) != input.init_param_mask
        || (input.read_mask & input.defined_mask) != input.read_mask
    {
        return fail(10);
    }
    if input.sw_import_id == [0u8; 32] {
        return fail(11);
    }
    if input.prog_merkle_blake3 == [0u8; 32] {
        return fail(12);
    }
    if input.contract_blake3 == [0u8; 32] {
        return fail(13);
    }
    if input.effects_blake3 == [0u8; 32] {
        return fail(14);
    }
    Stage1OsRolesSummary {
        status: 0,
        total_arity,
        callee_count: u64::from(input.callee_count),
        defined_mask: input.defined_mask,
    }
}

fn verify_all_os_roles_gate_vectors(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &NativeX86Stage1Port,
) -> usize {
    let valid_full = valid_os_roles_input(true, true);
    let valid_pure = valid_os_roles_input(false, false);

    let mut vectors: Vec<(&str, Stage1OsRolesInput, i64)> = vec![
        ("valid permit+DMA 4-arg os_roles", valid_full, 0),
        ("valid pure leaf no-permit no-DMA", valid_pure, 0),
    ];

    let mut valid_min = valid_pure;
    valid_min.buf_param_count = 1;
    valid_min.scalar_param_count = 0;
    valid_min.frame_bytes = 0;
    valid_min.callee_count = 0;
    valid_min.call_depth = 0;
    valid_min.defined_mask = 0x01;
    valid_min.read_mask = 0x00;
    valid_min.init_param_mask = 0x01;
    vectors.push(("valid minimum arity=1 frame=0 leaf", valid_min, 0));

    let mut valid_max = valid_full;
    valid_max.frame_bytes = STAGE1_OS_ROLES_MAX_FRAME_BYTES;
    valid_max.callee_count = STAGE1_OS_ROLES_MAX_CALLEE_COUNT;
    valid_max.call_depth = STAGE1_OS_ROLES_MAX_CALL_DEPTH;
    valid_max.defined_mask = u64::MAX;
    valid_max.read_mask = u64::MAX;
    valid_max.init_param_mask = 0x000F;
    let mut hi_dig = [0u8; 32];
    hi_dig[31] = 0x80;
    valid_max.sw_import_id = hi_dig;
    valid_max.authority_import_id = hi_dig;
    vectors.push(("valid exact max frame/callees/depth/masks", valid_max, 0));

    let mut valid_copy_only = valid_pure;
    valid_copy_only.dma_typestate_flags = STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT;
    vectors.push((
        "valid copy-out bit without volatile bit",
        valid_copy_only,
        0,
    ));

    // Error 2: bad role_schema_v2
    let mut bad_v1 = valid_full;
    bad_v1.role_schema_v2 = 1;
    vectors.push(("legacy v1 role schema -> 2", bad_v1, 2));

    let mut bad_v3 = valid_full;
    bad_v3.role_schema_v2 = 3;
    vectors.push(("unknown v3 role schema -> 2", bad_v3, 2));

    // Error 3: buffers-first ABI arity violations
    let mut zero_buf = valid_full;
    zero_buf.buf_param_count = 0;
    vectors.push(("buf_param_count 0 -> 3", zero_buf, 3));

    let mut arity5 = valid_full;
    arity5.buf_param_count = 3;
    arity5.scalar_param_count = 2;
    vectors.push(("total arity 5 > 4 -> 3", arity5, 3));

    let mut scalar_before_buf = valid_full;
    scalar_before_buf.buffers_first_flag = 0;
    vectors.push(("buffers_first_flag 0 -> 3", scalar_before_buf, 3));

    // Error 4: linear World ownership violations
    let mut world_in0 = valid_full;
    world_in0.world_in_count = 0;
    vectors.push(("missing World input -> 4", world_in0, 4));

    let mut world_in2 = valid_full;
    world_in2.world_in_count = 2;
    vectors.push(("duplicated World input -> 4", world_in2, 4));

    let mut world_drop = valid_full;
    world_drop.world_out_count = 0;
    vectors.push(("dropped World output -> 4", world_drop, 4));

    let mut world_dup = valid_full;
    world_dup.world_out_count = 2;
    vectors.push(("duplicated World output -> 4", world_dup, 4));

    let mut world_alias = valid_full;
    world_alias.world_alias_flags = 1;
    vectors.push(("aliased World -> 4", world_alias, 4));

    // Error 5: volatile/DMA typestate violations
    let mut dma_unval = valid_full;
    dma_unval.dma_typestate_flags = STAGE1_OS_ROLES_DMA_VOLATILE_BIT;
    vectors.push(("volatile DMA without copy-out validate -> 5", dma_unval, 5));

    let mut dma_df = valid_full;
    dma_df.dma_typestate_flags = STAGE1_OS_ROLES_DMA_VOLATILE_BIT
        | STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT
        | STAGE1_OS_ROLES_DMA_DOUBLE_FETCH_BIT;
    vectors.push(("DMA double-fetch detected -> 5", dma_df, 5));

    let mut dma_unk = valid_full;
    dma_unk.dma_typestate_flags = 0x08;
    vectors.push(("unknown DMA typestate bit 0x08 -> 5", dma_unk, 5));

    // Error 6: raw-pointer escapes or hot-path heap allocation
    let mut raw_ptr = valid_full;
    raw_ptr.raw_ptr_escape_count = 1;
    vectors.push(("raw pointer escape count 1 -> 6", raw_ptr, 6));

    let mut heap_alloc = valid_full;
    heap_alloc.heap_alloc_flag = 1;
    vectors.push(("hot-path heap_alloc_flag 1 -> 6", heap_alloc, 6));

    // Error 7: frame_bytes OOB or misaligned
    let mut big_frame = valid_full;
    big_frame.frame_bytes = STAGE1_OS_ROLES_MAX_FRAME_BYTES + 16;
    vectors.push(("frame_bytes > 64 KiB -> 7", big_frame, 7));

    let mut unalign_frame = valid_full;
    unalign_frame.frame_bytes = 520;
    vectors.push(("unaligned frame_bytes mod 16 -> 7", unalign_frame, 7));

    // Error 8: callee_count or call_depth OOB
    let mut oob_callees = valid_full;
    oob_callees.callee_count = STAGE1_OS_ROLES_MAX_CALLEE_COUNT + 1;
    vectors.push(("callee_count > 32 -> 8", oob_callees, 8));

    let mut oob_depth = valid_full;
    oob_depth.call_depth = STAGE1_OS_ROLES_MAX_CALL_DEPTH + 1;
    vectors.push(("call_depth > 16 -> 8", oob_depth, 8));

    // Error 9: linear permit & authority binding violations
    let mut perm_no_auth = valid_full;
    perm_no_auth.permit_linear_flags = STAGE1_OS_ROLES_PERMIT_CONSUMES_BIT;
    vectors.push((
        "consumes permit without authority_bound bit -> 9",
        perm_no_auth,
        9,
    ));

    let mut perm_zero_auth_id = valid_full;
    perm_zero_auth_id.authority_import_id = [0u8; 32];
    vectors.push((
        "consumes permit with zero authority_import_id -> 9",
        perm_zero_auth_id,
        9,
    ));

    let mut perm_reused = valid_full;
    perm_reused.permit_linear_flags |= STAGE1_OS_ROLES_PERMIT_REUSED_FORGED_BIT;
    vectors.push(("permit reused/forged bit -> 9", perm_reused, 9));

    let mut perm_unk = valid_full;
    perm_unk.permit_linear_flags = 0x08;
    vectors.push(("unknown permit flag bit 0x08 -> 9", perm_unk, 9));

    // Error 10: definite-assignment bitmask violations
    let mut zero_def = valid_full;
    zero_def.defined_mask = 0;
    vectors.push(("zero defined_mask -> 10", zero_def, 10));

    let mut zero_init = valid_full;
    zero_init.init_param_mask = 0;
    vectors.push(("zero init_param_mask -> 10", zero_init, 10));

    let mut init_not_def = valid_full;
    init_not_def.init_param_mask = 0x0100;
    vectors.push((
        "init_param_mask not subset of defined_mask -> 10",
        init_not_def,
        10,
    ));

    let mut read_undef = valid_full;
    read_undef.read_mask = 0x0100;
    vectors.push(("read of undefined SSA slot -> 10", read_undef, 10));

    // Errors 11..=14: zero v2 SwImportId custody digests
    let mut zero_sw = valid_full;
    zero_sw.sw_import_id = [0u8; 32];
    vectors.push(("zero sw_import_id -> 11", zero_sw, 11));

    let mut zero_pm = valid_full;
    zero_pm.prog_merkle_blake3 = [0u8; 32];
    vectors.push(("zero prog_merkle_blake3 -> 12", zero_pm, 12));

    let mut zero_ct = valid_full;
    zero_ct.contract_blake3 = [0u8; 32];
    vectors.push(("zero contract_blake3 -> 13", zero_ct, 13));

    let mut zero_ef = valid_full;
    zero_ef.effects_blake3 = [0u8; 32];
    vectors.push(("zero effects_blake3 -> 14", zero_ef, 14));

    // Priority check: schema(2) overrides raw_ptr(6) and zero effects(14)
    let mut prio = valid_full;
    prio.role_schema_v2 = 99;
    prio.raw_ptr_escape_count = 3;
    prio.effects_blake3 = [0u8; 32];
    vectors.push(("priority schema(2) > raw_ptr(6) > effects(14)", prio, 2));

    for (label, input, expected_status) in &vectors {
        let ref_out = reference_os_roles_gate(input, 256);
        assert_eq!(
            ref_out.status, *expected_status,
            "reference OsRolesGate sanity: {label}"
        );
        let live_out = registry
            .dispatch_stage1_os_roles_gate(port, input)
            .unwrap_or_else(|e| panic!("live OsRolesGate dispatch failed ({label}): {e}"));
        assert_eq!(
            live_out, ref_out,
            "OsRolesGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw in_len boundary tests (< 256, negative, > 512 -> 1; 512 -> 0)
    let valid_frame = encode_stage1_os_roles(&valid_full);
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("in_len 255 -> 1", 255, 1, 0, 0, 0),
        ("in_len -1 -> 1", -1, 1, 0, 0, 0),
        ("in_len 513 -> 1", 513, 1, 0, 0, 0),
        ("in_len 512 -> 0", 512, 0, 4, 4, 0x00FF),
    ];
    for &(label, in_len, exp_rc, exp_arity, exp_callees, exp_def_mask) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..256].copy_from_slice(&valid_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::OsRolesGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw OsRolesGate call ({label}): {e}"));
        assert_eq!(rc, exp_rc, "raw OsRolesGate status mismatch ({label})");
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B total_arity")),
            exp_arity,
            "raw OsRolesGate total_arity mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B callee_count")),
            exp_callees,
            "raw OsRolesGate callee_count mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B defined_mask")),
            exp_def_mask,
            "raw OsRolesGate defined_mask mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_claim_registry_input(with_deps: bool, zero_smt: bool) -> Stage1ClaimRegistryInput {
    Stage1ClaimRegistryInput {
        registry_schema_v2: STAGE1_CLAIM_REGISTRY_SCHEMA_V2,
        claim_kind_tag: STAGE1_CLAIM_KIND_BYTE_REFINEMENT,
        old_version: 2,
        new_version: 3,
        old_provenance_rank: STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED,
        new_provenance_rank: STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED,
        dep_min_provenance_rank: STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED,
        dag_flags: 0,
        node_topo_rank: if with_deps { 12 } else { 0 },
        max_dep_topo_rank: if with_deps { 9 } else { 0 },
        dep_count: if with_deps { 4 } else { 0 },
        total_node_count: 32,
        dag_depth: if with_deps { 5 } else { 0 },
        vermilion_flags: if zero_smt {
            STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT | STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT
        } else {
            STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT
        },
        vermilion_total_obligations: 5_477,
        vermilion_passed_obligations: 5_477,
        vermilion_zero_smt_modules: if zero_smt { 61 } else { 0 },
        claim_id: [0x11u8; 32],
        spec_id: [0x22u8; 32],
        contract_id: [0x33u8; 32],
        artifact_blake3: [0x44u8; 32],
        dep_closure_blake3: if with_deps { [0x55u8; 32] } else { [0u8; 32] },
    }
}

fn reference_claim_registry_gate(
    input: &Stage1ClaimRegistryInput,
    in_len: i64,
) -> Stage1ClaimRegistrySummary {
    let fail = |status: i64| Stage1ClaimRegistrySummary {
        status,
        total_node_count: 0,
        dep_count: 0,
        vermilion_passed_obligations: 0,
    };
    let in_len_u = u64::from_le_bytes(in_len.to_le_bytes());
    if !(256..=512).contains(&in_len_u) {
        return fail(1);
    }
    if input.registry_schema_v2 != STAGE1_CLAIM_REGISTRY_SCHEMA_V2
        || !(1..=5).contains(&input.claim_kind_tag)
    {
        return fail(2);
    }
    if input.old_version == 0
        || input.new_version < input.old_version
        || input.new_version > STAGE1_CLAIM_MAX_VERSION
    {
        return fail(3);
    }
    if !(1..=3).contains(&input.old_provenance_rank)
        || !(1..=3).contains(&input.new_provenance_rank)
        || !(1..=3).contains(&input.dep_min_provenance_rank)
        || input.new_provenance_rank < input.old_provenance_rank
        || input.new_provenance_rank > input.dep_min_provenance_rank
    {
        return fail(4);
    }
    if input.dag_flags != 0 {
        return fail(5);
    }
    if input.node_topo_rank >= input.total_node_count
        || (input.dep_count > 0 && input.max_dep_topo_rank >= input.node_topo_rank)
    {
        return fail(6);
    }
    if input.total_node_count == 0
        || input.total_node_count > STAGE1_CLAIM_MAX_NODES
        || input.dep_count > STAGE1_CLAIM_MAX_DEPS
        || input.dep_count >= input.total_node_count
        || input.dag_depth > STAGE1_CLAIM_MAX_DAG_DEPTH
        || input.dag_depth > input.total_node_count
    {
        return fail(7);
    }
    let zero_smt = (input.vermilion_flags & STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT) != 0;
    let z3_invoked = (input.vermilion_flags & STAGE1_CLAIM_VERMILION_Z3_INVOKED_BIT) != 0;
    let all_ver = (input.vermilion_flags & STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT) != 0;
    if input.vermilion_flags > STAGE1_CLAIM_VERMILION_VALID_MASK
        || !all_ver
        || input.vermilion_zero_smt_modules > u64::from(STAGE1_CLAIM_MAX_NODES)
        || (zero_smt && (z3_invoked || input.vermilion_zero_smt_modules == 0))
    {
        return fail(8);
    }
    if input.vermilion_total_obligations == 0
        || input.vermilion_total_obligations > STAGE1_CLAIM_MAX_OBLIGATIONS
        || input.vermilion_passed_obligations != input.vermilion_total_obligations
    {
        return fail(9);
    }
    if input.claim_id == [0u8; 32] {
        return fail(10);
    }
    if input.spec_id == [0u8; 32] {
        return fail(11);
    }
    if input.contract_id == [0u8; 32] {
        return fail(12);
    }
    if input.artifact_blake3 == [0u8; 32] {
        return fail(13);
    }
    if input.dep_count > 0 && input.dep_closure_blake3 == [0u8; 32] {
        return fail(14);
    }
    Stage1ClaimRegistrySummary {
        status: 0,
        total_node_count: u64::from(input.total_node_count),
        dep_count: u64::from(input.dep_count),
        vermilion_passed_obligations: input.vermilion_passed_obligations,
    }
}

fn verify_all_claim_registry_gate_vectors(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &NativeX86Stage1Port,
) -> usize {
    let valid_full = valid_claim_registry_input(true, true);
    let mut vectors: Vec<(&'static str, Stage1ClaimRegistryInput, i64)> = vec![
        ("valid with deps + zero-SMT", valid_full, 0),
        (
            "valid root node without deps (zero dep_closure allowed)",
            valid_claim_registry_input(false, true),
            0,
        ),
        (
            "valid non-zero-SMT with Z3 invoked",
            Stage1ClaimRegistryInput {
                vermilion_flags: STAGE1_CLAIM_VERMILION_Z3_INVOKED_BIT
                    | STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT,
                vermilion_zero_smt_modules: 0,
                ..valid_claim_registry_input(true, false)
            },
            0,
        ),
        (
            "valid ModelTheorem provenance upgrade ObservedOnly -> Assumed",
            Stage1ClaimRegistryInput {
                claim_kind_tag: STAGE1_CLAIM_KIND_MODEL_THEOREM,
                old_provenance_rank: STAGE1_CLAIM_PROV_OBSERVED_ONLY,
                new_provenance_rank: STAGE1_CLAIM_PROV_ASSUMED,
                dep_min_provenance_rank: STAGE1_CLAIM_PROV_ASSUMED,
                ..valid_full
            },
            0,
        ),
        (
            "valid max bounds (nodes=4096, deps=64, depth=64, ver=65535, obls=1M)",
            Stage1ClaimRegistryInput {
                claim_kind_tag: STAGE1_CLAIM_KIND_IMAGE_COMPOSITION,
                old_version: 1,
                new_version: STAGE1_CLAIM_MAX_VERSION,
                node_topo_rank: STAGE1_CLAIM_MAX_NODES - 1,
                max_dep_topo_rank: STAGE1_CLAIM_MAX_NODES - 2,
                dep_count: STAGE1_CLAIM_MAX_DEPS,
                total_node_count: STAGE1_CLAIM_MAX_NODES,
                dag_depth: STAGE1_CLAIM_MAX_DAG_DEPTH,
                vermilion_total_obligations: STAGE1_CLAIM_MAX_OBLIGATIONS,
                vermilion_passed_obligations: STAGE1_CLAIM_MAX_OBLIGATIONS,
                vermilion_zero_smt_modules: u64::from(STAGE1_CLAIM_MAX_NODES),
                ..valid_full
            },
            0,
        ),
        (
            "valid SourceProperty tag",
            Stage1ClaimRegistryInput {
                claim_kind_tag: STAGE1_CLAIM_KIND_SOURCE_PROPERTY,
                ..valid_full
            },
            0,
        ),
        (
            "valid ObservedRun tag with equal version",
            Stage1ClaimRegistryInput {
                claim_kind_tag: STAGE1_CLAIM_KIND_OBSERVED_RUN,
                old_version: 5,
                new_version: 5,
                ..valid_full
            },
            0,
        ),
    ];

    // Error 2: bad schema or claim_kind_tag
    let mut bad_schema = valid_full;
    bad_schema.registry_schema_v2 = 1;
    vectors.push(("bad registry_schema_v2=1 -> 2", bad_schema, 2));

    let mut kind_zero = valid_full;
    kind_zero.claim_kind_tag = 0;
    vectors.push(("claim_kind_tag=0 -> 2", kind_zero, 2));

    let mut kind_six = valid_full;
    kind_six.claim_kind_tag = 6;
    vectors.push(("claim_kind_tag=6 -> 2", kind_six, 2));

    // Error 3: version monotonicity
    let mut old_ver_zero = valid_full;
    old_ver_zero.old_version = 0;
    vectors.push(("old_version=0 -> 3", old_ver_zero, 3));

    let mut ver_regress = valid_full;
    ver_regress.old_version = 4;
    ver_regress.new_version = 3;
    vectors.push(("version regression 4 -> 3 -> 3", ver_regress, 3));

    let mut ver_max = valid_full;
    ver_max.new_version = STAGE1_CLAIM_MAX_VERSION + 1;
    vectors.push(("new_version > 65535 -> 3", ver_max, 3));

    // Error 4: provenance monotonicity / non-escalation
    let mut prov_down = valid_full;
    prov_down.old_provenance_rank = STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED;
    prov_down.new_provenance_rank = STAGE1_CLAIM_PROV_ASSUMED;
    vectors.push(("provenance downgrade 3 -> 2 -> 4", prov_down, 4));

    let mut prov_esc = valid_full;
    prov_esc.dep_min_provenance_rank = STAGE1_CLAIM_PROV_ASSUMED;
    prov_esc.new_provenance_rank = STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED;
    vectors.push(("provenance escalation above dep_min -> 4", prov_esc, 4));

    let mut prov_oob = valid_full;
    prov_oob.new_provenance_rank = 4;
    vectors.push(("provenance rank=4 OOB -> 4", prov_oob, 4));

    // Error 5: DAG flags
    let mut self_dep = valid_full;
    self_dep.dag_flags = STAGE1_CLAIM_DAG_SELF_DEP_BIT;
    vectors.push(("DAG self-dep flag -> 5", self_dep, 5));

    let mut cycle_flag = valid_full;
    cycle_flag.dag_flags = STAGE1_CLAIM_DAG_CYCLE_BIT;
    vectors.push(("DAG cycle flag -> 5", cycle_flag, 5));

    let mut missing_dep = valid_full;
    missing_dep.dag_flags = STAGE1_CLAIM_DAG_MISSING_DEP_BIT;
    vectors.push(("DAG missing-dep flag -> 5", missing_dep, 5));

    // Error 6: topological order
    let mut rank_oob = valid_full;
    rank_oob.node_topo_rank = rank_oob.total_node_count;
    vectors.push(("node_topo_rank >= total_node_count -> 6", rank_oob, 6));

    let mut dep_rank_eq = valid_full;
    dep_rank_eq.max_dep_topo_rank = dep_rank_eq.node_topo_rank;
    vectors.push(("max_dep_topo_rank == node_topo_rank -> 6", dep_rank_eq, 6));

    let mut dep_rank_gt = valid_full;
    dep_rank_gt.max_dep_topo_rank = dep_rank_gt.node_topo_rank + 1;
    vectors.push(("max_dep_topo_rank > node_topo_rank -> 6", dep_rank_gt, 6));

    // Error 7: bounded dep/node/depth counts
    let mut nodes_gt = valid_full;
    nodes_gt.total_node_count = STAGE1_CLAIM_MAX_NODES + 1;
    vectors.push(("total_node_count > 4096 -> 7", nodes_gt, 7));

    let mut deps_gt = valid_full;
    deps_gt.total_node_count = 100;
    deps_gt.node_topo_rank = 99;
    deps_gt.max_dep_topo_rank = 50;
    deps_gt.dep_count = STAGE1_CLAIM_MAX_DEPS + 1;
    vectors.push(("dep_count > 64 -> 7", deps_gt, 7));

    let mut deps_ge_nodes = valid_full;
    deps_ge_nodes.total_node_count = 16;
    deps_ge_nodes.node_topo_rank = 15;
    deps_ge_nodes.max_dep_topo_rank = 14;
    deps_ge_nodes.dep_count = 16;
    vectors.push(("dep_count >= total_node_count -> 7", deps_ge_nodes, 7));

    let mut depth_gt = valid_full;
    depth_gt.total_node_count = 128;
    depth_gt.dag_depth = STAGE1_CLAIM_MAX_DAG_DEPTH + 1;
    vectors.push(("dag_depth > 64 -> 7", depth_gt, 7));

    let mut depth_gt_nodes = valid_full;
    depth_gt_nodes.dag_depth = depth_gt_nodes.total_node_count + 1;
    vectors.push(("dag_depth > total_node_count -> 7", depth_gt_nodes, 7));

    // Error 8: Vermilion zero-SMT discharge boundary
    let mut vf_unk = valid_full;
    vf_unk.vermilion_flags = 0x08 | STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT;
    vectors.push(("unknown vermilion flag 0x08 -> 8", vf_unk, 8));

    let mut vf_unver = valid_full;
    vf_unver.vermilion_flags = STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT;
    vectors.push(("missing ALL_OBLIGATIONS_VERIFIED -> 8", vf_unver, 8));

    let mut vf_z3_conflict = valid_full;
    vf_z3_conflict.vermilion_flags = STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT
        | STAGE1_CLAIM_VERMILION_Z3_INVOKED_BIT
        | STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT;
    vectors.push((
        "ZERO_SMT_CLAIMED + Z3_INVOKED conflict -> 8",
        vf_z3_conflict,
        8,
    ));

    let mut vf_zero_mods = valid_full;
    vf_zero_mods.vermilion_zero_smt_modules = 0;
    vectors.push((
        "ZERO_SMT_CLAIMED with 0 zero-SMT modules -> 8",
        vf_zero_mods,
        8,
    ));

    let mut vf_mods_oob = valid_full;
    vf_mods_oob.vermilion_zero_smt_modules = u64::from(STAGE1_CLAIM_MAX_NODES) + 1;
    vectors.push(("vermilion_zero_smt_modules > 4096 -> 8", vf_mods_oob, 8));

    // Error 9: Vermilion obligation counts
    let mut obl_zero = valid_full;
    obl_zero.vermilion_total_obligations = 0;
    obl_zero.vermilion_passed_obligations = 0;
    vectors.push(("zero vermilion_total_obligations -> 9", obl_zero, 9));

    let mut obl_oob = valid_full;
    obl_oob.vermilion_total_obligations = STAGE1_CLAIM_MAX_OBLIGATIONS + 1;
    obl_oob.vermilion_passed_obligations = STAGE1_CLAIM_MAX_OBLIGATIONS + 1;
    vectors.push(("vermilion_total_obligations > 1M -> 9", obl_oob, 9));

    let mut obl_miss = valid_full;
    obl_miss.vermilion_passed_obligations = obl_miss.vermilion_total_obligations - 1;
    vectors.push(("passed_obligations != total_obligations -> 9", obl_miss, 9));

    // Errors 10..=14: 4-layer digests + dep_closure_blake3
    let mut zero_claim = valid_full;
    zero_claim.claim_id = [0u8; 32];
    vectors.push(("zero claim_id -> 10", zero_claim, 10));

    let mut zero_spec = valid_full;
    zero_spec.spec_id = [0u8; 32];
    vectors.push(("zero spec_id -> 11", zero_spec, 11));

    let mut zero_contract = valid_full;
    zero_contract.contract_id = [0u8; 32];
    vectors.push(("zero contract_id -> 12", zero_contract, 12));

    let mut zero_art = valid_full;
    zero_art.artifact_blake3 = [0u8; 32];
    vectors.push(("zero artifact_blake3 -> 13", zero_art, 13));

    let mut zero_dep_cl = valid_full;
    zero_dep_cl.dep_closure_blake3 = [0u8; 32];
    vectors.push((
        "zero dep_closure_blake3 with deps > 0 -> 14",
        zero_dep_cl,
        14,
    ));

    // Priority check: schema(2) > dag_flags(5) > dep_closure(14)
    let mut prio = valid_full;
    prio.registry_schema_v2 = 99;
    prio.dag_flags = STAGE1_CLAIM_DAG_CYCLE_BIT;
    prio.dep_closure_blake3 = [0u8; 32];
    vectors.push((
        "priority schema(2) > dag_flags(5) > dep_closure(14)",
        prio,
        2,
    ));

    for (label, input, expected_status) in &vectors {
        let ref_out = reference_claim_registry_gate(input, 256);
        assert_eq!(
            ref_out.status, *expected_status,
            "reference ClaimRegistryGate sanity: {label}"
        );
        let live_out = registry
            .dispatch_stage1_claim_registry_gate(port, input)
            .unwrap_or_else(|e| panic!("live ClaimRegistryGate dispatch failed ({label}): {e}"));
        assert_eq!(
            live_out, ref_out,
            "ClaimRegistryGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw in_len boundary tests (< 256, negative, > 512 -> 1; 512 -> 0)
    let valid_frame = encode_stage1_claim_registry(&valid_full);
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("in_len 255 -> 1", 255, 1, 0, 0, 0),
        ("in_len -1 -> 1", -1, 1, 0, 0, 0),
        ("in_len 513 -> 1", 513, 1, 0, 0, 0),
        ("in_len 512 -> 0", 512, 0, 32, 4, 5_477),
    ];
    for &(label, in_len, exp_rc, exp_nodes, exp_deps, exp_obls) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..256].copy_from_slice(&valid_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::ClaimRegistryGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw ClaimRegistryGate call ({label}): {e}"));
        assert_eq!(
            rc, exp_rc,
            "raw ClaimRegistryGate status mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B total_node_count")),
            exp_nodes,
            "raw ClaimRegistryGate total_node_count mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B dep_count")),
            exp_deps,
            "raw ClaimRegistryGate dep_count mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(
                out[16..24]
                    .try_into()
                    .expect("8B vermilion_passed_obligations")
            ),
            exp_obls,
            "raw ClaimRegistryGate vermilion_passed_obligations mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

fn valid_binary_delta_input() -> Stage1BinaryDeltaInput {
    let base = [0xAAu8; 32];
    let uleb_hdr = 10u64;
    let slen = 128u64;
    let nlen = 256u64;
    let llen = 64u64;
    let elen = 1_024u64;
    let dlen = 512u64;
    let soff = STAGE1_BINARY_DELTA_HEADER_BYTES + uleb_hdr;
    let noff = soff + slen;
    let loff = noff + nlen;
    let eoff = loff + llen;
    let doff = eoff + elen;
    let total_wire = doff + dlen;
    Stage1BinaryDeltaInput {
        wire_magic: STAGE1_BINARY_DELTA_MAGIC_LE,
        wire_version: STAGE1_BINARY_DELTA_VERSION_V1,
        header_flags: 0,
        max_uleb_width: STAGE1_BINARY_DELTA_MAX_ULEB_WIDTH,
        strings_count: 128,
        names_count: 256,
        levels_count: 32,
        exprs_count: 1_024,
        decls_count: 16,
        max_recursion_depth: 64,
        header_len_bytes: STAGE1_BINARY_DELTA_HEADER_BYTES,
        total_wire_bytes: total_wire,
        declared_payload_len: total_wire - STAGE1_BINARY_DELTA_HEADER_BYTES,
        strings_off: soff,
        strings_len: slen,
        names_off: noff,
        names_len: nlen,
        levels_off: loff,
        levels_len: llen,
        exprs_off: eoff,
        exprs_len: elen,
        decls_off: doff,
        decls_len: dlen,
        uleb_header_bytes: uleb_hdr,
        base_closure_blake3: base,
        expected_base_closure: base,
        payload_blake3: [0xBBu8; 32],
    }
}

fn reference_binary_delta_gate(
    input: &Stage1BinaryDeltaInput,
    in_len: i64,
) -> Stage1BinaryDeltaSummary {
    let fail = |status: i64| Stage1BinaryDeltaSummary {
        status,
        decls_count: 0,
        total_table_entries: 0,
        declared_payload_len: 0,
    };
    let in_len_u = u64::from_le_bytes(in_len.to_le_bytes());
    if !(256..=512).contains(&in_len_u) {
        return fail(1);
    }
    if input.wire_magic != STAGE1_BINARY_DELTA_MAGIC_LE
        || input.wire_version != STAGE1_BINARY_DELTA_VERSION_V1
        || input.header_flags != 0
    {
        return fail(2);
    }
    if !(1..=STAGE1_BINARY_DELTA_MAX_ULEB_WIDTH).contains(&input.max_uleb_width)
        || !(STAGE1_BINARY_DELTA_MIN_ULEB_HDR_BYTES..=STAGE1_BINARY_DELTA_MAX_ULEB_HDR_BYTES)
            .contains(&input.uleb_header_bytes)
    {
        return fail(3);
    }
    if input.strings_count > STAGE1_BINARY_DELTA_MAX_STRINGS
        || input.names_count > STAGE1_BINARY_DELTA_MAX_NAMES
    {
        return fail(4);
    }
    if input.levels_count > STAGE1_BINARY_DELTA_MAX_LEVELS
        || input.exprs_count > STAGE1_BINARY_DELTA_MAX_EXPRS
    {
        return fail(5);
    }
    if input.decls_count == 0
        || input.decls_count > STAGE1_BINARY_DELTA_MAX_DECLS
        || input.max_recursion_depth > STAGE1_BINARY_DELTA_MAX_RECURSION_DEPTH
    {
        return fail(6);
    }
    if input.header_len_bytes != STAGE1_BINARY_DELTA_HEADER_BYTES
        || input.total_wire_bytes < STAGE1_BINARY_DELTA_HEADER_BYTES
        || input.total_wire_bytes > STAGE1_BINARY_DELTA_MAX_WIRE_BYTES
    {
        return fail(7);
    }
    let tw = input.total_wire_bytes;
    if input.strings_off > tw
        || input.strings_len > tw
        || input.names_off > tw
        || input.names_len > tw
        || input.levels_off > tw
        || input.levels_len > tw
        || input.exprs_off > tw
        || input.exprs_len > tw
        || input.decls_off > tw
        || input.decls_len > tw
        || input.declared_payload_len > tw
    {
        return fail(8);
    }
    let hdr_plus_uleb = input.header_len_bytes + input.uleb_header_bytes;
    let str_end = input.strings_off + input.strings_len;
    let nam_end = input.names_off + input.names_len;
    let lvl_end = input.levels_off + input.levels_len;
    let exp_end = input.exprs_off + input.exprs_len;
    let dec_end = input.decls_off + input.decls_len;
    if input.strings_off < hdr_plus_uleb
        || input.names_off < str_end
        || input.levels_off < nam_end
        || input.exprs_off < lvl_end
        || input.decls_off < exp_end
        || dec_end > tw
    {
        return fail(9);
    }
    let sum_all = input.uleb_header_bytes
        + input.strings_len
        + input.names_len
        + input.levels_len
        + input.exprs_len
        + input.decls_len;
    if input.header_len_bytes + input.declared_payload_len != tw
        || sum_all != input.declared_payload_len
        || dec_end != tw
    {
        return fail(10);
    }
    if input.base_closure_blake3 == [0u8; 32] {
        return fail(11);
    }
    if input.expected_base_closure == [0u8; 32] {
        return fail(12);
    }
    if input.base_closure_blake3 != input.expected_base_closure {
        return fail(13);
    }
    if input.payload_blake3 == [0u8; 32] {
        return fail(14);
    }
    let total_entries = u64::from(input.strings_count)
        + u64::from(input.names_count)
        + u64::from(input.levels_count)
        + u64::from(input.exprs_count)
        + u64::from(input.decls_count);
    Stage1BinaryDeltaSummary {
        status: 0,
        decls_count: u64::from(input.decls_count),
        total_table_entries: total_entries,
        declared_payload_len: input.declared_payload_len,
    }
}

fn verify_all_binary_delta_gate_vectors(
    registry: &Stage1SelfHostedTcbRegistry,
    port: &NativeX86Stage1Port,
) -> usize {
    let valid_full = valid_binary_delta_input();
    let min_valid = Stage1BinaryDeltaInput {
        max_uleb_width: 1,
        strings_count: 0,
        names_count: 0,
        levels_count: 0,
        exprs_count: 0,
        decls_count: 1,
        max_recursion_depth: 0,
        total_wire_bytes: 96 + 5 + 16,
        declared_payload_len: 5 + 16,
        strings_off: 101,
        strings_len: 0,
        names_off: 101,
        names_len: 0,
        levels_off: 101,
        levels_len: 0,
        exprs_off: 101,
        exprs_len: 0,
        decls_off: 101,
        decls_len: 16,
        uleb_header_bytes: 5,
        ..valid_full
    };
    let max_counts_valid = Stage1BinaryDeltaInput {
        max_uleb_width: STAGE1_BINARY_DELTA_MAX_ULEB_WIDTH,
        strings_count: STAGE1_BINARY_DELTA_MAX_STRINGS,
        names_count: STAGE1_BINARY_DELTA_MAX_NAMES,
        levels_count: STAGE1_BINARY_DELTA_MAX_LEVELS,
        exprs_count: STAGE1_BINARY_DELTA_MAX_EXPRS,
        decls_count: STAGE1_BINARY_DELTA_MAX_DECLS,
        max_recursion_depth: STAGE1_BINARY_DELTA_MAX_RECURSION_DEPTH,
        total_wire_bytes: STAGE1_BINARY_DELTA_MAX_WIRE_BYTES,
        declared_payload_len: STAGE1_BINARY_DELTA_MAX_WIRE_BYTES - 96,
        strings_off: 96 + 25,
        strings_len: 1_000_000,
        names_off: 96 + 25 + 1_000_000,
        names_len: 2_000_000,
        levels_off: 96 + 25 + 3_000_000,
        levels_len: 1_000_000,
        exprs_off: 96 + 25 + 4_000_000,
        exprs_len: 8_000_000,
        decls_off: 96 + 25 + 12_000_000,
        decls_len: STAGE1_BINARY_DELTA_MAX_WIRE_BYTES - (96 + 25 + 12_000_000),
        uleb_header_bytes: STAGE1_BINARY_DELTA_MAX_ULEB_HDR_BYTES,
        ..valid_full
    };

    let mut vectors: Vec<(&'static str, Stage1BinaryDeltaInput, i64)> = vec![
        ("valid nominal NLD1 delta", valid_full, 0),
        ("valid minimal 1-decl empty-sections NLD1", min_valid, 0),
        ("valid max-bounds 16 MiB NLD1", max_counts_valid, 0),
    ];

    // Error 2: magic / version / header_flags
    let mut bad_magic = valid_full;
    bad_magic.wire_magic = 0x3044_4C4E; // "NLD0"
    vectors.push(("bad wire_magic NLD0 -> 2", bad_magic, 2));

    let mut bad_ver = valid_full;
    bad_ver.wire_version = 2;
    vectors.push(("bad wire_version=2 -> 2", bad_ver, 2));

    let mut bad_flags = valid_full;
    bad_flags.header_flags = 1;
    vectors.push(("non-zero header_flags=1 -> 2", bad_flags, 2));

    // Error 3: ULEB128 framing bounds
    let mut uleb_w0 = valid_full;
    uleb_w0.max_uleb_width = 0;
    vectors.push(("max_uleb_width=0 -> 3", uleb_w0, 3));

    let mut uleb_w6 = valid_full;
    uleb_w6.max_uleb_width = 6;
    vectors.push(("max_uleb_width=6 -> 3", uleb_w6, 3));

    let mut uleb_b4 = valid_full;
    uleb_b4.uleb_header_bytes = 4;
    vectors.push(("uleb_header_bytes=4 -> 3", uleb_b4, 3));

    let mut uleb_b26 = valid_full;
    uleb_b26.uleb_header_bytes = 26;
    vectors.push(("uleb_header_bytes=26 -> 3", uleb_b26, 3));

    // Error 4: strings / names bounds
    let mut str_oob = valid_full;
    str_oob.strings_count = STAGE1_BINARY_DELTA_MAX_STRINGS + 1;
    vectors.push(("strings_count > 250k -> 4", str_oob, 4));

    let mut nam_oob = valid_full;
    nam_oob.names_count = STAGE1_BINARY_DELTA_MAX_NAMES + 1;
    vectors.push(("names_count > 250k -> 4", nam_oob, 4));

    // Error 5: levels / exprs bounds
    let mut lvl_oob = valid_full;
    lvl_oob.levels_count = STAGE1_BINARY_DELTA_MAX_LEVELS + 1;
    vectors.push(("levels_count > 250k -> 5", lvl_oob, 5));

    let mut exp_oob = valid_full;
    exp_oob.exprs_count = STAGE1_BINARY_DELTA_MAX_EXPRS + 1;
    vectors.push(("exprs_count > 500k -> 5", exp_oob, 5));

    // Error 6: decls / recursion depth bounds
    let mut dec_zero = valid_full;
    dec_zero.decls_count = 0;
    vectors.push(("decls_count=0 -> 6", dec_zero, 6));

    let mut dec_oob = valid_full;
    dec_oob.decls_count = STAGE1_BINARY_DELTA_MAX_DECLS + 1;
    vectors.push(("decls_count > 50k -> 6", dec_oob, 6));

    let mut depth_oob = valid_full;
    depth_oob.max_recursion_depth = STAGE1_BINARY_DELTA_MAX_RECURSION_DEPTH + 1;
    vectors.push(("max_recursion_depth > 2048 -> 6", depth_oob, 6));

    // Error 7: header_len / total_wire_bytes bounds
    let mut bad_hdr = valid_full;
    bad_hdr.header_len_bytes = 64;
    vectors.push(("header_len_bytes=64 != 96 -> 7", bad_hdr, 7));

    let mut wire_short = valid_full;
    wire_short.total_wire_bytes = 95;
    vectors.push(("total_wire_bytes=95 < 96 -> 7", wire_short, 7));

    let mut wire_huge = valid_full;
    wire_huge.total_wire_bytes = STAGE1_BINARY_DELTA_MAX_WIRE_BYTES + 1;
    vectors.push(("total_wire_bytes > 16 MiB -> 7", wire_huge, 7));

    // Error 8: pre-add overflow guard (section off/len > total_wire_bytes)
    let mut off_gt_wire = valid_full;
    off_gt_wire.decls_off = valid_full.total_wire_bytes + 1;
    vectors.push(("decls_off > total_wire_bytes -> 8", off_gt_wire, 8));

    let mut len_gt_wire = valid_full;
    len_gt_wire.exprs_len = valid_full.total_wire_bytes + 1;
    vectors.push(("exprs_len > total_wire_bytes -> 8", len_gt_wire, 8));

    let mut pay_gt_wire = valid_full;
    pay_gt_wire.declared_payload_len = valid_full.total_wire_bytes + 1;
    vectors.push((
        "declared_payload_len > total_wire_bytes -> 8",
        pay_gt_wire,
        8,
    ));

    // Error 9: non-overlapping section offsets
    let mut ov_hdr = valid_full;
    ov_hdr.strings_off = STAGE1_BINARY_DELTA_HEADER_BYTES + valid_full.uleb_header_bytes - 1;
    vectors.push(("strings_off overlaps header+uleb -> 9", ov_hdr, 9));

    let mut ov_str_nam = valid_full;
    ov_str_nam.names_off = valid_full.strings_off + valid_full.strings_len - 1;
    vectors.push(("names_off overlaps strings -> 9", ov_str_nam, 9));

    let mut ov_nam_lvl = valid_full;
    ov_nam_lvl.levels_off = valid_full.names_off + valid_full.names_len - 1;
    vectors.push(("levels_off overlaps names -> 9", ov_nam_lvl, 9));

    let mut ov_lvl_exp = valid_full;
    ov_lvl_exp.exprs_off = valid_full.levels_off + valid_full.levels_len - 1;
    vectors.push(("exprs_off overlaps levels -> 9", ov_lvl_exp, 9));

    let mut ov_exp_dec = valid_full;
    ov_exp_dec.decls_off = valid_full.exprs_off + valid_full.exprs_len - 1;
    vectors.push(("decls_off overlaps exprs -> 9", ov_exp_dec, 9));

    let mut ov_end = valid_full;
    ov_end.decls_len += 1;
    vectors.push(("decls_off + decls_len > total_wire_bytes -> 9", ov_end, 9));

    // Error 10: exact payload length conservation (gap, trailing byte, declared mismatch)
    let mut trailing_byte = valid_full;
    trailing_byte.decls_len -= 1;
    vectors.push(("1 trailing unparsed wire byte -> 10", trailing_byte, 10));

    let mut gap_between = valid_full;
    gap_between.names_off += 4;
    gap_between.levels_off += 4;
    gap_between.exprs_off += 4;
    gap_between.decls_off += 4;
    gap_between.total_wire_bytes += 4;
    gap_between.declared_payload_len += 4;
    vectors.push((
        "4-byte unparsed gap between strings and names -> 10",
        gap_between,
        10,
    ));

    let mut decl_pay_bad = valid_full;
    decl_pay_bad.declared_payload_len -= 1;
    vectors.push((
        "declared_payload_len != total_wire - header -> 10",
        decl_pay_bad,
        10,
    ));

    // Errors 11..=14: base-closure BLAKE3 binding & payload digest
    let mut zero_base = valid_full;
    zero_base.base_closure_blake3 = [0u8; 32];
    vectors.push(("zero base_closure_blake3 -> 11", zero_base, 11));

    let mut zero_exp = valid_full;
    zero_exp.expected_base_closure = [0u8; 32];
    vectors.push(("zero expected_base_closure -> 12", zero_exp, 12));

    let mut mismatch_lo = valid_full;
    mismatch_lo.expected_base_closure[0] ^= 0x01;
    vectors.push(("1-bit base-closure mismatch byte 0 -> 13", mismatch_lo, 13));

    let mut mismatch_hi = valid_full;
    mismatch_hi.expected_base_closure[31] ^= 0x80;
    vectors.push(("1-bit base-closure mismatch byte 31 -> 13", mismatch_hi, 13));

    let mut zero_pay = valid_full;
    zero_pay.payload_blake3 = [0u8; 32];
    vectors.push(("zero payload_blake3 -> 14", zero_pay, 14));

    // Priority check: magic(2) > overlap(9) > payload_blake3(14)
    let mut prio = valid_full;
    prio.wire_magic = 0;
    prio.names_off = 0;
    prio.payload_blake3 = [0u8; 32];
    vectors.push(("priority magic(2) > overlap(9) > payload_hash(14)", prio, 2));

    for (label, input, expected_status) in &vectors {
        let ref_out = reference_binary_delta_gate(input, 256);
        assert_eq!(
            ref_out.status, *expected_status,
            "reference BinaryDeltaGate sanity: {label}"
        );
        let live_out = registry
            .dispatch_stage1_binary_delta_gate(port, input)
            .unwrap_or_else(|e| panic!("live BinaryDeltaGate dispatch failed ({label}): {e}"));
        assert_eq!(
            live_out, ref_out,
            "BinaryDeltaGate live silicon parity mismatch for `{label}`"
        );
    }

    // Raw in_len boundary tests (< 256, negative, > 512 -> 1; 512 -> 0)
    let valid_frame = encode_stage1_binary_delta(&valid_full);
    let raw_cases: &[(&str, i64, i64, u64, u64, u64)] = &[
        ("in_len 255 -> 1", 255, 1, 0, 0, 0),
        ("in_len -1 -> 1", -1, 1, 0, 0, 0),
        ("in_len 513 -> 1", 513, 1, 0, 0, 0),
        (
            "in_len 512 -> 0",
            512,
            0,
            16,
            128 + 256 + 32 + 1_024 + 16,
            valid_full.declared_payload_len,
        ),
    ];
    for &(label, in_len, exp_rc, exp_decls, exp_entries, exp_pay_len) in raw_cases {
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        inp[..256].copy_from_slice(&valid_frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len,
            arg: 0,
        };
        let rc = registry
            .execute_admitted_4arg(Stage1TcbRole::BinaryDeltaGate, port, &mut args)
            .unwrap_or_else(|e| panic!("raw BinaryDeltaGate call ({label}): {e}"));
        assert_eq!(rc, exp_rc, "raw BinaryDeltaGate status mismatch ({label})");
        assert_eq!(
            u64::from_le_bytes(out[0..8].try_into().expect("8B decls_count")),
            exp_decls,
            "raw BinaryDeltaGate decls_count mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[8..16].try_into().expect("8B total_table_entries")),
            exp_entries,
            "raw BinaryDeltaGate total_table_entries mismatch ({label})"
        );
        assert_eq!(
            u64::from_le_bytes(out[16..24].try_into().expect("8B declared_payload_len")),
            exp_pay_len,
            "raw BinaryDeltaGate declared_payload_len mismatch ({label})"
        );
    }

    vectors.len() + raw_cases.len()
}

#[test]
fn stage0_boots_and_executes_all_three_stage1_nssa_tcb_kernels_live() {
    let fx = Stage1CutoverFixture::get();
    let mut port = NativeX86Stage1Port::new(1024 * 1024);
    let mut registry = Stage1SelfHostedTcbRegistry::new();
    assert_eq!(registry.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert!(!registry.policy().allows_rust_fallback());

    // Stage-0 tamper control: swapping real x86-64 code against a proof for another kernel
    // MUST fail closed inside Stage 0 BEFORE any RX memory is allocated!
    let swapped_syms = [NpkgV3BuildSymbol {
        name: fx.cic_v1.symbol_name,
        exec_offset: 0,
        size_bytes: u32::try_from(fx.npkg_v3_hdr.exec_bytes.len()).expect("len u32"),
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: [0x61u8; 32],
        target_root: STAGE1_LEAN_TARGET_ROOT,
        nld1_bytes: &fx.cic_v1.nld1_bytes,
    }];
    let swapped_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [0x61u8; 32],
        contract_id: [0x62u8; 32],
        abi_id: [0x63u8; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &fx.npkg_v3_hdr.exec_bytes,
        payload_bytes: &fx.npkg_v3_hdr.exec_bytes,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &swapped_syms,
    })
    .expect("build swapped tamper .npkg v3");
    let swapped_auth = pinned_auth(&swapped_npkg);
    let (cic_stmts, cic_bindings) = fx.policy_maps(fx.cic_v1.symbol_name);
    let cic_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &cic_stmts,
        symbol_bindings: &cic_bindings,
        limits: fx.limits,
    };
    let tamper_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::CicPolicyGate,
        fx.cic_v1.symbol_name,
        &swapped_npkg,
        &swapped_auth,
        &cic_policy,
    )
    .expect_err("code-swapped Stage-1 kernel must fail closed in Stage 0");
    assert_eq!(tamper_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);
    assert_eq!(port.active_rx_region_count(), 0);

    // 1. Admit & RX-seal ALL 18 real `.nssa` Stage-1 TCB kernels through Stage 0 into ONE registry.
    let cic_handle = admit_packaged_kernel(fx, &mut port, &fx.cic_v1);
    let npkg_handle = admit_packaged_kernel(fx, &mut port, &fx.npkg_v3_hdr);
    let nld1_handle = admit_packaged_kernel(fx, &mut port, &fx.nld1_hdr);
    let lms_env_handle = admit_packaged_kernel(fx, &mut port, &fx.lms_env_v1);
    let nssa_definit_handle = admit_packaged_kernel(fx, &mut port, &fx.nssa_definit_v1);
    let elf_pvh_handle = admit_packaged_kernel(fx, &mut port, &fx.elf_pvh_v1);
    let wx_seal_handle = admit_packaged_kernel(fx, &mut port, &fx.wx_seal_v1);
    let manifest_pin_handle = admit_packaged_kernel(fx, &mut port, &fx.manifest_pin_v1);
    let linked_subsumption_handle = admit_packaged_kernel(fx, &mut port, &fx.linked_subsumption_v1);
    let option_b_custody_handle = admit_packaged_kernel(fx, &mut port, &fx.option_b_custody_v1);
    let resource_bound_handle = admit_packaged_kernel(fx, &mut port, &fx.resource_bound_v1);
    let sandbox_policy_handle = admit_packaged_kernel(fx, &mut port, &fx.sandbox_policy_v1);
    let wasm_t2_admit_handle = admit_packaged_kernel(fx, &mut port, &fx.wasm_t2_admit_v1);
    let receipt_quorum_handle = admit_packaged_kernel(fx, &mut port, &fx.receipt_quorum_v1);
    let pilot_binding_handle = admit_packaged_kernel(fx, &mut port, &fx.pilot_binding_v1);
    let os_roles_handle = admit_packaged_kernel(fx, &mut port, &fx.os_roles_v1);
    let claim_registry_handle = admit_packaged_kernel(fx, &mut port, &fx.claim_registry_v1);
    let binary_delta_handle = admit_packaged_kernel(fx, &mut port, &fx.binary_delta_v1);

    assert_eq!(cic_handle.symbol_size_bytes(), fx.cic_v1.exec_bytes.len());
    assert_eq!(
        npkg_handle.symbol_size_bytes(),
        fx.npkg_v3_hdr.exec_bytes.len()
    );
    assert_eq!(
        nld1_handle.symbol_size_bytes(),
        fx.nld1_hdr.exec_bytes.len()
    );
    assert_eq!(
        lms_env_handle.symbol_size_bytes(),
        fx.lms_env_v1.exec_bytes.len()
    );
    assert_eq!(
        nssa_definit_handle.symbol_size_bytes(),
        fx.nssa_definit_v1.exec_bytes.len()
    );
    assert_eq!(
        elf_pvh_handle.symbol_size_bytes(),
        fx.elf_pvh_v1.exec_bytes.len()
    );
    assert_eq!(
        wx_seal_handle.symbol_size_bytes(),
        fx.wx_seal_v1.exec_bytes.len()
    );
    assert_eq!(
        manifest_pin_handle.symbol_size_bytes(),
        fx.manifest_pin_v1.exec_bytes.len()
    );
    assert_eq!(
        linked_subsumption_handle.symbol_size_bytes(),
        fx.linked_subsumption_v1.exec_bytes.len()
    );
    assert_eq!(
        option_b_custody_handle.symbol_size_bytes(),
        fx.option_b_custody_v1.exec_bytes.len()
    );
    assert_eq!(
        resource_bound_handle.symbol_size_bytes(),
        fx.resource_bound_v1.exec_bytes.len()
    );
    assert_eq!(
        sandbox_policy_handle.symbol_size_bytes(),
        fx.sandbox_policy_v1.exec_bytes.len()
    );
    assert_eq!(
        wasm_t2_admit_handle.symbol_size_bytes(),
        fx.wasm_t2_admit_v1.exec_bytes.len()
    );
    assert_eq!(
        receipt_quorum_handle.symbol_size_bytes(),
        fx.receipt_quorum_v1.exec_bytes.len()
    );
    assert_eq!(
        pilot_binding_handle.symbol_size_bytes(),
        fx.pilot_binding_v1.exec_bytes.len()
    );
    assert_eq!(
        os_roles_handle.symbol_size_bytes(),
        fx.os_roles_v1.exec_bytes.len()
    );
    assert_eq!(
        claim_registry_handle.symbol_size_bytes(),
        fx.claim_registry_v1.exec_bytes.len()
    );
    assert_eq!(
        binary_delta_handle.symbol_size_bytes(),
        fx.binary_delta_v1.exec_bytes.len()
    );
    assert_eq!(port.active_rx_region_count(), 18);

    registry
        .install_verified(cic_handle)
        .expect("install Stage-1 CicPolicyGate");
    registry
        .install_verified(npkg_handle)
        .expect("install Stage-1 NpkgV3HeaderCheck");
    registry
        .install_verified(nld1_handle)
        .expect("install Stage-1 Nld1HeaderCheck");
    registry
        .install_verified(lms_env_handle)
        .expect("install Stage-1 LmsEnvelopeGate");
    registry
        .install_verified(nssa_definit_handle)
        .expect("install Stage-1 NssaDefInitGate");
    registry
        .install_verified(elf_pvh_handle)
        .expect("install Stage-1 ElfPvhGate");
    registry
        .install_verified(wx_seal_handle)
        .expect("install Stage-1 WxSealGate");
    registry
        .install_verified(manifest_pin_handle)
        .expect("install Stage-1 ManifestPinGate");
    registry
        .install_verified(linked_subsumption_handle)
        .expect("install Stage-1 LinkedSubsumptionGate");
    registry
        .install_verified(option_b_custody_handle)
        .expect("install Stage-1 OptionBCustodyGate");
    registry
        .install_verified(resource_bound_handle)
        .expect("install Stage-1 ResourceBoundGate");
    registry
        .install_verified(sandbox_policy_handle)
        .expect("install Stage-1 SandboxPolicyGate");
    registry
        .install_verified(wasm_t2_admit_handle)
        .expect("install Stage-1 WasmT2AdmitGate");
    registry
        .install_verified(receipt_quorum_handle)
        .expect("install Stage-1 ReceiptQuorumGate");
    registry
        .install_verified(pilot_binding_handle)
        .expect("install Stage-1 PilotBindingGate");
    registry
        .install_verified(os_roles_handle)
        .expect("install Stage-1 OsRolesGate");
    registry
        .install_verified(claim_registry_handle)
        .expect("install Stage-1 ClaimRegistryGate");
    registry
        .install_verified(binary_delta_handle)
        .expect("install Stage-1 BinaryDeltaGate");
    assert_eq!(registry.installed_count(), 18);

    // 2. Live sealed RX native x86-64 execution of Kernel #1: `CicPolicyGate`
    //    100% parity against Verus `noble_pcc_elf_core::tcb_parsers::lean_kernel_policy_core`.
    verify_all_cic_policy_vectors(&registry, &port);

    // 3. Live sealed RX native x86-64 execution of Kernel #2: `NpkgV3HeaderCheck`
    //    100% parity against Verus `noble_pcc_elf_core::npkg_header_core`.
    assert!(validate_single_executable_container_magic(&fx.npkg_v3_hdr.npkg_bytes).is_ok());
    assert!(validate_single_executable_container_magic(b"NPKG\x01\x00\x00\x00").is_err());
    assert!(validate_single_executable_container_magic(b"NSTO\x01\x00\x00\x00").is_err());

    let valid_npkg = NpkgV3HeaderFixture::valid_two_symbols();
    let valid_npkg_bytes = valid_npkg.encode();
    assert!(validate_npkg_file_sections_disjoint(
        valid_npkg.pkg_len as u64,
        56,
        valid_npkg.sym_table_off,
        u64::from(valid_npkg.sym_count) * 16,
        valid_npkg.exec_region_off,
        valid_npkg.exec_region_len,
    )
    .is_ok());
    let mut verus_nptb = vec![0u8; 16 + 2 * 256];
    let nptb_off = usize::try_from(valid_npkg.nptb_off).expect("nptb_off");
    verus_nptb[0..16].copy_from_slice(&valid_npkg_bytes[nptb_off..nptb_off + 16]);
    assert!(parse_npkg_v3_proof_table_header(&verus_nptb, 2).is_ok());

    let (rc, sym_count, total_rx) = registry
        .dispatch_npkg_v3_header_check(&port, &valid_npkg_bytes)
        .expect("live sealed RX dispatch_npkg_v3_header_check(valid NPK3)");
    assert_eq!((rc, sym_count, total_rx), (0, 2, 96));

    // Reject legacy `NPK1` and retired `NSTO` (parity with Verus single-container magic check!).
    for (label, bad_magic) in [("NPK1", *b"NPK1"), ("NSTO", *b"NSTO")] {
        let mut f = NpkgV3HeaderFixture::valid_two_symbols();
        f.magic = bad_magic;
        let (rc, syms, rx) = registry
            .dispatch_npkg_v3_header_check(&port, &f.encode())
            .expect("live sealed RX dispatch_npkg_v3_header_check(bad magic)");
        assert_eq!((rc, syms, rx), (-10, 0, 0), "must reject {label}");
    }

    // Reject NPTB bijection mismatch (-14), section overlap (-15), and RX gap (-16).
    let mut bad_nptb = NpkgV3HeaderFixture::valid_two_symbols();
    bad_nptb.nptb_entry_count = 1;
    assert_eq!(
        registry
            .dispatch_npkg_v3_header_check(&port, &bad_nptb.encode())
            .expect("live dispatch bad NPTB"),
        (-14, 0, 0)
    );

    let mut overlap_sec = NpkgV3HeaderFixture::valid_two_symbols();
    overlap_sec.nptb_off = 256;
    assert_eq!(
        registry
            .dispatch_npkg_v3_header_check(&port, &overlap_sec.encode())
            .expect("live dispatch overlapping sections"),
        (-15, 0, 0)
    );

    let mut rx_gap = NpkgV3HeaderFixture::valid_two_symbols();
    rx_gap.symbols = vec![(256, 24), (288, 64)]; // 8-byte unverified RX gap
    assert_eq!(
        registry
            .dispatch_npkg_v3_header_check(&port, &rx_gap.encode())
            .expect("live dispatch RX gap"),
        (-16, 0, 0)
    );

    // Oversized input (> 4096 B) fails closed before invoking sealed RX code.
    let too_big_npkg = vec![0u8; 4097];
    let big_npkg_err = registry
        .dispatch_npkg_v3_header_check(&port, &too_big_npkg)
        .expect_err("oversized pkg_bytes must fail closed");
    assert_eq!(big_npkg_err.code, E_STAGE1_TCB_INPUT_TOO_LARGE);

    // 4. Live sealed RX native x86-64 execution of Kernel #3: `Nld1HeaderCheck`
    //    100% parity against Verus `noble_pcc_elf_core::binary_delta_core`.
    let nonzero_digest = [0x42u8; 32];
    let mut valid_tail = Vec::new();
    valid_tail.extend_from_slice(&encode_uleb128(5));
    valid_tail.extend_from_slice(&encode_uleb128(32_768));
    valid_tail.extend_from_slice(&encode_uleb128(128));

    let (v_sec, p1) =
        decode_uleb128_bounded(&valid_tail, 0, ULEB128_MAX_BYTES_U64).expect("verus uleb0");
    let (v_nod, p2) =
        decode_uleb128_bounded(&valid_tail, p1, ULEB128_MAX_BYTES_U64).expect("verus uleb1");
    let (v_pay, p3) =
        decode_uleb128_bounded(&valid_tail, p2, ULEB128_MAX_BYTES_U64).expect("verus uleb2");
    assert_eq!(
        (v_sec, v_nod, v_pay, p3),
        (5, 32_768, 128, valid_tail.len())
    );
    assert!(verify_nld1_header_envelope(
        &NLD1_MAGIC,
        NLD1_VERSION,
        0,
        u32::try_from(v_sec).expect("v_sec fits u32"),
        v_pay,
        NLD1_HEADER_BYTES + v_pay,
    )
    .is_ok());

    let valid_nld1 = build_nld1_stream(
        NLD1_MAGIC,
        NLD1_VERSION,
        0,
        nonzero_digest,
        &valid_tail,
        128,
    );
    let (nld_rc, decls, nodes, pay_off) = registry
        .dispatch_nld1_header_check(&port, &valid_nld1)
        .expect("live sealed RX dispatch_nld1_header_check(valid NLD1)");
    assert_eq!(
        (nld_rc, decls, nodes, pay_off),
        (0, 5, 32_768, (40 + valid_tail.len()) as u64)
    );

    // Bad magic (-20), zero base digest (-24), ULEB128 overflow (-22) — all cross-checked vs Verus!
    assert!(
        verify_nld1_header_envelope(b"BAD!", NLD1_VERSION, 0, 1, 0, NLD1_HEADER_BYTES).is_err()
    );
    let bad_magic_nld1 =
        build_nld1_stream(*b"NLD0", NLD1_VERSION, 0, nonzero_digest, &valid_tail, 128);
    assert_eq!(
        registry
            .dispatch_nld1_header_check(&port, &bad_magic_nld1)
            .expect("live dispatch bad NLD1 magic"),
        (-20, 0, 0, 0)
    );

    let zero_digest_nld1 =
        build_nld1_stream(NLD1_MAGIC, NLD1_VERSION, 0, [0u8; 32], &valid_tail, 128);
    assert_eq!(
        registry
            .dispatch_nld1_header_check(&port, &zero_digest_nld1)
            .expect("live dispatch zero base digest"),
        (-24, 0, 0, 0)
    );

    let over10_uleb = [
        0x81u8, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x01,
    ];
    let shift_ovf_uleb = [0x80u8, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02];
    for (label, bad_uleb) in [
        (">10-byte ULEB128 overflow", over10_uleb.as_slice()),
        ("10th-byte u64 shift overflow", shift_ovf_uleb.as_slice()),
    ] {
        assert!(
            decode_uleb128_bounded(bad_uleb, 0, ULEB128_MAX_BYTES_U64).is_err(),
            "Verus decode_uleb128_bounded must reject {label}"
        );
        let stream = build_nld1_stream(NLD1_MAGIC, NLD1_VERSION, 0, nonzero_digest, bad_uleb, 0);
        assert_eq!(
            registry
                .dispatch_nld1_header_check(&port, &stream)
                .expect("live dispatch ULEB128 overflow"),
            (-22, 0, 0, 0),
            "Stage-1 Nld1HeaderCheck must reject {label}"
        );
    }

    let too_big_nld1 = vec![0u8; 4097];
    let big_nld1_err = registry
        .dispatch_nld1_header_check(&port, &too_big_nld1)
        .expect_err("oversized nld1_bytes must fail closed");
    assert_eq!(big_nld1_err.code, E_STAGE1_TCB_INPUT_TOO_LARGE);

    // 5. Live sealed RX native x86-64 execution of Kernel #4: `LmsEnvelopeGate`
    //    100% parity across all positive + negative vectors (0, -1..-11, -44).
    let lms_vec_count = verify_all_lms_envelope_gate_vectors(&registry, &port);
    eprintln!(
        "[stage1-cutover] tcb_lms_envelope_gate baseline={} B regalloc={} B vectors={}",
        fx.lms_env_v1.exec_bytes.len(),
        fx.lms_env_v2_regalloc.exec_bytes.len(),
        lms_vec_count
    );

    // 6. Live sealed RX native x86-64 execution of Kernel #5: `NssaDefInitGate`
    //    100% parity across all positive + negative vectors (0, -1..-10, -44).
    let definit_vec_count = verify_all_nssa_definit_gate_vectors(&registry, &port);
    eprintln!(
        "[stage1-cutover] tcb_nssa_definit_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.nssa_definit_v1.exec_bytes.len(),
        fx.nssa_definit_v1.stack_bound_bytes,
        fx.nssa_definit_v2_regalloc.exec_bytes.len(),
        fx.nssa_definit_v2_regalloc.stack_bound_bytes,
        definit_vec_count
    );

    // 7. Live sealed RX native x86-64 execution of Kernel #6: `ElfPvhGate`
    //    100% parity across all positive + negative static-PVH ELF64 vectors (0, 1..=14).
    let elf_pvh_vec_count = verify_all_elf_pvh_gate_vectors(&registry, &port);
    eprintln!(
        "[stage1-cutover] tcb_elf_pvh_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.elf_pvh_v1.exec_bytes.len(),
        fx.elf_pvh_v1.stack_bound_bytes,
        fx.elf_pvh_v2_regalloc.exec_bytes.len(),
        fx.elf_pvh_v2_regalloc.stack_bound_bytes,
        elf_pvh_vec_count
    );

    // 8. Live sealed RX native x86-64 execution of Kernel #7: `WxSealGate`
    //    100% parity across all 3 legal transitions + all 12 distinct error codes (1..=12).
    let wx_seal_vec_count = verify_all_wx_seal_gate_vectors(&registry, &port);
    eprintln!(
        "[stage1-cutover] tcb_wx_seal_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.wx_seal_v1.exec_bytes.len(),
        fx.wx_seal_v1.stack_bound_bytes,
        fx.wx_seal_v2_regalloc.exec_bytes.len(),
        fx.wx_seal_v2_regalloc.stack_bound_bytes,
        wx_seal_vec_count
    );

    // 9. Live sealed RX native x86-64 execution of Kernel #8: `ManifestPinGate`
    //    100% parity across all 3 ISAs + strict lexicographic order + all 10 error codes (1..=10).
    let manifest_pin_vec_count = verify_all_manifest_pin_gate_vectors(&registry, &port);
    eprintln!(
        "[stage1-cutover] tcb_manifest_pin_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.manifest_pin_v1.exec_bytes.len(),
        fx.manifest_pin_v1.stack_bound_bytes,
        fx.manifest_pin_v2_regalloc.exec_bytes.len(),
        fx.manifest_pin_v2_regalloc.stack_bound_bytes,
        manifest_pin_vec_count
    );

    // 10. Live sealed RX native x86-64 execution of Kernel #9: `LinkedSubsumptionGate`
    //     100% parity across all positive + all 10 distinct fail-closed error codes (1..=10).
    let linked_sub_vec_count = verify_all_linked_subsumption_gate_vectors(&registry, &port);
    eprintln!(
        "[stage1-cutover] tcb_linked_subsumption_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.linked_subsumption_v1.exec_bytes.len(),
        fx.linked_subsumption_v1.stack_bound_bytes,
        fx.linked_subsumption_v2_regalloc.exec_bytes.len(),
        fx.linked_subsumption_v2_regalloc.stack_bound_bytes,
        linked_sub_vec_count
    );

    // 11. Live sealed RX native x86-64 execution of Kernel #10: `OptionBCustodyGate`
    //     100% parity across all positive + all 12 distinct fail-closed error codes (1..=12).
    let option_b_vec_count = verify_all_option_b_custody_gate_vectors(&registry, &port);
    eprintln!(
        "[stage1-cutover] tcb_option_b_custody_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.option_b_custody_v1.exec_bytes.len(),
        fx.option_b_custody_v1.stack_bound_bytes,
        fx.option_b_custody_v2_regalloc.exec_bytes.len(),
        fx.option_b_custody_v2_regalloc.stack_bound_bytes,
        option_b_vec_count
    );

    // 12. Live sealed RX native x86-64 execution of Kernel #11: `ResourceBoundGate`
    //     100% parity across all positive + all 12 distinct fail-closed error codes (1..=12).
    let resource_bound_vec_count = verify_all_resource_bound_gate_vectors(&registry, &port);
    eprintln!(
        "[stage1-cutover] tcb_resource_bound_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.resource_bound_v1.exec_bytes.len(),
        fx.resource_bound_v1.stack_bound_bytes,
        fx.resource_bound_v2_regalloc.exec_bytes.len(),
        fx.resource_bound_v2_regalloc.stack_bound_bytes,
        resource_bound_vec_count
    );

    // 13. Live sealed RX native x86-64 execution of Kernel #12: `SandboxPolicyGate`
    //     100% parity across all positive + all 14 distinct fail-closed error codes (1..=14).
    let sandbox_policy_vec_count = verify_all_sandbox_policy_gate_vectors(&registry, &port);
    eprintln!(
        "[stage1-cutover] tcb_sandbox_policy_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.sandbox_policy_v1.exec_bytes.len(),
        fx.sandbox_policy_v1.stack_bound_bytes,
        fx.sandbox_policy_v2_regalloc.exec_bytes.len(),
        fx.sandbox_policy_v2_regalloc.stack_bound_bytes,
        sandbox_policy_vec_count
    );

    // 14. Live sealed RX native x86-64 execution of Kernel #13: `WasmT2AdmitGate`
    //     100% parity across all positive + all 14 distinct fail-closed error codes (1..=14).
    let wasm_t2_vec_count = verify_all_wasm_t2_admit_gate_vectors(&registry, &port);
    assert!(wasm_t2_vec_count >= 30);
    eprintln!(
        "[stage1-cutover] tcb_wasm_t2_admit_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.wasm_t2_admit_v1.exec_bytes.len(),
        fx.wasm_t2_admit_v1.stack_bound_bytes,
        fx.wasm_t2_admit_v2_regalloc.exec_bytes.len(),
        fx.wasm_t2_admit_v2_regalloc.stack_bound_bytes,
        wasm_t2_vec_count
    );

    // 15. Live sealed RX native x86-64 execution of Kernel #14: `ReceiptQuorumGate`
    //     100% parity across all positive + all 13 distinct fail-closed error codes (1..=13).
    let receipt_quorum_vec_count = verify_all_receipt_quorum_gate_vectors(&registry, &port);
    assert!(receipt_quorum_vec_count >= 30);
    eprintln!(
        "[stage1-cutover] tcb_receipt_quorum_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.receipt_quorum_v1.exec_bytes.len(),
        fx.receipt_quorum_v1.stack_bound_bytes,
        fx.receipt_quorum_v2_regalloc.exec_bytes.len(),
        fx.receipt_quorum_v2_regalloc.stack_bound_bytes,
        receipt_quorum_vec_count
    );

    // 16. Live sealed RX native x86-64 execution of Kernel #15: `PilotBindingGate`
    //     100% parity across all 3 honest tiers + all 14 distinct fail-closed error codes (1..=14).
    let pilot_binding_vec_count = verify_all_pilot_binding_gate_vectors(&registry, &port);
    assert!(pilot_binding_vec_count >= 35);
    eprintln!(
        "[stage1-cutover] tcb_pilot_binding_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.pilot_binding_v1.exec_bytes.len(),
        fx.pilot_binding_v1.stack_bound_bytes,
        fx.pilot_binding_v2_regalloc.exec_bytes.len(),
        fx.pilot_binding_v2_regalloc.stack_bound_bytes,
        pilot_binding_vec_count
    );

    // 17. Live sealed RX native x86-64 execution of Kernel #16: `OsRolesGate`
    //     100% parity across all positive + all 14 distinct fail-closed error codes (1..=14).
    let os_roles_vec_count = verify_all_os_roles_gate_vectors(&registry, &port);
    assert!(os_roles_vec_count >= 35);
    eprintln!(
        "[stage1-cutover] tcb_os_roles_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.os_roles_v1.exec_bytes.len(),
        fx.os_roles_v1.stack_bound_bytes,
        fx.os_roles_v2_regalloc.exec_bytes.len(),
        fx.os_roles_v2_regalloc.stack_bound_bytes,
        os_roles_vec_count
    );

    // 18. Live sealed RX native x86-64 execution of Kernel #17: `ClaimRegistryGate`
    //     100% parity across all positive + all 14 distinct fail-closed error codes (1..=14).
    let claim_registry_vec_count = verify_all_claim_registry_gate_vectors(&registry, &port);
    assert!(claim_registry_vec_count >= 35);
    eprintln!(
        "[stage1-cutover] tcb_claim_registry_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.claim_registry_v1.exec_bytes.len(),
        fx.claim_registry_v1.stack_bound_bytes,
        fx.claim_registry_v2_regalloc.exec_bytes.len(),
        fx.claim_registry_v2_regalloc.stack_bound_bytes,
        claim_registry_vec_count
    );

    // 19. Live sealed RX native x86-64 execution of Kernel #18: `BinaryDeltaGate`
    //     100% parity across all positive + all 14 distinct fail-closed error codes (1..=14).
    let binary_delta_vec_count = verify_all_binary_delta_gate_vectors(&registry, &port);
    assert!(binary_delta_vec_count >= 35);
    eprintln!(
        "[stage1-cutover] tcb_binary_delta_gate baseline={} B (stack={} B) regalloc={} B (stack={} B) vectors={}",
        fx.binary_delta_v1.exec_bytes.len(),
        fx.binary_delta_v1.stack_bound_bytes,
        fx.binary_delta_v2_regalloc.exec_bytes.len(),
        fx.binary_delta_v2_regalloc.stack_bound_bytes,
        binary_delta_vec_count
    );
}

#[test]
fn stage1_tcb_dispatchers_fail_closed_without_stage0_admission_and_survive_hotswap() {
    let fx = Stage1CutoverFixture::get();
    let mut port = NativeX86Stage1Port::new(256 * 1024);
    let mut registry = Stage1SelfHostedTcbRegistry::new();

    // 1. All 18 typed dispatchers MUST fail closed with `E_STAGE1_TCB_KERNEL_NOT_ADMITTED`
    //    on an empty registry (ZERO Rust fallback!).
    let empty_pod = [0u8; 128];
    let cic_err = registry
        .dispatch_cic_policy_gate(&port, 0, &empty_pod)
        .expect_err("unadmitted CicPolicyGate must fail closed");
    assert_eq!(cic_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let npkg_err = registry
        .dispatch_npkg_v3_header_check(&port, b"NPK3")
        .expect_err("unadmitted NpkgV3HeaderCheck must fail closed");
    assert_eq!(npkg_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let nld1_err = registry
        .dispatch_nld1_header_check(&port, b"NLD1")
        .expect_err("unadmitted Nld1HeaderCheck must fail closed");
    assert_eq!(nld1_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let lms_err = registry
        .dispatch_stage1_lms_envelope_gate(&port, &valid_lms_envelope_input(5, 0))
        .expect_err("unadmitted LmsEnvelopeGate must fail closed");
    assert_eq!(lms_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let definit_err = registry
        .dispatch_stage1_nssa_definit_gate(
            &port,
            &valid_nssa_definit_input(2, 2, 0x0F, 0x1F, 0x1F, 0x0F, 2),
        )
        .expect_err("unadmitted NssaDefInitGate must fail closed");
    assert_eq!(definit_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let elf_pvh_err = registry
        .dispatch_stage1_elf_pvh_gate(&port, &valid_static_pvh_elf64())
        .expect_err("unadmitted ElfPvhGate must fail closed");
    assert_eq!(elf_pvh_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let wx_seal_err = registry
        .dispatch_stage1_wx_seal_gate(&port, &valid_wx_seal_input_rx_clean())
        .expect_err("unadmitted WxSealGate must fail closed");
    assert_eq!(wx_seal_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let manifest_pin_err = registry
        .dispatch_stage1_manifest_pin_gate(
            &port,
            &valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 4, 1),
        )
        .expect_err("unadmitted ManifestPinGate must fail closed");
    assert_eq!(manifest_pin_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let linked_sub_err = registry
        .dispatch_stage1_linked_subsumption_gate(&port, &valid_linked_subsumption_input())
        .expect_err("unadmitted LinkedSubsumptionGate must fail closed");
    assert_eq!(linked_sub_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let option_b_err = registry
        .dispatch_stage1_option_b_custody_gate(&port, &valid_option_b_custody_input(1000, 1000, 1))
        .expect_err("unadmitted OptionBCustodyGate must fail closed");
    assert_eq!(option_b_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let resource_bound_err = registry
        .dispatch_stage1_resource_bound_gate(&port, &valid_resource_bound_input())
        .expect_err("unadmitted ResourceBoundGate must fail closed");
    assert_eq!(resource_bound_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let sandbox_policy_err = registry
        .dispatch_stage1_sandbox_policy_gate(&port, &valid_sandbox_policy_input(true))
        .expect_err("unadmitted SandboxPolicyGate must fail closed");
    assert_eq!(sandbox_policy_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let wasm_t2_err = registry
        .dispatch_stage1_wasm_t2_admit_gate(&port, &valid_wasm_t2_admit_input(true))
        .expect_err("unadmitted WasmT2AdmitGate must fail closed");
    assert_eq!(wasm_t2_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let receipt_quorum_err = registry
        .dispatch_stage1_receipt_quorum_gate(&port, &valid_receipt_quorum_input())
        .expect_err("unadmitted ReceiptQuorumGate must fail closed");
    assert_eq!(receipt_quorum_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let pilot_binding_err = registry
        .dispatch_stage1_pilot_binding_gate(
            &port,
            &valid_pilot_binding_input(STAGE1_PILOT_TIER_T1_NATIVE_BYTES),
        )
        .expect_err("unadmitted PilotBindingGate must fail closed");
    assert_eq!(pilot_binding_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let os_roles_err = registry
        .dispatch_stage1_os_roles_gate(&port, &valid_os_roles_input(true, true))
        .expect_err("unadmitted OsRolesGate must fail closed");
    assert_eq!(os_roles_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let claim_registry_err = registry
        .dispatch_stage1_claim_registry_gate(&port, &valid_claim_registry_input(true, true))
        .expect_err("unadmitted ClaimRegistryGate must fail closed");
    assert_eq!(claim_registry_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    let binary_delta_err = registry
        .dispatch_stage1_binary_delta_gate(&port, &valid_binary_delta_input())
        .expect_err("unadmitted BinaryDeltaGate must fail closed");
    assert_eq!(binary_delta_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

    // 2. Stage-0 admit & install `CicPolicyGate` v1 (baseline x86-64), verify all vectors live.
    let v1_handle = admit_packaged_kernel(fx, &mut port, &fx.cic_v1);
    let v1_region_id = v1_handle.sealed_region().region_id();
    let v1_pkg_b3 = *v1_handle.package_blake3();
    let v1_exec_b3 = *v1_handle.exec_text_blake3();
    registry
        .install_verified(v1_handle)
        .expect("install CicPolicyGate v1");
    assert_eq!(
        registry.role_generation(Stage1TcbRole::CicPolicyGate),
        Some(1)
    );
    assert_eq!(port.active_rx_region_count(), 1);
    verify_all_cic_policy_vectors(&registry, &port);

    // 3. Atomic hot-swap with RX revocation: baseline `CicPolicyGate` v1 -> regalloc v2!
    let v2_handle = admit_packaged_kernel(fx, &mut port, &fx.cic_v2_regalloc);
    let v2_region_id = v2_handle.sealed_region().region_id();
    let swap_receipt = registry
        .hot_swap_verified_and_revoke(&mut port, v2_handle)
        .expect("hot_swap_verified_and_revoke CicPolicyGate v1 -> v2");
    assert_eq!(swap_receipt.role(), Stage1TcbRole::CicPolicyGate);
    assert_eq!(swap_receipt.generation(), 2);
    assert!(swap_receipt.old_region_revoked());
    assert_eq!(swap_receipt.old_sealed_region().region_id(), v1_region_id);
    assert_eq!(swap_receipt.new_sealed_region().region_id(), v2_region_id);
    assert_eq!(swap_receipt.old_package_blake3(), &v1_pkg_b3);
    assert_eq!(swap_receipt.old_exec_text_blake3(), &v1_exec_b3);
    assert_ne!(
        swap_receipt.old_package_blake3(),
        swap_receipt.new_package_blake3()
    );
    assert_ne!(
        swap_receipt.old_exec_text_blake3(),
        swap_receipt.new_exec_text_blake3()
    );
    assert_eq!(
        registry.role_generation(Stage1TcbRole::CicPolicyGate),
        Some(2)
    );
    assert_eq!(port.active_rx_region_count(), 1);
    assert_eq!(port.revoked_rx_region_count(), 1);
    assert_eq!(
        port.revocable_state(v1_region_id),
        Some(RevocableRxState::GuardUnmapped)
    );
    assert_eq!(
        port.read_sealed_bytes(v1_region_id).unwrap_err().code,
        E_EXEC_MEM_ALREADY_REVOKED
    );

    // 4. Re-verify ALL CicPolicyGate vectors live on the hot-swapped regalloc v2 RX kernel!
    verify_all_cic_policy_vectors(&registry, &port);

    // 5. Negative control: prove `%io` immutability enforcement rejects any port/kernel that
    //    mutates `%io` with `E_STAGE1_TCB_IO_MUTATED`.
    let mut mut_port = MutatingIoPort {
        inner: NativeX86Stage1Port::new(256 * 1024),
    };
    let mut mut_reg = Stage1SelfHostedTcbRegistry::new();
    let mut_handle = admit_packaged_kernel(fx, &mut mut_port, &fx.cic_v1);
    mut_reg
        .install_verified(mut_handle)
        .expect("install for %io mutation negative control");
    let mut_err = mut_reg
        .dispatch_cic_policy_gate(&mut_port, 0, &empty_pod)
        .expect_err("mutated %io must fail closed with E_STAGE1_TCB_IO_MUTATED");
    assert_eq!(mut_err.code, E_STAGE1_TCB_IO_MUTATED);
}

#[test]
fn stage0_lms_envelope_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    let mut port = NativeX86Stage1Port::new(256 * 1024);
    let mut registry = Stage1SelfHostedTcbRegistry::new();
    assert_eq!(registry.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert!(!registry.policy().allows_rust_fallback());

    // 1. 1-bit x86-64 code tamper control: flipping 1 bit in `tcb_lms_envelope_gate` machine
    //    bytes against its real Lean-4.35 `NLD1` proof MUST fail closed in Stage 0 with
    //    `E_NPKG_V3_CODE_BINDING_MISMATCH` BEFORE any RX region is allocated!
    let mut tampered_code = fx.lms_env_v1.exec_bytes.clone();
    tampered_code[0] ^= 0x01;
    let tampered_syms = [NpkgV3BuildSymbol {
        name: fx.lms_env_v1.symbol_name,
        exec_offset: 0,
        size_bytes: u32::try_from(tampered_code.len()).expect("len u32"),
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: [0x65u8; 32],
        target_root: STAGE1_LEAN_TARGET_ROOT,
        nld1_bytes: &fx.lms_env_v1.nld1_bytes,
    }];
    let tampered_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [0x65u8; 32],
        contract_id: [0x66u8; 32],
        abi_id: [0x67u8; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &tampered_code,
        payload_bytes: &tampered_code,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &tampered_syms,
    })
    .expect("build 1-bit tampered LmsEnvelopeGate .npkg v3");
    let tampered_auth = pinned_auth(&tampered_npkg);
    let (stmts, bindings) = fx.policy_maps(fx.lms_env_v1.symbol_name);
    let lms_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    let tamper_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::LmsEnvelopeGate,
        fx.lms_env_v1.symbol_name,
        &tampered_npkg,
        &tampered_auth,
        &lms_policy,
    )
    .expect_err("1-bit tampered LmsEnvelopeGate binary must fail closed in Stage 0");
    assert_eq!(tamper_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);
    assert_eq!(port.active_rx_region_count(), 0);

    // 2. Stage-0 admit & install `LmsEnvelopeGate` v1 (baseline x86-64), execute all vectors live.
    let v1_handle = admit_packaged_kernel(fx, &mut port, &fx.lms_env_v1);
    let v1_region_id = v1_handle.sealed_region().region_id();
    let v1_pkg_b3 = *v1_handle.package_blake3();
    let v1_exec_b3 = *v1_handle.exec_text_blake3();
    registry
        .install_verified(v1_handle)
        .expect("install LmsEnvelopeGate v1 baseline");
    assert_eq!(
        registry.role_generation(Stage1TcbRole::LmsEnvelopeGate),
        Some(1)
    );
    assert_eq!(port.active_rx_region_count(), 1);
    let v1_count = verify_all_lms_envelope_gate_vectors(&registry, &port);

    // 3. Live atomic hot-swap with RX revocation: baseline v1 -> regalloc v2!
    let v2_handle = admit_packaged_kernel(fx, &mut port, &fx.lms_env_v2_regalloc);
    let v2_region_id = v2_handle.sealed_region().region_id();
    let swap_receipt = registry
        .hot_swap_verified_and_revoke(&mut port, v2_handle)
        .expect("hot_swap_verified_and_revoke LmsEnvelopeGate baseline -> regalloc");
    assert_eq!(swap_receipt.role(), Stage1TcbRole::LmsEnvelopeGate);
    assert_eq!(swap_receipt.generation(), 2);
    assert!(swap_receipt.old_region_revoked());
    assert_eq!(swap_receipt.old_sealed_region().region_id(), v1_region_id);
    assert_eq!(swap_receipt.new_sealed_region().region_id(), v2_region_id);
    assert_eq!(swap_receipt.old_package_blake3(), &v1_pkg_b3);
    assert_eq!(swap_receipt.old_exec_text_blake3(), &v1_exec_b3);
    assert_ne!(
        swap_receipt.old_package_blake3(),
        swap_receipt.new_package_blake3()
    );
    assert_ne!(
        swap_receipt.old_exec_text_blake3(),
        swap_receipt.new_exec_text_blake3()
    );
    assert_eq!(
        registry.role_generation(Stage1TcbRole::LmsEnvelopeGate),
        Some(2)
    );
    assert_eq!(port.active_rx_region_count(), 1);
    assert_eq!(port.revoked_rx_region_count(), 1);
    assert_eq!(
        port.revocable_state(v1_region_id),
        Some(RevocableRxState::GuardUnmapped)
    );
    assert_eq!(
        port.read_sealed_bytes(v1_region_id).unwrap_err().code,
        E_EXEC_MEM_ALREADY_REVOKED
    );

    // 4. Re-verify ALL positive + negative vectors live on the hot-swapped regalloc RX binary!
    let v2_count = verify_all_lms_envelope_gate_vectors(&registry, &port);
    assert_eq!(v1_count, v2_count);

    // 5. Negative control: prove `%io` immutability enforcement rejects mutated `%in`.
    let mut mut_port = MutatingIoPort {
        inner: NativeX86Stage1Port::new(256 * 1024),
    };
    let mut mut_reg = Stage1SelfHostedTcbRegistry::new();
    let mut_handle = admit_packaged_kernel(fx, &mut mut_port, &fx.lms_env_v2_regalloc);
    mut_reg
        .install_verified(mut_handle)
        .expect("install LmsEnvelopeGate for %io mutation negative control");
    let mut_err = mut_reg
        .dispatch_stage1_lms_envelope_gate(&mut_port, &valid_lms_envelope_input(10, 42))
        .expect_err("mutated %in must fail closed with E_STAGE1_TCB_IO_MUTATED");
    assert_eq!(mut_err.code, E_STAGE1_TCB_IO_MUTATED);
}

#[test]
fn stage0_nssa_definit_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    let mut port = NativeX86Stage1Port::new(256 * 1024);
    let mut registry = Stage1SelfHostedTcbRegistry::new();
    assert_eq!(registry.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert!(!registry.policy().allows_rust_fallback());

    // 1. 1-bit x86-64 code tamper control: flipping 1 bit in `tcb_nssa_definit_gate` machine
    //    bytes against its real Lean-4.35 `NLD1` proof MUST fail closed in Stage 0 with
    //    `E_NPKG_V3_CODE_BINDING_MISMATCH` BEFORE any RX region is allocated!
    let mut tampered_code = fx.nssa_definit_v1.exec_bytes.clone();
    tampered_code[0] ^= 0x01;
    let tampered_syms = [NpkgV3BuildSymbol {
        name: fx.nssa_definit_v1.symbol_name,
        exec_offset: 0,
        size_bytes: u32::try_from(tampered_code.len()).expect("len u32"),
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: [0x67u8; 32],
        target_root: STAGE1_LEAN_TARGET_ROOT,
        nld1_bytes: &fx.nssa_definit_v1.nld1_bytes,
    }];
    let tampered_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [0x67u8; 32],
        contract_id: [0x68u8; 32],
        abi_id: [0x69u8; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &tampered_code,
        payload_bytes: &tampered_code,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &tampered_syms,
    })
    .expect("build 1-bit tampered NssaDefInitGate .npkg v3");
    let tampered_auth = pinned_auth(&tampered_npkg);
    let (stmts, bindings) = fx.policy_maps(fx.nssa_definit_v1.symbol_name);
    let definit_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    let tamper_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::NssaDefInitGate,
        fx.nssa_definit_v1.symbol_name,
        &tampered_npkg,
        &tampered_auth,
        &definit_policy,
    )
    .expect_err("1-bit tampered NssaDefInitGate binary must fail closed in Stage 0");
    assert_eq!(tamper_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);
    assert_eq!(port.active_rx_region_count(), 0);

    // 2. Stage-0 admit & install `NssaDefInitGate` v1 (baseline x86-64), execute all vectors live.
    let v1_handle = admit_packaged_kernel(fx, &mut port, &fx.nssa_definit_v1);
    let v1_region_id = v1_handle.sealed_region().region_id();
    let v1_pkg_b3 = *v1_handle.package_blake3();
    let v1_exec_b3 = *v1_handle.exec_text_blake3();
    registry
        .install_verified(v1_handle)
        .expect("install NssaDefInitGate v1 baseline");
    assert_eq!(
        registry.role_generation(Stage1TcbRole::NssaDefInitGate),
        Some(1)
    );
    assert_eq!(port.active_rx_region_count(), 1);
    let v1_count = verify_all_nssa_definit_gate_vectors(&registry, &port);

    // 3. Live atomic hot-swap with RX revocation: baseline v1 -> regalloc v2!
    let v2_handle = admit_packaged_kernel(fx, &mut port, &fx.nssa_definit_v2_regalloc);
    let v2_region_id = v2_handle.sealed_region().region_id();
    let swap_receipt = registry
        .hot_swap_verified_and_revoke(&mut port, v2_handle)
        .expect("hot_swap_verified_and_revoke NssaDefInitGate baseline -> regalloc");
    assert_eq!(swap_receipt.role(), Stage1TcbRole::NssaDefInitGate);
    assert_eq!(swap_receipt.generation(), 2);
    assert!(swap_receipt.old_region_revoked());
    assert_eq!(swap_receipt.old_sealed_region().region_id(), v1_region_id);
    assert_eq!(swap_receipt.new_sealed_region().region_id(), v2_region_id);
    assert_eq!(swap_receipt.old_package_blake3(), &v1_pkg_b3);
    assert_eq!(swap_receipt.old_exec_text_blake3(), &v1_exec_b3);
    assert_ne!(
        swap_receipt.old_package_blake3(),
        swap_receipt.new_package_blake3()
    );
    assert_ne!(
        swap_receipt.old_exec_text_blake3(),
        swap_receipt.new_exec_text_blake3()
    );
    assert_eq!(
        registry.role_generation(Stage1TcbRole::NssaDefInitGate),
        Some(2)
    );
    assert_eq!(port.active_rx_region_count(), 1);
    assert_eq!(port.revoked_rx_region_count(), 1);
    assert_eq!(
        port.revocable_state(v1_region_id),
        Some(RevocableRxState::GuardUnmapped)
    );
    assert_eq!(
        port.read_sealed_bytes(v1_region_id).unwrap_err().code,
        E_EXEC_MEM_ALREADY_REVOKED
    );

    // 4. Re-verify ALL positive + negative vectors live on the hot-swapped regalloc RX binary!
    let v2_count = verify_all_nssa_definit_gate_vectors(&registry, &port);
    assert_eq!(v1_count, v2_count);

    // 5. Negative control: prove `%io` immutability enforcement rejects mutated `%in`.
    let mut mut_port = MutatingIoPort {
        inner: NativeX86Stage1Port::new(256 * 1024),
    };
    let mut mut_reg = Stage1SelfHostedTcbRegistry::new();
    let mut_handle = admit_packaged_kernel(fx, &mut mut_port, &fx.nssa_definit_v2_regalloc);
    mut_reg
        .install_verified(mut_handle)
        .expect("install NssaDefInitGate for %io mutation negative control");
    let mut_err = mut_reg
        .dispatch_stage1_nssa_definit_gate(
            &mut_port,
            &valid_nssa_definit_input(2, 2, 0x0F, 0x3F, 0x5F, 0x15, 4),
        )
        .expect_err("mutated %in must fail closed with E_STAGE1_TCB_IO_MUTATED");
    assert_eq!(mut_err.code, E_STAGE1_TCB_IO_MUTATED);
}

fn assert_1bit_tamper_refusal_and_hotswap<F, M>(
    fx: &Stage1CutoverFixture,
    v1: &PackagedStage1Kernel,
    v2_regalloc: &PackagedStage1Kernel,
    tag: u8,
    verify_vectors: F,
    mutating_dispatch: M,
) where
    F: Fn(&Stage1SelfHostedTcbRegistry, &NativeX86Stage1Port) -> usize,
    M: Fn(&Stage1SelfHostedTcbRegistry, &MutatingIoPort) -> Result<(), EmbedError>,
{
    let mut port = NativeX86Stage1Port::new(256 * 1024);
    let mut registry = Stage1SelfHostedTcbRegistry::new();
    assert_eq!(registry.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert!(!registry.policy().allows_rust_fallback());

    // 1. 1-bit x86-64 code tamper control BEFORE any RX allocation.
    let mut tampered_code = v1.exec_bytes.clone();
    tampered_code[0] ^= 0x01;
    let tampered_syms = [NpkgV3BuildSymbol {
        name: v1.symbol_name,
        exec_offset: 0,
        size_bytes: u32::try_from(tampered_code.len()).expect("len u32"),
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: [tag; 32],
        target_root: STAGE1_LEAN_TARGET_ROOT,
        nld1_bytes: &v1.nld1_bytes,
    }];
    let tampered_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [tag; 32],
        contract_id: [tag.wrapping_add(1); 32],
        abi_id: [tag.wrapping_add(2); 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &tampered_code,
        payload_bytes: &tampered_code,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &tampered_syms,
    })
    .expect("build 1-bit tampered Stage-1 .npkg v3");
    let tampered_auth = pinned_auth(&tampered_npkg);
    let (stmts, bindings) = fx.policy_maps(v1.symbol_name);
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    let tamper_err = admit_stage1_tcb_kernel(
        &mut port,
        v1.role,
        v1.symbol_name,
        &tampered_npkg,
        &tampered_auth,
        &policy,
    )
    .expect_err("1-bit tampered Stage-1 kernel binary must fail closed in Stage 0");
    assert_eq!(tamper_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);
    assert_eq!(port.active_rx_region_count(), 0);

    // 2. Stage-0 admit & install baseline v1, execute all vectors live.
    let v1_handle = admit_packaged_kernel(fx, &mut port, v1);
    let v1_region_id = v1_handle.sealed_region().region_id();
    let v1_pkg_b3 = *v1_handle.package_blake3();
    let v1_exec_b3 = *v1_handle.exec_text_blake3();
    registry
        .install_verified(v1_handle)
        .expect("install Stage-1 v1 baseline");
    assert_eq!(registry.role_generation(v1.role), Some(1));
    assert_eq!(port.active_rx_region_count(), 1);
    let v1_count = verify_vectors(&registry, &port);

    // 3. Atomic W^X hot-swap with RX revocation: baseline v1 -> regalloc v2!
    let v2_handle = admit_packaged_kernel(fx, &mut port, v2_regalloc);
    let v2_region_id = v2_handle.sealed_region().region_id();
    let swap_receipt = registry
        .hot_swap_verified_and_revoke(&mut port, v2_handle)
        .expect("hot_swap_verified_and_revoke baseline -> regalloc");
    assert_eq!(swap_receipt.role(), v1.role);
    assert_eq!(swap_receipt.generation(), 2);
    assert!(swap_receipt.old_region_revoked());
    assert_eq!(swap_receipt.old_sealed_region().region_id(), v1_region_id);
    assert_eq!(swap_receipt.new_sealed_region().region_id(), v2_region_id);
    assert_eq!(swap_receipt.old_package_blake3(), &v1_pkg_b3);
    assert_eq!(swap_receipt.old_exec_text_blake3(), &v1_exec_b3);
    assert_ne!(
        swap_receipt.old_package_blake3(),
        swap_receipt.new_package_blake3()
    );
    assert_ne!(
        swap_receipt.old_exec_text_blake3(),
        swap_receipt.new_exec_text_blake3()
    );
    assert_eq!(registry.role_generation(v1.role), Some(2));
    assert_eq!(port.active_rx_region_count(), 1);
    assert_eq!(port.revoked_rx_region_count(), 1);
    assert_eq!(
        port.revocable_state(v1_region_id),
        Some(RevocableRxState::GuardUnmapped)
    );
    assert_eq!(
        port.read_sealed_bytes(v1_region_id).unwrap_err().code,
        E_EXEC_MEM_ALREADY_REVOKED
    );

    // 4. Re-verify ALL vectors live on the hot-swapped regalloc RX binary!
    let v2_count = verify_vectors(&registry, &port);
    assert_eq!(v1_count, v2_count);

    // 5. Negative control: prove `%inp` immutability enforcement rejects mutated `%inp`.
    let mut mut_port = MutatingIoPort {
        inner: NativeX86Stage1Port::new(256 * 1024),
    };
    let mut mut_reg = Stage1SelfHostedTcbRegistry::new();
    let mut_handle = admit_packaged_kernel(fx, &mut mut_port, v2_regalloc);
    mut_reg
        .install_verified(mut_handle)
        .expect("install for %inp mutation negative control");
    let mut_err = mutating_dispatch(&mut_reg, &mut_port)
        .expect_err("mutated %inp must fail closed with E_STAGE1_TCB_IO_MUTATED");
    assert_eq!(mut_err.code, E_STAGE1_TCB_IO_MUTATED);
}

#[test]
fn stage0_elf_pvh_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.elf_pvh_v1,
        &fx.elf_pvh_v2_regalloc,
        0x69,
        verify_all_elf_pvh_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_elf_pvh_gate(port, &valid_static_pvh_elf64())
                .map(|_| ())
        },
    );
}

#[test]
fn stage0_wx_seal_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.wx_seal_v1,
        &fx.wx_seal_v2_regalloc,
        0x6B,
        verify_all_wx_seal_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_wx_seal_gate(port, &valid_wx_seal_input_rx_clean())
                .map(|_| ())
        },
    );
}

#[test]
fn stage0_manifest_pin_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.manifest_pin_v1,
        &fx.manifest_pin_v2_regalloc,
        0x6D,
        verify_all_manifest_pin_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_manifest_pin_gate(
                port,
                &valid_manifest_pin_input(STAGE1_MANIFEST_ISA_X86_64, 8, 1),
            )
            .map(|_| ())
        },
    );
}

#[test]
fn stage0_linked_subsumption_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.linked_subsumption_v1,
        &fx.linked_subsumption_v2_regalloc,
        0x6F,
        verify_all_linked_subsumption_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_linked_subsumption_gate(port, &valid_linked_subsumption_input())
                .map(|_| ())
        },
    );
}

#[test]
fn stage0_option_b_custody_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.option_b_custody_v1,
        &fx.option_b_custody_v2_regalloc,
        0x71,
        verify_all_option_b_custody_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_option_b_custody_gate(
                port,
                &valid_option_b_custody_input(42_000, 42_000, 2),
            )
            .map(|_| ())
        },
    );
}

#[test]
fn stage0_resource_bound_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.resource_bound_v1,
        &fx.resource_bound_v2_regalloc,
        0x73,
        verify_all_resource_bound_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_resource_bound_gate(port, &valid_resource_bound_input())
                .map(|_| ())
        },
    );
}

#[test]
fn stage0_sandbox_policy_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.sandbox_policy_v1,
        &fx.sandbox_policy_v2_regalloc,
        0x75,
        verify_all_sandbox_policy_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_sandbox_policy_gate(port, &valid_sandbox_policy_input(true))
                .map(|_| ())
        },
    );
}

#[test]
fn stage0_wasm_t2_admit_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.wasm_t2_admit_v1,
        &fx.wasm_t2_admit_v2_regalloc,
        0x77,
        verify_all_wasm_t2_admit_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_wasm_t2_admit_gate(port, &valid_wasm_t2_admit_input(true))
                .map(|_| ())
        },
    );
}

#[test]
fn stage0_receipt_quorum_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.receipt_quorum_v1,
        &fx.receipt_quorum_v2_regalloc,
        0x79,
        verify_all_receipt_quorum_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_receipt_quorum_gate(port, &valid_receipt_quorum_input())
                .map(|_| ())
        },
    );
}

#[test]
fn stage0_pilot_binding_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.pilot_binding_v1,
        &fx.pilot_binding_v2_regalloc,
        0x7B,
        verify_all_pilot_binding_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_pilot_binding_gate(
                port,
                &valid_pilot_binding_input(STAGE1_PILOT_TIER_T1_NATIVE_BYTES),
            )
            .map(|_| ())
        },
    );
}

#[test]
fn stage0_os_roles_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.os_roles_v1,
        &fx.os_roles_v2_regalloc,
        0x7D,
        verify_all_os_roles_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_os_roles_gate(port, &valid_os_roles_input(true, true))
                .map(|_| ())
        },
    );
}

#[test]
fn stage0_claim_registry_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.claim_registry_v1,
        &fx.claim_registry_v2_regalloc,
        0x7F,
        verify_all_claim_registry_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_claim_registry_gate(port, &valid_claim_registry_input(true, true))
                .map(|_| ())
        },
    );
}

#[test]
fn stage0_binary_delta_gate_1bit_tamper_refusal_and_baseline_to_regalloc_hotswap() {
    let fx = Stage1CutoverFixture::get();
    assert_1bit_tamper_refusal_and_hotswap(
        fx,
        &fx.binary_delta_v1,
        &fx.binary_delta_v2_regalloc,
        0x81,
        verify_all_binary_delta_gate_vectors,
        |reg, port| {
            reg.dispatch_stage1_binary_delta_gate(port, &valid_binary_delta_input())
                .map(|_| ())
        },
    );
}
