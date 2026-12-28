#![forbid(unsafe_code)]
//! Closed Autonomous Verified Store-Optimization Loop (`noble store optimize-loop`).
//!
//! End-to-end 5-stage autonomous verified RSI loop over Noble's content-addressed store:
//! 1. **Spec Freeze & Reflect:** Parse target 4-arg StoreWorld `.nssa` kernel, compute immutable
//!    alpha-normalized `spec_id` (`nssa_merkle`), and freeze the reference semantic oracle.
//! 2. **Candidate Generation:** Lower `baseline` (current active realization) and `regalloc`
//!    (optimized candidate) via untrusted `noble-lower`, plus optional deterministic hostile
//!    mutant injection to prove the pre-proof ChaosControl DST kill gate.
//! 3. **ChaosControl DST Pre-Falsifier & Counterexample Shrinker:** Seeded deterministic
//!    differential testing (`>= 128` vectors) on live hardware x86-64 silicon against the frozen
//!    `.nssa` semantic oracle, with 2-level `ddmin` delta-debugging counterexample shrinking
//!    BEFORE invoking Lean 4.35 (`dst_falsified: true, lean_invoked: false` in `< 50 ms`).
//! 4. **Lean 4.35 Formal Proof & `.npkg` v3 Packaging:** Compile real Lean 4.35 code-bound `NLD1`
//!    proofs + `.npkg` v3 containers bound to the exact immutable `spec_id`.
//! 5. **CAS Store Publish & Live Atomic W^X Hot-Swap:** Publish `.npkg` v3 blobs to `store-dir`,
//!    admit solely through Stage 0's single audited funnel
//!    (`noble_embed::stage1_store_boot::{admit_stage1_tcb_kernel, Stage1SelfHostedTcbRegistry}`),
//!    verify live silicon execution on Gen 1, check Pareto improvement & `spec_id` immutability,
//!    atomically W^X hot-swap Gen 1 -> Gen 2 via `hot_swap_verified_and_revoke`, prove Gen 1 RX
//!    revocation (`GuardUnmapped`), and verify 100% live silicon parity on Gen 2.
//!
//! Security & Hygiene Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `#[cfg(test)]`, ZERO `..` wildcards.
//! - Zero direct calls to `verify_npkg_v3_and_admit`, `wx_seal_rx_after_verify`, or raw
//!   `mprotect(..., PROT_EXEC)` (Gate 17 100% green).

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use noble_embed::spec_hotswap::{
    RevocableExecMemoryPort, RevocableInMemoryExecPort, RevocableRxState,
    E_EXEC_MEM_ALREADY_REVOKED,
};
use noble_embed::stage1_store_boot::{
    admit_stage1_tcb_kernel, encode_stage1_binary_delta, encode_stage1_claim_registry,
    encode_stage1_lms_envelope, encode_stage1_nssa_definit, encode_stage1_os_roles,
    encode_stage1_pilot_binding, encode_stage1_receipt_quorum, encode_stage1_resource_bound,
    encode_stage1_sandbox_policy, encode_stage1_wasm_t2_admit, Stage1BinaryDeltaInput,
    Stage1CallArgs, Stage1ClaimRegistryInput, Stage1DispatchPolicy, Stage1ElfPvhSummary,
    Stage1LmsEnvelopeInput, Stage1NssaDefInitInput, Stage1OsRolesInput, Stage1PilotBindingInput,
    Stage1ReceiptQuorumInput, Stage1ResourceBoundInput, Stage1SandboxPolicyInput,
    Stage1SealedExec4ArgPort, Stage1SelfHostedTcbRegistry, Stage1TcbRole, Stage1WasmT2AdmitInput,
    E_STAGE1_TCB_INPUT_TOO_LARGE, E_STAGE1_TCB_KERNEL_NOT_ADMITTED,
    E_STAGE1_TCB_SEAL_STATE_INVALID, STAGE1_BINARY_DELTA_HEADER_BYTES,
    STAGE1_BINARY_DELTA_MAGIC_LE, STAGE1_BINARY_DELTA_MAX_DECLS, STAGE1_BINARY_DELTA_MAX_EXPRS,
    STAGE1_BINARY_DELTA_MAX_LEVELS, STAGE1_BINARY_DELTA_MAX_NAMES,
    STAGE1_BINARY_DELTA_MAX_RECURSION_DEPTH, STAGE1_BINARY_DELTA_MAX_STRINGS,
    STAGE1_BINARY_DELTA_MAX_ULEB_WIDTH, STAGE1_BINARY_DELTA_VERSION_V1, STAGE1_CLAIM_DAG_CYCLE_BIT,
    STAGE1_CLAIM_KIND_BYTE_REFINEMENT, STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED,
    STAGE1_CLAIM_REGISTRY_SCHEMA_V2, STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT,
    STAGE1_CLAIM_VERMILION_Z3_INVOKED_BIT, STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT,
    STAGE1_LMS_ENVELOPE_MAGIC, STAGE1_NSSA_DEFINIT_MAGIC, STAGE1_OPTION_B_NANODA_STACK_BYTES,
    STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT, STAGE1_OS_ROLES_DMA_DOUBLE_FETCH_BIT,
    STAGE1_OS_ROLES_DMA_VOLATILE_BIT, STAGE1_OS_ROLES_MAX_CALLEE_COUNT,
    STAGE1_OS_ROLES_MAX_CALL_DEPTH, STAGE1_OS_ROLES_MAX_FRAME_BYTES,
    STAGE1_OS_ROLES_PERMIT_AUTHORITY_BOUND_BIT, STAGE1_OS_ROLES_PERMIT_CONSUMES_BIT,
    STAGE1_OS_ROLES_SCHEMA_V2, STAGE1_PILOT_BINDING_SCHEMA_V1, STAGE1_PILOT_ISA_WASM32,
    STAGE1_PILOT_ISA_X86_64, STAGE1_PILOT_PROFILE_PORTABLE_WASM_T2,
    STAGE1_PILOT_PROFILE_RTL_HARDWARE, STAGE1_PILOT_PROFILE_STATIC_PVH,
    STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE, STAGE1_PILOT_REQUIRED_RESIDUAL_T1_RTL,
    STAGE1_PILOT_REQUIRED_RESIDUAL_T2_WASM, STAGE1_PILOT_TIER_T1_NATIVE_BYTES,
    STAGE1_PILOT_TIER_T1_RTL_HARDWARE, STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE,
    STAGE1_RECEIPT_DEPTH_COMPILATION_VERIFIED, STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED,
    STAGE1_RECEIPT_DEPTH_STATEMENT_CHECKED, STAGE1_RECEIPT_PERMITTED_AXIOM_MASK,
    STAGE1_RECEIPT_PROV_MEASURED_NO_SMT, STAGE1_RECEIPT_PROV_MEASURED_SMT,
    STAGE1_RECEIPT_QUORUM_REQUIRED_MASK, STAGE1_RECEIPT_Z3_NULL, STAGE1_RECEIPT_Z3_TRUE,
    STAGE1_RESOURCE_MAX_CALL_DEPTH, STAGE1_RESOURCE_MAX_CODE_BYTES,
    STAGE1_RESOURCE_MAX_STACK_BYTES, STAGE1_RESOURCE_MAX_STEP_BUDGET,
    STAGE1_SANDBOX_ISO_HAS_STAGED_BASE, STAGE1_SANDBOX_ISO_REQUIRED_BASE_MASK,
    STAGE1_SANDBOX_MAX_CPU_SECONDS, STAGE1_SANDBOX_MAX_EXPORT_BYTES, STAGE1_SANDBOX_MAX_NPROC,
    STAGE1_SANDBOX_MAX_RAM_BYTES, STAGE1_SANDBOX_MAX_SECCOMP_BPF_BYTES,
    STAGE1_SANDBOX_MAX_TMPFS_BYTES, STAGE1_SANDBOX_MAX_WALL_TIMEOUT_MS, STAGE1_SANDBOX_MOUNT_BASE,
    STAGE1_SANDBOX_MOUNT_IN, STAGE1_SANDBOX_MOUNT_NIX_STORE, STAGE1_SANDBOX_MOUNT_TMP,
    STAGE1_SANDBOX_MOUNT_WORK, STAGE1_SANDBOX_STAGE_DIR_MODE, STAGE1_SANDBOX_STAGE_FILE_MODE,
    STAGE1_WASM_T2_IMPORT_POLICY_DENY_ALL, STAGE1_WASM_T2_IMPORT_POLICY_ENV_MEM_ONLY,
    STAGE1_WASM_T2_MAGIC_LE, STAGE1_WASM_T2_MAX_MODULE_BYTES,
    STAGE1_WASM_T2_REQUIRED_MASK_HOST_JIT, STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP,
    STAGE1_WASM_T2_TIER_HOST_JIT, STAGE1_WASM_T2_TIER_VERIFIED_INTERP, STAGE1_WASM_T2_VERSION_LE,
};
use noble_embed::EmbedError;
use noble_lower::flat_eval::{eval_store_world_ast_flat_regions, FlatMemRegion};
use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_ssa_ast::{parse_store_world_ssa, StoreWorldSsaProgram};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NPKG_MAX_FILE_BYTES,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
};
use noble_verify_core::option_b_dag::{decode_hex32_strict, ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::ports::{
    ExecMemoryError, ExecMemoryPort, ExecRegionId, SealedExecRegion, WxPageState,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde::{Deserialize, Serialize};

/// Canonical schema identifier for closed autonomous RSI store-optimization receipts.
pub const AUTONOMOUS_RSI_LOOP_SCHEMA_V1: &str = "noble-autonomous-rsi-loop/v1";

/// Domain separator for deterministic `receipt_blake3` computation.
const RECEIPT_BLAKE3_DOMAIN: &[u8] = b"noble-autonomous-rsi-loop-receipt/v1\0";

/// Default deterministic seed for ChaosControl pre-falsification DST.
pub const DEFAULT_RSI_DST_SEED: u64 = 0x0052_5349_2400_0001;

/// Default ChaosControl DST vector count (`>= 128`).
pub const DEFAULT_RSI_DST_VECTOR_COUNT: usize = 160;

/// Minimum required ChaosControl DST vector count.
pub const MIN_RSI_DST_VECTOR_COUNT: usize = 128;

const MAX_NSSA_FILE_BYTES: u64 = 2 * 1024 * 1024;
const MAX_BASE_LEAN_BYTES: u64 = 64 * 1024 * 1024;
const MAX_ORACLE_LOOP_ITERS: u64 = 100_000;
const MAX_LIVE_PARITY_VECTORS: usize = 16;

const RSI_LEAN_CODE_DEF: &str = "RsiStoreLoop.rsiCode";
const RSI_LEAN_PRED_NAME: &str = "RsiStoreLoop.rsiX86PicRetSafe";
const RSI_LEAN_TARGET_ROOT: &str = "RsiStoreLoop.rsi_x86_pic_ret_safe";

const RSI_LEAN_BASE_SRC: &str = r#"
def rsiBaseChunkEndsRet : List UInt8 → Bool
  | [] => false
  | [b] => b == 0xC3
  | _ :: rest => rsiBaseChunkEndsRet rest

def rsiBaseAnchor : List (List UInt8) → Bool
  | [] => false
  | [c] => rsiBaseChunkEndsRet c
  | c :: rest =>
    match c with
    | [] => false
    | _ :: _ => rsiBaseAnchor rest

theorem rsi_base_anchor_thm : rsiBaseAnchor [[0x55], [0xC3]] = true := by rfl
"#;

const RSI_LEAN_SEM_SRC: &str = r#"
namespace RsiStoreLoop

def chunkEndsRet : List UInt8 → Bool
  | [] => false
  | [b] => b == 0xC3
  | _ :: rest => chunkEndsRet rest

def rsiX86PicRetSafe : List (List UInt8) → Bool
  | [] => false
  | [c] => chunkEndsRet c
  | c :: rest =>
    match c with
    | [] => false
    | _ :: _ => rsiX86PicRetSafe rest

"#;

const SENTINEL_RBX: u64 = 0x1111_2222_3333_4444;
const SENTINEL_RBP: u64 = 0x2222_3333_4444_5555;
const SENTINEL_R12: u64 = 0x3333_4444_5555_6666;
const SENTINEL_R13: u64 = 0x4444_5555_6666_7777;
const SENTINEL_R14: u64 = 0x5555_6666_7777_8888;
const SENTINEL_R15: u64 = 0x6666_7777_8888_9999;

static EPHEMERAL_SEQ: AtomicU64 = AtomicU64::new(1);

/// Configuration for [`run_autonomous_rsi_store_loop`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AutonomousRsiLoopConfig {
    pub kernel_path: PathBuf,
    pub role: Stage1TcbRole,
    pub store_dir: PathBuf,
    pub inject_mutant: bool,
    pub dst_seed: u64,
    pub dst_vector_count: usize,
}

impl AutonomousRsiLoopConfig {
    pub fn new(kernel_path: PathBuf, role: Stage1TcbRole, store_dir: PathBuf) -> Self {
        Self {
            kernel_path,
            role,
            store_dir,
            inject_mutant: false,
            dst_seed: DEFAULT_RSI_DST_SEED,
            dst_vector_count: DEFAULT_RSI_DST_VECTOR_COUNT,
        }
    }
}

/// Minimized deterministic counterexample witness produced by ChaosControl DST `ddmin`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DstCounterexampleWitness {
    pub op: i64,
    pub arg: i64,
    pub expected_rc: i64,
    pub actual_rc: i64,
    pub original_vector_count: usize,
    pub shrunk_vector_count: usize,
    pub shrunk_payload_bytes: usize,
    pub shrink_evaluations: usize,
    pub counterexample_blake3: String,
}

/// ChaosControl DST pre-falsification verdict for a single lowered candidate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DstCandidateVerdict {
    pub candidate_label: String,
    pub dst_falsified: bool,
    pub lean_invoked: bool,
    pub vectors_tested: usize,
    pub vectors_passed: usize,
    pub elapsed_us: u64,
    pub counterexample: Option<DstCounterexampleWitness>,
}

/// Deterministic JSON receipt (`noble-autonomous-rsi-loop/v1`) emitted by
/// [`run_autonomous_rsi_store_loop`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AutonomousRsiLoopReceipt {
    pub schema: String,
    pub role: String,
    pub symbol_name: String,
    pub kernel_fn_name: String,
    pub spec_id: String,
    pub spec_id_before: String,
    pub spec_id_after: String,
    pub spec_id_preserved: bool,
    pub baseline_npkg_blake3: String,
    pub candidate_npkg_blake3: String,
    pub baseline_exec_text_blake3: String,
    pub candidate_exec_text_blake3: String,
    pub dst_seed: u64,
    pub dst_vectors_passed: usize,
    pub dst_mutant_injected: bool,
    pub dst_mutant_killed: bool,
    pub dst_mutant_lean_skipped: bool,
    pub dst_mutant_kill_us: u64,
    pub dst_shrunk_counterexample_len: usize,
    pub dst_mutant_verdict: Option<DstCandidateVerdict>,
    pub dst_candidate_verdict: DstCandidateVerdict,
    pub baseline_code_bytes: usize,
    pub candidate_code_bytes: usize,
    pub code_bytes_saved: usize,
    pub baseline_stack_bound_bytes: usize,
    pub candidate_stack_bound_bytes: usize,
    pub pareto_improved: bool,
    pub gen1_live_vectors_verified: usize,
    pub gen2_live_vectors_verified: usize,
    pub hotswap_old_generation: u64,
    pub hotswap_new_generation: u64,
    pub old_generation_revoked: bool,
    pub active_rx_regions_after_hotswap: usize,
    pub revoked_rx_regions_after_hotswap: usize,
    pub store_baseline_npkg_path: String,
    pub store_candidate_npkg_path: String,
    pub receipt_blake3: String,
}

/// Parses a CLI `--role <ROLE>` string into a closed [`Stage1TcbRole`].
pub fn parse_stage1_tcb_role(raw: &str) -> Result<Stage1TcbRole, String> {
    let normalized = raw.trim().replace('-', "_");
    for role in Stage1TcbRole::ALL {
        if role.as_str() == normalized {
            return Ok(role);
        }
    }
    let valid: Vec<&'static str> = Stage1TcbRole::ALL.iter().map(|r| r.as_str()).collect();
    Err(format!(
        "E_RSI_UNKNOWN_ROLE: unknown Stage-1 TCB role `{raw}` (expected one of: {})",
        valid.join(", ")
    ))
}

/// Computes the canonical domain-separated `receipt_blake3` over all semantic fields of
/// [`AutonomousRsiLoopReceipt`] (ZERO `..` wildcards).
pub fn compute_autonomous_rsi_receipt_blake3(receipt: &AutonomousRsiLoopReceipt) -> String {
    let AutonomousRsiLoopReceipt {
        schema,
        role,
        symbol_name,
        kernel_fn_name,
        spec_id,
        spec_id_before,
        spec_id_after,
        spec_id_preserved,
        baseline_npkg_blake3,
        candidate_npkg_blake3,
        baseline_exec_text_blake3,
        candidate_exec_text_blake3,
        dst_seed,
        dst_vectors_passed,
        dst_mutant_injected,
        dst_mutant_killed,
        dst_mutant_lean_skipped,
        dst_mutant_kill_us: _,
        dst_shrunk_counterexample_len,
        dst_mutant_verdict: _,
        dst_candidate_verdict: _,
        baseline_code_bytes,
        candidate_code_bytes,
        code_bytes_saved,
        baseline_stack_bound_bytes,
        candidate_stack_bound_bytes,
        pareto_improved,
        gen1_live_vectors_verified,
        gen2_live_vectors_verified,
        hotswap_old_generation,
        hotswap_new_generation,
        old_generation_revoked,
        active_rx_regions_after_hotswap,
        revoked_rx_regions_after_hotswap,
        store_baseline_npkg_path: _,
        store_candidate_npkg_path: _,
        receipt_blake3: _,
    } = receipt;

    let mut h = blake3::Hasher::new();
    h.update(RECEIPT_BLAKE3_DOMAIN);
    let update_str = |h: &mut blake3::Hasher, s: &str| {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    update_str(&mut h, schema);
    update_str(&mut h, role);
    update_str(&mut h, symbol_name);
    update_str(&mut h, kernel_fn_name);
    update_str(&mut h, spec_id);
    update_str(&mut h, spec_id_before);
    update_str(&mut h, spec_id_after);
    h.update(&[u8::from(*spec_id_preserved)]);
    update_str(&mut h, baseline_npkg_blake3);
    update_str(&mut h, candidate_npkg_blake3);
    update_str(&mut h, baseline_exec_text_blake3);
    update_str(&mut h, candidate_exec_text_blake3);
    h.update(&dst_seed.to_le_bytes());
    h.update(&(*dst_vectors_passed as u64).to_le_bytes());
    h.update(&[u8::from(*dst_mutant_injected)]);
    h.update(&[u8::from(*dst_mutant_killed)]);
    h.update(&[u8::from(*dst_mutant_lean_skipped)]);
    h.update(&(*dst_shrunk_counterexample_len as u64).to_le_bytes());
    h.update(&(*baseline_code_bytes as u64).to_le_bytes());
    h.update(&(*candidate_code_bytes as u64).to_le_bytes());
    h.update(&(*code_bytes_saved as u64).to_le_bytes());
    h.update(&(*baseline_stack_bound_bytes as u64).to_le_bytes());
    h.update(&(*candidate_stack_bound_bytes as u64).to_le_bytes());
    h.update(&[u8::from(*pareto_improved)]);
    h.update(&(*gen1_live_vectors_verified as u64).to_le_bytes());
    h.update(&(*gen2_live_vectors_verified as u64).to_le_bytes());
    h.update(&hotswap_old_generation.to_le_bytes());
    h.update(&hotswap_new_generation.to_le_bytes());
    h.update(&[u8::from(*old_generation_revoked)]);
    h.update(&(*active_rx_regions_after_hotswap as u64).to_le_bytes());
    h.update(&(*revoked_rx_regions_after_hotswap as u64).to_le_bytes());
    encode_hex(h.finalize().as_bytes())
}

/// Verifies `receipt.receipt_blake3` matches [`compute_autonomous_rsi_receipt_blake3`].
pub fn verify_autonomous_rsi_receipt_blake3(receipt: &AutonomousRsiLoopReceipt) -> bool {
    receipt.schema == AUTONOMOUS_RSI_LOOP_SCHEMA_V1
        && receipt.receipt_blake3 == compute_autonomous_rsi_receipt_blake3(receipt)
}

/// Deterministic 64-bit SplitMix64 PRNG (zero ambient entropy).
#[derive(Clone, Copy, Debug)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    fn next_u64(&mut self) -> u64 {
        const ROUNDS: [(u32, u64); 2] = [(30, 0xBF58_476D_1CE4_E5B9), (27, 0x94D0_49BB_1331_11EB)];
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = ROUNDS.iter().fold(self.state, |acc, &(shift, mul)| {
            (acc ^ (acc >> shift)).wrapping_mul(mul)
        });
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        bound
            .checked_sub(1)
            .map_or(0, |_| (self.next_u64() as usize) % bound)
    }
}

#[derive(Clone, Debug)]
struct DstVector {
    ctx_init: Vec<u8>,
    io: Vec<u8>,
    op: i64,
    arg: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct EvalOutcome {
    rc: i64,
    ctx_out: Vec<u8>,
}

fn unique_ephemeral_tag() -> String {
    let pid = std::process::id();
    let seq = EPHEMERAL_SEQ.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    format!("{pid}-{seq}-{nanos}")
}

fn align_up(v: usize, align: usize) -> usize {
    if align == 0 {
        return v;
    }
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v.saturating_add(align - rem)
    }
}

pub fn reject_symlink_if_exists_tagged(
    path: &Path,
    label: &str,
    symlink_code: &'static str,
    io_code: &'static str,
) -> Result<(), (&'static str, String)> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                Err((
                    symlink_code,
                    format!("refusing symlink for {label} `{}`", path.display()),
                ))
            } else {
                Ok(())
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err((
            io_code,
            format!("failed inspecting {label} `{}`: {e}", path.display()),
        )),
    }
}

fn reject_symlink_if_exists(path: &Path, label: &str) -> Result<(), String> {
    reject_symlink_if_exists_tagged(path, label, "E_RSI_SYMLINK_REJECTED", "E_RSI_IO")
        .map_err(|(code, msg)| format!("{code}: {msg}"))
}

fn read_regular_file_bounded(path: &Path, max_bytes: u64, label: &str) -> Result<Vec<u8>, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("E_RSI_IO: failed stat on {label} `{}`: {e}", path.display()))?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(format!(
            "E_RSI_NOT_REGULAR_FILE: {label} `{}` must be a regular file",
            path.display()
        ));
    }
    if meta.len() > max_bytes {
        return Err(format!(
            "E_RSI_FILE_TOO_LARGE: {label} `{}` ({} B) exceeds limit ({max_bytes} B)",
            path.display(),
            meta.len()
        ));
    }
    let file = fs::File::open(path)
        .map_err(|e| format!("E_RSI_IO: failed opening {label} `{}`: {e}", path.display()))?;
    let cap = usize::try_from(meta.len()).unwrap_or(0);
    let mut buf = Vec::with_capacity(cap);
    let mut limited = file.take(max_bytes.saturating_add(1));
    limited
        .read_to_end(&mut buf)
        .map_err(|e| format!("E_RSI_IO: failed reading {label} `{}`: {e}", path.display()))?;
    if u64::try_from(buf.len()).unwrap_or(u64::MAX) > max_bytes {
        return Err(format!(
            "E_RSI_FILE_TOO_LARGE: {label} `{}` grew past limit ({max_bytes} B)",
            path.display()
        ));
    }
    Ok(buf)
}

pub fn reject_symlinks_in_ancestors_tagged(
    path: &Path,
    label: &str,
    symlink_code: &'static str,
    io_code: &'static str,
) -> Result<(), (&'static str, String)> {
    let mut prefix = PathBuf::new();
    for component in path.components() {
        prefix.push(component);
        reject_symlink_if_exists_tagged(&prefix, label, symlink_code, io_code)?;
    }
    Ok(())
}

pub fn write_file_atomic_checked_tagged(
    path: &Path,
    bytes: &[u8],
    symlink_code: &'static str,
    io_code: &'static str,
) -> Result<(), (&'static str, String)> {
    const MAX_TEMP_ATTEMPTS: usize = 32;

    reject_symlink_if_exists_tagged(path, "target file", symlink_code, io_code)?;
    let parent = path.parent().ok_or_else(|| {
        (
            io_code,
            format!("target path `{}` has no parent directory", path.display()),
        )
    })?;
    if !parent.as_os_str().is_empty() {
        reject_symlinks_in_ancestors_tagged(parent, "parent dir", symlink_code, io_code)?;
        fs::create_dir_all(parent).map_err(|e| {
            (
                io_code,
                format!("failed creating directory `{}`: {e}", parent.display()),
            )
        })?;
        reject_symlinks_in_ancestors_tagged(parent, "parent dir", symlink_code, io_code)?;
    }

    let mut opened: Option<(PathBuf, fs::File)> = None;
    for attempt in 0..MAX_TEMP_ATTEMPTS {
        let candidate = parent.join(format!(".tmp-{}-{attempt}.part", unique_ephemeral_tag()));
        reject_symlink_if_exists_tagged(&candidate, "temp file", symlink_code, io_code)?;
        let mut opts = fs::OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt as _;
            opts.custom_flags(noble_store_core::fs_slot::o_nofollow_flag());
        }
        match opts.open(&candidate) {
            Ok(file) => {
                opened = Some((candidate, file));
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err((
                    io_code,
                    format!(
                        "failed creating exclusive temp file `{}`: {e}",
                        candidate.display()
                    ),
                ));
            }
        }
    }
    let (tmp, mut file) = opened.ok_or_else(|| {
        (
            io_code,
            format!(
                "exhausted {MAX_TEMP_ATTEMPTS} unique temp file attempts under `{}`",
                parent.display()
            ),
        )
    })?;

    if let Err(e) = file.write_all(bytes).and_then(|()| file.sync_all()) {
        drop(file);
        let _ = fs::remove_file(&tmp);
        return Err((
            io_code,
            format!("failed writing and syncing `{}`: {e}", tmp.display()),
        ));
    }
    drop(file);

    if let Err(err) = reject_symlink_if_exists_tagged(path, "target file", symlink_code, io_code) {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }
    if let Err(e) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err((
            io_code,
            format!(
                "failed renaming `{}` -> `{}`: {e}",
                tmp.display(),
                path.display()
            ),
        ));
    }

    let dir_to_sync = if parent.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent
    };
    let mut dir_opts = fs::OpenOptions::new();
    dir_opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        dir_opts.custom_flags(noble_store_core::fs_slot::o_nofollow_flag());
    }
    let dir_handle = dir_opts.open(dir_to_sync).map_err(|e| {
        (
            io_code,
            format!(
                "failed opening parent dir `{}` for fsync: {e}",
                dir_to_sync.display()
            ),
        )
    })?;
    dir_handle.sync_all().map_err(|e| {
        (
            io_code,
            format!(
                "failed fsyncing parent dir `{}` after rename: {e}",
                dir_to_sync.display()
            ),
        )
    })?;
    Ok(())
}

fn write_file_atomic_checked(path: &Path, bytes: &[u8]) -> Result<(), String> {
    write_file_atomic_checked_tagged(path, bytes, "E_RSI_SYMLINK_REJECTED", "E_RSI_IO")
        .map_err(|(code, msg)| format!("{code}: {msg}"))
}

#[cfg(unix)]
pub fn write_ephemeral_exec_elf_tagged(
    run_dir: &Path,
    prefix: &str,
    elf_bytes: &[u8],
    symlink_code: &'static str,
    io_code: &'static str,
) -> Result<PathBuf, (&'static str, String)> {
    use std::os::unix::fs::PermissionsExt as _;

    reject_symlink_if_exists_tagged(run_dir, "run dir", symlink_code, io_code)?;
    fs::create_dir_all(run_dir).map_err(|e| {
        (
            io_code,
            format!("failed creating `{}`: {e}", run_dir.display()),
        )
    })?;
    let elf_path = run_dir.join(format!("{prefix}-{}.elf", unique_ephemeral_tag()));
    reject_symlink_if_exists_tagged(&elf_path, "ephemeral exec ELF", symlink_code, io_code)?;
    fs::write(&elf_path, elf_bytes).map_err(|e| {
        (
            io_code,
            format!("failed writing `{}`: {e}", elf_path.display()),
        )
    })?;
    if let Err(e) = fs::set_permissions(&elf_path, fs::Permissions::from_mode(0o700)) {
        let _ = fs::remove_file(&elf_path);
        return Err((
            io_code,
            format!("failed chmod 0700 `{}`: {e}", elf_path.display()),
        ));
    }
    Ok(elf_path)
}

/// Compute canonical 4-layer (`spec_id`, `contract_id`, `abi_id`) BLAKE3 identities
/// for a parsed [`StoreWorldSsaProgram`].
pub fn compute_store_world_4layer_identities(
    prog: &StoreWorldSsaProgram,
    role_domain: Option<&str>,
    abi_profile_tag: &[u8],
) -> Result<([u8; 32], [u8; 32], [u8; 32]), String> {
    let spec_id = decode_hex32_strict(prog.ssa_blake3())
        .map_err(|e| format!("invalid ssa_blake3 digest: {e}"))?;

    let mut contract_hasher = blake3::Hasher::new();
    contract_hasher.update(b"noble-contract/v1\0");
    contract_hasher.update(&spec_id);
    if let Some(role) = role_domain {
        contract_hasher.update(role.as_bytes());
    }
    contract_hasher.update(&(prog.arity() as u64).to_le_bytes());
    contract_hasher.update(&(prog.num_slots() as u64).to_le_bytes());
    contract_hasher.update(&(prog.ret_slot() as u64).to_le_bytes());
    let contract_id = *contract_hasher.finalize().as_bytes();

    let mut abi_hasher = blake3::Hasher::new();
    abi_hasher.update(b"noble-abi/v1\0");
    abi_hasher.update(&contract_id);
    abi_hasher.update(abi_profile_tag);
    let abi_id = *abi_hasher.finalize().as_bytes();

    Ok((spec_id, contract_id, abi_id))
}

fn compute_4layer_identities(
    prog: &StoreWorldSsaProgram,
    role: Stage1TcbRole,
) -> Result<([u8; 32], [u8; 32], [u8; 32]), String> {
    compute_store_world_4layer_identities(
        prog,
        Some(role.as_str()),
        b"x86_64-avx2\0sysv_amd64_storeworld_4arg",
    )
    .map_err(|e| format!("E_RSI_SPEC_ID: {e}"))
}

fn extract_4arg_buffer_sizes(prog: &StoreWorldSsaProgram) -> (usize, usize) {
    let pre = prog.entry_pre();
    let find_sz = |arg_idx: usize, default_sz: usize| -> usize {
        pre.writable_const
            .iter()
            .chain(pre.readable_const.iter())
            .find(|&&(idx, _)| idx == arg_idx)
            .map_or(default_sz, |&(_, sz)| {
                usize::try_from(sz).unwrap_or(default_sz).max(64)
            })
    };
    (find_sz(0, 256), find_sz(1, 256))
}

fn eval_spec_oracle(prog: &StoreWorldSsaProgram, vec: &DstVector) -> Result<EvalOutcome, String> {
    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;

    let mut regions = [
        FlatMemRegion::writable(CTX_BASE, vec.ctx_init.clone()),
        FlatMemRegion::read_only(IO_BASE, vec.io.clone()),
    ];
    let args = [
        CTX_BASE,
        IO_BASE,
        u64::from_le_bytes(vec.op.to_le_bytes()),
        u64::from_le_bytes(vec.arg.to_le_bytes()),
    ];
    let rc_u64 =
        eval_store_world_ast_flat_regions(prog, &args, &mut regions, MAX_ORACLE_LOOP_ITERS)
            .map_err(|e| format!("E_RSI_ORACLE_EVAL: {e}"))?;
    let rc = i64::from_le_bytes(rc_u64.to_le_bytes());
    let ctx_out = regions[0].bytes.clone();
    Ok(EvalOutcome { rc, ctx_out })
}

fn write_le_bytes(buf: &mut [u8], off: usize, bytes: &[u8]) {
    if let Some(dst) = buf.get_mut(off..off.saturating_add(bytes.len())) {
        dst.copy_from_slice(bytes);
    }
}

fn push_encoded_vector(
    vectors: &mut Vec<DstVector>,
    ctx_len: usize,
    io_len: usize,
    encoded: &[u8],
    in_len: i64,
) {
    vectors.push(make_encoded_vector(ctx_len, io_len, encoded, in_len, 0));
}

fn dst_random_bytes(rng: &mut SplitMix64, len: usize) -> Vec<u8> {
    let mut buf = vec![0u8; len];
    for chunk in buf.chunks_mut(8) {
        let w = rng.next_u64().to_le_bytes();
        chunk.copy_from_slice(&w[..chunk.len()]);
    }
    buf
}

fn dst_maybe_corrupt_mask(rng: &mut SplitMix64, denom: usize, mask: u64, bad_bit: u64) -> u64 {
    if rng.next_usize(denom) == 0 {
        mask | bad_bit
    } else {
        mask & rng.next_u64()
    }
}

fn dst_maybe_step_u64(
    rng: &mut SplitMix64,
    denom: usize,
    base: u64,
    dec: u64,
    add_mod: u64,
) -> u64 {
    if rng.next_usize(denom) == 0 {
        base.saturating_sub(dec)
    } else {
        base.saturating_add(rng.next_u64() % add_mod)
    }
}

fn dst_maybe_zero_hash32_if(rng: &mut SplitMix64, cond: bool, denom: usize, fill: u8) -> [u8; 32] {
    if cond && rng.next_usize(denom) == 0 {
        [0u8; 32]
    } else {
        [fill; 32]
    }
}

fn make_cic_vector(
    ctx_len: usize,
    io_len: usize,
    op: i64,
    fill: impl FnOnce(&mut [u8]),
) -> DstVector {
    let mut io = vec![0u8; io_len];
    fill(&mut io);
    DstVector {
        ctx_init: vec![0u8; ctx_len],
        io,
        op,
        arg: 128,
    }
}

fn make_cic_budget_vector(
    ctx_len: usize,
    io_len: usize,
    fuel: u64,
    arena: u64,
    whnf: u32,
    univ: u32,
) -> DstVector {
    make_cic_vector(ctx_len, io_len, 0, |io| {
        write_le_bytes(io, 0, &fuel.to_le_bytes());
        write_le_bytes(io, 8, &arena.to_le_bytes());
        write_le_bytes(io, 16, &whnf.to_le_bytes());
        write_le_bytes(io, 20, &univ.to_le_bytes());
    })
}

fn make_cic_overlay_vector(
    ctx_len: usize,
    io_len: usize,
    root_mono: u32,
    has_sorry: u32,
    has_native: u32,
    mask: u32,
    base_nz: u32,
    overlay_nz: u32,
    shadows: u32,
) -> DstVector {
    make_cic_vector(ctx_len, io_len, 1, |io| {
        for (idx, val) in [
            root_mono, has_sorry, has_native, mask, base_nz, overlay_nz, shadows,
        ]
        .into_iter()
        .enumerate()
        {
            write_le_bytes(io, idx * 4, &val.to_le_bytes());
        }
    })
}

fn make_cic_delta_vector(
    ctx_len: usize,
    io_len: usize,
    code_len: u64,
    exp_nz: u32,
    mean_nz: u32,
    code_eq: u32,
    mean_eq: u32,
    stmt_eq: u32,
) -> DstVector {
    make_cic_vector(ctx_len, io_len, 2, |io| {
        write_le_bytes(io, 0, &code_len.to_le_bytes());
        for (idx, val) in [exp_nz, mean_nz, code_eq, mean_eq, stmt_eq]
            .into_iter()
            .enumerate()
        {
            write_le_bytes(io, 8 + idx * 4, &val.to_le_bytes());
        }
    })
}

fn dst_maybe_zero_hash32(rng: &mut SplitMix64, zero_denom: usize, fill: u8) -> [u8; 32] {
    if rng.next_usize(zero_denom) == 0 {
        [0u8; 32]
    } else {
        [fill; 32]
    }
}

fn dst_boundary_u64(rng: &mut SplitMix64, limit: u64, over_span: u64) -> u64 {
    match rng.next_usize(4) {
        0 => 0,
        1 => 1 + (rng.next_u64() % limit),
        2 => limit,
        _ => limit + 1 + (rng.next_u64() % over_span),
    }
}

fn dst_pick_u32(rng: &mut SplitMix64, choices: &[u32]) -> u32 {
    choices[rng.next_usize(choices.len())]
}

fn make_encoded_vector(
    ctx_len: usize,
    io_len: usize,
    encoded: &[u8],
    op: i64,
    arg: i64,
) -> DstVector {
    let mut io = vec![0u8; io_len];
    let copy_len = encoded.len().min(io_len);
    io[..copy_len].copy_from_slice(&encoded[..copy_len]);
    DstVector {
        ctx_init: vec![0u8; ctx_len],
        io,
        op,
        arg,
    }
}

#[derive(Clone, Copy, Debug)]
struct ElfPvhPhdrSpec {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_paddr: u64,
    p_filesz: u64,
    p_memsz: u64,
}

fn build_elf64_pvh_image(
    e_type: u16,
    e_machine: u16,
    e_entry: u64,
    e_phoff: u64,
    phdrs: &[ElfPvhPhdrSpec],
    total_len: usize,
) -> Vec<u8> {
    let min_len = 64usize
        .saturating_add(phdrs.len().saturating_mul(56))
        .max(total_len);
    let mut img = vec![0u8; min_len];
    img[0..4].copy_from_slice(b"\x7fELF");
    img[4] = 2; // ELFCLASS64
    img[5] = 1; // ELFDATA2LSB
    img[6] = 1; // EV_CURRENT
    write_le_bytes(&mut img, 16, &e_type.to_le_bytes());
    write_le_bytes(&mut img, 18, &e_machine.to_le_bytes());
    write_le_bytes(&mut img, 20, &1u32.to_le_bytes()); // EV_CURRENT
    write_le_bytes(&mut img, 24, &e_entry.to_le_bytes());
    write_le_bytes(&mut img, 32, &e_phoff.to_le_bytes());
    write_le_bytes(&mut img, 52, &64u16.to_le_bytes()); // e_ehsize
    write_le_bytes(&mut img, 54, &56u16.to_le_bytes()); // e_phentsize
    write_le_bytes(&mut img, 56, &(phdrs.len() as u16).to_le_bytes());

    if let Ok(base_off) = usize::try_from(e_phoff) {
        for (idx, p) in phdrs.iter().enumerate() {
            let off = base_off.saturating_add(idx.saturating_mul(56));
            if off.saturating_add(56) <= img.len() {
                write_le_bytes(&mut img, off, &p.p_type.to_le_bytes());
                write_le_bytes(&mut img, off + 4, &p.p_flags.to_le_bytes());
                write_le_bytes(&mut img, off + 8, &p.p_offset.to_le_bytes());
                write_le_bytes(&mut img, off + 16, &p.p_vaddr.to_le_bytes());
                write_le_bytes(&mut img, off + 24, &p.p_paddr.to_le_bytes());
                write_le_bytes(&mut img, off + 32, &p.p_filesz.to_le_bytes());
                write_le_bytes(&mut img, off + 40, &p.p_memsz.to_le_bytes());
                write_le_bytes(&mut img, off + 48, &0x1000u64.to_le_bytes());
            }
        }
    }
    img
}

fn make_elf_pvh_vector(
    ctx_len: usize,
    io_len: usize,
    elf: &[u8],
    in_len_override: Option<i64>,
) -> DstVector {
    let in_len = in_len_override.unwrap_or_else(|| i64::try_from(elf.len()).unwrap_or(0));
    make_encoded_vector(ctx_len, io_len, elf, in_len, 0)
}

fn generate_chaoscontrol_dst_vectors(
    role: Stage1TcbRole,
    ctx_len: usize,
    io_len: usize,
    seed: u64,
    target_count: usize,
) -> Vec<DstVector> {
    let count = target_count.max(MIN_RSI_DST_VECTOR_COUNT);
    let mut rng = SplitMix64::new(seed);
    let mut vectors = Vec::with_capacity(count);

    // 1. Structured boundary & positive/negative vectors tailored to `role`.
    match role {
        Stage1TcbRole::CicPolicyGate => {
            // op == 0 valid + all 7 boundary errors
            vectors.push(make_cic_budget_vector(ctx_len, io_len, 1, 1, 1, 0));
            vectors.push(make_cic_budget_vector(
                ctx_len, io_len, 16_777_216, 1_048_576, 4096, 64,
            ));
            vectors.push(make_cic_budget_vector(
                ctx_len, io_len, 4_000_000, 262_144, 512, 16,
            ));
            vectors.push(make_cic_budget_vector(ctx_len, io_len, 0, 1, 1, 0));
            vectors.push(make_cic_budget_vector(ctx_len, io_len, 16_777_217, 1, 1, 0));
            vectors.push(make_cic_budget_vector(ctx_len, io_len, 1, 0, 1, 0));
            vectors.push(make_cic_budget_vector(ctx_len, io_len, 1, 1_048_577, 1, 0));
            vectors.push(make_cic_budget_vector(ctx_len, io_len, 1, 1, 0, 0));
            vectors.push(make_cic_budget_vector(ctx_len, io_len, 1, 1, 4097, 0));
            vectors.push(make_cic_budget_vector(ctx_len, io_len, 1, 1, 1, 65));

            // op == 1 valid + all 7 boundary errors
            vectors.push(make_cic_overlay_vector(
                ctx_len, io_len, 1, 0, 0, 0x07, 1, 1, 0,
            ));
            vectors.push(make_cic_overlay_vector(
                ctx_len, io_len, 1, 0, 0, 0x00, 1, 1, 0,
            ));
            vectors.push(make_cic_overlay_vector(
                ctx_len, io_len, 0, 0, 0, 0x07, 1, 1, 0,
            ));
            vectors.push(make_cic_overlay_vector(
                ctx_len, io_len, 1, 1, 0, 0x07, 1, 1, 0,
            ));
            vectors.push(make_cic_overlay_vector(
                ctx_len, io_len, 1, 0, 1, 0x07, 1, 1, 0,
            ));
            vectors.push(make_cic_overlay_vector(
                ctx_len, io_len, 1, 0, 0, 0x08, 1, 1, 0,
            ));
            vectors.push(make_cic_overlay_vector(
                ctx_len, io_len, 1, 0, 0, 0x07, 0, 1, 0,
            ));
            vectors.push(make_cic_overlay_vector(
                ctx_len, io_len, 1, 0, 0, 0x07, 1, 0, 0,
            ));
            vectors.push(make_cic_overlay_vector(
                ctx_len, io_len, 1, 0, 0, 0x07, 1, 1, 1,
            ));

            // op == 2 valid + all 7 boundary errors
            vectors.push(make_cic_delta_vector(ctx_len, io_len, 64, 1, 1, 1, 1, 1));
            vectors.push(make_cic_delta_vector(
                ctx_len, io_len, 16_777_216, 1, 1, 1, 1, 1,
            ));
            vectors.push(make_cic_delta_vector(ctx_len, io_len, 0, 1, 1, 1, 1, 1));
            vectors.push(make_cic_delta_vector(
                ctx_len, io_len, 16_777_217, 1, 1, 1, 1, 1,
            ));
            vectors.push(make_cic_delta_vector(ctx_len, io_len, 64, 0, 1, 1, 1, 1));
            vectors.push(make_cic_delta_vector(ctx_len, io_len, 64, 1, 0, 1, 1, 1));
            vectors.push(make_cic_delta_vector(ctx_len, io_len, 64, 1, 1, 0, 1, 1));
            vectors.push(make_cic_delta_vector(ctx_len, io_len, 64, 1, 1, 1, 0, 1));
            vectors.push(make_cic_delta_vector(ctx_len, io_len, 64, 1, 1, 1, 1, 0));

            // Invalid op / length boundaries
            vectors.push(DstVector {
                ctx_init: vec![0u8; ctx_len],
                io: vec![0u8; io_len],
                op: 99,
                arg: 128,
            });
            vectors.push(DstVector {
                ctx_init: vec![0u8; ctx_len],
                io: vec![0u8; io_len],
                op: 0,
                arg: 31,
            });
            vectors.push(DstVector {
                ctx_init: vec![0u8; ctx_len],
                io: vec![0u8; io_len],
                op: 0,
                arg: 257,
            });
        }
        Stage1TcbRole::NssaDefInitGate => {
            let valid_base = Stage1NssaDefInitInput {
                magic: STAGE1_NSSA_DEFINIT_MAGIC,
                buf_param_count: 2,
                scalar_param_count: 2,
                buffers_first_flag: 1,
                defined_before_mask: 0x0F,
                then_defined_mask: 0x3F,
                else_defined_mask: 0x5F,
                claimed_join_mask: 0x1F,
                read_mask: 0x15,
                max_nesting_depth: 4,
                stmt_after_ret_flag: 0,
            };
            let mut push = |input: &Stage1NssaDefInitInput, op: i64, arg: i64| {
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_nssa_definit(input),
                    op,
                    arg,
                ));
            };
            push(&valid_base, 0, 128);
            let mut v_min = valid_base;
            v_min.buf_param_count = 1;
            v_min.scalar_param_count = 0;
            v_min.defined_before_mask = 0x01;
            v_min.then_defined_mask = 0x03;
            v_min.else_defined_mask = 0x05;
            v_min.claimed_join_mask = 0x01;
            v_min.read_mask = 0x01;
            v_min.max_nesting_depth = 0;
            push(&v_min, 0, 128);
            let mut v_bad_magic = valid_base;
            v_bad_magic.magic ^= 1;
            push(&v_bad_magic, 0, 128);
            let mut v_bad_buf = valid_base;
            v_bad_buf.buf_param_count = 0;
            push(&v_bad_buf, 0, 128);
            let mut v_bad_scalar = valid_base;
            v_bad_scalar.scalar_param_count = 5;
            push(&v_bad_scalar, 0, 128);
            let mut v_bad_first = valid_base;
            v_bad_first.buffers_first_flag = 0;
            push(&v_bad_first, 0, 128);
            let mut v_bad_then = valid_base;
            v_bad_then.then_defined_mask = 0x07;
            push(&v_bad_then, 0, 128);
            let mut v_bad_else = valid_base;
            v_bad_else.else_defined_mask = 0x07;
            push(&v_bad_else, 0, 128);
            let mut v_bad_join = valid_base;
            v_bad_join.claimed_join_mask = 0x3F;
            push(&v_bad_join, 0, 128);
            let mut v_bad_read = valid_base;
            v_bad_read.read_mask = 0x20;
            push(&v_bad_read, 0, 128);
            let mut v_bad_depth = valid_base;
            v_bad_depth.max_nesting_depth = 33;
            push(&v_bad_depth, 0, 128);
            let mut v_after_ret = valid_base;
            v_after_ret.stmt_after_ret_flag = 1;
            push(&v_after_ret, 0, 128);
            push(&valid_base, 1, 128);
            push(&valid_base, 0, 64);
        }
        Stage1TcbRole::LmsEnvelopeGate => {
            let valid_env = Stage1LmsEnvelopeInput {
                magic: STAGE1_LMS_ENVELOPE_MAGIC,
                op_flags: 0b111,
                tree_height: 5,
                leaf_index_q: 7,
                spec_id: [0x11u8; 32],
                contract_id: [0x22u8; 32],
                abi_id: [0x33u8; 32],
                artifact_blake3: [0xA5u8; 32],
                expected_artifact_blake3: [0xA5u8; 32],
            };
            let mut push = |input: &Stage1LmsEnvelopeInput, op: i64, arg: i64| {
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_lms_envelope(input),
                    op,
                    arg,
                ));
            };
            push(&valid_env, 0, 256);
            let mut v_h10 = valid_env;
            v_h10.tree_height = 10;
            v_h10.leaf_index_q = 1023;
            push(&v_h10, 0, 256);
            let mut v_bad_magic = valid_env;
            v_bad_magic.magic ^= 1;
            push(&v_bad_magic, 0, 256);
            let mut v_bad_flags = valid_env;
            v_bad_flags.op_flags = 0b101;
            push(&v_bad_flags, 0, 256);
            let mut v_bad_h = valid_env;
            v_bad_h.tree_height = 7;
            push(&v_bad_h, 0, 256);
            let mut v_bad_q = valid_env;
            v_bad_q.leaf_index_q = 32;
            push(&v_bad_q, 0, 256);
            let mut v_bad_mismatch = valid_env;
            v_bad_mismatch.expected_artifact_blake3[0] ^= 1;
            push(&v_bad_mismatch, 0, 256);
            push(&valid_env, 1, 256);
        }
        Stage1TcbRole::ElfPvhGate => {
            const ET_EXEC: u16 = 2;
            const ET_DYN: u16 = 3;
            const EM_X86_64: u16 = 62;
            const EM_AARCH64: u16 = 183;
            const EM_RISCV: u16 = 243;
            const PT_LOAD: u32 = 1;
            const PT_DYNAMIC: u32 = 2;
            const PT_INTERP: u32 = 3;
            const PT_GNU_STACK: u32 = 0x6474_e551;
            const PF_X: u32 = 1;
            const PF_W: u32 = 2;
            const PF_R: u32 = 4;

            // 0: Valid multi-segment x86_64 static-PVH ELF64 (3 PT_LOAD + PT_GNU_STACK) -> 0
            let valid_x86 = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_X,
                        p_offset: 0x180,
                        p_vaddr: 0x0020_0000,
                        p_paddr: 0x0020_0000,
                        p_filesz: 128,
                        p_memsz: 128,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R,
                        p_offset: 0x200,
                        p_vaddr: 0x0020_1000,
                        p_paddr: 0x0020_1000,
                        p_filesz: 64,
                        p_memsz: 64,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_W,
                        p_offset: 0x240,
                        p_vaddr: 0x0020_2000,
                        p_paddr: 0x0020_2000,
                        p_filesz: 64,
                        p_memsz: 256,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_GNU_STACK,
                        p_flags: PF_R | PF_W,
                        p_offset: 0,
                        p_vaddr: 0,
                        p_paddr: 0,
                        p_filesz: 0,
                        p_memsz: 0,
                    },
                ],
                1024,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &valid_x86, None));

            // 1: Valid AArch64 static-PVH ELF64 -> 0
            let valid_arm = build_elf64_pvh_image(
                ET_EXEC,
                EM_AARCH64,
                0x0040_0000,
                64,
                &[
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_X,
                        p_offset: 0x100,
                        p_vaddr: 0x0040_0000,
                        p_paddr: 0x0040_0000,
                        p_filesz: 64,
                        p_memsz: 64,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_W,
                        p_offset: 0x140,
                        p_vaddr: 0x0040_2000,
                        p_paddr: 0x0040_2000,
                        p_filesz: 32,
                        p_memsz: 128,
                    },
                ],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &valid_arm, None));

            // 2: Valid RISC-V static-PVH ELF64 -> 0
            let valid_rv = build_elf64_pvh_image(
                ET_EXEC,
                EM_RISCV,
                0x8000_0000,
                64,
                &[
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_X,
                        p_offset: 0x100,
                        p_vaddr: 0x8000_0000,
                        p_paddr: 0x8000_0000,
                        p_filesz: 64,
                        p_memsz: 64,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R,
                        p_offset: 0x140,
                        p_vaddr: 0x8000_1000,
                        p_paddr: 0x8000_1000,
                        p_filesz: 32,
                        p_memsz: 32,
                    },
                ],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &valid_rv, None));

            // 3: Hostile ET_DYN -> 4
            let mut bad_et_dyn = valid_x86.clone();
            write_le_bytes(&mut bad_et_dyn, 16, &ET_DYN.to_le_bytes());
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_et_dyn, None));

            // 4: Hostile PT_DYNAMIC -> 9
            let bad_pt_dyn = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_X,
                        p_offset: 0x100,
                        p_vaddr: 0x0020_0000,
                        p_paddr: 0x0020_0000,
                        p_filesz: 64,
                        p_memsz: 64,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_DYNAMIC,
                        p_flags: PF_R | PF_W,
                        p_offset: 0x140,
                        p_vaddr: 0x0020_1000,
                        p_paddr: 0x0020_1000,
                        p_filesz: 16,
                        p_memsz: 16,
                    },
                ],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_pt_dyn, None));

            // 5: Hostile PT_INTERP -> 9
            let bad_pt_interp = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_X,
                        p_offset: 0x100,
                        p_vaddr: 0x0020_0000,
                        p_paddr: 0x0020_0000,
                        p_filesz: 64,
                        p_memsz: 64,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_INTERP,
                        p_flags: PF_R,
                        p_offset: 0x140,
                        p_vaddr: 0x0020_1000,
                        p_paddr: 0x0020_1000,
                        p_filesz: 16,
                        p_memsz: 16,
                    },
                ],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_pt_interp, None));

            // 6: Hostile W+X PT_LOAD -> 11
            let bad_wx = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[ElfPvhPhdrSpec {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_W | PF_X,
                    p_offset: 0x100,
                    p_vaddr: 0x0020_0000,
                    p_paddr: 0x0020_0000,
                    p_filesz: 64,
                    p_memsz: 64,
                }],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_wx, None));

            // 7: Hostile p_paddr != p_vaddr on non-exec PT_LOAD (Invariant #8) -> 12
            let bad_paddr_nonexec = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_X,
                        p_offset: 0x100,
                        p_vaddr: 0x0020_0000,
                        p_paddr: 0x0020_0000,
                        p_filesz: 64,
                        p_memsz: 64,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_W,
                        p_offset: 0x140,
                        p_vaddr: 0x0030_0000,
                        p_paddr: 0x0040_0000,
                        p_filesz: 32,
                        p_memsz: 64,
                    },
                ],
                512,
            );
            vectors.push(make_elf_pvh_vector(
                ctx_len,
                io_len,
                &bad_paddr_nonexec,
                None,
            ));

            // 8: Hostile p_paddr != p_vaddr on non-exec PT_LOAD aliasing PF_X physically -> 12
            let bad_paddr_alias = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_X,
                        p_offset: 0x100,
                        p_vaddr: 0x0020_0000,
                        p_paddr: 0x0020_0000,
                        p_filesz: 64,
                        p_memsz: 0x1000,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_W,
                        p_offset: 0x140,
                        p_vaddr: 0x0040_0000,
                        p_paddr: 0x0020_0000,
                        p_filesz: 32,
                        p_memsz: 64,
                    },
                ],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_paddr_alias, None));

            // 9: Hostile overlapping non-exec PT_LOAD aliasing PF_X (p_paddr == p_vaddr) -> 13
            let bad_overlap_rx = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_X,
                        p_offset: 0x100,
                        p_vaddr: 0x0020_0000,
                        p_paddr: 0x0020_0000,
                        p_filesz: 64,
                        p_memsz: 0x2000,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_W,
                        p_offset: 0x140,
                        p_vaddr: 0x0020_1000,
                        p_paddr: 0x0020_1000,
                        p_filesz: 32,
                        p_memsz: 0x1000,
                    },
                ],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_overlap_rx, None));

            // 10: Hostile p_filesz > p_memsz -> 10
            let bad_filesz = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[ElfPvhPhdrSpec {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x100,
                    p_vaddr: 0x0020_0000,
                    p_paddr: 0x0020_0000,
                    p_filesz: 128,
                    p_memsz: 64,
                }],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_filesz, None));

            // 11: Hostile p_offset + p_filesz > in_len -> 10
            let bad_file_oob = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[ElfPvhPhdrSpec {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x1e0,
                    p_vaddr: 0x0020_0000,
                    p_paddr: 0x0020_0000,
                    p_filesz: 128,
                    p_memsz: 128,
                }],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_file_oob, None));

            // 12: Hostile missing PF_X PT_LOAD -> 14
            let bad_no_rx = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[ElfPvhPhdrSpec {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_W,
                    p_offset: 0x100,
                    p_vaddr: 0x0020_0000,
                    p_paddr: 0x0020_0000,
                    p_filesz: 64,
                    p_memsz: 64,
                }],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_no_rx, None));

            // 13: Hostile bad ELF magic -> 2
            let mut bad_magic = valid_x86.clone();
            bad_magic[3] = b'X';
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_magic, None));

            // 14: Hostile bad e_machine (EM_386 = 3) -> 5
            let mut bad_mach = valid_x86.clone();
            write_le_bytes(&mut bad_mach, 18, &3u16.to_le_bytes());
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_mach, None));

            // 15: Hostile truncated in_len = 63 -> 1
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &valid_x86, Some(63)));

            // Additional exhaustive boundary vectors covering error codes 1, 3, 6, 7, 8, 10, 13 & adjacent valid
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &valid_x86, Some(4097)));

            let mut bad_class = valid_x86.clone();
            bad_class[4] = 1; // ELFCLASS32
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_class, None));

            let mut bad_data = valid_x86.clone();
            bad_data[5] = 2; // ELFDATA2MSB
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_data, None));

            let mut bad_ehsize = valid_x86.clone();
            write_le_bytes(&mut bad_ehsize, 52, &60u16.to_le_bytes());
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_ehsize, None));

            let mut bad_phent = valid_x86.clone();
            write_le_bytes(&mut bad_phent, 54, &32u16.to_le_bytes());
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_phent, None));

            let mut bad_phnum0 = valid_x86.clone();
            write_le_bytes(&mut bad_phnum0, 56, &0u16.to_le_bytes());
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_phnum0, None));

            let mut bad_phnum17 = valid_x86.clone();
            write_le_bytes(&mut bad_phnum17, 56, &17u16.to_le_bytes());
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_phnum17, None));

            let mut bad_phoff_low = valid_x86.clone();
            write_le_bytes(&mut bad_phoff_low, 32, &32u64.to_le_bytes());
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_phoff_low, None));

            let mut bad_phoff_oob = valid_x86.clone();
            write_le_bytes(&mut bad_phoff_oob, 32, &992u64.to_le_bytes());
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_phoff_oob, None));

            let mut bad_phoff_ovf = valid_x86.clone();
            write_le_bytes(&mut bad_phoff_ovf, 32, &(u64::MAX - 8).to_le_bytes());
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_phoff_ovf, None));

            let bad_phys_ovf = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[ElfPvhPhdrSpec {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x100,
                    p_vaddr: u64::MAX - 31,
                    p_paddr: u64::MAX - 31,
                    p_filesz: 64,
                    p_memsz: 64,
                }],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &bad_phys_ovf, None));

            // Valid adjacent-but-disjoint PT_LOAD segments (end_0 == paddr_1) + zero-memsz PT_LOAD -> 0
            let valid_adjacent = build_elf64_pvh_image(
                ET_EXEC,
                EM_X86_64,
                0x0020_0000,
                64,
                &[
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_X,
                        p_offset: 0x180,
                        p_vaddr: 0x0020_0000,
                        p_paddr: 0x0020_0000,
                        p_filesz: 64,
                        p_memsz: 0x1000,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R | PF_W,
                        p_offset: 0x1c0,
                        p_vaddr: 0x0020_1000,
                        p_paddr: 0x0020_1000,
                        p_filesz: 32,
                        p_memsz: 0x1000,
                    },
                    ElfPvhPhdrSpec {
                        p_type: PT_LOAD,
                        p_flags: PF_R,
                        p_offset: 0x1e0,
                        p_vaddr: 0x0020_0000,
                        p_paddr: 0x0020_0000,
                        p_filesz: 0,
                        p_memsz: 0,
                    },
                ],
                512,
            );
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &valid_adjacent, None));

            // Valid max e_phnum == 16 static-PVH ELF64 -> 0
            let mut max_phdrs = Vec::with_capacity(16);
            for idx in 0..16u64 {
                max_phdrs.push(ElfPvhPhdrSpec {
                    p_type: PT_LOAD,
                    p_flags: if idx == 0 { PF_R | PF_X } else { PF_R },
                    p_offset: 1024 + idx * 16,
                    p_vaddr: 0x0030_0000 + idx * 0x1000,
                    p_paddr: 0x0030_0000 + idx * 0x1000,
                    p_filesz: 16,
                    p_memsz: 0x1000,
                });
            }
            let valid_max16 =
                build_elf64_pvh_image(ET_EXEC, EM_X86_64, 0x0030_0000, 64, &max_phdrs, 2048);
            vectors.push(make_elf_pvh_vector(ctx_len, io_len, &valid_max16, None));
        }
        Stage1TcbRole::ResourceBoundGate => {
            let valid_res = Stage1ResourceBoundInput {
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
            };
            let mut push = |input: &Stage1ResourceBoundInput, in_len: i64| {
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_resource_bound(input),
                    in_len,
                    0,
                ));
            };
            push(&valid_res, 128);
            push(&valid_res, 127);
            let mut bad_heap = valid_res;
            bad_heap.heap_alloc_bytes = 16;
            push(&bad_heap, 128);
            let mut bad_steps = valid_res;
            bad_steps.callee_steps = 65_536;
            push(&bad_steps, 128);
            let mut bad_step_mono = valid_res;
            bad_step_mono.old_step_bound = 2_000;
            push(&bad_step_mono, 128);
            let mut bad_align = valid_res;
            bad_align.caller_stack_bytes = 260;
            push(&bad_align, 128);
            let mut bad_depth = valid_res;
            bad_depth.max_call_depth = STAGE1_RESOURCE_MAX_CALL_DEPTH + 1;
            push(&bad_depth, 128);
            let mut bad_contract = valid_res;
            bad_contract.contract_id = [0u8; 32];
            push(&bad_contract, 128);
        }
        Stage1TcbRole::SandboxPolicyGate => {
            let valid_sb = Stage1SandboxPolicyInput {
                isolation_flags: STAGE1_SANDBOX_ISO_REQUIRED_BASE_MASK
                    | STAGE1_SANDBOX_ISO_HAS_STAGED_BASE,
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
            };
            let mut push = |input: &Stage1SandboxPolicyInput, in_len: i64| {
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_sandbox_policy(input),
                    in_len,
                    0,
                ));
            };
            push(&valid_sb, 256);
            push(&valid_sb, 255);
            let mut bad_net = valid_sb;
            bad_net.isolation_flags &= !0x01;
            push(&bad_net, 256);
            let mut bad_overlap = valid_sb;
            bad_overlap.rw_mount_mask |= STAGE1_SANDBOX_MOUNT_IN;
            push(&bad_overlap, 256);
            let mut bad_mode = valid_sb;
            bad_mode.stage_dir_mode = 0o755;
            push(&bad_mode, 256);
            let mut bad_lp = valid_sb;
            bad_lp.lean_path_entry_count = 1;
            push(&bad_lp, 256);
            let mut bad_digest = valid_sb;
            bad_digest.base_closure_blake3 = [0u8; 32];
            push(&bad_digest, 256);
        }
        Stage1TcbRole::WasmT2AdmitGate => {
            let valid_w = Stage1WasmT2AdmitInput {
                wasm_magic: STAGE1_WASM_T2_MAGIC_LE,
                wasm_version: STAGE1_WASM_T2_VERSION_LE,
                module_len: 4_096,
                execution_tier: STAGE1_WASM_T2_TIER_HOST_JIT,
                residual_mask: STAGE1_WASM_T2_REQUIRED_MASK_HOST_JIT,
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
            };
            let mut push = |input: &Stage1WasmT2AdmitInput, in_len: i64| {
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_wasm_t2_admit(input),
                    in_len,
                    0,
                ));
            };
            push(&valid_w, 256);
            push(&valid_w, 255);
            let mut bad_magic = valid_w;
            bad_magic.wasm_magic ^= 0x01;
            push(&bad_magic, 256);
            let mut bad_res = valid_w;
            bad_res.residual_mask = STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP;
            push(&bad_res, 256);
            let mut dev_key = valid_w;
            dev_key.is_dev_ci_pubkey = 1;
            push(&dev_key, 256);
            let mut bad_art = valid_w;
            bad_art.artifact_blake3 = [0u8; 32];
            push(&bad_art, 256);
        }
        Stage1TcbRole::ReceiptQuorumGate => {
            let valid_rq = Stage1ReceiptQuorumInput {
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
                vermilion_audited_functions: 900,
                vermilion_audited_obligations: 3_083,
                artifact_blake3: [0x11u8; 32],
                claim_id: [0x22u8; 32],
                source_closure_blake3: [0x33u8; 32],
                base_closure_blake3: [0x44u8; 32],
                export_blake3: [0x55u8; 32],
                receipt_blake3: [0x66u8; 32],
                lean_toolchain_pin_sha256: [0x77u8; 32],
                semantics_pin_blake3: [0x88u8; 32],
            };
            let mut push = |input: &Stage1ReceiptQuorumInput, in_len: i64| {
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_receipt_quorum(input),
                    in_len,
                    0,
                ));
            };
            push(&valid_rq, 384);
            push(&valid_rq, 383);
            let mut bad_depth = valid_rq;
            bad_depth.required_depth_rank = STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED;
            bad_depth.observed_depth_rank = STAGE1_RECEIPT_DEPTH_STATEMENT_CHECKED;
            push(&bad_depth, 384);
            let mut bad_quorum = valid_rq;
            bad_quorum.quorum_flags &= !0x08;
            push(&bad_quorum, 384);
            let mut bad_axiom = valid_rq;
            bad_axiom.observed_axiom_mask = 0x08;
            push(&bad_axiom, 384);
            let mut bad_verm = valid_rq;
            bad_verm.vermilion_passed_obligations = 3_000;
            push(&bad_verm, 384);
            let mut bad_pin = valid_rq;
            bad_pin.semantics_pin_blake3 = [0u8; 32];
            push(&bad_pin, 384);
        }
        Stage1TcbRole::PilotBindingGate => {
            let valid_pb = Stage1PilotBindingInput {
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
            };
            let mut push = |input: &Stage1PilotBindingInput, in_len: i64| {
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_pilot_binding(input),
                    in_len,
                    0,
                ));
            };
            push(&valid_pb, 320);
            push(&valid_pb, 319);
            let mut bad_isa = valid_pb;
            bad_isa.pkg_isa_wire_id = STAGE1_PILOT_ISA_WASM32;
            push(&bad_isa, 320);
            let mut bad_tier = valid_pb;
            bad_tier.verification_tier = STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE;
            push(&bad_tier, 320);
            let mut bad_res = valid_pb;
            bad_res.residual_mask = 0x01;
            push(&bad_res, 320);
            let mut bad_impl = valid_pb;
            bad_impl.impl_cert_blake3 = [0u8; 32];
            push(&bad_impl, 320);
        }
        Stage1TcbRole::OsRolesGate => {
            let valid_or = Stage1OsRolesInput {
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
            };
            let mut push = |input: &Stage1OsRolesInput, in_len: i64| {
                push_encoded_vector(
                    &mut vectors,
                    ctx_len,
                    io_len,
                    &encode_stage1_os_roles(input),
                    in_len,
                );
            };
            push(&valid_or, 256);
            push(&valid_or, 255);
            let mut bad_world = valid_or;
            bad_world.world_out_count = 0;
            push(&bad_world, 256);
            let mut bad_dma = valid_or;
            bad_dma.dma_typestate_flags =
                STAGE1_OS_ROLES_DMA_VOLATILE_BIT | STAGE1_OS_ROLES_DMA_DOUBLE_FETCH_BIT;
            push(&bad_dma, 256);
            let mut bad_ptr = valid_or;
            bad_ptr.raw_ptr_escape_count = 1;
            push(&bad_ptr, 256);
            let mut bad_sw = valid_or;
            bad_sw.sw_import_id = [0u8; 32];
            push(&bad_sw, 256);
        }
        Stage1TcbRole::ClaimRegistryGate => {
            let valid_cr = Stage1ClaimRegistryInput {
                registry_schema_v2: STAGE1_CLAIM_REGISTRY_SCHEMA_V2,
                claim_kind_tag: STAGE1_CLAIM_KIND_BYTE_REFINEMENT,
                old_version: 2,
                new_version: 3,
                old_provenance_rank: STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED,
                new_provenance_rank: STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED,
                dep_min_provenance_rank: STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED,
                dag_flags: 0,
                node_topo_rank: 12,
                max_dep_topo_rank: 9,
                dep_count: 4,
                total_node_count: 32,
                dag_depth: 5,
                vermilion_flags: STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT
                    | STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT,
                vermilion_total_obligations: 5_477,
                vermilion_passed_obligations: 5_477,
                vermilion_zero_smt_modules: 61,
                claim_id: [0x11u8; 32],
                spec_id: [0x22u8; 32],
                contract_id: [0x33u8; 32],
                artifact_blake3: [0x44u8; 32],
                dep_closure_blake3: [0x55u8; 32],
            };
            let mut push = |input: &Stage1ClaimRegistryInput, in_len: i64| {
                push_encoded_vector(
                    &mut vectors,
                    ctx_len,
                    io_len,
                    &encode_stage1_claim_registry(input),
                    in_len,
                );
            };
            push(&valid_cr, 256);
            push(&valid_cr, 255);
            let mut bad_cycle = valid_cr;
            bad_cycle.dag_flags = STAGE1_CLAIM_DAG_CYCLE_BIT;
            push(&bad_cycle, 256);
            let mut bad_topo = valid_cr;
            bad_topo.max_dep_topo_rank = bad_topo.node_topo_rank;
            push(&bad_topo, 256);
            let mut bad_z3 = valid_cr;
            bad_z3.vermilion_flags |= STAGE1_CLAIM_VERMILION_Z3_INVOKED_BIT;
            push(&bad_z3, 256);
            let mut bad_claim = valid_cr;
            bad_claim.claim_id = [0u8; 32];
            push(&bad_claim, 256);
        }
        Stage1TcbRole::BinaryDeltaGate => {
            let base = [0xAAu8; 32];
            let valid_bd = Stage1BinaryDeltaInput {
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
                total_wire_bytes: 96 + 10 + 128 + 256 + 64 + 1_024 + 512,
                declared_payload_len: 10 + 128 + 256 + 64 + 1_024 + 512,
                strings_off: 106,
                strings_len: 128,
                names_off: 234,
                names_len: 256,
                levels_off: 490,
                levels_len: 64,
                exprs_off: 554,
                exprs_len: 1_024,
                decls_off: 1_578,
                decls_len: 512,
                uleb_header_bytes: 10,
                base_closure_blake3: base,
                expected_base_closure: base,
                payload_blake3: [0xBBu8; 32],
            };
            let mut push = |input: &Stage1BinaryDeltaInput, in_len: i64| {
                push_encoded_vector(
                    &mut vectors,
                    ctx_len,
                    io_len,
                    &encode_stage1_binary_delta(input),
                    in_len,
                );
            };
            push(&valid_bd, 256);
            push(&valid_bd, 255);
            let mut bad_magic = valid_bd;
            bad_magic.wire_magic = 0x3044_4C4E;
            push(&bad_magic, 256);
            let mut bad_overlap = valid_bd;
            bad_overlap.names_off = 230;
            push(&bad_overlap, 256);
            let mut bad_cons = valid_bd;
            bad_cons.declared_payload_len += 1;
            push(&bad_cons, 256);
            let mut bad_bind = valid_bd;
            bad_bind.expected_base_closure[0] ^= 0x01;
            push(&bad_bind, 256);
        }
        Stage1TcbRole::LmsCtRootEq
        | Stage1TcbRole::Blake3Compress
        | Stage1TcbRole::KeccakF1600Perm
        | Stage1TcbRole::NpkgV3HeaderCheck
        | Stage1TcbRole::Nld1HeaderCheck
        | Stage1TcbRole::Utf8Validate
        | Stage1TcbRole::WxSealGate
        | Stage1TcbRole::ManifestPinGate
        | Stage1TcbRole::LinkedSubsumptionGate
        | Stage1TcbRole::OptionBCustodyGate => {
            for op in 0..4i64 {
                vectors.push(DstVector {
                    ctx_init: vec![0u8; ctx_len],
                    io: vec![0u8; io_len],
                    op,
                    arg: i64::try_from(io_len.min(256)).unwrap_or(64),
                });
            }
        }
    }

    // 2. Deterministic seeded SplitMix64 ChaosControl PRNG fuzz vectors up to `count`.
    while vectors.len() < count {
        let idx = vectors.len();
        match role {
            Stage1TcbRole::CicPolicyGate => {
                let op = (idx % 4) as i64;
                if op == 0 {
                    let fuel = dst_boundary_u64(&mut rng, 16_777_216, 1024);
                    let arena = dst_boundary_u64(&mut rng, 1_048_576, 1024);
                    let whnf = dst_boundary_u64(&mut rng, 4096, 64) as u32;
                    let univ = (rng.next_u64() % 96) as u32;
                    vectors.push(make_cic_budget_vector(
                        ctx_len, io_len, fuel, arena, whnf, univ,
                    ));
                } else if op == 1 {
                    let root_mono = u32::from(rng.next_usize(5) != 0);
                    let has_sorry = u32::from(rng.next_usize(6) == 0);
                    let has_native = u32::from(rng.next_usize(6) == 0);
                    let mask = if rng.next_usize(5) == 0 {
                        0x08 | ((rng.next_u64() & 0x0F) as u32)
                    } else {
                        (rng.next_u64() & 0x07) as u32
                    };
                    let base_nz = u32::from(rng.next_usize(5) != 0);
                    let overlay_nz = u32::from(rng.next_usize(5) != 0);
                    let shadows = u32::from(rng.next_usize(6) == 0);
                    vectors.push(make_cic_overlay_vector(
                        ctx_len, io_len, root_mono, has_sorry, has_native, mask, base_nz,
                        overlay_nz, shadows,
                    ));
                } else if op == 2 {
                    let code_len = dst_boundary_u64(&mut rng, 16_777_216, 1024);
                    let exp_nz = u32::from(rng.next_usize(5) != 0);
                    let mean_nz = u32::from(rng.next_usize(5) != 0);
                    let code_eq = u32::from(rng.next_usize(5) != 0);
                    let mean_eq = u32::from(rng.next_usize(5) != 0);
                    let stmt_eq = u32::from(rng.next_usize(5) != 0);
                    vectors.push(make_cic_delta_vector(
                        ctx_len, io_len, code_len, exp_nz, mean_nz, code_eq, mean_eq, stmt_eq,
                    ));
                } else {
                    let io = dst_random_bytes(&mut rng, io_len);
                    let arg = 32 + (rng.next_u64() % 225) as i64;
                    let bad_op = 3 + (rng.next_u64() % 120) as i64;
                    vectors.push(DstVector {
                        ctx_init: vec![0u8; ctx_len],
                        io,
                        op: bad_op,
                        arg,
                    });
                }
            }
            Stage1TcbRole::NssaDefInitGate => {
                let before = rng.next_u64() & 0x00FF;
                let then_m = before | (rng.next_u64() & 0x0FFF);
                let else_m = before | (rng.next_u64() & 0x0FFF);
                let join = if rng.next_usize(4) == 0 {
                    then_m | else_m
                } else {
                    then_m & else_m
                };
                let read = dst_maybe_corrupt_mask(&mut rng, 4, join, 0x1000);
                let input = Stage1NssaDefInitInput {
                    magic: if rng.next_usize(8) == 0 {
                        STAGE1_NSSA_DEFINIT_MAGIC ^ 2
                    } else {
                        STAGE1_NSSA_DEFINIT_MAGIC
                    },
                    buf_param_count: 1 + (rng.next_u64() % 4),
                    scalar_param_count: rng.next_u64() % 3,
                    buffers_first_flag: u64::from(rng.next_usize(8) != 0),
                    defined_before_mask: before,
                    then_defined_mask: then_m,
                    else_defined_mask: else_m,
                    claimed_join_mask: join,
                    read_mask: read,
                    max_nesting_depth: rng.next_u64() % 40,
                    stmt_after_ret_flag: u64::from(rng.next_usize(10) == 0),
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_nssa_definit(&input),
                    0,
                    128,
                ));
            }
            Stage1TcbRole::LmsEnvelopeGate => {
                let h = u64::from(dst_pick_u32(&mut rng, &[5, 10, 7]));
                let q = rng.next_u64() % 1100;
                let mut art = [0u8; 32];
                for chunk in art.chunks_mut(8) {
                    chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
                }
                let mut exp = art;
                if rng.next_usize(5) == 0 {
                    exp[rng.next_usize(32)] ^= 0x80;
                }
                let input = Stage1LmsEnvelopeInput {
                    magic: if rng.next_usize(8) == 0 {
                        0
                    } else {
                        STAGE1_LMS_ENVELOPE_MAGIC
                    },
                    op_flags: if rng.next_usize(6) == 0 { 0b101 } else { 0b111 },
                    tree_height: h,
                    leaf_index_q: q,
                    spec_id: [0x11u8; 32],
                    contract_id: [0x22u8; 32],
                    abi_id: [0x33u8; 32],
                    artifact_blake3: art,
                    expected_artifact_blake3: exp,
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_lms_envelope(&input),
                    0,
                    256,
                ));
            }
            Stage1TcbRole::ElfPvhGate => {
                let e_type = if rng.next_usize(7) == 0 { 3u16 } else { 2u16 };
                let e_machine = match rng.next_usize(4) {
                    0 => 62u16,
                    1 => 183u16,
                    2 => 243u16,
                    _ => {
                        if rng.next_usize(3) == 0 {
                            3u16
                        } else {
                            62u16
                        }
                    }
                };
                let n_segs = 1 + rng.next_usize(5);
                let mut phdrs = Vec::with_capacity(n_segs);
                let mut cur_addr = 0x0020_0000u64 + ((rng.next_u64() & 0x0F) << 16);
                let mut cur_off = 0x200u64;
                for s in 0..n_segs {
                    let is_exec_seg = s == 0 && rng.next_usize(8) != 0;
                    let p_type = if s > 0 && rng.next_usize(12) == 0 {
                        2u32 // PT_DYNAMIC
                    } else if s > 0 && rng.next_usize(12) == 0 {
                        3u32 // PT_INTERP
                    } else {
                        1u32 // PT_LOAD
                    };
                    let p_flags = if rng.next_usize(10) == 0 {
                        7u32 // PF_R | PF_W | PF_X (W^X violation)
                    } else if is_exec_seg {
                        5u32 // PF_R | PF_X
                    } else if s % 2 == 1 {
                        6u32 // PF_R | PF_W
                    } else {
                        4u32 // PF_R
                    };
                    let fsz = 16 + (rng.next_u64() % 64);
                    let msz = dst_maybe_step_u64(&mut rng, 12, fsz, 8, 0x1000);
                    let vaddr = if s > 0 && rng.next_usize(9) == 0 {
                        // Force overlap with previous physical segment
                        cur_addr.saturating_sub(0x800)
                    } else {
                        cur_addr
                    };
                    let paddr = if rng.next_usize(8) == 0 {
                        vaddr.saturating_add(0x1000)
                    } else {
                        vaddr
                    };
                    phdrs.push(ElfPvhPhdrSpec {
                        p_type,
                        p_flags,
                        p_offset: cur_off,
                        p_vaddr: vaddr,
                        p_paddr: paddr,
                        p_filesz: fsz,
                        p_memsz: msz,
                    });
                    cur_addr = cur_addr.saturating_add(0x2000);
                    cur_off = cur_off.saturating_add(128);
                }
                let img_len = (cur_off as usize).max(1024).min(io_len);
                let mut img =
                    build_elf64_pvh_image(e_type, e_machine, phdrs[0].p_vaddr, 64, &phdrs, img_len);
                if rng.next_usize(16) == 0 {
                    img[0] ^= 0x01;
                }
                let in_len_ov = if rng.next_usize(16) == 0 {
                    Some(32)
                } else {
                    None
                };
                vectors.push(make_elf_pvh_vector(ctx_len, io_len, &img, in_len_ov));
            }
            Stage1TcbRole::ResourceBoundGate => {
                let caller_steps = 1 + (rng.next_u64() % 4_096);
                let callee_steps = rng.next_u64() % 2_048;
                let max_step_budget = if rng.next_usize(6) == 0 {
                    STAGE1_RESOURCE_MAX_STEP_BUDGET + 1
                } else {
                    1 + (rng.next_u64() % STAGE1_RESOURCE_MAX_STEP_BUDGET)
                };
                let old_step_bound = if rng.next_usize(5) == 0 {
                    caller_steps
                } else {
                    caller_steps.saturating_add(callee_steps).saturating_add(16)
                };
                let caller_stack = ((rng.next_u64() % 64) as u32) * 16;
                let callee_stack = ((rng.next_u64() % 32) as u32) * 16;
                let input = Stage1ResourceBoundInput {
                    caller_steps,
                    callee_steps,
                    max_step_budget,
                    old_step_bound,
                    caller_stack_bytes: if rng.next_usize(10) == 0 {
                        caller_stack + 4
                    } else {
                        caller_stack
                    },
                    callee_stack_bytes: callee_stack,
                    max_stack_bytes: STAGE1_RESOURCE_MAX_STACK_BYTES,
                    old_stack_bound: caller_stack.saturating_add(callee_stack),
                    heap_alloc_bytes: if rng.next_usize(10) == 0 { 8 } else { 0 },
                    heap_alloc_ops: 0,
                    caller_call_depth: (rng.next_u64() % 8) as u32,
                    callee_call_depth: (rng.next_u64() % 6) as u32,
                    max_call_depth: if rng.next_usize(8) == 0 {
                        STAGE1_RESOURCE_MAX_CALL_DEPTH + 1
                    } else {
                        STAGE1_RESOURCE_MAX_CALL_DEPTH
                    },
                    old_call_depth_bound: STAGE1_RESOURCE_MAX_CALL_DEPTH,
                    code_bytes: 1
                        + (rng.next_u64() % u64::from(STAGE1_RESOURCE_MAX_CODE_BYTES)) as u32,
                    max_code_bytes: STAGE1_RESOURCE_MAX_CODE_BYTES,
                    contract_id: dst_maybe_zero_hash32(&mut rng, 12, 0x5Au8),
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_resource_bound(&input),
                    128,
                    0,
                ));
            }
            Stage1TcbRole::SandboxPolicyGate => {
                let staged = rng.next_usize(2) == 1;
                let iso_base = if staged {
                    STAGE1_SANDBOX_ISO_REQUIRED_BASE_MASK | STAGE1_SANDBOX_ISO_HAS_STAGED_BASE
                } else {
                    STAGE1_SANDBOX_ISO_REQUIRED_BASE_MASK
                };
                let ro_base = STAGE1_SANDBOX_MOUNT_NIX_STORE
                    | STAGE1_SANDBOX_MOUNT_IN
                    | if staged { STAGE1_SANDBOX_MOUNT_BASE } else { 0 };
                let input = Stage1SandboxPolicyInput {
                    isolation_flags: if rng.next_usize(8) == 0 {
                        iso_base & !0x01
                    } else {
                        iso_base
                    },
                    seccomp_bpf_bytes: if rng.next_usize(8) == 0 {
                        STAGE1_SANDBOX_MAX_SECCOMP_BPF_BYTES + 8
                    } else {
                        552
                    },
                    ro_mount_mask: ro_base,
                    rw_mount_mask: if rng.next_usize(8) == 0 {
                        STAGE1_SANDBOX_MOUNT_WORK | STAGE1_SANDBOX_MOUNT_IN
                    } else {
                        STAGE1_SANDBOX_MOUNT_WORK | STAGE1_SANDBOX_MOUNT_TMP
                    },
                    stage_dir_mode: if rng.next_usize(10) == 0 {
                        0o700
                    } else {
                        STAGE1_SANDBOX_STAGE_DIR_MODE
                    },
                    stage_file_mode: STAGE1_SANDBOX_STAGE_FILE_MODE,
                    cpu_seconds_cap: 1 + (rng.next_u64() % STAGE1_SANDBOX_MAX_CPU_SECONDS),
                    ram_bytes_cap: 1 + (rng.next_u64() % STAGE1_SANDBOX_MAX_RAM_BYTES),
                    work_tmpfs_bytes_cap: 1 + (rng.next_u64() % STAGE1_SANDBOX_MAX_TMPFS_BYTES),
                    out_tmpfs_bytes_cap: 1 + (rng.next_u64() % STAGE1_SANDBOX_MAX_TMPFS_BYTES),
                    wall_timeout_ms: 1 + (rng.next_u64() % STAGE1_SANDBOX_MAX_WALL_TIMEOUT_MS),
                    max_export_bytes: 1 + (rng.next_u64() % STAGE1_SANDBOX_MAX_EXPORT_BYTES),
                    nproc_cap: 1 + (rng.next_u64() % STAGE1_SANDBOX_MAX_NPROC),
                    lean_path_entry_count: if staged { 2 } else { 1 },
                    forbidden_env_count: u64::from(rng.next_usize(10) == 0),
                    base_closure_blake3: dst_maybe_zero_hash32(&mut rng, 10, 0x11u8),
                    seccomp_bpf_blake3: [0x22u8; 32],
                    sandbox_policy_blake3: [0x33u8; 32],
                    stage_manifest_blake3: [0x44u8; 32],
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_sandbox_policy(&input),
                    256,
                    0,
                ));
            }
            Stage1TcbRole::WasmT2AdmitGate => {
                let is_jit = rng.next_usize(2) == 1;
                let tier = if is_jit {
                    STAGE1_WASM_T2_TIER_HOST_JIT
                } else {
                    STAGE1_WASM_T2_TIER_VERIFIED_INTERP
                };
                let req_mask = if is_jit {
                    STAGE1_WASM_T2_REQUIRED_MASK_HOST_JIT
                } else {
                    STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP
                };
                let h = dst_pick_u32(&mut rng, &[5, 10, 15, 20]);
                let input = Stage1WasmT2AdmitInput {
                    wasm_magic: if rng.next_usize(10) == 0 {
                        STAGE1_WASM_T2_MAGIC_LE ^ 0xFF
                    } else {
                        STAGE1_WASM_T2_MAGIC_LE
                    },
                    wasm_version: if rng.next_usize(12) == 0 {
                        2
                    } else {
                        STAGE1_WASM_T2_VERSION_LE
                    },
                    module_len: if rng.next_usize(10) == 0 {
                        STAGE1_WASM_T2_MAX_MODULE_BYTES + 1
                    } else {
                        8 + (rng.next_u64() % 65_536)
                    },
                    execution_tier: tier,
                    residual_mask: if rng.next_usize(8) == 0 {
                        req_mask & !0x04
                    } else {
                        req_mask
                    },
                    import_policy_tag: if rng.next_usize(2) == 0 {
                        STAGE1_WASM_T2_IMPORT_POLICY_DENY_ALL
                    } else {
                        STAGE1_WASM_T2_IMPORT_POLICY_ENV_MEM_ONLY
                    },
                    rogue_import_count: u32::from(rng.next_usize(10) == 0),
                    lms_verified: u32::from(rng.next_usize(10) != 0),
                    is_dev_ci_pubkey: u32::from(rng.next_usize(10) == 0),
                    lms_tree_height: h,
                    lms_leaf_index_q: (rng.next_u64() % 64) as u32,
                    nanoda_stack_bytes: STAGE1_OPTION_B_NANODA_STACK_BYTES,
                    export_name_len: 1 + (rng.next_u64() % 64),
                    spec_id: dst_maybe_zero_hash32(&mut rng, 12, 0x11u8),
                    contract_id: [0x22u8; 32],
                    artifact_blake3: [0x33u8; 32],
                    lms_pubkey_blake3: [0x44u8; 32],
                    module_raw_blake3: [0x55u8; 32],
                    statement_blake3: [0x66u8; 32],
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_wasm_t2_admit(&input),
                    256,
                    0,
                ));
            }
            Stage1TcbRole::ReceiptQuorumGate => {
                let no_smt = rng.next_usize(3) == 0;
                let total = 10 + (rng.next_u64() % 4_000);
                let full = rng.next_usize(3) != 0;
                let input = Stage1ReceiptQuorumInput {
                    nanoda_stack_bytes: if rng.next_usize(10) == 0 {
                        4_194_304
                    } else {
                        STAGE1_OPTION_B_NANODA_STACK_BYTES
                    },
                    required_depth_rank: 1 + (rng.next_u64() % 3) as u32,
                    observed_depth_rank: 1 + (rng.next_u64() % 3) as u32,
                    quorum_flags: if rng.next_usize(8) == 0 {
                        STAGE1_RECEIPT_QUORUM_REQUIRED_MASK & !0x04
                    } else {
                        STAGE1_RECEIPT_QUORUM_REQUIRED_MASK
                    },
                    observed_axiom_mask: if rng.next_usize(8) == 0 {
                        0x0F
                    } else {
                        (rng.next_u64() & 0x07) as u32
                    },
                    forbidden_axiom_flags: u32::from(rng.next_usize(10) == 0),
                    con_ron_jobs: 1 + (rng.next_u64() % 8) as u32,
                    nanoda_decls: 1 + (rng.next_u64() % 10_000),
                    con_ron_decls: 1 + (rng.next_u64() % 10_000),
                    vermilion_all_fully_verified: u32::from(full),
                    vermilion_z3_usage_tag: if no_smt {
                        STAGE1_RECEIPT_Z3_NULL
                    } else {
                        STAGE1_RECEIPT_Z3_TRUE
                    },
                    vermilion_provenance_tag: if no_smt {
                        STAGE1_RECEIPT_PROV_MEASURED_NO_SMT
                    } else {
                        STAGE1_RECEIPT_PROV_MEASURED_SMT
                    },
                    vermilion_zero_smt_modules_empty: u32::from(!no_smt),
                    vermilion_total_obligations: total,
                    vermilion_passed_obligations: if rng.next_usize(8) == 0 {
                        total.saturating_sub(1)
                    } else {
                        total
                    },
                    vermilion_audited_functions: 1 + (rng.next_u64() % total),
                    vermilion_audited_obligations: total,
                    artifact_blake3: [0x11u8; 32],
                    claim_id: [0x22u8; 32],
                    source_closure_blake3: [0x33u8; 32],
                    base_closure_blake3: [0x44u8; 32],
                    export_blake3: [0x55u8; 32],
                    receipt_blake3: [0x66u8; 32],
                    lean_toolchain_pin_sha256: dst_maybe_zero_hash32(&mut rng, 12, 0x77u8),
                    semantics_pin_blake3: [0x88u8; 32],
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_receipt_quorum(&input),
                    384,
                    0,
                ));
            }
            Stage1TcbRole::PilotBindingGate => {
                let (profile_tag, isa_id, tier, req_mask) = match rng.next_usize(3) {
                    0 => (
                        STAGE1_PILOT_PROFILE_STATIC_PVH,
                        STAGE1_PILOT_ISA_X86_64,
                        STAGE1_PILOT_TIER_T1_NATIVE_BYTES,
                        STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE,
                    ),
                    1 => (
                        STAGE1_PILOT_PROFILE_RTL_HARDWARE,
                        STAGE1_PILOT_ISA_X86_64,
                        STAGE1_PILOT_TIER_T1_RTL_HARDWARE,
                        STAGE1_PILOT_REQUIRED_RESIDUAL_T1_RTL,
                    ),
                    _ => (
                        STAGE1_PILOT_PROFILE_PORTABLE_WASM_T2,
                        STAGE1_PILOT_ISA_WASM32,
                        STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE,
                        STAGE1_PILOT_REQUIRED_RESIDUAL_T2_WASM,
                    ),
                };
                let extent = 16 + (rng.next_u64() % 65_536);
                let input = Stage1PilotBindingInput {
                    schema_version: if rng.next_usize(10) == 0 {
                        2
                    } else {
                        STAGE1_PILOT_BINDING_SCHEMA_V1
                    },
                    pilot_profile_tag: profile_tag,
                    host_isa_wire_id: isa_id,
                    pkg_isa_wire_id: if rng.next_usize(10) == 0 {
                        (isa_id % 4) + 1
                    } else {
                        isa_id
                    },
                    verification_tier: tier,
                    residual_mask: if rng.next_usize(8) == 0 {
                        req_mask & !0x02
                    } else {
                        req_mask
                    },
                    isa_required_mask: 0x03,
                    isa_host_mask: if rng.next_usize(10) == 0 { 0x01 } else { 0x07 },
                    fragment_count: 1 + (rng.next_u64() % 64),
                    extent_len_bytes: extent,
                    epilogue_offset: if rng.next_usize(10) == 0 {
                        extent
                    } else {
                        extent - 1
                    },
                    consumer_stmt_bound: u32::from(rng.next_usize(10) != 0),
                    dossier_frozen_flag: u32::from(rng.next_usize(10) != 0),
                    spec_id: dst_maybe_zero_hash32(&mut rng, 12, 0x11u8),
                    contract_id: [0x22u8; 32],
                    abi_id: [0x33u8; 32],
                    impl_cert_blake3: [0x44u8; 32],
                    artifact_blake3: [0x55u8; 32],
                    core_sem_id: [0x66u8; 32],
                    target_sem_id: [0x77u8; 32],
                    checker_id: [0x88u8; 32],
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_pilot_binding(&input),
                    320,
                    0,
                ));
            }
            Stage1TcbRole::OsRolesGate => {
                let def_mask = 0x000F | (rng.next_u64() & 0x0FF0);
                let consumes = rng.next_usize(2) == 1;
                let input = Stage1OsRolesInput {
                    role_schema_v2: if rng.next_usize(10) == 0 {
                        1
                    } else {
                        STAGE1_OS_ROLES_SCHEMA_V2
                    },
                    buf_param_count: 1 + (rng.next_u64() % 3) as u32,
                    scalar_param_count: (rng.next_u64() % 2) as u32,
                    buffers_first_flag: u32::from(rng.next_usize(10) != 0),
                    world_in_count: 1,
                    world_out_count: u32::from(rng.next_usize(10) != 0),
                    world_alias_flags: u32::from(rng.next_usize(12) == 0),
                    dma_typestate_flags: if rng.next_usize(8) == 0 {
                        STAGE1_OS_ROLES_DMA_VOLATILE_BIT
                    } else {
                        STAGE1_OS_ROLES_DMA_VOLATILE_BIT
                            | STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT
                    },
                    raw_ptr_escape_count: u32::from(rng.next_usize(10) == 0),
                    heap_alloc_flag: u32::from(rng.next_usize(12) == 0),
                    frame_bytes: if rng.next_usize(10) == 0 {
                        STAGE1_OS_ROLES_MAX_FRAME_BYTES + 16
                    } else {
                        ((rng.next_u64() % 128) as u32) * 16
                    },
                    callee_count: (rng.next_u64() % u64::from(STAGE1_OS_ROLES_MAX_CALLEE_COUNT + 4))
                        as u32,
                    call_depth: (rng.next_u64() % u64::from(STAGE1_OS_ROLES_MAX_CALL_DEPTH + 2))
                        as u32,
                    permit_linear_flags: if consumes {
                        STAGE1_OS_ROLES_PERMIT_CONSUMES_BIT
                            | STAGE1_OS_ROLES_PERMIT_AUTHORITY_BOUND_BIT
                    } else {
                        0
                    },
                    defined_mask: def_mask,
                    read_mask: dst_maybe_corrupt_mask(&mut rng, 10, def_mask, 0x8000),
                    init_param_mask: 0x000F,
                    sw_import_id: dst_maybe_zero_hash32(&mut rng, 12, 0x11u8),
                    prog_merkle_blake3: [0x22u8; 32],
                    contract_blake3: [0x33u8; 32],
                    effects_blake3: [0x44u8; 32],
                    authority_import_id: dst_maybe_zero_hash32_if(&mut rng, consumes, 10, 0x55u8),
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_os_roles(&input),
                    256,
                    0,
                ));
            }
            Stage1TcbRole::ClaimRegistryGate => {
                let total_nodes = 4 + (rng.next_u64() % 256) as u32;
                let node_rank = 1 + (rng.next_u64() % u64::from(total_nodes - 1)) as u32;
                let dep_cnt = (rng.next_u64() % u64::from(node_rank.min(16) + 1)) as u32;
                let old_ver = 1 + (rng.next_u64() % 100) as u32;
                let total_obls = 1 + (rng.next_u64() % 10_000);
                let zero_smt = rng.next_usize(2) == 1;
                let input = Stage1ClaimRegistryInput {
                    registry_schema_v2: if rng.next_usize(10) == 0 {
                        1
                    } else {
                        STAGE1_CLAIM_REGISTRY_SCHEMA_V2
                    },
                    claim_kind_tag: 1 + (rng.next_u64() % 5) as u32,
                    old_version: old_ver,
                    new_version: dst_maybe_step_u64(&mut rng, 10, u64::from(old_ver), 1, 5) as u32,
                    old_provenance_rank: 2,
                    new_provenance_rank: if rng.next_usize(10) == 0 { 1 } else { 3 },
                    dep_min_provenance_rank: STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED,
                    dag_flags: if rng.next_usize(10) == 0 {
                        STAGE1_CLAIM_DAG_CYCLE_BIT
                    } else {
                        0
                    },
                    node_topo_rank: node_rank,
                    max_dep_topo_rank: if rng.next_usize(10) == 0 {
                        node_rank
                    } else {
                        node_rank - 1
                    },
                    dep_count: dep_cnt,
                    total_node_count: total_nodes,
                    dag_depth: dep_cnt.min(total_nodes),
                    vermilion_flags: if zero_smt {
                        if rng.next_usize(10) == 0 {
                            STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT
                                | STAGE1_CLAIM_VERMILION_Z3_INVOKED_BIT
                                | STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT
                        } else {
                            STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT
                                | STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT
                        }
                    } else {
                        STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT
                    },
                    vermilion_total_obligations: total_obls,
                    vermilion_passed_obligations: if rng.next_usize(10) == 0 {
                        total_obls - 1
                    } else {
                        total_obls
                    },
                    vermilion_zero_smt_modules: if zero_smt { 16 } else { 0 },
                    claim_id: dst_maybe_zero_hash32(&mut rng, 12, 0x11u8),
                    spec_id: [0x22u8; 32],
                    contract_id: [0x33u8; 32],
                    artifact_blake3: [0x44u8; 32],
                    dep_closure_blake3: dst_maybe_zero_hash32_if(&mut rng, dep_cnt > 0, 10, 0x55u8),
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_claim_registry(&input),
                    256,
                    0,
                ));
            }
            Stage1TcbRole::BinaryDeltaGate => {
                let uleb_hdr = 5 + (rng.next_u64() % 16);
                let slen = 16 + (rng.next_u64() % 512);
                let nlen = 16 + (rng.next_u64() % 512);
                let llen = 16 + (rng.next_u64() % 256);
                let elen = 32 + (rng.next_u64() % 1_024);
                let dlen = 32 + (rng.next_u64() % 512);
                let soff = STAGE1_BINARY_DELTA_HEADER_BYTES + uleb_hdr;
                let noff = soff + slen;
                let loff = noff + nlen;
                let eoff = loff + llen;
                let doff = eoff + elen;
                let total_wire = doff + dlen;
                let decl_pay = total_wire - STAGE1_BINARY_DELTA_HEADER_BYTES;
                let base = [0xAAu8; 32];
                let mut exp_base = base;
                if rng.next_usize(10) == 0 {
                    exp_base[31] ^= 0x01;
                }
                let input = Stage1BinaryDeltaInput {
                    wire_magic: if rng.next_usize(10) == 0 {
                        0x3044_4C4E
                    } else {
                        STAGE1_BINARY_DELTA_MAGIC_LE
                    },
                    wire_version: STAGE1_BINARY_DELTA_VERSION_V1,
                    header_flags: u32::from(rng.next_usize(12) == 0),
                    max_uleb_width: 1 + (rng.next_u64() % 5) as u32,
                    strings_count: (rng.next_u64() % u64::from(STAGE1_BINARY_DELTA_MAX_STRINGS + 4))
                        as u32,
                    names_count: (rng.next_u64() % u64::from(STAGE1_BINARY_DELTA_MAX_NAMES)) as u32,
                    levels_count: (rng.next_u64() % u64::from(STAGE1_BINARY_DELTA_MAX_LEVELS))
                        as u32,
                    exprs_count: (rng.next_u64() % u64::from(STAGE1_BINARY_DELTA_MAX_EXPRS)) as u32,
                    decls_count: 1
                        + (rng.next_u64() % u64::from(STAGE1_BINARY_DELTA_MAX_DECLS)) as u32,
                    max_recursion_depth: (rng.next_u64()
                        % u64::from(STAGE1_BINARY_DELTA_MAX_RECURSION_DEPTH + 4))
                        as u32,
                    header_len_bytes: STAGE1_BINARY_DELTA_HEADER_BYTES,
                    total_wire_bytes: total_wire,
                    declared_payload_len: if rng.next_usize(10) == 0 {
                        decl_pay + 1
                    } else {
                        decl_pay
                    },
                    strings_off: soff,
                    strings_len: slen,
                    names_off: if rng.next_usize(10) == 0 {
                        noff - 1
                    } else {
                        noff
                    },
                    names_len: nlen,
                    levels_off: loff,
                    levels_len: llen,
                    exprs_off: eoff,
                    exprs_len: elen,
                    decls_off: doff,
                    decls_len: dlen,
                    uleb_header_bytes: uleb_hdr,
                    base_closure_blake3: base,
                    expected_base_closure: exp_base,
                    payload_blake3: dst_maybe_zero_hash32(&mut rng, 12, 0xBBu8),
                };
                vectors.push(make_encoded_vector(
                    ctx_len,
                    io_len,
                    &encode_stage1_binary_delta(&input),
                    256,
                    0,
                ));
            }
            Stage1TcbRole::LmsCtRootEq
            | Stage1TcbRole::Blake3Compress
            | Stage1TcbRole::KeccakF1600Perm
            | Stage1TcbRole::NpkgV3HeaderCheck
            | Stage1TcbRole::Nld1HeaderCheck
            | Stage1TcbRole::Utf8Validate
            | Stage1TcbRole::WxSealGate
            | Stage1TcbRole::ManifestPinGate
            | Stage1TcbRole::LinkedSubsumptionGate
            | Stage1TcbRole::OptionBCustodyGate => {
                let io = dst_random_bytes(&mut rng, io_len);
                let op = (rng.next_u64() % 4) as i64;
                let arg = (rng.next_u64() % (io_len.max(1) as u64)) as i64;
                vectors.push(DstVector {
                    ctx_init: vec![0u8; ctx_len],
                    io,
                    op,
                    arg,
                });
            }
        }
    }

    vectors
}

fn synthesize_hostile_nssa_mutant(source: &str) -> Result<String, String> {
    let patterns: [(&str, &str); 5] = [
        (
            "%paddr_ne = i64.ne %p_paddr, %p_vaddr",
            "%paddr_ne = const 0",
        ),
        ("%rc = const 0", "%rc = const 1"),
        ("let mut %rc = -44", "let mut %rc = -43"),
        ("i64.ugt ", "i64.uge "),
        ("= const 1\n", "= const 2\n"),
    ];
    for (needle, replacement) in patterns {
        if let Some(pos) = source.find(needle) {
            let mut mutated = String::with_capacity(source.len().saturating_add(8));
            mutated.push_str(&source[..pos]);
            mutated.push_str(replacement);
            mutated.push_str(&source[pos + needle.len()..]);
            if mutated != source {
                return Ok(mutated);
            }
        }
    }
    Err(
        "E_RSI_MUTANT_SYNTH_FAILED: could not locate deterministic semantic mutation site in .nssa"
            .to_string(),
    )
}

fn patch_rel32(stub: &mut [u8], disp_off: usize, target_off: usize) -> Result<(), String> {
    let next_rip = disp_off
        .checked_add(4)
        .ok_or_else(|| "E_RSI_ELF_LAYOUT: rel32 patch next_rip overflow".to_string())?;
    let diff = (target_off as isize) - (next_rip as isize);
    let disp = i32::try_from(diff)
        .map_err(|_| "E_RSI_ELF_LAYOUT: rel32 displacement exceeds i32".to_string())?;
    let dst = stub
        .get_mut(disp_off..next_rip)
        .ok_or_else(|| "E_RSI_ELF_LAYOUT: rel32 patch offset out of bounds".to_string())?;
    dst.copy_from_slice(&disp.to_le_bytes());
    Ok(())
}

/// Builds a strict hardware-W^X static Linux x86-64 `ET_EXEC` ELF64 that invokes `sealed_code`
/// across `vectors` in one single process:
/// - `PT_LOAD` 0 (`PF_R | PF_X`): stub + sealed machine bytes (strictly read-execute, never writable)
/// - `PT_LOAD` 1 (`PF_R | PF_W`): writable `%ctx` + `(rc, callee_clobber_mask)` output table
/// - `PT_LOAD` 2 (`PF_R` ONLY): hardware read-only `%io` + `(op, arg)` input table (any write to
///   `%io` traps with SIGSEGV directly in silicon)
/// - `PT_GNU_STACK` (`PF_R | PF_W`): non-executable stack.
fn build_batched_static_x86_64_4arg_elf(
    sealed_code: &[u8],
    ctx_len: usize,
    io_len: usize,
    vectors: &[DstVector],
) -> Result<(Vec<u8>, usize), String> {
    const VADDR_CODE: u64 = 0x0000_0000_0040_0000;
    const EHDR_LEN: usize = 64;
    const PHENT_LEN: usize = 56;
    const PH_COUNT: usize = 4;
    const ENTRY_OFF: usize = 0x200;
    const PT_LOAD: u32 = 1;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;
    const ET_EXEC: u16 = 2;
    const EM_X86_64: u16 = 62;

    if sealed_code.is_empty() {
        return Err("E_RSI_EXEC_EMPTY_CODE: refusing to execute empty machine bytes".to_string());
    }
    if vectors.is_empty() {
        return Err("E_RSI_EXEC_EMPTY_VECTORS: refusing to execute zero vectors".to_string());
    }

    let out_stride = ctx_len
        .checked_add(16)
        .ok_or_else(|| "E_RSI_ELF_LAYOUT: out_stride overflow".to_string())?;
    let in_stride = io_len
        .checked_add(16)
        .ok_or_else(|| "E_RSI_ELF_LAYOUT: in_stride overflow".to_string())?;
    let out_seg_len = vectors
        .len()
        .checked_mul(out_stride)
        .ok_or_else(|| "E_RSI_ELF_LAYOUT: out_seg_len overflow".to_string())?;
    let in_seg_len = vectors
        .len()
        .checked_mul(in_stride)
        .ok_or_else(|| "E_RSI_ELF_LAYOUT: in_seg_len overflow".to_string())?;

    let ctx_len_i32 =
        i32::try_from(ctx_len).map_err(|_| "E_RSI_ELF_LAYOUT: ctx_len exceeds i32".to_string())?;
    let ctx_len_plus8_i32 = i32::try_from(ctx_len.saturating_add(8))
        .map_err(|_| "E_RSI_ELF_LAYOUT: ctx_len+8 exceeds i32".to_string())?;
    let io_len_i32 =
        i32::try_from(io_len).map_err(|_| "E_RSI_ELF_LAYOUT: io_len exceeds i32".to_string())?;
    let io_len_plus8_i32 = i32::try_from(io_len.saturating_add(8))
        .map_err(|_| "E_RSI_ELF_LAYOUT: io_len+8 exceeds i32".to_string())?;
    let out_stride_i32 = i32::try_from(out_stride)
        .map_err(|_| "E_RSI_ELF_LAYOUT: out_stride exceeds i32".to_string())?;
    let in_stride_i32 = i32::try_from(in_stride)
        .map_err(|_| "E_RSI_ELF_LAYOUT: in_stride exceeds i32".to_string())?;

    // Build stub once with placeholder vaddrs to measure exact size, then patch vaddrs and rel32s.
    let mut stub: Vec<u8> = Vec::with_capacity(512);
    // and rsp, -16 ; sub rsp, 32
    stub.extend_from_slice(&[0x48, 0x83, 0xE4, 0xF0]);
    stub.extend_from_slice(&[0x48, 0x83, 0xEC, 0x20]);

    // mov rax, N ; mov [rsp+0], rax
    stub.extend_from_slice(&[0x48, 0xB8]);
    stub.extend_from_slice(&(vectors.len() as u64).to_le_bytes());
    stub.extend_from_slice(&[0x48, 0x89, 0x04, 0x24]);

    // mov rax, VADDR_OUT ; mov [rsp+8], rax
    stub.extend_from_slice(&[0x48, 0xB8]);
    let vaddr_out_imm1_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x48, 0x89, 0x44, 0x24, 0x08]);

    // mov rax, VADDR_IN ; mov [rsp+16], rax
    stub.extend_from_slice(&[0x48, 0xB8]);
    let vaddr_in_imm_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x48, 0x89, 0x44, 0x24, 0x10]);

    // .loop:
    let loop_off = stub.len();
    stub.extend_from_slice(&[0x48, 0x8B, 0x04, 0x24]); // mov rax, [rsp+0]
    stub.extend_from_slice(&[0x48, 0x85, 0xC0]); // test rax, rax
    stub.extend_from_slice(&[0x0F, 0x84]); // jz .done
    let jz_done_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // rdi = [rsp+8] (ctx), rsi = [rsp+16] (io), rdx = [rsi+io_len] (op), rcx = [rsi+io_len+8] (arg)
    stub.extend_from_slice(&[0x48, 0x8B, 0x7C, 0x24, 0x08]);
    stub.extend_from_slice(&[0x48, 0x8B, 0x74, 0x24, 0x10]);
    stub.extend_from_slice(&[0x48, 0x8B, 0x96]);
    stub.extend_from_slice(&io_len_i32.to_le_bytes());
    stub.extend_from_slice(&[0x48, 0x8B, 0x8E]);
    stub.extend_from_slice(&io_len_plus8_i32.to_le_bytes());

    // Poison all 6 System V AMD64 callee-saved registers.
    let sentinels: [([u8; 2], u64); 6] = [
        ([0x48, 0xBB], SENTINEL_RBX),
        ([0x48, 0xBD], SENTINEL_RBP),
        ([0x49, 0xBC], SENTINEL_R12),
        ([0x49, 0xBD], SENTINEL_R13),
        ([0x49, 0xBE], SENTINEL_R14),
        ([0x49, 0xBF], SENTINEL_R15),
    ];
    for (op, val) in sentinels {
        stub.extend_from_slice(&op);
        stub.extend_from_slice(&val.to_le_bytes());
    }

    // call rel32 <kernel>
    stub.push(0xE8);
    let call_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // mov r8, [rsp+8] ; mov [r8 + ctx_len], rax
    stub.extend_from_slice(&[0x4C, 0x8B, 0x44, 0x24, 0x08]);
    stub.extend_from_slice(&[0x49, 0x89, 0x80]);
    stub.extend_from_slice(&ctx_len_i32.to_le_bytes());

    // Check all 6 callee-saved regs into r9 (0 iff all preserved).
    stub.extend_from_slice(&[0x4D, 0x31, 0xC9]); // xor r9, r9
    let verify_regs: [(u64, [u8; 3], [u8; 3]); 6] = [
        (SENTINEL_RBX, [0x4C, 0x31, 0xD3], [0x49, 0x09, 0xD9]),
        (SENTINEL_RBP, [0x4C, 0x31, 0xD5], [0x49, 0x09, 0xE9]),
        (SENTINEL_R12, [0x4D, 0x31, 0xD4], [0x4D, 0x09, 0xE1]),
        (SENTINEL_R13, [0x4D, 0x31, 0xD5], [0x4D, 0x09, 0xE9]),
        (SENTINEL_R14, [0x4D, 0x31, 0xD6], [0x4D, 0x09, 0xF1]),
        (SENTINEL_R15, [0x4D, 0x31, 0xD7], [0x4D, 0x09, 0xF9]),
    ];
    for (val, xor_op, or_op) in verify_regs {
        stub.extend_from_slice(&[0x49, 0xBA]); // mov r10, imm64
        stub.extend_from_slice(&val.to_le_bytes());
        stub.extend_from_slice(&xor_op);
        stub.extend_from_slice(&or_op);
    }
    // mov [r8 + ctx_len + 8], r9
    stub.extend_from_slice(&[0x4D, 0x89, 0x88]);
    stub.extend_from_slice(&ctx_len_plus8_i32.to_le_bytes());

    // Advance cur_out_ptr and cur_in_ptr; decrement remaining count; jmp .loop
    stub.extend_from_slice(&[0x49, 0x81, 0xC0]); // add r8, out_stride
    stub.extend_from_slice(&out_stride_i32.to_le_bytes());
    stub.extend_from_slice(&[0x4C, 0x89, 0x44, 0x24, 0x08]); // mov [rsp+8], r8
    stub.extend_from_slice(&[0x4C, 0x8B, 0x44, 0x24, 0x10]); // mov r8, [rsp+16]
    stub.extend_from_slice(&[0x49, 0x81, 0xC0]); // add r8, in_stride
    stub.extend_from_slice(&in_stride_i32.to_le_bytes());
    stub.extend_from_slice(&[0x4C, 0x89, 0x44, 0x24, 0x10]); // mov [rsp+16], r8
    stub.extend_from_slice(&[0x48, 0xFF, 0x0C, 0x24]); // dec qword ptr [rsp+0]
    stub.push(0xE9); // jmp .loop
    let jmp_loop_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // .done:
    let done_off = stub.len();
    stub.extend_from_slice(&[0x49, 0xBC]); // mov r12, VADDR_OUT
    let vaddr_out_imm2_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x49, 0xBD]); // mov r13, out_seg_len
    stub.extend_from_slice(&(out_seg_len as u64).to_le_bytes());

    // .write_loop:
    let write_loop_off = stub.len();
    stub.extend_from_slice(&[0x4D, 0x85, 0xED]); // test r13, r13
    stub.extend_from_slice(&[0x0F, 0x84]); // jz .exit_ok
    let jz_exit_ok_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);
    stub.extend_from_slice(&[0xB8, 0x01, 0x00, 0x00, 0x00]); // mov eax, 1 (SYS_write)
    stub.extend_from_slice(&[0xBF, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1 (stdout)
    stub.extend_from_slice(&[0x4C, 0x89, 0xE6]); // mov rsi, r12
    stub.extend_from_slice(&[0x4C, 0x89, 0xEA]); // mov rdx, r13
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall
    stub.extend_from_slice(&[0x48, 0x85, 0xC0]); // test rax, rax
    stub.extend_from_slice(&[0x0F, 0x8E]); // jle .exit_err
    let jle_exit_err_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);
    stub.extend_from_slice(&[0x49, 0x01, 0xC4]); // add r12, rax
    stub.extend_from_slice(&[0x49, 0x29, 0xC5]); // sub r13, rax
    stub.push(0xE9); // jmp .write_loop
    let jmp_write_loop_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // .exit_ok:
    let exit_ok_off = stub.len();
    stub.extend_from_slice(&[0xB8, 0xE7, 0x00, 0x00, 0x00]); // mov eax, 231 (SYS_exit_group)
    stub.extend_from_slice(&[0x31, 0xFF]); // xor edi, edi
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall

    // .exit_err:
    let exit_err_off = stub.len();
    stub.extend_from_slice(&[0xB8, 0xE7, 0x00, 0x00, 0x00]); // mov eax, 231
    stub.extend_from_slice(&[0xBF, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall
    stub.extend_from_slice(&[0x0F, 0x0B]); // ud2

    let kernel_stub_rel = align_up(stub.len(), 16);
    stub.resize(kernel_stub_rel, 0x90);

    // Patch all rel32 branch and call targets.
    patch_rel32(&mut stub, jz_done_disp_off, done_off)?;
    patch_rel32(&mut stub, call_disp_off, kernel_stub_rel)?;
    patch_rel32(&mut stub, jmp_loop_disp_off, loop_off)?;
    patch_rel32(&mut stub, jz_exit_ok_disp_off, exit_ok_off)?;
    patch_rel32(&mut stub, jle_exit_err_disp_off, exit_err_off)?;
    patch_rel32(&mut stub, jmp_write_loop_disp_off, write_loop_off)?;

    let kernel_off = ENTRY_OFF.saturating_add(kernel_stub_rel);
    let code_seg_len = kernel_off
        .checked_add(sealed_code.len())
        .ok_or_else(|| "E_RSI_ELF_LAYOUT: code segment overflow".to_string())?;
    let out_file_off = align_up(code_seg_len, 4096);
    let in_file_off = align_up(out_file_off.saturating_add(out_seg_len), 4096);
    let total_file_len = in_file_off
        .checked_add(in_seg_len)
        .ok_or_else(|| "E_RSI_ELF_LAYOUT: total ELF file length overflow".to_string())?;

    // Separate virtual addresses with >= 64 KiB unmapped guard gaps between CODE, OUT, and IN.
    let vaddr_out = VADDR_CODE.saturating_add(align_up(code_seg_len, 0x10000) as u64 + 0x10000);
    let vaddr_in = vaddr_out.saturating_add(align_up(out_seg_len, 0x10000) as u64 + 0x10000);

    stub[vaddr_out_imm1_off..vaddr_out_imm1_off + 8].copy_from_slice(&vaddr_out.to_le_bytes());
    stub[vaddr_out_imm2_off..vaddr_out_imm2_off + 8].copy_from_slice(&vaddr_out.to_le_bytes());
    stub[vaddr_in_imm_off..vaddr_in_imm_off + 8].copy_from_slice(&vaddr_in.to_le_bytes());

    let mut elf = vec![0u8; total_file_len];

    // ELF64 Header
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(VADDR_CODE + ENTRY_OFF as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&(EHDR_LEN as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(EHDR_LEN as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(PHENT_LEN as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&(PH_COUNT as u16).to_le_bytes());

    let write_phdr = |elf: &mut [u8],
                      idx: usize,
                      p_type: u32,
                      p_flags: u32,
                      p_offset: u64,
                      p_vaddr: u64,
                      p_filesz: u64,
                      p_memsz: u64,
                      p_align: u64| {
        let base = EHDR_LEN + idx * PHENT_LEN;
        elf[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
        elf[base + 4..base + 8].copy_from_slice(&p_flags.to_le_bytes());
        elf[base + 8..base + 16].copy_from_slice(&p_offset.to_le_bytes());
        elf[base + 16..base + 24].copy_from_slice(&p_vaddr.to_le_bytes());
        elf[base + 24..base + 32].copy_from_slice(&p_vaddr.to_le_bytes());
        elf[base + 32..base + 40].copy_from_slice(&p_filesz.to_le_bytes());
        elf[base + 40..base + 48].copy_from_slice(&p_memsz.to_le_bytes());
        elf[base + 48..base + 56].copy_from_slice(&p_align.to_le_bytes());
    };

    // Phdr 0: PT_LOAD (PF_R | PF_X — strict W^X code)
    write_phdr(
        &mut elf,
        0,
        PT_LOAD,
        PF_R | PF_X,
        0,
        VADDR_CODE,
        code_seg_len as u64,
        code_seg_len as u64,
        0x1000,
    );
    // Phdr 1: PT_LOAD (PF_R | PF_W — writable %ctx + output records)
    write_phdr(
        &mut elf,
        1,
        PT_LOAD,
        PF_R | PF_W,
        out_file_off as u64,
        vaddr_out,
        out_seg_len as u64,
        out_seg_len as u64,
        0x1000,
    );
    // Phdr 2: PT_LOAD (PF_R ONLY — hardware read-only %io + op/arg)
    write_phdr(
        &mut elf,
        2,
        PT_LOAD,
        PF_R,
        in_file_off as u64,
        vaddr_in,
        in_seg_len as u64,
        in_seg_len as u64,
        0x1000,
    );
    // Phdr 3: PT_GNU_STACK (PF_R | PF_W — non-executable stack)
    write_phdr(&mut elf, 3, PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16);

    // Populate CODE segment
    elf[ENTRY_OFF..ENTRY_OFF + stub.len()].copy_from_slice(&stub);
    elf[kernel_off..kernel_off + sealed_code.len()].copy_from_slice(sealed_code);

    // Populate OUT (initial %ctx) and IN (%io, op, arg) segments
    for (idx, vec) in vectors.iter().enumerate() {
        let out_base = out_file_off + idx * out_stride;
        let copy_ctx = vec.ctx_init.len().min(ctx_len);
        elf[out_base..out_base + copy_ctx].copy_from_slice(&vec.ctx_init[..copy_ctx]);

        let in_base = in_file_off + idx * in_stride;
        let copy_io = vec.io.len().min(io_len);
        elf[in_base..in_base + copy_io].copy_from_slice(&vec.io[..copy_io]);
        elf[in_base + io_len..in_base + io_len + 8].copy_from_slice(&vec.op.to_le_bytes());
        elf[in_base + io_len + 8..in_base + io_len + 16].copy_from_slice(&vec.arg.to_le_bytes());
    }

    Ok((elf, kernel_off))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn batch_exec_x86_64_4arg(
    run_dir: &Path,
    sealed_code: &[u8],
    expected_code_blake3: &[u8; 32],
    ctx_len: usize,
    io_len: usize,
    vectors: &[DstVector],
) -> Result<Vec<EvalOutcome>, String> {
    let (elf_bytes, kernel_off) =
        build_batched_static_x86_64_4arg_elf(sealed_code, ctx_len, io_len, vectors)?;
    let embedded_slice = elf_bytes
        .get(kernel_off..kernel_off.saturating_add(sealed_code.len()))
        .ok_or_else(|| "E_RSI_ELF_LAYOUT: embedded kernel slice OOB".to_string())?;
    if blake3::hash(embedded_slice).as_bytes() != expected_code_blake3 {
        return Err(
            "E_RSI_SEALED_MISMATCH: ELF embedded code diverged from expected BLAKE3".to_string(),
        );
    }

    let elf_path = write_ephemeral_exec_elf_tagged(
        run_dir,
        ".rsi-exec",
        &elf_bytes,
        "E_RSI_SYMLINK_REJECTED",
        "E_RSI_IO",
    )
    .map_err(|(code, msg)| format!("{code}: {msg}"))?;

    let output_res = Command::new(&elf_path).output();
    let _ = fs::remove_file(&elf_path);

    let output =
        output_res.map_err(|e| format!("E_RSI_EXEC_SPAWN: failed running live x86-64 ELF: {e}"))?;
    check_cmd_output_ok(
        &output,
        "E_RSI_EXEC_TRAP",
        &format!("live x86-64 execution trapped/failed ({})", output.status),
        false,
    )?;

    let out_stride = ctx_len.saturating_add(16);
    let expected_stdout_len = vectors.len().saturating_mul(out_stride);
    if output.stdout.len() != expected_stdout_len {
        return Err(format!(
            "E_RSI_EXEC_OUTPUT: expected {expected_stdout_len} stdout bytes, got {}",
            output.stdout.len()
        ));
    }

    let mut outcomes = Vec::with_capacity(vectors.len());
    for idx in 0..vectors.len() {
        let base = idx * out_stride;
        let ctx_out = output.stdout[base..base + ctx_len].to_vec();
        let mut rc_arr = [0u8; 8];
        rc_arr.copy_from_slice(&output.stdout[base + ctx_len..base + ctx_len + 8]);
        let mut clobber_arr = [0u8; 8];
        clobber_arr.copy_from_slice(&output.stdout[base + ctx_len + 8..base + ctx_len + 16]);
        let clobber_mask = u64::from_le_bytes(clobber_arr);
        if clobber_mask != 0 {
            return Err(format!(
                "E_RSI_CALLEE_CLOBBER: vector {idx} clobbered System V AMD64 callee-saved register(s) (mask=0x{clobber_mask:016x})"
            ));
        }
        outcomes.push(EvalOutcome {
            rc: i64::from_le_bytes(rc_arr),
            ctx_out,
        });
    }
    Ok(outcomes)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn batch_exec_x86_64_4arg(
    _run_dir: &Path,
    _sealed_code: &[u8],
    _expected_code_blake3: &[u8; 32],
    _ctx_len: usize,
    _io_len: usize,
    _vectors: &[DstVector],
) -> Result<Vec<EvalOutcome>, String> {
    Err("E_RSI_UNSUPPORTED_ARCH: live x86-64 silicon execution requires Linux x86_64".to_string())
}

fn advance_ddmin_granularity(n: &mut usize, len: usize) -> bool {
    if *n >= len {
        return false;
    }
    *n = (*n).saturating_mul(2).min(len);
    true
}

fn check_cmd_output_ok(
    out: &std::process::Output,
    code: &str,
    label: &str,
    include_stdout: bool,
) -> Result<(), String> {
    if out.status.success() {
        return Ok(());
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    if include_stdout {
        let stdout = String::from_utf8_lossy(&out.stdout);
        Err(format!("{code}: {label}:\n{stdout}\n{stderr}"))
    } else if stderr.is_empty() {
        Err(format!("{code}: {label}"))
    } else {
        Err(format!("{code}: {label}:\n{stderr}"))
    }
}

/// Deterministic `ddmin` delta-debugging shrinker over failing vector sequences, followed by
/// payload-byte `ddmin` shrinking on the single minimal reproducing vector (re-evaluating the
/// frozen `.nssa` oracle on every payload probe so shrinking never relies on stale oracle values).
fn ddmin_shrink_counterexample<F>(
    frozen_prog: &StoreWorldSsaProgram,
    vectors: &[DstVector],
    oracle: &[EvalOutcome],
    mut test_candidate_diverges: F,
) -> Result<(DstVector, EvalOutcome, DstCounterexampleWitness), String>
where
    F: FnMut(&[DstVector], &[EvalOutcome]) -> Result<Option<(usize, EvalOutcome)>, String>,
{
    let original_vector_count = vectors.len();
    let mut indices: Vec<usize> = (0..vectors.len()).collect();
    let mut shrink_evaluations: usize = 0;

    // Phase 1: Sequence ddmin (shrink vector slice from N -> 1 minimal failing vector).
    let mut n = 2usize;
    while indices.len() >= 2 {
        let chunk_size = indices.len().div_ceil(n);
        let mut reduced = false;

        // Try single subsets first.
        let mut start = 0usize;
        while start < indices.len() {
            let end = (start + chunk_size).min(indices.len());
            let sub_idx = &indices[start..end];
            let sub_vecs: Vec<DstVector> = sub_idx.iter().map(|&i| vectors[i].clone()).collect();
            let sub_ora: Vec<EvalOutcome> = sub_idx.iter().map(|&i| oracle[i].clone()).collect();
            shrink_evaluations = shrink_evaluations.saturating_add(1);
            if test_candidate_diverges(&sub_vecs, &sub_ora)?.is_some() {
                indices = sub_idx.to_vec();
                n = 2;
                reduced = true;
                break;
            }
            start = end;
        }
        if reduced {
            continue;
        }

        // Try complements if subsets did not reproduce.
        let mut start = 0usize;
        while start < indices.len() {
            let end = (start + chunk_size).min(indices.len());
            let mut comp_idx = Vec::with_capacity(indices.len() - (end - start));
            comp_idx.extend_from_slice(&indices[..start]);
            comp_idx.extend_from_slice(&indices[end..]);
            if !comp_idx.is_empty() {
                let comp_vecs: Vec<DstVector> =
                    comp_idx.iter().map(|&i| vectors[i].clone()).collect();
                let comp_ora: Vec<EvalOutcome> =
                    comp_idx.iter().map(|&i| oracle[i].clone()).collect();
                shrink_evaluations = shrink_evaluations.saturating_add(1);
                if test_candidate_diverges(&comp_vecs, &comp_ora)?.is_some() {
                    indices = comp_idx;
                    n = (n - 1).max(2);
                    reduced = true;
                    break;
                }
            }
            start = end;
        }
        if !reduced && !advance_ddmin_granularity(&mut n, indices.len()) {
            break;
        }
    }

    let first_idx = *indices.first().ok_or_else(|| {
        "E_RSI_DST_SHRINK_EMPTY: ddmin sequence unexpectedly became empty".to_string()
    })?;
    let mut minimal_vec = vectors[first_idx].clone();
    let mut minimal_expected = oracle[first_idx].clone();

    // Phase 2: Byte-level ddmin over non-zero bytes of `minimal_vec.io` (zeroing redundant bytes
    // while re-evaluating `frozen_prog` oracle to ensure genuine semantic divergence persists).
    let mut active_positions: Vec<usize> = minimal_vec
        .io
        .iter()
        .enumerate()
        .filter_map(|(pos, &b)| if b != 0 { Some(pos) } else { None })
        .collect();

    if active_positions.len() > 1 {
        let mut pn = 2usize;
        while active_positions.len() >= 2 {
            let chunk_size = active_positions.len().div_ceil(pn);
            let mut reduced = false;
            let mut start = 0usize;
            while start < active_positions.len() {
                let end = (start + chunk_size).min(active_positions.len());
                let mut probe = minimal_vec.clone();
                for &pos in &active_positions[start..end] {
                    probe.io[pos] = 0;
                }
                shrink_evaluations = shrink_evaluations.saturating_add(1);
                let probe_expected = eval_spec_oracle(frozen_prog, &probe)?;
                let probe_slice = [probe.clone()];
                let ora_slice = [probe_expected.clone()];
                if test_candidate_diverges(&probe_slice, &ora_slice)?.is_some() {
                    minimal_vec = probe;
                    minimal_expected = probe_expected;
                    let mut next_active =
                        Vec::with_capacity(active_positions.len() - (end - start));
                    next_active.extend_from_slice(&active_positions[..start]);
                    next_active.extend_from_slice(&active_positions[end..]);
                    active_positions = next_active;
                    pn = (pn - 1).max(2);
                    reduced = true;
                    break;
                }
                start = end;
            }
            if !reduced && !advance_ddmin_granularity(&mut pn, active_positions.len()) {
                break;
            }
        }
    }

    // Confirm bit-identical reproduction on the minimized single vector.
    let final_slice = [minimal_vec.clone()];
    let final_ora = [minimal_expected.clone()];
    let (_, actual) = test_candidate_diverges(&final_slice, &final_ora)?.ok_or_else(|| {
        "E_RSI_DST_SHRINK_REPLAY: minimized counterexample failed replay".to_string()
    })?;

    let mut cx_hasher = blake3::Hasher::new();
    cx_hasher.update(b"noble-rsi-dst-counterexample/v1\0");
    cx_hasher.update(&minimal_vec.op.to_le_bytes());
    cx_hasher.update(&minimal_vec.arg.to_le_bytes());
    cx_hasher.update(&minimal_expected.rc.to_le_bytes());
    cx_hasher.update(&actual.rc.to_le_bytes());
    cx_hasher.update(&minimal_vec.io);

    let witness = DstCounterexampleWitness {
        op: minimal_vec.op,
        arg: minimal_vec.arg,
        expected_rc: minimal_expected.rc,
        actual_rc: actual.rc,
        original_vector_count,
        shrunk_vector_count: indices.len(),
        shrunk_payload_bytes: active_positions.len(),
        shrink_evaluations,
        counterexample_blake3: encode_hex(cx_hasher.finalize().as_bytes()),
    };
    Ok((minimal_vec, minimal_expected, witness))
}

/// Runs ChaosControl DST pre-falsification on lowered x86-64 candidate bytes against the frozen
/// `.nssa` semantic oracle BEFORE Lean 4.35 is ever invoked.
fn run_chaoscontrol_dst_prefalsifier(
    candidate_label: &str,
    frozen_prog: &StoreWorldSsaProgram,
    run_dir: &Path,
    candidate_x86: &[u8],
    candidate_ast_for_fast_shrink: Option<&StoreWorldSsaProgram>,
    ctx_len: usize,
    io_len: usize,
    vectors: &[DstVector],
    oracle: &[EvalOutcome],
) -> Result<DstCandidateVerdict, String> {
    let started = Instant::now();
    let code_hash = *blake3::hash(candidate_x86).as_bytes();
    let observed =
        batch_exec_x86_64_4arg(run_dir, candidate_x86, &code_hash, ctx_len, io_len, vectors)?;

    let mut first_mismatch: Option<usize> = None;
    let mut passed_count: usize = 0;
    for (idx, (obs, exp)) in observed.iter().zip(oracle.iter()).enumerate() {
        if obs == exp {
            passed_count = passed_count.saturating_add(1);
        } else if first_mismatch.is_none() {
            first_mismatch = Some(idx);
        }
    }

    if first_mismatch.is_none() {
        let elapsed_us = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
        return Ok(DstCandidateVerdict {
            candidate_label: candidate_label.to_string(),
            dst_falsified: false,
            lean_invoked: false,
            vectors_tested: vectors.len(),
            vectors_passed: passed_count,
            elapsed_us,
            counterexample: None,
        });
    }

    // Falsified! Shrink deterministically with ddmin (using candidate AST for sub-millisecond
    // shrink probes when available, then confirming the exact minimized counterexample directly on
    // real x86-64 silicon; or directly on silicon when AST matches spec).
    let witness = if let Some(mutant_prog) = candidate_ast_for_fast_shrink {
        let (min_vec, min_expected, w) =
            ddmin_shrink_counterexample(frozen_prog, vectors, oracle, |sub_vecs, sub_ora| {
                for (idx, (v, exp)) in sub_vecs.iter().zip(sub_ora.iter()).enumerate() {
                    let got = eval_spec_oracle(mutant_prog, v)?;
                    if &got != exp {
                        return Ok(Some((idx, got)));
                    }
                }
                Ok(None)
            })?;
        // Confirm real x86-64 silicon divergence on the exact minimized counterexample vector!
        let silicon_out = batch_exec_x86_64_4arg(
            run_dir,
            candidate_x86,
            &code_hash,
            ctx_len,
            io_len,
            &[min_vec],
        )?;
        if silicon_out.first() == Some(&min_expected) {
            return Err(
                "E_RSI_DST_SILICON_CONFIRM: shrunk mutant counterexample did not reproduce on silicon"
                    .to_string(),
            );
        }
        w
    } else {
        let (_, _, w) =
            ddmin_shrink_counterexample(frozen_prog, vectors, oracle, |sub_vecs, sub_ora| {
                let out = batch_exec_x86_64_4arg(
                    run_dir,
                    candidate_x86,
                    &code_hash,
                    ctx_len,
                    io_len,
                    sub_vecs,
                )?;
                for (idx, (got, exp)) in out.into_iter().zip(sub_ora.iter()).enumerate() {
                    if &got != exp {
                        return Ok(Some((idx, got)));
                    }
                }
                Ok(None)
            })?;
        w
    };

    let elapsed_us = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
    Ok(DstCandidateVerdict {
        candidate_label: candidate_label.to_string(),
        dst_falsified: true,
        lean_invoked: false,
        vectors_tested: vectors.len(),
        vectors_passed: passed_count,
        elapsed_us,
        counterexample: Some(witness),
    })
}

pub fn find_lean_and_export_bins() -> Result<(PathBuf, PathBuf), String> {
    let mut dirs = Vec::new();
    if let Some(d) = env::var_os("NOBLE_LEAN_BIN_DIR").filter(|v| !v.is_empty()) {
        dirs.push(PathBuf::from(d));
    }
    if let Some(d) = env::var_os("NOBLE_TOOLCHAIN_DIR").filter(|v| !v.is_empty()) {
        let root = PathBuf::from(d);
        dirs.push(root.join("bin"));
        dirs.push(root);
    }
    dirs.extend(
        env::var_os("PATH")
            .into_iter()
            .flat_map(|p| env::split_paths(&p).collect::<Vec<_>>())
            .filter(|e| !e.as_os_str().is_empty()),
    );
    dirs.into_iter()
        .map(|dir| (dir.join("lean"), dir.join("leanexport")))
        .find(|(lean, exp)| lean.is_file() && exp.is_file())
        .ok_or_else(|| {
            "E_RSI_LEAN_NOT_FOUND: pinned Lean 4.35 `lean` and `leanexport` not found on NOBLE_LEAN_BIN_DIR or PATH"
                .to_string()
        })
}

pub fn format_flat_u8_list_for_lean(chunk: &[u8]) -> String {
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

pub fn format_chunked_u8_let_tails_for_lean(bytes: &[u8]) -> String {
    let chunks: Vec<&[u8]> = bytes.chunks(128).collect();
    let groups: Vec<&[&[u8]]> = chunks.chunks(16).collect();
    if groups.len() <= 1 {
        let joined: Vec<String> = chunks
            .iter()
            .map(|c| format_flat_u8_list_for_lean(c))
            .collect();
        return format!("[{}]", joined.join(", "));
    }

    let push_cons_group = |out: &mut String, grp: &[&[u8]], tail: &str| {
        for c in grp {
            out.push_str(&format_flat_u8_list_for_lean(c));
            out.push_str(" :: ");
        }
        out.push_str(tail);
    };
    let mut out = String::with_capacity(bytes.len().saturating_mul(7).saturating_add(512));
    for gi in (1..groups.len()).rev() {
        let tail_ref = if gi + 1 == groups.len() {
            "([] : List (List UInt8))".to_string()
        } else {
            format!("t{}", gi + 1)
        };
        out.push_str(&format!("  let t{gi} : List (List UInt8) :=\n    "));
        push_cons_group(&mut out, groups[gi], &tail_ref);
        out.push('\n');
    }
    out.push_str("  ");
    push_cons_group(&mut out, groups[0], "t1");
    out
}

fn rsi_expected_stmt() -> OptionBNoStdExprAst {
    let c = |n: &str| OptionBNoStdExprAst::Const(String::from(n));
    OptionBNoStdExprAst::app_chain(
        c("Eq"),
        vec![
            c("Bool"),
            OptionBNoStdExprAst::app(c(RSI_LEAN_PRED_NAME), c(RSI_LEAN_CODE_DEF)),
            c("Bool.true"),
        ],
    )
}

fn compile_and_export_lean_module(
    lean_bin: &Path,
    leanexport_bin: &Path,
    work_dir: &Path,
    module_name: &str,
    src: &str,
    roots: &[&str],
) -> Result<String, String> {
    let lean_path = work_dir.join(format!("{module_name}.lean"));
    let olean_path = work_dir.join(format!("{module_name}.olean"));
    fs::write(&lean_path, src).map_err(|e| {
        format!(
            "E_RSI_LEAN_IO: failed writing `{}`: {e}",
            lean_path.display()
        )
    })?;

    let lean_dir = lean_bin
        .parent()
        .ok_or_else(|| "E_RSI_LEAN_PATH: lean binary has no parent dir".to_string())?;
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
        .map_err(|e| format!("E_RSI_LEAN_SPAWN: failed spawning lean: {e}"))?;
    check_cmd_output_ok(
        &compile_out,
        "E_RSI_LEAN_COMPILE",
        &format!("Lean 4.35 failed for `{module_name}`"),
        true,
    )?;

    let mut exp = Command::new(leanexport_bin);
    exp.env("PATH", &combined_path)
        .env("LEAN_PATH", work_dir)
        .arg(module_name)
        .arg("--");
    for r in roots {
        exp.arg(r);
    }
    let exp_out = exp
        .output()
        .map_err(|e| format!("E_RSI_LEANEXPORT_SPAWN: failed spawning leanexport: {e}"))?;
    check_cmd_output_ok(
        &exp_out,
        "E_RSI_LEANEXPORT_FAILED",
        &format!("leanexport failed for `{module_name}`"),
        false,
    )?;
    String::from_utf8(exp_out.stdout)
        .map_err(|e| format!("E_RSI_LEANEXPORT_UTF8: non-UTF8 export: {e}"))
}

struct RsiLeanBaseState {
    checkpoint: BaseEnvCheckpoint,
    meaning_pin: [u8; 32],
    limits: KernelCheckLimits,
    base_olean_bytes: Vec<u8>,
}

fn load_or_init_rsi_lean_base(
    store_dir: &Path,
    lean_bin: &Path,
    leanexport_bin: &Path,
) -> Result<RsiLeanBaseState, String> {
    let limits = KernelCheckLimits {
        max_steps: 50_000_000,
        max_depth: 4096,
        max_expr_nodes: 4_000_000,
        max_decls: 100_000,
    };

    let base_dir = store_dir.join("base");
    reject_symlink_if_exists(&base_dir, "store base dir")?;
    let base_olean_path = base_dir.join("RsiStoreLoopBase.olean");
    let base_ndjson_path = base_dir.join("RsiStoreLoopBase.ndjson");
    let spec_nld1_path = base_dir.join("RsiStoreLoopSpec.nld1");

    let (base_ndjson_bytes, spec_nld1_bytes, base_olean_bytes) =
        if base_olean_path.is_file() && base_ndjson_path.is_file() && spec_nld1_path.is_file() {
            let b = read_regular_file_bounded(
                &base_ndjson_path,
                MAX_BASE_LEAN_BYTES,
                "RsiStoreLoopBase.ndjson",
            )?;
            let s = read_regular_file_bounded(
                &spec_nld1_path,
                MAX_BASE_LEAN_BYTES,
                "RsiStoreLoopSpec.nld1",
            )?;
            let o = read_regular_file_bounded(
                &base_olean_path,
                MAX_BASE_LEAN_BYTES,
                "RsiStoreLoopBase.olean",
            )?;
            (b, s, o)
        } else {
            fs::create_dir_all(&base_dir)
                .map_err(|e| format!("E_RSI_IO: failed creating `{}`: {e}", base_dir.display()))?;
            let work_dir = base_dir.join(format!(".build-rsi-base-{}", unique_ephemeral_tag()));
            fs::create_dir_all(&work_dir)
                .map_err(|e| format!("E_RSI_IO: failed creating `{}`: {e}", work_dir.display()))?;
            let build_res = (|| -> Result<(Vec<u8>, Vec<u8>, Vec<u8>), String> {
                let base_ndjson = compile_and_export_lean_module(
                    lean_bin,
                    leanexport_bin,
                    &work_dir,
                    "RsiStoreLoopBase",
                    RSI_LEAN_BASE_SRC,
                    &["rsiBaseAnchor", "rsi_base_anchor_thm"],
                )?;
                let cp = checkpoint_base_env(
                    base_ndjson.as_bytes(),
                    BaseCheckpointRoots::AllDeclsInDag,
                    MAX_BASE_LEAN_BYTES as usize,
                    &limits,
                )
                .map_err(|e| format!("E_RSI_BASE_CHECKPOINT: {e}"))?;
                let spec_src = format!(
                    "import RsiStoreLoopBase\n\
                     {RSI_LEAN_SEM_SRC}\
                     def rsiCode : List (List UInt8) := []\n\
                     end RsiStoreLoop\n"
                );
                let spec_ndjson = compile_and_export_lean_module(
                    lean_bin,
                    leanexport_bin,
                    &work_dir,
                    "RsiStoreLoopSpec",
                    &spec_src,
                    &[RSI_LEAN_PRED_NAME, RSI_LEAN_CODE_DEF],
                )?;
                let spec_nld1 = encode_delta_from_text_export(
                    &spec_ndjson,
                    cp.base_decl_names(),
                    cp.closure_blake3(),
                )
                .map_err(|e| format!("E_RSI_SPEC_NLD1: {e}"))?;
                let base_olean = read_regular_file_bounded(
                    &work_dir.join("RsiStoreLoopBase.olean"),
                    MAX_BASE_LEAN_BYTES,
                    "RsiStoreLoopBase.olean",
                )?;
                Ok((base_ndjson.into_bytes(), spec_nld1, base_olean))
            })();
            let _ = fs::remove_dir_all(&work_dir);
            let (b, s, o) = build_res?;
            write_file_atomic_checked(&base_olean_path, &o)?;
            write_file_atomic_checked(&base_ndjson_path, &b)?;
            write_file_atomic_checked(&spec_nld1_path, &s)?;
            (b, s, o)
        };

    let checkpoint = checkpoint_base_env(
        &base_ndjson_bytes,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_BASE_LEAN_BYTES as usize,
        &limits,
    )
    .map_err(|e| format!("E_RSI_BASE_CHECKPOINT: {e}"))?;
    let meaning_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &spec_nld1_bytes,
        &rsi_expected_stmt(),
        RSI_LEAN_CODE_DEF,
        ByteListLayout::ChunkedListU8,
        limits,
    )
    .map_err(|e| format!("E_RSI_MEANING_PIN: {e}"))?;

    Ok(RsiLeanBaseState {
        checkpoint,
        meaning_pin,
        limits,
        base_olean_bytes,
    })
}

fn build_code_bound_npkg_v3(
    store_dir: &Path,
    lean_bin: &Path,
    leanexport_bin: &Path,
    base: &RsiLeanBaseState,
    mod_name: &str,
    symbol_name: &str,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    stack_bound_bytes: usize,
    exec_bytes: &[u8],
    elf_bytes: &[u8],
    metadata_bytes: &[u8],
) -> Result<Vec<u8>, String> {
    let work_dir = store_dir.join(format!(
        ".tmp-rsi-proof-{mod_name}-{}",
        unique_ephemeral_tag()
    ));
    fs::create_dir_all(&work_dir)
        .map_err(|e| format!("E_RSI_IO: failed creating `{}`: {e}", work_dir.display()))?;

    let build_res = (|| -> Result<Vec<u8>, String> {
        fs::write(
            work_dir.join("RsiStoreLoopBase.olean"),
            &base.base_olean_bytes,
        )
        .map_err(|e| format!("E_RSI_IO: failed staging base olean: {e}"))?;
        let proof_src = format!(
            "import RsiStoreLoopBase\n\
             set_option maxRecDepth 65536\n\
             set_option maxHeartbeats 8000000\n\
             {RSI_LEAN_SEM_SRC}\
             noncomputable def rsiCode : List (List UInt8) :=\n\
             {}\n\n\
             theorem rsi_x86_pic_ret_safe : rsiX86PicRetSafe rsiCode = true := by rfl\n\
             end RsiStoreLoop\n",
            format_chunked_u8_let_tails_for_lean(exec_bytes)
        );
        let proof_ndjson = compile_and_export_lean_module(
            lean_bin,
            leanexport_bin,
            &work_dir,
            mod_name,
            &proof_src,
            &[RSI_LEAN_TARGET_ROOT],
        )?;
        let nld1_bytes = encode_delta_from_text_export(
            &proof_ndjson,
            base.checkpoint.base_decl_names(),
            base.checkpoint.closure_blake3(),
        )
        .map_err(|e| format!("E_RSI_NLD1_ENCODE: {mod_name}: {e}"))?;

        let size_u32 = u32::try_from(exec_bytes.len())
            .map_err(|_| "E_RSI_SIZE: exec_bytes length exceeds u32".to_string())?;
        let stack_u32 = u32::try_from(stack_bound_bytes)
            .map_err(|_| "E_RSI_SIZE: stack_bound_bytes exceeds u32".to_string())?;

        let syms = [NpkgV3BuildSymbol {
            name: symbol_name,
            exec_offset: 0,
            size_bytes: size_u32,
            stack_bound_bytes: stack_u32,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id,
            target_root: RSI_LEAN_TARGET_ROOT,
            nld1_bytes: &nld1_bytes,
        }];
        build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes,
            exec_text_bytes: exec_bytes,
            payload_bytes: elf_bytes,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .map_err(|e| format!("E_RSI_NPKG_BUILD: {mod_name}: {e}"))
    })();

    let _ = fs::remove_dir_all(&work_dir);
    build_res
}

/// Live native x86-64 Stage-1 execution port backed by [`RevocableInMemoryExecPort`] and
/// strict hardware-W^X static ELF64 execution (ZERO `unsafe`, ZERO raw `mprotect(..., PROT_EXEC)`).
struct NativeStaticElfStage1Port {
    inner: RevocableInMemoryExecPort,
    run_dir: PathBuf,
}

impl NativeStaticElfStage1Port {
    fn new(max_total_bytes: usize, run_dir: PathBuf) -> Self {
        Self {
            inner: RevocableInMemoryExecPort::new(max_total_bytes),
            run_dir,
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

impl ExecMemoryPort for NativeStaticElfStage1Port {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        self.inner.alloc_rw_pages(byte_len)
    }

    fn write_code(
        &mut self,
        region: ExecRegionId,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ExecMemoryError> {
        ExecMemoryPort::write_code(&mut self.inner, region, offset, bytes)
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

impl RevocableExecMemoryPort for NativeStaticElfStage1Port {
    fn revoke_rx_region(&mut self, region: SealedExecRegion) -> Result<(), ExecMemoryError> {
        self.inner.revoke_rx_region(region)
    }

    fn active_rx_region_count(&self) -> usize {
        self.inner.active_rx_region_count()
    }
}

impl Stage1SealedExec4ArgPort for NativeStaticElfStage1Port {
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
        let slice_hash = *blake3::hash(code_slice).as_bytes();
        let single_vec = [DstVector {
            ctx_init: args.buf0.to_vec(),
            io: args.buf1.to_vec(),
            op: args.op,
            arg: args.arg,
        }];
        let outcomes = batch_exec_x86_64_4arg(
            &self.run_dir,
            code_slice,
            &slice_hash,
            args.buf0.len(),
            args.buf1.len(),
            &single_vec,
        )
        .map_err(|e| EmbedError::new("E_STAGE1_NATIVE_EXEC_TRAP", e))?;
        let first = outcomes.into_iter().next().ok_or_else(|| {
            EmbedError::new("E_STAGE1_NATIVE_EXEC_TRAP", "missing live silicon outcome")
        })?;
        if first.ctx_out.len() != args.buf0.len() {
            return Err(EmbedError::new(
                "E_STAGE1_NATIVE_EXEC_TRAP",
                "ctx output buffer length mismatch",
            ));
        }
        args.buf0.copy_from_slice(&first.ctx_out);
        Ok(first.rc)
    }
}

fn build_pinned_auth_and_policy<'a>(
    npkg_bytes: &[u8],
    symbol_name: &str,
    spec_id: [u8; 32],
    base: &'a RsiLeanBaseState,
    stmts: &'a mut BTreeMap<(String, String), OptionBNoStdExprAst>,
    bindings: &'a mut BTreeMap<(String, String), DeltaCodeBinding>,
    expected_spec_ids: &'a mut BTreeMap<(String, String), [u8; 32]>,
) -> Result<(NpkgV3Auth<'static>, NpkgV3AdmissionPolicy<'a>), String> {
    let st = verify_npkg_v3_structural_bytes(npkg_bytes)
        .map_err(|e| format!("E_RSI_NPKG_STRUCTURAL: {e}"))?;
    if st.spec_id() != &spec_id {
        return Err(
            "E_RSI_SPEC_ID_DRIFT: .npkg v3 header spec_id disagreed with frozen spec_id"
                .to_string(),
        );
    }
    let key = (
        String::from(NpkgCoreIsaProfile::X86_64Avx2.as_str()),
        String::from(symbol_name),
    );
    stmts.clear();
    bindings.clear();
    expected_spec_ids.clear();
    let _ = stmts.insert(key.clone(), rsi_expected_stmt());
    let _ = expected_spec_ids.insert(key.clone(), spec_id);
    let _ = bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: String::from(RSI_LEAN_CODE_DEF),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: base.meaning_pin,
        },
    );
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(*st.exec_text_blake3()),
        expected_artifact_blake3: Some(*st.artifact_blake3()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &base.checkpoint,
        expected_symbol_spec_ids: Some(expected_spec_ids),
        expected_statements: stmts,
        symbol_bindings: bindings,
        limits: base.limits,
    };
    Ok((auth, policy))
}

fn verify_live_registry_parity(
    registry: &Stage1SelfHostedTcbRegistry,
    role: Stage1TcbRole,
    port: &NativeStaticElfStage1Port,
    vectors: &[DstVector],
    oracle: &[EvalOutcome],
    gen_label: &str,
) -> Result<Vec<EvalOutcome>, String> {
    let mut results = Vec::with_capacity(vectors.len());
    for (idx, (vec, exp)) in vectors.iter().zip(oracle.iter()).enumerate() {
        let mut buf0 = vec.ctx_init.clone();
        let mut buf1 = vec.io.clone();
        let mut args = Stage1CallArgs {
            buf0: &mut buf0,
            buf1: &mut buf1,
            op: vec.op,
            arg: vec.arg,
        };
        let rc = registry
            .execute_admitted_4arg(role, port, &mut args)
            .map_err(|e| format!("E_RSI_LIVE_{gen_label}_DISPATCH: vec {idx}: {e}"))?;
        if buf1 != vec.io {
            return Err(format!(
                "E_RSI_LIVE_{gen_label}_IO_MUTATED: vec {idx} violated read-only %io immutability"
            ));
        }
        let actual = EvalOutcome { rc, ctx_out: buf0 };
        if &actual != exp {
            return Err(format!(
                "E_RSI_LIVE_{gen_label}_PARITY: vec {idx} (op={}, arg={}) diverged (live_rc={}, oracle_rc={})",
                vec.op, vec.arg, actual.rc, exp.rc
            ));
        }
        results.push(actual);
    }
    Ok(results)
}

/// Runs the full 5-stage closed autonomous verified store-optimization loop.
pub fn run_autonomous_rsi_store_loop(
    config: &AutonomousRsiLoopConfig,
) -> Result<AutonomousRsiLoopReceipt, String> {
    let AutonomousRsiLoopConfig {
        kernel_path,
        role,
        store_dir,
        inject_mutant,
        dst_seed,
        dst_vector_count,
    } = config;

    let symbol_name = role.default_symbol_name();
    reject_symlink_if_exists(store_dir, "store dir")?;
    fs::create_dir_all(store_dir)
        .map_err(|e| format!("E_RSI_IO: failed creating `{}`: {e}", store_dir.display()))?;
    let run_dir = store_dir.join("run");

    // -------------------------------------------------------------------------
    // Stage 1: Spec Freeze & Reflect
    // -------------------------------------------------------------------------
    let raw_nssa = read_regular_file_bounded(kernel_path, MAX_NSSA_FILE_BYTES, ".nssa kernel")?;
    let source = String::from_utf8(raw_nssa)
        .map_err(|e| format!("E_RSI_UTF8: kernel `.nssa` is not valid UTF-8: {e}"))?;
    let frozen_prog = parse_store_world_ssa(&source)
        .map_err(|e| format!("E_RSI_PARSE: failed parsing kernel `.nssa`: {e}"))?;
    if !frozen_prog.callees().is_empty()
        || !frozen_prog.sw_callees().is_empty()
        || !frozen_prog.sw_imports().is_empty()
    {
        return Err(format!(
            "E_RSI_UNSUPPORTED_CALLEES: kernel `{}` has external callees; optimize-loop requires a self-contained leaf StoreWorld kernel",
            frozen_prog.fn_name()
        ));
    }
    if frozen_prog.arity() != 4 {
        return Err(format!(
            "E_RSI_ARITY: Stage-1 TCB kernel `{}` must have 4-arg StoreWorld ABI (found arity={})",
            frozen_prog.fn_name(),
            frozen_prog.arity()
        ));
    }

    let (spec_id_before, contract_id, abi_id) = compute_4layer_identities(&frozen_prog, *role)?;
    let spec_id_before_hex = encode_hex(&spec_id_before);
    let (ctx_len, io_len) = extract_4arg_buffer_sizes(&frozen_prog);

    let dst_vectors = generate_chaoscontrol_dst_vectors(
        *role,
        ctx_len,
        io_len,
        *dst_seed,
        (*dst_vector_count).max(MIN_RSI_DST_VECTOR_COUNT),
    );
    let mut oracle_outcomes = Vec::with_capacity(dst_vectors.len());
    for vec in &dst_vectors {
        oracle_outcomes.push(eval_spec_oracle(&frozen_prog, vec)?);
    }

    // -------------------------------------------------------------------------
    // Stage 2: Candidate Generation (baseline, regalloc, + optional hostile mutant)
    // -------------------------------------------------------------------------
    let baseline_art = compile_store_world_ssa_to_linked_elf(&source, Some(symbol_name))
        .map_err(|e| format!("E_RSI_LOWER_BASELINE: {e}"))?;
    let candidate_art = compile_store_world_ssa_regalloc(&source, Some(symbol_name))
        .map_err(|e| format!("E_RSI_LOWER_REGALLOC: {e}"))?;
    if baseline_art.linked_text_bytes.is_empty() || candidate_art.text_bytes.is_empty() {
        return Err("E_RSI_LOWER_EMPTY: lowered machine bytes must be non-empty".to_string());
    }
    if baseline_art.linked_text_bytes == candidate_art.text_bytes {
        return Err(
            "E_RSI_NO_DISTINCT_CANDIDATE: baseline and regalloc realizations are byte-identical"
                .to_string(),
        );
    }

    // -------------------------------------------------------------------------
    // Stage 3: ChaosControl DST Pre-Falsifier & Counterexample Shrinker
    // -------------------------------------------------------------------------
    let (
        dst_mutant_killed,
        dst_mutant_lean_skipped,
        dst_mutant_kill_us,
        dst_shrunk_counterexample_len,
        dst_mutant_verdict,
    ) = if *inject_mutant {
        let mutant_src = synthesize_hostile_nssa_mutant(&source)?;
        let mutant_prog =
            parse_store_world_ssa(&mutant_src).map_err(|e| format!("E_RSI_MUTANT_PARSE: {e}"))?;
        let mutant_art = compile_store_world_ssa_regalloc(&mutant_src, Some(symbol_name))
            .map_err(|e| format!("E_RSI_MUTANT_LOWER: {e}"))?;
        let verdict = run_chaoscontrol_dst_prefalsifier(
            "hostile_mutant_regalloc",
            &frozen_prog,
            &run_dir,
            &mutant_art.text_bytes,
            Some(&mutant_prog),
            ctx_len,
            io_len,
            &dst_vectors,
            &oracle_outcomes,
        )?;
        if !verdict.dst_falsified || verdict.lean_invoked {
            return Err(
                "E_RSI_MUTANT_SURVIVED_DST: injected hostile mutant was NOT killed by ChaosControl DST pre-falsifier"
                    .to_string(),
            );
        }
        let cx_len = verdict
            .counterexample
            .as_ref()
            .map_or(0, |c| c.shrunk_vector_count);
        let kill_us = verdict.elapsed_us;
        (true, !verdict.lean_invoked, kill_us, cx_len, Some(verdict))
    } else {
        (false, false, 0, 0, None)
    };

    // Pre-falsify both baseline and optimized regalloc candidate on real x86-64 silicon BEFORE
    // spending any Lean 4.35 proof time!
    let baseline_dst = run_chaoscontrol_dst_prefalsifier(
        "baseline",
        &frozen_prog,
        &run_dir,
        &baseline_art.linked_text_bytes,
        None,
        ctx_len,
        io_len,
        &dst_vectors,
        &oracle_outcomes,
    )?;
    if baseline_dst.dst_falsified {
        return Err(format!(
            "E_RSI_BASELINE_DST_FAILED: baseline realization failed ChaosControl DST preflight ({:?})",
            baseline_dst.counterexample
        ));
    }

    let mut dst_candidate_verdict = run_chaoscontrol_dst_prefalsifier(
        "regalloc_candidate",
        &frozen_prog,
        &run_dir,
        &candidate_art.text_bytes,
        None,
        ctx_len,
        io_len,
        &dst_vectors,
        &oracle_outcomes,
    )?;
    if dst_candidate_verdict.dst_falsified {
        return Err(format!(
            "E_RSI_CANDIDATE_DST_FALSIFIED: regalloc candidate killed by ChaosControl DST before Lean ({:?})",
            dst_candidate_verdict.counterexample
        ));
    }
    if dst_candidate_verdict.vectors_passed < MIN_RSI_DST_VECTOR_COUNT {
        return Err(format!(
            "E_RSI_DST_INSUFFICIENT_VECTORS: passed {} < {}",
            dst_candidate_verdict.vectors_passed, MIN_RSI_DST_VECTOR_COUNT
        ));
    }

    // -------------------------------------------------------------------------
    // Stage 4: Lean 4.35 Formal Proof & `.npkg` v3 Packaging (DST survivors only!)
    // -------------------------------------------------------------------------
    let (lean_bin, leanexport_bin) = find_lean_and_export_bins()?;
    let lean_base = load_or_init_rsi_lean_base(store_dir, &lean_bin, &leanexport_bin)?;
    dst_candidate_verdict.lean_invoked = true;

    let baseline_meta = serde_json::to_vec(&serde_json::json!({
        "schema": "noble-autonomous-rsi-artifact/v1",
        "realization": "baseline",
        "role": role.as_str(),
        "spec_id": spec_id_before_hex,
    }))
    .map_err(|e| format!("E_RSI_JSON: {e}"))?;
    let candidate_meta = serde_json::to_vec(&serde_json::json!({
        "schema": "noble-autonomous-rsi-artifact/v1",
        "realization": "regalloc",
        "role": role.as_str(),
        "spec_id": spec_id_before_hex,
    }))
    .map_err(|e| format!("E_RSI_JSON: {e}"))?;

    let build_pkg = |mod_name: &str, stack: usize, text: &[u8], elf: &[u8], meta: &[u8]| {
        build_code_bound_npkg_v3(
            store_dir,
            &lean_bin,
            &leanexport_bin,
            &lean_base,
            mod_name,
            symbol_name,
            spec_id_before,
            contract_id,
            abi_id,
            stack,
            text,
            elf,
            meta,
        )
    };
    let (baseline_npkg_bytes, candidate_npkg_bytes) = std::thread::scope(|scope| {
        let b_handle = scope.spawn(|| {
            build_pkg(
                "RsiStoreLoopProofBaseline",
                baseline_art.static_stack_bound_bytes,
                &baseline_art.linked_text_bytes,
                &baseline_art.elf_bytes,
                &baseline_meta,
            )
        });
        let c_handle = scope.spawn(|| {
            build_pkg(
                "RsiStoreLoopProofCandidate",
                candidate_art.static_stack_bound_bytes,
                &candidate_art.text_bytes,
                &candidate_art.elf_bytes,
                &candidate_meta,
            )
        });
        let b_res = b_handle
            .join()
            .map_err(|_| "E_RSI_LEAN_THREAD: baseline proof thread panicked".to_string())??;
        let c_res = c_handle
            .join()
            .map_err(|_| "E_RSI_LEAN_THREAD: candidate proof thread panicked".to_string())??;
        Ok::<(Vec<u8>, Vec<u8>), String>((b_res, c_res))
    })?;

    let baseline_code_bytes = baseline_art.linked_text_bytes.len();
    let candidate_code_bytes = candidate_art.text_bytes.len();
    let code_bytes_saved = baseline_code_bytes.saturating_sub(candidate_code_bytes);
    let pareto_improved = candidate_code_bytes <= baseline_code_bytes;

    // -------------------------------------------------------------------------
    // Stage 5: CAS Store Publish & Live Atomic W^X Hot-Swap (Stage-0 Funnel)
    // -------------------------------------------------------------------------
    let baseline_npkg_blake3 = encode_hex(blake3::hash(&baseline_npkg_bytes).as_bytes());
    let candidate_npkg_blake3 = encode_hex(blake3::hash(&candidate_npkg_bytes).as_bytes());

    let blobs_dir = store_dir.join("blobs");
    reject_symlink_if_exists(&blobs_dir, "store blobs dir")?;
    let baseline_blob_path = blobs_dir.join(format!("{baseline_npkg_blake3}.npkg"));
    let candidate_blob_path = blobs_dir.join(format!("{candidate_npkg_blake3}.npkg"));
    write_file_atomic_checked(&baseline_blob_path, &baseline_npkg_bytes)?;
    write_file_atomic_checked(&candidate_blob_path, &candidate_npkg_bytes)?;

    // Reload BOTH `.npkg` v3 blobs from CAS disk before Stage-0 admission.
    let disk_baseline_npkg =
        read_regular_file_bounded(&baseline_blob_path, NPKG_MAX_FILE_BYTES, "baseline .npkg")?;
    let disk_candidate_npkg =
        read_regular_file_bounded(&candidate_blob_path, NPKG_MAX_FILE_BYTES, "candidate .npkg")?;
    if encode_hex(blake3::hash(&disk_baseline_npkg).as_bytes()) != baseline_npkg_blake3
        || encode_hex(blake3::hash(&disk_candidate_npkg).as_bytes()) != candidate_npkg_blake3
    {
        return Err(
            "E_RSI_CAS_ROUNDTRIP: disk .npkg v3 digest disagreed with published CAS digest"
                .to_string(),
        );
    }

    let pool_cap = align_up(
        baseline_code_bytes
            .saturating_add(candidate_code_bytes)
            .max(4096),
        4096,
    )
    .saturating_mul(4);
    let mut port = NativeStaticElfStage1Port::new(pool_cap, run_dir);
    let mut registry = Stage1SelfHostedTcbRegistry::new();
    match registry.policy() {
        Stage1DispatchPolicy::StrictNpkgV3Only => {}
    }

    // Admit & install Gen 1 (baseline) strictly via Stage-0 `admit_stage1_tcb_kernel`.
    let mut stmts = BTreeMap::new();
    let mut bindings = BTreeMap::new();
    let mut expected_spec_ids = BTreeMap::new();
    let (b_auth, b_policy) = build_pinned_auth_and_policy(
        &disk_baseline_npkg,
        symbol_name,
        spec_id_before,
        &lean_base,
        &mut stmts,
        &mut bindings,
        &mut expected_spec_ids,
    )?;
    let baseline_handle = admit_stage1_tcb_kernel(
        &mut port,
        *role,
        symbol_name,
        &disk_baseline_npkg,
        &b_auth,
        &b_policy,
    )
    .map_err(|e| format!("E_RSI_ADMIT_GEN1: {e}"))?;
    let baseline_exec_text_blake3 = encode_hex(baseline_handle.exec_text_blake3());
    if baseline_handle.symbol_spec_id() != &spec_id_before {
        return Err("E_RSI_SPEC_ID_DRIFT: Gen-1 admitted handle spec_id mismatch".to_string());
    }
    registry
        .install_verified(baseline_handle)
        .map_err(|e| format!("E_RSI_INSTALL_GEN1: {e}"))?;
    let hotswap_old_generation = registry.role_generation(*role).ok_or_else(|| {
        "E_RSI_GEN1_MISSING: role generation missing after install_verified".to_string()
    })?;
    if hotswap_old_generation != 1 {
        return Err(format!(
            "E_RSI_GEN1_INVALID: expected generation 1, got {hotswap_old_generation}"
        ));
    }

    // Verify live x86-64 silicon execution on Gen 1.
    let live_count = dst_vectors.len().min(MAX_LIVE_PARITY_VECTORS);
    let live_vecs = &dst_vectors[..live_count];
    let live_oracle = &oracle_outcomes[..live_count];
    let gen1_results =
        verify_live_registry_parity(&registry, *role, &port, live_vecs, live_oracle, "GEN1")?;

    // Check Pareto improvement & spec immutability BEFORE atomic hot-swap.
    if !pareto_improved {
        return Err(format!(
            "E_RSI_PARETO_REGRESSION: candidate_code_bytes ({candidate_code_bytes}) > baseline_code_bytes ({baseline_code_bytes})"
        ));
    }

    // Re-read frozen kernel `.nssa` from disk to prove zero spec mutation across the loop.
    let after_raw_nssa =
        read_regular_file_bounded(kernel_path, MAX_NSSA_FILE_BYTES, ".nssa kernel (post)")?;
    let after_source = String::from_utf8(after_raw_nssa)
        .map_err(|e| format!("E_RSI_UTF8: post-loop kernel `.nssa` invalid UTF-8: {e}"))?;
    let after_prog = parse_store_world_ssa(&after_source)
        .map_err(|e| format!("E_RSI_PARSE: post-loop kernel `.nssa`: {e}"))?;
    let (spec_id_after, _, _) = compute_4layer_identities(&after_prog, *role)?;
    let spec_id_after_hex = encode_hex(&spec_id_after);
    if spec_id_before != spec_id_after {
        return Err(format!(
            "E_SPEC_WRITE_FORBIDDEN: frozen spec_id mutated during loop ({spec_id_before_hex} -> {spec_id_after_hex})"
        ));
    }

    // Admit Gen 2 (regalloc candidate) strictly via Stage-0 `admit_stage1_tcb_kernel`.
    let (c_auth, c_policy) = build_pinned_auth_and_policy(
        &disk_candidate_npkg,
        symbol_name,
        spec_id_after,
        &lean_base,
        &mut stmts,
        &mut bindings,
        &mut expected_spec_ids,
    )?;
    let candidate_handle = admit_stage1_tcb_kernel(
        &mut port,
        *role,
        symbol_name,
        &disk_candidate_npkg,
        &c_auth,
        &c_policy,
    )
    .map_err(|e| format!("E_RSI_ADMIT_GEN2: {e}"))?;
    let candidate_exec_text_blake3 = encode_hex(candidate_handle.exec_text_blake3());
    if candidate_handle.symbol_spec_id() != &spec_id_after {
        return Err("E_RSI_SPEC_ID_DRIFT: Gen-2 admitted handle spec_id mismatch".to_string());
    }

    // Atomically W^X hot-swap Gen 1 -> Gen 2 AND revoke Gen 1 RX region.
    let swap_receipt = registry
        .hot_swap_verified_and_revoke(&mut port, candidate_handle)
        .map_err(|e| format!("E_RSI_HOTSWAP_REVOKE: {e}"))?;
    let hotswap_new_generation = swap_receipt.generation();
    let old_generation_revoked = swap_receipt.old_region_revoked();
    if hotswap_new_generation != 2 || !old_generation_revoked {
        return Err(format!(
            "E_RSI_HOTSWAP_STATE: expected gen=2 & old_region_revoked=true (got gen={hotswap_new_generation}, revoked={old_generation_revoked})"
        ));
    }

    // Prove old Gen-1 RX region is strictly GuardUnmapped and unreadable.
    let old_region_id = swap_receipt.old_sealed_region().region_id();
    if port.revocable_state(old_region_id) != Some(RevocableRxState::GuardUnmapped) {
        return Err(
            "E_RSI_OLD_RX_NOT_UNMAPPED: displaced Gen-1 RX region is not GuardUnmapped".to_string(),
        );
    }
    expect_err_code(
        port.read_sealed_bytes(old_region_id),
        |e| e.code,
        E_EXEC_MEM_ALREADY_REVOKED,
        "E_RSI_OLD_RX_WRONG_ERR",
        "E_RSI_OLD_RX_STILL_READABLE: displaced Gen-1 RX region remained readable after revocation",
    )?;
    let active_rx_regions_after_hotswap = port.active_rx_region_count();
    let revoked_rx_regions_after_hotswap = port.revoked_rx_region_count();
    if active_rx_regions_after_hotswap != 1 || revoked_rx_regions_after_hotswap != 1 {
        return Err(format!(
            "E_RSI_RX_COUNTS: expected active=1 revoked=1 after hot-swap, got active={active_rx_regions_after_hotswap} revoked={revoked_rx_regions_after_hotswap}"
        ));
    }

    // Verify 100% live x86-64 silicon parity on Gen 2 against BOTH oracle and Gen 1 live results!
    let gen2_results =
        verify_live_registry_parity(&registry, *role, &port, live_vecs, live_oracle, "GEN2")?;
    if gen1_results != gen2_results {
        return Err(
            "E_RSI_GEN1_GEN2_DIVERGENCE: live silicon outputs diverged across hot-swap Gen 1 -> Gen 2"
                .to_string(),
        );
    }

    let mut receipt = AutonomousRsiLoopReceipt {
        schema: AUTONOMOUS_RSI_LOOP_SCHEMA_V1.to_string(),
        role: role.as_str().to_string(),
        symbol_name: symbol_name.to_string(),
        kernel_fn_name: frozen_prog.fn_name().to_string(),
        spec_id: spec_id_before_hex.clone(),
        spec_id_before: spec_id_before_hex.clone(),
        spec_id_after: spec_id_after_hex,
        spec_id_preserved: spec_id_before == spec_id_after,
        baseline_npkg_blake3,
        candidate_npkg_blake3,
        baseline_exec_text_blake3,
        candidate_exec_text_blake3,
        dst_seed: *dst_seed,
        dst_vectors_passed: dst_candidate_verdict.vectors_passed,
        dst_mutant_injected: *inject_mutant,
        dst_mutant_killed,
        dst_mutant_lean_skipped,
        dst_mutant_kill_us,
        dst_shrunk_counterexample_len,
        dst_mutant_verdict,
        dst_candidate_verdict,
        baseline_code_bytes,
        candidate_code_bytes,
        code_bytes_saved,
        baseline_stack_bound_bytes: baseline_art.static_stack_bound_bytes,
        candidate_stack_bound_bytes: candidate_art.static_stack_bound_bytes,
        pareto_improved,
        gen1_live_vectors_verified: gen1_results.len(),
        gen2_live_vectors_verified: gen2_results.len(),
        hotswap_old_generation,
        hotswap_new_generation,
        old_generation_revoked,
        active_rx_regions_after_hotswap,
        revoked_rx_regions_after_hotswap,
        store_baseline_npkg_path: baseline_blob_path.display().to_string(),
        store_candidate_npkg_path: candidate_blob_path.display().to_string(),
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_autonomous_rsi_receipt_blake3(&receipt);

    let receipt_path = store_dir
        .join("receipts")
        .join(format!("{spec_id_before_hex}.json"));
    let receipt_bytes =
        serde_json::to_vec_pretty(&receipt).map_err(|e| format!("E_RSI_JSON: {e}"))?;
    write_file_atomic_checked(&receipt_path, &receipt_bytes)?;

    Ok(receipt)
}

fn expect_err_code<T, E>(
    res: Result<T, E>,
    code_of: impl FnOnce(&E) -> &'static str,
    expected_code: &'static str,
    wrong_err_prefix: &str,
    ok_err_msg: &str,
) -> Result<(), String> {
    match res {
        Err(e) => {
            let actual = code_of(&e);
            if actual == expected_code {
                Ok(())
            } else {
                Err(format!(
                    "{wrong_err_prefix}: expected {expected_code}, got {actual}"
                ))
            }
        }
        Ok(_) => Err(ok_err_msg.to_string()),
    }
}

/// Admits a CAS-published `elf_pvh_gate` `.npkg` v3 package strictly through Stage 0's
/// `admit_stage1_tcb_kernel` into a fresh [`Stage1SelfHostedTcbRegistry`] (`StrictNpkgV3Only`,
/// ZERO Rust fallback), verifies fail-closed unadmitted rejection and `> 4096`-byte input
/// rejection, and dispatches every `elf_inputs` image on live x86-64 silicon via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_elf_pvh_gate`].
pub fn dispatch_cas_elf_pvh_gate_batch(
    store_dir: &Path,
    npkg_path: &Path,
    spec_id_hex: &str,
    elf_inputs: &[&[u8]],
) -> Result<Vec<Stage1ElfPvhSummary>, String> {
    let spec_id = decode_hex32_strict(spec_id_hex)
        .map_err(|e| format!("E_RSI_ELF_PVH_SPEC_ID: invalid spec_id hex: {e}"))?;
    let npkg_bytes =
        read_regular_file_bounded(npkg_path, NPKG_MAX_FILE_BYTES, "CAS elf_pvh_gate .npkg")?;
    let (lean_bin, leanexport_bin) = find_lean_and_export_bins()?;
    let lean_base = load_or_init_rsi_lean_base(store_dir, &lean_bin, &leanexport_bin)?;
    let symbol_name = Stage1TcbRole::ElfPvhGate.default_symbol_name();

    let mut stmts = BTreeMap::new();
    let mut bindings = BTreeMap::new();
    let mut expected_spec_ids = BTreeMap::new();
    let (auth, policy) = build_pinned_auth_and_policy(
        &npkg_bytes,
        symbol_name,
        spec_id,
        &lean_base,
        &mut stmts,
        &mut bindings,
        &mut expected_spec_ids,
    )?;

    let run_dir = store_dir.join("run");
    let mut port = NativeStaticElfStage1Port::new(262_144, run_dir);
    let mut registry = Stage1SelfHostedTcbRegistry::new();

    // 1. Fail-closed before Stage-0 admission (ZERO Rust fallback).
    expect_err_code(
        registry.dispatch_stage1_elf_pvh_gate(&port, b"\x7fELF"),
        |e| e.code,
        E_STAGE1_TCB_KERNEL_NOT_ADMITTED,
        "E_RSI_ELF_PVH_UNADMITTED_ERR",
        "E_RSI_ELF_PVH_UNADMITTED_BYPASS: dispatch succeeded before Stage-0 admission",
    )?;

    // 2. Admit & install strictly via Stage-0 `admit_stage1_tcb_kernel`.
    let handle = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::ElfPvhGate,
        symbol_name,
        &npkg_bytes,
        &auth,
        &policy,
    )
    .map_err(|e| format!("E_RSI_ELF_PVH_ADMIT: {e}"))?;
    registry
        .install_verified(handle)
        .map_err(|e| format!("E_RSI_ELF_PVH_INSTALL: {e}"))?;

    // 3. Fail-closed on oversized (> 4096 B) ELF input.
    let oversized = vec![0u8; 4097];
    match registry.dispatch_stage1_elf_pvh_gate(&port, &oversized) {
        Err(e) if e.code == E_STAGE1_TCB_INPUT_TOO_LARGE => {}
        Err(e) => {
            return Err(format!(
                "E_RSI_ELF_PVH_OVERSIZE_ERR: expected {E_STAGE1_TCB_INPUT_TOO_LARGE}, got {}",
                e.code
            ));
        }
        Ok(_) => {
            return Err(
                "E_RSI_ELF_PVH_OVERSIZE_BYPASS: dispatch accepted > 4096 B input".to_string(),
            );
        }
    }

    // 4. Dispatch every positive/negative ELF64 PVH vector on live x86-64 silicon.
    let mut out = Vec::with_capacity(elf_inputs.len());
    for (idx, bytes) in elf_inputs.iter().enumerate() {
        let summary = registry
            .dispatch_stage1_elf_pvh_gate(&port, bytes)
            .map_err(|e| format!("E_RSI_ELF_PVH_DISPATCH: input {idx}: {e}"))?;
        out.push(summary);
    }
    Ok(out)
}
