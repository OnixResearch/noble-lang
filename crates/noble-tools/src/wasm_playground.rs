#![forbid(unsafe_code)]
//! Zero-install WASM Playground verification & execution bridge (strictly outside TCB).
//!
//! Runs a deterministic, fail-closed 5-stage pipeline over `.nsrc` (structured Rust subset)
//! or `.nssa` (`StoreWorld` SSA) inputs:
//! 1. Lowers `.nsrc` -> canonical `.nssa` via `noble_lower::structured_frontend` (capturing
//!    exact `(line, col)` diagnostics on error) or parses `.nssa` directly.
//! 2. Optionally invokes the untrusted Z3 `QF_BV` contract oracle when available.
//! 3. Lowers `.nssa` -> `wasm32` bytecode via `noble_lower::wasm_emit` and validates
//!    structure/import/wrap guards via Verus-verified `noble_verify_core::wasm_t2`.
//! 4. Executes the compiled `wasm32` module deterministically inside Verus-verified
//!    `wasm_interp_core` and cross-checks return-value & full linear-memory parity (writable,
//!    read-only, and unmapped bytes) against
//!    `noble_lower::flat_eval::eval_store_world_ast_flat_regions`.
//! 5. Emits an O(1) `NobleByteArrayReflect.ByteArrayRef` `NLD1` digest-binding reflexivity witness
//!    (`Eq ByteArrayRef r r` — digest-binding ONLY, NOT semantic refinement) over the emitted
//!    `wasm32` bytes and replays it through `#![no_std]` `NoStdLeanKernel` (`< 500` CIC steps),
//!    honestly reporting `tier: "T2_PORTABLE_BYTECODE"`, `execution_admitted: false`, and
//!    `independent_kernel_verified: false`.

use std::collections::BTreeMap;
use std::env;
use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use noble_lower::flat_eval::{
    eval_store_world_ast_flat_regions, parse_store_world_ast, FlatMemRegion,
};
use noble_lower::nssa_call_ir::CalleeRegistry;
use noble_lower::store_world_emit::parse_store_world_ssa;
use noble_lower::structured_frontend::lower_structured_to_nssa;
use noble_lower::wasm_emit::{
    lower_store_world_source_to_wasm, validate_wasm_module_bytes, WasmEmitOptions,
    WasmImportPolicy, WASM_PAGE_SIZE_BYTES,
};
use noble_pcc_elf_core::blake3_core::Blake3CoreHasher;
use noble_pcc_elf_core::tcb_parsers::wasm_interp_core::{
    check_guarded_i32_wrap_i64_ops, decode_wasm_body_ops, exec_wasm_ops_bounded,
    find_exported_func_core, init_func_locals_from_body, WasmCoreOp, WasmCoreVal, WasmCoreValType,
    WasmCtrlFrame, WasmCtrlKind, WasmCtrlTarget, WasmImportAllowlistPolicy,
};
#[cfg(unix)]
use noble_store_core::fs_slot::o_nofollow_flag;
use noble_store_core::fs_slot::reject_symlink_in_path;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3_reflective, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaVerifyPolicy, KernelCheckLimits, ReflectiveCodeLayout,
    BYTEARRAY_REF_MAX_CIC_STEPS, BYTEARRAY_REF_MAX_CODE_BYTES,
};
use noble_verify_core::option_b_dag::{OptionBNoStdExprAst, OptionBNoStdLevelAst};
use noble_verify_core::ports::NoStdLeanKernel;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::wasm_t2::validate_wasm_binary_for_t2;
use serde::{Deserialize, Serialize};

use crate::z3_contract_oracle::{
    parse_contract_spec_block, run_z3_contract_oracle, Z3OracleConfig, Z3OracleVerdict,
};

/// Schema identifier for sealed WASM playground session responses.
pub const PLAYGROUND_RESPONSE_SCHEMA_V1: &str = "noble-wasm-playground-response/v1";

/// Honest verification tier reported by the WASM playground bridge.
pub const PLAYGROUND_TIER_T2: &str = "T2_PORTABLE_BYTECODE";

/// Mandatory honesty disclaimer pinned on every playground response.
pub const PLAYGROUND_HONESTY_NOTE: &str = concat!(
    "untrusted T2_PORTABLE_BYTECODE WASM playground bridge; ",
    "bytearray_ref_verified checks an O(1) ByteArrayRef BLAKE3 digest-binding reflexivity ",
    "witness only (NOT semantic refinement); ",
    "host browser/JIT sits outside Lean TCB and execution_admitted is always false"
);

/// Default bounded fuel for deterministic `wasm_interp_core` execution.
pub const PLAYGROUND_DEFAULT_FUEL: u64 = 1_000_000;

/// Maximum permitted fuel for playground execution (`10_000_000`).
pub const PLAYGROUND_MAX_FUEL: u64 = 10_000_000;

/// Maximum permitted linear-memory pages for playground execution (`16` pages = 1 MiB).
pub const PLAYGROUND_MAX_WASM_PAGES: u32 = 16;

/// Maximum `flat_eval` loop iterations permitted per playground run.
const PLAYGROUND_MAX_EVAL_ITERS: u64 = 1 << 18;

/// Maximum permitted size for `NOBLE_BYTEARRAY_REF_BASE_NDJSON` / `NOBLE_BASE_NDJSON` (64 MiB).
const MAX_BASE_NDJSON_BYTES: u64 = 64 * 1024 * 1024;

const NLD1_PAYLOAD_DOMAIN: &str = "noble-lean-delta-export/v1";
const PLAYGROUND_NS: &str = "NoblePlayground";
const PLAYGROUND_CODE_SPEC: &str = "codeSpec";
const PLAYGROUND_CODE_DEF: &str = "wasmCodeRef";
const PLAYGROUND_THM_NAME: &str = "wasm_bound";
const PLAYGROUND_CODE_DEF_QUAL: &str = "NoblePlayground.wasmCodeRef";
const PLAYGROUND_THM_QUAL: &str = "NoblePlayground.wasm_bound";

static BASE_EXPORT_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

pub const E_PLAYGROUND_BASE_ENV: &str = "E_PLAYGROUND_BASE_ENV";
pub const E_PLAYGROUND_NSSA_PARSE: &str = "E_PLAYGROUND_NSSA_PARSE";
pub const E_PLAYGROUND_WASM_EMIT: &str = "E_PLAYGROUND_WASM_EMIT";
pub const E_PLAYGROUND_WASM_VALIDATE: &str = "E_PLAYGROUND_WASM_VALIDATE";
pub const E_PLAYGROUND_WASM_INTERP: &str = "E_PLAYGROUND_WASM_INTERP";
pub const E_PLAYGROUND_MEMORY_OOB: &str = "E_PLAYGROUND_MEMORY_OOB";
pub const E_PLAYGROUND_MEMORY_OVERLAP: &str = "E_PLAYGROUND_MEMORY_OVERLAP";
pub const E_PLAYGROUND_FLAT_EVAL: &str = "E_PLAYGROUND_FLAT_EVAL";
pub const E_PLAYGROUND_BYTEARRAY_REF_ENCODE: &str = "E_PLAYGROUND_BYTEARRAY_REF_ENCODE";
pub const E_PLAYGROUND_BYTEARRAY_REF_REPLAY: &str = "E_PLAYGROUND_BYTEARRAY_REF_REPLAY";
pub const E_PLAYGROUND_BYTEARRAY_REF_BUDGET: &str = "E_PLAYGROUND_BYTEARRAY_REF_BUDGET";

/// Closed input source format accepted by the WASM playground engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PlaygroundSourceFormat {
    Nsrc,
    Nssa,
}

/// Closed pipeline stage reported on structured playground errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PlaygroundStage {
    ParseNsrc,
    ParseNssa,
    Z3Oracle,
    WasmEmit,
    WasmValidate,
    WasmInterp,
    FlatEval,
    ByteArrayRefProof,
    ByteArrayRefReplay,
}

/// Structured fail-closed error returned by the WASM playground bridge.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PlaygroundError {
    pub code: &'static str,
    pub message: String,
    pub line: Option<usize>,
    pub col: Option<usize>,
    pub stage: PlaygroundStage,
}

impl PlaygroundError {
    pub fn new(
        code: &'static str,
        message: impl Into<String>,
        line: Option<usize>,
        col: Option<usize>,
        stage: PlaygroundStage,
    ) -> Self {
        Self {
            code,
            message: message.into(),
            line,
            col,
            stage,
        }
    }
}

impl fmt::Display for PlaygroundError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.line, self.col) {
            (Some(l), Some(c)) => {
                write!(
                    f,
                    "[{}] (line {}, col {}): {}",
                    self.code, l, c, self.message
                )
            }
            _ => write!(f, "[{}]: {}", self.code, self.message),
        }
    }
}

impl std::error::Error for PlaygroundError {}

/// One linear-memory initialization region shared between `wasm_interp_core` and `flat_eval`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlaygroundMemoryRegion {
    pub base_offset: u64,
    pub bytes: Vec<u8>,
    pub writable: bool,
}

impl PlaygroundMemoryRegion {
    pub fn read_only(base_offset: u64, bytes: Vec<u8>) -> Self {
        Self {
            base_offset,
            bytes,
            writable: false,
        }
    }

    pub fn writable(base_offset: u64, bytes: Vec<u8>) -> Self {
        Self {
            base_offset,
            bytes,
            writable: true,
        }
    }
}

/// Input request to [`run_playground_session`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlaygroundRequest {
    pub source: String,
    pub format: PlaygroundSourceFormat,
    pub args: Vec<u64>,
    #[serde(default)]
    pub memory_regions: Vec<PlaygroundMemoryRegion>,
    #[serde(default)]
    pub run_z3_check: bool,
    #[serde(default = "default_playground_fuel")]
    pub max_fuel: u64,
    #[serde(default = "default_playground_pages")]
    pub wasm_pages: u32,
}

const fn default_playground_fuel() -> u64 {
    PLAYGROUND_DEFAULT_FUEL
}

const fn default_playground_pages() -> u32 {
    1
}

impl PlaygroundRequest {
    pub fn from_nsrc(source: impl Into<String>, args: Vec<u64>) -> Self {
        Self {
            source: source.into(),
            format: PlaygroundSourceFormat::Nsrc,
            args,
            memory_regions: Vec::new(),
            run_z3_check: false,
            max_fuel: PLAYGROUND_DEFAULT_FUEL,
            wasm_pages: 1,
        }
    }

    pub fn from_nssa(source: impl Into<String>, args: Vec<u64>) -> Self {
        Self {
            source: source.into(),
            format: PlaygroundSourceFormat::Nssa,
            args,
            memory_regions: Vec::new(),
            run_z3_check: false,
            max_fuel: PLAYGROUND_DEFAULT_FUEL,
            wasm_pages: 1,
        }
    }

    pub fn with_memory_regions(mut self, regions: Vec<PlaygroundMemoryRegion>) -> Self {
        self.memory_regions = regions;
        self
    }

    pub const fn with_z3_check(mut self, enabled: bool) -> Self {
        self.run_z3_check = enabled;
        self
    }

    pub const fn with_max_fuel(mut self, max_fuel: u64) -> Self {
        self.max_fuel = max_fuel;
        self
    }

    pub const fn with_wasm_pages(mut self, wasm_pages: u32) -> Self {
        self.wasm_pages = wasm_pages;
        self
    }
}

/// Closed status enum for optional untrusted Z3 `QF_BV` contract checking.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum PlaygroundZ3Status {
    Skipped,
    Counterexample {
        bindings: BTreeMap<String, u64>,
        failing_clause: String,
    },
    UnsatHintOnly {
        checked_clauses: usize,
    },
    Unknown {
        reason: String,
    },
    SolverUnavailable {
        searched: &'static str,
    },
    NotAnnotated {
        detail: String,
    },
}

/// Sealed, non-forgeable WASM playground session response (`ZERO` `pub` fields, `ZERO`
/// `Deserialize`, `ZERO` `Default`).
///
/// Constructible ONLY via [`run_playground_session`] or [`run_playground_session_with_base`].
/// Always pins `tier == "T2_PORTABLE_BYTECODE"`, `execution_admitted == false`, and
/// `independent_kernel_verified == false`.
///
/// External callers cannot forge fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_tools::wasm_playground::{
///     PlaygroundResponse, PlaygroundSourceFormat, PlaygroundZ3Status,
/// };
///
/// fn forge() -> PlaygroundResponse {
///     PlaygroundResponse {
///         schema: "noble-wasm-playground-response/v1",
///         fn_name: String::from("fake"),
///         source_format: PlaygroundSourceFormat::Nsrc,
///         lowered_nssa: String::new(),
///         ssa_blake3: String::new(),
///         merkle_blake3: None,
///         declared_effects: Vec::new(),
///         packed_struct_count: 0,
///         loop_invariant_count: 0,
///         z3_status: PlaygroundZ3Status::Skipped,
///         wasm_bytes: Vec::new(),
///         wasm_bytes_len: 0,
///         wasm_blake3: String::new(),
///         wasm_steps_executed: 0,
///         return_value: 0,
///         flat_eval_return_value: 0,
///         parity_ok: true,
///         cic_steps: 10,
///         nld1_bytes: Vec::new(),
///         nld1_blake3: String::new(),
///         meaning_closure_blake3: String::new(),
///         base_closure_blake3: String::new(),
///         bytearray_ref_verified: true,
///         tier: "T2_PORTABLE_BYTECODE",
///         execution_admitted: false,
///         independent_kernel_verified: false,
///         honesty_note: "",
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PlaygroundResponse {
    schema: &'static str,
    fn_name: String,
    source_format: PlaygroundSourceFormat,
    lowered_nssa: String,
    ssa_blake3: String,
    merkle_blake3: Option<String>,
    declared_effects: Vec<String>,
    packed_struct_count: usize,
    loop_invariant_count: usize,
    z3_status: PlaygroundZ3Status,
    #[serde(skip_serializing)]
    wasm_bytes: Vec<u8>,
    wasm_bytes_len: usize,
    wasm_blake3: String,
    wasm_steps_executed: u64,
    return_value: u64,
    flat_eval_return_value: u64,
    parity_ok: bool,
    cic_steps: u64,
    #[serde(skip_serializing)]
    nld1_bytes: Vec<u8>,
    nld1_blake3: String,
    meaning_closure_blake3: String,
    base_closure_blake3: String,
    bytearray_ref_verified: bool,
    tier: &'static str,
    execution_admitted: bool,
    independent_kernel_verified: bool,
    honesty_note: &'static str,
}

impl PlaygroundResponse {
    #[must_use]
    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    #[must_use]
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    #[must_use]
    pub const fn source_format(&self) -> PlaygroundSourceFormat {
        self.source_format
    }

    #[must_use]
    pub fn lowered_nssa(&self) -> &str {
        &self.lowered_nssa
    }

    #[must_use]
    pub fn ssa_blake3(&self) -> &str {
        &self.ssa_blake3
    }

    #[must_use]
    pub fn merkle_blake3(&self) -> Option<&str> {
        self.merkle_blake3.as_deref()
    }

    #[must_use]
    pub fn declared_effects(&self) -> &[String] {
        &self.declared_effects
    }

    #[must_use]
    pub const fn packed_struct_count(&self) -> usize {
        self.packed_struct_count
    }

    #[must_use]
    pub const fn loop_invariant_count(&self) -> usize {
        self.loop_invariant_count
    }

    #[must_use]
    pub fn z3_status(&self) -> &PlaygroundZ3Status {
        &self.z3_status
    }

    #[must_use]
    pub fn wasm_bytes(&self) -> &[u8] {
        &self.wasm_bytes
    }

    #[must_use]
    pub const fn wasm_bytes_len(&self) -> usize {
        self.wasm_bytes_len
    }

    #[must_use]
    pub fn wasm_blake3(&self) -> &str {
        &self.wasm_blake3
    }

    #[must_use]
    pub const fn wasm_steps_executed(&self) -> u64 {
        self.wasm_steps_executed
    }

    #[must_use]
    pub const fn return_value(&self) -> u64 {
        self.return_value
    }

    #[must_use]
    pub const fn flat_eval_return_value(&self) -> u64 {
        self.flat_eval_return_value
    }

    #[must_use]
    pub const fn parity_ok(&self) -> bool {
        self.parity_ok
    }

    #[must_use]
    pub const fn cic_steps(&self) -> u64 {
        self.cic_steps
    }

    #[must_use]
    pub fn nld1_bytes(&self) -> &[u8] {
        &self.nld1_bytes
    }

    #[must_use]
    pub fn nld1_blake3(&self) -> &str {
        &self.nld1_blake3
    }

    #[must_use]
    pub fn meaning_closure_blake3(&self) -> &str {
        &self.meaning_closure_blake3
    }

    #[must_use]
    pub fn base_closure_blake3(&self) -> &str {
        &self.base_closure_blake3
    }

    /// `true` iff the O(1) `NobleByteArrayReflect.ByteArrayRef` digest-binding reflexivity check
    /// (`Eq ByteArrayRef r r`) replayed against the emitted WASM bytes in `< 500` CIC steps.
    /// This is a digest-binding check ONLY — NOT a semantic refinement proof.
    #[must_use]
    pub const fn bytearray_ref_verified(&self) -> bool {
        self.bytearray_ref_verified
    }

    #[must_use]
    pub const fn tier(&self) -> &'static str {
        self.tier
    }

    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    #[must_use]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    #[must_use]
    pub const fn honesty_note(&self) -> &'static str {
        self.honesty_note
    }
}

// ============================================================================
// Shared Real Lean 4.35 ByteArrayRef + UInt8 Base Checkpoint & Binary NLD1 Encoder
// ============================================================================

/// Cached real Lean 4.35 base environment exporting `NobleByteArrayReflect.ByteArrayRef`,
/// `String` (pinned `PINNED_LEAN435_STRING_DIGEST`), `Nat` (`PINNED_LEAN435_NAT_DIGEST`),
/// `Eq`, `List`, `UInt8`, `OfNat`, and `UInt8.instOfNat`.
pub struct CachedByteArrayRefBaseEnv {
    pub base_ndjson: String,
    pub checkpoint: BaseEnvCheckpoint,
    pub limits: KernelCheckLimits,
}

pub fn bytearray_ref_kernel_limits() -> KernelCheckLimits {
    KernelCheckLimits {
        max_steps: 50_000_000,
        max_depth: 4096,
        max_expr_nodes: 4_000_000,
        max_decls: 100_000,
    }
}

fn find_lean_bin_dir() -> Option<PathBuf> {
    if let Some(dir) = env::var_os("NOBLE_LEAN_BIN_DIR").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(dir);
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return Some(p);
        }
    }
    if let Some(dir) = env::var_os("NOBLE_TOOLCHAIN_DIR").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(dir).join("bin");
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return Some(p);
        }
    }
    env::var_os("PATH").and_then(|paths| {
        env::split_paths(&paths)
            .find(|dir| dir.join("lean").is_file() && dir.join("leanexport").is_file())
    })
}

fn locate_proofs_dir() -> Result<PathBuf, String> {
    if let Some(root) = env::var_os("NOBLE_REPO_ROOT").filter(|v| !v.is_empty()) {
        let cand = PathBuf::from(root).join("verification/gpu-lower/proofs");
        if cand.join("NobleByteArrayReflectSem.lean").is_file() {
            return Ok(cand);
        }
    }
    let manifest_cand =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");
    if manifest_cand
        .join("NobleByteArrayReflectSem.lean")
        .is_file()
    {
        return Ok(manifest_cand);
    }
    if let Ok(mut cur) = env::current_dir() {
        for _ in 0..8 {
            let cand = cur.join("verification/gpu-lower/proofs");
            if cand.join("NobleByteArrayReflectSem.lean").is_file() {
                return Ok(cand);
            }
            if !cur.pop() {
                break;
            }
        }
    }
    Err(
        "could not locate verification/gpu-lower/proofs/NobleByteArrayReflectSem.lean \
         (set NOBLE_REPO_ROOT or NOBLE_BYTEARRAY_REF_BASE_NDJSON)"
            .to_string(),
    )
}

struct PrivateTempDirGuard(PathBuf);

impl PrivateTempDirGuard {
    fn create(prefix: &str) -> Result<Self, String> {
        let pid = std::process::id();
        let base = env::temp_dir();
        for _ in 0..32u32 {
            let seq = BASE_EXPORT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("{prefix}-{pid}-{seq}"));
            let mut b = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                b.mode(0o700);
            }
            match b.create(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("failed creating temp dir {}: {e}", dir.display())),
            }
        }
        Err("exhausted unique temp dir attempts".to_string())
    }
}

impl Drop for PrivateTempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn read_regular_utf8_file_bounded(
    path: &Path,
    max_bytes: u64,
    label: &str,
) -> Result<String, String> {
    reject_symlink_in_path(path, false)
        .map_err(|e| format!("{label} `{}` symlink rejected: {e}", path.display()))?;
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(o_nofollow_flag());
    }
    let file = opts
        .open(path)
        .map_err(|e| format!("failed opening {label} `{}`: {e}", path.display()))?;
    let meta = file
        .metadata()
        .map_err(|e| format!("failed fstat {label} `{}`: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!(
            "{label} `{}` is not a regular file",
            path.display()
        ));
    }
    if meta.len() > max_bytes {
        return Err(format!(
            "{label} `{}` exceeds max allowed size ({} > {max_bytes})",
            path.display(),
            meta.len()
        ));
    }
    let mut raw = Vec::with_capacity(usize::try_from(meta.len()).unwrap_or(0));
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut raw)
        .map_err(|e| format!("failed reading {label} `{}`: {e}", path.display()))?;
    if (raw.len() as u64) > max_bytes {
        return Err(format!(
            "{label} `{}` grew past max allowed size ({max_bytes})",
            path.display()
        ));
    }
    String::from_utf8(raw)
        .map_err(|e| format!("{label} `{}` is not valid UTF-8: {e}", path.display()))
}

/// Resolve or export a genuine Lean 4.35 `BaseEnvCheckpoint` NDJSON containing
/// `NobleByteArrayReflect.ByteArrayRef`, `String` (`PINNED_LEAN435_STRING_DIGEST`),
/// `Nat` (`PINNED_LEAN435_NAT_DIGEST`), `Eq`, `List`, `UInt8`, `OfNat`, and `UInt8.instOfNat`.
///
/// Discovery order (zero hardcoded host-local or store paths):
/// 1. `NOBLE_BYTEARRAY_REF_BASE_NDJSON`
/// 2. `NOBLE_BASE_NDJSON`
/// 3. Live `lean` + `leanexport` found via `NOBLE_LEAN_BIN_DIR` / `NOBLE_TOOLCHAIN_DIR` / `PATH`
pub fn export_or_load_bytearray_ref_base_ndjson() -> Result<String, String> {
    for var in ["NOBLE_BYTEARRAY_REF_BASE_NDJSON", "NOBLE_BASE_NDJSON"] {
        if let Some(p) = env::var_os(var).filter(|v| !v.is_empty()) {
            let path = PathBuf::from(p);
            return read_regular_utf8_file_bounded(&path, MAX_BASE_NDJSON_BYTES, var);
        }
    }
    let lean_bin = find_lean_bin_dir().ok_or_else(|| {
        "Lean 4.35 `lean` and `leanexport` not found on NOBLE_LEAN_BIN_DIR, NOBLE_TOOLCHAIN_DIR, \
         or PATH (or set NOBLE_BYTEARRAY_REF_BASE_NDJSON)"
            .to_string()
    })?;
    let proofs_dir = locate_proofs_dir()?;
    let src_path = proofs_dir.join("NobleByteArrayReflectSem.lean");
    let tmp = PrivateTempDirGuard::create("noble-bref-base")?;
    let olean_path = tmp.0.join("NobleByteArrayReflectSem.olean");

    let cur_path = env::var("PATH").unwrap_or_default();
    let path_env = format!("{}:{cur_path}", lean_bin.display());
    let c_out = Command::new(lean_bin.join("lean"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &tmp.0)
        .arg("-R")
        .arg(&proofs_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&src_path)
        .output()
        .map_err(|e| format!("failed running lean 4.35: {e}"))?;
    if !c_out.status.success() {
        return Err(format!(
            "lean 4.35 compile of NobleByteArrayReflectSem.lean failed:\n{}\n{}",
            String::from_utf8_lossy(&c_out.stdout),
            String::from_utf8_lossy(&c_out.stderr)
        ));
    }
    let e_out = Command::new(lean_bin.join("leanexport"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &tmp.0)
        .arg("NobleByteArrayReflectSem")
        .arg("--")
        .arg("NobleByteArrayReflect.byteArrayRefWireAnchor")
        .arg("NobleByteArrayReflect.byteArrayRefWireAnchor_eq")
        .arg("UInt8.instOfNat")
        .output()
        .map_err(|e| format!("failed running leanexport 4.35: {e}"))?;
    if !e_out.status.success() {
        return Err(format!(
            "leanexport 4.35 failed:\n{}",
            String::from_utf8_lossy(&e_out.stderr)
        ));
    }
    String::from_utf8(e_out.stdout)
        .map_err(|e| format!("leanexport 4.35 output was not valid UTF-8: {e}"))
}

/// Process-wide cached real Lean 4.35 `ByteArrayRef` + `UInt8` base checkpoint.
pub fn cached_bytearray_ref_base_env() -> Result<&'static CachedByteArrayRefBaseEnv, String> {
    static CACHE: OnceLock<Result<CachedByteArrayRefBaseEnv, String>> = OnceLock::new();
    match CACHE.get_or_init(|| {
        let base_ndjson = export_or_load_bytearray_ref_base_ndjson()?;
        let limits = bytearray_ref_kernel_limits();
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .map_err(|e| format!("checkpoint_base_env failed: {}: {}", e.code, e.message))?;
        Ok(CachedByteArrayRefBaseEnv {
            base_ndjson,
            checkpoint,
            limits,
        })
    }) {
        Ok(env) => Ok(env),
        Err(msg) => Err(msg.clone()),
    }
}

pub(crate) fn push_nld1_var_u32(out: &mut Vec<u8>, mut v: u32) {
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
}

pub(crate) fn push_nld1_str(out: &mut Vec<u8>, s: &str) {
    push_nld1_var_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

pub(crate) fn finalize_nld1_wire(
    cp: &BaseEnvCheckpoint,
    decl_count: u32,
    str_count: u32,
    name_count: u32,
    level_count: u32,
    expr_count: u32,
    body: &[u8],
) -> Result<Vec<u8>, String> {
    let base_decls = u32::try_from(cp.base_decl_count())
        .map_err(|_| "base_decl_count exceeds u32".to_string())?;
    let mut wire = Vec::with_capacity(96usize.saturating_add(body.len()));
    wire.extend_from_slice(b"NLD1");
    wire.extend_from_slice(&1u16.to_le_bytes());
    wire.extend_from_slice(&0u16.to_le_bytes());
    wire.extend_from_slice(&cp.closure_blake3());
    wire.extend_from_slice(&base_decls.to_le_bytes());
    wire.extend_from_slice(&decl_count.to_le_bytes());
    wire.extend_from_slice(&str_count.to_le_bytes());
    wire.extend_from_slice(&name_count.to_le_bytes());
    wire.extend_from_slice(&level_count.to_le_bytes());
    wire.extend_from_slice(&expr_count.to_le_bytes());
    let mut h = Blake3CoreHasher::new();
    h.update(NLD1_PAYLOAD_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update(&wire);
    h.update(body);
    let payload_digest = h.finalize();
    wire.extend_from_slice(&payload_digest);
    wire.extend_from_slice(body);
    Ok(wire)
}

/// Build the expected statement AST: `<ns>.<spec_name> <ns>.<code_def>`.
#[must_use]
pub fn build_app_const_stmt_ast(ns: &str, spec_name: &str, code_def: &str) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::Const(format!("{ns}.{spec_name}"))),
        Box::new(OptionBNoStdExprAst::Const(format!("{ns}.{code_def}"))),
    )
}

/// Encode a canonical O(1) `NobleByteArrayReflect.ByteArrayRef` `NLD1` binary delta declaring:
/// - `Def <ns>.<spec_name> (r : ByteArrayRef) : Prop := Eq ByteArrayRef r r`
/// - `Def <ns>.<code_def> : ByteArrayRef := ByteArrayRef.mk <len> "<hex>"`
/// - `Thm <ns>.<thm_name> : <ns>.<spec_name> <ns>.<code_def> := Eq.refl ByteArrayRef <ns>.<code_def>`
pub fn encode_bytearray_ref_nld1(
    cp: &BaseEnvCheckpoint,
    ns: &str,
    spec_name: &str,
    code_def: &str,
    thm_name: &str,
    bytes: &[u8],
) -> Result<Vec<u8>, String> {
    if (bytes.len() as u64) > BYTEARRAY_REF_MAX_CODE_BYTES {
        return Err(format!(
            "code length {} exceeds BYTEARRAY_REF_MAX_CODE_BYTES ({BYTEARRAY_REF_MAX_CODE_BYTES})",
            bytes.len()
        ));
    }
    let len_str = bytes.len().to_string();
    let hex_str = encode_hex(blake3::hash(bytes).as_bytes());
    encode_bytearray_ref_nld1_literals(cp, ns, spec_name, code_def, thm_name, &len_str, &hex_str)
}

pub(crate) fn encode_bytearray_ref_nld1_literals(
    cp: &BaseEnvCheckpoint,
    ns: &str,
    spec_name: &str,
    code_def: &str,
    thm_name: &str,
    len_str: &str,
    hex_str: &str,
) -> Result<Vec<u8>, String> {
    let mut body: Vec<u8> = Vec::with_capacity(384);
    let strs = [
        "Eq",                    // 0
        "refl",                  // 1
        "NobleByteArrayReflect", // 2
        "ByteArrayRef",          // 3
        "mk",                    // 4
        ns,                      // 5
        spec_name,               // 6
        code_def,                // 7
        thm_name,                // 8
        "r",                     // 9
        len_str,                 // 10
        hex_str,                 // 11
    ];
    for s in strs {
        push_nld1_str(&mut body, s);
    }

    let name_entries: [(u32, u32); 10] = [
        (0, 0), // 1: Eq
        (1, 1), // 2: Eq.refl
        (0, 2), // 3: NobleByteArrayReflect
        (3, 3), // 4: NobleByteArrayReflect.ByteArrayRef
        (4, 4), // 5: NobleByteArrayReflect.ByteArrayRef.mk
        (0, 5), // 6: <ns>
        (6, 6), // 7: <ns>.<spec_name>
        (6, 7), // 8: <ns>.<code_def>
        (6, 8), // 9: <ns>.<thm_name>
        (0, 9), // 10: r
    ];
    for (pre, s_idx) in name_entries {
        body.push(1u8);
        push_nld1_var_u32(&mut body, pre);
        push_nld1_var_u32(&mut body, s_idx);
    }

    // Levels: 1 = Succ(0)
    body.push(1u8);
    push_nld1_var_u32(&mut body, 0);

    // Exprs 0..=19 (20 exprs)
    // 0: Prop (Sort 0)
    body.push(1);
    push_nld1_var_u32(&mut body, 0);
    // 1: BVar 0
    body.push(0);
    push_nld1_var_u32(&mut body, 0);
    // 2: Const ByteArrayRef []
    body.push(2);
    push_nld1_var_u32(&mut body, 4);
    push_nld1_var_u32(&mut body, 0);
    // 3: Const ByteArrayRef.mk []
    body.push(2);
    push_nld1_var_u32(&mut body, 5);
    push_nld1_var_u32(&mut body, 0);
    // 4: Const Eq [1]
    body.push(2);
    push_nld1_var_u32(&mut body, 1);
    push_nld1_var_u32(&mut body, 1);
    push_nld1_var_u32(&mut body, 1);
    // 5: Const Eq.refl [1]
    body.push(2);
    push_nld1_var_u32(&mut body, 2);
    push_nld1_var_u32(&mut body, 1);
    push_nld1_var_u32(&mut body, 1);
    // 6: ForallE r : ByteArrayRef, Prop
    body.push(5);
    push_nld1_var_u32(&mut body, 10);
    body.push(0);
    push_nld1_var_u32(&mut body, 2);
    push_nld1_var_u32(&mut body, 0);
    // 7: App (Eq [1]) ByteArrayRef
    body.push(3);
    push_nld1_var_u32(&mut body, 4);
    push_nld1_var_u32(&mut body, 2);
    // 8: App 7 (BVar 0)
    body.push(3);
    push_nld1_var_u32(&mut body, 7);
    push_nld1_var_u32(&mut body, 1);
    // 9: App 8 (BVar 0)  = Eq ByteArrayRef r r
    body.push(3);
    push_nld1_var_u32(&mut body, 8);
    push_nld1_var_u32(&mut body, 1);
    // 10: Lam r : ByteArrayRef, Eq ByteArrayRef r r
    body.push(4);
    push_nld1_var_u32(&mut body, 10);
    body.push(0);
    push_nld1_var_u32(&mut body, 2);
    push_nld1_var_u32(&mut body, 9);
    // 11: NatLit(len_str)
    body.push(7);
    push_nld1_var_u32(&mut body, 10);
    // 12: StrLit(hex_str)
    body.push(8);
    push_nld1_var_u32(&mut body, 11);
    // 13: App ByteArrayRef.mk len
    body.push(3);
    push_nld1_var_u32(&mut body, 3);
    push_nld1_var_u32(&mut body, 11);
    // 14: App 13 hex
    body.push(3);
    push_nld1_var_u32(&mut body, 13);
    push_nld1_var_u32(&mut body, 12);
    // 15: Const <ns>.<spec_name> []
    body.push(2);
    push_nld1_var_u32(&mut body, 7);
    push_nld1_var_u32(&mut body, 0);
    // 16: Const <ns>.<code_def> []
    body.push(2);
    push_nld1_var_u32(&mut body, 8);
    push_nld1_var_u32(&mut body, 0);
    // 17: App <ns>.<spec_name> <ns>.<code_def>
    body.push(3);
    push_nld1_var_u32(&mut body, 15);
    push_nld1_var_u32(&mut body, 16);
    // 18: App (Eq.refl [1]) ByteArrayRef
    body.push(3);
    push_nld1_var_u32(&mut body, 5);
    push_nld1_var_u32(&mut body, 2);
    // 19: App 18 <ns>.<code_def>
    body.push(3);
    push_nld1_var_u32(&mut body, 18);
    push_nld1_var_u32(&mut body, 16);

    // Decl 0: Def <ns>.<spec_name>
    body.push(1);
    push_nld1_var_u32(&mut body, 7);
    push_nld1_var_u32(&mut body, 0);
    push_nld1_var_u32(&mut body, 6);
    push_nld1_var_u32(&mut body, 10);
    body.push(1);

    // Decl 1: Def <ns>.<code_def>
    body.push(1);
    push_nld1_var_u32(&mut body, 8);
    push_nld1_var_u32(&mut body, 0);
    push_nld1_var_u32(&mut body, 2);
    push_nld1_var_u32(&mut body, 14);
    body.push(1);

    // Decl 2: Thm <ns>.<thm_name>
    body.push(2);
    push_nld1_var_u32(&mut body, 9);
    push_nld1_var_u32(&mut body, 0);
    push_nld1_var_u32(&mut body, 17);
    push_nld1_var_u32(&mut body, 19);

    finalize_nld1_wire(
        cp,
        3,
        strs.len() as u32,
        name_entries.len() as u32,
        1,
        20,
        &body,
    )
}

/// Replay a `ByteArrayRef` `NLD1` proof over `wasm_bytes` through `#![no_std]` `NoStdLeanKernel`
/// (public fail-closed verifier useful for 1-bit tamper negative controls).
pub fn replay_playground_wasm_bytearray_ref(
    cp: &BaseEnvCheckpoint,
    nld1_bytes: &[u8],
    wasm_bytes: &[u8],
    meaning_closure_blake3: [u8; 32],
) -> Result<u64, PlaygroundError> {
    let mut pol = DeltaVerifyPolicy::for_target_root(PLAYGROUND_THM_QUAL);
    pol.expected_statement = Some(build_app_const_stmt_ast(
        PLAYGROUND_NS,
        PLAYGROUND_CODE_SPEC,
        PLAYGROUND_CODE_DEF,
    ));
    pol.limits = bytearray_ref_kernel_limits();

    let kernel = NoStdLeanKernel::new();
    let rep = kernel
        .verify_binary_delta_export_with_bytearray_ref(
            cp,
            nld1_bytes,
            &pol,
            PLAYGROUND_CODE_DEF_QUAL.to_string(),
            meaning_closure_blake3,
            wasm_bytes,
        )
        .map_err(|e| {
            PlaygroundError::new(
                E_PLAYGROUND_BYTEARRAY_REF_REPLAY,
                format!(
                    "NoStdLeanKernel ByteArrayRef replay failed: {}: {}",
                    e.code, e.message
                ),
                None,
                None,
                PlaygroundStage::ByteArrayRefReplay,
            )
        })?;
    if rep.steps_used() >= BYTEARRAY_REF_MAX_CIC_STEPS {
        return Err(PlaygroundError::new(
            E_PLAYGROUND_BYTEARRAY_REF_BUDGET,
            format!(
                "ByteArrayRef replay used {} CIC steps (limit < {BYTEARRAY_REF_MAX_CIC_STEPS})",
                rep.steps_used()
            ),
            None,
            None,
            PlaygroundStage::ByteArrayRefReplay,
        ));
    }
    Ok(rep.steps_used())
}

// ============================================================================
// Playground Pipeline Execution Engine
// ============================================================================

struct LoweredPlaygroundSource {
    fn_name: String,
    nssa_source: String,
    ssa_blake3: String,
    merkle_blake3: Option<String>,
    declared_effects: Vec<String>,
    packed_struct_count: usize,
    loop_invariant_count: usize,
}

fn lower_or_parse_playground_source(
    req: &PlaygroundRequest,
) -> Result<LoweredPlaygroundSource, PlaygroundError> {
    match req.format {
        PlaygroundSourceFormat::Nsrc => {
            let lowered = lower_structured_to_nssa(&req.source).map_err(|e| {
                PlaygroundError::new(
                    e.code(),
                    e.message().to_string(),
                    Some(e.line()),
                    Some(e.col()),
                    PlaygroundStage::ParseNsrc,
                )
            })?;
            Ok(LoweredPlaygroundSource {
                fn_name: lowered.fn_name().to_string(),
                nssa_source: lowered.nssa_source().to_string(),
                ssa_blake3: lowered.ssa_blake3().as_str().to_string(),
                merkle_blake3: Some(lowered.merkle_blake3().as_str().to_string()),
                declared_effects: lowered.declared_effects().to_vec(),
                packed_struct_count: lowered.packed_structs().len(),
                loop_invariant_count: lowered.loop_invariants().len(),
            })
        }
        PlaygroundSourceFormat::Nssa => {
            let clean_source = if req.source.contains("@requires")
                || req.source.contains("@ensures")
                || req.source.contains("@invariant")
            {
                match parse_contract_spec_block(&req.source) {
                    Ok(spec) => spec.clean_nssa_source,
                    Err(_) => req.source.clone(),
                }
            } else {
                req.source.clone()
            };
            let reg = CalleeRegistry::with_builtin_proved_kernels();
            let parsed = parse_store_world_ssa(&clean_source, &reg).map_err(|e| {
                PlaygroundError::new(
                    E_PLAYGROUND_NSSA_PARSE,
                    format!("failed parsing .nssa source: {e}"),
                    None,
                    None,
                    PlaygroundStage::ParseNssa,
                )
            })?;
            Ok(LoweredPlaygroundSource {
                fn_name: parsed.fn_name().to_string(),
                nssa_source: clean_source,
                ssa_blake3: parsed.ssa_blake3().to_string(),
                merkle_blake3: None,
                declared_effects: Vec::new(),
                packed_struct_count: 0,
                loop_invariant_count: 0,
            })
        }
    }
}

fn run_optional_z3_check(req: &PlaygroundRequest, nssa_source: &str) -> PlaygroundZ3Status {
    if !req.run_z3_check {
        return PlaygroundZ3Status::Skipped;
    }
    let candidate = match req.format {
        PlaygroundSourceFormat::Nssa => req.source.as_str(),
        PlaygroundSourceFormat::Nsrc => nssa_source,
    };
    let has_contract_clause = candidate.contains("@ensures") || candidate.contains("@requires");
    if !has_contract_clause {
        return PlaygroundZ3Status::NotAnnotated {
            detail: "source contains no @requires/@ensures QF_BV clauses".to_string(),
        };
    }
    let spec = match parse_contract_spec_block(candidate) {
        Ok(s) => s,
        Err(e) => {
            return PlaygroundZ3Status::NotAnnotated {
                detail: format!("{}: {}", e.code, e.message),
            };
        }
    };
    let cfg = Z3OracleConfig::new().with_timeout_secs(3);
    match run_z3_contract_oracle(&spec, &cfg) {
        Ok(report) => match report.verdict() {
            Z3OracleVerdict::Counterexample {
                bindings,
                failing_clause,
            } => PlaygroundZ3Status::Counterexample {
                bindings: bindings.clone(),
                failing_clause: failing_clause.clone(),
            },
            Z3OracleVerdict::UnsatHintOnly {
                checked_clauses,
                lean_hint_skeleton: _,
            } => PlaygroundZ3Status::UnsatHintOnly {
                checked_clauses: *checked_clauses,
            },
            Z3OracleVerdict::Unknown { reason } => PlaygroundZ3Status::Unknown {
                reason: reason.clone(),
            },
            Z3OracleVerdict::SolverUnavailable { searched } => {
                PlaygroundZ3Status::SolverUnavailable { searched }
            }
        },
        Err(e) => PlaygroundZ3Status::NotAnnotated {
            detail: format!("{}: {}", e.code, e.message),
        },
    }
}

fn execute_wasm_in_verus_interp(
    wasm_bytes: &[u8],
    fn_name: &str,
    args: &[u64],
    regions: &[PlaygroundMemoryRegion],
    pages: u32,
    fuel: u64,
) -> Result<(u64, u64, Vec<u8>, Vec<u8>), PlaygroundError> {
    let mem_len =
        usize::try_from(u64::from(pages).saturating_mul(WASM_PAGE_SIZE_BYTES)).map_err(|_| {
            PlaygroundError::new(
                E_PLAYGROUND_MEMORY_OOB,
                "wasm linear memory size overflows usize",
                None,
                None,
                PlaygroundStage::WasmInterp,
            )
        })?;
    let mut spans: Vec<(usize, usize)> = Vec::with_capacity(regions.len());
    let mut mem = vec![0u8; mem_len];
    for reg in regions {
        let off = usize::try_from(reg.base_offset).map_err(|_| {
            PlaygroundError::new(
                E_PLAYGROUND_MEMORY_OOB,
                format!("region base_offset {} exceeds usize", reg.base_offset),
                None,
                None,
                PlaygroundStage::WasmInterp,
            )
        })?;
        let end = off.checked_add(reg.bytes.len()).ok_or_else(|| {
            PlaygroundError::new(
                E_PLAYGROUND_MEMORY_OOB,
                "region end offset overflow",
                None,
                None,
                PlaygroundStage::WasmInterp,
            )
        })?;
        if end > mem.len() {
            return Err(PlaygroundError::new(
                E_PLAYGROUND_MEMORY_OOB,
                format!(
                    "region [0x{off:x}..0x{end:x}) exceeds {pages}-page wasm memory ({} bytes)",
                    mem.len()
                ),
                None,
                None,
                PlaygroundStage::WasmInterp,
            ));
        }
        spans.push((off, end));
    }
    let mut sorted_spans = spans.clone();
    sorted_spans.sort_unstable();
    for pair in sorted_spans.windows(2) {
        let (a_start, a_end) = pair[0];
        let (b_start, b_end) = pair[1];
        if a_end > b_start {
            return Err(PlaygroundError::new(
                E_PLAYGROUND_MEMORY_OVERLAP,
                format!(
                    "overlapping memory_regions [0x{a_start:x}..0x{a_end:x}) and \
                     [0x{b_start:x}..0x{b_end:x}) are forbidden"
                ),
                None,
                None,
                PlaygroundStage::WasmInterp,
            ));
        }
    }
    for (reg, (off, end)) in regions.iter().zip(spans.iter().copied()) {
        mem[off..end].copy_from_slice(&reg.bytes);
    }
    let init_mem = mem.clone();

    let meta = find_exported_func_core(
        wasm_bytes,
        WasmImportAllowlistPolicy::DenyAll,
        fn_name.as_bytes(),
    )
    .map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_WASM_INTERP,
            format!("find_exported_func_core failed for `{fn_name}`: {e:?}"),
            None,
            None,
            PlaygroundStage::WasmInterp,
        )
    })?;
    if meta.code_body_start > meta.code_body_end || meta.code_body_end > wasm_bytes.len() {
        return Err(PlaygroundError::new(
            E_PLAYGROUND_WASM_INTERP,
            "invalid wasm code body span",
            None,
            None,
            PlaygroundStage::WasmInterp,
        ));
    }
    let body = &wasm_bytes[meta.code_body_start..meta.code_body_end];
    let wasm_args: Vec<WasmCoreVal> = args.iter().map(|&v| WasmCoreVal::I64(v)).collect();
    let mut locs = vec![WasmCoreVal::I64(0); 2048];
    let (nloc, off) =
        init_func_locals_from_body(&meta, body, &wasm_args, &mut locs).map_err(|e| {
            PlaygroundError::new(
                E_PLAYGROUND_WASM_INTERP,
                format!("init_func_locals_from_body failed: {e:?}"),
                None,
                None,
                PlaygroundStage::WasmInterp,
            )
        })?;
    let cap = wasm_bytes.len().saturating_add(64);
    let mut ops = vec![WasmCoreOp::Nop; cap];
    let mut targets = vec![
        WasmCtrlTarget {
            has_else: false,
            else_pc: 0,
            end_pc: 0,
        };
        cap
    ];
    let n_ops = decode_wasm_body_ops(&body[off..], &mut ops, &mut targets).map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_WASM_INTERP,
            format!("decode_wasm_body_ops failed: {e:?}"),
            None,
            None,
            PlaygroundStage::WasmInterp,
        )
    })?;
    check_guarded_i32_wrap_i64_ops(&ops, n_ops).map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_WASM_VALIDATE,
            format!("check_guarded_i32_wrap_i64_ops failed: {e:?}"),
            None,
            None,
            PlaygroundStage::WasmValidate,
        )
    })?;
    let expect_i64 = match meta.result_type {
        WasmCoreValType::I64 => true,
        WasmCoreValType::I32 => false,
    };
    let mut val_stack = vec![WasmCoreVal::I64(0); 256];
    let mut ctrl_stack = vec![
        WasmCtrlFrame {
            kind: WasmCtrlKind::Block,
            start_pc: 0,
            end_pc: 0,
            stack_height: 0,
            has_result: false,
            result_is_i64: false,
        };
        128
    ];
    let outcome = exec_wasm_ops_bounded(
        &ops,
        &targets,
        n_ops,
        &mut locs,
        nloc,
        &mut val_stack,
        &mut ctrl_stack,
        &mut mem,
        pages,
        fuel,
        expect_i64,
    )
    .map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_WASM_INTERP,
            format!("exec_wasm_ops_bounded failed: {e:?}"),
            None,
            None,
            PlaygroundStage::WasmInterp,
        )
    })?;
    let ret_u64 = match outcome.result {
        WasmCoreVal::I64(v) => v,
        WasmCoreVal::I32(v) => u64::from(v),
    };
    Ok((ret_u64, outcome.steps_executed, init_mem, mem))
}

fn eval_flat_regions_parity(
    nssa_source: &str,
    args: &[u64],
    regions: &[PlaygroundMemoryRegion],
    init_mem: &[u8],
    wasm_mem: &[u8],
) -> Result<(u64, bool), PlaygroundError> {
    let flat_prog = parse_store_world_ast(nssa_source).map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_FLAT_EVAL,
            format!("parse_store_world_ast failed: {e}"),
            None,
            None,
            PlaygroundStage::FlatEval,
        )
    })?;
    let mut flat_regions: Vec<FlatMemRegion> = regions
        .iter()
        .map(|r| {
            if r.writable {
                FlatMemRegion::writable(r.base_offset, r.bytes.clone())
            } else {
                FlatMemRegion::read_only(r.base_offset, r.bytes.clone())
            }
        })
        .collect();
    let flat_ret = eval_store_world_ast_flat_regions(
        &flat_prog,
        args,
        &mut flat_regions,
        PLAYGROUND_MAX_EVAL_ITERS,
    )
    .map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_FLAT_EVAL,
            format!("eval_store_world_ast_flat_regions failed: {e}"),
            None,
            None,
            PlaygroundStage::FlatEval,
        )
    })?;

    if init_mem.len() != wasm_mem.len() {
        return Ok((flat_ret, false));
    }
    let mut expected_mem = init_mem.to_vec();
    for r in &flat_regions {
        let Ok(off) = usize::try_from(r.base) else {
            return Ok((flat_ret, false));
        };
        let Some(end) = off.checked_add(r.bytes.len()) else {
            return Ok((flat_ret, false));
        };
        let Some(slot) = expected_mem.get_mut(off..end) else {
            return Ok((flat_ret, false));
        };
        if r.writable {
            slot.copy_from_slice(r.bytes.as_slice());
        } else if slot != r.bytes.as_slice() {
            return Ok((flat_ret, false));
        }
    }
    let mem_parity_ok = wasm_mem == expected_mem.as_slice();
    Ok((flat_ret, mem_parity_ok))
}

/// Run the full 5-stage WASM playground pipeline using the default cached Lean 4.35
/// `ByteArrayRef` base checkpoint.
pub fn run_playground_session(
    req: &PlaygroundRequest,
) -> Result<PlaygroundResponse, PlaygroundError> {
    let base = cached_bytearray_ref_base_env().map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_BASE_ENV,
            e,
            None,
            None,
            PlaygroundStage::ByteArrayRefProof,
        )
    })?;
    run_playground_session_with_base(req, &base.checkpoint)
}

/// Run the full 5-stage WASM playground pipeline against an explicit `BaseEnvCheckpoint`.
pub fn run_playground_session_with_base(
    req: &PlaygroundRequest,
    base_checkpoint: &BaseEnvCheckpoint,
) -> Result<PlaygroundResponse, PlaygroundError> {
    // Stage 1: Lower `.nsrc` -> `.nssa` (or parse `.nssa`)
    let lowered = lower_or_parse_playground_source(req)?;

    // Stage 2: Optional untrusted Z3 QF_BV check
    let z3_status = run_optional_z3_check(req, &lowered.nssa_source);

    // Stage 3: Lower `.nssa` -> `wasm32` & verify via `wasm_emit` + Verus `wasm_t2`
    let pages = req.wasm_pages.clamp(1, PLAYGROUND_MAX_WASM_PAGES);
    let max_pages = pages.max(4).min(PLAYGROUND_MAX_WASM_PAGES);
    let wasm_opts = WasmEmitOptions::defined_memory(pages, Some(max_pages)).map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_WASM_EMIT,
            format!("WasmEmitOptions failed: {e}"),
            None,
            None,
            PlaygroundStage::WasmEmit,
        )
    })?;
    let wasm_art =
        lower_store_world_source_to_wasm(&lowered.nssa_source, &wasm_opts).map_err(|e| {
            PlaygroundError::new(
                E_PLAYGROUND_WASM_EMIT,
                format!("lower_store_world_source_to_wasm failed: {e}"),
                None,
                None,
                PlaygroundStage::WasmEmit,
            )
        })?;
    let wasm_bytes = wasm_art.wasm_bytes;
    let _ =
        validate_wasm_module_bytes(&wasm_bytes, &WasmImportPolicy::deny_all()).map_err(|e| {
            PlaygroundError::new(
                E_PLAYGROUND_WASM_VALIDATE,
                format!("validate_wasm_module_bytes failed: {e}"),
                None,
                None,
                PlaygroundStage::WasmValidate,
            )
        })?;
    let _ = validate_wasm_binary_for_t2(
        &wasm_bytes,
        WasmImportAllowlistPolicy::DenyAll,
        &lowered.fn_name,
    )
    .map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_WASM_VALIDATE,
            format!(
                "validate_wasm_binary_for_t2 failed: {}: {}",
                e.code, e.message
            ),
            None,
            None,
            PlaygroundStage::WasmValidate,
        )
    })?;

    // Stage 4: Execute inside Verus `wasm_interp_core` + cross-check full memory vs `flat_eval`
    let fuel = req.max_fuel.clamp(1, PLAYGROUND_MAX_FUEL);
    let (wasm_ret, wasm_steps, init_mem, wasm_mem) = execute_wasm_in_verus_interp(
        &wasm_bytes,
        &lowered.fn_name,
        &req.args,
        &req.memory_regions,
        pages,
        fuel,
    )?;
    let (flat_ret, mem_parity_ok) = eval_flat_regions_parity(
        &lowered.nssa_source,
        &req.args,
        &req.memory_regions,
        &init_mem,
        &wasm_mem,
    )?;
    let parity_ok = (wasm_ret == flat_ret) && mem_parity_ok;

    // Stage 5: Generate O(1) ByteArrayRef NLD1 proof & replay via #![no_std] NoStdLeanKernel
    let expected_stmt =
        build_app_const_stmt_ast(PLAYGROUND_NS, PLAYGROUND_CODE_SPEC, PLAYGROUND_CODE_DEF);
    let nld1_bytes = encode_bytearray_ref_nld1(
        base_checkpoint,
        PLAYGROUND_NS,
        PLAYGROUND_CODE_SPEC,
        PLAYGROUND_CODE_DEF,
        PLAYGROUND_THM_NAME,
        &wasm_bytes,
    )
    .map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_BYTEARRAY_REF_ENCODE,
            e,
            None,
            None,
            PlaygroundStage::ByteArrayRefProof,
        )
    })?;
    let limits = bytearray_ref_kernel_limits();
    let mc_pin = derive_delta_meaning_closure_blake3_reflective(
        base_checkpoint,
        &nld1_bytes,
        &expected_stmt,
        PLAYGROUND_CODE_DEF_QUAL,
        ReflectiveCodeLayout::Blake3ByteArrayRef,
        limits,
    )
    .map_err(|e| {
        PlaygroundError::new(
            E_PLAYGROUND_BYTEARRAY_REF_REPLAY,
            format!(
                "derive_delta_meaning_closure_blake3_reflective failed: {}: {}",
                e.code, e.message
            ),
            None,
            None,
            PlaygroundStage::ByteArrayRefReplay,
        )
    })?;
    let cic_steps =
        replay_playground_wasm_bytearray_ref(base_checkpoint, &nld1_bytes, &wasm_bytes, mc_pin)?;

    let wasm_blake3 = encode_hex(blake3::hash(&wasm_bytes).as_bytes());
    let nld1_blake3 = encode_hex(blake3::hash(&nld1_bytes).as_bytes());
    let wasm_bytes_len = wasm_bytes.len();
    Ok(PlaygroundResponse {
        schema: PLAYGROUND_RESPONSE_SCHEMA_V1,
        fn_name: lowered.fn_name,
        source_format: req.format,
        lowered_nssa: lowered.nssa_source,
        ssa_blake3: lowered.ssa_blake3,
        merkle_blake3: lowered.merkle_blake3,
        declared_effects: lowered.declared_effects,
        packed_struct_count: lowered.packed_struct_count,
        loop_invariant_count: lowered.loop_invariant_count,
        z3_status,
        wasm_bytes,
        wasm_bytes_len,
        wasm_blake3,
        wasm_steps_executed: wasm_steps,
        return_value: wasm_ret,
        flat_eval_return_value: flat_ret,
        parity_ok,
        cic_steps,
        nld1_bytes,
        nld1_blake3,
        meaning_closure_blake3: encode_hex(&mc_pin),
        base_closure_blake3: encode_hex(&base_checkpoint.closure_blake3()),
        bytearray_ref_verified: true,
        tier: PLAYGROUND_TIER_T2,
        execution_admitted: false,
        independent_kernel_verified: false,
        honesty_note: PLAYGROUND_HONESTY_NOTE,
    })
}

/// Convert a ground `OptionBNoStdExprAst` into canonical `noble-npkg-v3-admission-policy/v1` JSON.
pub(crate) fn stmt_ast_to_policy_json(ast: &OptionBNoStdExprAst) -> serde_json::Value {
    match ast {
        OptionBNoStdExprAst::BVar(v) => serde_json::json!({ "bvar": v }),
        OptionBNoStdExprAst::Sort(l) => serde_json::json!({ "sort": l }),
        OptionBNoStdExprAst::Const(s) => serde_json::json!({ "const": s }),
        OptionBNoStdExprAst::ConstLevels(s, lvls) => {
            let arr: Vec<serde_json::Value> = lvls.iter().map(level_ast_to_policy_json).collect();
            serde_json::json!({ "const": s, "levels": arr })
        }
        OptionBNoStdExprAst::App(f, a) => serde_json::json!({
            "app": {
                "fn": stmt_ast_to_policy_json(f),
                "arg": stmt_ast_to_policy_json(a),
            }
        }),
        OptionBNoStdExprAst::Lam { ty, body } => serde_json::json!({
            "lam": {
                "ty": stmt_ast_to_policy_json(ty),
                "body": stmt_ast_to_policy_json(body),
            }
        }),
        OptionBNoStdExprAst::ForallE { ty, body } => serde_json::json!({
            "forall": {
                "ty": stmt_ast_to_policy_json(ty),
                "body": stmt_ast_to_policy_json(body),
            }
        }),
        OptionBNoStdExprAst::NatVal(s) => serde_json::json!({ "nat": s }),
        OptionBNoStdExprAst::StrVal(s) => serde_json::json!({ "str": s }),
        OptionBNoStdExprAst::LetE { ty, val, body } => serde_json::json!({
            "let": {
                "ty": stmt_ast_to_policy_json(ty),
                "val": stmt_ast_to_policy_json(val),
                "body": stmt_ast_to_policy_json(body),
            }
        }),
        OptionBNoStdExprAst::Proj {
            type_name,
            idx,
            struct_expr,
        } => serde_json::json!({
            "proj": {
                "type_name": type_name,
                "idx": idx,
                "struct_expr": stmt_ast_to_policy_json(struct_expr),
            }
        }),
    }
}

fn level_ast_to_policy_json(lvl: &OptionBNoStdLevelAst) -> serde_json::Value {
    match lvl {
        OptionBNoStdLevelAst::Zero => serde_json::json!(0u64),
        OptionBNoStdLevelAst::Succ(inner) => {
            serde_json::json!({ "succ": level_ast_to_policy_json(inner) })
        }
        OptionBNoStdLevelAst::Param(p) => serde_json::json!({ "param": p }),
        OptionBNoStdLevelAst::Max(a, b) => serde_json::json!({
            "max": [level_ast_to_policy_json(a), level_ast_to_policy_json(b)]
        }),
        OptionBNoStdLevelAst::IMax(a, b) => serde_json::json!({
            "imax": [level_ast_to_policy_json(a), level_ast_to_policy_json(b)]
        }),
    }
}

/// Render a self-contained HTML5 page documenting and driving the zero-install WASM Playground
/// JSON API (`POST /api/playground/run`). Zero external `.mjs` files.
#[must_use]
pub fn render_playground_html_page() -> String {
    let html = concat!(
        "<!DOCTYPE html>\n",
        "<html lang=\"en\">\n",
        "<head>\n",
        "  <meta charset=\"utf-8\">\n",
        "  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n",
        "  <title>Noble Zero-Install WASM Playground (T2_PORTABLE_BYTECODE)</title>\n",
        "  <style>\n",
        "    :root { color-scheme: dark; font-family: ui-monospace, SFMono-Regular, monospace; }\n",
        "    body { margin: 0; padding: 24px; background: #0d1117; color: #e6edf3; }\n",
        "    .wrap { max-width: 1120px; margin: 0 auto; }\n",
        "    .badge { display: inline-block; padding: 4px 10px; border-radius: 999px; ",
        "background: #1f2937; border: 1px solid #30363d; font-size: 12px; margin-right: 8px; }\n",
        "    .grid { display: grid; grid-template-columns: 1fr 1fr; gap: 16px; margin-top: 16px; }\n",
        "    textarea, pre { width: 100%; box-sizing: border-box; background: #161b22; ",
        "color: #e6edf3; border: 1px solid #30363d; border-radius: 8px; padding: 12px; ",
        "font-family: inherit; font-size: 13px; }\n",
        "    textarea { min-height: 280px; }\n",
        "    pre { min-height: 280px; overflow: auto; white-space: pre-wrap; }\n",
        "    button, select, input { background: #238636; color: #fff; border: 0; ",
        "border-radius: 6px; padding: 8px 14px; font-family: inherit; cursor: pointer; }\n",
        "    select, input { background: #161b22; border: 1px solid #30363d; }\n",
        "    .bar { display: flex; gap: 10px; align-items: center; flex-wrap: wrap; margin: 12px 0; }\n",
        "  </style>\n",
        "</head>\n",
        "<body>\n",
        "  <div class=\"wrap\">\n",
        "    <h1>Noble WASM Playground Verifier Bridge</h1>\n",
        "    <div>\n",
        "      <span class=\"badge\">tier: T2_PORTABLE_BYTECODE</span>\n",
        "      <span class=\"badge\">execution_admitted: false</span>\n",
        "      <span class=\"badge\">NoStdLeanKernel ByteArrayRef O(1) digest-binding ONLY (not semantic refinement)</span>\n",
        "      <span class=\"badge\">Verus wasm_interp_core parity</span>\n",
        "    </div>\n",
        "    <div class=\"bar\">\n",
        "      <label>Format: <select id=\"fmt\"><option value=\"nsrc\">.nsrc</option>",
        "<option value=\"nssa\">.nssa</option></select></label>\n",
        "      <label>Args (CSV u64): <input id=\"args\" value=\"17,25\" /></label>\n",
        "      <label><input type=\"checkbox\" id=\"z3\" /> Run Z3 QF_BV check</label>\n",
        "      <button id=\"runBtn\" type=\"button\">Verify &amp; Execute</button>\n",
        "    </div>\n",
        "    <div class=\"grid\">\n",
        "      <div>\n",
        "        <h3>Source (.nsrc / .nssa)</h3>\n",
        "        <textarea id=\"src\">fn add_mix(a: u64, b: u64) -&gt; i64 {\n",
        "    let s = a + b;\n",
        "    let m = (s ^ a) + 7;\n",
        "    return m;\n",
        "}\n",
        "</textarea>\n",
        "      </div>\n",
        "      <div>\n",
        "        <h3>Playground JSON API Output (POST /api/playground/run)</h3>\n",
        "        <pre id=\"out\">Click \"Verify &amp; Execute\" to run the 5-stage bridge.</pre>\n",
        "      </div>\n",
        "    </div>\n",
        "  </div>\n",
        "  <script>\n",
        "    document.getElementById('runBtn').addEventListener('click', async () => {\n",
        "      const out = document.getElementById('out');\n",
        "      const argsRaw = document.getElementById('args').value.trim();\n",
        "      const args = argsRaw ? argsRaw.split(',').map(s => Number(s.trim())) : [];\n",
        "      const payload = {\n",
        "        source: document.getElementById('src').value,\n",
        "        format: document.getElementById('fmt').value,\n",
        "        args,\n",
        "        memory_regions: [],\n",
        "        run_z3_check: document.getElementById('z3').checked,\n",
        "        max_fuel: 1000000,\n",
        "        wasm_pages: 1\n",
        "      };\n",
        "      out.textContent = 'Running 5-stage verification...';\n",
        "      try {\n",
        "        const res = await fetch('/api/playground/run', {\n",
        "          method: 'POST',\n",
        "          headers: { 'content-type': 'application/json' },\n",
        "          body: JSON.stringify(payload)\n",
        "        });\n",
        "        const data = await res.json();\n",
        "        out.textContent = JSON.stringify(data, null, 2);\n",
        "      } catch (err) {\n",
        "        out.textContent = JSON.stringify({ error: String(err) }, null, 2);\n",
        "      }\n",
        "    });\n",
        "  </script>\n",
        "</body>\n",
        "</html>\n"
    );
    html.to_string()
}
