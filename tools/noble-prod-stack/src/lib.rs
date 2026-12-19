#![forbid(unsafe_code)]
//! Thin Dumb Host Loader, `.npkg` v3 Packager/Verifier & `PROT_NONE`-Flanked Zen 5 Runner for
//! Pure Noble SSA (`.nssa`) Production Stack v1:
//! 1. `kernels/sqlite/sql_v1_multitable_join.nssa` (`sql_v1_multitable_join_exec`)
//! 2. `kernels/crypto/pq_tls13_record_handshake.nssa` (`pq_tls13_record_exec` — hybrid
//!    `ML-KEM-1024 + X25519` key-schedule combiner over precomputed 32 B shared secrets +
//!    RFC 8446/8439 ChaCha20-Poly1305 TLS 1.3 record layer; online KEM/DH lives outside this kernel)
//!
//! ZERO SQL execution/index/join/sort/group-by logic in Rust.
//! ZERO TLS 1.3 framing/key-schedule/AEAD/nonce/tag-verification logic in Rust.
//!
//! ## Honest Proof-Scope Disclosure
//! The embedded Lean 4.35 `NLD1` certificates (`SqlV1MultitableCert`, `PqTls13RecordCert`) prove
//! abstract Lean specification/model theorems (arena partition, `textCmp` total order,
//! `dropWhile`/`takeWhile` `indexSeek`, `Nat` join/group/sort, `bitsXor` nonce injectivity,
//! abstract AEAD state machine, and abstract `applyFrameWrites` over arbitrary `stackMem0 : Mem`)
//! conjoined with equality-pinned compiled binary constants (`textBytes`, `frameBytes`, top-64-bit
//! `raw_text_blake3` prefix) — NOT `X86_64StoreWorldSem` machine-instruction-by-instruction
//! behavioral refinement or Lean-level RFC 8439 ChaCha20-Poly1305 equivalence. All database and
//! RFC 8439 cryptographic execution runs live inside the compiled `.nssa` binaries on
//! `PROT_NONE`-flanked `RX` pages with `0xA5A5A5A5DEADBEEF` stack poisoning.

pub mod pq_tls13;
pub mod sqlite_v1;

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_lower::nssa_fast_codegen::{compile_store_world_ssa_fast, FastCompiledArtifact};
use noble_lower::wasm_emit::{
    lower_store_world_source_to_wasm, validate_wasm_module_bytes, WasmEmitOptions,
    WasmImportPolicy,
};
use noble_pack::elf::ElfKind;
use noble_pack::format::hex_encode;
use noble_pack::isa::{IsaProfile, ELF_MACHINE_X86_64};
use noble_pack::v3::{pack_npkg_v3, PackV3Inputs, PackV3SymbolInput};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, ReleaseKeyCustodyProfile,
};
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};
use noble_verify_core::{
    checkpoint_base_env, encode_delta_from_text_export, BaseCheckpointRoots, BaseEnvCheckpoint,
    KernelCheckLimits, OptionBNoStdExprAst,
};
use noble_witness_check::npkg_v3::{
    verify_npkg_v3_with_lms_bound, VerifiedNpkgV3Witness, NPKG_SPEC_VERIFIED_STATUS,
};
use serde::{Deserialize, Serialize};

pub const PROD_STACK_PACKAGE_NAME: &str = "noble-prod-stack-v1";
pub const SQL_V1_NSSA_REL_PATH: &str = "kernels/sqlite/sql_v1_multitable_join.nssa";
pub const PQ_TLS13_NSSA_REL_PATH: &str = "kernels/crypto/pq_tls13_record_handshake.nssa";
pub const PROD_STACK_LEAN_PROOF_REL_PATH: &str =
    "verification/gpu-lower/proofs/NobleProdStackV1Proof.lean";

pub const SYM_SQL_V1_EXEC: &str = "sql_v1_multitable_join_exec";
pub const SYM_PQ_TLS13_EXEC: &str = "pq_tls13_record_exec";

pub const TARGET_ROOT_SQL_V1_CERT: &str = "noble_sqlite_v1_multitable_cert";
pub const TARGET_ROOT_PQ_TLS13_CERT: &str = "noble_pq_tls13_record_cert";

pub const SQL_V1_WORLD_BYTES: usize = 262_144;
pub const SQL_V1_IO_BYTES: usize = 32_768;
pub const PQ_TLS13_WORLD_BYTES: usize = 4_096;
pub const PQ_TLS13_IO_BYTES: usize = 4_096;
pub const PROD_STACK_STACK_WINDOW_BYTES: u64 = 16_384;

/// Pinned deterministic x86-64 compilation parameters equality-bound in `NobleProdStackV1Proof.lean`
/// (abstract Lean model certificates conjoined with compiled text length, frame size, and top-64-bit
/// BLAKE3 prefix — NOT `X86_64StoreWorldSem` instruction-level x86 behavioral refinement).
pub const PINNED_SQL_V1_TEXT_BYTES: usize = 6484;
pub const PINNED_SQL_V1_FRAME_BYTES: usize = 1840;
pub const PINNED_SQL_V1_RAW_BLAKE3: &str =
    "8efa6f6afcdd14f5b68bf41fa0f15770550f7594243f05b6dcec19dbc16787b8";

pub const PINNED_PQ_TLS13_TEXT_BYTES: usize = 14151;
pub const PINNED_PQ_TLS13_FRAME_BYTES: usize = 2224;
pub const PINNED_PQ_TLS13_RAW_BLAKE3: &str =
    "c6c0f8d580ae8964292287fddc5feeeddf9d726052754a221c7cc3e84517573a";

/// Base Lean declarations exported into the shared `BaseEnvCheckpoint` for `NobleProdStackV1Proof`.
/// Strictly excludes the two exported certificate theorems (`noble_sqlite_v1_multitable_cert` and
/// `noble_pq_tls13_record_cert`), which MUST be replayed inside each symbol's embedded `NLD1` delta.
pub const PROD_STACK_BASE_EXPORT_DECLS: &[&str] = &[
    "NobleProdStackV1Proof.SqlV1MultitableCert",
    "NobleProdStackV1Proof.PqTls13RecordCert",
    "NobleProdStackV1Proof.textCmp_antisymm",
    "NobleProdStackV1Proof.textCmp_trans",
    "NobleProdStackV1Proof.indexSeek_complete_sound",
    "NobleProdStackV1Proof.innerJoin_groupBy_orderBy_sound",
    "NobleProdStackV1Proof.tls13_seq_monotonic_unique_nonce",
    "NobleProdStackV1Proof.tls13_no_appdata_before_handshake_done",
    "NobleProdStackV1Proof.tls13_record_roundtrip",
    "NobleProdStackV1Proof.neg_tls13_1bit_tamper_rejected",
    "NobleProdStackV1Proof.prodStack_arbitrary_stackMem0_preserved",
];

const ELF_TEXT_OFFSET: usize = 4096;
const ELF_TEXT_VADDR: u64 = 0x1000;
const X86_64_ALIGN_BYTES: usize = 16;
const X86_64_INT3_PAD: u8 = 0xCC;
const MAX_BASE_NDJSON_BYTES: usize = 16 * 1024 * 1024;
const WASM_SQL_V1_MIN_PAGES: u32 = 8;
const WASM_SQL_V1_MAX_PAGES: u32 = 16;
const WASM_TLS13_MIN_PAGES: u32 = 2;
const WASM_TLS13_MAX_PAGES: u32 = 8;

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProdStackError {
    Io(String),
    CompileNssa(String),
    EmitWasm(String),
    BunValidate(String),
    LeanExport(String),
    PackNpkg(String),
    VerifyNpkg(String),
    Toolchain(String),
    HostExec(String),
    Oracle(String),
    Protocol(String),
}

impl fmt::Display for ProdStackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(m) => write!(f, "IO error: {m}"),
            Self::CompileNssa(m) => write!(f, "NSSA compile error: {m}"),
            Self::EmitWasm(m) => write!(f, "WASM emit error: {m}"),
            Self::BunValidate(m) => write!(f, "Bun WebAssembly.validate error: {m}"),
            Self::LeanExport(m) => write!(f, "Lean export error: {m}"),
            Self::PackNpkg(m) => write!(f, ".npkg v3 pack error: {m}"),
            Self::VerifyNpkg(m) => write!(f, ".npkg v3 verify error: {m}"),
            Self::Toolchain(m) => write!(f, "Toolchain error: {m}"),
            Self::HostExec(m) => write!(f, "Zen 5 guarded host error: {m}"),
            Self::Oracle(m) => write!(f, "Oracle error: {m}"),
            Self::Protocol(m) => write!(f, "Protocol error: {m}"),
        }
    }
}

impl std::error::Error for ProdStackError {}

/// Locate the canonical repository root containing `kernels/sqlite/sql_v1_multitable_join.nssa`.
pub fn default_repo_root() -> Result<PathBuf, ProdStackError> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .ok_or_else(|| {
            ProdStackError::Io(format!(
                "cannot resolve repo root from `{}`",
                manifest_dir.display()
            ))
        })?;
    let canon = root.canonicalize().map_err(|e| {
        ProdStackError::Io(format!("canonicalize repo root `{}`: {e}", root.display()))
    })?;
    Ok(canon)
}

fn blake3_domain_bytes(domain: &str, parts: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    for part in parts {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

pub fn hex_prefix_u64(hex64: &str) -> Result<u64, ProdStackError> {
    if hex64.len() < 16 {
        return Err(ProdStackError::PackNpkg(format!(
            "hex digest `{hex64}` shorter than 16 chars"
        )));
    }
    let slice = hex64
        .get(0..16)
        .ok_or_else(|| ProdStackError::PackNpkg("hex prefix slice out of bounds".to_string()))?;
    u64::from_str_radix(slice, 16)
        .map_err(|e| ProdStackError::PackNpkg(format!("invalid hex prefix `{slice}`: {e}")))
}

/// Probe `lean` and `leanexport` dynamically via env vars or `PATH` (ZERO hardcoded Nix store paths).
pub fn probe_lean_toolchain() -> Result<(PathBuf, PathBuf, Option<PathBuf>), ProdStackError> {
    if let (Ok(lean_v), Ok(exp_v)) = (
        std::env::var("NOBLE_LEAN_BIN"),
        std::env::var("NOBLE_LEANEXPORT_BIN"),
    ) {
        let lp = PathBuf::from(lean_v.trim());
        let ep = PathBuf::from(exp_v.trim());
        if lp.is_file() && ep.is_file() {
            let parent = lp.parent().map(Path::to_path_buf);
            return Ok((lp, ep, parent));
        }
    }
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let trimmed = dir.trim();
        if !trimmed.is_empty() {
            let base = PathBuf::from(trimmed);
            let lean = base.join("lean");
            let leanexport = base.join("leanexport");
            if lean.is_file() && leanexport.is_file() {
                return Ok((lean, leanexport, Some(base)));
            }
        }
    }
    if Command::new("lean").arg("--version").output().is_ok()
        && Command::new("leanexport").arg("--help").output().is_ok()
    {
        return Ok((PathBuf::from("lean"), PathBuf::from("leanexport"), None));
    }
    Err(ProdStackError::Toolchain(
        "Lean 4.35 toolchain not found (set NOBLE_LEAN_BIN + NOBLE_LEANEXPORT_BIN, NOBLE_LEAN_BIN_DIR, or PATH)".to_string(),
    ))
}

/// Probe C compiler dynamically via `NOBLE_CLANG`, `CC`, or `PATH` (ZERO hardcoded Nix store paths).
pub fn probe_c_compiler() -> Result<String, ProdStackError> {
    for key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                return Ok(trimmed.to_string());
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand).arg("--version").output().is_ok() {
            return Ok(cand.to_string());
        }
    }
    Err(ProdStackError::Toolchain(
        "no C compiler found (checked NOBLE_CLANG, CC, clang, cc, gcc)".to_string(),
    ))
}

/// Probe `bun` dynamically via `NOBLE_BUN_BIN` or `PATH` (ZERO hardcoded Nix store paths).
pub fn probe_bun_bin() -> Result<PathBuf, ProdStackError> {
    if let Ok(val) = std::env::var("NOBLE_BUN_BIN") {
        let p = PathBuf::from(val.trim());
        if p.is_file() {
            return Ok(p);
        }
    }
    if Command::new("bun").arg("--version").output().is_ok() {
        return Ok(PathBuf::from("bun"));
    }
    Err(ProdStackError::Toolchain(
        "bun not found (set NOBLE_BUN_BIN or put `bun` on PATH)".to_string(),
    ))
}

/// Probe official `sqlite3` dynamically via `NOBLE_SQLITE3_BIN` or `PATH` (ZERO hardcoded Nix store paths).
pub fn probe_sqlite3_bin() -> Result<PathBuf, ProdStackError> {
    if let Ok(val) = std::env::var("NOBLE_SQLITE3_BIN") {
        let p = PathBuf::from(val.trim());
        if p.is_file() {
            return Ok(p);
        }
    }
    if Command::new("sqlite3").arg("--version").output().is_ok() {
        return Ok(PathBuf::from("sqlite3"));
    }
    Err(ProdStackError::Toolchain(
        "sqlite3 not found (set NOBLE_SQLITE3_BIN or put `sqlite3` on PATH)".to_string(),
    ))
}

struct EphemeralDir {
    path: PathBuf,
}

impl EphemeralDir {
    fn new(prefix: &str) -> Result<Self, ProdStackError> {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble_prod_stack_{prefix}_{pid}_{seq}"));
        fs::create_dir_all(&path).map_err(|e| {
            ProdStackError::Io(format!("create scratch dir `{}`: {e}", path.display()))
        })?;
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for EphemeralDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Compiled dual-target (`x86_64` + `wasm32`) output for a single pure `.nssa` engine.
#[derive(Debug, Clone)]
pub struct CompiledDualTargetKernel {
    pub sym_name: String,
    pub nssa_rel_path: String,
    pub ssa_blake3: String,
    pub x86_text_bytes: Vec<u8>,
    pub x86_frame_bytes: usize,
    pub x86_static_stack_bytes: usize,
    pub x86_raw_text_blake3: String,
    pub wasm32_bytes: Vec<u8>,
    pub wasm32_blake3: String,
}

/// Compile one pure `.nssa` kernel to BOTH `x86_64` (`compile_store_world_ssa_fast`) AND
/// `wasm32` (`lower_store_world_source_to_wasm` + `validate_wasm_module_bytes`).
pub fn compile_dual_target_kernel(
    repo_root: &Path,
    nssa_rel_path: &str,
    wasm_min_pages: u32,
    wasm_max_pages: u32,
) -> Result<CompiledDualTargetKernel, ProdStackError> {
    let src_path = repo_root.join(nssa_rel_path);
    let src = fs::read_to_string(&src_path).map_err(|e| {
        ProdStackError::Io(format!("read `{}`: {e}", src_path.display()))
    })?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let fast: FastCompiledArtifact = compile_store_world_ssa_fast(&src, &reg).map_err(|e| {
        ProdStackError::CompileNssa(format!("compile `{nssa_rel_path}` to x86-64 failed: {e}"))
    })?;

    let opts = WasmEmitOptions::defined_memory(wasm_min_pages, Some(wasm_max_pages))
        .map_err(|e| ProdStackError::EmitWasm(format!("wasm options: {e}")))?;
    let wasm = lower_store_world_source_to_wasm(&src, &opts).map_err(|e| {
        ProdStackError::EmitWasm(format!("lower `{nssa_rel_path}` to wasm32 failed: {e}"))
    })?;
    let _validated = validate_wasm_module_bytes(&wasm.wasm_bytes, &WasmImportPolicy::deny_all())
        .map_err(|e| {
            ProdStackError::EmitWasm(format!("validate wasm32 `{nssa_rel_path}` failed: {e}"))
        })?;

    let wasm32_blake3 = hex_encode(blake3::hash(&wasm.wasm_bytes).as_bytes());
    Ok(CompiledDualTargetKernel {
        sym_name: fast.fn_name,
        nssa_rel_path: nssa_rel_path.to_string(),
        ssa_blake3: fast.ssa_blake3,
        x86_text_bytes: fast.text_bytes,
        x86_frame_bytes: fast.frame_bytes,
        x86_static_stack_bytes: fast.static_stack_bound_bytes,
        x86_raw_text_blake3: fast.raw_text_blake3,
        wasm32_bytes: wasm.wasm_bytes,
        wasm32_blake3,
    })
}

/// Compile BOTH production stack `.nssa` engines to x86-64 and `wasm32`.
pub fn compile_prod_stack_kernels(
    repo_root: &Path,
) -> Result<(CompiledDualTargetKernel, CompiledDualTargetKernel), ProdStackError> {
    let sql_v1 = compile_dual_target_kernel(
        repo_root,
        SQL_V1_NSSA_REL_PATH,
        WASM_SQL_V1_MIN_PAGES,
        WASM_SQL_V1_MAX_PAGES,
    )?;
    let pq_tls13 = compile_dual_target_kernel(
        repo_root,
        PQ_TLS13_NSSA_REL_PATH,
        WASM_TLS13_MIN_PAGES,
        WASM_TLS13_MAX_PAGES,
    )?;
    Ok((sql_v1, pq_tls13))
}

/// Validate a compiled `wasm32` binary live with `Bun` (`WebAssembly.validate(bytes) === true`).
pub fn validate_wasm_with_bun(wasm_bytes: &[u8]) -> Result<(), ProdStackError> {
    let bun_bin = probe_bun_bin()?;
    let tmp = EphemeralDir::new("bun_wasm")?;
    let wasm_path = tmp.path().join("kernel.wasm");
    fs::write(&wasm_path, wasm_bytes)
        .map_err(|e| ProdStackError::Io(format!("write temp wasm: {e}")))?;

    let script = r#"
const fs = require("fs");
const p = process.argv[1];
const bytes = fs.readFileSync(p);
if (!WebAssembly.validate(bytes)) {
  console.error("WebAssembly.validate returned false");
  process.exit(11);
}
const mod = new WebAssembly.Module(bytes);
const exports = WebAssembly.Module.exports(mod).map(e => `${e.name}:${e.kind}`).sort();
console.log(JSON.stringify({ ok: true, bytes: bytes.length, exports }));
"#;

    let out = Command::new(&bun_bin)
        .args(["-e", script])
        .arg(&wasm_path)
        .output()
        .map_err(|e| ProdStackError::BunValidate(format!("spawn bun: {e}")))?;

    if !out.status.success() {
        return Err(ProdStackError::BunValidate(format!(
            "Bun WebAssembly.validate failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )));
    }
    Ok(())
}

/// SP 800-208 1-level `LMS_SHAKE_M32_H5` (`LMOTS_SHAKE_N32_W8`) signer for `.npkg` v3 containers.
#[derive(Clone)]
pub struct ProdStackLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl ProdStackLmsSigner {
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

    pub fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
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
            if let Some(slot) = nodes.get_mut((32 + q) as usize) {
                *slot = shake256_32(&leaf_in);
            }
        }
        for r in (1usize..32).rev() {
            let mut intr = [0u8; 86];
            intr[0..16].copy_from_slice(&tree_i);
            intr[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr[20..22].copy_from_slice(&LMS_D_INTR);
            let left = nodes.get(2 * r).copied().unwrap_or([0u8; 32]);
            let right = nodes.get(2 * r + 1).copied().unwrap_or([0u8; 32]);
            intr[22..54].copy_from_slice(&left);
            intr[54..86].copy_from_slice(&right);
            if let Some(slot) = nodes.get_mut(r) {
                *slot = shake256_32(&intr);
            }
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    /// Deterministic in-source harness SP 800-208 `LMS_SHAKE_M32_H5` signer for offline `.npkg` v3
    /// packaging and E2E verification (distinct from `DEV_CI_LMS_PUBKEY_BLAKE3`; NOT production
    /// HSM/hardware key custody).
    pub fn deterministic_harness_signer() -> Self {
        let tree_i: [u8; 16] = *b"NOBLE-PRODSTK-V1";
        let seed: [u8; 32] = *blake3::hash(b"noble-prod-stack-v1-npkg-lms-key/v1").as_bytes();
        Self::from_seed(tree_i, seed)
    }

    pub fn public_key(&self) -> Result<LmsPublicKey, ProdStackError> {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        let root = self
            .nodes
            .get(1)
            .ok_or_else(|| ProdStackError::PackNpkg("missing LMS root node".to_string()))?;
        raw[24..56].copy_from_slice(root);
        LmsPublicKey::from_bytes(&raw)
            .map_err(|e| ProdStackError::PackNpkg(format!("LMS pubkey encode failed: {e}")))
    }

    pub fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> Result<LmsSignature, ProdStackError> {
        if q >= 32 {
            return Err(ProdStackError::PackNpkg(format!(
                "LMS H5 leaf index {q} out of range (0..32)"
            )));
        }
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
            sum = sum.saturating_add(255u16.saturating_sub(u16::from(b)));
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
            let sib = self.nodes.get(r ^ 1).ok_or_else(|| {
                ProdStackError::PackNpkg("missing LMS auth path node".to_string())
            })?;
            sig.extend_from_slice(sib);
            r >>= 1;
        }
        LmsSignature::from_bytes(&sig)
            .map_err(|e| ProdStackError::PackNpkg(format!("LMS signature encode failed: {e}")))
    }
}

/// Real Lean 4.35 `BaseEnvCheckpoint` + per-symbol binary `NLD1` proof deltas exported from
/// `verification/gpu-lower/proofs/NobleProdStackV1Proof.lean`.
pub struct ProdStackProofBundle {
    pub base_ndjson_bytes: Vec<u8>,
    pub base_checkpoint: BaseEnvCheckpoint,
    pub symbol_deltas: BTreeMap<String, (String, Vec<u8>)>,
}

/// Compile `verification/gpu-lower/proofs/NobleProdStackV1Proof.lean` in a private scratch dir
/// (zero stray `.olean`s in proof tree!) and export `BaseEnvCheckpoint` + per-symbol `NLD1` deltas.
pub fn export_prod_stack_proof_bundle_from_repo(
    repo_root: &Path,
) -> Result<ProdStackProofBundle, ProdStackError> {
    let (lean_bin, leanexport_bin, bin_dir_opt) = probe_lean_toolchain()?;
    let proof_dir = repo_root
        .join("verification/gpu-lower/proofs")
        .canonicalize()
        .map_err(|e| ProdStackError::Io(format!("canonicalize proof dir: {e}")))?;
    let lean_src = proof_dir.join("NobleProdStackV1Proof.lean");
    if !lean_src.is_file() {
        return Err(ProdStackError::LeanExport(format!(
            "missing Lean proof module `{}`",
            lean_src.display()
        )));
    }

    let tmp = EphemeralDir::new("lean_v1")?;
    let olean_out = tmp.path().join("NobleProdStackV1Proof.olean");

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
        .map_err(|e| ProdStackError::LeanExport(format!("spawn lean: {e}")))?;
    if !comp.status.success() {
        return Err(ProdStackError::LeanExport(format!(
            "lean failed compiling NobleProdStackV1Proof.lean:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&comp.stdout),
            String::from_utf8_lossy(&comp.stderr)
        )));
    }

    let mut base_cmd = Command::new(&leanexport_bin);
    base_cmd
        .env("PATH", &path_env)
        .env("LEAN_PATH", tmp.path())
        .args(["--format=ndjson", "NobleProdStackV1Proof", "--"]);
    for &decl in PROD_STACK_BASE_EXPORT_DECLS {
        base_cmd.arg(decl);
    }
    let base_out = base_cmd
        .output()
        .map_err(|e| ProdStackError::LeanExport(format!("spawn leanexport (base): {e}")))?;
    if !base_out.status.success() || base_out.stdout.is_empty() {
        return Err(ProdStackError::LeanExport(format!(
            "leanexport (base) failed:\nstderr: {}",
            String::from_utf8_lossy(&base_out.stderr)
        )));
    }

    let base_checkpoint = checkpoint_base_env(
        &base_out.stdout,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_BASE_NDJSON_BYTES,
        &KernelCheckLimits::default_nostd(),
    )
    .map_err(|e| ProdStackError::LeanExport(format!("checkpoint_base_env failed: {e}")))?;

    let targets: [(&str, &str); 2] = [
        (SYM_SQL_V1_EXEC, TARGET_ROOT_SQL_V1_CERT),
        (SYM_PQ_TLS13_EXEC, TARGET_ROOT_PQ_TLS13_CERT),
    ];

    let mut symbol_deltas = BTreeMap::new();
    for (sym, target_root) in targets {
        let exp = Command::new(&leanexport_bin)
            .env("PATH", &path_env)
            .env("LEAN_PATH", tmp.path())
            .args(["--format=ndjson", "NobleProdStackV1Proof", "--", target_root])
            .output()
            .map_err(|e| {
                ProdStackError::LeanExport(format!("spawn leanexport ({target_root}): {e}"))
            })?;
        if !exp.status.success() || exp.stdout.is_empty() {
            return Err(ProdStackError::LeanExport(format!(
                "leanexport ({target_root}) failed:\nstderr: {}",
                String::from_utf8_lossy(&exp.stderr)
            )));
        }
        let full_text = String::from_utf8(exp.stdout).map_err(|e| {
            ProdStackError::LeanExport(format!("leanexport ({target_root}) invalid UTF-8: {e}"))
        })?;
        let nld1_bytes = encode_delta_from_text_export(
            &full_text,
            base_checkpoint.base_decl_names(),
            base_checkpoint.closure_blake3(),
        )
        .map_err(|e| {
            ProdStackError::LeanExport(format!(
                "encode_delta_from_text_export({target_root}) failed: {e}"
            ))
        })?;
        symbol_deltas.insert(sym.to_string(), (target_root.to_string(), nld1_bytes));
    }

    Ok(ProdStackProofBundle {
        base_ndjson_bytes: base_out.stdout,
        base_checkpoint,
        symbol_deltas,
    })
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

/// Consumer-owned `OptionBNoStdExprAst` expected statements for BOTH symbols in `.npkg` v3.
pub fn consumer_expected_prod_stack_statements(
) -> Result<BTreeMap<(String, String), OptionBNoStdExprAst>, ProdStackError> {
    let isa = IsaProfile::X86_64Avx512Vl.as_str().to_string();
    let mut map = BTreeMap::new();

    let sql_hi64 = hex_prefix_u64(PINNED_SQL_V1_RAW_BLAKE3)?;
    map.insert(
        (isa.clone(), SYM_SQL_V1_EXEC.to_string()),
        OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const("NobleProdStackV1Proof.SqlV1MultitableCert".to_string()),
            vec![
                lean_of_nat_lit(PINNED_SQL_V1_TEXT_BYTES),
                lean_of_nat_lit(PINNED_SQL_V1_FRAME_BYTES),
                lean_of_nat_lit(PROD_STACK_STACK_WINDOW_BYTES),
                lean_of_nat_lit(SQL_V1_WORLD_BYTES),
                lean_of_nat_lit(SQL_V1_IO_BYTES),
                lean_of_nat_lit(8u64),
                lean_of_nat_lit(256u64),
                lean_of_nat_lit(64u64),
                lean_of_nat_lit(sql_hi64),
            ],
        ),
    );

    let tls_hi64 = hex_prefix_u64(PINNED_PQ_TLS13_RAW_BLAKE3)?;
    map.insert(
        (isa, SYM_PQ_TLS13_EXEC.to_string()),
        OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const("NobleProdStackV1Proof.PqTls13RecordCert".to_string()),
            vec![
                lean_of_nat_lit(PINNED_PQ_TLS13_TEXT_BYTES),
                lean_of_nat_lit(PINNED_PQ_TLS13_FRAME_BYTES),
                lean_of_nat_lit(PROD_STACK_STACK_WINDOW_BYTES),
                lean_of_nat_lit(PQ_TLS13_WORLD_BYTES),
                lean_of_nat_lit(PQ_TLS13_IO_BYTES),
                lean_of_nat_lit(1024u64),
                lean_of_nat_lit(tls_hi64),
            ],
        ),
    );

    Ok(map)
}

/// Build a W^X-clean ELF64 `ET_DYN` covering `exec_code` at vaddr `0x1000`.
pub fn build_wx_clean_elf64_dyn(
    e_machine: u16,
    exec_code: &[u8],
) -> Result<Vec<u8>, ProdStackError> {
    if exec_code.is_empty() {
        return Err(ProdStackError::PackNpkg(
            "cannot build ELF64 ET_DYN from empty executable code".to_string(),
        ));
    }
    let code_len_u64 = u64::try_from(exec_code.len())
        .map_err(|_| ProdStackError::PackNpkg("ELF executable code length overflow".to_string()))?;
    let total_len = ELF_TEXT_OFFSET
        .checked_add(exec_code.len())
        .ok_or_else(|| ProdStackError::PackNpkg("ELF total size overflow".to_string()))?;

    let mut elf = vec![0u8; total_len];
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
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
    Ok(elf)
}

/// Private-constructor verified `.npkg` v3 handle carrying live `#![no_std]` `NoStdLeanKernel`
/// CIC-replayed & SP 800-208 LMS-authenticated binaries for BOTH engines.
#[derive(Debug, Clone)]
pub struct VerifiedProdStackNpkgV3 {
    npkg_bytes: Vec<u8>,
    npkg_blake3: String,
    lms_pubkey: LmsPublicKey,
    lms_signature: LmsSignature,
    witness: VerifiedNpkgV3Witness,
    nostd_cic_replay_ms: u64,
    sql_v1_kernel: CompiledDualTargetKernel,
    pq_tls13_kernel: CompiledDualTargetKernel,
}

impl VerifiedProdStackNpkgV3 {
    pub fn npkg_bytes(&self) -> &[u8] {
        &self.npkg_bytes
    }

    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }

    pub fn lms_pubkey(&self) -> &LmsPublicKey {
        &self.lms_pubkey
    }

    pub fn lms_signature(&self) -> &LmsSignature {
        &self.lms_signature
    }

    pub fn witness(&self) -> &VerifiedNpkgV3Witness {
        &self.witness
    }

    pub const fn nostd_cic_replay_ms(&self) -> u64 {
        self.nostd_cic_replay_ms
    }

    pub fn sql_v1_kernel(&self) -> &CompiledDualTargetKernel {
        &self.sql_v1_kernel
    }

    pub fn pq_tls13_kernel(&self) -> &CompiledDualTargetKernel {
        &self.pq_tls13_kernel
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProdStackSummary {
    pub package_name: String,
    pub npkg_bytes: usize,
    pub npkg_blake3: String,
    pub admitted: bool,
    pub spec_verified: bool,
    pub statement_bound: bool,
    pub live_replayed: bool,
    pub independent_kernel_verified: bool,
    pub nostd_cic_replay_ms: u64,
    pub sql_v1_x86_bytes: usize,
    pub sql_v1_frame_bytes: usize,
    pub sql_v1_wasm32_bytes: usize,
    pub sql_v1_x86_blake3: String,
    pub pq_tls13_x86_bytes: usize,
    pub pq_tls13_frame_bytes: usize,
    pub pq_tls13_wasm32_bytes: usize,
    pub pq_tls13_x86_blake3: String,
}

impl VerifiedProdStackNpkgV3 {
    pub fn summary(&self) -> ProdStackSummary {
        ProdStackSummary {
            package_name: PROD_STACK_PACKAGE_NAME.to_string(),
            npkg_bytes: self.npkg_bytes.len(),
            npkg_blake3: self.npkg_blake3.clone(),
            admitted: self.witness.admitted(),
            spec_verified: self.witness.spec_verified(),
            statement_bound: self.witness.statement_bound(),
            live_replayed: self.witness.live_replayed(),
            independent_kernel_verified: self.witness.independent_kernel_verified(),
            nostd_cic_replay_ms: self.nostd_cic_replay_ms,
            sql_v1_x86_bytes: self.sql_v1_kernel.x86_text_bytes.len(),
            sql_v1_frame_bytes: self.sql_v1_kernel.x86_frame_bytes,
            sql_v1_wasm32_bytes: self.sql_v1_kernel.wasm32_bytes.len(),
            sql_v1_x86_blake3: self.sql_v1_kernel.x86_raw_text_blake3.clone(),
            pq_tls13_x86_bytes: self.pq_tls13_kernel.x86_text_bytes.len(),
            pq_tls13_frame_bytes: self.pq_tls13_kernel.x86_frame_bytes,
            pq_tls13_wasm32_bytes: self.pq_tls13_kernel.wasm32_bytes.len(),
            pq_tls13_x86_blake3: self.pq_tls13_kernel.x86_raw_text_blake3.clone(),
        }
    }
}

/// Compile BOTH pure `.nssa` engines (x86-64 + `wasm32`), validate both `.wasm` modules live with
/// `Bun`, pack a real `.npkg` v3 container with embedded Lean 4.35 `NLD1` proof deltas + SP 800-208
/// LMS signature, and admit strictly through `verify_npkg_v3_with_lms_bound`.
pub fn build_and_verify_prod_stack_npkg_v3(
    repo_root: &Path,
    proof_bundle: &ProdStackProofBundle,
    signer: &ProdStackLmsSigner,
) -> Result<VerifiedProdStackNpkgV3, ProdStackError> {
    let (sql_k, tls_k) = compile_prod_stack_kernels(repo_root)?;

    // Fail-closed pin checks against compiled-in verified dimensions/hashes.
    if sql_k.x86_text_bytes.len() != PINNED_SQL_V1_TEXT_BYTES
        || sql_k.x86_frame_bytes != PINNED_SQL_V1_FRAME_BYTES
        || sql_k.x86_raw_text_blake3 != PINNED_SQL_V1_RAW_BLAKE3
    {
        return Err(ProdStackError::VerifyNpkg(format!(
            "sql_v1 compiled artifact drift: got len={} frame={} blake3={}, expected len={} frame={} blake3={}",
            sql_k.x86_text_bytes.len(),
            sql_k.x86_frame_bytes,
            sql_k.x86_raw_text_blake3,
            PINNED_SQL_V1_TEXT_BYTES,
            PINNED_SQL_V1_FRAME_BYTES,
            PINNED_SQL_V1_RAW_BLAKE3,
        )));
    }
    if tls_k.x86_text_bytes.len() != PINNED_PQ_TLS13_TEXT_BYTES
        || tls_k.x86_frame_bytes != PINNED_PQ_TLS13_FRAME_BYTES
        || tls_k.x86_raw_text_blake3 != PINNED_PQ_TLS13_RAW_BLAKE3
    {
        return Err(ProdStackError::VerifyNpkg(format!(
            "pq_tls13 compiled artifact drift: got len={} frame={} blake3={}, expected len={} frame={} blake3={}",
            tls_k.x86_text_bytes.len(),
            tls_k.x86_frame_bytes,
            tls_k.x86_raw_text_blake3,
            PINNED_PQ_TLS13_TEXT_BYTES,
            PINNED_PQ_TLS13_FRAME_BYTES,
            PINNED_PQ_TLS13_RAW_BLAKE3,
        )));
    }

    // Live Bun WebAssembly.validate on BOTH wasm32 modules!
    validate_wasm_with_bun(&sql_k.wasm32_bytes)?;
    validate_wasm_with_bun(&tls_k.wasm32_bytes)?;

    // Concatenate x86-64 symbols with 16-byte `0xCC` (`int3`) alignment padding (zero RX gaps!).
    let mut x86_text = Vec::new();
    let sql_off = 0u32;
    let sql_len = u32::try_from(sql_k.x86_text_bytes.len())
        .map_err(|_| ProdStackError::PackNpkg("sql_v1 text len exceeds u32".to_string()))?;
    x86_text.extend_from_slice(&sql_k.x86_text_bytes);

    let rem = x86_text.len() % X86_64_ALIGN_BYTES;
    if rem != 0 {
        x86_text.resize(x86_text.len() + (X86_64_ALIGN_BYTES - rem), X86_64_INT3_PAD);
    }
    let tls_off = u32::try_from(x86_text.len())
        .map_err(|_| ProdStackError::PackNpkg("pq_tls13 offset exceeds u32".to_string()))?;
    let tls_len = u32::try_from(tls_k.x86_text_bytes.len())
        .map_err(|_| ProdStackError::PackNpkg("pq_tls13 text len exceeds u32".to_string()))?;
    x86_text.extend_from_slice(&tls_k.x86_text_bytes);

    let x86_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_X86_64, &x86_text)?;

    let (sql_root, sql_nld1) = proof_bundle
        .symbol_deltas
        .get(SYM_SQL_V1_EXEC)
        .ok_or_else(|| ProdStackError::PackNpkg("missing sql_v1 NLD1 delta".to_string()))?;
    let (tls_root, tls_nld1) = proof_bundle
        .symbol_deltas
        .get(SYM_PQ_TLS13_EXEC)
        .ok_or_else(|| ProdStackError::PackNpkg("missing pq_tls13 NLD1 delta".to_string()))?;

    let sql_spec_id = blake3_domain_bytes(
        "noble-spec/v1",
        &[SYM_SQL_V1_EXEC.as_bytes(), sql_k.ssa_blake3.as_bytes()],
    );
    let tls_spec_id = blake3_domain_bytes(
        "noble-spec/v1",
        &[SYM_PQ_TLS13_EXEC.as_bytes(), tls_k.ssa_blake3.as_bytes()],
    );
    let spec_id = blake3_domain_bytes(
        "noble-spec/v1",
        &[PROD_STACK_PACKAGE_NAME.as_bytes(), &sql_spec_id, &tls_spec_id],
    );
    let contract_id = blake3_domain_bytes(
        "noble-contract/v1",
        &[&spec_id, b"sqlite-v1-multitable-join+pq-tls13-chacha20-poly1305"],
    );
    let sql_stack_u32 = u32::try_from(sql_k.x86_static_stack_bytes)
        .map_err(|_| ProdStackError::PackNpkg("sql_v1 stack bound overflow".to_string()))?;
    let tls_stack_u32 = u32::try_from(tls_k.x86_static_stack_bytes)
        .map_err(|_| ProdStackError::PackNpkg("pq_tls13 stack bound overflow".to_string()))?;
    let max_stack = sql_stack_u32.max(tls_stack_u32);
    let abi_id = blake3_domain_bytes(
        "noble-abi/v1",
        &[
            &contract_id,
            IsaProfile::X86_64Avx512Vl.as_str().as_bytes(),
            b"sysv-amd64-storeworld-4arg-16k-stack",
            &max_stack.to_le_bytes(),
        ],
    );

    let metadata_json = serde_json::json!({
        "schema": "noble-prod-stack-v1-npkg-v3/v1",
        "package_name": PROD_STACK_PACKAGE_NAME,
        "sql_v1_x86_bytes": sql_k.x86_text_bytes.len(),
        "sql_v1_wasm32_bytes": sql_k.wasm32_bytes.len(),
        "sql_v1_wasm32_blake3": sql_k.wasm32_blake3,
        "pq_tls13_x86_bytes": tls_k.x86_text_bytes.len(),
        "pq_tls13_wasm32_bytes": tls_k.wasm32_bytes.len(),
        "pq_tls13_wasm32_blake3": tls_k.wasm32_blake3,
        "proof_honesty": {
            "proved_scope": "Abstract Lean 4.35 specification/model theorems (arena disjointness, textCmp total order, dropWhile/takeWhile indexSeek, Nat join/group/sort, bitsXor nonce injectivity, abstract AEAD state machine, arbitrary stackMem0 frame preservation) conjoined with equality-pinned x86-64 textBytes, frameBytes, and top-64-bit raw_text_blake3 prefix.",
            "not_yet_proved": "Does NOT prove X86_64StoreWorldSem machine-instruction-by-instruction behavioral refinement of the compiled 6,484 B / 14,151 B binaries or Lean-level RFC 8439 ChaCha20-Poly1305 equivalence; pq_tls13_record_handshake.nssa combines precomputed 32 B ML-KEM-1024 + X25519 shared secrets (not online KEM/DH).",
            "signer_custody": "deterministic_harness_signer (in-source test/harness seed, not production HSM custody)"
        }
    });
    let metadata_bytes = serde_json::to_vec(&metadata_json)
        .map_err(|e| ProdStackError::PackNpkg(format!("serialize metadata JSON: {e}")))?;

    let v3_syms = [
        PackV3SymbolInput {
            name: SYM_SQL_V1_EXEC,
            exec_offset: sql_off,
            size_bytes: sql_len,
            stack_bound_bytes: sql_stack_u32,
            isa_profile: IsaProfile::X86_64Avx512Vl,
            spec_id: sql_spec_id,
            target_root: sql_root.as_str(),
            nld1_bytes: sql_nld1.as_slice(),
        },
        PackV3SymbolInput {
            name: SYM_PQ_TLS13_EXEC,
            exec_offset: tls_off,
            size_bytes: tls_len,
            stack_bound_bytes: tls_stack_u32,
            isa_profile: IsaProfile::X86_64Avx512Vl,
            spec_id: tls_spec_id,
            target_root: tls_root.as_str(),
            nld1_bytes: tls_nld1.as_slice(),
        },
    ];

    let (npkg_bytes, _summary) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: false,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &x86_text,
        payload_bytes: &x86_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &v3_syms,
    })
    .map_err(|e| {
        ProdStackError::PackNpkg(format!("pack_npkg_v3 failed ({}): {}", e.code, e.message))
    })?;

    let structural = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        ProdStackError::VerifyNpkg(format!("verify_npkg_v3_structural_bytes failed: {e}"))
    })?;
    let sign_msg = structural.canonical_lms_signing_message_v3();
    let rand_c = *blake3::hash(&sign_msg).as_bytes();
    let lms_signature = signer.sign(0, rand_c, &sign_msg)?;
    let lms_pubkey = signer.public_key()?;

    let expected_statements = consumer_expected_prod_stack_statements()?;
    let replay_start = Instant::now();
    let witness = verify_npkg_v3_with_lms_bound(
        &npkg_bytes,
        &lms_pubkey,
        &lms_signature,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &proof_bundle.base_checkpoint,
        &expected_statements,
    )
    .map_err(|e| ProdStackError::VerifyNpkg(format!("verify_npkg_v3_with_lms_bound failed: {e}")))?;
    let nostd_cic_replay_ms = u64::try_from(replay_start.elapsed().as_millis()).unwrap_or(u64::MAX);

    if witness.status() != NPKG_SPEC_VERIFIED_STATUS
        || !witness.admitted()
        || !witness.spec_verified()
        || !witness.statement_bound()
        || !witness.live_replayed()
    {
        return Err(ProdStackError::VerifyNpkg(format!(
            "unexpected .npkg v3 verdict: status={} admitted={} spec_verified={} bound={} live_replayed={}",
            witness.status(),
            witness.admitted(),
            witness.spec_verified(),
            witness.statement_bound(),
            witness.live_replayed()
        )));
    }

    let npkg_blake3 = hex_encode(blake3::hash(&npkg_bytes).as_bytes());
    Ok(VerifiedProdStackNpkgV3 {
        npkg_bytes,
        npkg_blake3,
        lms_pubkey,
        lms_signature,
        witness,
        nostd_cic_replay_ms,
        sql_v1_kernel: sql_k,
        pq_tls13_kernel: tls_k,
    })
}

/// Slot selector inside the dumb `PROT_NONE`-flanked Zen 5 host trampoline.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GuardedSlot {
    SqlV1 = 0,
    TlsClient = 1,
    TlsServer = 2,
}

impl GuardedSlot {
    pub const fn io_bytes(self) -> usize {
        match self {
            Self::SqlV1 => SQL_V1_IO_BYTES,
            Self::TlsClient | Self::TlsServer => PQ_TLS13_IO_BYTES,
        }
    }
}

/// Persistent dumb `PROT_NONE`-flanked `RX` + `RW` + `16 KiB` `0xA5A5A5A5DEADBEEF` stack-poisoned
/// Zen 5 execution host. Holds ZERO SQL logic and ZERO TLS logic — strictly maps verified `.npkg`
/// v3 machine code onto `PROT_NONE`-flanked `RX` pages and marshals raw `%io` byte frames over
/// stdin/stdout pipes.
pub struct Zen5GuardedHost {
    _work_dir: EphemeralDir,
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    total_calls: u64,
}

impl Zen5GuardedHost {
    /// Launch the guarded Zen 5 host strictly from a live-admitted [`VerifiedProdStackNpkgV3`].
    pub fn from_verified_npkg_v3(
        verified: &VerifiedProdStackNpkgV3,
    ) -> Result<Self, ProdStackError> {
        if !verified.witness().admitted()
            || !verified.witness().spec_verified()
            || !verified.witness().statement_bound()
        {
            return Err(ProdStackError::VerifyNpkg(
                "refusing to map non-admitted .npkg v3 container".to_string(),
            ));
        }
        Self::launch_raw(
            &verified.sql_v1_kernel().x86_text_bytes,
            &verified.pq_tls13_kernel().x86_text_bytes,
        )
    }

    fn launch_raw(sql_bytes: &[u8], tls_bytes: &[u8]) -> Result<Self, ProdStackError> {
        let compiler = probe_c_compiler()?;
        let work_dir = EphemeralDir::new("zen5_host")?;

        let asm_path = work_dir.path().join("nssa_abi.S");
        let c_path = work_dir.path().join("prod_stack_trampoline.c");
        let bin_path = work_dir.path().join("prod_stack_trampoline");
        let sql_bin = work_dir.path().join("sql_v1.bin");
        let tls_bin = work_dir.path().join("pq_tls13.bin");

        fs::write(&asm_path, TRAMPOLINE_ASM)
            .map_err(|e| ProdStackError::Io(format!("write trampoline asm: {e}")))?;
        fs::write(&c_path, PROD_STACK_TRAMPOLINE_C)
            .map_err(|e| ProdStackError::Io(format!("write trampoline C: {e}")))?;
        fs::write(&sql_bin, sql_bytes)
            .map_err(|e| ProdStackError::Io(format!("write sql_v1.bin: {e}")))?;
        fs::write(&tls_bin, tls_bytes)
            .map_err(|e| ProdStackError::Io(format!("write pq_tls13.bin: {e}")))?;

        let compile_out = Command::new(&compiler)
            .args(["-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-o"])
            .arg(&bin_path)
            .arg(&c_path)
            .arg(&asm_path)
            .output()
            .map_err(|e| {
                ProdStackError::Toolchain(format!("invoke C compiler `{compiler}`: {e}"))
            })?;
        if !compile_out.status.success() {
            return Err(ProdStackError::Toolchain(format!(
                "failed to compile Zen 5 guarded trampoline:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&compile_out.stdout),
                String::from_utf8_lossy(&compile_out.stderr)
            )));
        }

        let mut child = Command::new(&bin_path)
            .arg(&sql_bin)
            .arg(sql_bytes.len().to_string())
            .arg(&tls_bin)
            .arg(tls_bytes.len().to_string())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| ProdStackError::HostExec(format!("spawn Zen 5 trampoline: {e}")))?;

        let stdin_pipe = child
            .stdin
            .take()
            .ok_or_else(|| ProdStackError::HostExec("missing trampoline stdin".to_string()))?;
        let stdout_pipe = child
            .stdout
            .take()
            .ok_or_else(|| ProdStackError::HostExec("missing trampoline stdout".to_string()))?;

        Ok(Self {
            _work_dir: work_dir,
            child,
            stdin: BufWriter::new(stdin_pipe),
            stdout: BufReader::new(stdout_pipe),
            total_calls: 0,
        })
    }

    pub const fn total_calls(&self) -> u64 {
        self.total_calls
    }

    /// Invoke one `.nssa` operation on `slot` with raw `%io` input prefix (`in_bytes`) and read
    /// back `(rax, out_bytes[0..out_read_len))`.
    pub fn invoke(
        &mut self,
        slot: GuardedSlot,
        op: i64,
        arg: i64,
        in_offset: usize,
        in_bytes: &[u8],
        out_offset: usize,
        out_len: usize,
    ) -> Result<(i64, Vec<u8>), ProdStackError> {
        let cap = slot.io_bytes();
        let in_end = in_offset
            .checked_add(in_bytes.len())
            .ok_or_else(|| ProdStackError::HostExec("in_offset + in_bytes overflow".to_string()))?;
        let out_end = out_offset
            .checked_add(out_len)
            .ok_or_else(|| ProdStackError::HostExec("out_offset + out_len overflow".to_string()))?;
        if in_end > cap || out_end > cap {
            return Err(ProdStackError::HostExec(format!(
                "io slice exceeds slot {:?} capacity {cap}",
                slot
            )));
        }

        // Request frame: [slot:u32][in_off:u32][in_len:u32][out_off:u32][out_len:u32][op:i64][arg:i64][in_bytes]
        let mut hdr = [0u8; 36];
        hdr[0..4].copy_from_slice(&(slot as u32).to_le_bytes());
        hdr[4..8].copy_from_slice(&(in_offset as u32).to_le_bytes());
        hdr[8..12].copy_from_slice(&(in_bytes.len() as u32).to_le_bytes());
        hdr[12..16].copy_from_slice(&(out_offset as u32).to_le_bytes());
        hdr[16..20].copy_from_slice(&(out_len as u32).to_le_bytes());
        hdr[20..28].copy_from_slice(&op.to_le_bytes());
        hdr[28..36].copy_from_slice(&arg.to_le_bytes());

        self.stdin
            .write_all(&hdr)
            .map_err(|e| ProdStackError::HostExec(format!("write req header: {e}")))?;
        if !in_bytes.is_empty() {
            self.stdin
                .write_all(in_bytes)
                .map_err(|e| ProdStackError::HostExec(format!("write req payload: {e}")))?;
        }
        self.stdin
            .flush()
            .map_err(|e| ProdStackError::HostExec(format!("flush req: {e}")))?;

        // Response frame: [rc:i64][clobber:u64][out_bytes]
        let mut resp_hdr = [0u8; 16];
        self.stdout
            .read_exact(&mut resp_hdr)
            .map_err(|e| ProdStackError::HostExec(format!("read resp header: {e}")))?;
        let rc = i64::from_le_bytes([
            resp_hdr[0],
            resp_hdr[1],
            resp_hdr[2],
            resp_hdr[3],
            resp_hdr[4],
            resp_hdr[5],
            resp_hdr[6],
            resp_hdr[7],
        ]);
        let clobber = u64::from_le_bytes([
            resp_hdr[8],
            resp_hdr[9],
            resp_hdr[10],
            resp_hdr[11],
            resp_hdr[12],
            resp_hdr[13],
            resp_hdr[14],
            resp_hdr[15],
        ]);
        if clobber != 0 {
            return Err(ProdStackError::HostExec(format!(
                "SysV ABI callee-saved register clobber detected: mask=0x{clobber:x}"
            )));
        }

        let mut out = vec![0u8; out_len];
        if out_len > 0 {
            self.stdout
                .read_exact(&mut out)
                .map_err(|e| ProdStackError::HostExec(format!("read resp payload: {e}")))?;
        }
        self.total_calls = self.total_calls.saturating_add(1);
        Ok((rc, out))
    }

    /// Pre-fill `%io[offset..offset+bytes.len())` (used to verify fail-closed plaintext wipe on
    /// `bad_record_mac` without leaving stale sentinel bytes behind!).
    pub fn write_io_sentinel(
        &mut self,
        slot: GuardedSlot,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ProdStackError> {
        // Special host control slot `0xFFFF_0000 | slot` ONLY copies bytes into `%io` without calling `.nssa`.
        let cap = slot.io_bytes();
        let end = offset
            .checked_add(bytes.len())
            .ok_or_else(|| ProdStackError::HostExec("sentinel offset overflow".to_string()))?;
        if end > cap {
            return Err(ProdStackError::HostExec("sentinel out of bounds".to_string()));
        }
        let mut hdr = [0u8; 36];
        hdr[0..4].copy_from_slice(&(0xFFFF_0000u32 | (slot as u32)).to_le_bytes());
        hdr[4..8].copy_from_slice(&(offset as u32).to_le_bytes());
        hdr[8..12].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
        self.stdin
            .write_all(&hdr)
            .map_err(|e| ProdStackError::HostExec(format!("write sentinel hdr: {e}")))?;
        if !bytes.is_empty() {
            self.stdin
                .write_all(bytes)
                .map_err(|e| ProdStackError::HostExec(format!("write sentinel payload: {e}")))?;
        }
        self.stdin
            .flush()
            .map_err(|e| ProdStackError::HostExec(format!("flush sentinel: {e}")))?;
        let mut ack = [0u8; 16];
        self.stdout
            .read_exact(&mut ack)
            .map_err(|e| ProdStackError::HostExec(format!("read sentinel ack: {e}")))?;
        Ok(())
    }
}

impl Drop for Zen5GuardedHost {
    fn drop(&mut self) {
        let _ = self.stdin.flush();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// System V AMD64 ABI trampoline with 16 KiB `0xA5A5A5A5DEADBEEF` stack poisoning and
/// 6-callee-saved GPR + `%rsp` canary verification before & after every `.nssa` call.
const TRAMPOLINE_ASM: &str = r#"
.text
.p2align 4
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

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -16384(%rsp), %r11
    movq $2048, %rbx
.Lprod_stack_poison:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lprod_stack_poison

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
    movq 0(%rsp), %r11
    movq %rcx, 40(%r11)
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

/// Ultra-thin dumb `PROT_NONE` memory-mapper & pipe invoker (ZERO SQL logic, ZERO TLS logic).
const PROD_STACK_TRAMPOLINE_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define SQL_WORLD_BYTES 262144U
#define SQL_IO_BYTES     32768U
#define TLS_WORLD_BYTES   4096U
#define TLS_IO_BYTES      4096U

typedef struct {
    void *fn;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
    uint64_t clobber;
} NssaCallArgs;

extern int64_t call_nssa4_abi_checked(NssaCallArgs *args);

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} GuardBuf;

static GuardBuf guard_alloc(size_t exact_bytes) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t payload_sz = ((exact_bytes + page - 1U) / page) * page;
    if (payload_sz < page) payload_sz = page;
    size_t total_sz = payload_sz + 2U * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *payload = base + page;
    if (mprotect(payload, payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    memset(payload, 0, payload_sz);
    GuardBuf g = { base, payload, total_sz, payload_sz };
    return g;
}

static void guard_free(GuardBuf g) {
    munmap(g.base, g.total_sz);
}

static GuardBuf load_exec_checked(const char *path, size_t expected_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n <= 0 || (size_t)n != expected_len) {
        fprintf(stderr, "code size mismatch for %s\n", path);
        fclose(f);
        exit(42);
    }
    GuardBuf g = guard_alloc(expected_len);
    if (fread(g.payload, 1, expected_len, f) != expected_len) { perror("fread"); fclose(f); exit(2); }
    fclose(f);
    if (mprotect(g.payload, g.payload_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    return g;
}

static int read_exact_all(uint8_t *dst, size_t n) {
    size_t got = 0;
    while (got < n) {
        size_t r = fread(dst + got, 1, n - got, stdin);
        if (r == 0) return 0;
        got += r;
    }
    return 1;
}

static void write_exact_all(const uint8_t *src, size_t n) {
    if (n == 0) return;
    if (fwrite(src, 1, n, stdout) != n) { perror("fwrite"); exit(2); }
}

static uint32_t le32(const uint8_t *p) {
    uint32_t v = 0;
    memcpy(&v, p, 4);
    return v;
}

static int64_t lei64(const uint8_t *p) {
    int64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: %s <sql.bin> <sql_len> <tls.bin> <tls_len>\n", argv[0]);
        return 2;
    }
    size_t sql_len = (size_t)strtoull(argv[2], NULL, 10);
    size_t tls_len = (size_t)strtoull(argv[4], NULL, 10);

    GuardBuf g_sql_code = load_exec_checked(argv[1], sql_len);
    GuardBuf g_tls_code = load_exec_checked(argv[3], tls_len);

    GuardBuf worlds[3] = {
        guard_alloc(SQL_WORLD_BYTES),
        guard_alloc(TLS_WORLD_BYTES),
        guard_alloc(TLS_WORLD_BYTES)
    };
    GuardBuf ios[3] = {
        guard_alloc(SQL_IO_BYTES),
        guard_alloc(TLS_IO_BYTES),
        guard_alloc(TLS_IO_BYTES)
    };
    size_t io_caps[3] = { SQL_IO_BYTES, TLS_IO_BYTES, TLS_IO_BYTES };
    void *fns[3] = { g_sql_code.payload, g_tls_code.payload, g_tls_code.payload };

    uint8_t hdr[36];
    while (read_exact_all(hdr, 36)) {
        uint32_t raw_slot = le32(hdr + 0);
        uint32_t in_off   = le32(hdr + 4);
        uint32_t in_len   = le32(hdr + 8);
        uint32_t out_off  = le32(hdr + 12);
        uint32_t out_len  = le32(hdr + 16);
        int64_t  op       = lei64(hdr + 20);
        int64_t  arg      = lei64(hdr + 28);

        int sentinel_only = ((raw_slot & 0xFFFF0000U) == 0xFFFF0000U);
        uint32_t slot = raw_slot & 0xFFFFU;
        if (slot >= 3U) { fprintf(stderr, "invalid slot %u\n", slot); return 4; }
        size_t cap = io_caps[slot];
        if ((size_t)in_off + (size_t)in_len > cap || (size_t)out_off + (size_t)out_len > cap) {
            fprintf(stderr, "io bounds error\n");
            return 5;
        }
        if (in_len > 0U && !read_exact_all(ios[slot].payload + in_off, in_len)) {
            return 6;
        }

        uint8_t resp[16];
        memset(resp, 0, sizeof(resp));
        if (!sentinel_only) {
            NssaCallArgs args;
            args.fn      = fns[slot];
            args.a0      = (uint64_t)(uintptr_t)worlds[slot].payload;
            args.a1      = (uint64_t)(uintptr_t)ios[slot].payload;
            args.a2      = (uint64_t)op;
            args.a3      = (uint64_t)arg;
            args.clobber = 0;
            int64_t rc = call_nssa4_abi_checked(&args);
            memcpy(resp + 0, &rc, 8);
            memcpy(resp + 8, &args.clobber, 8);
        }
        write_exact_all(resp, 16);
        if (!sentinel_only && out_len > 0U) {
            write_exact_all(ios[slot].payload + out_off, out_len);
        }
        fflush(stdout);
    }

    for (int i = 0; i < 3; i++) {
        guard_free(ios[i]);
        guard_free(worlds[i]);
    }
    guard_free(g_tls_code);
    guard_free(g_sql_code);
    return 0;
}
"#;
