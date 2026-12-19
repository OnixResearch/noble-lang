#![forbid(unsafe_code)]
//! 100x Content-Addressed Store Fabric (`noble-ca-fabric`).
//!
//! Integrates ALL 5 Content-Addressed Store superpowers end-to-end over live Iroh QUIC,
//! `#![no_std]` `NoStdLeanKernel` `.npkg` v3 CIC replay, 4 KiB Bao-verified streaming,
//! 1,000-tenant shared `PROT_NONE`-flanked `RX` execution on AMD Zen 5 silicon, and
//! NIST SP 800-208 LMS-authenticated policy revocation failover:
//! 1. [`pareto_resolver`]: Call `spec_id`, never package versions — 2-node Iroh QUIC Pareto mesh
//!    auto-upgrading verified `.npkg` v3 implementations with `0` dropped calls.
//! 2. [`proof_memo`]: Global proof-memoized early-cutoff compilation keyed by alpha-normalized
//!    `(spec_id, contract_id, abi_id, semantics_blake3)` (`0-ms` hits, `0` caller re-proofs).
//! 3. [`late_binder`]: `< 4 KB` zero-binary `SpecDagManifest` hardware-adaptive late binding
//!    (`Zen5Avx512` / `X86_64Scalar` / `Wasm32`) over Bao-verified streaming.
//! 4. [`rx_dedup`]: Zero diamond dependency hell + 1,000-tenant shared verified `PROT_NONE`-flanked
//!    `RX` page mapping (`unique_rx_mappings == 1`, `99.9%` code-RAM reduction) on live Zen 5.
//! 5. [`revocation`]: SP 800-208 LMS-signed `PolicyRevocation` broadcast over Iroh QUIC with
//!    fail-closed signature verification (`E_REVOCATION_SIG_INVALID`), `< 1 ms` auto-failover
//!    (`avx512 -> scalar`), and fail-closed `E_NO_ADMITTED_IMPL` when all impls are revoked.

pub mod late_binder;
pub mod pareto_resolver;
pub mod proof_memo;
pub mod revocation;
pub mod rx_dedup;

use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Once};

use noble_sqlite::{
    build_sqlite_npkg_v3_from_repo, build_sqlite_unpkg_from_repo,
    export_sqlite_v3_proof_bundle_from_repo, load_and_verify_npkg_v3_bytes, BuiltSqliteNpkgV3,
    BuiltSqliteUnpkg, SqliteLmsSigner, VerifiedSqliteNpkgV3Handle,
};
use serde::{Deserialize, Serialize};

/// Canonical receipt schema for `noble-ca-fabric run-demo --json`.
pub const CA_FABRIC_RECEIPT_SCHEMA_V1: &str = "noble-ca-fabric-receipt/v1";

/// Stable fail-closed error codes across all 5 CA-Fabric superpowers.
pub const E_UNPKG_NOT_NPKG: &str = noble_pack::unpkg::E_UNPKG_NOT_NPKG;
pub const E_CA_FABRIC_TAMPERED_NPKG: &str = "E_CA_FABRIC_TAMPERED_NPKG";
pub const E_CA_FABRIC_SPEC_ID_MISMATCH: &str = "E_CA_FABRIC_SPEC_ID_MISMATCH";
pub const E_CA_FABRIC_CONTRACT_OR_ABI_MISMATCH: &str = "E_CA_FABRIC_CONTRACT_OR_ABI_MISMATCH";
pub const E_CA_FABRIC_PARETO_REGRESSION: &str = "E_CA_FABRIC_PARETO_REGRESSION";
pub const E_CA_FABRIC_UNSUPPORTED_ISA: &str = "E_CA_FABRIC_UNSUPPORTED_ISA";
pub const E_CA_FABRIC_STACK_EXCEEDED: &str = "E_CA_FABRIC_STACK_EXCEEDED";
pub const E_CA_FABRIC_MANIFEST_OVERSIZED: &str = "E_CA_FABRIC_MANIFEST_OVERSIZED";
pub const E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN: &str = "E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN";
pub const E_BAO_ROOT_MISMATCH: &str = noble_iroh_store::bao_stream_verify::E_BAO_ROOT_MISMATCH;
pub const E_REVOCATION_SIG_INVALID: &str = "E_REVOCATION_SIG_INVALID";
pub const E_NO_ADMITTED_IMPL: &str = "E_NO_ADMITTED_IMPL";
pub const E_RX_EXEC_MISMATCH: &str = "E_RX_EXEC_MISMATCH";
pub const E_RX_CLOBBER: &str = "E_RX_CLOBBER";
pub const E_CA_FABRIC_QUIC: &str = "E_CA_FABRIC_QUIC";
pub const E_CA_FABRIC_TOOLCHAIN: &str = "E_CA_FABRIC_TOOLCHAIN";
pub const E_CA_FABRIC_IO: &str = "E_CA_FABRIC_IO";
pub const E_CA_FABRIC_INVALID_INPUT: &str = "E_CA_FABRIC_INVALID_INPUT";

static TOOLCHAIN_INIT: Once = Once::new();
static EPHEMERAL_SEQ: AtomicU64 = AtomicU64::new(1);

/// Closed, structured error type with explicit stable error codes (zero silent fallbacks).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaFabricError {
    code: String,
    message: String,
}

impl CaFabricError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for CaFabricError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for CaFabricError {}

/// RAII temporary directory under `std::env::temp_dir()`, automatically cleaned on drop.
pub struct EphemeralWorkDir {
    path: PathBuf,
}

impl EphemeralWorkDir {
    pub fn new(label: &str) -> Result<Self, CaFabricError> {
        let seq = EPHEMERAL_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-ca-fabric-{label}-{pid}-{seq}"));
        if path.exists() {
            let _ = fs::remove_dir_all(&path);
        }
        fs::create_dir_all(&path).map_err(|e| {
            CaFabricError::new(
                E_CA_FABRIC_IO,
                format!("failed creating tempdir `{}`: {e}", path.display()),
            )
        })?;
        Ok(Self { path })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for EphemeralWorkDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Normalize optional `NOBLE_LEAN_BIN` / `NOBLE_LEANEXPORT_BIN` env vars into `NOBLE_LEAN_BIN_DIR`
/// without ever hardcoding host-local store paths.
pub fn normalize_toolchain_env() {
    TOOLCHAIN_INIT.call_once(|| {
        if std::env::var_os("NOBLE_LEAN_BIN_DIR").is_none() {
            if let Ok(lean_bin) = std::env::var("NOBLE_LEAN_BIN") {
                let trimmed = lean_bin.trim();
                if !trimmed.is_empty() {
                    if let Some(parent) = Path::new(trimmed).parent() {
                        if !parent.as_os_str().is_empty() {
                            std::env::set_var("NOBLE_LEAN_BIN_DIR", parent);
                        }
                    }
                }
            } else if let Ok(le_bin) = std::env::var("NOBLE_LEANEXPORT_BIN") {
                let trimmed = le_bin.trim();
                if !trimmed.is_empty() {
                    if let Some(parent) = Path::new(trimmed).parent() {
                        if !parent.as_os_str().is_empty() {
                            std::env::set_var("NOBLE_LEAN_BIN_DIR", parent);
                        }
                    }
                }
            }
        }
    });
}

/// Resolve repository root from `CARGO_MANIFEST_DIR` (`tools/noble-ca-fabric`).
pub fn default_repo_root() -> Result<PathBuf, CaFabricError> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_IO, format!("resolve repo root: {e}")))
}

/// Discover a working C11 compiler strictly via env vars (`NOBLE_CLANG`, `CC`) or `PATH`.
pub fn probe_c_compiler() -> Result<String, CaFabricError> {
    let mut candidates: Vec<String> = Vec::new();
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                candidates.push(trimmed.to_string());
            }
        }
    }
    for name in ["clang", "cc", "gcc"] {
        candidates.push(name.to_string());
    }
    for cand in candidates {
        if let Ok(out) = Command::new(&cand).arg("--version").output() {
            if out.status.success() {
                return Ok(cand);
            }
        }
    }
    Err(CaFabricError::new(
        E_CA_FABRIC_TOOLCHAIN,
        "no working C11 compiler found in NOBLE_CLANG, CC, or PATH (clang/cc/gcc)",
    ))
}

/// Live verified `.npkg` v3 + `.unpkg` bootstrap bundle shared across all 5 superpowers.
pub struct CaFabricBootstrap {
    pub repo_root: PathBuf,
    pub built_npkg: Arc<BuiltSqliteNpkgV3>,
    pub verified_handle: VerifiedSqliteNpkgV3Handle,
    pub built_unpkg: BuiltSqliteUnpkg,
    pub signer: SqliteLmsSigner,
}

impl CaFabricBootstrap {
    /// Export the real Lean 4.35 `NLD1` proof bundle, build the real SP 800-208 LMS-signed
    /// `.npkg` v3 container, replay it live via `#![no_std]` `NoStdLeanKernel`, and build the
    /// real `.unpkg` negative control.
    pub fn bootstrap_from_repo(repo_root: &Path) -> Result<Self, CaFabricError> {
        normalize_toolchain_env();
        let proof_bundle = export_sqlite_v3_proof_bundle_from_repo(repo_root)
            .map_err(|e| CaFabricError::new(e.code(), format!("export proof bundle: {e}")))?;
        let signer = SqliteLmsSigner::sqlite_release_signer();
        let built_npkg = build_sqlite_npkg_v3_from_repo(repo_root, Some(proof_bundle), &signer)
            .map_err(|e| CaFabricError::new(e.code(), format!("build .npkg v3: {e}")))?;
        let verified_handle = load_and_verify_npkg_v3_bytes(
            &built_npkg.npkg_bytes,
            &built_npkg.lms_pubkey,
            &built_npkg.lms_signature,
            &built_npkg.proof_bundle.base_checkpoint,
            None,
        )
        .map_err(|e| CaFabricError::new(e.code(), format!("live NoStdLeanKernel replay: {e}")))?;
        if !verified_handle.admitted()
            || !verified_handle.spec_verified()
            || !verified_handle.statement_bound()
            || !verified_handle.witness().live_replayed()
        {
            return Err(CaFabricError::new(
                E_CA_FABRIC_TAMPERED_NPKG,
                "bootstrapped .npkg v3 failed required NoStdLeanKernel replay flags",
            ));
        }
        let built_unpkg = build_sqlite_unpkg_from_repo(repo_root)
            .map_err(|e| CaFabricError::new(e.code(), format!("build .unpkg control: {e}")))?;
        Ok(Self {
            repo_root: repo_root.to_path_buf(),
            built_npkg: Arc::new(built_npkg),
            verified_handle,
            built_unpkg,
            signer,
        })
    }

    /// Convenience helper using canonical repo root discovery.
    pub fn bootstrap_default() -> Result<Self, CaFabricError> {
        let root = default_repo_root()?;
        Self::bootstrap_from_repo(&root)
    }
}

/// BLAKE3-sealed E2E receipt (`noble-ca-fabric-receipt/v1`) summarizing all 5 CA superpowers.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CaFabricDemoReceipt {
    pub schema: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub npkg_v3_blake3: String,
    pub npkg_v3_nostd_cic_replay_ms: u64,
    pub superpower1_pareto_mesh: pareto_resolver::ParetoMeshDemoReport,
    pub superpower2_proof_memo: proof_memo::ProofMemoDemoReport,
    pub superpower3_late_binder: late_binder::LateBinderDemoReport,
    pub superpower4_rx_dedup: rx_dedup::RxDedupDemoReport,
    pub superpower5_revocation: revocation::RevocationDemoReport,
    pub receipt_blake3: String,
}

impl CaFabricDemoReceipt {
    /// Compute canonical BLAKE3 digest over all receipt fields (ZERO `..` wildcards).
    pub fn compute_canonical_blake3(&self) -> Result<String, CaFabricError> {
        let Self {
            schema,
            spec_id,
            contract_id,
            abi_id,
            npkg_v3_blake3,
            npkg_v3_nostd_cic_replay_ms,
            superpower1_pareto_mesh,
            superpower2_proof_memo,
            superpower3_late_binder,
            superpower4_rx_dedup,
            superpower5_revocation,
            receipt_blake3: _,
        } = self;

        #[derive(Serialize)]
        struct CanonicalBody<'a> {
            schema: &'a str,
            spec_id: &'a str,
            contract_id: &'a str,
            abi_id: &'a str,
            npkg_v3_blake3: &'a str,
            npkg_v3_nostd_cic_replay_ms: u64,
            superpower1_pareto_mesh: &'a pareto_resolver::ParetoMeshDemoReport,
            superpower2_proof_memo: &'a proof_memo::ProofMemoDemoReport,
            superpower3_late_binder: &'a late_binder::LateBinderDemoReport,
            superpower4_rx_dedup: &'a rx_dedup::RxDedupDemoReport,
            superpower5_revocation: &'a revocation::RevocationDemoReport,
        }

        let body = CanonicalBody {
            schema,
            spec_id,
            contract_id,
            abi_id,
            npkg_v3_blake3,
            npkg_v3_nostd_cic_replay_ms: *npkg_v3_nostd_cic_replay_ms,
            superpower1_pareto_mesh,
            superpower2_proof_memo,
            superpower3_late_binder,
            superpower4_rx_dedup,
            superpower5_revocation,
        };
        let bytes = serde_json::to_vec(&body).map_err(|e| {
            CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                format!("serialize receipt canonical body: {e}"),
            )
        })?;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-ca-fabric-receipt/v1\0");
        h.update(&bytes);
        Ok(hex::encode(h.finalize().as_bytes()))
    }
}

/// Run all 5 Content-Addressed Store Fabric superpowers live end-to-end and return a
/// BLAKE3-sealed [`CaFabricDemoReceipt`].
pub async fn run_full_ca_fabric_demo(
    boot: &CaFabricBootstrap,
) -> Result<CaFabricDemoReceipt, CaFabricError> {
    let sp1 = pareto_resolver::run_pareto_mesh_demo(boot).await?;
    let sp2 = proof_memo::run_proof_memo_demo(boot)?;
    let sp3 = late_binder::run_late_binder_demo(boot)?;
    let sp4 = rx_dedup::run_rx_dedup_demo(boot)?;
    let sp5 = revocation::run_revocation_failover_demo(boot).await?;

    let mut receipt = CaFabricDemoReceipt {
        schema: CA_FABRIC_RECEIPT_SCHEMA_V1.to_string(),
        spec_id: boot.verified_handle.spec_id().to_string(),
        contract_id: boot.verified_handle.contract_id().to_string(),
        abi_id: boot.verified_handle.abi_id().to_string(),
        npkg_v3_blake3: boot.verified_handle.npkg_blake3().to_string(),
        npkg_v3_nostd_cic_replay_ms: boot.verified_handle.nostd_cic_replay_ms(),
        superpower1_pareto_mesh: sp1,
        superpower2_proof_memo: sp2,
        superpower3_late_binder: sp3,
        superpower4_rx_dedup: sp4,
        superpower5_revocation: sp5,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = receipt.compute_canonical_blake3()?;
    Ok(receipt)
}
