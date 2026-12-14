#![forbid(unsafe_code)]
//! Subprocess boundary adapter bridging `AdmissionVerifierPort` to `noble-witness-check`.
//!
//! Supports two active live-replayed subprocess verification modes and one quarantined mode:
//! 1. `SubprocessNpkgVerifier` (`verify-npkg --require-replayed`) — DEFAULT container mode (Available)
//! 2. `SubprocessPackageSoVerifier` (`verify-package-so --require-replayed`) (Available)
//! 3. `SubprocessWitnessVerifier` (`verify-option-b-export --live-replay`) — QUARANTINED / UNAVAILABLE
//!    (unconditionally fails closed with `E_STORE_OPTION_B_ADAPTER_QUARANTINED` until consumer-owned
//!    certification lands in Steps 3/5/6).
//!
//! Strictly enforces Invariant #1 (Consumer-Owned Statement & Receipt Binding) and
//! Invariant #15 (Commit-Bound Receipts & Honest Labels):
//! - NEVER fabricates `status: "verified"` or `independent_kernel_verified: true`.
//! - ALWAYS invokes `noble-witness-check` across an explicit OS process boundary for active modes.
//! - Rejects `verified_static_unreplayed`, `format_validated_unreplayed`,
//!   `offline_symbol_receipts_format_validated`, `admitted: false`, `live_replayed: false`,
//!   `unverified_text_bytes > 0`, `wx_clean: false`, non-zero exit status, duplicate JSON keys,
//!   or mismatched `npkg_blake3` / `artifact_blake3` / `so_blake3` / `abi_id` fail-closed.

use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use serde::Deserialize;

use crate::core::{
    reject_duplicate_json_keys, AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort,
    Blake3Hex32, ContractId, ImplBundle, SpecId,
};
use crate::fs_slot::{
    read_regular_file_nofollow, reject_symlink_in_path, resolve_out_dir_path,
    verify_existing_dir_no_symlinks, write_new_nofollow_temp_mode, ReadRegularFileError,
};

static NEXT_STAGING_SEQ: AtomicU64 = AtomicU64::new(1);

/// Deterministic pinned `proven_step_bound` used in `verify-package-so` mode, where
/// `noble-witness-check` proves ELF/symbol integrity and LMS-signed `static_stack_bound_bytes`
/// rather than a per-call step bound (never trusts untrusted `bundle.claimed_step_bound()`).
pub const PACKAGE_SO_PINNED_STEP_BOUND: u64 = u64::MAX;

/// Deterministic pinned `proven_step_bound` used in `verify-npkg` mode (never trusts untrusted
/// `bundle.claimed_step_bound()` to force downgrade hot-swaps).
pub const NPKG_PINNED_STEP_BOUND: u64 = u64::MAX;

/// Canonical `.npkg` page alignment requirement for `exec_text_off`.
const NPKG_PAGE_SIZE: u64 = 4096;

/// Expected JSON schema emitted by `noble-witness-check verify-npkg`.
pub const NPKG_WITNESS_SCHEMA: &str = "noble-witness-check-npkg/v1";

/// Canonical fail-closed rejection code emitted by the quarantined Option B store adapter.
pub const OPTION_B_ADAPTER_QUARANTINE_CODE: &str = "E_STORE_OPTION_B_ADAPTER_QUARANTINED";

/// Canonical diagnostic reason explaining why the Option B store adapter is quarantined.
pub const OPTION_B_ADAPTER_QUARANTINE_REASON: &str =
    "Option B store adapter is quarantined until consumer-owned certification lands in Steps 3/5/6";

/// Explicit closed availability state for a store verification adapter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AdapterAvailability {
    /// Adapter is active and may admit live-replayed verified artifacts.
    Available,
    /// Adapter is quarantined and unconditionally refuses admission fail-closed.
    Quarantined {
        code: &'static str,
        reason: &'static str,
    },
}

impl AdapterAvailability {
    /// Returns `true` iff this adapter is currently active and available for admission.
    pub const fn is_available(self) -> bool {
        match self {
            Self::Available => true,
            Self::Quarantined { .. } => false,
        }
    }

    /// Returns `true` iff this adapter is quarantined and unconditionally fails closed.
    pub const fn is_quarantined(self) -> bool {
        match self {
            Self::Available => false,
            Self::Quarantined { .. } => true,
        }
    }
}

/// Hard cap on stdout bytes read from a `noble-witness-check` subprocess (1 MiB).
pub const MAX_WITNESS_STDOUT_BYTES: usize = 1024 * 1024;
/// Hard cap on stderr bytes read from a `noble-witness-check` subprocess (256 KiB).
pub const MAX_WITNESS_STDERR_BYTES: usize = 256 * 1024;
/// Hard cap on LMS-signed manifest bytes read in `verify-package-so` mode (256 KiB).
const MAX_PACKAGE_SO_MANIFEST_BYTES: usize = 256 * 1024;
/// Hard cap on `--pubkey-json` file bytes read in `verify-npkg` mode (16 KiB).
const MAX_NPKG_PUBKEY_JSON_BYTES: usize = 16 * 1024;

/// Configuration for invoking out-of-tree `noble-witness-check verify-option-b-export --live-replay`.
#[derive(Debug, Clone)]
pub struct WitnessCheckConfig {
    pub binary_path: PathBuf,
    pub manifest_path: PathBuf,
    pub lms_pubkey_hex: String,
    pub target_theorem: String,
    pub artifact_def: String,
    pub candidate_ssa_blake3: String,
    pub expected_prop_merkle: String,
    pub lean_bin: Option<PathBuf>,
    pub timeout_ms: u64,
    pub staging_dir: PathBuf,
}

/// Configuration for invoking out-of-tree `noble-witness-check verify-package-so --require-replayed`.
#[derive(Debug, Clone)]
pub struct PackageSoWitnessConfig {
    pub binary_path: PathBuf,
    pub manifest_path: PathBuf,
    pub lms_pubkey_hex: String,
    pub symbol_receipts_path: PathBuf,
    pub symbol_exports_dir: PathBuf,
    pub lean_bin: Option<PathBuf>,
    pub nanoda_bin: Option<PathBuf>,
    pub con_ron_bin: Option<PathBuf>,
    pub leanchecker_paranoid_bin: Option<PathBuf>,
    pub timeout_ms: u64,
    pub staging_dir: PathBuf,
}

/// Closed pubkey source for `noble-witness-check verify-npkg`.
#[derive(Debug, Clone)]
pub enum NpkgPubkeySource {
    /// Path to a JSON file containing `"lms_pubkey_hex"` / `"pubkey_hex"` / `"public_key_hex"`.
    PubkeyJson(PathBuf),
    /// Direct hex-encoded SP 800-208 LMS public key passed via `--pubkey-hex`.
    PubkeyHex(String),
    /// No trusted pubkey configured — fails closed on any verification attempt.
    Unconfigured,
}

/// Configuration for invoking out-of-tree `noble-witness-check verify-npkg --require-replayed`.
#[derive(Debug, Clone)]
pub struct NpkgWitnessConfig {
    pub binary_path: PathBuf,
    pub pubkey: NpkgPubkeySource,
    pub manifest_path: Option<PathBuf>,
    pub symbol_receipts_path: Option<PathBuf>,
    pub symbol_exports_dir: Option<PathBuf>,
    pub lean_bin: Option<PathBuf>,
    pub nanoda_bin: Option<PathBuf>,
    pub con_ron_bin: Option<PathBuf>,
    pub leanchecker_paranoid_bin: Option<PathBuf>,
    pub timeout_ms: u64,
    pub staging_dir: PathBuf,
}

/// Untrusted JSON output wire struct parsed from `noble-witness-check verify-npkg` stdout.
/// Not a proof witness type; validated immediately with zero `..` wildcards and discarded.
#[derive(Debug, Deserialize)]
struct NpkgStdoutWire {
    schema: String,
    status: String,
    verification_depth: Option<String>,
    admitted: bool,
    verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    unverified_text_bytes: u64,
    wx_clean: bool,
    npkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    so_blake3: String,
    exec_text_blake3: String,
    exec_text_off: u64,
    exec_text_len: u64,
    exported_symbol_count: usize,
    verified_symbol_count: usize,
    symbols: Option<serde_json::Value>,
    symbol_receipts: Option<serde_json::Value>,
    static_stack_bound_bytes: Option<u64>,
}

/// Untrusted JSON nested `symbol_receipts` summary parsed from `verify-package-so` stdout.
/// `live_replayed` is mandatory (`bool`, zero `Option` bypass).
#[derive(Debug, Deserialize)]
struct PackageSoSymbolReceiptsWire {
    exported_symbol_count: usize,
    verified_symbol_count: usize,
    all_exported_symbols_bound: bool,
    live_replayed: bool,
    bundle_blake3: Option<String>,
}

/// Untrusted JSON output wire struct parsed from `noble-witness-check verify-package-so` stdout.
/// `spec_id`, `contract_id`, `abi_id`, and `symbol_receipts` are all mandatory (zero `Option` bypass).
#[derive(Debug, Deserialize)]
struct PackageSoStdoutWire {
    status: String,
    verification_depth: Option<String>,
    admitted: bool,
    verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    unverified_text_bytes: u64,
    wx_clean: bool,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    so_blake3: String,
    static_stack_bound_bytes: Option<u64>,
    verification_mode: Option<String>,
    symbol_receipts: PackageSoSymbolReceiptsWire,
}

/// Minimal field subset extracted from the LMS-signed package manifest BEFORE handing
/// an immutable staged copy of those exact bytes to `noble-witness-check verify-package-so`.
#[derive(Debug, Deserialize)]
struct PackageSoManifestStackWire {
    static_stack_bound_bytes: u64,
}

struct BoundedSubprocessOutput {
    exit_code: Option<i32>,
    stdout: Vec<u8>,
}

/// Minimal explicit `PATH` supplied to scrubbed verifier subprocesses after `env_clear()`.
const MINIMAL_SUBPROCESS_PATH: &str = "/run/current-system/sw/bin:/usr/bin:/bin";
const SUBPROCESS_POLL_INTERVAL_MS: u64 = 10;

#[derive(Debug)]
enum SubprocessRunError {
    Spawn(String),
    TimedOut(u64),
    OutputTooLarge { actual: usize, max: usize },
    Io(String),
}

fn read_bounded_stream<R: std::io::Read>(mut reader: R, max_bytes: usize) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    let cap = (max_bytes as u64).saturating_add(1);
    reader
        .by_ref()
        .take(cap)
        .read_to_end(&mut buf)
        .map_err(|e| format!("read subprocess pipe: {e}"))?;
    Ok(buf)
}

fn run_bounded_subprocess(
    cmd: &mut Command,
    timeout_ms: u64,
) -> Result<BoundedSubprocessOutput, SubprocessRunError> {
    cmd.env_clear();
    cmd.env("PATH", MINIMAL_SUBPROCESS_PATH);
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = cmd
        .spawn()
        .map_err(|e| SubprocessRunError::Spawn(e.to_string()))?;

    let stdout_pipe = child
        .stdout
        .take()
        .ok_or_else(|| SubprocessRunError::Io("missing piped stdout".to_string()))?;
    let stderr_pipe = child
        .stderr
        .take()
        .ok_or_else(|| SubprocessRunError::Io("missing piped stderr".to_string()))?;

    let out_handle = std::thread::spawn(move || read_bounded_stream(stdout_pipe, MAX_WITNESS_STDOUT_BYTES));
    let err_handle = std::thread::spawn(move || read_bounded_stream(stderr_pipe, MAX_WITNESS_STDERR_BYTES));

    let effective_timeout_ms = timeout_ms.max(1);
    let max_polls = effective_timeout_ms
        .saturating_add(SUBPROCESS_POLL_INTERVAL_MS.saturating_sub(1))
        / SUBPROCESS_POLL_INTERVAL_MS;
    let mut polls_elapsed = 0u64;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if polls_elapsed >= max_polls {
                    match child.kill() {
                        Ok(()) | Err(_) => {}
                    }
                    match child.wait() {
                        Ok(_) | Err(_) => {}
                    }
                    match out_handle.join() {
                        Ok(_) | Err(_) => {}
                    }
                    match err_handle.join() {
                        Ok(_) | Err(_) => {}
                    }
                    return Err(SubprocessRunError::TimedOut(effective_timeout_ms));
                }
                std::thread::sleep(Duration::from_millis(SUBPROCESS_POLL_INTERVAL_MS));
                polls_elapsed = polls_elapsed.saturating_add(1);
            }
            Err(e) => {
                match child.kill() {
                    Ok(()) | Err(_) => {}
                }
                match child.wait() {
                    Ok(_) | Err(_) => {}
                }
                match out_handle.join() {
                    Ok(_) | Err(_) => {}
                }
                match err_handle.join() {
                    Ok(_) | Err(_) => {}
                }
                return Err(SubprocessRunError::Io(format!("try_wait failed: {e}")));
            }
        }
    };

    let stdout = out_handle
        .join()
        .map_err(|_| SubprocessRunError::Io("stdout reader thread panicked".to_string()))?
        .map_err(SubprocessRunError::Io)?;
    let _stderr = err_handle
        .join()
        .map_err(|_| SubprocessRunError::Io("stderr reader thread panicked".to_string()))?
        .map_err(SubprocessRunError::Io)?;

    if stdout.len() > MAX_WITNESS_STDOUT_BYTES {
        return Err(SubprocessRunError::OutputTooLarge {
            actual: stdout.len(),
            max: MAX_WITNESS_STDOUT_BYTES,
        });
    }

    Ok(BoundedSubprocessOutput {
        exit_code: status.code(),
        stdout,
    })
}

fn reject_subprocess_error(err: SubprocessRunError, label: &str) -> AdmissionVerdict {
    match err {
        SubprocessRunError::Spawn(msg) => AdmissionVerdict::Rejected {
            code: "E_WITNESS_SPAWN".to_string(),
            reason: format!("failed invoking {label}: {msg}"),
        },
        SubprocessRunError::TimedOut(ms) => AdmissionVerdict::Rejected {
            code: "E_WITNESS_TIMEOUT".to_string(),
            reason: format!("{label} exceeded wall-clock timeout ({ms} ms)"),
        },
        SubprocessRunError::OutputTooLarge { actual, max } => AdmissionVerdict::Rejected {
            code: "E_WITNESS_OUTPUT_TOO_LARGE".to_string(),
            reason: format!("{label} stdout exceeded cap ({actual} > {max} bytes)"),
        },
        SubprocessRunError::Io(msg) => AdmissionVerdict::Rejected {
            code: "E_WITNESS_IO".to_string(),
            reason: format!("{label} subprocess I/O failed: {msg}"),
        },
    }
}

fn quarantined_option_b_verdict() -> AdmissionVerdict {
    AdmissionVerdict::Rejected {
        code: OPTION_B_ADAPTER_QUARANTINE_CODE.to_string(),
        reason: OPTION_B_ADAPTER_QUARANTINE_REASON.to_string(),
    }
}

/// QUARANTINED subprocess verifier handle for `noble-witness-check verify-option-b-export --live-replay`.
///
/// Unconditionally fails closed with [`OPTION_B_ADAPTER_QUARANTINE_CODE`] and never returns
/// `AdmissionVerdict::Verified`, because:
/// - Its legacy success path trusted the candidate bundle's own `abi_id`, `claimed_step_bound`,
///   and `claimed_stack_bytes` without binding spec/contract/ISA labels to the checked theorem.
/// - Real `noble-witness-check verify-option-b-export --live-replay` emits `statement_replayed`
///   with `admitted: false`.
///
/// Remains quarantined until consumer-owned certification lands in Steps 3/5/6.
#[derive(Debug, Clone)]
pub struct SubprocessWitnessVerifier {
    config: WitnessCheckConfig,
}

impl SubprocessWitnessVerifier {
    pub fn new(config: WitnessCheckConfig) -> Self {
        Self { config }
    }

    /// Explicit static availability status for callers and diagnostics.
    pub const fn availability() -> AdapterAvailability {
        AdapterAvailability::Quarantined {
            code: OPTION_B_ADAPTER_QUARANTINE_CODE,
            reason: OPTION_B_ADAPTER_QUARANTINE_REASON,
        }
    }

    /// Explicit instance availability status for callers holding a verifier handle.
    pub const fn status(&self) -> AdapterAvailability {
        Self::availability()
    }

    /// Inspect stored configuration (diagnostics only; never executed while quarantined).
    pub const fn config(&self) -> &WitnessCheckConfig {
        &self.config
    }
}

/// Real subprocess verifier calling `noble-witness-check verify-package-so --require-replayed`.
#[derive(Debug, Clone)]
pub struct SubprocessPackageSoVerifier {
    config: PackageSoWitnessConfig,
}

impl SubprocessPackageSoVerifier {
    pub fn new(config: PackageSoWitnessConfig) -> Self {
        Self { config }
    }

    /// Explicit static availability status for callers and diagnostics.
    pub const fn availability() -> AdapterAvailability {
        AdapterAvailability::Available
    }

    /// Explicit instance availability status for callers holding a verifier handle.
    pub const fn status(&self) -> AdapterAvailability {
        Self::availability()
    }
}

/// Real subprocess verifier calling `noble-witness-check verify-npkg --require-replayed`.
/// Default verification mode for `.npkg` single-file proof-carrying containers.
#[derive(Debug, Clone)]
pub struct SubprocessNpkgVerifier {
    config: NpkgWitnessConfig,
}

impl SubprocessNpkgVerifier {
    pub fn new(config: NpkgWitnessConfig) -> Self {
        Self { config }
    }

    /// Explicit static availability status for callers and diagnostics.
    pub const fn availability() -> AdapterAvailability {
        AdapterAvailability::Available
    }

    /// Explicit instance availability status for callers holding a verifier handle.
    pub const fn status(&self) -> AdapterAvailability {
        Self::availability()
    }
}

fn prepare_staging_dir(dir: &Path) -> Result<PathBuf, String> {
    let resolved = resolve_out_dir_path(dir).map_err(|e| e.to_string())?;
    reject_symlink_in_path(&resolved, true).map_err(|e| e.to_string())?;
    fs::create_dir_all(&resolved)
        .map_err(|e| format!("failed creating staging dir `{}`: {e}", resolved.display()))?;
    verify_existing_dir_no_symlinks(&resolved).map_err(|e| e.to_string())?;
    Ok(resolved)
}

fn cleanup_staged_file(path: &Path) -> Result<(), String> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("failed removing staged file `{}`: {e}", path.display())),
    }
}

/// Quarantined Option B subprocess stdout parser.
///
/// Unconditionally fails closed with [`OPTION_B_ADAPTER_QUARANTINE_CODE`] and NEVER
/// returns `AdmissionVerdict::Verified`, even when supplied synthetic success JSON.
pub fn parse_witness_check_output(
    _exit_code: Option<i32>,
    _stdout: &[u8],
    _bundle: &ImplBundle,
) -> AdmissionVerdict {
    quarantined_option_b_verdict()
}

/// Strictly validate exit code + stdout JSON from `noble-witness-check verify-package-so --require-replayed`
/// and bind the verdict to `bundle` AND the checker-verified LMS-signed `verified_manifest_stack_bytes`.
///
/// Never trusts untrusted `bundle.claimed_step_bound()` or `bundle.claimed_stack_bytes()` to stamp
/// `AdmissionReceipt`: binds `proven_stack_bytes = verified_manifest_stack_bytes` and pins
/// `proven_step_bound = PACKAGE_SO_PINNED_STEP_BOUND`.
pub fn parse_package_so_witness_output(
    exit_code: Option<i32>,
    stdout: &[u8],
    bundle: &ImplBundle,
    verified_manifest_stack_bytes: u64,
) -> AdmissionVerdict {
    if exit_code != Some(0) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NONZERO_EXIT".to_string(),
            reason: format!("noble-witness-check verify-package-so exited with {:?}", exit_code),
        };
    }

    if let Err(err) = reject_duplicate_json_keys(stdout) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_JSON_STRUCTURE".to_string(),
            reason: err.to_string(),
        };
    }

    let parsed: PackageSoStdoutWire = match serde_json::from_slice(stdout) {
        Ok(v) => v,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_JSON_PARSE".to_string(),
                reason: format!("failed to parse verify-package-so JSON: {err}"),
            };
        }
    };

    let PackageSoStdoutWire {
        status,
        verification_depth,
        admitted,
        verified,
        live_replayed,
        independent_kernel_verified,
        unverified_text_bytes,
        wx_clean,
        spec_id,
        contract_id,
        abi_id,
        so_blake3,
        static_stack_bound_bytes,
        verification_mode,
        symbol_receipts,
    } = parsed;

    if status == "offline_symbol_receipts_format_validated"
        || status == "format_validated_unreplayed"
    {
        return AdmissionVerdict::Rejected {
            code: "E_UNREPLAYED_STATUS".to_string(),
            reason: format!("offline/unreplayed status `{status}` cannot be admitted"),
        };
    }

    if status != "verified_live_replayed"
        || verification_depth.as_deref() != Some("spec_verified")
        || !admitted
        || !verified
        || !live_replayed
        || !independent_kernel_verified
    {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NOT_ADMITTED".to_string(),
            reason: format!(
                "verify-package-so did not grant live-replayed admission (status={status}, admitted={admitted}, verified={verified}, live_replayed={live_replayed}, independent_kernel_verified={independent_kernel_verified})"
            ),
        };
    }

    if unverified_text_bytes != 0 {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_UNVERIFIED_TEXT_BYTES".to_string(),
            reason: format!(
                "verify-package-so reported non-zero unverified_text_bytes={unverified_text_bytes}"
            ),
        };
    }

    if !wx_clean {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_WX_VIOLATION".to_string(),
            reason: "verify-package-so reported wx_clean=false".to_string(),
        };
    }

    let checked_so_hash = match Blake3Hex32::parse_hex(&so_blake3) {
        Ok(h) => h,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_BAD_ARTIFACT_HASH".to_string(),
                reason: err.to_string(),
            };
        }
    };

    if &checked_so_hash != bundle.artifact_blake3() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SO_HASH_MISMATCH".to_string(),
            reason: format!(
                "checker so_blake3 `{}` != bundle artifact_blake3 `{}`",
                checked_so_hash.to_hex(),
                bundle.artifact_blake3().to_hex()
            ),
        };
    }

    let checked_spec = match SpecId::parse_hex(&spec_id) {
        Ok(s) => s,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_SPEC_MISMATCH".to_string(),
                reason: format!("invalid checker spec_id `{spec_id}`: {err}"),
            };
        }
    };
    if &checked_spec != bundle.spec_id() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SPEC_MISMATCH".to_string(),
            reason: format!(
                "checker spec_id `{}` != bundle spec_id `{}`",
                checked_spec.to_hex(),
                bundle.spec_id().to_hex()
            ),
        };
    }

    let checked_contract = match ContractId::parse_hex(&contract_id) {
        Ok(c) => c,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_CONTRACT_MISMATCH".to_string(),
                reason: format!("invalid checker contract_id `{contract_id}`: {err}"),
            };
        }
    };
    if &checked_contract != bundle.contract_id() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_CONTRACT_MISMATCH".to_string(),
            reason: format!(
                "checker contract_id `{}` != bundle contract_id `{}`",
                checked_contract.to_hex(),
                bundle.contract_id().to_hex()
            ),
        };
    }

    let checked_abi = match AbiId::parse_hex(&abi_id) {
        Ok(a) => a,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_ABI_MISMATCH".to_string(),
                reason: format!("invalid checker abi_id `{abi_id}`: {err}"),
            };
        }
    };
    if &checked_abi != bundle.abi_id() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_ABI_MISMATCH".to_string(),
            reason: format!(
                "checker abi_id `{}` != bundle abi_id `{}`",
                checked_abi.to_hex(),
                bundle.abi_id().to_hex()
            ),
        };
    }

    let PackageSoSymbolReceiptsWire {
        exported_symbol_count,
        verified_symbol_count,
        all_exported_symbols_bound,
        live_replayed: sr_live_replayed,
        bundle_blake3: sr_bundle_blake3,
    } = symbol_receipts;

    if !all_exported_symbols_bound
        || exported_symbol_count == 0
        || exported_symbol_count != verified_symbol_count
        || !sr_live_replayed
    {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE".to_string(),
            reason: format!(
                "symbol_receipts not fully bound & live replayed (bound={all_exported_symbols_bound}, exported={exported_symbol_count}, verified={verified_symbol_count}, sr_live_replayed={sr_live_replayed})"
            ),
        };
    }

    if let Some(stdout_stack) = static_stack_bound_bytes {
        if stdout_stack != verified_manifest_stack_bytes {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_STACK_BOUND_MISMATCH".to_string(),
                reason: format!(
                    "checker static_stack_bound_bytes ({stdout_stack}) != verified manifest stack bound ({verified_manifest_stack_bytes})"
                ),
            };
        }
    }

    if bundle.claimed_stack_bytes() < verified_manifest_stack_bytes {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_STACK_CLAIM_BELOW_PROVEN".to_string(),
            reason: format!(
                "bundle claimed_stack_bytes ({}) is below verified manifest static_stack_bound_bytes ({verified_manifest_stack_bytes})",
                bundle.claimed_stack_bytes()
            ),
        };
    }

    let mode_str = verification_mode.unwrap_or_else(|| "live_option_b_dual_kernel_replayed".to_string());
    let sr_b3 = sr_bundle_blake3.unwrap_or_else(|| "unreported".to_string());
    let summary = format!(
        "noble-witness-check:verify-package-so:{mode_str}:syms={verified_symbol_count}/{exported_symbol_count}:stack={verified_manifest_stack_bytes}:bundle={sr_b3}"
    );

    AdmissionVerdict::Verified(AdmissionReceipt::from_live_verified_verdict(
        checked_abi,
        checked_so_hash,
        bundle.bundle_blake3().clone(),
        PACKAGE_SO_PINNED_STEP_BOUND,
        verified_manifest_stack_bytes,
        summary,
    ))
}

fn max_stack_from_npkg_symbols(symbols: &Option<serde_json::Value>) -> Option<u64> {
    let arr = symbols.as_ref()?.as_array()?;
    let mut max_stack: Option<u64> = None;
    for entry in arr {
        let stack = entry
            .get("stack_bound_bytes")
            .and_then(serde_json::Value::as_u64)
            .or_else(|| entry.get("stack_bound").and_then(serde_json::Value::as_u64));
        if let Some(s) = stack {
            max_stack = Some(match max_stack {
                Some(prev) => prev.max(s),
                None => s,
            });
        }
    }
    max_stack
}

/// Strictly validate exit code + stdout JSON from `noble-witness-check verify-npkg --require-replayed`
/// and bind the verdict to `bundle`.
///
/// Exhaustively destructures `NpkgStdoutWire` with ZERO `..` wildcards and requires:
/// - `schema == "noble-witness-check-npkg/v1"`
/// - `status == "verified_live_replayed"`, `admitted == true`, `verified == true`,
///   `live_replayed == true`, `independent_kernel_verified == true`
/// - `unverified_text_bytes == 0`, `wx_clean == true`
/// - `npkg_blake3 == bundle.artifact_blake3()` (exact staged `.npkg` bytes digest)
/// - `spec_id == bundle.spec_id()`, `contract_id == bundle.contract_id()`, `abi_id == bundle.abi_id()`
/// - `exported_symbol_count > 0 && exported_symbol_count == verified_symbol_count`
pub fn parse_npkg_witness_output(
    exit_code: Option<i32>,
    stdout: &[u8],
    bundle: &ImplBundle,
) -> AdmissionVerdict {
    if exit_code != Some(0) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NONZERO_EXIT".to_string(),
            reason: format!("noble-witness-check verify-npkg exited with {:?}", exit_code),
        };
    }

    if let Err(err) = reject_duplicate_json_keys(stdout) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_JSON_STRUCTURE".to_string(),
            reason: err.to_string(),
        };
    }

    let parsed: NpkgStdoutWire = match serde_json::from_slice(stdout) {
        Ok(v) => v,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_JSON_PARSE".to_string(),
                reason: format!("failed to parse verify-npkg JSON: {err}"),
            };
        }
    };

    let NpkgStdoutWire {
        schema,
        status,
        verification_depth,
        admitted,
        verified,
        live_replayed,
        independent_kernel_verified,
        unverified_text_bytes,
        wx_clean,
        npkg_blake3,
        header_blake3,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        so_blake3,
        exec_text_blake3,
        exec_text_off,
        exec_text_len,
        exported_symbol_count,
        verified_symbol_count,
        symbols,
        symbol_receipts,
        static_stack_bound_bytes,
    } = parsed;

    if schema != NPKG_WITNESS_SCHEMA {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_BAD_SCHEMA".to_string(),
            reason: format!(
                "verify-npkg schema `{schema}` != expected `{NPKG_WITNESS_SCHEMA}`"
            ),
        };
    }

    if status == "verified_static_unreplayed"
        || status == "offline_symbol_receipts_format_validated"
        || status == "format_validated_unreplayed"
    {
        return AdmissionVerdict::Rejected {
            code: "E_UNREPLAYED_STATUS".to_string(),
            reason: format!("static/unreplayed status `{status}` cannot be admitted"),
        };
    }

    if status != "verified_live_replayed"
        || verification_depth.as_deref() != Some("spec_verified")
        || !admitted
        || !verified
        || !live_replayed
        || !independent_kernel_verified
    {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NOT_ADMITTED".to_string(),
            reason: format!(
                "verify-npkg did not grant live-replayed admission (status={status}, admitted={admitted}, verified={verified}, live_replayed={live_replayed}, independent_kernel_verified={independent_kernel_verified})"
            ),
        };
    }

    if unverified_text_bytes != 0 {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_UNVERIFIED_TEXT_BYTES".to_string(),
            reason: format!(
                "verify-npkg reported non-zero unverified_text_bytes={unverified_text_bytes}"
            ),
        };
    }

    if !wx_clean {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_WX_VIOLATION".to_string(),
            reason: "verify-npkg reported wx_clean=false".to_string(),
        };
    }

    let checked_npkg_hash = match Blake3Hex32::parse_hex(&npkg_blake3) {
        Ok(h) => h,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_BAD_ARTIFACT_HASH".to_string(),
                reason: format!("invalid npkg_blake3 `{npkg_blake3}`: {err}"),
            };
        }
    };

    if &checked_npkg_hash != bundle.artifact_blake3() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NPKG_HASH_MISMATCH".to_string(),
            reason: format!(
                "checker npkg_blake3 `{}` != bundle artifact_blake3 `{}`",
                checked_npkg_hash.to_hex(),
                bundle.artifact_blake3().to_hex()
            ),
        };
    }

    let checked_header = match Blake3Hex32::parse_hex(&header_blake3) {
        Ok(h) => h,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_BAD_ARTIFACT_HASH".to_string(),
                reason: format!("invalid header_blake3 `{header_blake3}`: {err}"),
            };
        }
    };
    let checked_art = match Blake3Hex32::parse_hex(&artifact_blake3) {
        Ok(h) => h,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_BAD_ARTIFACT_HASH".to_string(),
                reason: format!("invalid artifact_blake3 `{artifact_blake3}`: {err}"),
            };
        }
    };
    let checked_so = match Blake3Hex32::parse_hex(&so_blake3) {
        Ok(h) => h,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_BAD_ARTIFACT_HASH".to_string(),
                reason: format!("invalid so_blake3 `{so_blake3}`: {err}"),
            };
        }
    };
    let checked_exec_text = match Blake3Hex32::parse_hex(&exec_text_blake3) {
        Ok(h) => h,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_BAD_ARTIFACT_HASH".to_string(),
                reason: format!("invalid exec_text_blake3 `{exec_text_blake3}`: {err}"),
            };
        }
    };

    let checked_spec = match SpecId::parse_hex(&spec_id) {
        Ok(s) => s,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_SPEC_MISMATCH".to_string(),
                reason: format!("invalid checker spec_id `{spec_id}`: {err}"),
            };
        }
    };
    if &checked_spec != bundle.spec_id() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SPEC_MISMATCH".to_string(),
            reason: format!(
                "checker spec_id `{}` != bundle spec_id `{}`",
                checked_spec.to_hex(),
                bundle.spec_id().to_hex()
            ),
        };
    }

    let checked_contract = match ContractId::parse_hex(&contract_id) {
        Ok(c) => c,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_CONTRACT_MISMATCH".to_string(),
                reason: format!("invalid checker contract_id `{contract_id}`: {err}"),
            };
        }
    };
    if &checked_contract != bundle.contract_id() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_CONTRACT_MISMATCH".to_string(),
            reason: format!(
                "checker contract_id `{}` != bundle contract_id `{}`",
                checked_contract.to_hex(),
                bundle.contract_id().to_hex()
            ),
        };
    }

    let checked_abi = match AbiId::parse_hex(&abi_id) {
        Ok(a) => a,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_ABI_MISMATCH".to_string(),
                reason: format!("invalid checker abi_id `{abi_id}`: {err}"),
            };
        }
    };
    if &checked_abi != bundle.abi_id() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_ABI_MISMATCH".to_string(),
            reason: format!(
                "checker abi_id `{}` != bundle abi_id `{}`",
                checked_abi.to_hex(),
                bundle.abi_id().to_hex()
            ),
        };
    }

    if exec_text_len == 0 || (exec_text_off & (NPKG_PAGE_SIZE.saturating_sub(1))) != 0 {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NPKG_LAYOUT".to_string(),
            reason: format!(
                "verify-npkg reported invalid exec_text layout (off={exec_text_off}, len={exec_text_len})"
            ),
        };
    }

    if exported_symbol_count == 0 || exported_symbol_count != verified_symbol_count {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE".to_string(),
            reason: format!(
                "verify-npkg symbol coverage incomplete (exported={exported_symbol_count}, verified={verified_symbol_count})"
            ),
        };
    }

    let complete = symbol_receipts.as_ref().is_some_and(|sr| {
        sr["live_replayed"] == true && sr["all_exported_symbols_bound"] == true
            && sr["exported_symbol_count"] == exported_symbol_count
            && sr["verified_symbol_count"] == exported_symbol_count
    });
    if !complete {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE".to_string(),
            reason: "verify-npkg requires a matching complete replayed symbol summary".to_string(),
        };
    }

    let verified_stack = static_stack_bound_bytes.or_else(|| max_stack_from_npkg_symbols(&symbols));
    let proven_stack_bytes = match verified_stack {
        Some(proved) => {
            if bundle.claimed_stack_bytes() < proved {
                return AdmissionVerdict::Rejected {
                    code: "E_WITNESS_STACK_CLAIM_BELOW_PROVEN".to_string(),
                    reason: format!(
                        "bundle claimed_stack_bytes ({}) is below verify-npkg proven stack bound ({proved})",
                        bundle.claimed_stack_bytes()
                    ),
                };
            }
            proved
        }
        None => return AdmissionVerdict::Rejected {
            code: "E_WITNESS_STACK_MISSING".to_string(),
            reason: "missing checker stack bound".to_string(),
        },
    };

    let summary = format!(
        "noble-witness-check:verify-npkg:syms={verified_symbol_count}/{exported_symbol_count}:hdr={}:art={}:so={}:exec={}:off={exec_text_off}:len={exec_text_len}",
        checked_header.to_hex(),
        checked_art.to_hex(),
        checked_so.to_hex(),
        checked_exec_text.to_hex(),
    );

    AdmissionVerdict::Verified(AdmissionReceipt::from_live_verified_verdict(
        checked_abi,
        checked_npkg_hash,
        bundle.bundle_blake3().clone(),
        NPKG_PINNED_STEP_BOUND,
        proven_stack_bytes,
        summary,
    ))
}

impl AdmissionVerifierPort for SubprocessWitnessVerifier {
    fn verify_bundle(&self, _bundle: &ImplBundle) -> AdmissionVerdict {
        quarantined_option_b_verdict()
    }
}

impl AdmissionVerifierPort for SubprocessPackageSoVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        let staging_dir = match prepare_staging_dir(&self.config.staging_dir) {
            Ok(d) => d,
            Err(reason) => {
                return AdmissionVerdict::Rejected {
                    code: "E_STAGING_DIR".to_string(),
                    reason,
                };
            }
        };

        // Read the LMS-signed manifest ONCE into memory (zero TOCTOU), extract
        // `static_stack_bound_bytes`, and stage those exact bytes for `noble-witness-check`
        // to cryptographically verify its LMS signature against.
        let manifest_bytes = match read_regular_file_nofollow(
            &self.config.manifest_path,
            MAX_PACKAGE_SO_MANIFEST_BYTES,
        ) {
            Ok(bytes) => bytes,
            Err(ReadRegularFileError::SymlinkAttack(msg)) => {
                return AdmissionVerdict::Rejected {
                    code: "E_WITNESS_MANIFEST_SYMLINK".to_string(),
                    reason: msg,
                };
            }
            Err(ReadRegularFileError::Other) => {
                return AdmissionVerdict::Rejected {
                    code: "E_WITNESS_MANIFEST_READ".to_string(),
                    reason: format!(
                        "failed reading package-so manifest `{}`",
                        self.config.manifest_path.display()
                    ),
                };
            }
        };
        if let Err(err) = reject_duplicate_json_keys(&manifest_bytes) {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_MANIFEST_JSON".to_string(),
                reason: err.to_string(),
            };
        }
        let manifest_stack: PackageSoManifestStackWire = match serde_json::from_slice(&manifest_bytes) {
            Ok(m) => m,
            Err(err) => {
                return AdmissionVerdict::Rejected {
                    code: "E_WITNESS_MANIFEST_JSON".to_string(),
                    reason: format!("package-so manifest missing static_stack_bound_bytes: {err}"),
                };
            }
        };
        let verified_manifest_stack_bytes = manifest_stack.static_stack_bound_bytes;

        let seq = NEXT_STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
        let so_path = staging_dir.join(format!(
            "candidate-{}-{}-{seq}.so",
            std::process::id(),
            bundle.bundle_blake3().to_hex()
        ));
        let staged_manifest_path = staging_dir.join(format!(
            "candidate-{}-{}-{seq}.manifest.json",
            std::process::id(),
            bundle.bundle_blake3().to_hex()
        ));

        if let Err(reason) = write_new_nofollow_temp_mode(&so_path, bundle.artifact_bytes(), None) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_WRITE".to_string(),
                reason,
            };
        }
        if let Err(reason) =
            write_new_nofollow_temp_mode(&staged_manifest_path, &manifest_bytes, None)
        {
            match cleanup_staged_file(&so_path) {
                Ok(()) | Err(_) => {}
            }
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_WRITE".to_string(),
                reason,
            };
        }

        let mut cmd = Command::new(&self.config.binary_path);
        cmd.arg("verify-package-so")
            .arg("--so")
            .arg(&so_path)
            .arg("--manifest")
            .arg(&staged_manifest_path)
            .arg("--lms-pubkey-hex")
            .arg(&self.config.lms_pubkey_hex)
            .arg("--symbol-receipts")
            .arg(&self.config.symbol_receipts_path)
            .arg("--symbol-exports-dir")
            .arg(&self.config.symbol_exports_dir)
            .arg("--require-replayed")
            .arg("--timeout-ms")
            .arg(self.config.timeout_ms.to_string());

        if let Some(lean_bin) = &self.config.lean_bin {
            cmd.arg("--lean-bin").arg(lean_bin);
        }
        if let Some(nanoda_bin) = &self.config.nanoda_bin {
            cmd.arg("--nanoda-bin").arg(nanoda_bin);
        }
        if let Some(con_ron_bin) = &self.config.con_ron_bin {
            cmd.arg("--con-ron-bin").arg(con_ron_bin);
        }
        if let Some(paranoid_bin) = &self.config.leanchecker_paranoid_bin {
            cmd.arg("--leanchecker-paranoid-bin").arg(paranoid_bin);
        }

        let output_res = run_bounded_subprocess(&mut cmd, self.config.timeout_ms);
        let so_cleanup = cleanup_staged_file(&so_path);
        let manifest_cleanup = cleanup_staged_file(&staged_manifest_path);
        if let Err(cleanup_err) = so_cleanup.and(manifest_cleanup) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_CLEANUP".to_string(),
                reason: cleanup_err,
            };
        }

        match output_res {
            Ok(out) => parse_package_so_witness_output(
                out.exit_code,
                &out.stdout,
                bundle,
                verified_manifest_stack_bytes,
            ),
            Err(err) => reject_subprocess_error(err, "noble-witness-check verify-package-so"),
        }
    }
}

impl AdmissionVerifierPort for SubprocessNpkgVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        let staging_dir = match prepare_staging_dir(&self.config.staging_dir) {
            Ok(d) => d,
            Err(reason) => {
                return AdmissionVerdict::Rejected {
                    code: "E_STAGING_DIR".to_string(),
                    reason,
                };
            }
        };

        let seq = NEXT_STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let b3_hex = bundle.bundle_blake3().to_hex();

        let staged_pubkey_path = match &self.config.pubkey {
            NpkgPubkeySource::Unconfigured => {
                return AdmissionVerdict::Rejected {
                    code: "E_WITNESS_MISSING_PUBKEY".to_string(),
                    reason: "verify-npkg requires --pubkey-json <PATH> or --pubkey-hex <HEX>"
                        .to_string(),
                };
            }
            NpkgPubkeySource::PubkeyHex(_) => None,
            NpkgPubkeySource::PubkeyJson(pk_path) => {
                let pk_bytes =
                    match read_regular_file_nofollow(pk_path, MAX_NPKG_PUBKEY_JSON_BYTES) {
                        Ok(bytes) => bytes,
                        Err(ReadRegularFileError::SymlinkAttack(msg)) => {
                            return AdmissionVerdict::Rejected {
                                code: "E_WITNESS_PUBKEY_SYMLINK".to_string(),
                                reason: msg,
                            };
                        }
                        Err(ReadRegularFileError::Other) => {
                            return AdmissionVerdict::Rejected {
                                code: "E_WITNESS_PUBKEY_READ".to_string(),
                                reason: format!(
                                    "failed reading pubkey JSON `{}`",
                                    pk_path.display()
                                ),
                            };
                        }
                    };
                if let Err(err) = reject_duplicate_json_keys(&pk_bytes) {
                    return AdmissionVerdict::Rejected {
                        code: "E_WITNESS_PUBKEY_JSON".to_string(),
                        reason: err.to_string(),
                    };
                }
                let staged_pk = staging_dir.join(format!("candidate-{pid}-{b3_hex}-{seq}.pubkey.json"));
                if let Err(reason) = write_new_nofollow_temp_mode(&staged_pk, &pk_bytes, None) {
                    return AdmissionVerdict::Rejected {
                        code: "E_STAGING_WRITE".to_string(),
                        reason,
                    };
                }
                Some(staged_pk)
            }
        };

        let npkg_path = staging_dir.join(format!("candidate-{pid}-{b3_hex}-{seq}.npkg"));
        if let Err(reason) = write_new_nofollow_temp_mode(&npkg_path, bundle.artifact_bytes(), None) {
            if let Some(ref pk) = staged_pubkey_path {
                match cleanup_staged_file(pk) {
                    Ok(()) | Err(_) => {}
                }
            }
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_WRITE".to_string(),
                reason,
            };
        }

        let mut cmd = Command::new(&self.config.binary_path);
        cmd.arg("verify-npkg").arg("--npkg").arg(&npkg_path);

        match (&self.config.pubkey, &staged_pubkey_path) {
            (NpkgPubkeySource::PubkeyJson(_), Some(staged_pk)) => {
                cmd.arg("--pubkey-json").arg(staged_pk);
            }
            (NpkgPubkeySource::PubkeyHex(hex), None) => {
                cmd.arg("--pubkey-hex").arg(hex);
            }
            (NpkgPubkeySource::PubkeyJson(_), None)
            | (NpkgPubkeySource::PubkeyHex(_), Some(_))
            | (NpkgPubkeySource::Unconfigured, _) => {
                match cleanup_staged_file(&npkg_path) {
                    Ok(()) | Err(_) => {}
                }
                if let Some(ref pk) = staged_pubkey_path {
                    match cleanup_staged_file(pk) {
                        Ok(()) | Err(_) => {}
                    }
                }
                return AdmissionVerdict::Rejected {
                    code: "E_WITNESS_MISSING_PUBKEY".to_string(),
                    reason: "invalid verify-npkg pubkey configuration".to_string(),
                };
            }
        }

        if let Some(manifest_path) = &self.config.manifest_path {
            cmd.arg("--manifest").arg(manifest_path);
        }
        if let Some(sym_receipts_path) = &self.config.symbol_receipts_path {
            cmd.arg("--symbol-receipts").arg(sym_receipts_path);
        }
        if let Some(sym_exports_dir) = &self.config.symbol_exports_dir {
            cmd.arg("--symbol-exports-dir").arg(sym_exports_dir);
        }
        cmd.arg("--require-replayed")
            .arg("--timeout-ms")
            .arg(self.config.timeout_ms.to_string());

        if let Some(lean_bin) = &self.config.lean_bin {
            cmd.arg("--lean-bin").arg(lean_bin);
        }
        if let Some(nanoda_bin) = &self.config.nanoda_bin {
            cmd.arg("--nanoda-bin").arg(nanoda_bin);
        }
        if let Some(con_ron_bin) = &self.config.con_ron_bin {
            cmd.arg("--con-ron-bin").arg(con_ron_bin);
        }
        if let Some(paranoid_bin) = &self.config.leanchecker_paranoid_bin {
            cmd.arg("--leanchecker-paranoid-bin").arg(paranoid_bin);
        }

        let output_res = run_bounded_subprocess(&mut cmd, self.config.timeout_ms);
        let npkg_cleanup = cleanup_staged_file(&npkg_path);
        let pk_cleanup = match &staged_pubkey_path {
            Some(pk) => cleanup_staged_file(pk),
            None => Ok(()),
        };
        if let Err(cleanup_err) = npkg_cleanup.and(pk_cleanup) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_CLEANUP".to_string(),
                reason: cleanup_err,
            };
        }

        match output_res {
            Ok(out) => parse_npkg_witness_output(out.exit_code, &out.stdout, bundle),
            Err(err) => reject_subprocess_error(err, "noble-witness-check verify-npkg"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{AbiId, ContractId, ImplBundleParams, IsaTarget, SpecId};

    fn sample_bundle() -> ImplBundle {
        ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"spec")),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"contract")),
            abi_id: AbiId::from_digest(Blake3Hex32::of_bytes(b"abi")),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 64,
            claimed_stack_bytes: 32,
            artifact_bytes: vec![0x7f, b'E', b'L', b'F', 0x31, 0xc0, 0xc3],
            witness_payload: "{\"export\":\"ndjson\"}".to_string(),
        })
        .unwrap()
    }

    #[test]
    fn option_b_adapter_reports_quarantined_while_npkg_and_package_so_are_available() {
        assert_eq!(
            SubprocessWitnessVerifier::availability(),
            AdapterAvailability::Quarantined {
                code: OPTION_B_ADAPTER_QUARANTINE_CODE,
                reason: OPTION_B_ADAPTER_QUARANTINE_REASON,
            }
        );
        assert!(SubprocessWitnessVerifier::availability().is_quarantined());
        assert!(!SubprocessWitnessVerifier::availability().is_available());

        assert_eq!(SubprocessNpkgVerifier::availability(), AdapterAvailability::Available);
        assert!(SubprocessNpkgVerifier::availability().is_available());
        assert!(!SubprocessNpkgVerifier::availability().is_quarantined());

        assert_eq!(
            SubprocessPackageSoVerifier::availability(),
            AdapterAvailability::Available
        );
        assert!(SubprocessPackageSoVerifier::availability().is_available());
    }

    #[test]
    fn option_b_parse_rejects_synthetic_verified_json_and_real_statement_replayed() {
        let bundle = sample_bundle();

        // 1. Synthetic "verified" / "admitted: true" JSON MUST be rejected while quarantined!
        let synthetic_ok_json = serde_json::json!({
            "status": "verified",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "artifact_blake3": bundle.artifact_blake3().to_hex(),
            "verification_mode": "triple_kernel_live_replayed",
            "export_blake3": Blake3Hex32::of_bytes(b"exp").to_hex()
        });
        let raw_ok = serde_json::to_vec(&synthetic_ok_json).unwrap();
        assert!(matches!(
            parse_witness_check_output(Some(0), &raw_ok, &bundle),
            AdmissionVerdict::Rejected { ref code, ref reason }
                if code == OPTION_B_ADAPTER_QUARANTINE_CODE
                    && reason == OPTION_B_ADAPTER_QUARANTINE_REASON
        ));

        // 2. Real `verify-option-b-export --live-replay` output (`statement_replayed`, `admitted: false`)
        //    MUST also be rejected fail-closed with the quarantine code!
        let real_statement_replayed = serde_json::json!({
            "status": "statement_replayed",
            "admitted": false,
            "verified": false,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "artifact_blake3": bundle.artifact_blake3().to_hex(),
            "verification_mode": "triple_kernel_live_replayed"
        });
        assert!(matches!(
            parse_witness_check_output(
                Some(0),
                &serde_json::to_vec(&real_statement_replayed).unwrap(),
                &bundle,
            ),
            AdmissionVerdict::Rejected { ref code, .. } if code == OPTION_B_ADAPTER_QUARANTINE_CODE
        ));

        // 3. Unreplayed, nonzero exit, mismatched artifact hash, and duplicate keys ALL fail closed.
        let unreplayed_json = serde_json::json!({
            "status": "format_validated_unreplayed",
            "admitted": false,
            "verified": false,
            "live_replayed": false,
            "independent_kernel_verified": false,
            "artifact_blake3": bundle.artifact_blake3().to_hex()
        });
        assert!(matches!(
            parse_witness_check_output(
                Some(0),
                &serde_json::to_vec(&unreplayed_json).unwrap(),
                &bundle,
            ),
            AdmissionVerdict::Rejected { ref code, .. } if code == OPTION_B_ADAPTER_QUARANTINE_CODE
        ));
        assert!(matches!(
            parse_witness_check_output(Some(1), &raw_ok, &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == OPTION_B_ADAPTER_QUARANTINE_CODE
        ));
    }

    #[cfg(unix)]
    #[test]
    fn option_b_subprocess_verifier_quarantine_blocks_synthetic_success_binary_and_missing_binary() {
        use std::os::unix::fs::PermissionsExt;

        let bundle = sample_bundle();
        let dir = std::env::temp_dir().join(format!(
            "noble-iroh-optb-quarantine-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let marker = dir.join("should-never-execute.marker");
        let mock_bin = dir.join("synthetic-ok-option-b.sh");
        let script = format!(
            "#!/usr/bin/env bash\n\
             touch \"{}\"\n\
             printf '{{\"status\":\"verified\",\"verification_depth\":\"spec_verified\",\"admitted\":true,\"verified\":true,\"live_replayed\":true,\"independent_kernel_verified\":true,\"artifact_blake3\":\"{}\"}}\\n'\n\
             exit 0\n",
            marker.display(),
            bundle.artifact_blake3().to_hex(),
        );
        fs::write(&mock_bin, script).unwrap();
        fs::set_permissions(&mock_bin, fs::Permissions::from_mode(0o755)).unwrap();

        let verifier = SubprocessWitnessVerifier::new(WitnessCheckConfig {
            binary_path: mock_bin,
            manifest_path: dir.join("manifest.json"),
            lms_pubkey_hex: "00".repeat(32),
            target_theorem: "t".to_string(),
            artifact_def: "a".to_string(),
            candidate_ssa_blake3: Blake3Hex32::of_bytes(b"ssa").to_hex(),
            expected_prop_merkle: Blake3Hex32::of_bytes(b"prop").to_hex(),
            lean_bin: None,
            timeout_ms: 5_000,
            staging_dir: dir.join("staging"),
        });
        assert!(verifier.status().is_quarantined());
        assert_eq!(verifier.config().timeout_ms, 5_000);

        let verdict = verifier.verify_bundle(&bundle);
        assert!(
            matches!(
                verdict,
                AdmissionVerdict::Rejected { ref code, ref reason }
                    if code == OPTION_B_ADAPTER_QUARANTINE_CODE
                        && reason == OPTION_B_ADAPTER_QUARANTINE_REASON
            ),
            "quarantined Option B adapter MUST reject even with synthetic-success binary, got {verdict:?}"
        );
        assert!(
            !marker.exists(),
            "quarantined Option B adapter must never spawn the configured subprocess"
        );

        let missing_verifier = SubprocessWitnessVerifier::new(WitnessCheckConfig {
            binary_path: PathBuf::from("nonexistent-noble-witness-check-bin"),
            manifest_path: PathBuf::from("manifest.json"),
            lms_pubkey_hex: "00".repeat(32),
            target_theorem: "t".to_string(),
            artifact_def: "a".to_string(),
            candidate_ssa_blake3: Blake3Hex32::of_bytes(b"ssa").to_hex(),
            expected_prop_merkle: Blake3Hex32::of_bytes(b"prop").to_hex(),
            lean_bin: None,
            timeout_ms: 5_000,
            staging_dir: dir.join("staging-missing"),
        });
        assert!(matches!(
            missing_verifier.verify_bundle(&bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == OPTION_B_ADAPTER_QUARANTINE_CODE
        ));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn package_so_admits_only_verified_live_replayed_all_symbols_bound_zero_unverified() {
        let bundle = sample_bundle();
        let ok_json = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": bundle.spec_id().to_hex(),
            "contract_id": bundle.contract_id().to_hex(),
            "abi_id": bundle.abi_id().to_hex(),
            "so_blake3": bundle.artifact_blake3().to_hex(),
            "verification_mode": "live_option_b_dual_kernel_replayed",
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true,
                "bundle_blake3": Blake3Hex32::of_bytes(b"sym-bundle").to_hex()
            }
        });
        let raw = serde_json::to_vec(&ok_json).unwrap();
        let verdict = parse_package_so_witness_output(Some(0), &raw, &bundle, 32);
        match verdict {
            AdmissionVerdict::Verified(receipt) => {
                assert_eq!(receipt.proven_step_bound(), PACKAGE_SO_PINNED_STEP_BOUND);
                assert_eq!(receipt.proven_stack_bytes(), 32);
            }
            other => panic!("expected verified verdict, got {other:?}"),
        }
    }

    #[test]
    fn package_so_rejects_offline_unreplayed_unverified_text_wx_mismatch_and_dup_keys() {
        let bundle = sample_bundle();
        let art = bundle.artifact_blake3().to_hex();
        let spec = bundle.spec_id().to_hex();
        let contract = bundle.contract_id().to_hex();
        let abi = bundle.abi_id().to_hex();

        let offline = serde_json::json!({
            "status": "offline_symbol_receipts_format_validated",
            "admitted": false,
            "verified": false,
            "live_replayed": false,
            "independent_kernel_verified": false,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": spec,
            "contract_id": contract,
            "abi_id": abi,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": false
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&offline).unwrap(), &bundle, 32),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_UNREPLAYED_STATUS"
        ));

        let not_replayed = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": false,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": spec,
            "contract_id": contract,
            "abi_id": abi,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&not_replayed).unwrap(), &bundle, 32),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_NOT_ADMITTED"
        ));

        let unverified_text = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 16,
            "wx_clean": true,
            "spec_id": spec,
            "contract_id": contract,
            "abi_id": abi,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&unverified_text).unwrap(), &bundle, 32),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_UNVERIFIED_TEXT_BYTES"
        ));

        let wx_bad = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": false,
            "spec_id": spec,
            "contract_id": contract,
            "abi_id": abi,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&wx_bad).unwrap(), &bundle, 32),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_WX_VIOLATION"
        ));

        let wrong_hash = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": spec,
            "contract_id": contract,
            "abi_id": abi,
            "so_blake3": Blake3Hex32::of_bytes(b"different-so").to_hex(),
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&wrong_hash).unwrap(), &bundle, 32),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_SO_HASH_MISMATCH"
        ));

        let partial_syms = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": spec,
            "contract_id": contract,
            "abi_id": abi,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 3,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&partial_syms).unwrap(), &bundle, 32),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE"
        ));

        let dup_raw = format!(
            "{{\"status\":\"rejected\",\"status\":\"verified_live_replayed\",\"admitted\":true,\"verified\":true,\"live_replayed\":true,\"independent_kernel_verified\":true,\"unverified_text_bytes\":0,\"wx_clean\":true,\"spec_id\":\"{spec}\",\"contract_id\":\"{contract}\",\"abi_id\":\"{abi}\",\"so_blake3\":\"{art}\",\"symbol_receipts\":{{\"exported_symbol_count\":1,\"verified_symbol_count\":1,\"all_exported_symbols_bound\":true,\"live_replayed\":true}}}}"
        );
        assert!(matches!(
            parse_package_so_witness_output(Some(0), dup_raw.as_bytes(), &bundle, 32),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_JSON_STRUCTURE"
        ));
    }

    #[test]
    fn package_so_rejects_omitted_or_mismatched_identity_and_prevents_downgrade_hotswap() {
        use crate::core::{InMemorySlotTable, SlotTablePort, SwapOutcome, WorldStoreSyncEngine};

        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"pkg-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"pkg-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"pkg-abi"));

        let new_so = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 500,
            claimed_stack_bytes: 128,
            artifact_bytes: vec![0x7f, b'E', b'L', b'F', 0x02, 0xc3],
            witness_payload: "new".to_string(),
        })
        .unwrap();

        // 1. Omitted abi_id or omitted symbol_receipts.live_replayed MUST fail JSON parse (zero Option bypass!)
        let missing_abi = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": spec_id.to_hex(),
            "contract_id": contract_id.to_hex(),
            "so_blake3": new_so.artifact_blake3().to_hex(),
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&missing_abi).unwrap(), &new_so, 128),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_JSON_PARSE"
        ));

        let missing_sr_replayed = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": spec_id.to_hex(),
            "contract_id": contract_id.to_hex(),
            "abi_id": abi_id.to_hex(),
            "so_blake3": new_so.artifact_blake3().to_hex(),
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&missing_sr_replayed).unwrap(), &new_so, 128),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_JSON_PARSE"
        ));

        // 2. Mismatched spec_id / contract_id / abi_id MUST fail closed!
        let wrong_spec = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": Blake3Hex32::of_bytes(b"other-spec").to_hex(),
            "contract_id": contract_id.to_hex(),
            "abi_id": abi_id.to_hex(),
            "so_blake3": new_so.artifact_blake3().to_hex(),
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&wrong_spec).unwrap(), &new_so, 128),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_SPEC_MISMATCH"
        ));

        // 3. Install verified new_so (verified manifest stack = 128 B).
        let new_ok_json = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": spec_id.to_hex(),
            "contract_id": contract_id.to_hex(),
            "abi_id": abi_id.to_hex(),
            "so_blake3": new_so.artifact_blake3().to_hex(),
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        });
        let new_receipt = match parse_package_so_witness_output(
            Some(0),
            &serde_json::to_vec(&new_ok_json).unwrap(),
            &new_so,
            128,
        ) {
            AdmissionVerdict::Verified(r) => r,
            other => panic!("expected verified new_so, got {other:?}"),
        };
        let mut engine = WorldStoreSyncEngine::new();
        engine.subscribe(abi_id.clone());
        let mut slots = InMemorySlotTable::new();
        assert!(matches!(
            engine.admit_verified_receipt(new_so.clone(), new_receipt, &mut slots).unwrap(),
            SwapOutcome::InstalledInitial { .. }
        ));

        // 4. Byzantine peer wraps older verified .so (manifest stack = 256 B) with
        //    claimed_step_bound = 0, claimed_stack_bytes = 0 -> MUST BE REJECTED fail-closed!
        let downgrade_zero = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 0,
            claimed_stack_bytes: 0,
            artifact_bytes: vec![0x7f, b'E', b'L', b'F', 0x01, 0xc3],
            witness_payload: "old".to_string(),
        })
        .unwrap();
        let old_ok_json = serde_json::json!({
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "spec_id": spec_id.to_hex(),
            "contract_id": contract_id.to_hex(),
            "abi_id": abi_id.to_hex(),
            "so_blake3": downgrade_zero.artifact_blake3().to_hex(),
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&old_ok_json).unwrap(), &downgrade_zero, 256),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_STACK_CLAIM_BELOW_PROVEN"
        ));

        // 5. Even if Byzantine peer sets claimed_stack_bytes = 256 and claimed_step_bound = 0,
        //    proven_step_bound is pinned (u64::MAX) and proven_stack_bytes is 256 (> 128), so
        //    the active slot MUST NOT downgrade!
        let downgrade_step0 = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 0,
            claimed_stack_bytes: 256,
            artifact_bytes: vec![0x7f, b'E', b'L', b'F', 0x01, 0xc3],
            witness_payload: "old".to_string(),
        })
        .unwrap();
        let old_receipt = match parse_package_so_witness_output(
            Some(0),
            &serde_json::to_vec(&old_ok_json).unwrap(),
            &downgrade_step0,
            256,
        ) {
            AdmissionVerdict::Verified(r) => r,
            other => panic!("expected verified old_so, got {other:?}"),
        };
        assert_eq!(old_receipt.proven_step_bound(), PACKAGE_SO_PINNED_STEP_BOUND);
        assert_eq!(old_receipt.proven_stack_bytes(), 256);
        assert!(matches!(
            engine.admit_verified_receipt(downgrade_step0, old_receipt, &mut slots).unwrap(),
            SwapOutcome::RetainedCurrent { .. }
        ));
        assert_eq!(
            slots.current_slot(&abi_id).unwrap().artifact_blake3(),
            new_so.artifact_blake3(),
            "Byzantine peer MUST NOT force downgrade hot-swap via forged claimed_step_bound=0"
        );
    }

    #[cfg(unix)]
    #[test]
    fn subprocess_runner_enforces_env_clear_timeout_and_stdout_cap() {
        use std::os::unix::fs::PermissionsExt;

        let dir = std::env::temp_dir().join(format!(
            "noble-iroh-subproc-hardening-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        // 1. Timeout enforcement: sleeping child killed promptly with E_WITNESS_TIMEOUT.
        let sleep_script = dir.join("hang.sh");
        fs::write(&sleep_script, "#!/usr/bin/env bash\nsleep 5\n").unwrap();
        fs::set_permissions(&sleep_script, fs::Permissions::from_mode(0o755)).unwrap();
        let mut hang_cmd = Command::new(&sleep_script);
        let hang_res = run_bounded_subprocess(&mut hang_cmd, 120);
        assert!(matches!(hang_res, Err(SubprocessRunError::TimedOut(_))));

        // 2. env_clear() enforcement: parent env vars other than PATH are absent.
        let env_script = dir.join("check-env.sh");
        fs::write(&env_script, "#!/usr/bin/env bash\nenv | wc -l\n").unwrap();
        fs::set_permissions(&env_script, fs::Permissions::from_mode(0o755)).unwrap();
        let mut env_cmd = Command::new(&env_script);
        let env_out = run_bounded_subprocess(&mut env_cmd, 5_000).unwrap();
        let line_count: usize = std::str::from_utf8(&env_out.stdout)
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        assert!(
            line_count <= 4,
            "env_clear() should leave only minimal PATH (+ shell baseline), got {line_count} vars"
        );

        // 3. Bounded stdout cap: > 1 MiB output rejected fail-closed with OutputTooLarge.
        let flood_script = dir.join("flood.sh");
        fs::write(
            &flood_script,
            "#!/usr/bin/env bash\nhead -c 1100000 /dev/zero | tr '\\0' 'A'\n",
        )
        .unwrap();
        fs::set_permissions(&flood_script, fs::Permissions::from_mode(0o755)).unwrap();
        let mut flood_cmd = Command::new(&flood_script);
        let flood_res = run_bounded_subprocess(&mut flood_cmd, 5_000);
        assert!(matches!(flood_res, Err(SubprocessRunError::OutputTooLarge { .. })));

        let _ = fs::remove_dir_all(&dir);
    }

    fn make_valid_npkg_verdict_json(bundle: &ImplBundle) -> serde_json::Value {
        serde_json::json!({
            "schema": NPKG_WITNESS_SCHEMA,
            "status": "verified_live_replayed",
            "verification_depth": "spec_verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "npkg_blake3": bundle.artifact_blake3().to_hex(),
            "header_blake3": Blake3Hex32::of_bytes(b"hdr").to_hex(),
            "spec_id": bundle.spec_id().to_hex(),
            "contract_id": bundle.contract_id().to_hex(),
            "abi_id": bundle.abi_id().to_hex(),
            "artifact_blake3": Blake3Hex32::of_bytes(b"art").to_hex(),
            "so_blake3": Blake3Hex32::of_bytes(b"so").to_hex(),
            "exec_text_blake3": Blake3Hex32::of_bytes(b"text").to_hex(),
            "exec_text_off": 4096,
            "exec_text_len": 13864,
            "exported_symbol_count": 9,
            "verified_symbol_count": 9,
            "symbols": [
                { "name": "noble_chacha20_block", "stack_bound_bytes": 32 }
            ],
            "symbol_receipts": {
                "exported_symbol_count": 9,
                "verified_symbol_count": 9,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        })
    }

    #[test]
    fn npkg_admits_only_verified_live_replayed_matching_bundle() {
        let bundle = sample_bundle();
        let ok = make_valid_npkg_verdict_json(&bundle);
        let raw = serde_json::to_vec(&ok).unwrap();
        match parse_npkg_witness_output(Some(0), &raw, &bundle) {
            AdmissionVerdict::Verified(receipt) => {
                assert_eq!(receipt.abi_id(), bundle.abi_id());
                assert_eq!(receipt.artifact_blake3(), bundle.artifact_blake3());
                assert_eq!(receipt.proven_step_bound(), NPKG_PINNED_STEP_BOUND);
                assert_eq!(receipt.proven_stack_bytes(), 32);
            }
            other => panic!("expected verified npkg verdict, got {other:?}"),
        }
    }

    #[test]
    fn no_spec_proof_or_missing_summary_never_installs() {
        let bundle = sample_bundle();
        let good = make_valid_npkg_verdict_json(&bundle);
        for depth in [None, Some("statement_checked"), Some("compilation_verified"), Some("unknown")] {
            let mut v = good.clone();
            v["verification_depth"] = serde_json::json!(depth);
            let raw = serde_json::to_vec(&v).unwrap();
            assert!(matches!(parse_npkg_witness_output(Some(0), &raw, &bundle),
                AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_NOT_ADMITTED"));
        }
        for summary in [serde_json::Value::Null, serde_json::json!({"live_replayed": true})] {
            let mut v = good.clone();
            v["symbol_receipts"] = summary;
            let raw = serde_json::to_vec(&v).unwrap();
            assert!(matches!(parse_npkg_witness_output(Some(0), &raw, &bundle),
                AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE"));
        }
    }

    #[test]
    fn npkg_rejects_static_unreplayed_tamper_schema_and_incomplete_symbols() {
        let bundle = sample_bundle();

        // 1. Static unreplayed -> E_UNREPLAYED_STATUS
        let mut unreplayed = make_valid_npkg_verdict_json(&bundle);
        unreplayed["status"] = serde_json::json!("verified_static_unreplayed");
        unreplayed["live_replayed"] = serde_json::json!(false);
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &serde_json::to_vec(&unreplayed).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_UNREPLAYED_STATUS"
        ));

        // 2. Wrong schema -> E_WITNESS_BAD_SCHEMA
        let mut bad_schema = make_valid_npkg_verdict_json(&bundle);
        bad_schema["schema"] = serde_json::json!("noble-witness-check-npkg/v0");
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &serde_json::to_vec(&bad_schema).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_BAD_SCHEMA"
        ));

        // 3. Mismatched npkg_blake3 (1-bit tamper) -> E_WITNESS_NPKG_HASH_MISMATCH
        let mut bad_hash = make_valid_npkg_verdict_json(&bundle);
        bad_hash["npkg_blake3"] = serde_json::json!(Blake3Hex32::of_bytes(b"tampered").to_hex());
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &serde_json::to_vec(&bad_hash).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_NPKG_HASH_MISMATCH"
        ));

        // 4. Mismatched abi_id -> E_WITNESS_ABI_MISMATCH
        let mut bad_abi = make_valid_npkg_verdict_json(&bundle);
        bad_abi["abi_id"] = serde_json::json!(Blake3Hex32::of_bytes(b"wrong-abi").to_hex());
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &serde_json::to_vec(&bad_abi).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_ABI_MISMATCH"
        ));

        // 5. Non-zero unverified_text_bytes -> E_WITNESS_UNVERIFIED_TEXT_BYTES
        let mut bad_unv = make_valid_npkg_verdict_json(&bundle);
        bad_unv["unverified_text_bytes"] = serde_json::json!(8);
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &serde_json::to_vec(&bad_unv).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_UNVERIFIED_TEXT_BYTES"
        ));

        // 6. wx_clean: false -> E_WITNESS_WX_VIOLATION
        let mut bad_wx = make_valid_npkg_verdict_json(&bundle);
        bad_wx["wx_clean"] = serde_json::json!(false);
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &serde_json::to_vec(&bad_wx).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_WX_VIOLATION"
        ));

        // 7. Partial symbol coverage -> E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE
        let mut partial_syms = make_valid_npkg_verdict_json(&bundle);
        partial_syms["verified_symbol_count"] = serde_json::json!(8);
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &serde_json::to_vec(&partial_syms).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE"
        ));

        // 8. Unaligned exec_text_off -> E_WITNESS_NPKG_LAYOUT
        let mut bad_align = make_valid_npkg_verdict_json(&bundle);
        bad_align["exec_text_off"] = serde_json::json!(4100);
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &serde_json::to_vec(&bad_align).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_NPKG_LAYOUT"
        ));

        // 9. Claimed stack below proven -> E_WITNESS_STACK_CLAIM_BELOW_PROVEN
        let mut high_stack = make_valid_npkg_verdict_json(&bundle);
        high_stack["symbols"] = serde_json::json!([{ "name": "k", "stack_bound_bytes": 256 }]);
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &serde_json::to_vec(&high_stack).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_STACK_CLAIM_BELOW_PROVEN"
        ));

        // 10. Unconfigured pubkey -> E_WITNESS_MISSING_PUBKEY
        let verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
            binary_path: PathBuf::from("noble-witness-check"),
            pubkey: NpkgPubkeySource::Unconfigured,
            manifest_path: None,
            symbol_receipts_path: None,
            symbol_exports_dir: None,
            lean_bin: None,
            nanoda_bin: None,
            con_ron_bin: None,
            leanchecker_paranoid_bin: None,
            timeout_ms: 5_000,
            staging_dir: std::env::temp_dir().join("noble-iroh-npkg-unconf"),
        });
        assert!(matches!(
            verifier.verify_bundle(&bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_MISSING_PUBKEY"
        ));
    }

    #[cfg(unix)]
    #[test]
    fn subprocess_npkg_verifier_live_mock_positive_and_fail_closed_controls() {
        use std::os::unix::fs::PermissionsExt;

        let dir = std::env::temp_dir().join(format!(
            "noble-iroh-npkg-subproc-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let pubkey_path = dir.join("pubkey.json");
        fs::write(&pubkey_path, format!("{{\"lms_pubkey_hex\":\"{}\"}}\n", "aa".repeat(56))).unwrap();

        let valid_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"npkg-spec")),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"npkg-contract")),
            abi_id: AbiId::from_digest(Blake3Hex32::of_bytes(b"npkg-abi")),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 100,
            claimed_stack_bytes: 256,
            artifact_bytes: b"NPKG\x01\x00\x00\x00VALID_LIVE_REPLAY".to_vec(),
            witness_payload: "embedded".to_string(),
        })
        .unwrap();

        let unreplayed_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: valid_bundle.spec_id().clone(),
            contract_id: valid_bundle.contract_id().clone(),
            abi_id: valid_bundle.abi_id().clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 50,
            claimed_stack_bytes: 256,
            artifact_bytes: b"NPKG\x01\x00\x00\x00STATIC_UNREPLAYED".to_vec(),
            witness_payload: "embedded".to_string(),
        })
        .unwrap();

        let tampered_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: valid_bundle.spec_id().clone(),
            contract_id: valid_bundle.contract_id().clone(),
            abi_id: valid_bundle.abi_id().clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 10,
            claimed_stack_bytes: 256,
            artifact_bytes: b"NPKG\x01\x00\x00\x00TAMPERED_1BIT".to_vec(),
            witness_payload: "embedded".to_string(),
        })
        .unwrap();

        let mock_bin = dir.join("mock-verify-npkg.sh");
        let mock_script = format!(
            r#"#!/usr/bin/env bash
set -euo pipefail
SUB="$1"; shift
if [ "$SUB" != "verify-npkg" ]; then echo "unexpected subcommand $SUB" >&2; exit 2; fi
NPKG=""
PK=""
REQ=0
while [ $# -gt 0 ]; do
  case "$1" in
    --npkg) NPKG="$2"; shift 2 ;;
    --pubkey-json) PK="$2"; shift 2 ;;
    --require-replayed) REQ=1; shift 1 ;;
    *) shift 1 ;;
  esac
done
if [ -z "$NPKG" ] || [ -z "$PK" ] || [ "$REQ" -ne 1 ]; then exit 2; fi
if grep -q "VALID_LIVE_REPLAY" "$NPKG"; then
  printf '{{"schema":"noble-witness-check-npkg/v1","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"{valid_b3}","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":13864,"exported_symbol_count":9,"verified_symbol_count":9,"symbols":[{{"name":"noble_chacha20_block","stack_bound_bytes":72}}],"symbol_receipts":{{"exported_symbol_count":9,"verified_symbol_count":9,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n'
  exit 0
fi
if grep -q "STATIC_UNREPLAYED" "$NPKG"; then
  printf '{{"schema":"noble-witness-check-npkg/v1","status":"verified_static_unreplayed","admitted":true,"verified":true,"live_replayed":false,"independent_kernel_verified":false,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"{unrep_b3}","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":13864,"exported_symbol_count":9,"verified_symbol_count":9,"symbols":[],"symbol_receipts":null}}\n'
  exit 0
fi
echo '{{"status":"rejected","verified":false,"error_code":"E_NPKG_EXEC_TEXT_HASH_MISMATCH"}}'
exit 1
"#,
            valid_b3 = valid_bundle.artifact_blake3().to_hex(),
            unrep_b3 = unreplayed_bundle.artifact_blake3().to_hex(),
            hdr = Blake3Hex32::of_bytes(b"hdr").to_hex(),
            spec = valid_bundle.spec_id().to_hex(),
            contract = valid_bundle.contract_id().to_hex(),
            abi = valid_bundle.abi_id().to_hex(),
            art = Blake3Hex32::of_bytes(b"art").to_hex(),
            so = Blake3Hex32::of_bytes(b"so").to_hex(),
            txt = Blake3Hex32::of_bytes(b"txt").to_hex(),
        );
        fs::write(&mock_bin, mock_script).unwrap();
        fs::set_permissions(&mock_bin, fs::Permissions::from_mode(0o755)).unwrap();

        let verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
            binary_path: mock_bin,
            pubkey: NpkgPubkeySource::PubkeyJson(pubkey_path),
            manifest_path: None,
            symbol_receipts_path: None,
            symbol_exports_dir: None,
            lean_bin: None,
            nanoda_bin: None,
            con_ron_bin: None,
            leanchecker_paranoid_bin: None,
            timeout_ms: 5_000,
            staging_dir: dir.join("staging"),
        });

        let live = verifier.verify_bundle(&valid_bundle);
        assert!(matches!(live, AdmissionVerdict::Verified(_)), "{live:?}");
        assert!(matches!(
            verifier.verify_bundle(&unreplayed_bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_UNREPLAYED_STATUS"
        ));
        assert!(matches!(
            verifier.verify_bundle(&tampered_bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_NONZERO_EXIT"
        ));

        let _ = fs::remove_dir_all(&dir);
    }
}
