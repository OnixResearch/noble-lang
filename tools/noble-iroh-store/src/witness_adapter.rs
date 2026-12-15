#![forbid(unsafe_code)]
//! Subprocess boundary adapters bridging `AdmissionVerifierPort` to `noble-witness-check`.
//!
//! Supports all three live-replayed subprocess verification modes:
//! 1. `SubprocessNpkgVerifier` (`verify-npkg --require-replayed`)
//! 2. `SubprocessPackageSoVerifier` (`verify-package-so --require-replayed`)
//! 3. `SubprocessWitnessVerifier` (`verify-option-b-export --nonvacuous-theorem ... --live-replay`)
//!
//! Structural Step 6 guarantees across ALL THREE adapters:
//! - ZERO `u64::MAX` step-bound placeholders.
//! - Every adapter routes strictly through `ConsumerAdmissionPolicy::authorize` ->
//!   `AdmissionCapability` -> `AdmissionReceipt::from_capability`.
//! - When an artifact lacks certified execution-bound evidence (`ProvenBound`), every adapter
//!   returns `AdmissionVerdict::ResearchOnly` (`E_ADMISSION_BOUND_REQUIRED`), refusing slot
//!   admission!
//! - Option B adapter accepts ONLY real consumer-owned `noble-pcc-release-receipt/v2` records
//!   with `statement_authority == "consumer_generated"` (statement-replay `statement_replayed`
//!   remains diagnostic-only and fails closed with `E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED`).

use std::collections::BTreeMap;
use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use noble_verify_core::evidence::{
    AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
    EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
    ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
    SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    E_ADMISSION_BOUND_REQUIRED, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
};
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
};
use serde::Deserialize;

use crate::core::{
    eval_bound_at_domain_min, is_valid_exec_fn_for_model, reject_duplicate_json_keys, AbiId,
    AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, Blake3Hex32, CalleeBindingParams,
    CalleeBindingRecord, CertifiedCheckerMetadata, ContractId, ImplBundle, IsaTarget,
    PeakStackBinding, SpecId, TransitiveDepBinding, E_STORE_CLAIM_BELOW_PROVEN,
    E_STORE_EXEC_FN_MISMATCH, E_STORE_ZERO_PEAK_STACK_FN,
};
use crate::fs_slot::{
    read_regular_file_nofollow, reject_symlink_in_path, resolve_out_dir_path,
    verify_existing_dir_no_symlinks, write_new_nofollow_temp_mode, ReadRegularFileError,
};

static NEXT_STAGING_SEQ: AtomicU64 = AtomicU64::new(1);

/// Canonical `.npkg` page alignment requirement for `exec_text_off`.
const NPKG_PAGE_SIZE: u64 = 4096;

/// Expected JSON schema emitted by `noble-witness-check verify-npkg`.
pub const NPKG_WITNESS_SCHEMA: &str = "noble-witness-check-npkg/v1";

/// Expected JSON schema emitted by consumer-owned Option B certification (`ReleaseReceipt`).
pub const RELEASE_RECEIPT_SCHEMA_V2: &str = "noble-pcc-release-receipt/v2";

/// Canonical BLAKE3 domain tag for v2 `ReleaseReceipt` digest verification.
pub const RELEASE_RECEIPT_DIGEST_DOMAIN_V2: &str = "noble-pcc-release-receipt-digest/v2";

/// Canonical strict triple-kernel trust model required for Option B admission.
pub const RELEASE_TRUST_MODEL_V2: &str =
    "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";

/// Required `nanoda_bin` stack limit (strict 8 MiB).
pub const REQUIRED_NANODA_STACK_BYTES: u64 = 8 * 1024 * 1024;

/// Denial code: statement-replay output (`statement_replayed`) cannot be admitted.
pub const E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED: &str = "E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED";

/// Downgrade code when checker JSON omits required certified execution metadata
/// (`execution_model`, `exec_fn`, or `peak_stack_fn`) — silent defaults are forbidden!
pub const E_ADMISSION_MISSING_CHECKER_METADATA: &str = "E_ADMISSION_MISSING_CHECKER_METADATA";

/// Domain tag for deterministic checker-toolchain digest computation.
const CHECKER_TOOLCHAIN_DIGEST_DOMAIN: &[u8] = b"noble-checker-toolchain-digest/v1\0";

/// Permitted canonical Lean axioms (zero `sorryAx`, zero `Lean.ofReduceBool`).
const PERMITTED_LEAN_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Default pinned checker digest for `.npkg` / `.so` subprocess adapters when caller does not
/// supply a custom pin.
pub fn default_witness_checker_digest() -> [u8; 32] {
    *blake3::hash(b"noble-witness-check-pinned-adapter/v1").as_bytes()
}

/// Compute the deterministic 32-byte checker digest from the 6 pinned Lean 4.35 triple-kernel
/// tool SHA-256 digests reported in a `noble-pcc-release-receipt/v2`.
pub fn compute_toolchain_checker_digest(
    lean_binary_sha256: &str,
    libleanshared_sha256: &str,
    leanexport_sha256: &str,
    nanoda_sha256: &str,
    con_ron_sha256: &str,
    leanchecker_paranoid_sha256: &str,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(CHECKER_TOOLCHAIN_DIGEST_DOMAIN);
    for part in [
        lean_binary_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256,
        con_ron_sha256,
        leanchecker_paranoid_sha256,
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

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
    pub const fn is_available(self) -> bool {
        match self {
            Self::Available => true,
            Self::Quarantined {
                code: _,
                reason: _,
            } => false,
        }
    }

    pub const fn is_quarantined(self) -> bool {
        !self.is_available()
    }
}

/// Hard cap on stdout bytes read from a `noble-witness-check` subprocess (1 MiB).
pub const MAX_WITNESS_STDOUT_BYTES: usize = 1024 * 1024;
/// Hard cap on stderr bytes read from a `noble-witness-check` subprocess (256 KiB).
pub const MAX_WITNESS_STDERR_BYTES: usize = 256 * 1024;
/// Hard cap on LMS-signed manifest bytes read in `verify-package-so` / Option B mode (256 KiB).
const MAX_PACKAGE_SO_MANIFEST_BYTES: usize = 256 * 1024;
/// Hard cap on `--pubkey-json` file bytes read in `verify-npkg` mode (16 KiB).
const MAX_NPKG_PUBKEY_JSON_BYTES: usize = 16 * 1024;
/// Hard cap on out-of-band Option B Lean 4.35 NDJSON export files (128 MiB).
const MAX_OPTION_B_NDJSON_BYTES: usize = 128 * 1024 * 1024;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct OptionBNdjsonRefWire {
    ndjson_blake3: String,
}

/// Configuration for invoking out-of-tree `noble-witness-check verify-option-b-export` in
/// consumer-owned certification mode (`--nonvacuous-theorem ... --ssa ... --live-replay`).
#[derive(Debug, Clone)]
pub struct WitnessCheckConfig {
    pub binary_path: PathBuf,
    pub manifest_path: PathBuf,
    pub lms_pubkey_hex: String,
    pub ssa_path: PathBuf,
    /// Optional local path to a large Lean 4.35 Option B NDJSON export file (> 2 MiB).
    /// When `Some`, `bundle.witness_payload()` MUST carry `{"ndjson_blake3":"<64-hex>"}`
    /// matching the file's exact BLAKE3 digest (read once with `O_NOFOLLOW`, zero TOCTOU).
    pub ndjson_export_path: Option<PathBuf>,
    pub target_theorem: String,
    pub prog_def: String,
    pub entry_pre_def: String,
    pub nonvacuous_theorem: String,
    pub artifact_def: String,
    pub artifact_chunked: bool,
    pub candidate_ssa_blake3: String,
    pub expected_prop_merkle: String,
    pub spec_def: Option<String>,
    pub spec_ast_blake3: Option<String>,
    pub required_isa: IsaTarget,
    pub expected_exec_fn: String,
    pub peak_stack_fn_name: String,
    pub expected_execution_model: ExecutionModel,
    pub certified_proven_bound: Option<ProvenBound>,
    pub transitive_deps: Vec<TransitiveDepBinding>,
    pub admission_policy: ConsumerAdmissionPolicy,
    pub required_profile: ReleaseProfile,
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
    PubkeyJson(PathBuf),
    PubkeyHex(String),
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

/// Structured checker-certified execution bound record parsed from checker stdout JSON.
/// Every field is optional on the wire so any omission fails closed to
/// `AdmissionVerdict::ResearchOnly` (`E_ADMISSION_BOUND_REQUIRED`) rather than fabricating defaults.
#[derive(Debug, Deserialize)]
struct CertifiedBoundWire {
    unit: Option<String>,
    accounting_rule: Option<String>,
    execution_model: Option<String>,
    expr_json: Option<String>,
    theorem_ref: Option<String>,
    theorem_digest: Option<String>,
}

/// Untrusted JSON output wire struct parsed from `noble-witness-check verify-npkg` stdout.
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
    replayed_symbol_count: Option<usize>,
    verified_symbol_count: usize,
    symbols: Option<serde_json::Value>,
    symbol_receipts: Option<serde_json::Value>,
    static_stack_bound_bytes: Option<u64>,
    proven_step_bound: Option<u64>,
    proven_execution_bound: Option<CertifiedBoundWire>,
    execution_model: Option<String>,
    exec_fn: Option<String>,
    peak_stack_fn: Option<String>,
    isa_required: Option<IsaTarget>,
}

/// Untrusted JSON nested `symbol_receipts` summary parsed from `verify-package-so` stdout.
#[derive(Debug, Deserialize)]
struct PackageSoSymbolReceiptsWire {
    exported_symbol_count: usize,
    verified_symbol_count: Option<usize>,
    replayed_symbol_count: Option<usize>,
    all_exported_symbols_bound: bool,
    live_replayed: bool,
    bundle_blake3: Option<String>,
}

/// Untrusted JSON output wire struct parsed from `noble-witness-check verify-package-so` stdout.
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
    symbol_receipts: Option<PackageSoSymbolReceiptsWire>,
    proven_step_bound: Option<u64>,
    proven_execution_bound: Option<CertifiedBoundWire>,
    execution_model: Option<String>,
    exec_fn: Option<String>,
    peak_stack_fn: Option<String>,
    isa_required: Option<IsaTarget>,
}

/// Minimal field subset extracted from the LMS-signed package manifest BEFORE handing
/// an immutable staged copy to `noble-witness-check verify-package-so`.
#[derive(Debug, Deserialize)]
struct PackageSoManifestStackWire {
    static_stack_bound_bytes: u64,
}

/// Minimal field subset extracted from the LMS-signed `SpecProfileManifest` BEFORE handing
/// an immutable staged copy to `noble-witness-check verify-option-b-export`.
#[derive(Debug, Deserialize)]
struct OptionBManifestWire {
    spec_id: String,
    contract_id: String,
    abi_id: String,
    max_stack_bytes: u64,
    target_theorem_ast_blake3: String,
}

/// Untrusted JSON wire struct for `noble-pcc-release-receipt/v2` emitted by
/// `noble-witness-check verify-option-b-export --nonvacuous-theorem ... --live-replay`.
#[derive(Debug, Deserialize)]
struct OptionBReleaseReceiptWire {
    schema: String,
    subject_kind: String,
    trust_model: String,
    verification_depth: String,
    statement_authority: Option<String>,
    #[serde(default)]
    certified_bound_blake3: Option<String>,
    artifact_blake3: String,
    claim_id: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    export_blake3: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    nanoda_stack_size_bytes: u64,
    con_ron_sha256: String,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_sha256: String,
    axioms: Vec<String>,
    receipt_blake3: String,
}

/// Probe struct to recognize and explicitly reject statement-replay output.
#[derive(Debug, Deserialize)]
struct StatementReplayProbeWire {
    status: Option<String>,
    schema: Option<String>,
    verification_mode: Option<String>,
}

struct BoundedSubprocessOutput {
    exit_code: Option<i32>,
    stdout: Vec<u8>,
}

const MINIMAL_SUBPROCESS_PATH: &str = "/run/current-system/sw/bin:/usr/bin:/bin";
const SUBPROCESS_POLL_INTERVAL_MS: u64 = 10;

#[derive(Debug)]
enum SubprocessRunError {
    Spawn(String),
    TimedOut(u64),
    OutputTooLarge { actual: usize, max: usize },
    Io(String),
}

fn read_bounded_stream<R: std::io::Read>(
    mut reader: R,
    max_bytes: usize,
) -> Result<Vec<u8>, String> {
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

    let out_handle =
        std::thread::spawn(move || read_bounded_stream(stdout_pipe, MAX_WITNESS_STDOUT_BYTES));
    let err_handle =
        std::thread::spawn(move || read_bounded_stream(stderr_pipe, MAX_WITNESS_STDERR_BYTES));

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
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                    return Err(SubprocessRunError::TimedOut(effective_timeout_ms));
                }
                std::thread::sleep(Duration::from_millis(SUBPROCESS_POLL_INTERVAL_MS));
                polls_elapsed = polls_elapsed.saturating_add(1);
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_handle.join();
                let _ = err_handle.join();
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

fn parse_execution_model_strict(raw: &str) -> Result<ExecutionModel, String> {
    match raw {
        "noble_region_machine" => Ok(ExecutionModel::NobleRegionMachine),
        "x86_64_store_world" => Ok(ExecutionModel::X86_64StoreWorld),
        "x86_64_regalloc_linked" => Ok(ExecutionModel::X86_64RegAllocLinked),
        "x86_64_native_admitted" => Ok(ExecutionModel::X86_64NativeAdmitted),
        other => Err(format!("unknown execution_model `{other}`")),
    }
}

fn parse_accounting_rule_strict(raw: &str) -> Result<AccountingRule, String> {
    match raw {
        "inclusive_native_insn_count" => Ok(AccountingRule::InclusiveNativeInsnCount),
        "region_fragment_executions" => Ok(AccountingRule::RegionFragmentExecutions),
        "source_step_fuel" => Ok(AccountingRule::SourceStepFuel),
        "static_peak_stack_bytes" => Ok(AccountingRule::StaticPeakStackBytes),
        other => Err(format!("unknown accounting_rule `{other}`")),
    }
}

enum ParsedCertifiedBound {
    Certified {
        bound: ProvenBound,
        theorem_digest: [u8; 32],
    },
    MissingOrIncomplete(String),
    Invalid(String, String),
}

fn non_empty_trimmed(opt: Option<String>) -> Option<String> {
    opt.map(|s| s.trim().to_string()).filter(|s| !s.is_empty())
}

fn parse_certified_bound_from_wire(
    bound_wire: Option<CertifiedBoundWire>,
    scalar_step: Option<u64>,
) -> ParsedCertifiedBound {
    if scalar_step == Some(u64::MAX) {
        return ParsedCertifiedBound::Invalid(
            "E_BOUND_PLACEHOLDER_FORBIDDEN".to_string(),
            "u64::MAX step-bound placeholder is forbidden".to_string(),
        );
    }

    let Some(bw) = bound_wire else {
        let reason = if scalar_step.is_some() {
            "checker emitted bare scalar proven_step_bound without structured proven_execution_bound theorem metadata (ResearchOnly — slot admission refused)"
        } else {
            "checker output lacks structured proven_execution_bound (ResearchOnly — slot admission refused)"
        };
        return ParsedCertifiedBound::MissingOrIncomplete(reason.to_string());
    };

    let CertifiedBoundWire {
        unit,
        accounting_rule,
        execution_model,
        expr_json,
        theorem_ref,
        theorem_digest,
    } = bw;

    let unit = non_empty_trimmed(unit);
    let accounting_rule = non_empty_trimmed(accounting_rule);
    let execution_model = non_empty_trimmed(execution_model);
    let expr_json = non_empty_trimmed(expr_json);
    let theorem_ref = non_empty_trimmed(theorem_ref);
    let theorem_digest = non_empty_trimmed(theorem_digest);

    // Always validate any present `expr_json` early so forged `u64::MAX` placeholders or
    // malformed expressions hard-reject even if another structured bound field was omitted.
    let parsed_expr = match expr_json.as_deref() {
        Some(raw_expr) => match BoundExpr::from_canonical_json(raw_expr) {
            Ok(expr) => Some(expr),
            Err(e) => return ParsedCertifiedBound::Invalid(e.code.to_string(), e.message),
        },
        None => None,
    };

    let mut missing: Vec<&'static str> = Vec::new();
    if unit.is_none() {
        missing.push("unit");
    }
    if parsed_expr.is_none() {
        missing.push("expr_json");
    }
    if execution_model.is_none() {
        missing.push("execution_model");
    }
    if accounting_rule.is_none() {
        missing.push("accounting_rule");
    }
    if theorem_ref.is_none() {
        missing.push("theorem_ref");
    }
    if theorem_digest.is_none() {
        missing.push("theorem_digest");
    }
    if !missing.is_empty() {
        return ParsedCertifiedBound::MissingOrIncomplete(format!(
            "structured proven_execution_bound omitted required field(s) [{}] (ResearchOnly — slot admission refused)",
            missing.join(", ")
        ));
    }

    let (
        Some(unit),
        Some(expr),
        Some(execution_model),
        Some(accounting_rule),
        Some(theorem_ref),
        Some(theorem_digest_hex),
    ) = (
        unit,
        parsed_expr,
        execution_model,
        accounting_rule,
        theorem_ref,
        theorem_digest,
    )
    else {
        return ParsedCertifiedBound::MissingOrIncomplete(
            "structured proven_execution_bound incomplete".to_string(),
        );
    };

    let parsed_unit = match ResourceUnit::parse_strict(&unit) {
        Ok(u) => u,
        Err(e) => return ParsedCertifiedBound::Invalid(e.code.to_string(), e.message),
    };
    let parsed_rule = match parse_accounting_rule_strict(&accounting_rule) {
        Ok(r) => r,
        Err(m) => return ParsedCertifiedBound::Invalid("E_WITNESS_INVALID_BOUND".to_string(), m),
    };
    let parsed_model = match parse_execution_model_strict(&execution_model) {
        Ok(m) => m,
        Err(m) => return ParsedCertifiedBound::Invalid("E_WITNESS_INVALID_BOUND".to_string(), m),
    };
    let parsed_digest = match Blake3Hex32::parse_hex(&theorem_digest_hex) {
        Ok(d) => *d.as_bytes(),
        Err(e) => {
            return ParsedCertifiedBound::Invalid(
                "E_WITNESS_INVALID_BOUND".to_string(),
                format!("invalid proven_execution_bound.theorem_digest: {e}"),
            );
        }
    };
    if parsed_digest == [0u8; 32] {
        return ParsedCertifiedBound::Invalid(
            "E_WITNESS_INVALID_BOUND".to_string(),
            "proven_execution_bound.theorem_digest must be non-zero".to_string(),
        );
    }
    let dom = match InputDomain::new("checker_certified_domain", BTreeMap::new()) {
        Ok(d) => d,
        Err(e) => return ParsedCertifiedBound::Invalid(e.code.to_string(), e.message),
    };
    let pb = match ProvenBound::new(
        parsed_unit,
        dom,
        expr,
        parsed_model,
        parsed_rule,
        theorem_ref,
    ) {
        Ok(b) => b,
        Err(e) => return ParsedCertifiedBound::Invalid(e.code.to_string(), e.message),
    };

    ParsedCertifiedBound::Certified {
        bound: pb,
        theorem_digest: parsed_digest,
    }
}

struct AdapterAuthorizationInput<'a> {
    bundle: &'a ImplBundle,
    policy: &'a ConsumerAdmissionPolicy,
    required_profile: ReleaseProfile,
    spec_id: SpecId,
    contract_id: ContractId,
    abi_id: AbiId,
    artifact_blake3: Blake3Hex32,
    required_isa: IsaTarget,
    execution_model: ExecutionModel,
    proven_step_bound: Option<ProvenBound>,
    proven_stack_bytes: u64,
    exec_fn: String,
    peak_stack_fn_name: String,
    entry_precondition: String,
    target_offset: u64,
    transitive_deps: Vec<TransitiveDepBinding>,
    checker_digest: [u8; 32],
    statement_blake3: [u8; 32],
    spec_verified: bool,
    checker_summary: String,
}

fn authorize_adapter_evidence(input: AdapterAuthorizationInput<'_>) -> AdmissionVerdict {
    let AdapterAuthorizationInput {
        bundle,
        policy,
        required_profile,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        required_isa,
        execution_model,
        proven_step_bound,
        proven_stack_bytes,
        exec_fn,
        peak_stack_fn_name,
        entry_precondition,
        target_offset,
        transitive_deps,
        checker_digest,
        statement_blake3,
        spec_verified,
        checker_summary,
    } = input;

    if required_isa != bundle.isa_required() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_ISA_MISMATCH".to_string(),
            reason: format!(
                "checker isa_required `{}` != bundle isa_required `{}`",
                required_isa.as_str(),
                bundle.isa_required().as_str()
            ),
        };
    }

    if !execution_model.is_model_only() && !is_valid_exec_fn_for_model(&execution_model, &exec_fn) {
        return AdmissionVerdict::Rejected {
            code: E_STORE_EXEC_FN_MISMATCH.to_string(),
            reason: format!(
                "exec_fn `{exec_fn}` disagrees with execution model `{}`",
                execution_model.label()
            ),
        };
    }

    let peak_stack_binding = match PeakStackBinding::new(peak_stack_fn_name, proven_stack_bytes) {
        Ok(b) => b,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: E_STORE_ZERO_PEAK_STACK_FN.to_string(),
                reason: e.to_string(),
            };
        }
    };

    if bundle.claimed_stack_bytes() < proven_stack_bytes {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_STACK_CLAIM_BELOW_PROVEN".to_string(),
            reason: format!(
                "bundle claimed_stack_bytes ({}) is below proven stack bound ({proven_stack_bytes})",
                bundle.claimed_stack_bytes()
            ),
        };
    }

    if let Some(ref sb) = proven_step_bound {
        match eval_bound_at_domain_min(sb) {
            Ok(min_steps) => {
                if bundle.claimed_step_bound() < min_steps {
                    return AdmissionVerdict::Rejected {
                        code: E_STORE_CLAIM_BELOW_PROVEN.to_string(),
                        reason: format!(
                            "bundle claimed_step_bound ({}) is below proven step bound ({min_steps})",
                            bundle.claimed_step_bound()
                        ),
                    };
                }
            }
            Err(e) => {
                return AdmissionVerdict::Rejected {
                    code: E_STORE_CLAIM_BELOW_PROVEN.to_string(),
                    reason: e.to_string(),
                };
            }
        }
    }

    let const_dom = match InputDomain::new("adapter_stack_const", BTreeMap::new()) {
        Ok(d) => d,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: e.code.to_string(),
                reason: e.message,
            };
        }
    };
    let stack_bound = match ProvenBound::new(
        ResourceUnit::StackBytes,
        const_dom,
        BoundExpr::Const(proven_stack_bytes),
        execution_model.clone(),
        AccountingRule::StaticPeakStackBytes,
        "NobleAdapter.static_peak_stack_bound",
    ) {
        Ok(b) => b,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: e.code.to_string(),
                reason: e.message,
            };
        }
    };

    let authority = match policy.mint_verified_authority(statement_blake3) {
        Ok(tok) => tok,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: e.code.to_string(),
                reason: e.message,
            };
        }
    };

    let mk_thm = |name: &str| {
        TheoremRef::new("NobleWitnessAdapter", name, statement_blake3)
            .map_err(|e| (e.code.to_string(), e.message))
    };

    let (
        t_entry,
        t_ret,
        t_out,
        t_pres,
        t_frame,
        t_ss,
        t_rs,
        t_rd,
        t_spec,
        t_term,
        t_acc,
        t_abi,
    ) = match (
        mk_thm("entry_nonvacuous"),
        mk_thm("return_value"),
        mk_thm("output_bytes"),
        mk_thm("preservation"),
        mk_thm("private_frame"),
        mk_thm("stack_safety"),
        mk_thm("return_slot"),
        mk_thm("region_disjoint"),
        mk_thm("spec_agreement"),
        mk_thm("termination"),
        mk_thm("access_safety"),
        mk_thm("abi_restoration"),
    ) {
        (
            Ok(a),
            Ok(b),
            Ok(c),
            Ok(d),
            Ok(e),
            Ok(f),
            Ok(g),
            Ok(h),
            Ok(i),
            Ok(j),
            Ok(k),
            Ok(l),
        ) => (a, b, c, d, e, f, g, h, i, j, k, l),
        _ => {
            return AdmissionVerdict::Rejected {
                code: "E_THEOREM_REF_INVALID".to_string(),
                reason: "failed constructing TheoremRef from non-zero statement digest".to_string(),
            };
        }
    };

    let spec_bytes = *spec_id.as_digest().as_bytes();
    let exec_evidence = match proven_step_bound {
        Some(pb) => ResourceEvidence::proven(pb),
        None => ResourceEvidence::NotEstablished,
    };

    let research_evidence = match ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: exec_fn.clone(),
            artifact_blake3: *artifact_blake3.as_bytes(),
            source_ssa_blake3: *blake3::hash(bundle.witness_payload().as_bytes()).as_bytes(),
            spec_id: Some(spec_bytes),
            checker_digest,
            statement_authority: authority,
        },
        execution_model,
        ProofScope::UnboundedSymbolic,
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(t_entry),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::Established(t_ret),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(t_out),
                preservation_outside_write_footprint: PropertyStatus::Established(t_pres),
                private_frame_extent: PropertyStatus::Established(t_frame),
                stack_safety: PropertyStatus::Established(t_ss),
                return_slot_integrity: PropertyStatus::Established(t_rs),
                region_frame_disjointness: PropertyStatus::Established(t_rd),
                stack_bound: PropertyStatus::Established(stack_bound.clone()),
            },
            spec_agreement: if spec_verified {
                PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id: spec_bytes,
                    behavioral_spec_ref: t_spec,
                })
            } else {
                PropertyStatus::NotEstablished
            },
            termination: PropertyStatus::Established(t_term),
            execution_bound: exec_evidence,
            access_safety: PropertyStatus::Established(t_acc),
            abi_restoration: PropertyStatus::Established(t_abi),
            leakage: None,
        },
    ) {
        Ok(ev) => ev,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: e.code.to_string(),
                reason: e.message,
            };
        }
    };

    let cap = match policy.authorize(&research_evidence, required_profile) {
        Ok(cap) => cap,
        Err(err)
            if err.code == E_ADMISSION_BOUND_REQUIRED
                || err.code == E_ADMISSION_MODEL_ONLY_NOT_ADMITTED =>
        {
            return AdmissionVerdict::ResearchOnly {
                code: err.code.to_string(),
                reason: err.message,
                evidence: Box::new(research_evidence),
            };
        }
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: err.code.to_string(),
                reason: err.message,
            };
        }
    };

    let callee_binding = match CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition,
        target_offset,
        callee_bytes_blake3: artifact_blake3,
        contract_id: contract_id.clone(),
        exec_fn,
        peak_stack_fn: peak_stack_binding,
        transitive_deps,
    }) {
        Ok(b) => b,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_CALLEE_BINDING".to_string(),
                reason: e.to_string(),
            };
        }
    };

    match AdmissionReceipt::from_capability(
        &cap,
        CertifiedCheckerMetadata {
            spec_id,
            contract_id,
            abi_id,
            bundle_blake3: bundle.bundle_blake3().clone(),
            required_isa,
            proven_stack_bound: stack_bound,
            callee_binding,
            checker_summary,
        },
    ) {
        Ok(receipt) => AdmissionVerdict::Verified(Box::new(receipt)),
        Err(e) => AdmissionVerdict::Rejected {
            code: "E_WITNESS_RECEIPT_MINT".to_string(),
            reason: e.to_string(),
        },
    }
}

/// Active consumer-owned Option B subprocess verifier handle calling
/// `noble-witness-check verify-option-b-export --nonvacuous-theorem ... --live-replay`.
#[derive(Debug, Clone)]
pub struct SubprocessWitnessVerifier {
    config: WitnessCheckConfig,
}

impl SubprocessWitnessVerifier {
    pub fn new(config: WitnessCheckConfig) -> Self {
        Self { config }
    }

    pub const fn availability() -> AdapterAvailability {
        AdapterAvailability::Available
    }

    pub const fn status(&self) -> AdapterAvailability {
        Self::availability()
    }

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

    pub const fn availability() -> AdapterAvailability {
        AdapterAvailability::Available
    }

    pub const fn status(&self) -> AdapterAvailability {
        Self::availability()
    }
}

/// Real subprocess verifier calling `noble-witness-check verify-npkg --require-replayed`.
#[derive(Debug, Clone)]
pub struct SubprocessNpkgVerifier {
    config: NpkgWitnessConfig,
}

impl SubprocessNpkgVerifier {
    pub fn new(config: NpkgWitnessConfig) -> Self {
        Self { config }
    }

    pub const fn availability() -> AdapterAvailability {
        AdapterAvailability::Available
    }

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

fn recompute_v2_release_receipt_blake3(wire: &OptionBReleaseReceiptWire) -> String {
    let OptionBReleaseReceiptWire {
        schema,
        subject_kind,
        trust_model,
        verification_depth,
        statement_authority,
        certified_bound_blake3,
        artifact_blake3,
        claim_id,
        source_closure_blake3,
        base_closure_blake3,
        export_blake3,
        lean_binary_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256,
        nanoda_stack_size_bytes,
        con_ron_sha256,
        con_ron_declarations_checked,
        leanchecker_paranoid_sha256,
        axioms,
        receipt_blake3: _,
    } = wire;

    let mut h = blake3::Hasher::new();
    h.update(RELEASE_RECEIPT_DIGEST_DOMAIN_V2.as_bytes());
    h.update(&[0u8]);
    for field in [
        schema.as_str(),
        subject_kind.as_str(),
        trust_model.as_str(),
        artifact_blake3.as_str(),
        claim_id.as_str(),
        source_closure_blake3.as_str(),
        base_closure_blake3.as_str(),
        export_blake3.as_str(),
        lean_binary_sha256.as_str(),
        libleanshared_sha256.as_str(),
        leanexport_sha256.as_str(),
        nanoda_sha256.as_str(),
        con_ron_sha256.as_str(),
        leanchecker_paranoid_sha256.as_str(),
    ] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&nanoda_stack_size_bytes.to_le_bytes());
    h.update(&(*con_ron_declarations_checked as u64).to_le_bytes());
    h.update(&(axioms.len() as u64).to_le_bytes());
    for ax in axioms {
        h.update(&(ax.len() as u64).to_le_bytes());
        h.update(ax.as_bytes());
        h.update(&[0u8]);
    }
    h.update(b"verification_depth\0");
    h.update(&(verification_depth.len() as u64).to_le_bytes());
    h.update(verification_depth.as_bytes());
    h.update(&[0u8]);
    if let Some(auth) = statement_authority {
        h.update(b"statement_authority\0");
        h.update(&(auth.len() as u64).to_le_bytes());
        h.update(auth.as_bytes());
        h.update(&[0u8]);
    }
    if let Some(bound_b3) = certified_bound_blake3 {
        h.update(b"certified_bound_blake3\0");
        h.update(&(bound_b3.len() as u64).to_le_bytes());
        h.update(bound_b3.as_bytes());
        h.update(&[0u8]);
    }
    h.finalize().to_hex().to_string()
}

/// Strictly validate stdout JSON from `noble-witness-check verify-option-b-export --nonvacuous-theorem ... --live-replay`
/// against the staged LMS-signed `SpecProfileManifest`, `bundle`, and consumer `WitnessCheckConfig`.
///
/// - Rejects `status == "statement_replayed"` (diagnostic statement-replay ONLY) fail-closed with
///   [`E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED`].
/// - Requires `schema == "noble-pcc-release-receipt/v2"` and `statement_authority == "consumer_generated"`.
/// - Recomputes `receipt_blake3` over EVERY field with ZERO `..` wildcards.
/// - Routes through `ConsumerAdmissionPolicy::authorize` -> `AdmissionCapability` -> `AdmissionReceipt`.
/// - Yields `AdmissionVerdict::ResearchOnly` (`E_ADMISSION_BOUND_REQUIRED`) when `certified_proven_bound` is `None`.
pub fn parse_option_b_certification_output(
    exit_code: Option<i32>,
    stdout: &[u8],
    bundle: &ImplBundle,
    manifest_bytes: &[u8],
    config: &WitnessCheckConfig,
) -> AdmissionVerdict {
    if exit_code != Some(0) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NONZERO_EXIT".to_string(),
            reason: format!(
                "noble-witness-check verify-option-b-export exited with {:?}",
                exit_code
            ),
        };
    }

    if let Err(err) = reject_duplicate_json_keys(stdout) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_JSON_STRUCTURE".to_string(),
            reason: err.to_string(),
        };
    }

    // Explicitly intercept and fail-closed on statement-replay output (`statement_replayed`)!
    if let Ok(probe) = serde_json::from_slice::<StatementReplayProbeWire>(stdout) {
        if probe.status.as_deref() == Some("statement_replayed")
            || probe.status.as_deref() == Some("format_validated_unreplayed")
            || (probe.schema.is_none()
                && probe.verification_mode.as_deref() == Some("triple_kernel_live_replayed"))
        {
            return AdmissionVerdict::Rejected {
                code: E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED.to_string(),
                reason: "statement-replay output (`statement_replayed`) is diagnostic-only and cannot be admitted".to_string(),
            };
        }
    }

    let parsed: OptionBReleaseReceiptWire = match serde_json::from_slice(stdout) {
        Ok(v) => v,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_JSON_PARSE".to_string(),
                reason: format!("failed to parse Option B ReleaseReceipt JSON: {err}"),
            };
        }
    };

    if parsed.schema != RELEASE_RECEIPT_SCHEMA_V2 {
        return AdmissionVerdict::Rejected {
            code: E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED.to_string(),
            reason: format!(
                "unexpected Option B receipt schema `{}` (expected `{RELEASE_RECEIPT_SCHEMA_V2}`)",
                parsed.schema
            ),
        };
    }

    if parsed.statement_authority.as_deref() != Some("consumer_generated") {
        return AdmissionVerdict::Rejected {
            code: "E_OPTB_NOT_CONSUMER_GENERATED".to_string(),
            reason: format!(
                "Option B receipt statement_authority `{:?}` is not `consumer_generated`",
                parsed.statement_authority
            ),
        };
    }

    if parsed.trust_model != RELEASE_TRUST_MODEL_V2 {
        return AdmissionVerdict::Rejected {
            code: "E_OPTB_UNTRUSTED_MODEL".to_string(),
            reason: format!(
                "Option B receipt trust_model `{}` != `{RELEASE_TRUST_MODEL_V2}`",
                parsed.trust_model
            ),
        };
    }

    if parsed.nanoda_stack_size_bytes != REQUIRED_NANODA_STACK_BYTES {
        return AdmissionVerdict::Rejected {
            code: "E_OPTB_NANODA_STACK_MISMATCH".to_string(),
            reason: format!(
                "nanoda_stack_size_bytes ({}) != required ({REQUIRED_NANODA_STACK_BYTES})",
                parsed.nanoda_stack_size_bytes
            ),
        };
    }

    if parsed.con_ron_declarations_checked == 0 {
        return AdmissionVerdict::Rejected {
            code: "E_OPTB_CON_RON_EMPTY".to_string(),
            reason: "con_ron_declarations_checked must be > 0".to_string(),
        };
    }

    for ax in &parsed.axioms {
        if !PERMITTED_LEAN_AXIOMS.contains(&ax.as_str()) {
            return AdmissionVerdict::Rejected {
                code: "E_OPTB_FORBIDDEN_AXIOM".to_string(),
                reason: format!("unpermitted Lean axiom `{ax}` in Option B receipt"),
            };
        }
    }

    let expected_receipt_b3 = recompute_v2_release_receipt_blake3(&parsed);
    if parsed.receipt_blake3 != expected_receipt_b3 {
        return AdmissionVerdict::Rejected {
            code: "E_OPTB_RECEIPT_TAMPERED".to_string(),
            reason: format!(
                "Option B receipt_blake3 `{}` != recomputed `{expected_receipt_b3}`",
                parsed.receipt_blake3
            ),
        };
    }

    let spec_verified = match parsed.verification_depth.as_str() {
        "spec_verified" => true,
        "compilation_verified" => false,
        other => {
            return AdmissionVerdict::Rejected {
                code: "E_OPTB_VERIFICATION_DEPTH".to_string(),
                reason: format!(
                    "Option B receipt verification_depth `{other}` is not certified (`compilation_verified` or `spec_verified`)"
                ),
            };
        }
    };

    let checked_art = match Blake3Hex32::parse_hex(&parsed.artifact_blake3) {
        Ok(h) => h,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_BAD_ARTIFACT_HASH".to_string(),
                reason: e.to_string(),
            };
        }
    };
    if &checked_art != bundle.artifact_blake3() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_ARTIFACT_MISMATCH".to_string(),
            reason: format!(
                "Option B receipt artifact_blake3 `{}` != bundle `{}`",
                checked_art.to_hex(),
                bundle.artifact_blake3().to_hex()
            ),
        };
    }

    let expected_export_b3 = if config.ndjson_export_path.is_some() {
        let raw_ref = bundle.witness_payload().as_bytes();
        if let Err(err) = reject_duplicate_json_keys(raw_ref) {
            return AdmissionVerdict::Rejected {
                code: "E_OPTB_NDJSON_REF_JSON".to_string(),
                reason: err.to_string(),
            };
        }
        let parsed_ref: OptionBNdjsonRefWire = match serde_json::from_slice(raw_ref) {
            Ok(v) => v,
            Err(err) => {
                return AdmissionVerdict::Rejected {
                    code: "E_OPTB_NDJSON_REF_JSON".to_string(),
                    reason: format!("invalid ndjson_blake3 reference in witness_payload: {err}"),
                };
            }
        };
        match Blake3Hex32::parse_hex(&parsed_ref.ndjson_blake3) {
            Ok(h) => h,
            Err(err) => {
                return AdmissionVerdict::Rejected {
                    code: "E_OPTB_NDJSON_REF_HASH".to_string(),
                    reason: format!("invalid ndjson_blake3: {err}"),
                };
            }
        }
    } else {
        Blake3Hex32::of_bytes(bundle.witness_payload().as_bytes())
    };
    if parsed.export_blake3 != expected_export_b3.to_hex() {
        return AdmissionVerdict::Rejected {
            code: "E_OPTB_EXPORT_HASH_MISMATCH".to_string(),
            reason: format!(
                "Option B receipt export_blake3 `{}` != expected witness export `{}`",
                parsed.export_blake3,
                expected_export_b3.to_hex()
            ),
        };
    }

    if let Err(err) = reject_duplicate_json_keys(manifest_bytes) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_MANIFEST_JSON".to_string(),
            reason: err.to_string(),
        };
    }
    let manifest_wire: OptionBManifestWire = match serde_json::from_slice(manifest_bytes) {
        Ok(m) => m,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_MANIFEST_JSON".to_string(),
                reason: format!("invalid SpecProfileManifest JSON: {e}"),
            };
        }
    };

    let checked_spec = match SpecId::parse_hex(&manifest_wire.spec_id) {
        Ok(s) => s,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_SPEC_MISMATCH".to_string(),
                reason: e.to_string(),
            };
        }
    };
    let checked_contract = match ContractId::parse_hex(&manifest_wire.contract_id) {
        Ok(c) => c,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_CONTRACT_MISMATCH".to_string(),
                reason: e.to_string(),
            };
        }
    };
    let checked_abi = match AbiId::parse_hex(&manifest_wire.abi_id) {
        Ok(a) => a,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_ABI_MISMATCH".to_string(),
                reason: e.to_string(),
            };
        }
    };
    let stmt_b3 = match Blake3Hex32::parse_hex(&manifest_wire.target_theorem_ast_blake3) {
        Ok(h) => *h.as_bytes(),
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_MANIFEST_JSON".to_string(),
                reason: e.to_string(),
            };
        }
    };

    if &checked_spec != bundle.spec_id() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SPEC_MISMATCH".to_string(),
            reason: "LMS manifest spec_id != bundle spec_id".to_string(),
        };
    }
    if &checked_contract != bundle.contract_id() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_CONTRACT_MISMATCH".to_string(),
            reason: "LMS manifest contract_id != bundle contract_id".to_string(),
        };
    }
    if &checked_abi != bundle.abi_id() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_ABI_MISMATCH".to_string(),
            reason: "LMS manifest abi_id != bundle abi_id".to_string(),
        };
    }

    let checker_digest = compute_toolchain_checker_digest(
        &parsed.lean_binary_sha256,
        &parsed.libleanshared_sha256,
        &parsed.leanexport_sha256,
        &parsed.nanoda_sha256,
        &parsed.con_ron_sha256,
        &parsed.leanchecker_paranoid_sha256,
    );

    let summary = format!(
        "noble-witness-check:option-b-certified:depth={}:con_ron={}:rcpt={}",
        parsed.verification_depth, parsed.con_ron_declarations_checked, parsed.receipt_blake3
    );

    authorize_adapter_evidence(AdapterAuthorizationInput {
        bundle,
        policy: &config.admission_policy,
        required_profile: config.required_profile,
        spec_id: checked_spec,
        contract_id: checked_contract,
        abi_id: checked_abi,
        artifact_blake3: checked_art,
        required_isa: config.required_isa,
        execution_model: config.expected_execution_model.clone(),
        proven_step_bound: config.certified_proven_bound.clone(),
        proven_stack_bytes: manifest_wire.max_stack_bytes,
        exec_fn: config.expected_exec_fn.clone(),
        peak_stack_fn_name: config.peak_stack_fn_name.clone(),
        entry_precondition: format!(
            "{} ({})",
            config.entry_pre_def, config.nonvacuous_theorem
        ),
        target_offset: 0,
        transitive_deps: config.transitive_deps.clone(),
        checker_digest,
        statement_blake3: stmt_b3,
        spec_verified,
        checker_summary: summary,
    })
}

struct MissingMetadataResearchInput<'a> {
    bundle: &'a ImplBundle,
    spec_id: SpecId,
    artifact_blake3: Blake3Hex32,
    checker_digest: [u8; 32],
    statement_blake3: [u8; 32],
    policy: &'a ConsumerAdmissionPolicy,
    provided_model: Option<ExecutionModel>,
    provided_exec_fn: Option<String>,
    code: &'static str,
    reason: String,
}

fn build_research_only_verdict(input: MissingMetadataResearchInput<'_>) -> AdmissionVerdict {
    let MissingMetadataResearchInput {
        bundle,
        spec_id,
        artifact_blake3,
        checker_digest,
        statement_blake3,
        policy,
        provided_model,
        provided_exec_fn,
        code,
        reason,
    } = input;

    let authority = match policy.mint_verified_authority(statement_blake3) {
        Ok(tok) => tok,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: e.code.to_string(),
                reason: e.message,
            };
        }
    };
    let t_entry = match TheoremRef::new("NobleWitnessAdapter", "entry_nonvacuous", statement_blake3)
    {
        Ok(t) => t,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: e.code.to_string(),
                reason: e.message,
            };
        }
    };
    // Never default a missing execution model to an admitted native model; use model-only
    // `NobleRegionMachine` for diagnostic ResearchOnly evidence when omitted.
    let model = provided_model.unwrap_or(ExecutionModel::NobleRegionMachine);
    let kernel_name = provided_exec_fn.unwrap_or_else(|| "missing_checker_metadata".to_string());
    let spec_bytes = *spec_id.as_digest().as_bytes();

    let evidence = match ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name,
            artifact_blake3: *artifact_blake3.as_bytes(),
            source_ssa_blake3: *blake3::hash(bundle.witness_payload().as_bytes()).as_bytes(),
            spec_id: Some(spec_bytes),
            checker_digest,
            statement_authority: authority,
        },
        model,
        ProofScope::UnboundedSymbolic,
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(t_entry),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::NotEstablished,
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::NotEstablished,
                preservation_outside_write_footprint: PropertyStatus::NotEstablished,
                private_frame_extent: PropertyStatus::NotEstablished,
                stack_safety: PropertyStatus::NotEstablished,
                return_slot_integrity: PropertyStatus::NotEstablished,
                region_frame_disjointness: PropertyStatus::NotEstablished,
                stack_bound: PropertyStatus::NotEstablished,
            },
            spec_agreement: PropertyStatus::NotEstablished,
            termination: PropertyStatus::NotEstablished,
            execution_bound: ResourceEvidence::NotEstablished,
            access_safety: PropertyStatus::NotEstablished,
            abi_restoration: PropertyStatus::NotEstablished,
            leakage: None,
        },
    ) {
        Ok(ev) => ev,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: e.code.to_string(),
                reason: e.message,
            };
        }
    };

    AdmissionVerdict::ResearchOnly {
        code: code.to_string(),
        reason,
        evidence: Box::new(evidence),
    }
}

struct RequiredCheckerMetadataRaw {
    proven_execution_bound: Option<CertifiedBoundWire>,
    proven_step_bound: Option<u64>,
    execution_model: Option<String>,
    exec_fn: Option<String>,
    peak_stack_fn: Option<String>,
    is_statement_checked_unadmitted: bool,
}

struct ValidatedCheckerMetadata {
    model: ExecutionModel,
    bound: ProvenBound,
    theorem_digest: [u8; 32],
    exec_fn: String,
    peak_stack_fn: String,
}

enum CheckerMetadataOutcome {
    Valid(Box<ValidatedCheckerMetadata>),
    Verdict(AdmissionVerdict),
}

/// Strictly require structured checker-emitted `proven_execution_bound` AND explicit
/// `execution_model`, `exec_fn`, and `peak_stack_fn` from checker JSON — ZERO silent defaults
/// and ZERO bare-scalar fallback fabrication!
///
/// - Invalid/forged values (`u64::MAX` placeholder, unknown `execution_model`, malformed bound,
///   all-zero `theorem_digest`, model disagreement) fail closed with `AdmissionVerdict::Rejected`.
/// - Missing/incomplete structured `proven_execution_bound` (including bare scalar
///   `proven_step_bound` without structured theorem metadata), diagnostic
///   `statement_checked_unadmitted` output, or any missing/empty `execution_model`, `exec_fn`, or
///   `peak_stack_fn` fails closed into `AdmissionVerdict::ResearchOnly`
///   (`E_ADMISSION_BOUND_REQUIRED` / `E_ADMISSION_MISSING_CHECKER_METADATA`), refusing slot
///   admission.
fn validate_required_checker_metadata_and_bound(
    raw: RequiredCheckerMetadataRaw,
    bundle: &ImplBundle,
    spec_id: SpecId,
    artifact_blake3: Blake3Hex32,
    checker_digest: [u8; 32],
    statement_blake3: [u8; 32],
    policy: &ConsumerAdmissionPolicy,
) -> CheckerMetadataOutcome {
    let RequiredCheckerMetadataRaw {
        proven_execution_bound,
        proven_step_bound,
        execution_model,
        exec_fn,
        peak_stack_fn,
        is_statement_checked_unadmitted,
    } = raw;

    // 1. Validate structured execution bound (and reject forbidden u64::MAX placeholders / malformed
    //    fields fail-closed before any ResearchOnly downgrade).
    let parsed_bound = parse_certified_bound_from_wire(proven_execution_bound, proven_step_bound);
    let (certified_bound, missing_bound_reason) = match parsed_bound {
        ParsedCertifiedBound::Certified {
            bound,
            theorem_digest,
        } => (Some((bound, theorem_digest)), None),
        ParsedCertifiedBound::MissingOrIncomplete(reason) => (None, Some(reason)),
        ParsedCertifiedBound::Invalid(code, reason) => {
            return CheckerMetadataOutcome::Verdict(AdmissionVerdict::Rejected { code, reason });
        }
    };

    let parsed_model = match execution_model.as_deref().map(str::trim).filter(|s| !s.is_empty()) {
        Some(raw_model) => match parse_execution_model_strict(raw_model) {
            Ok(m) => Some(m),
            Err(reason) => {
                return CheckerMetadataOutcome::Verdict(AdmissionVerdict::Rejected {
                    code: "E_WITNESS_INVALID_MODEL".to_string(),
                    reason,
                });
            }
        },
        None => None,
    };

    let parsed_exec_fn = exec_fn
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let parsed_peak_stack_fn = peak_stack_fn
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());

    // 2. Diagnostic `statement_checked_unadmitted` from real `noble-witness-check` never grants
    //    slot admission; downgrade fail-closed to ResearchOnly.
    if is_statement_checked_unadmitted {
        let (code, reason) = if certified_bound.is_none() {
            (
                E_ADMISSION_BOUND_REQUIRED,
                "checker emitted `statement_checked_unadmitted` with no certified execution bound (ResearchOnly — slot admission refused)".to_string(),
            )
        } else {
            (
                E_ADMISSION_MISSING_CHECKER_METADATA,
                "checker emitted diagnostic `statement_checked_unadmitted` without consumer proof admission (ResearchOnly — slot admission refused)".to_string(),
            )
        };
        return CheckerMetadataOutcome::Verdict(build_research_only_verdict(
            MissingMetadataResearchInput {
                bundle,
                spec_id,
                artifact_blake3,
                checker_digest,
                statement_blake3,
                policy,
                provided_model: parsed_model,
                provided_exec_fn: parsed_exec_fn,
                code,
                reason,
            },
        ));
    }

    // 3. Missing or incomplete structured `proven_execution_bound` (including bare scalar
    //    `proven_step_bound` without structured theorem metadata) -> ResearchOnly
    //    (`E_ADMISSION_BOUND_REQUIRED`).
    let Some((bound, theorem_digest)) = certified_bound else {
        return CheckerMetadataOutcome::Verdict(build_research_only_verdict(
            MissingMetadataResearchInput {
                bundle,
                spec_id,
                artifact_blake3,
                checker_digest,
                statement_blake3,
                policy,
                provided_model: parsed_model,
                provided_exec_fn: parsed_exec_fn,
                code: E_ADMISSION_BOUND_REQUIRED,
                reason: missing_bound_reason.unwrap_or_else(|| {
                    "checker output lacks structured proven_execution_bound (ResearchOnly — slot admission refused)".to_string()
                }),
            },
        ));
    };

    // 4. Require explicit execution_model, exec_fn, and peak_stack_fn — ZERO silent defaults!
    let mut missing: Vec<&'static str> = Vec::new();
    if parsed_model.is_none() {
        missing.push("execution_model");
    }
    if parsed_exec_fn.is_none() {
        missing.push("exec_fn");
    }
    if parsed_peak_stack_fn.is_none() {
        missing.push("peak_stack_fn");
    }
    if !missing.is_empty() {
        return CheckerMetadataOutcome::Verdict(build_research_only_verdict(
            MissingMetadataResearchInput {
                bundle,
                spec_id,
                artifact_blake3,
                checker_digest,
                statement_blake3,
                policy,
                provided_model: parsed_model,
                provided_exec_fn: parsed_exec_fn,
                code: E_ADMISSION_MISSING_CHECKER_METADATA,
                reason: format!(
                    "checker output omitted required certified metadata [{}] — silent defaults are forbidden",
                    missing.join(", ")
                ),
            },
        ));
    }

    let (Some(model), Some(exec_fn_str), Some(peak_stack_fn_str)) =
        (parsed_model, parsed_exec_fn, parsed_peak_stack_fn)
    else {
        return CheckerMetadataOutcome::Verdict(AdmissionVerdict::Rejected {
            code: E_ADMISSION_MISSING_CHECKER_METADATA.to_string(),
            reason: "missing required checker metadata".to_string(),
        });
    };

    if bound.execution_model() != &model {
        return CheckerMetadataOutcome::Verdict(AdmissionVerdict::Rejected {
            code: "E_WITNESS_INVALID_BOUND".to_string(),
            reason: format!(
                "proven_execution_bound.execution_model `{}` disagrees with top-level execution_model `{}`",
                bound.execution_model().label(),
                model.label(),
            ),
        });
    }

    CheckerMetadataOutcome::Valid(Box::new(ValidatedCheckerMetadata {
        model,
        bound,
        theorem_digest,
        exec_fn: exec_fn_str,
        peak_stack_fn: peak_stack_fn_str,
    }))
}

/// Strictly validate exit code + stdout JSON from `noble-witness-check verify-package-so --require-replayed`
/// and route strictly through `ConsumerAdmissionPolicy::authorize` -> `AdmissionCapability`.
///
/// - ZERO `u64::MAX` placeholders!
/// - When the checker record lacks a certified execution bound, returns
///   `AdmissionVerdict::ResearchOnly` (`E_ADMISSION_BOUND_REQUIRED`), refusing slot admission!
pub fn parse_package_so_witness_output(
    exit_code: Option<i32>,
    stdout: &[u8],
    bundle: &ImplBundle,
    verified_manifest_stack_bytes: u64,
) -> AdmissionVerdict {
    if exit_code != Some(0) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NONZERO_EXIT".to_string(),
            reason: format!(
                "noble-witness-check verify-package-so exited with {:?}",
                exit_code
            ),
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
        proven_step_bound,
        proven_execution_bound,
        execution_model,
        exec_fn,
        peak_stack_fn,
        isa_required,
    } = parsed;

    if status == "offline_symbol_receipts_format_validated"
        || status == "format_validated_unreplayed"
        || status == "authenticated_unreplayed"
    {
        return AdmissionVerdict::Rejected {
            code: "E_UNREPLAYED_STATUS".to_string(),
            reason: format!("offline/unreplayed status `{status}` cannot be admitted"),
        };
    }

    let is_statement_checked_unadmitted =
        status == "statement_checked_unadmitted" && live_replayed && independent_kernel_verified;
    let is_certified_live_replayed = status == "verified_live_replayed"
        && verification_depth.as_deref() == Some("spec_verified")
        && admitted
        && verified
        && live_replayed
        && independent_kernel_verified;

    if !is_statement_checked_unadmitted && !is_certified_live_replayed {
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
            reason: "checker spec_id != bundle spec_id".to_string(),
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
            reason: "checker contract_id != bundle contract_id".to_string(),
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
            reason: "checker abi_id != bundle abi_id".to_string(),
        };
    }

    let Some(PackageSoSymbolReceiptsWire {
        exported_symbol_count,
        verified_symbol_count,
        replayed_symbol_count,
        all_exported_symbols_bound,
        live_replayed: sr_live_replayed,
        bundle_blake3: sr_bundle_blake3,
    }) = symbol_receipts
    else {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE".to_string(),
            reason: "verify-package-so output missing symbol_receipts summary".to_string(),
        };
    };

    let symbol_count_ok = if is_certified_live_replayed {
        verified_symbol_count == Some(exported_symbol_count)
    } else {
        replayed_symbol_count == Some(exported_symbol_count)
    };
    if !all_exported_symbols_bound || exported_symbol_count == 0 || !symbol_count_ok || !sr_live_replayed
    {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE".to_string(),
            reason: format!(
                "symbol_receipts not fully bound & live replayed (bound={all_exported_symbols_bound}, exported={exported_symbol_count}, verified={verified_symbol_count:?}, replayed={replayed_symbol_count:?}, sr_live_replayed={sr_live_replayed})"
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

    let checker = default_witness_checker_digest();
    let policy = match ConsumerAdmissionPolicy::strict(checker) {
        Ok(p) => p,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: e.code.to_string(),
                reason: e.message,
            };
        }
    };
    let stmt_b3 = *blake3::hash(stdout).as_bytes();

    let ValidatedCheckerMetadata {
        model,
        bound,
        theorem_digest: bound_theorem_digest,
        exec_fn: validated_exec_fn,
        peak_stack_fn: validated_peak_stack_fn,
    } = match validate_required_checker_metadata_and_bound(
        RequiredCheckerMetadataRaw {
            proven_execution_bound,
            proven_step_bound,
            execution_model,
            exec_fn,
            peak_stack_fn,
            is_statement_checked_unadmitted,
        },
        bundle,
        checked_spec.clone(),
        checked_so_hash.clone(),
        checker,
        stmt_b3,
        &policy,
    ) {
        CheckerMetadataOutcome::Valid(v) => *v,
        CheckerMetadataOutcome::Verdict(verdict) => return verdict,
    };

    let Some(mode_str) = verification_mode
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    else {
        return AdmissionVerdict::Rejected {
            code: E_ADMISSION_MISSING_CHECKER_METADATA.to_string(),
            reason: "verify-package-so admitted output missing explicit checker-emitted `verification_mode`"
                .to_string(),
        };
    };
    let sr_b3 = sr_bundle_blake3.unwrap_or_else(|| "unreported".to_string());
    let verified_count = verified_symbol_count.unwrap_or(0);
    let bound_thm_hex = blake3::Hash::from_bytes(bound_theorem_digest).to_hex();
    let summary = format!(
        "noble-witness-check:verify-package-so:{mode_str}:syms={verified_count}/{exported_symbol_count}:stack={verified_manifest_stack_bytes}:bundle={sr_b3}:bound_thm={bound_thm_hex}"
    );

    authorize_adapter_evidence(AdapterAuthorizationInput {
        bundle,
        policy: &policy,
        required_profile: ReleaseProfile::CallableCallee,
        spec_id: checked_spec,
        contract_id: checked_contract,
        abi_id: checked_abi,
        artifact_blake3: checked_so_hash,
        required_isa: isa_required.unwrap_or_else(|| bundle.isa_required()),
        execution_model: model,
        proven_step_bound: Some(bound),
        proven_stack_bytes: verified_manifest_stack_bytes,
        exec_fn: validated_exec_fn,
        peak_stack_fn_name: validated_peak_stack_fn,
        entry_precondition: "PackageSo.lms_manifest_entry_pre".to_string(),
        target_offset: 0,
        transitive_deps: Vec::new(),
        checker_digest: checker,
        statement_blake3: stmt_b3,
        spec_verified: true,
        checker_summary: summary,
    })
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
/// and route strictly through `ConsumerAdmissionPolicy::authorize` -> `AdmissionCapability`.
///
/// - ZERO `u64::MAX` placeholders!
/// - When the checker record lacks a certified execution bound, returns
///   `AdmissionVerdict::ResearchOnly` (`E_ADMISSION_BOUND_REQUIRED`), refusing slot admission!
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
        replayed_symbol_count,
        verified_symbol_count,
        symbols,
        symbol_receipts,
        static_stack_bound_bytes,
        proven_step_bound,
        proven_execution_bound,
        execution_model,
        exec_fn,
        peak_stack_fn,
        isa_required,
    } = parsed;

    if schema != NPKG_WITNESS_SCHEMA {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_BAD_SCHEMA".to_string(),
            reason: format!("verify-npkg schema `{schema}` != expected `{NPKG_WITNESS_SCHEMA}`"),
        };
    }

    if status == "verified_static_unreplayed"
        || status == "offline_symbol_receipts_format_validated"
        || status == "format_validated_unreplayed"
        || status == "authenticated_unreplayed"
    {
        return AdmissionVerdict::Rejected {
            code: "E_UNREPLAYED_STATUS".to_string(),
            reason: format!("static/unreplayed status `{status}` cannot be admitted"),
        };
    }

    let is_statement_checked_unadmitted =
        status == "statement_checked_unadmitted" && live_replayed && independent_kernel_verified;
    let is_certified_live_replayed = status == "verified_live_replayed"
        && verification_depth.as_deref() == Some("spec_verified")
        && admitted
        && verified
        && live_replayed
        && independent_kernel_verified;

    if !is_statement_checked_unadmitted && !is_certified_live_replayed {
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
            reason: "checker spec_id != bundle spec_id".to_string(),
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
            reason: "checker contract_id != bundle contract_id".to_string(),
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
            reason: "checker abi_id != bundle abi_id".to_string(),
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

    let symbol_counts_ok = if is_certified_live_replayed {
        exported_symbol_count > 0 && exported_symbol_count == verified_symbol_count
    } else {
        exported_symbol_count > 0 && replayed_symbol_count == Some(exported_symbol_count)
    };
    if !symbol_counts_ok {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE".to_string(),
            reason: format!(
                "verify-npkg symbol coverage incomplete (exported={exported_symbol_count}, verified={verified_symbol_count}, replayed={replayed_symbol_count:?})"
            ),
        };
    }

    let complete = if is_certified_live_replayed {
        symbol_receipts.as_ref().is_some_and(|sr| {
            sr["live_replayed"] == true
                && sr["all_exported_symbols_bound"] == true
                && sr["exported_symbol_count"] == exported_symbol_count
                && sr["verified_symbol_count"] == exported_symbol_count
        })
    } else {
        symbol_receipts.as_ref().is_none_or(|sr| {
            sr["live_replayed"] == true
                && sr["all_exported_symbols_bound"] == true
                && sr["exported_symbol_count"] == exported_symbol_count
                && sr["replayed_symbol_count"] == exported_symbol_count
        })
    };
    if !complete {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE".to_string(),
            reason: "verify-npkg requires a matching complete replayed symbol summary".to_string(),
        };
    }

    let Some(proven_stack_bytes) =
        static_stack_bound_bytes.or_else(|| max_stack_from_npkg_symbols(&symbols))
    else {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_STACK_MISSING".to_string(),
            reason: "missing checker stack bound".to_string(),
        };
    };

    let checker = default_witness_checker_digest();
    let policy = match ConsumerAdmissionPolicy::strict(checker) {
        Ok(p) => p,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: e.code.to_string(),
                reason: e.message,
            };
        }
    };
    let stmt_b3 = *blake3::hash(stdout).as_bytes();

    let ValidatedCheckerMetadata {
        model,
        bound,
        theorem_digest: bound_theorem_digest,
        exec_fn: validated_exec_fn,
        peak_stack_fn: validated_peak_stack_fn,
    } = match validate_required_checker_metadata_and_bound(
        RequiredCheckerMetadataRaw {
            proven_execution_bound,
            proven_step_bound,
            execution_model,
            exec_fn,
            peak_stack_fn,
            is_statement_checked_unadmitted,
        },
        bundle,
        checked_spec.clone(),
        checked_npkg_hash.clone(),
        checker,
        stmt_b3,
        &policy,
    ) {
        CheckerMetadataOutcome::Valid(v) => *v,
        CheckerMetadataOutcome::Verdict(verdict) => return verdict,
    };

    let bound_thm_hex = blake3::Hash::from_bytes(bound_theorem_digest).to_hex();
    let summary = format!(
        "noble-witness-check:verify-npkg:syms={verified_symbol_count}/{exported_symbol_count}:hdr={}:art={}:so={}:exec={}:off={exec_text_off}:len={exec_text_len}:bound_thm={bound_thm_hex}",
        checked_header.to_hex(),
        checked_art.to_hex(),
        checked_so.to_hex(),
        checked_exec_text.to_hex(),
    );

    authorize_adapter_evidence(AdapterAuthorizationInput {
        bundle,
        policy: &policy,
        required_profile: ReleaseProfile::CallableCallee,
        spec_id: checked_spec,
        contract_id: checked_contract,
        abi_id: checked_abi,
        artifact_blake3: checked_npkg_hash,
        required_isa: isa_required.unwrap_or_else(|| bundle.isa_required()),
        execution_model: model,
        proven_step_bound: Some(bound),
        proven_stack_bytes,
        exec_fn: validated_exec_fn,
        peak_stack_fn_name: validated_peak_stack_fn,
        entry_precondition: "Npkg.lms_entry_pre".to_string(),
        target_offset: 0,
        transitive_deps: Vec::new(),
        checker_digest: checker,
        statement_blake3: stmt_b3,
        spec_verified: true,
        checker_summary: summary,
    })
}

impl AdmissionVerifierPort for SubprocessWitnessVerifier {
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

        // Read the LMS-signed manifest ONCE into memory (zero TOCTOU) and stage those exact bytes.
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
                        "failed reading Option B manifest `{}`",
                        self.config.manifest_path.display()
                    ),
                };
            }
        };

        let seq = NEXT_STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let b3_hex = bundle.bundle_blake3().to_hex();
        let ndjson_path = staging_dir.join(format!("optb-{pid}-{b3_hex}-{seq}.ndjson"));
        let staged_manifest_path =
            staging_dir.join(format!("optb-{pid}-{b3_hex}-{seq}.manifest.json"));

        let ndjson_bytes: Vec<u8> = match &self.config.ndjson_export_path {
            Some(export_path) => {
                let raw_ref = bundle.witness_payload().as_bytes();
                if let Err(err) = reject_duplicate_json_keys(raw_ref) {
                    return AdmissionVerdict::Rejected {
                        code: "E_OPTB_NDJSON_REF_JSON".to_string(),
                        reason: err.to_string(),
                    };
                }
                let parsed_ref: OptionBNdjsonRefWire = match serde_json::from_slice(raw_ref) {
                    Ok(v) => v,
                    Err(err) => {
                        return AdmissionVerdict::Rejected {
                            code: "E_OPTB_NDJSON_REF_JSON".to_string(),
                            reason: format!(
                                "out-of-band Option B ndjson_export_path requires bundle.witness_payload = {{\"ndjson_blake3\":\"<64-hex>\"}}: {err}"
                            ),
                        };
                    }
                };
                let expected_ndjson_b3 = match Blake3Hex32::parse_hex(&parsed_ref.ndjson_blake3) {
                    Ok(h) => h,
                    Err(err) => {
                        return AdmissionVerdict::Rejected {
                            code: "E_OPTB_NDJSON_REF_HASH".to_string(),
                            reason: format!("invalid ndjson_blake3: {err}"),
                        };
                    }
                };
                let file_bytes =
                    match read_regular_file_nofollow(export_path, MAX_OPTION_B_NDJSON_BYTES) {
                        Ok(b) => b,
                        Err(ReadRegularFileError::SymlinkAttack(msg)) => {
                            return AdmissionVerdict::Rejected {
                                code: "E_OPTB_NDJSON_SYMLINK".to_string(),
                                reason: msg,
                            };
                        }
                        Err(ReadRegularFileError::Other) => {
                            return AdmissionVerdict::Rejected {
                                code: "E_OPTB_NDJSON_READ".to_string(),
                                reason: format!(
                                    "failed reading Option B NDJSON export `{}`",
                                    export_path.display()
                                ),
                            };
                        }
                    };
                let actual_ndjson_b3 = Blake3Hex32::of_bytes(&file_bytes);
                if actual_ndjson_b3 != expected_ndjson_b3 {
                    return AdmissionVerdict::Rejected {
                        code: "E_OPTB_NDJSON_HASH_MISMATCH".to_string(),
                        reason: format!(
                            "Option B NDJSON file BLAKE3 `{}` != bundle witness ndjson_blake3 `{}`",
                            actual_ndjson_b3.to_hex(),
                            expected_ndjson_b3.to_hex()
                        ),
                    };
                }
                file_bytes
            }
            None => bundle.witness_payload().as_bytes().to_vec(),
        };

        if let Err(reason) = write_new_nofollow_temp_mode(&ndjson_path, &ndjson_bytes, None) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_WRITE".to_string(),
                reason,
            };
        }
        if let Err(reason) =
            write_new_nofollow_temp_mode(&staged_manifest_path, &manifest_bytes, None)
        {
            let _ = cleanup_staged_file(&ndjson_path);
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_WRITE".to_string(),
                reason,
            };
        }

        let mut cmd = Command::new(&self.config.binary_path);
        cmd.arg("verify-option-b-export")
            .arg("--ndjson")
            .arg(&ndjson_path)
            .arg("--manifest")
            .arg(&staged_manifest_path)
            .arg("--lms-pubkey-hex")
            .arg(&self.config.lms_pubkey_hex)
            .arg("--target-theorem")
            .arg(&self.config.target_theorem)
            .arg("--artifact-def")
            .arg(&self.config.artifact_def)
            .arg("--artifact-len")
            .arg(bundle.artifact_bytes().len().to_string())
            .arg("--candidate-ssa-blake3")
            .arg(&self.config.candidate_ssa_blake3)
            .arg("--artifact-blake3")
            .arg(bundle.artifact_blake3().to_hex())
            .arg("--expected-prop-merkle")
            .arg(&self.config.expected_prop_merkle)
            .arg("--ssa")
            .arg(&self.config.ssa_path)
            .arg("--prog-def")
            .arg(&self.config.prog_def)
            .arg("--entry-pre-def")
            .arg(&self.config.entry_pre_def)
            .arg("--nonvacuous-theorem")
            .arg(&self.config.nonvacuous_theorem)
            .arg("--live-replay")
            .arg("--timeout-ms")
            .arg(self.config.timeout_ms.to_string());

        if self.config.artifact_chunked {
            cmd.arg("--artifact-chunked");
        }
        if let (Some(sd), Some(sa)) = (&self.config.spec_def, &self.config.spec_ast_blake3) {
            cmd.arg("--spec-def")
                .arg(sd)
                .arg("--spec-ast-blake3")
                .arg(sa);
        }
        if let Some(lean_bin) = &self.config.lean_bin {
            cmd.arg("--lean-bin").arg(lean_bin);
        }

        let output_res = run_bounded_subprocess(&mut cmd, self.config.timeout_ms);
        let nd_cleanup = cleanup_staged_file(&ndjson_path);
        let mf_cleanup = cleanup_staged_file(&staged_manifest_path);
        if let Err(cleanup_err) = nd_cleanup.and(mf_cleanup) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_CLEANUP".to_string(),
                reason: cleanup_err,
            };
        }

        match output_res {
            Ok(out) => parse_option_b_certification_output(
                out.exit_code,
                &out.stdout,
                bundle,
                &manifest_bytes,
                &self.config,
            ),
            Err(err) => reject_subprocess_error(err, "noble-witness-check verify-option-b-export"),
        }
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
            let _ = cleanup_staged_file(&so_path);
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
                                reason: format!("failed reading pubkey JSON `{}`", pk_path.display()),
                            };
                        }
                    };
                if let Err(err) = reject_duplicate_json_keys(&pk_bytes) {
                    return AdmissionVerdict::Rejected {
                        code: "E_WITNESS_PUBKEY_JSON".to_string(),
                        reason: err.to_string(),
                    };
                }
                let staged_pk =
                    staging_dir.join(format!("candidate-{pid}-{b3_hex}-{seq}.pubkey.json"));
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
        if let Err(reason) = write_new_nofollow_temp_mode(&npkg_path, bundle.artifact_bytes(), None)
        {
            if let Some(ref pk) = staged_pubkey_path {
                let _ = cleanup_staged_file(pk);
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
                let _ = cleanup_staged_file(&npkg_path);
                if let Some(ref pk) = staged_pubkey_path {
                    let _ = cleanup_staged_file(pk);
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
mod p2_3_structured_bound_unit_tests {
    use super::*;
    use crate::core::ImplBundleParams;

    fn sample_bundle(bytes: &[u8], claimed_step: u64) -> ImplBundle {
        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"p2-3-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"p2-3-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"p2-3-abi"));
        ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id,
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: claimed_step,
            claimed_stack_bytes: 64,
            artifact_bytes: bytes.to_vec(),
            witness_payload: "p2-3-unit".to_string(),
        })
        .expect("build sample bundle")
    }

    fn structured_bound_json(step: u64, model: &str, thm_digest: &str) -> serde_json::Value {
        serde_json::json!({
            "unit": "inclusive_native_instructions",
            "expr_json": format!("{{\"op\":\"const\",\"value\":\"{step}\"}}"),
            "execution_model": model,
            "accounting_rule": "inclusive_native_insn_count",
            "theorem_ref": "NobleCert.step_bound",
            "theorem_digest": thm_digest,
        })
    }

    fn base_package_so_json(bundle: &ImplBundle) -> serde_json::Value {
        serde_json::json!({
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
            "execution_model": "x86_64_store_world",
            "exec_fn": "ExecStoreWorldLinked",
            "peak_stack_fn": "peakStack",
            "verification_mode": "live_option_b_dual_kernel_replayed",
            "symbol_receipts": {
                "exported_symbol_count": 2,
                "verified_symbol_count": 2,
                "all_exported_symbols_bound": true,
                "live_replayed": true,
                "bundle_blake3": bundle.artifact_blake3().to_hex()
            }
        })
    }

    fn base_npkg_json(bundle: &ImplBundle) -> serde_json::Value {
        let hdr = Blake3Hex32::of_bytes(b"hdr").to_hex();
        let art = Blake3Hex32::of_bytes(b"art").to_hex();
        let so = Blake3Hex32::of_bytes(b"so").to_hex();
        let txt = Blake3Hex32::of_bytes(b"txt").to_hex();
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
            "header_blake3": hdr,
            "spec_id": bundle.spec_id().to_hex(),
            "contract_id": bundle.contract_id().to_hex(),
            "abi_id": bundle.abi_id().to_hex(),
            "artifact_blake3": art,
            "so_blake3": so,
            "exec_text_blake3": txt,
            "exec_text_off": 4096,
            "exec_text_len": 4096,
            "execution_model": "x86_64_store_world",
            "exec_fn": "ExecStoreWorldLinked",
            "peak_stack_fn": "peakStack",
            "exported_symbol_count": 2,
            "verified_symbol_count": 2,
            "symbols": [{"name": "k", "stack_bound_bytes": 64}],
            "symbol_receipts": {
                "exported_symbol_count": 2,
                "verified_symbol_count": 2,
                "all_exported_symbols_bound": true,
                "live_replayed": true
            }
        })
    }

    #[test]
    fn structured_bound_admits_and_bare_scalar_fails_closed_to_research_only() {
        let thm_digest = Blake3Hex32::of_bytes(b"real-bound-theorem").to_hex();

        // 1. Positive structured bound admission (.so + .npkg)
        let so_bundle = sample_bundle(b"so-structured-ok", 64);
        let mut so_ok = base_package_so_json(&so_bundle);
        so_ok["proven_execution_bound"] = structured_bound_json(64, "x86_64_store_world", &thm_digest);
        let so_bytes = serde_json::to_vec(&so_ok).expect("serialize");
        match parse_package_so_witness_output(Some(0), &so_bytes, &so_bundle, 64) {
            AdmissionVerdict::Verified(rcpt) => {
                assert_eq!(rcpt.proven_step_bound_at_min(), 64);
                assert!(rcpt.checker_summary().contains(&thm_digest));
            }
            other => panic!("expected Verified for structured .so bound, got {other:?}"),
        }

        let npkg_bundle = sample_bundle(b"npkg-structured-ok", 48);
        let mut npkg_ok = base_npkg_json(&npkg_bundle);
        npkg_ok["proven_execution_bound"] = structured_bound_json(48, "x86_64_store_world", &thm_digest);
        let npkg_bytes = serde_json::to_vec(&npkg_ok).expect("serialize");
        match parse_npkg_witness_output(Some(0), &npkg_bytes, &npkg_bundle) {
            AdmissionVerdict::Verified(rcpt) => {
                assert_eq!(rcpt.proven_step_bound_at_min(), 48);
                assert!(rcpt.checker_summary().contains(&thm_digest));
            }
            other => panic!("expected Verified for structured .npkg bound, got {other:?}"),
        }

        // 2. Bare scalar `proven_step_bound` without structured `proven_execution_bound` MUST fail
        //    closed to ResearchOnly (`E_ADMISSION_BOUND_REQUIRED`) on BOTH `.so` and `.npkg`!
        let mut so_scalar = base_package_so_json(&so_bundle);
        so_scalar["proven_step_bound"] = serde_json::json!(64);
        let so_scalar_bytes = serde_json::to_vec(&so_scalar).expect("serialize");
        match parse_package_so_witness_output(Some(0), &so_scalar_bytes, &so_bundle, 64) {
            AdmissionVerdict::ResearchOnly {
                code,
                reason: _,
                evidence: _,
            } => {
                assert_eq!(code, E_ADMISSION_BOUND_REQUIRED);
            }
            other => panic!("bare scalar .so bound must fail closed to ResearchOnly, got {other:?}"),
        }

        let mut npkg_scalar = base_npkg_json(&npkg_bundle);
        npkg_scalar["proven_step_bound"] = serde_json::json!(48);
        let npkg_scalar_bytes = serde_json::to_vec(&npkg_scalar).expect("serialize");
        match parse_npkg_witness_output(Some(0), &npkg_scalar_bytes, &npkg_bundle) {
            AdmissionVerdict::ResearchOnly {
                code,
                reason: _,
                evidence: _,
            } => {
                assert_eq!(code, E_ADMISSION_BOUND_REQUIRED);
            }
            other => panic!("bare scalar .npkg bound must fail closed to ResearchOnly, got {other:?}"),
        }
    }

    #[test]
    fn omitting_any_structured_bound_field_fails_closed_to_research_only_and_invalid_values_reject() {
        let thm_digest = Blake3Hex32::of_bytes(b"real-bound-theorem-2").to_hex();
        let npkg_bundle = sample_bundle(b"npkg-missing-fields", 64);

        for omitted in [
            "unit",
            "expr_json",
            "execution_model",
            "accounting_rule",
            "theorem_ref",
            "theorem_digest",
        ] {
            let mut payload = base_npkg_json(&npkg_bundle);
            let mut bound = structured_bound_json(64, "x86_64_store_world", &thm_digest);
            bound.as_object_mut().expect("obj").remove(omitted);
            payload["proven_execution_bound"] = bound;
            let bytes = serde_json::to_vec(&payload).expect("serialize");
            match parse_npkg_witness_output(Some(0), &bytes, &npkg_bundle) {
                AdmissionVerdict::ResearchOnly {
                    code,
                    reason,
                    evidence: _,
                } => {
                    assert_eq!(code, E_ADMISSION_BOUND_REQUIRED, "omitted `{omitted}`");
                    assert!(reason.contains(omitted), "reason should name `{omitted}`: {reason}");
                }
                other => panic!("omitting `{omitted}` must yield ResearchOnly, got {other:?}"),
            }
        }

        // All-zero theorem_digest -> hard Rejected
        let mut zero_digest = base_npkg_json(&npkg_bundle);
        zero_digest["proven_execution_bound"] =
            structured_bound_json(64, "x86_64_store_world", &"00".repeat(32));
        let bytes = serde_json::to_vec(&zero_digest).expect("serialize");
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &bytes, &npkg_bundle),
            AdmissionVerdict::Rejected { ref code, reason: _ } if code == "E_WITNESS_INVALID_BOUND"
        ));

        // Model disagreement between bound and top-level execution_model -> hard Rejected
        let mut model_mismatch = base_npkg_json(&npkg_bundle);
        model_mismatch["proven_execution_bound"] =
            structured_bound_json(64, "x86_64_regalloc_linked", &thm_digest);
        let bytes = serde_json::to_vec(&model_mismatch).expect("serialize");
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &bytes, &npkg_bundle),
            AdmissionVerdict::Rejected { ref code, reason: _ } if code == "E_WITNESS_INVALID_BOUND"
        ));

        // u64::MAX placeholder inside expr_json -> hard Rejected (`E_BOUND_PLACEHOLDER_FORBIDDEN`)
        let mut max_expr = base_npkg_json(&npkg_bundle);
        max_expr["proven_execution_bound"] =
            structured_bound_json(u64::MAX, "x86_64_store_world", &thm_digest);
        let bytes = serde_json::to_vec(&max_expr).expect("serialize");
        assert!(matches!(
            parse_npkg_witness_output(Some(0), &bytes, &npkg_bundle),
            AdmissionVerdict::Rejected { ref code, reason: _ } if code == "E_BOUND_PLACEHOLDER_FORBIDDEN"
        ));
    }

    #[test]
    fn package_so_admitted_output_missing_or_blank_verification_mode_fails_closed() {
        let thm_digest = Blake3Hex32::of_bytes(b"real-bound-theorem-mode").to_hex();
        let so_bundle = sample_bundle(b"so-missing-mode", 64);

        let mut missing_mode = base_package_so_json(&so_bundle);
        missing_mode["proven_execution_bound"] =
            structured_bound_json(64, "x86_64_store_world", &thm_digest);
        missing_mode
            .as_object_mut()
            .expect("obj")
            .remove("verification_mode");
        let missing_bytes = serde_json::to_vec(&missing_mode).expect("serialize");
        match parse_package_so_witness_output(Some(0), &missing_bytes, &so_bundle, 64) {
            AdmissionVerdict::Rejected { code, reason } => {
                assert_eq!(code, E_ADMISSION_MISSING_CHECKER_METADATA);
                assert!(
                    reason.contains("verification_mode"),
                    "expected verification_mode diagnostic, got: {reason}"
                );
            }
            other => panic!("missing verification_mode MUST fail closed, got {other:?}"),
        }

        let mut blank_mode = base_package_so_json(&so_bundle);
        blank_mode["proven_execution_bound"] =
            structured_bound_json(64, "x86_64_store_world", &thm_digest);
        blank_mode["verification_mode"] = serde_json::json!("   ");
        let blank_bytes = serde_json::to_vec(&blank_mode).expect("serialize");
        match parse_package_so_witness_output(Some(0), &blank_bytes, &so_bundle, 64) {
            AdmissionVerdict::Rejected { code, reason } => {
                assert_eq!(code, E_ADMISSION_MISSING_CHECKER_METADATA);
                assert!(
                    reason.contains("verification_mode"),
                    "expected verification_mode diagnostic, got: {reason}"
                );
            }
            other => panic!("blank verification_mode MUST fail closed, got {other:?}"),
        }
    }
}
