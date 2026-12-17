#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Consumer-Owned `T2_PORTABLE_BYTECODE` WebAssembly PCC Statement
//! & Receipt Admission Core (`r[WASMCT-PCC-01]`, `r[METAAUD-WASM-01]`).
//!
//! Binds raw `.wasm` binary modules directly to `NobleCoreWasmModuleSem.lean`
//! (`NobleCoreWasmModuleSem.validateWasmModule_sound` + `canonicalWasmT2Boundary`) and
//! Verus-verified `noble_pcc_elf_core::tcb_parsers::wasm_interp_core`:
//! - Enforces `T2_PORTABLE_BYTECODE` strictly (never permitting `T1_NATIVE_BYTES` spoofing).
//! - Validates raw `.wasm` bytes directly through Verus-verified `wasm_interp_core`
//!   (header, ascending non-duplicate sections, 5th-byte ULEB128 `<= 0x0f`, linear-memory
//!   ceiling `<= 65536` pages, strict `WasmImportAllowlistPolicy`, export presence, AND
//!   canonical guarded `i32.wrap_i64` across EVERY code body in the module).
//! - Unconditionally mandates `WasmT2ResidualAssumption::WasmHostJit` for host-JIT execution
//!   (or `WasmT2ResidualAssumption::WasmVerifiedInterpreter` when executing strictly through
//!   Verus-verified `wasm_interp_core` with zero host JIT).
//! - Zero `Deserialize` on proof witnesses (`ConsumerWasmT2Statement`, `AdmittedWasmT2Receipt`),
//!   private fields, and zero `..` struct wildcards.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use noble_pcc_elf_core::tcb_parsers::wasm_interp_core::{
    check_guarded_i32_wrap_i64_ops, decode_wasm_body_ops, exec_wasm_ops_bounded,
    find_exported_func_core, init_func_locals_from_body, lookup_code_body_span_core,
    skip_code_body_locals_prefix, validate_wasm_module_core, WasmCoreOp, WasmCoreVal,
    WasmCtrlFrame, WasmCtrlKind, WasmCtrlTarget, WasmExecOutcome, WasmImportAllowlistPolicy,
    WasmInterpError, WasmModuleSummary, WASM_CORE_PAGE_SIZE,
};

use crate::pqc_lms::{ct_root_eq, verify_lms_signature, LmsPublicKey, LmsSignature};

pub const WASM_T2_TIER_CANONICAL: &str = "T2_PORTABLE_BYTECODE";
pub const WASM_T2_SEMANTICS_MODULE: &str = "NobleCoreWasmModuleSem";
pub const WASM_T2_VALIDATOR_FN: &str = "NobleCoreWasmModuleSem.validateWasmModule";
pub const WASM_T2_SOUNDNESS_THEOREM: &str = "NobleCoreWasmModuleSem.validateWasmModule_sound";
pub const WASM_T2_BOUNDARY_CONST: &str = "NobleCoreWasmModuleSem.canonicalWasmT2Boundary";
pub const WASM_T2_ARTIFACT_DOMAIN: &str = "noble-wasm-module-artifact/v1";
pub const WASM_T2_STATEMENT_DOMAIN: &str = "noble-wasm-t2-statement/v1";
pub const WASM_T2_RECEIPT_DOMAIN: &str = "noble-wasm-t2-receipt/v1";
pub const WASM_T2_RECEIPT_SCHEMA: &str = "noble-wasm-t2-receipt/v1";
pub const WASM_T2_STRUCTURAL_ONLY_MODE: &str = "structural_only_unverified";
pub const WASM_T2_LIVE_REPLAYED_MODE: &str = "triple_kernel_live_replayed";
pub const WASM_T2_LMS_SIGN_DOMAIN: &[u8] = b"noble-wasm-t2-lms-auth/v1\0";
pub const WASM_T2_NANODA_STACK_BYTES: u64 = 8_388_608;
pub const WASM_T2_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

pub const E_WASM_T2_TIER_FORBIDDEN: &str = "E_WASM_T2_TIER_FORBIDDEN";
pub const E_WASM_T2_MISSING_HOST_JIT_RESIDUAL: &str = "E_WASM_T2_MISSING_HOST_JIT_RESIDUAL";
pub const E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL: &str =
    "E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL";
pub const E_WASM_T2_MISSING_BASELINE_RESIDUAL: &str = "E_WASM_T2_MISSING_BASELINE_RESIDUAL";
pub const E_WASM_T2_RESIDUAL_MISMATCH: &str = "E_WASM_T2_RESIDUAL_MISMATCH";
pub const E_WASM_T2_ROGUE_IMPORT: &str = "E_WASM_T2_ROGUE_IMPORT";
pub const E_WASM_T2_ULEB128_OVERFLOW: &str = "E_WASM_T2_ULEB128_OVERFLOW";
pub const E_WASM_T2_UNGUARDED_WRAP: &str = "E_WASM_T2_UNGUARDED_WRAP";
pub const E_WASM_T2_INVALID_MODULE: &str = "E_WASM_T2_INVALID_MODULE";
pub const E_WASM_T2_EXPORT_NOT_FOUND: &str = "E_WASM_T2_EXPORT_NOT_FOUND";
pub const E_WASM_T2_INVALID_EXPORT_NAME: &str = "E_WASM_T2_INVALID_EXPORT_NAME";
pub const E_WASM_T2_SEMANTICS_MISMATCH: &str = "E_WASM_T2_SEMANTICS_MISMATCH";
pub const E_WASM_T2_BINDING_MISMATCH: &str = "E_WASM_T2_BINDING_MISMATCH";
pub const E_WASM_T2_FORBIDDEN_AXIOM: &str = "E_WASM_T2_FORBIDDEN_AXIOM";
pub const E_WASM_T2_KERNEL_GATE_FAILED: &str = "E_WASM_T2_KERNEL_GATE_FAILED";
pub const E_WASM_T2_RECEIPT_DIGEST_MISMATCH: &str = "E_WASM_T2_RECEIPT_DIGEST_MISMATCH";
pub const E_WASM_T2_LMS_AUTH_FAILED: &str = "E_WASM_T2_LMS_AUTH_FAILED";
pub const E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN: &str = "E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN";
pub const E_WASM_T2_UNSUPPORTED_EXEC_MODE: &str = "E_WASM_T2_UNSUPPORTED_EXEC_MODE";
pub const E_WASM_T2_EXECUTION_FAILED: &str = "E_WASM_T2_EXECUTION_FAILED";

/// Structured fail-closed error emitted by `T2_PORTABLE_BYTECODE` WASM PCC admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmT2AdmissionError {
    pub code: &'static str,
    pub message: String,
}

impl WasmT2AdmissionError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for WasmT2AdmissionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Closed residual TCB assumptions for `T2_PORTABLE_BYTECODE` WebAssembly artifacts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResidualAssumption {
    PhysicalCpuSilicon,
    MicroarchitecturalSideChannels,
    PinnedExternalVerifierBinaries,
    /// Mandatory for host browser/WASI/Bun JIT execution (`host_wasm_jit_outside_lean_tcb`).
    WasmHostJit,
    /// Zero-JIT execution strictly inside Verus-verified `wasm_interp_core`.
    WasmVerifiedInterpreter,
}

impl ResidualAssumption {
    pub const fn canonical_str(self) -> &'static str {
        match self {
            Self::PhysicalCpuSilicon => "physical_cpu_silicon",
            Self::MicroarchitecturalSideChannels => "microarchitectural_side_channels",
            Self::PinnedExternalVerifierBinaries => "pinned_external_verifier_binaries",
            Self::WasmHostJit => "host_wasm_jit_outside_lean_tcb",
            Self::WasmVerifiedInterpreter => "wasm_verified_interpreter",
        }
    }

    pub fn parse_canonical(token: &str) -> Option<Self> {
        match token {
            "physical_cpu_silicon" => Some(Self::PhysicalCpuSilicon),
            "microarchitectural_side_channels" => Some(Self::MicroarchitecturalSideChannels),
            "pinned_external_verifier_binaries" => Some(Self::PinnedExternalVerifierBinaries),
            "host_wasm_jit_outside_lean_tcb" | "HostWasmJitOutsideLeanTcb" | "WasmHostJit" => {
                Some(Self::WasmHostJit)
            }
            "wasm_verified_interpreter" | "WasmVerifiedInterpreter" => {
                Some(Self::WasmVerifiedInterpreter)
            }
            _ => None,
        }
    }

    /// Canonical mandatory residual assumption set for host-JIT `T2_PORTABLE_BYTECODE`.
    pub fn mandatory_for_host_jit() -> [Self; 4] {
        [
            Self::PhysicalCpuSilicon,
            Self::MicroarchitecturalSideChannels,
            Self::PinnedExternalVerifierBinaries,
            Self::WasmHostJit,
        ]
    }

    /// Canonical mandatory residual assumption set for zero-JIT Verus `wasm_interp_core`.
    pub fn mandatory_for_verified_interp() -> [Self; 4] {
        [
            Self::PhysicalCpuSilicon,
            Self::MicroarchitecturalSideChannels,
            Self::PinnedExternalVerifierBinaries,
            Self::WasmVerifiedInterpreter,
        ]
    }
}

/// Closed execution environment mode for `T2_PORTABLE_BYTECODE` WASM artifacts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmT2ExecutionMode {
    /// Browser / WASI / Bun host JIT execution — MUST declare `ResidualAssumption::WasmHostJit`.
    HostWasmJit,
    /// Zero-JIT execution through Verus-verified `wasm_interp_core` — MUST declare
    /// `ResidualAssumption::WasmVerifiedInterpreter`.
    VerifiedWasmInterpCore,
}

impl WasmT2ExecutionMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::HostWasmJit => "host_wasm_jit",
            Self::VerifiedWasmInterpCore => "verified_wasm_interp_core",
        }
    }

    pub const fn host_wasm_jit_outside_lean_tcb(self) -> bool {
        match self {
            Self::HostWasmJit => true,
            Self::VerifiedWasmInterpCore => false,
        }
    }
}

/// Consumer-pinned inputs for deriving a `NobleCoreWasmModuleSem` `T2_PORTABLE_BYTECODE` statement.
#[derive(Clone, Debug)]
pub struct ConsumerWasmT2Spec<'a> {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub export_name: &'a str,
    pub wasm_bytes: &'a [u8],
    pub import_policy: WasmImportAllowlistPolicy,
    pub execution_mode: WasmT2ExecutionMode,
    pub declared_residuals: &'a [ResidualAssumption],
}

/// Sealed consumer-owned `NobleCoreWasmModuleSem` statement binding (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerWasmT2Statement {
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    ssa_blake3: [u8; 32],
    wasm_raw_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    statement_blake3: [u8; 32],
    export_name: String,
    import_policy: WasmImportAllowlistPolicy,
    execution_mode: WasmT2ExecutionMode,
    residual_assumptions: Vec<ResidualAssumption>,
    module_summary: WasmModuleSummary,
    lean_statement_signature: String,
}

impl ConsumerWasmT2Statement {
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn contract_id(&self) -> &[u8; 32] { &self.contract_id }
    pub const fn abi_id(&self) -> &[u8; 32] { &self.abi_id }
    pub const fn ssa_blake3(&self) -> &[u8; 32] { &self.ssa_blake3 }
    pub const fn wasm_raw_blake3(&self) -> &[u8; 32] { &self.wasm_raw_blake3 }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn statement_blake3(&self) -> &[u8; 32] { &self.statement_blake3 }
    pub fn export_name(&self) -> &str { &self.export_name }
    pub const fn import_policy(&self) -> WasmImportAllowlistPolicy { self.import_policy }
    pub const fn execution_mode(&self) -> WasmT2ExecutionMode { self.execution_mode }
    pub fn residual_assumptions(&self) -> &[ResidualAssumption] { &self.residual_assumptions }
    pub const fn module_summary(&self) -> WasmModuleSummary { self.module_summary }
    pub fn lean_statement_signature(&self) -> &str { &self.lean_statement_signature }
}

/// Untrusted `T2_PORTABLE_BYTECODE` receipt candidate submitted for consumer admission.
#[derive(Clone, Debug)]
pub struct UntrustedWasmT2ReceiptInput<'a> {
    pub schema: &'a str,
    pub verification_tier: &'a str,
    pub semantics_module: &'a str,
    pub soundness_theorem: &'a str,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub wasm_raw_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub statement_blake3: [u8; 32],
    pub export_name: &'a str,
    pub residual_assumptions: &'a [ResidualAssumption],
    pub axioms: &'a [&'a str],
    pub nanoda_passed: bool,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_passed: bool,
    pub leanchecker_paranoid_passed: bool,
    pub live_replayed: bool,
    pub receipt_blake3: Option<[u8; 32]>,
}

/// Private-constructor cryptographic/live-replay admission token for `T2_PORTABLE_BYTECODE` WASM.
///
/// ZERO `Deserialize`, ZERO raw-boolean constructor: can ONLY be minted by real SP 800-208 LMS
/// cryptographic verification over the consumer statement (`verify_lms_signature`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedWasmT2LiveReplayToken {
    statement_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    wasm_raw_blake3: [u8; 32],
    lms_pubkey_blake3: String,
    lms_signature_blake3: String,
}

impl VerifiedWasmT2LiveReplayToken {
    /// Mint a `VerifiedWasmT2LiveReplayToken` strictly by verifying a real NIST SP 800-208 /
    /// RFC 8554 LMS signature over [`wasm_t2_lms_signing_message(stmt)`].
    pub fn verify_lms_signature(
        stmt: &ConsumerWasmT2Statement,
        pubkey: &LmsPublicKey,
        sig: &LmsSignature,
    ) -> Result<Self, WasmT2AdmissionError> {
        let msg = wasm_t2_lms_signing_message(stmt);
        let verified = verify_lms_signature(pubkey, sig, &msg).map_err(|e| {
            WasmT2AdmissionError::new(
                E_WASM_T2_LMS_AUTH_FAILED,
                format!("WASM T2 LMS signature verification failed: {e}"),
            )
        })?;
        Ok(Self {
            statement_blake3: *stmt.statement_blake3(),
            artifact_blake3: *stmt.artifact_blake3(),
            wasm_raw_blake3: *stmt.wasm_raw_blake3(),
            lms_pubkey_blake3: verified.pubkey_blake3().to_string(),
            lms_signature_blake3: verified.signature_blake3().to_string(),
        })
    }

    pub const fn statement_blake3(&self) -> &[u8; 32] { &self.statement_blake3 }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn wasm_raw_blake3(&self) -> &[u8; 32] { &self.wasm_raw_blake3 }
    pub fn lms_pubkey_blake3(&self) -> &str { &self.lms_pubkey_blake3 }
    pub fn lms_signature_blake3(&self) -> &str { &self.lms_signature_blake3 }
}

/// Sealed `T2_PORTABLE_BYTECODE` WASM receipt verdict (private fields, ZERO `Deserialize`).
///
/// Untrusted JSON receipt checks ALWAYS produce `admitted == false`, `live_replayed == false`,
/// `independent_kernel_verified == false`, `verification_mode == "structural_only_unverified"`.
/// ONLY an authenticated [`VerifiedWasmT2LiveReplayToken`] may mint `admitted == true` and
/// `independent_kernel_verified == true`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedWasmT2Receipt {
    schema: &'static str,
    verification_tier: &'static str,
    verification_mode: &'static str,
    semantics_module: &'static str,
    soundness_theorem: &'static str,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    ssa_blake3: [u8; 32],
    wasm_raw_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    statement_blake3: [u8; 32],
    receipt_blake3: [u8; 32],
    export_name: String,
    import_policy: WasmImportAllowlistPolicy,
    execution_mode: WasmT2ExecutionMode,
    host_wasm_jit_outside_lean_tcb: bool,
    residual_assumptions: Vec<ResidualAssumption>,
    admitted: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    nanoda_stack_size_bytes: u64,
}

impl AdmittedWasmT2Receipt {
    pub const fn schema(&self) -> &'static str { self.schema }
    pub const fn verification_tier(&self) -> &'static str { self.verification_tier }
    pub const fn verification_mode(&self) -> &'static str { self.verification_mode }
    pub const fn semantics_module(&self) -> &'static str { self.semantics_module }
    pub const fn soundness_theorem(&self) -> &'static str { self.soundness_theorem }
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn contract_id(&self) -> &[u8; 32] { &self.contract_id }
    pub const fn abi_id(&self) -> &[u8; 32] { &self.abi_id }
    pub const fn ssa_blake3(&self) -> &[u8; 32] { &self.ssa_blake3 }
    pub const fn wasm_raw_blake3(&self) -> &[u8; 32] { &self.wasm_raw_blake3 }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn statement_blake3(&self) -> &[u8; 32] { &self.statement_blake3 }
    pub const fn receipt_blake3(&self) -> &[u8; 32] { &self.receipt_blake3 }
    pub fn export_name(&self) -> &str { &self.export_name }
    pub const fn import_policy(&self) -> WasmImportAllowlistPolicy { self.import_policy }
    pub const fn execution_mode(&self) -> WasmT2ExecutionMode { self.execution_mode }
    pub const fn host_wasm_jit_outside_lean_tcb(&self) -> bool { self.host_wasm_jit_outside_lean_tcb }
    pub fn residual_assumptions(&self) -> &[ResidualAssumption] { &self.residual_assumptions }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub const fn nanoda_stack_size_bytes(&self) -> u64 { self.nanoda_stack_size_bytes }
}

fn map_interp_err(err: WasmInterpError, ctx: &str) -> WasmT2AdmissionError {
    match err {
        WasmInterpError::UnauthorizedImport => WasmT2AdmissionError::new(
            E_WASM_T2_ROGUE_IMPORT,
            format!("{ctx}: unauthorized host import rejected by WasmImportAllowlistPolicy"),
        ),
        WasmInterpError::Uleb128Overflow | WasmInterpError::Sleb128Overflow => {
            WasmT2AdmissionError::new(
                E_WASM_T2_ULEB128_OVERFLOW,
                format!("{ctx}: overlong/overflowing LEB128 encoding ({err:?})"),
            )
        }
        WasmInterpError::UnguardedI32WrapI64 => WasmT2AdmissionError::new(
            E_WASM_T2_UNGUARDED_WRAP,
            format!("{ctx}: unguarded i32.wrap_i64 (0xA7) rejected fail-closed"),
        ),
        WasmInterpError::ExportNotFound => WasmT2AdmissionError::new(
            E_WASM_T2_EXPORT_NOT_FOUND,
            format!("{ctx}: required exported function not found in module"),
        ),
        other => WasmT2AdmissionError::new(
            E_WASM_T2_INVALID_MODULE,
            format!("{ctx}: malformed WebAssembly 1.0 module ({other:?})"),
        ),
    }
}

fn encode_hex32_lower(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Compute canonical `artifact_blake3` matching `noble_lower::wasm_emit::compute_wasm_artifact_blake3`.
pub fn compute_wasm_t2_artifact_blake3(ssa_blake3: &[u8; 32], wasm_bytes: &[u8]) -> [u8; 32] {
    let ssa_hex = encode_hex32_lower(ssa_blake3);
    let mut h = blake3::Hasher::new();
    h.update(WASM_T2_ARTIFACT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(WASM_T2_TIER_CANONICAL.as_bytes());
    h.update(&[0u8]);
    h.update(ssa_hex.as_bytes());
    h.update(&[0u8]);
    h.update(&(wasm_bytes.len() as u64).to_le_bytes());
    h.update(wasm_bytes);
    *h.finalize().as_bytes()
}

fn validate_residual_set(
    mode: WasmT2ExecutionMode,
    declared: &[ResidualAssumption],
) -> Result<Vec<ResidualAssumption>, WasmT2AdmissionError> {
    let set: BTreeSet<ResidualAssumption> = declared.iter().copied().collect();
    for baseline in [
        ResidualAssumption::PhysicalCpuSilicon,
        ResidualAssumption::MicroarchitecturalSideChannels,
        ResidualAssumption::PinnedExternalVerifierBinaries,
    ] {
        if !set.contains(&baseline) {
            return Err(WasmT2AdmissionError::new(
                E_WASM_T2_MISSING_BASELINE_RESIDUAL,
                format!(
                    "T2_PORTABLE_BYTECODE requires baseline residual assumption `{}`",
                    baseline.canonical_str()
                ),
            ));
        }
    }
    match mode {
        WasmT2ExecutionMode::HostWasmJit => {
            if !set.contains(&ResidualAssumption::WasmHostJit) {
                return Err(WasmT2AdmissionError::new(
                    E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
                    "T2_PORTABLE_BYTECODE in HostWasmJit mode MUST declare ResidualAssumption::WasmHostJit",
                ));
            }
        }
        WasmT2ExecutionMode::VerifiedWasmInterpCore => {
            if !set.contains(&ResidualAssumption::WasmVerifiedInterpreter) {
                return Err(WasmT2AdmissionError::new(
                    E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL,
                    "T2_PORTABLE_BYTECODE in VerifiedWasmInterpCore mode MUST declare ResidualAssumption::WasmVerifiedInterpreter",
                ));
            }
        }
    }
    Ok(set.into_iter().collect())
}

fn policy_tag(policy: WasmImportAllowlistPolicy) -> &'static str {
    match policy {
        WasmImportAllowlistPolicy::DenyAll => "pureNoImportPolicy",
        WasmImportAllowlistPolicy::EnvMemoryOnly => "envMemoryOnlyPolicy",
    }
}

fn compute_statement_blake3(
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    ssa_blake3: &[u8; 32],
    wasm_raw_blake3: &[u8; 32],
    artifact_blake3: &[u8; 32],
    export_name: &str,
    import_policy: WasmImportAllowlistPolicy,
    execution_mode: WasmT2ExecutionMode,
    residuals: &[ResidualAssumption],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(WASM_T2_STATEMENT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(WASM_T2_TIER_CANONICAL.as_bytes());
    h.update(&[0u8]);
    h.update(WASM_T2_SEMANTICS_MODULE.as_bytes());
    h.update(&[0u8]);
    h.update(WASM_T2_SOUNDNESS_THEOREM.as_bytes());
    h.update(&[0u8]);
    h.update(WASM_T2_BOUNDARY_CONST.as_bytes());
    h.update(&[0u8]);
    h.update(spec_id);
    h.update(contract_id);
    h.update(abi_id);
    h.update(ssa_blake3);
    h.update(wasm_raw_blake3);
    h.update(artifact_blake3);
    h.update(&(export_name.len() as u64).to_le_bytes());
    h.update(export_name.as_bytes());
    h.update(&[0u8]);
    h.update(policy_tag(import_policy).as_bytes());
    h.update(&[0u8]);
    h.update(execution_mode.as_str().as_bytes());
    h.update(&[0u8]);
    h.update(&(residuals.len() as u64).to_le_bytes());
    for &r in residuals {
        let s = r.canonical_str();
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

/// Compute canonical domain-separated `receipt_blake3` for an admitted `T2_PORTABLE_BYTECODE` receipt.
pub fn compute_wasm_t2_receipt_blake3(
    stmt: &ConsumerWasmT2Statement,
    live_replayed: bool,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(WASM_T2_RECEIPT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(WASM_T2_RECEIPT_SCHEMA.as_bytes());
    h.update(&[0u8]);
    h.update(WASM_T2_TIER_CANONICAL.as_bytes());
    h.update(&[0u8]);
    h.update(WASM_T2_SEMANTICS_MODULE.as_bytes());
    h.update(&[0u8]);
    h.update(WASM_T2_SOUNDNESS_THEOREM.as_bytes());
    h.update(&[0u8]);
    h.update(stmt.spec_id());
    h.update(stmt.contract_id());
    h.update(stmt.abi_id());
    h.update(stmt.ssa_blake3());
    h.update(stmt.wasm_raw_blake3());
    h.update(stmt.artifact_blake3());
    h.update(stmt.statement_blake3());
    h.update(&(stmt.export_name().len() as u64).to_le_bytes());
    h.update(stmt.export_name().as_bytes());
    h.update(&[0u8]);
    h.update(&[u8::from(live_replayed)]);
    h.update(&WASM_T2_NANODA_STACK_BYTES.to_le_bytes());
    *h.finalize().as_bytes()
}

/// Compute the canonical domain-separated SP 800-208 LMS signing message binding a consumer-owned
/// `ConsumerWasmT2Statement` (4-layer identity + raw `.wasm` + statement hash).
pub fn wasm_t2_lms_signing_message(stmt: &ConsumerWasmT2Statement) -> Vec<u8> {
    let mut msg = Vec::with_capacity(280);
    msg.extend_from_slice(WASM_T2_LMS_SIGN_DOMAIN);
    msg.extend_from_slice(WASM_T2_TIER_CANONICAL.as_bytes());
    msg.push(0u8);
    msg.extend_from_slice(WASM_T2_SEMANTICS_MODULE.as_bytes());
    msg.push(0u8);
    msg.extend_from_slice(stmt.spec_id());
    msg.extend_from_slice(stmt.contract_id());
    msg.extend_from_slice(stmt.abi_id());
    msg.extend_from_slice(stmt.ssa_blake3());
    msg.extend_from_slice(stmt.wasm_raw_blake3());
    msg.extend_from_slice(stmt.artifact_blake3());
    msg.extend_from_slice(stmt.statement_blake3());
    msg
}

/// Strictly validate a WASM export identifier (`[A-Za-z0-9_]+`, `1..=128` bytes) before
/// interpolating it into Lean 4.35 theorem syntax.
pub fn validate_wasm_export_name_ident(export_name: &str) -> Result<(), WasmT2AdmissionError> {
    if export_name.is_empty() {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_EXPORT_NOT_FOUND,
            "export_name must be non-empty",
        ));
    }
    if export_name.len() > 128
        || !export_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_INVALID_EXPORT_NAME,
            format!(
                "export_name `{export_name}` must match [A-Za-z0-9_]+ (1..=128 bytes) for Lean syntax safety"
            ),
        ));
    }
    Ok(())
}

/// Validate a raw `.wasm` binary completely through Verus-verified `wasm_interp_core`:
/// - Strict export identifier charset (`[A-Za-z0-9_]+`),
/// - Header, ascending non-duplicate sections, 5th-byte ULEB128 `<= 0x0f`, memory `<= 65536` pages,
/// - Strict import allowlist (`WasmImportAllowlistPolicy`),
/// - Guarded `i32.wrap_i64` (`check_guarded_i32_wrap_i64_ops`) across EVERY code body,
/// - Target export presence (`find_exported_func_core`).
pub fn validate_wasm_binary_for_t2(
    wasm_bytes: &[u8],
    import_policy: WasmImportAllowlistPolicy,
    export_name: &str,
) -> Result<WasmModuleSummary, WasmT2AdmissionError> {
    validate_wasm_export_name_ident(export_name)?;
    let summary = validate_wasm_module_core(wasm_bytes, import_policy)
        .map_err(|e| map_interp_err(e, "module validation"))?;

    // Audit EVERY code body in the module (not just the exported one) for guarded `i32.wrap_i64`!
    for cidx in 0..(summary.code_count as usize) {
        let (cs, ce) = lookup_code_body_span_core(wasm_bytes, import_policy, cidx)
            .map_err(|e| map_interp_err(e, "code body span"))?;
        let body = &wasm_bytes[cs..ce];
        let expr_off = skip_code_body_locals_prefix(body)
            .map_err(|e| map_interp_err(e, "code body locals"))?;
        let expr = &body[expr_off..];
        let cap = expr.len().saturating_add(16);
        let mut ops = vec![WasmCoreOp::Nop; cap];
        let mut targets = vec![
            WasmCtrlTarget {
                has_else: false,
                else_pc: 0,
                end_pc: 0,
            };
            cap
        ];
        let ops_len = decode_wasm_body_ops(expr, &mut ops, &mut targets)
            .map_err(|e| map_interp_err(e, "code body decode"))?;
        check_guarded_i32_wrap_i64_ops(&ops, ops_len)
            .map_err(|e| map_interp_err(e, "guarded i32.wrap_i64 check"))?;
    }

    let _meta = find_exported_func_core(wasm_bytes, import_policy, export_name.as_bytes())
        .map_err(|e| map_interp_err(e, "export lookup"))?;
    Ok(summary)
}

/// Build a consumer-owned `T2_PORTABLE_BYTECODE` PCC statement binding `.nssa` identity + raw `.wasm`
/// bytes directly to `NobleCoreWasmModuleSem.lean`.
pub fn build_consumer_wasm_t2_statement(
    spec: &ConsumerWasmT2Spec<'_>,
) -> Result<ConsumerWasmT2Statement, WasmT2AdmissionError> {
    let ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name,
        wasm_bytes,
        import_policy,
        execution_mode,
        declared_residuals,
    } = *spec;

    validate_wasm_export_name_ident(export_name)?;
    let residuals = validate_residual_set(execution_mode, declared_residuals)?;
    let module_summary = validate_wasm_binary_for_t2(wasm_bytes, import_policy, export_name)?;
    let wasm_raw_blake3 = *blake3::hash(wasm_bytes).as_bytes();
    let artifact_blake3 = compute_wasm_t2_artifact_blake3(&ssa_blake3, wasm_bytes);
    let statement_blake3 = compute_statement_blake3(
        &spec_id,
        &contract_id,
        &abi_id,
        &ssa_blake3,
        &wasm_raw_blake3,
        &artifact_blake3,
        export_name,
        import_policy,
        execution_mode,
        &residuals,
    );

    let host_jit_outside = execution_mode.host_wasm_jit_outside_lean_tcb();
    let lean_statement_signature = format!(
        "theorem wasm_t2_{}_certified : {WASM_T2_BOUNDARY_CONST}.tier = .T2_WASM_BYTECODE /\\ \
         {WASM_T2_BOUNDARY_CONST}.hostWasmJitOutsideLeanTcb = {host_jit_outside} /\\ \
         {WASM_T2_VALIDATOR_FN} {WASM_T2_SEMANTICS_MODULE}.{} artifactBytes \"{export_name}\" coreExpr = true",
        export_name,
        policy_tag(import_policy),
    );

    Ok(ConsumerWasmT2Statement {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        wasm_raw_blake3,
        artifact_blake3,
        statement_blake3,
        export_name: export_name.to_string(),
        import_policy,
        execution_mode,
        residual_assumptions: residuals,
        module_summary,
        lean_statement_signature,
    })
}

/// Structural fail-closed check of an untrusted `T2_PORTABLE_BYTECODE` WASM receipt JSON candidate
/// against a consumer-owned `ConsumerWasmT2Statement` and raw `.wasm` binary bytes.
///
/// SECURITY INVARIANT (`P0-1`): Because `UntrustedWasmT2ReceiptInput` carries only untrusted
/// caller booleans with ZERO live triple-kernel replay and ZERO LMS cryptographic signature,
/// this function NEVER stamps `admitted = true`, `live_replayed = true`, or
/// `independent_kernel_verified = true`! It ALWAYS returns `verification_mode =
/// "structural_only_unverified"` (`admitted = false`, `independent_kernel_verified = false`).
/// Use [`admit_wasm_t2_with_token`] with a verified [`VerifiedWasmT2LiveReplayToken`] to admit.
pub fn admit_wasm_t2_receipt(
    consumer_stmt: &ConsumerWasmT2Statement,
    wasm_bytes: &[u8],
    untrusted: &UntrustedWasmT2ReceiptInput<'_>,
) -> Result<AdmittedWasmT2Receipt, WasmT2AdmissionError> {
    let UntrustedWasmT2ReceiptInput {
        schema,
        verification_tier,
        semantics_module,
        soundness_theorem,
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        wasm_raw_blake3,
        artifact_blake3,
        statement_blake3,
        export_name,
        residual_assumptions,
        axioms,
        nanoda_passed,
        nanoda_stack_size_bytes,
        con_ron_passed,
        leanchecker_paranoid_passed,
        live_replayed,
        receipt_blake3,
    } = *untrusted;

    if schema != WASM_T2_RECEIPT_SCHEMA {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_BINDING_MISMATCH,
            format!("unexpected WASM T2 receipt schema `{schema}` (expected `{WASM_T2_RECEIPT_SCHEMA}`)"),
        ));
    }
    if verification_tier != WASM_T2_TIER_CANONICAL {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_TIER_FORBIDDEN,
            format!(
                "WASM artifact MUST declare tier `{WASM_T2_TIER_CANONICAL}`, got `{verification_tier}`"
            ),
        ));
    }
    if semantics_module != WASM_T2_SEMANTICS_MODULE
        || soundness_theorem != WASM_T2_SOUNDNESS_THEOREM
    {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_SEMANTICS_MISMATCH,
            format!(
                "WASM T2 receipt MUST bind `{WASM_T2_SEMANTICS_MODULE}` / `{WASM_T2_SOUNDNESS_THEOREM}`"
            ),
        ));
    }

    // Re-validate raw `.wasm` bytes directly against consumer policy & hashes (zero TOCTOU!).
    let _summary = validate_wasm_binary_for_t2(
        wasm_bytes,
        consumer_stmt.import_policy(),
        consumer_stmt.export_name(),
    )?;
    let recomputed_raw = *blake3::hash(wasm_bytes).as_bytes();
    let recomputed_art = compute_wasm_t2_artifact_blake3(consumer_stmt.ssa_blake3(), wasm_bytes);

    if spec_id != *consumer_stmt.spec_id()
        || contract_id != *consumer_stmt.contract_id()
        || abi_id != *consumer_stmt.abi_id()
        || ssa_blake3 != *consumer_stmt.ssa_blake3()
        || wasm_raw_blake3 != *consumer_stmt.wasm_raw_blake3()
        || wasm_raw_blake3 != recomputed_raw
        || artifact_blake3 != *consumer_stmt.artifact_blake3()
        || artifact_blake3 != recomputed_art
        || statement_blake3 != *consumer_stmt.statement_blake3()
        || export_name != consumer_stmt.export_name()
    {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_BINDING_MISMATCH,
            "untrusted WASM T2 receipt identity/digest disagrees with consumer statement or raw .wasm bytes",
        ));
    }

    // Enforce mandatory residual assumptions AND exact residual set equality (`P1-2`).
    let checked_residuals =
        validate_residual_set(consumer_stmt.execution_mode(), residual_assumptions)?;
    if checked_residuals.as_slice() != consumer_stmt.residual_assumptions() {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_RESIDUAL_MISMATCH,
            "untrusted WASM T2 receipt residual_assumptions disagrees with consumer statement residual set",
        ));
    }

    // Enforce permitted Lean 4.35 axiom allowlist and strict triple-kernel flags.
    for &ax in axioms {
        if ax == "sorryAx" || !WASM_T2_PERMITTED_AXIOMS.contains(&ax) {
            return Err(WasmT2AdmissionError::new(
                E_WASM_T2_FORBIDDEN_AXIOM,
                format!("unpermitted axiom `{ax}` in WASM T2 receipt"),
            ));
        }
    }
    if nanoda_stack_size_bytes != WASM_T2_NANODA_STACK_BYTES {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_KERNEL_GATE_FAILED,
            format!(
                "nanoda_stack_size_bytes ({nanoda_stack_size_bytes}) != {WASM_T2_NANODA_STACK_BYTES}"
            ),
        ));
    }
    if !nanoda_passed || !con_ron_passed || !leanchecker_paranoid_passed {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_KERNEL_GATE_FAILED,
            "all three independent kernels (nanoda_bin, con-ron, leanchecker-paranoid) must pass",
        ));
    }

    let expected_receipt_blake3 = compute_wasm_t2_receipt_blake3(consumer_stmt, live_replayed);
    if let Some(claimed) = receipt_blake3 {
        if claimed != expected_receipt_blake3 {
            return Err(WasmT2AdmissionError::new(
                E_WASM_T2_RECEIPT_DIGEST_MISMATCH,
                "claimed receipt_blake3 disagrees with recomputed consumer WASM T2 digest",
            ));
        }
    }

    // Structural-only verdict: untrusted caller booleans can NEVER mint live-replayed admission!
    let structural_receipt_blake3 = compute_wasm_t2_receipt_blake3(consumer_stmt, false);
    Ok(AdmittedWasmT2Receipt {
        schema: WASM_T2_RECEIPT_SCHEMA,
        verification_tier: WASM_T2_TIER_CANONICAL,
        verification_mode: WASM_T2_STRUCTURAL_ONLY_MODE,
        semantics_module: WASM_T2_SEMANTICS_MODULE,
        soundness_theorem: WASM_T2_SOUNDNESS_THEOREM,
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        wasm_raw_blake3,
        artifact_blake3,
        statement_blake3,
        receipt_blake3: structural_receipt_blake3,
        export_name: export_name.to_string(),
        import_policy: consumer_stmt.import_policy(),
        execution_mode: consumer_stmt.execution_mode(),
        host_wasm_jit_outside_lean_tcb: consumer_stmt
            .execution_mode()
            .host_wasm_jit_outside_lean_tcb(),
        residual_assumptions: checked_residuals,
        admitted: false,
        live_replayed: false,
        independent_kernel_verified: false,
        nanoda_stack_size_bytes,
    })
}

/// Consumer-owned admission of a `T2_PORTABLE_BYTECODE` WASM artifact backed by an authenticated
/// [`VerifiedWasmT2LiveReplayToken`] (minted strictly via real SP 800-208 LMS verification over
/// `consumer_stmt`, never from untrusted caller booleans).
pub fn admit_wasm_t2_with_token(
    consumer_stmt: &ConsumerWasmT2Statement,
    wasm_bytes: &[u8],
    token: &VerifiedWasmT2LiveReplayToken,
) -> Result<AdmittedWasmT2Receipt, WasmT2AdmissionError> {
    let _summary = validate_wasm_binary_for_t2(
        wasm_bytes,
        consumer_stmt.import_policy(),
        consumer_stmt.export_name(),
    )?;
    let recomputed_raw = *blake3::hash(wasm_bytes).as_bytes();
    let recomputed_art = compute_wasm_t2_artifact_blake3(consumer_stmt.ssa_blake3(), wasm_bytes);

    if !ct_root_eq(&recomputed_raw, consumer_stmt.wasm_raw_blake3())
        || !ct_root_eq(&recomputed_art, consumer_stmt.artifact_blake3())
        || !ct_root_eq(token.statement_blake3(), consumer_stmt.statement_blake3())
        || !ct_root_eq(token.artifact_blake3(), consumer_stmt.artifact_blake3())
        || !ct_root_eq(token.wasm_raw_blake3(), consumer_stmt.wasm_raw_blake3())
    {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_BINDING_MISMATCH,
            "VerifiedWasmT2LiveReplayToken binding disagrees with consumer statement or raw .wasm bytes",
        ));
    }

    let receipt_blake3 = compute_wasm_t2_receipt_blake3(consumer_stmt, true);
    Ok(AdmittedWasmT2Receipt {
        schema: WASM_T2_RECEIPT_SCHEMA,
        verification_tier: WASM_T2_TIER_CANONICAL,
        verification_mode: WASM_T2_LIVE_REPLAYED_MODE,
        semantics_module: WASM_T2_SEMANTICS_MODULE,
        soundness_theorem: WASM_T2_SOUNDNESS_THEOREM,
        spec_id: *consumer_stmt.spec_id(),
        contract_id: *consumer_stmt.contract_id(),
        abi_id: *consumer_stmt.abi_id(),
        ssa_blake3: *consumer_stmt.ssa_blake3(),
        wasm_raw_blake3: *consumer_stmt.wasm_raw_blake3(),
        artifact_blake3: *consumer_stmt.artifact_blake3(),
        statement_blake3: *consumer_stmt.statement_blake3(),
        receipt_blake3,
        export_name: consumer_stmt.export_name().to_string(),
        import_policy: consumer_stmt.import_policy(),
        execution_mode: consumer_stmt.execution_mode(),
        host_wasm_jit_outside_lean_tcb: consumer_stmt
            .execution_mode()
            .host_wasm_jit_outside_lean_tcb(),
        residual_assumptions: consumer_stmt.residual_assumptions().to_vec(),
        admitted: true,
        live_replayed: true,
        independent_kernel_verified: true,
        nanoda_stack_size_bytes: WASM_T2_NANODA_STACK_BYTES,
    })
}

/// Execute an admitted `T2_PORTABLE_BYTECODE` module strictly through Verus-verified
/// `wasm_interp_core` (zero host JIT), enforcing:
/// 1. `admitted.admitted() && admitted.independent_kernel_verified()` (`E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN`),
/// 2. `admitted.execution_mode() == WasmT2ExecutionMode::VerifiedWasmInterpCore` (`E_WASM_T2_UNSUPPORTED_EXEC_MODE`),
/// 3. Exact `wasm_raw_blake3` re-check before execution (`E_WASM_T2_BINDING_MISMATCH`).
pub fn execute_admitted_wasm_t2_verified(
    admitted: &AdmittedWasmT2Receipt,
    wasm_bytes: &[u8],
    args: &[WasmCoreVal],
    mem: &mut [u8],
    mem_pages: u32,
    fuel: u64,
) -> Result<WasmExecOutcome, WasmT2AdmissionError> {
    if !admitted.admitted() || !admitted.independent_kernel_verified() {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN,
            "refusing to execute WASM T2 artifact without independent_kernel_verified admission",
        ));
    }
    if admitted.execution_mode() != WasmT2ExecutionMode::VerifiedWasmInterpCore {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_UNSUPPORTED_EXEC_MODE,
            "execute_admitted_wasm_t2_verified requires WasmT2ExecutionMode::VerifiedWasmInterpCore",
        ));
    }
    if *blake3::hash(wasm_bytes).as_bytes() != *admitted.wasm_raw_blake3() {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_BINDING_MISMATCH,
            "wasm_bytes hash does not match admitted WASM T2 receipt",
        ));
    }
    if (mem_pages as u64).checked_mul(WASM_CORE_PAGE_SIZE) != Some(mem.len() as u64) {
        return Err(WasmT2AdmissionError::new(
            E_WASM_T2_EXECUTION_FAILED,
            "linear memory slice byte length must equal mem_pages * 65536",
        ));
    }
    let meta = find_exported_func_core(
        wasm_bytes,
        admitted.import_policy(),
        admitted.export_name().as_bytes(),
    )
    .map_err(|e| map_interp_err(e, "verified exec export lookup"))?;
    let body_bytes = &wasm_bytes[meta.code_body_start..meta.code_body_end];
    let mut locals = vec![WasmCoreVal::I64(0); 2048];
    let (num_locals, expr_off) = init_func_locals_from_body(&meta, body_bytes, args, &mut locals)
        .map_err(|e| WasmT2AdmissionError::new(E_WASM_T2_EXECUTION_FAILED, format!("{e:?}")))?;
    let expr = &body_bytes[expr_off..];
    let cap = expr.len().saturating_add(16);
    let mut ops = vec![WasmCoreOp::Nop; cap];
    let mut targets = vec![
        WasmCtrlTarget {
            has_else: false,
            else_pc: 0,
            end_pc: 0,
        };
        cap
    ];
    let ops_len = decode_wasm_body_ops(expr, &mut ops, &mut targets)
        .map_err(|e| map_interp_err(e, "verified exec decode"))?;
    check_guarded_i32_wrap_i64_ops(&ops, ops_len)
        .map_err(|e| map_interp_err(e, "verified exec wrap guard"))?;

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
    let expect_i64 = matches!(
        meta.result_type,
        noble_pcc_elf_core::tcb_parsers::wasm_interp_core::WasmCoreValType::I64
    );
    exec_wasm_ops_bounded(
        &ops,
        &targets,
        ops_len,
        &mut locals,
        num_locals,
        &mut val_stack,
        &mut ctrl_stack,
        mem,
        mem_pages,
        fuel,
        expect_i64,
    )
    .map_err(|e| WasmT2AdmissionError::new(E_WASM_T2_EXECUTION_FAILED, format!("{e:?}")))
}
