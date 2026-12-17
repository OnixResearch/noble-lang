#![forbid(unsafe_code)]
//! Standalone Consumer `T2_PORTABLE_BYTECODE` WebAssembly PCC Receipt Admission
//! (`crates/noble-witness-check/src/option_b/wasm_t2.rs`, `r[WASMCT-PCC-01]`).
//!
//! Sealed `Serialize`-only witness (`ZERO Deserialize`) enforcing:
//! - Strict `T2_PORTABLE_BYTECODE` tier (never `T1_NATIVE_BYTES`),
//! - `NobleCoreWasmModuleSem.lean` soundness theorem binding,
//! - Verus-verified `wasm_interp_core` binary + import-allowlist + guarded-wrap validation,
//! - Mandatory `ResidualAssumption::WasmHostJit` (or `WasmVerifiedInterpreter` for zero-JIT
//!   Verus `wasm_interp_core` execution).

use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::wasm_t2::{
    admit_wasm_t2_module_receipt, admit_wasm_t2_module_with_token,
    build_consumer_wasm_t2_statement, build_wasm_t2_option_b_stmt_ast,
    execute_admitted_wasm_t2_verified, AdmittedWasmT2Receipt, ConsumerWasmT2Statement,
};
use noble_pcc_elf_core::tcb_parsers::wasm_interp_core::WasmExecOutcome;
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature};
use serde::Serialize;

pub use noble_pcc::release::wasm_t2::{
    build_consumer_wasm_t2_statement as build_wasm_t2_statement,
    build_wasm_t2_option_b_stmt_ast as build_wasm_t2_optb_ast, compute_wasm_t2_artifact_blake3,
    compute_wasm_t2_receipt_blake3, wasm_t2_lms_signing_message, ConsumerWasmT2Spec,
    LiveTripleKernelWasmT2Proof, ResidualAssumption, UntrustedWasmT2ReceiptInput,
    VerifiedWasmT2LiveReplayToken, WasmT2ExecutionMode, E_WASM_T2_BINDING_MISMATCH,
    E_WASM_T2_EXPORT_NOT_FOUND, E_WASM_T2_FORBIDDEN_AXIOM, E_WASM_T2_INVALID_EXPORT_NAME,
    E_WASM_T2_INVALID_MODULE, E_WASM_T2_KERNEL_GATE_FAILED, E_WASM_T2_LMS_AUTH_FAILED,
    E_WASM_T2_MISSING_BASELINE_RESIDUAL, E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
    E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL, E_WASM_T2_RECEIPT_DIGEST_MISMATCH,
    E_WASM_T2_RESIDUAL_MISMATCH, E_WASM_T2_ROGUE_IMPORT, E_WASM_T2_SEMANTICS_MISMATCH,
    E_WASM_T2_TIER_FORBIDDEN, E_WASM_T2_ULEB128_OVERFLOW, E_WASM_T2_UNGUARDED_WRAP,
    E_WASM_T2_UNSUPPORTED_EXEC_MODE, E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN,
    WASM_T2_LIVE_REPLAYED_MODE, WASM_T2_NANODA_STACK_BYTES, WASM_T2_PERMITTED_AXIOMS,
    WASM_T2_RECEIPT_SCHEMA, WASM_T2_SEMANTICS_MODULE, WASM_T2_SOUNDNESS_THEOREM,
    WASM_T2_STRUCTURAL_ONLY_MODE, WASM_T2_TIER_CANONICAL,
};
pub use noble_pcc_elf_core::tcb_parsers::wasm_interp_core::{
    WasmCoreVal, WasmImportAllowlistPolicy, WASM_CORE_PAGE_SIZE,
};

use crate::{WitnessCheckError, TRIPLE_KERNEL_LIVE_REPLAYED_MODE};

/// Sealed `T2_PORTABLE_BYTECODE` WASM witness verdict (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedWasmT2ReceiptWitness {
    schema: &'static str,
    verification_tier: &'static str,
    verification_mode: &'static str,
    semantics_module: &'static str,
    soundness_theorem: &'static str,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    ssa_blake3: String,
    wasm_raw_blake3: String,
    artifact_blake3: String,
    statement_blake3: String,
    receipt_blake3: String,
    export_name: String,
    execution_mode: &'static str,
    host_wasm_jit_outside_lean_tcb: bool,
    residual_assumptions: Vec<&'static str>,
    admitted: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    nanoda_stack_size_bytes: u64,
    lean_statement_signature: String,
}

impl VerifiedWasmT2ReceiptWitness {
    pub const fn schema(&self) -> &'static str { self.schema }
    pub const fn verification_tier(&self) -> &'static str { self.verification_tier }
    pub const fn verification_mode(&self) -> &'static str { self.verification_mode }
    pub const fn semantics_module(&self) -> &'static str { self.semantics_module }
    pub const fn soundness_theorem(&self) -> &'static str { self.soundness_theorem }
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn contract_id(&self) -> &str { &self.contract_id }
    pub fn abi_id(&self) -> &str { &self.abi_id }
    pub fn ssa_blake3(&self) -> &str { &self.ssa_blake3 }
    pub fn wasm_raw_blake3(&self) -> &str { &self.wasm_raw_blake3 }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn statement_blake3(&self) -> &str { &self.statement_blake3 }
    pub fn receipt_blake3(&self) -> &str { &self.receipt_blake3 }
    pub fn export_name(&self) -> &str { &self.export_name }
    pub const fn execution_mode(&self) -> &'static str { self.execution_mode }
    pub const fn host_wasm_jit_outside_lean_tcb(&self) -> bool { self.host_wasm_jit_outside_lean_tcb }
    pub fn residual_assumptions(&self) -> &[&'static str] { &self.residual_assumptions }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub const fn nanoda_stack_size_bytes(&self) -> u64 { self.nanoda_stack_size_bytes }
    pub fn lean_statement_signature(&self) -> &str { &self.lean_statement_signature }
}

fn build_witness_from_admitted(
    stmt: &ConsumerWasmT2Statement,
    admitted: &AdmittedWasmT2Receipt,
) -> VerifiedWasmT2ReceiptWitness {
    VerifiedWasmT2ReceiptWitness {
        schema: admitted.schema(),
        verification_tier: admitted.verification_tier(),
        verification_mode: if admitted.independent_kernel_verified() && admitted.admitted() {
            TRIPLE_KERNEL_LIVE_REPLAYED_MODE
        } else {
            WASM_T2_STRUCTURAL_ONLY_MODE
        },
        semantics_module: admitted.semantics_module(),
        soundness_theorem: admitted.soundness_theorem(),
        spec_id: encode_hex(admitted.spec_id()),
        contract_id: encode_hex(admitted.contract_id()),
        abi_id: encode_hex(admitted.abi_id()),
        ssa_blake3: encode_hex(admitted.ssa_blake3()),
        wasm_raw_blake3: encode_hex(admitted.wasm_raw_blake3()),
        artifact_blake3: encode_hex(admitted.artifact_blake3()),
        statement_blake3: encode_hex(admitted.statement_blake3()),
        receipt_blake3: encode_hex(admitted.receipt_blake3()),
        export_name: admitted.export_name().to_string(),
        execution_mode: admitted.execution_mode().as_str(),
        host_wasm_jit_outside_lean_tcb: admitted.host_wasm_jit_outside_lean_tcb(),
        residual_assumptions: admitted
            .residual_assumptions()
            .iter()
            .map(|r| r.canonical_str())
            .collect(),
        admitted: admitted.admitted(),
        live_replayed: admitted.live_replayed(),
        independent_kernel_verified: admitted.independent_kernel_verified(),
        nanoda_stack_size_bytes: admitted.nanoda_stack_size_bytes(),
        lean_statement_signature: stmt.lean_statement_signature().to_string(),
    }
}

/// Consumer-owned `T2_PORTABLE_BYTECODE` WASM structural check over an untrusted JSON receipt.
///
/// SECURITY INVARIANT (`P0-1`): Untrusted JSON booleans NEVER mint `admitted: true` or
/// `independent_kernel_verified: true`. Returns `verification_mode == "structural_only_unverified"`.
/// Use [`verify_wasm_t2_receipt_with_lms_proof`] with a real SP 800-208 LMS signature to admit!
pub fn verify_wasm_t2_receipt_standalone(
    consumer_spec: &ConsumerWasmT2Spec<'_>,
    untrusted_receipt: &UntrustedWasmT2ReceiptInput<'_>,
) -> Result<(VerifiedWasmT2ReceiptWitness, AdmittedWasmT2Receipt), WitnessCheckError> {
    let stmt: ConsumerWasmT2Statement = build_consumer_wasm_t2_statement(consumer_spec)
        .map_err(|e| WitnessCheckError::new(e.code, e.message))?;
    let _optb_ast = build_wasm_t2_option_b_stmt_ast(&stmt, "wasmArtifactBytes", "wasmCoreExpr");
    let structural = admit_wasm_t2_module_receipt(&stmt, consumer_spec.wasm_bytes, untrusted_receipt)
        .map_err(WitnessCheckError::from_denial)?;
    let witness = build_witness_from_admitted(&stmt, &structural);
    Ok((witness, structural))
}

/// Authenticated consumer-owned `T2_PORTABLE_BYTECODE` WASM admission backed by a verified
/// NIST SP 800-208 LMS signature over the consumer-derived `ConsumerWasmT2Statement`.
pub fn verify_wasm_t2_receipt_with_lms_proof(
    consumer_spec: &ConsumerWasmT2Spec<'_>,
    pubkey: &LmsPublicKey,
    sig: &LmsSignature,
) -> Result<(VerifiedWasmT2ReceiptWitness, AdmittedWasmT2Receipt), WitnessCheckError> {
    let stmt: ConsumerWasmT2Statement = build_consumer_wasm_t2_statement(consumer_spec)
        .map_err(|e| WitnessCheckError::new(e.code, e.message))?;
    let _optb_ast = build_wasm_t2_option_b_stmt_ast(&stmt, "wasmArtifactBytes", "wasmCoreExpr");
    let token = VerifiedWasmT2LiveReplayToken::verify_lms_signature(&stmt, pubkey, sig)
        .map_err(|e| WitnessCheckError::new(e.code, e.message))?;
    let admitted = admit_wasm_t2_module_with_token(&stmt, consumer_spec.wasm_bytes, &token)
        .map_err(WitnessCheckError::from_denial)?;
    let witness = build_witness_from_admitted(&stmt, &admitted);
    Ok((witness, admitted))
}

/// Execute an admitted `T2_PORTABLE_BYTECODE` WASM module inside Verus-verified `wasm_interp_core`.
pub fn execute_verified_wasm_t2(
    admitted: &AdmittedWasmT2Receipt,
    wasm_bytes: &[u8],
    args: &[WasmCoreVal],
    mem: &mut [u8],
    mem_pages: u32,
    fuel: u64,
) -> Result<WasmExecOutcome, WitnessCheckError> {
    execute_admitted_wasm_t2_verified(admitted, wasm_bytes, args, mem, mem_pages, fuel)
        .map_err(|e| WitnessCheckError::new(e.code, e.message))
}
