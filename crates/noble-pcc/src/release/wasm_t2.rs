#![forbid(unsafe_code)]
//! Thin `noble-pcc` Consumer `T2_PORTABLE_BYTECODE` WASM wiring delegating to `noble_verify_core::wasm_t2`.

use noble_pcc_elf_core::tcb_parsers::wasm_interp_core::WasmImportAllowlistPolicy;
pub use noble_verify_core::wasm_t2::{
    admit_wasm_t2_receipt, admit_wasm_t2_with_token, build_consumer_wasm_t2_statement,
    compute_wasm_t2_artifact_blake3, compute_wasm_t2_receipt_blake3,
    execute_admitted_wasm_t2_verified, validate_wasm_binary_for_t2, validate_wasm_export_name_ident,
    wasm_t2_lms_signing_message, AdmittedWasmT2Receipt, ConsumerWasmT2Spec, ConsumerWasmT2Statement,
    ResidualAssumption, UntrustedWasmT2ReceiptInput, VerifiedWasmT2LiveReplayToken,
    WasmT2AdmissionError, WasmT2ExecutionMode, E_WASM_T2_BINDING_MISMATCH, E_WASM_T2_EXECUTION_FAILED,
    E_WASM_T2_EXPORT_NOT_FOUND, E_WASM_T2_FORBIDDEN_AXIOM, E_WASM_T2_INVALID_EXPORT_NAME,
    E_WASM_T2_INVALID_MODULE, E_WASM_T2_KERNEL_GATE_FAILED, E_WASM_T2_LMS_AUTH_FAILED,
    E_WASM_T2_MISSING_BASELINE_RESIDUAL, E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
    E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL, E_WASM_T2_RECEIPT_DIGEST_MISMATCH,
    E_WASM_T2_RESIDUAL_MISMATCH, E_WASM_T2_ROGUE_IMPORT, E_WASM_T2_SEMANTICS_MISMATCH,
    E_WASM_T2_TIER_FORBIDDEN, E_WASM_T2_ULEB128_OVERFLOW, E_WASM_T2_UNGUARDED_WRAP,
    E_WASM_T2_UNSUPPORTED_EXEC_MODE, E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN, WASM_T2_ARTIFACT_DOMAIN,
    WASM_T2_BOUNDARY_CONST, WASM_T2_LIVE_REPLAYED_MODE, WASM_T2_NANODA_STACK_BYTES,
    WASM_T2_PERMITTED_AXIOMS, WASM_T2_RECEIPT_DOMAIN, WASM_T2_RECEIPT_SCHEMA,
    WASM_T2_SEMANTICS_MODULE, WASM_T2_SOUNDNESS_THEOREM, WASM_T2_STATEMENT_DOMAIN,
    WASM_T2_STRUCTURAL_ONLY_MODE, WASM_T2_TIER_CANONICAL, WASM_T2_VALIDATOR_FN,
};

use super::{check::ReleaseEvidence, custody::ReleaseDenial, option_b_sandbox::OptionBExprAst, receipt::VerifiedLmsReceiptSignature};
use crate::pqc_lms::encode_hex;

/// Sealed consumer proof minted ONLY from live `ReleaseEvidence` or verified LMS `ReleaseReceipt`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveTripleKernelWasmT2Proof { statement_blake3: [u8; 32], artifact_blake3: [u8; 32] }

impl LiveTripleKernelWasmT2Proof {
    pub fn from_release_evidence(stmt: &ConsumerWasmT2Statement, ev: &ReleaseEvidence) -> Result<Self, ReleaseDenial> {
        if ev.artifact_blake3() != stmt.artifact_blake3() || ev.stmt_blake3() != encode_hex(stmt.statement_blake3()) {
            return Err(ReleaseDenial::new(E_WASM_T2_BINDING_MISMATCH, "ReleaseEvidence disagrees with WASM T2 statement"));
        }
        if !ev.con_ron_passed() || ev.nanoda_stack_size_bytes() != WASM_T2_NANODA_STACK_BYTES || !ev.axioms().iter().all(|a| WASM_T2_PERMITTED_AXIOMS.contains(&a.as_str())) {
            return Err(ReleaseDenial::new(E_WASM_T2_KERNEL_GATE_FAILED, "ReleaseEvidence failed triple-kernel gate"));
        }
        Ok(Self { statement_blake3: *stmt.statement_blake3(), artifact_blake3: *stmt.artifact_blake3() })
    }
    pub fn from_verified_lms_receipt(stmt: &ConsumerWasmT2Statement, sig: &VerifiedLmsReceiptSignature) -> Result<Self, ReleaseDenial> {
        if sig.artifact_blake3() != encode_hex(stmt.artifact_blake3()) || sig.claim_id() != encode_hex(stmt.statement_blake3()) {
            return Err(ReleaseDenial::new(E_WASM_T2_BINDING_MISMATCH, "LMS receipt disagrees with WASM T2 statement"));
        }
        Ok(Self { statement_blake3: *stmt.statement_blake3(), artifact_blake3: *stmt.artifact_blake3() })
    }
    pub const fn statement_blake3(&self) -> &[u8; 32] { &self.statement_blake3 }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
}

pub fn build_wasm_t2_option_b_stmt_ast(stmt: &ConsumerWasmT2Statement, artifact_def_name: &str, core_expr_def_name: &str) -> OptionBExprAst {
    let policy_const = match stmt.import_policy() {
        WasmImportAllowlistPolicy::DenyAll => "NobleCoreWasmModuleSem.pureNoImportPolicy",
        WasmImportAllowlistPolicy::EnvMemoryOnly => "NobleCoreWasmModuleSem.envMemoryOnlyPolicy",
    };
    let lhs = OptionBExprAst::app_chain(OptionBExprAst::Const(WASM_T2_VALIDATOR_FN.into()), vec![
        OptionBExprAst::Const(policy_const.into()), OptionBExprAst::Const(artifact_def_name.into()),
        OptionBExprAst::StrVal(stmt.export_name().into()), OptionBExprAst::Const(core_expr_def_name.into()),
    ]);
    OptionBExprAst::app_chain(OptionBExprAst::Const("Eq".into()), vec![OptionBExprAst::Const("Bool".into()), lhs, OptionBExprAst::Const("Bool.true".into())])
}

pub fn admit_wasm_t2_module_receipt(stmt: &ConsumerWasmT2Statement, wasm: &[u8], untrusted: &UntrustedWasmT2ReceiptInput<'_>) -> Result<AdmittedWasmT2Receipt, ReleaseDenial> {
    admit_wasm_t2_receipt(stmt, wasm, untrusted).map_err(|e| ReleaseDenial::new(e.code, e.message))
}
pub fn admit_wasm_t2_module_with_token(stmt: &ConsumerWasmT2Statement, wasm: &[u8], token: &VerifiedWasmT2LiveReplayToken) -> Result<AdmittedWasmT2Receipt, ReleaseDenial> {
    admit_wasm_t2_with_token(stmt, wasm, token).map_err(|e| ReleaseDenial::new(e.code, e.message))
}
