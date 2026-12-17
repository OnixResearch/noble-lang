#![forbid(unsafe_code)]
//! Thin `noble-pcc` Consumer `T2_PORTABLE_BYTECODE` WASM Statement & Receipt Admission Wiring
//! (`r[WASMCT-PCC-01]`), delegating pure `#![no_std]` logic to `noble_verify_core::wasm_t2`.

use noble_pcc_elf_core::tcb_parsers::wasm_interp_core::WasmImportAllowlistPolicy;
pub use noble_verify_core::wasm_t2::{
    admit_wasm_t2_receipt, build_consumer_wasm_t2_statement, compute_wasm_t2_artifact_blake3,
    compute_wasm_t2_receipt_blake3, execute_admitted_wasm_t2_verified, validate_wasm_binary_for_t2,
    AdmittedWasmT2Receipt, ConsumerWasmT2Spec, ConsumerWasmT2Statement, ResidualAssumption,
    UntrustedWasmT2ReceiptInput, WasmT2AdmissionError, WasmT2ExecutionMode,
    E_WASM_T2_BINDING_MISMATCH, E_WASM_T2_EXECUTION_FAILED, E_WASM_T2_EXPORT_NOT_FOUND,
    E_WASM_T2_FORBIDDEN_AXIOM, E_WASM_T2_INVALID_MODULE, E_WASM_T2_KERNEL_GATE_FAILED,
    E_WASM_T2_MISSING_BASELINE_RESIDUAL, E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
    E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL, E_WASM_T2_RECEIPT_DIGEST_MISMATCH,
    E_WASM_T2_ROGUE_IMPORT, E_WASM_T2_SEMANTICS_MISMATCH, E_WASM_T2_TIER_FORBIDDEN,
    E_WASM_T2_ULEB128_OVERFLOW, E_WASM_T2_UNGUARDED_WRAP, WASM_T2_ARTIFACT_DOMAIN,
    WASM_T2_BOUNDARY_CONST, WASM_T2_NANODA_STACK_BYTES, WASM_T2_PERMITTED_AXIOMS,
    WASM_T2_RECEIPT_DOMAIN, WASM_T2_RECEIPT_SCHEMA, WASM_T2_SEMANTICS_MODULE,
    WASM_T2_SOUNDNESS_THEOREM, WASM_T2_STATEMENT_DOMAIN, WASM_T2_TIER_CANONICAL,
    WASM_T2_VALIDATOR_FN,
};

use super::custody::ReleaseDenial;
use super::option_b_sandbox::OptionBExprAst;

/// Derive the consumer-owned Lean 4.35 `OptionBExprAst` for `NobleCoreWasmModuleSem.validateWasmModule`:
/// `Eq Bool (NobleCoreWasmModuleSem.validateWasmModule <policy> <artifact_def> <export_name> <core_expr>) Bool.true`.
pub fn build_wasm_t2_option_b_stmt_ast(
    stmt: &ConsumerWasmT2Statement,
    artifact_def_name: &str,
    core_expr_def_name: &str,
) -> OptionBExprAst {
    let policy_const = match stmt.import_policy() {
        WasmImportAllowlistPolicy::DenyAll => "NobleCoreWasmModuleSem.pureNoImportPolicy",
        WasmImportAllowlistPolicy::EnvMemoryOnly => "NobleCoreWasmModuleSem.envMemoryOnlyPolicy",
    };
    let lhs = OptionBExprAst::app_chain(
        OptionBExprAst::Const(WASM_T2_VALIDATOR_FN.to_string()),
        vec![
            OptionBExprAst::Const(policy_const.to_string()),
            OptionBExprAst::Const(artifact_def_name.to_string()),
            OptionBExprAst::StrVal(stmt.export_name().to_string()),
            OptionBExprAst::Const(core_expr_def_name.to_string()),
        ],
    );
    OptionBExprAst::app_chain(
        OptionBExprAst::Const("Eq".to_string()),
        vec![
            OptionBExprAst::Const("Bool".to_string()),
            lhs,
            OptionBExprAst::Const("Bool.true".to_string()),
        ],
    )
}

/// Certify/admit an untrusted `T2_PORTABLE_BYTECODE` receipt inside `noble-pcc`, mapping
/// failures directly into `ReleaseDenial`.
pub fn admit_wasm_t2_module_receipt(
    consumer_stmt: &ConsumerWasmT2Statement,
    wasm_bytes: &[u8],
    untrusted: &UntrustedWasmT2ReceiptInput<'_>,
) -> Result<AdmittedWasmT2Receipt, ReleaseDenial> {
    admit_wasm_t2_receipt(consumer_stmt, wasm_bytes, untrusted)
        .map_err(|e| ReleaseDenial::new(e.code, e.message))
}
