#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Consumer-Owned `T2_PORTABLE_BYTECODE` WebAssembly PCC Statement
//! & Receipt Admission Core (`r[WASMCT-PCC-01]`, `r[METAAUD-WASM-01]`).

use alloc::{collections::BTreeSet, format, string::{String, ToString}, vec, vec::Vec};

use noble_pcc_elf_core::tcb_parsers::wasm_interp_core::{
    check_guarded_i32_wrap_i64_ops, decode_wasm_body_ops, exec_wasm_ops_bounded,
    find_exported_func_core, init_func_locals_from_body, lookup_code_body_span_core,
    skip_code_body_locals_prefix, validate_wasm_module_core, WasmCoreOp, WasmCoreVal,
    WasmCoreValType, WasmCtrlFrame, WasmCtrlKind, WasmCtrlTarget, WasmExecOutcome,
    WasmImportAllowlistPolicy, WasmInterpError, WasmModuleSummary, WASM_CORE_PAGE_SIZE,
};

use crate::pqc_lms::{ct_root_eq, encode_hex, verify_lms_signature, LmsPublicKey, LmsSignature};
use crate::recipe::{
    define_coded_error, hash_cstr, hash_domain, hash_len_cstr, impl_getters, is_ascii_alnum_us,
};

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
pub const E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL: &str = "E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL";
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

define_coded_error!(WasmT2AdmissionError);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResidualAssumption {
    PhysicalCpuSilicon,
    MicroarchitecturalSideChannels,
    PinnedExternalVerifierBinaries,
    WasmHostJit,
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
    pub fn mandatory_for_host_jit() -> [Self; 4] {
        [Self::PhysicalCpuSilicon, Self::MicroarchitecturalSideChannels, Self::PinnedExternalVerifierBinaries, Self::WasmHostJit]
    }
    pub fn mandatory_for_verified_interp() -> [Self; 4] {
        [Self::PhysicalCpuSilicon, Self::MicroarchitecturalSideChannels, Self::PinnedExternalVerifierBinaries, Self::WasmVerifiedInterpreter]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmT2ExecutionMode { HostWasmJit, VerifiedWasmInterpCore }

impl WasmT2ExecutionMode {
    pub const fn as_str(self) -> &'static str {
        match self { Self::HostWasmJit => "host_wasm_jit", Self::VerifiedWasmInterpCore => "verified_wasm_interp_core" }
    }
    pub const fn host_wasm_jit_outside_lean_tcb(self) -> bool { matches!(self, Self::HostWasmJit) }
}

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

impl_getters!(ConsumerWasmT2Statement {
    cref spec_id: [u8; 32], cref contract_id: [u8; 32], cref abi_id: [u8; 32],
    cref ssa_blake3: [u8; 32], cref wasm_raw_blake3: [u8; 32], cref artifact_blake3: [u8; 32],
    cref statement_blake3: [u8; 32], ref export_name: str,
    copy import_policy: WasmImportAllowlistPolicy, copy execution_mode: WasmT2ExecutionMode,
    ref residual_assumptions: [ResidualAssumption], copy module_summary: WasmModuleSummary,
    ref lean_statement_signature: str,
});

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedWasmT2LiveReplayToken {
    statement_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    wasm_raw_blake3: [u8; 32],
    lms_pubkey_blake3: String,
    lms_signature_blake3: String,
}

impl_getters!(VerifiedWasmT2LiveReplayToken {
    cref statement_blake3: [u8; 32], cref artifact_blake3: [u8; 32], cref wasm_raw_blake3: [u8; 32],
    ref lms_pubkey_blake3: str, ref lms_signature_blake3: str,
});

impl VerifiedWasmT2LiveReplayToken {
    pub fn verify_lms_signature(
        stmt: &ConsumerWasmT2Statement, pubkey: &LmsPublicKey, sig: &LmsSignature,
    ) -> Result<Self, WasmT2AdmissionError> {
        let verified = verify_lms_signature(pubkey, sig, &wasm_t2_lms_signing_message(stmt))
            .map_err(|e| WasmT2AdmissionError::new(E_WASM_T2_LMS_AUTH_FAILED, format!("WASM T2 LMS signature verification failed: {e}")))?;
        Ok(Self {
            statement_blake3: *stmt.statement_blake3(),
            artifact_blake3: *stmt.artifact_blake3(),
            wasm_raw_blake3: *stmt.wasm_raw_blake3(),
            lms_pubkey_blake3: verified.pubkey_blake3().to_string(),
            lms_signature_blake3: verified.signature_blake3().to_string(),
        })
    }
}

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

impl_getters!(AdmittedWasmT2Receipt {
    copy schema: &'static str, copy verification_tier: &'static str, copy verification_mode: &'static str,
    copy semantics_module: &'static str, copy soundness_theorem: &'static str,
    cref spec_id: [u8; 32], cref contract_id: [u8; 32], cref abi_id: [u8; 32],
    cref ssa_blake3: [u8; 32], cref wasm_raw_blake3: [u8; 32], cref artifact_blake3: [u8; 32],
    cref statement_blake3: [u8; 32], cref receipt_blake3: [u8; 32],
    ref export_name: str, copy import_policy: WasmImportAllowlistPolicy,
    copy execution_mode: WasmT2ExecutionMode, copy host_wasm_jit_outside_lean_tcb: bool,
    ref residual_assumptions: [ResidualAssumption], copy admitted: bool,
    copy live_replayed: bool, copy independent_kernel_verified: bool, copy nanoda_stack_size_bytes: u64,
});

fn map_interp_err(err: WasmInterpError, ctx: &str) -> WasmT2AdmissionError {
    let (code, msg) = match err {
        WasmInterpError::UnauthorizedImport => (E_WASM_T2_ROGUE_IMPORT, format!("{ctx}: unauthorized host import rejected by WasmImportAllowlistPolicy")),
        WasmInterpError::Uleb128Overflow | WasmInterpError::Sleb128Overflow => (E_WASM_T2_ULEB128_OVERFLOW, format!("{ctx}: overlong/overflowing LEB128 encoding ({err:?})")),
        WasmInterpError::UnguardedI32WrapI64 => (E_WASM_T2_UNGUARDED_WRAP, format!("{ctx}: unguarded i32.wrap_i64 (0xA7) rejected fail-closed")),
        WasmInterpError::ExportNotFound => (E_WASM_T2_EXPORT_NOT_FOUND, format!("{ctx}: required exported function not found in module")),
        other => (E_WASM_T2_INVALID_MODULE, format!("{ctx}: malformed WebAssembly 1.0 module ({other:?})")),
    };
    WasmT2AdmissionError::new(code, msg)
}

pub fn compute_wasm_t2_artifact_blake3(ssa_blake3: &[u8; 32], wasm_bytes: &[u8]) -> [u8; 32] {
    let mut h = hash_domain(WASM_T2_ARTIFACT_DOMAIN);
    hash_cstr(&mut h, WASM_T2_TIER_CANONICAL);
    hash_cstr(&mut h, &encode_hex(ssa_blake3));
    h.update(&(wasm_bytes.len() as u64).to_le_bytes());
    h.update(wasm_bytes);
    *h.finalize().as_bytes()
}

fn validate_residual_set(mode: WasmT2ExecutionMode, declared: &[ResidualAssumption]) -> Result<Vec<ResidualAssumption>, WasmT2AdmissionError> {
    let set: BTreeSet<_> = declared.iter().copied().collect();
    for b in [ResidualAssumption::PhysicalCpuSilicon, ResidualAssumption::MicroarchitecturalSideChannels, ResidualAssumption::PinnedExternalVerifierBinaries] {
        if !set.contains(&b) {
            return Err(WasmT2AdmissionError::new(E_WASM_T2_MISSING_BASELINE_RESIDUAL, format!("T2_PORTABLE_BYTECODE requires baseline residual assumption `{}`", b.canonical_str())));
        }
    }
    let (req, err_code, msg) = match mode {
        WasmT2ExecutionMode::HostWasmJit => (ResidualAssumption::WasmHostJit, E_WASM_T2_MISSING_HOST_JIT_RESIDUAL, "T2_PORTABLE_BYTECODE in HostWasmJit mode MUST declare ResidualAssumption::WasmHostJit"),
        WasmT2ExecutionMode::VerifiedWasmInterpCore => (ResidualAssumption::WasmVerifiedInterpreter, E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL, "T2_PORTABLE_BYTECODE in VerifiedWasmInterpCore mode MUST declare ResidualAssumption::WasmVerifiedInterpreter"),
    };
    if !set.contains(&req) { return Err(WasmT2AdmissionError::new(err_code, msg)); }
    Ok(set.into_iter().collect())
}

const fn policy_tag(policy: WasmImportAllowlistPolicy) -> &'static str {
    match policy { WasmImportAllowlistPolicy::DenyAll => "pureNoImportPolicy", WasmImportAllowlistPolicy::EnvMemoryOnly => "envMemoryOnlyPolicy" }
}

pub fn compute_wasm_t2_receipt_blake3(stmt: &ConsumerWasmT2Statement, live_replayed: bool) -> [u8; 32] {
    let mut h = hash_domain(WASM_T2_RECEIPT_DOMAIN);
    for s in [WASM_T2_RECEIPT_SCHEMA, WASM_T2_TIER_CANONICAL, WASM_T2_SEMANTICS_MODULE, WASM_T2_SOUNDNESS_THEOREM] {
        hash_cstr(&mut h, s);
    }
    for d in [stmt.spec_id(), stmt.contract_id(), stmt.abi_id(), stmt.ssa_blake3(), stmt.wasm_raw_blake3(), stmt.artifact_blake3(), stmt.statement_blake3()] {
        h.update(d);
    }
    hash_len_cstr(&mut h, stmt.export_name());
    h.update(&[u8::from(live_replayed)]);
    h.update(&WASM_T2_NANODA_STACK_BYTES.to_le_bytes());
    *h.finalize().as_bytes()
}

pub fn wasm_t2_lms_signing_message(stmt: &ConsumerWasmT2Statement) -> Vec<u8> {
    let mut msg = Vec::with_capacity(280);
    msg.extend_from_slice(WASM_T2_LMS_SIGN_DOMAIN);
    for s in [WASM_T2_TIER_CANONICAL, WASM_T2_SEMANTICS_MODULE] { msg.extend_from_slice(s.as_bytes()); msg.push(0u8); }
    for d in [stmt.spec_id(), stmt.contract_id(), stmt.abi_id(), stmt.ssa_blake3(), stmt.wasm_raw_blake3(), stmt.artifact_blake3(), stmt.statement_blake3()] {
        msg.extend_from_slice(d);
    }
    msg
}

pub fn validate_wasm_export_name_ident(export_name: &str) -> Result<(), WasmT2AdmissionError> {
    if export_name.is_empty() {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_EXPORT_NOT_FOUND, "export_name must be non-empty"));
    }
    if export_name.len() > 128 || !is_ascii_alnum_us(export_name) {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_INVALID_EXPORT_NAME, format!("export_name `{export_name}` must match [A-Za-z0-9_]+ (1..=128 bytes) for Lean syntax safety")));
    }
    Ok(())
}

fn decode_and_guard_ops(expr: &[u8], decode_ctx: &str, guard_ctx: &str) -> Result<(Vec<WasmCoreOp>, Vec<WasmCtrlTarget>, usize), WasmT2AdmissionError> {
    let cap = expr.len().saturating_add(16);
    let mut ops = vec![WasmCoreOp::Nop; cap];
    let mut targets = vec![WasmCtrlTarget { has_else: false, else_pc: 0, end_pc: 0 }; cap];
    let ops_len = decode_wasm_body_ops(expr, &mut ops, &mut targets).map_err(|e| map_interp_err(e, decode_ctx))?;
    check_guarded_i32_wrap_i64_ops(&ops, ops_len).map_err(|e| map_interp_err(e, guard_ctx))?;
    Ok((ops, targets, ops_len))
}

pub fn validate_wasm_binary_for_t2(
    wasm_bytes: &[u8], import_policy: WasmImportAllowlistPolicy, export_name: &str,
) -> Result<WasmModuleSummary, WasmT2AdmissionError> {
    validate_wasm_export_name_ident(export_name)?;
    let summary = validate_wasm_module_core(wasm_bytes, import_policy).map_err(|e| map_interp_err(e, "module validation"))?;
    for cidx in 0..summary.code_count as usize {
        let (cs, ce) = lookup_code_body_span_core(wasm_bytes, import_policy, cidx).map_err(|e| map_interp_err(e, "code body span"))?;
        let body = &wasm_bytes[cs..ce];
        let expr_off = skip_code_body_locals_prefix(body).map_err(|e| map_interp_err(e, "code body locals"))?;
        let _ = decode_and_guard_ops(&body[expr_off..], "code body decode", "guarded i32.wrap_i64 check")?;
    }
    find_exported_func_core(wasm_bytes, import_policy, export_name.as_bytes()).map_err(|e| map_interp_err(e, "export lookup"))?;
    Ok(summary)
}

pub fn build_consumer_wasm_t2_statement(spec: &ConsumerWasmT2Spec<'_>) -> Result<ConsumerWasmT2Statement, WasmT2AdmissionError> {
    let ConsumerWasmT2Spec { spec_id, contract_id, abi_id, ssa_blake3, export_name, wasm_bytes, import_policy, execution_mode, declared_residuals } = *spec;
    validate_wasm_export_name_ident(export_name)?;
    let residuals = validate_residual_set(execution_mode, declared_residuals)?;
    let module_summary = validate_wasm_binary_for_t2(wasm_bytes, import_policy, export_name)?;
    let wasm_raw_blake3 = *blake3::hash(wasm_bytes).as_bytes();
    let artifact_blake3 = compute_wasm_t2_artifact_blake3(&ssa_blake3, wasm_bytes);

    let mut h = hash_domain(WASM_T2_STATEMENT_DOMAIN);
    for s in [WASM_T2_TIER_CANONICAL, WASM_T2_SEMANTICS_MODULE, WASM_T2_SOUNDNESS_THEOREM, WASM_T2_BOUNDARY_CONST] { hash_cstr(&mut h, s); }
    for d in [&spec_id, &contract_id, &abi_id, &ssa_blake3, &wasm_raw_blake3, &artifact_blake3] { h.update(d); }
    hash_len_cstr(&mut h, export_name);
    hash_cstr(&mut h, policy_tag(import_policy));
    hash_cstr(&mut h, execution_mode.as_str());
    h.update(&(residuals.len() as u64).to_le_bytes());
    for &r in &residuals { hash_len_cstr(&mut h, r.canonical_str()); }
    let statement_blake3 = *h.finalize().as_bytes();

    let lean_statement_signature = format!(
        "theorem wasm_t2_{export_name}_certified : {WASM_T2_BOUNDARY_CONST}.tier = .T2_WASM_BYTECODE /\\ \
         {WASM_T2_BOUNDARY_CONST}.hostWasmJitOutsideLeanTcb = {} /\\ \
         {WASM_T2_VALIDATOR_FN} {WASM_T2_SEMANTICS_MODULE}.{} artifactBytes \"{export_name}\" coreExpr = true",
        execution_mode.host_wasm_jit_outside_lean_tcb(),
        policy_tag(import_policy),
    );
    Ok(ConsumerWasmT2Statement {
        spec_id, contract_id, abi_id, ssa_blake3, wasm_raw_blake3, artifact_blake3,
        statement_blake3, export_name: export_name.to_string(), import_policy, execution_mode,
        residual_assumptions: residuals, module_summary, lean_statement_signature,
    })
}

fn build_receipt(stmt: &ConsumerWasmT2Statement, admitted_live: bool, residuals: Vec<ResidualAssumption>, nanoda_stack_size_bytes: u64) -> AdmittedWasmT2Receipt {
    AdmittedWasmT2Receipt {
        schema: WASM_T2_RECEIPT_SCHEMA,
        verification_tier: WASM_T2_TIER_CANONICAL,
        verification_mode: if admitted_live { WASM_T2_LIVE_REPLAYED_MODE } else { WASM_T2_STRUCTURAL_ONLY_MODE },
        semantics_module: WASM_T2_SEMANTICS_MODULE,
        soundness_theorem: WASM_T2_SOUNDNESS_THEOREM,
        spec_id: *stmt.spec_id(),
        contract_id: *stmt.contract_id(),
        abi_id: *stmt.abi_id(),
        ssa_blake3: *stmt.ssa_blake3(),
        wasm_raw_blake3: *stmt.wasm_raw_blake3(),
        artifact_blake3: *stmt.artifact_blake3(),
        statement_blake3: *stmt.statement_blake3(),
        receipt_blake3: compute_wasm_t2_receipt_blake3(stmt, admitted_live),
        export_name: stmt.export_name().to_string(),
        import_policy: stmt.import_policy(),
        execution_mode: stmt.execution_mode(),
        host_wasm_jit_outside_lean_tcb: stmt.execution_mode().host_wasm_jit_outside_lean_tcb(),
        residual_assumptions: residuals,
        admitted: admitted_live,
        live_replayed: admitted_live,
        independent_kernel_verified: admitted_live,
        nanoda_stack_size_bytes,
    }
}

pub fn admit_wasm_t2_receipt(
    consumer_stmt: &ConsumerWasmT2Statement, wasm_bytes: &[u8], untrusted: &UntrustedWasmT2ReceiptInput<'_>,
) -> Result<AdmittedWasmT2Receipt, WasmT2AdmissionError> {
    let UntrustedWasmT2ReceiptInput {
        schema, verification_tier, semantics_module, soundness_theorem, spec_id, contract_id,
        abi_id, ssa_blake3, wasm_raw_blake3, artifact_blake3, statement_blake3, export_name,
        residual_assumptions, axioms, nanoda_passed, nanoda_stack_size_bytes, con_ron_passed,
        leanchecker_paranoid_passed, live_replayed, receipt_blake3,
    } = *untrusted;

    if schema != WASM_T2_RECEIPT_SCHEMA {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_BINDING_MISMATCH, format!("unexpected WASM T2 receipt schema `{schema}` (expected `{WASM_T2_RECEIPT_SCHEMA}`)")));
    }
    if verification_tier != WASM_T2_TIER_CANONICAL {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_TIER_FORBIDDEN, format!("WASM artifact MUST declare tier `{WASM_T2_TIER_CANONICAL}`, got `{verification_tier}`")));
    }
    if semantics_module != WASM_T2_SEMANTICS_MODULE || soundness_theorem != WASM_T2_SOUNDNESS_THEOREM {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_SEMANTICS_MISMATCH, format!("WASM T2 receipt MUST bind `{WASM_T2_SEMANTICS_MODULE}` / `{WASM_T2_SOUNDNESS_THEOREM}`")));
    }
    let _ = validate_wasm_binary_for_t2(wasm_bytes, consumer_stmt.import_policy(), consumer_stmt.export_name())?;
    let recomputed_raw = *blake3::hash(wasm_bytes).as_bytes();
    let recomputed_art = compute_wasm_t2_artifact_blake3(consumer_stmt.ssa_blake3(), wasm_bytes);
    if spec_id != *consumer_stmt.spec_id() || contract_id != *consumer_stmt.contract_id()
        || abi_id != *consumer_stmt.abi_id() || ssa_blake3 != *consumer_stmt.ssa_blake3()
        || wasm_raw_blake3 != *consumer_stmt.wasm_raw_blake3() || wasm_raw_blake3 != recomputed_raw
        || artifact_blake3 != *consumer_stmt.artifact_blake3() || artifact_blake3 != recomputed_art
        || statement_blake3 != *consumer_stmt.statement_blake3() || export_name != consumer_stmt.export_name()
    {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_BINDING_MISMATCH, "untrusted WASM T2 receipt identity/digest disagrees with consumer statement or raw .wasm bytes"));
    }
    let checked_residuals = validate_residual_set(consumer_stmt.execution_mode(), residual_assumptions)?;
    if checked_residuals.as_slice() != consumer_stmt.residual_assumptions() {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_RESIDUAL_MISMATCH, "untrusted WASM T2 receipt residual_assumptions disagrees with consumer statement residual set"));
    }
    for &ax in axioms {
        if ax == "sorryAx" || !WASM_T2_PERMITTED_AXIOMS.contains(&ax) {
            return Err(WasmT2AdmissionError::new(E_WASM_T2_FORBIDDEN_AXIOM, format!("unpermitted axiom `{ax}` in WASM T2 receipt")));
        }
    }
    if nanoda_stack_size_bytes != WASM_T2_NANODA_STACK_BYTES {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_KERNEL_GATE_FAILED, format!("nanoda_stack_size_bytes ({nanoda_stack_size_bytes}) != {WASM_T2_NANODA_STACK_BYTES}")));
    }
    if !nanoda_passed || !con_ron_passed || !leanchecker_paranoid_passed {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_KERNEL_GATE_FAILED, "all three independent kernels (nanoda_bin, con-ron, leanchecker-paranoid) must pass"));
    }
    if let Some(claimed) = receipt_blake3 {
        if claimed != compute_wasm_t2_receipt_blake3(consumer_stmt, live_replayed) {
            return Err(WasmT2AdmissionError::new(E_WASM_T2_RECEIPT_DIGEST_MISMATCH, "claimed receipt_blake3 disagrees with recomputed consumer WASM T2 digest"));
        }
    }
    Ok(build_receipt(consumer_stmt, false, checked_residuals, nanoda_stack_size_bytes))
}

pub fn admit_wasm_t2_with_token(
    consumer_stmt: &ConsumerWasmT2Statement, wasm_bytes: &[u8], token: &VerifiedWasmT2LiveReplayToken,
) -> Result<AdmittedWasmT2Receipt, WasmT2AdmissionError> {
    let _ = validate_wasm_binary_for_t2(wasm_bytes, consumer_stmt.import_policy(), consumer_stmt.export_name())?;
    let recomputed_raw = *blake3::hash(wasm_bytes).as_bytes();
    let recomputed_art = compute_wasm_t2_artifact_blake3(consumer_stmt.ssa_blake3(), wasm_bytes);
    if !ct_root_eq(&recomputed_raw, consumer_stmt.wasm_raw_blake3())
        || !ct_root_eq(&recomputed_art, consumer_stmt.artifact_blake3())
        || !ct_root_eq(token.statement_blake3(), consumer_stmt.statement_blake3())
        || !ct_root_eq(token.artifact_blake3(), consumer_stmt.artifact_blake3())
        || !ct_root_eq(token.wasm_raw_blake3(), consumer_stmt.wasm_raw_blake3())
    {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_BINDING_MISMATCH, "VerifiedWasmT2LiveReplayToken binding disagrees with consumer statement or raw .wasm bytes"));
    }
    Ok(build_receipt(consumer_stmt, true, consumer_stmt.residual_assumptions().to_vec(), WASM_T2_NANODA_STACK_BYTES))
}

pub fn execute_admitted_wasm_t2_verified(
    admitted: &AdmittedWasmT2Receipt, wasm_bytes: &[u8], args: &[WasmCoreVal], mem: &mut [u8], mem_pages: u32, fuel: u64,
) -> Result<WasmExecOutcome, WasmT2AdmissionError> {
    if !admitted.admitted() || !admitted.independent_kernel_verified() {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN, "refusing to execute WASM T2 artifact without independent_kernel_verified admission"));
    }
    if admitted.execution_mode() != WasmT2ExecutionMode::VerifiedWasmInterpCore {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_UNSUPPORTED_EXEC_MODE, "execute_admitted_wasm_t2_verified requires WasmT2ExecutionMode::VerifiedWasmInterpCore"));
    }
    if *blake3::hash(wasm_bytes).as_bytes() != *admitted.wasm_raw_blake3() {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_BINDING_MISMATCH, "wasm_bytes hash does not match admitted WASM T2 receipt"));
    }
    if (mem_pages as u64).checked_mul(WASM_CORE_PAGE_SIZE) != Some(mem.len() as u64) {
        return Err(WasmT2AdmissionError::new(E_WASM_T2_EXECUTION_FAILED, "linear memory slice byte length must equal mem_pages * 65536"));
    }
    let meta = find_exported_func_core(wasm_bytes, admitted.import_policy(), admitted.export_name().as_bytes())
        .map_err(|e| map_interp_err(e, "verified exec export lookup"))?;
    let body_bytes = &wasm_bytes[meta.code_body_start..meta.code_body_end];
    let mut locals = vec![WasmCoreVal::I64(0); 2048];
    let (num_locals, expr_off) = init_func_locals_from_body(&meta, body_bytes, args, &mut locals)
        .map_err(|e| WasmT2AdmissionError::new(E_WASM_T2_EXECUTION_FAILED, format!("{e:?}")))?;
    let (ops, targets, ops_len) = decode_and_guard_ops(&body_bytes[expr_off..], "verified exec decode", "verified exec wrap guard")?;
    let mut val_stack = vec![WasmCoreVal::I64(0); 256];
    let mut ctrl_stack = vec![WasmCtrlFrame { kind: WasmCtrlKind::Block, start_pc: 0, end_pc: 0, stack_height: 0, has_result: false, result_is_i64: false }; 128];
    exec_wasm_ops_bounded(
        &ops, &targets, ops_len, &mut locals, num_locals, &mut val_stack, &mut ctrl_stack,
        mem, mem_pages, fuel, matches!(meta.result_type, WasmCoreValType::I64),
    ).map_err(|e| WasmT2AdmissionError::new(E_WASM_T2_EXECUTION_FAILED, format!("{e:?}")))
}
