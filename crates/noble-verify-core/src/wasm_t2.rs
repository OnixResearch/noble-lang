#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Consumer-Owned `T2_PORTABLE_BYTECODE` WebAssembly PCC Statement & Receipt Admission Core.

use alloc::{collections::BTreeSet, format, string::{String, ToString}, vec, vec::Vec};
use noble_pcc_elf_core::tcb_parsers::wasm_interp_core::{
    check_guarded_i32_wrap_i64_ops, decode_wasm_body_ops, exec_wasm_ops_bounded, find_exported_func_core,
    init_func_locals_from_body, lookup_code_body_span_core, skip_code_body_locals_prefix,
    validate_wasm_module_core, WasmCoreOp, WasmCoreVal, WasmCoreValType, WasmCtrlFrame, WasmCtrlKind,
    WasmCtrlTarget, WasmExecOutcome, WasmImportAllowlistPolicy, WasmInterpError, WasmModuleSummary, WASM_CORE_PAGE_SIZE,
};
use crate::pqc_lms::{ct_root_eq, encode_hex, verify_lms_signature, LmsPublicKey, LmsSignature};
use crate::recipe::{define_coded_error, ensure, hash_cstr, hash_domain, hash_len_cstr, hash_u64, impl_getters, is_ascii_alnum_us, pub_err_codes};

pub const WASM_T2_TIER_CANONICAL: &str = "T2_PORTABLE_BYTECODE"; pub const WASM_T2_SEMANTICS_MODULE: &str = "NobleCoreWasmModuleSem";
pub const WASM_T2_VALIDATOR_FN: &str = "NobleCoreWasmModuleSem.validateWasmModule"; pub const WASM_T2_SOUNDNESS_THEOREM: &str = "NobleCoreWasmModuleSem.validateWasmModule_sound";
pub const WASM_T2_BOUNDARY_CONST: &str = "NobleCoreWasmModuleSem.canonicalWasmT2Boundary"; pub const WASM_T2_ARTIFACT_DOMAIN: &str = "noble-wasm-module-artifact/v1";
pub const WASM_T2_STATEMENT_DOMAIN: &str = "noble-wasm-t2-statement/v1"; pub const WASM_T2_RECEIPT_DOMAIN: &str = "noble-wasm-t2-receipt/v1";
pub const WASM_T2_RECEIPT_SCHEMA: &str = "noble-wasm-t2-receipt/v1"; pub const WASM_T2_STRUCTURAL_ONLY_MODE: &str = "structural_only_unverified";
pub const WASM_T2_LIVE_REPLAYED_MODE: &str = "triple_kernel_live_replayed"; pub const WASM_T2_LMS_SIGN_DOMAIN: &[u8] = b"noble-wasm-t2-lms-auth/v1\0";
pub const WASM_T2_NANODA_STACK_BYTES: u64 = 8_388_608; pub const WASM_T2_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

pub_err_codes!(
    E_WASM_T2_TIER_FORBIDDEN, E_WASM_T2_MISSING_HOST_JIT_RESIDUAL, E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL,
    E_WASM_T2_MISSING_BASELINE_RESIDUAL, E_WASM_T2_RESIDUAL_MISMATCH, E_WASM_T2_ROGUE_IMPORT, E_WASM_T2_ULEB128_OVERFLOW,
    E_WASM_T2_UNGUARDED_WRAP, E_WASM_T2_INVALID_MODULE, E_WASM_T2_EXPORT_NOT_FOUND, E_WASM_T2_INVALID_EXPORT_NAME,
    E_WASM_T2_SEMANTICS_MISMATCH, E_WASM_T2_BINDING_MISMATCH, E_WASM_T2_FORBIDDEN_AXIOM, E_WASM_T2_KERNEL_GATE_FAILED,
    E_WASM_T2_RECEIPT_DIGEST_MISMATCH, E_WASM_T2_LMS_AUTH_FAILED, E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN,
    E_WASM_T2_UNSUPPORTED_EXEC_MODE, E_WASM_T2_EXECUTION_FAILED,
);
define_coded_error!(WasmT2AdmissionError);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResidualAssumption { PhysicalCpuSilicon, MicroarchitecturalSideChannels, PinnedExternalVerifierBinaries, WasmHostJit, WasmVerifiedInterpreter }
impl ResidualAssumption {
    pub const fn canonical_str(self) -> &'static str {
        match self {
            Self::PhysicalCpuSilicon => "physical_cpu_silicon", Self::MicroarchitecturalSideChannels => "microarchitectural_side_channels",
            Self::PinnedExternalVerifierBinaries => "pinned_external_verifier_binaries", Self::WasmHostJit => "host_wasm_jit_outside_lean_tcb",
            Self::WasmVerifiedInterpreter => "wasm_verified_interpreter",
        }
    }
    pub fn mandatory_for_host_jit() -> [Self; 4] { [Self::PhysicalCpuSilicon, Self::MicroarchitecturalSideChannels, Self::PinnedExternalVerifierBinaries, Self::WasmHostJit] }
    pub fn mandatory_for_verified_interp() -> [Self; 4] { [Self::PhysicalCpuSilicon, Self::MicroarchitecturalSideChannels, Self::PinnedExternalVerifierBinaries, Self::WasmVerifiedInterpreter] }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmT2ExecutionMode { HostWasmJit, VerifiedWasmInterpCore }
impl WasmT2ExecutionMode {
    pub const fn as_str(self) -> &'static str { match self { Self::HostWasmJit => "host_wasm_jit", Self::VerifiedWasmInterpCore => "verified_wasm_interp_core" } }
    pub const fn host_wasm_jit_outside_lean_tcb(self) -> bool { matches!(self, Self::HostWasmJit) }
}

#[derive(Clone, Debug)]
pub struct ConsumerWasmT2Spec<'a> {
    pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32], pub ssa_blake3: [u8; 32],
    pub export_name: &'a str, pub wasm_bytes: &'a [u8], pub import_policy: WasmImportAllowlistPolicy,
    pub execution_mode: WasmT2ExecutionMode, pub declared_residuals: &'a [ResidualAssumption],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerWasmT2Statement {
    spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32], ssa_blake3: [u8; 32],
    wasm_raw_blake3: [u8; 32], artifact_blake3: [u8; 32], statement_blake3: [u8; 32],
    export_name: String, import_policy: WasmImportAllowlistPolicy, execution_mode: WasmT2ExecutionMode,
    residual_assumptions: Vec<ResidualAssumption>, module_summary: WasmModuleSummary, lean_statement_signature: String,
}
impl_getters!(ConsumerWasmT2Statement {
    cref spec_id: [u8; 32], cref contract_id: [u8; 32], cref abi_id: [u8; 32], cref ssa_blake3: [u8; 32],
    cref wasm_raw_blake3: [u8; 32], cref artifact_blake3: [u8; 32], cref statement_blake3: [u8; 32],
    ref export_name: str, copy import_policy: WasmImportAllowlistPolicy, copy execution_mode: WasmT2ExecutionMode,
    ref residual_assumptions: [ResidualAssumption], copy module_summary: WasmModuleSummary, ref lean_statement_signature: str,
});
impl ConsumerWasmT2Statement {
    fn digest_tuple(&self) -> [&[u8; 32]; 7] {
        [&self.spec_id, &self.contract_id, &self.abi_id, &self.ssa_blake3, &self.wasm_raw_blake3, &self.artifact_blake3, &self.statement_blake3]
    }
}

#[derive(Clone, Debug)]
pub struct UntrustedWasmT2ReceiptInput<'a> {
    pub schema: &'a str, pub verification_tier: &'a str, pub semantics_module: &'a str, pub soundness_theorem: &'a str,
    pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32], pub ssa_blake3: [u8; 32],
    pub wasm_raw_blake3: [u8; 32], pub artifact_blake3: [u8; 32], pub statement_blake3: [u8; 32],
    pub export_name: &'a str, pub residual_assumptions: &'a [ResidualAssumption], pub axioms: &'a [&'a str],
    pub nanoda_passed: bool, pub nanoda_stack_size_bytes: u64, pub con_ron_passed: bool,
    pub leanchecker_paranoid_passed: bool, pub live_replayed: bool, pub receipt_blake3: Option<[u8; 32]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedWasmT2LiveReplayToken { statement_blake3: [u8; 32], artifact_blake3: [u8; 32], wasm_raw_blake3: [u8; 32], lms_pubkey_blake3: String, lms_signature_blake3: String }
impl_getters!(VerifiedWasmT2LiveReplayToken { cref statement_blake3: [u8; 32], cref artifact_blake3: [u8; 32], cref wasm_raw_blake3: [u8; 32], ref lms_pubkey_blake3: str, ref lms_signature_blake3: str });
impl VerifiedWasmT2LiveReplayToken {
    pub fn verify_lms_signature(stmt: &ConsumerWasmT2Statement, pubkey: &LmsPublicKey, sig: &LmsSignature) -> Result<Self, WasmT2AdmissionError> {
        let v = verify_lms_signature(pubkey, sig, &wasm_t2_lms_signing_message(stmt)).map_err(|e| WasmT2AdmissionError::new(E_WASM_T2_LMS_AUTH_FAILED, format!("WASM T2 LMS signature verification failed: {e}")))?;
        Ok(Self { statement_blake3: *stmt.statement_blake3(), artifact_blake3: *stmt.artifact_blake3(), wasm_raw_blake3: *stmt.wasm_raw_blake3(), lms_pubkey_blake3: v.pubkey_blake3().to_string(), lms_signature_blake3: v.signature_blake3().to_string() })
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedWasmT2Receipt {
    schema: &'static str, verification_tier: &'static str, verification_mode: &'static str, semantics_module: &'static str, soundness_theorem: &'static str,
    spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32], ssa_blake3: [u8; 32], wasm_raw_blake3: [u8; 32], artifact_blake3: [u8; 32], statement_blake3: [u8; 32], receipt_blake3: [u8; 32],
    export_name: String, import_policy: WasmImportAllowlistPolicy, execution_mode: WasmT2ExecutionMode, host_wasm_jit_outside_lean_tcb: bool,
    residual_assumptions: Vec<ResidualAssumption>, admitted: bool, live_replayed: bool, independent_kernel_verified: bool, nanoda_stack_size_bytes: u64,
}
impl_getters!(AdmittedWasmT2Receipt {
    copy schema: &'static str, copy verification_tier: &'static str, copy verification_mode: &'static str, copy semantics_module: &'static str, copy soundness_theorem: &'static str,
    cref spec_id: [u8; 32], cref contract_id: [u8; 32], cref abi_id: [u8; 32], cref ssa_blake3: [u8; 32], cref wasm_raw_blake3: [u8; 32], cref artifact_blake3: [u8; 32], cref statement_blake3: [u8; 32], cref receipt_blake3: [u8; 32],
    ref export_name: str, copy import_policy: WasmImportAllowlistPolicy, copy execution_mode: WasmT2ExecutionMode, copy host_wasm_jit_outside_lean_tcb: bool, ref residual_assumptions: [ResidualAssumption],
    copy admitted: bool, copy live_replayed: bool, copy independent_kernel_verified: bool, copy nanoda_stack_size_bytes: u64,
});

fn map_interp_err(err: WasmInterpError, ctx: &str) -> WasmT2AdmissionError {
    let code = match err {
        WasmInterpError::UnauthorizedImport => E_WASM_T2_ROGUE_IMPORT, WasmInterpError::Uleb128Overflow | WasmInterpError::Sleb128Overflow => E_WASM_T2_ULEB128_OVERFLOW,
        WasmInterpError::UnguardedI32WrapI64 => E_WASM_T2_UNGUARDED_WRAP, WasmInterpError::ExportNotFound => E_WASM_T2_EXPORT_NOT_FOUND, _ => E_WASM_T2_INVALID_MODULE,
    };
    WasmT2AdmissionError::new(code, format!("{ctx}: {err:?}"))
}
pub fn compute_wasm_t2_artifact_blake3(ssa_blake3: &[u8; 32], wasm_bytes: &[u8]) -> [u8; 32] {
    let mut h = hash_domain(WASM_T2_ARTIFACT_DOMAIN);
    hash_cstr(&mut h, WASM_T2_TIER_CANONICAL); hash_cstr(&mut h, &encode_hex(ssa_blake3));
    hash_u64(&mut h, wasm_bytes.len() as u64); h.update(wasm_bytes); *h.finalize().as_bytes()
}
fn validate_residual_set(mode: WasmT2ExecutionMode, declared: &[ResidualAssumption]) -> Result<Vec<ResidualAssumption>, WasmT2AdmissionError> {
    let set: BTreeSet<_> = declared.iter().copied().collect();
    for b in [ResidualAssumption::PhysicalCpuSilicon, ResidualAssumption::MicroarchitecturalSideChannels, ResidualAssumption::PinnedExternalVerifierBinaries] {
        ensure!(set.contains(&b), WasmT2AdmissionError::new(E_WASM_T2_MISSING_BASELINE_RESIDUAL, format!("missing baseline residual `{}`", b.canonical_str())));
    }
    let (req, code, msg) = match mode {
        WasmT2ExecutionMode::HostWasmJit => (ResidualAssumption::WasmHostJit, E_WASM_T2_MISSING_HOST_JIT_RESIDUAL, "HostWasmJit MUST declare WasmHostJit"),
        WasmT2ExecutionMode::VerifiedWasmInterpCore => (ResidualAssumption::WasmVerifiedInterpreter, E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL, "VerifiedWasmInterpCore MUST declare WasmVerifiedInterpreter"),
    };
    ensure!(set.contains(&req), WasmT2AdmissionError::new(code, msg));
    Ok(set.into_iter().collect())
}
const fn policy_tag(policy: WasmImportAllowlistPolicy) -> &'static str {
    match policy { WasmImportAllowlistPolicy::DenyAll => "pureNoImportPolicy", WasmImportAllowlistPolicy::EnvMemoryOnly => "envMemoryOnlyPolicy" }
}
pub fn compute_wasm_t2_receipt_blake3(stmt: &ConsumerWasmT2Statement, live_replayed: bool) -> [u8; 32] {
    let mut h = hash_domain(WASM_T2_RECEIPT_DOMAIN);
    for s in [WASM_T2_RECEIPT_SCHEMA, WASM_T2_TIER_CANONICAL, WASM_T2_SEMANTICS_MODULE, WASM_T2_SOUNDNESS_THEOREM] { hash_cstr(&mut h, s); }
    for d in stmt.digest_tuple() { h.update(d); }
    hash_len_cstr(&mut h, stmt.export_name()); h.update(&[u8::from(live_replayed)]); hash_u64(&mut h, WASM_T2_NANODA_STACK_BYTES); *h.finalize().as_bytes()
}
pub fn wasm_t2_lms_signing_message(stmt: &ConsumerWasmT2Statement) -> Vec<u8> {
    let mut msg = Vec::with_capacity(280);
    msg.extend_from_slice(WASM_T2_LMS_SIGN_DOMAIN);
    for s in [WASM_T2_TIER_CANONICAL, WASM_T2_SEMANTICS_MODULE] { msg.extend_from_slice(s.as_bytes()); msg.push(0); }
    for d in stmt.digest_tuple() { msg.extend_from_slice(d); }
    msg
}
pub fn validate_wasm_export_name_ident(export_name: &str) -> Result<(), WasmT2AdmissionError> {
    ensure!(!export_name.is_empty(), WasmT2AdmissionError::new(E_WASM_T2_EXPORT_NOT_FOUND, "export_name must be non-empty"));
    ensure!(export_name.len() <= 128 && is_ascii_alnum_us(export_name), WasmT2AdmissionError::new(E_WASM_T2_INVALID_EXPORT_NAME, format!("invalid export_name `{export_name}`")));
    Ok(())
}
fn decode_and_guard_ops(expr: &[u8], decode_ctx: &str, guard_ctx: &str) -> Result<(Vec<WasmCoreOp>, Vec<WasmCtrlTarget>, usize), WasmT2AdmissionError> {
    let cap = expr.len().saturating_add(16);
    let (mut ops, mut targets) = (vec![WasmCoreOp::Nop; cap], vec![WasmCtrlTarget { has_else: false, else_pc: 0, end_pc: 0 }; cap]);
    let ops_len = decode_wasm_body_ops(expr, &mut ops, &mut targets).map_err(|e| map_interp_err(e, decode_ctx))?;
    check_guarded_i32_wrap_i64_ops(&ops, ops_len).map_err(|e| map_interp_err(e, guard_ctx))?;
    Ok((ops, targets, ops_len))
}
pub fn validate_wasm_binary_for_t2(wasm_bytes: &[u8], import_policy: WasmImportAllowlistPolicy, export_name: &str) -> Result<WasmModuleSummary, WasmT2AdmissionError> {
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
    let (wasm_raw_blake3, artifact_blake3) = (*blake3::hash(wasm_bytes).as_bytes(), compute_wasm_t2_artifact_blake3(&ssa_blake3, wasm_bytes));
    let mut h = hash_domain(WASM_T2_STATEMENT_DOMAIN);
    for s in [WASM_T2_TIER_CANONICAL, WASM_T2_SEMANTICS_MODULE, WASM_T2_SOUNDNESS_THEOREM, WASM_T2_BOUNDARY_CONST] { hash_cstr(&mut h, s); }
    for d in [&spec_id, &contract_id, &abi_id, &ssa_blake3, &wasm_raw_blake3, &artifact_blake3] { h.update(d); }
    hash_len_cstr(&mut h, export_name); hash_cstr(&mut h, policy_tag(import_policy)); hash_cstr(&mut h, execution_mode.as_str());
    hash_u64(&mut h, residuals.len() as u64);
    for &r in &residuals { hash_len_cstr(&mut h, r.canonical_str()); }
    let lean_statement_signature = format!(
        "theorem wasm_t2_{export_name}_certified : {WASM_T2_BOUNDARY_CONST}.tier = .T2_WASM_BYTECODE /\\ {WASM_T2_BOUNDARY_CONST}.hostWasmJitOutsideLeanTcb = {} /\\ {WASM_T2_VALIDATOR_FN} {WASM_T2_SEMANTICS_MODULE}.{} artifactBytes \"{export_name}\" coreExpr = true",
        execution_mode.host_wasm_jit_outside_lean_tcb(), policy_tag(import_policy),
    );
    Ok(ConsumerWasmT2Statement {
        spec_id, contract_id, abi_id, ssa_blake3, wasm_raw_blake3, artifact_blake3, statement_blake3: *h.finalize().as_bytes(),
        export_name: export_name.to_string(), import_policy, execution_mode, residual_assumptions: residuals, module_summary, lean_statement_signature,
    })
}

fn build_receipt(stmt: &ConsumerWasmT2Statement, admitted_live: bool, residuals: Vec<ResidualAssumption>, nanoda_stack_size_bytes: u64) -> AdmittedWasmT2Receipt {
    AdmittedWasmT2Receipt {
        schema: WASM_T2_RECEIPT_SCHEMA, verification_tier: WASM_T2_TIER_CANONICAL,
        verification_mode: if admitted_live { WASM_T2_LIVE_REPLAYED_MODE } else { WASM_T2_STRUCTURAL_ONLY_MODE },
        semantics_module: WASM_T2_SEMANTICS_MODULE, soundness_theorem: WASM_T2_SOUNDNESS_THEOREM,
        spec_id: *stmt.spec_id(), contract_id: *stmt.contract_id(), abi_id: *stmt.abi_id(), ssa_blake3: *stmt.ssa_blake3(),
        wasm_raw_blake3: *stmt.wasm_raw_blake3(), artifact_blake3: *stmt.artifact_blake3(), statement_blake3: *stmt.statement_blake3(),
        receipt_blake3: compute_wasm_t2_receipt_blake3(stmt, admitted_live), export_name: stmt.export_name().to_string(),
        import_policy: stmt.import_policy(), execution_mode: stmt.execution_mode(),
        host_wasm_jit_outside_lean_tcb: stmt.execution_mode().host_wasm_jit_outside_lean_tcb(), residual_assumptions: residuals,
        admitted: admitted_live, live_replayed: admitted_live, independent_kernel_verified: admitted_live, nanoda_stack_size_bytes,
    }
}

pub fn admit_wasm_t2_receipt(consumer_stmt: &ConsumerWasmT2Statement, wasm_bytes: &[u8], untrusted: &UntrustedWasmT2ReceiptInput<'_>) -> Result<AdmittedWasmT2Receipt, WasmT2AdmissionError> {
    let UntrustedWasmT2ReceiptInput {
        schema, verification_tier, semantics_module, soundness_theorem, spec_id, contract_id, abi_id, ssa_blake3,
        wasm_raw_blake3, artifact_blake3, statement_blake3, export_name, residual_assumptions, axioms,
        nanoda_passed, nanoda_stack_size_bytes, con_ron_passed, leanchecker_paranoid_passed, live_replayed, receipt_blake3,
    } = *untrusted;
    ensure!(schema == WASM_T2_RECEIPT_SCHEMA, WasmT2AdmissionError::new(E_WASM_T2_BINDING_MISMATCH, format!("unexpected schema `{schema}`")));
    ensure!(verification_tier == WASM_T2_TIER_CANONICAL, WasmT2AdmissionError::new(E_WASM_T2_TIER_FORBIDDEN, format!("expected tier `{WASM_T2_TIER_CANONICAL}`, got `{verification_tier}`")));
    ensure!(semantics_module == WASM_T2_SEMANTICS_MODULE && soundness_theorem == WASM_T2_SOUNDNESS_THEOREM, WasmT2AdmissionError::new(E_WASM_T2_SEMANTICS_MISMATCH, "WASM T2 semantics/theorem mismatch"));
    let _ = validate_wasm_binary_for_t2(wasm_bytes, consumer_stmt.import_policy(), consumer_stmt.export_name())?;
    let (re_raw, re_art) = (*blake3::hash(wasm_bytes).as_bytes(), compute_wasm_t2_artifact_blake3(consumer_stmt.ssa_blake3(), wasm_bytes));
    ensure!(
        spec_id == *consumer_stmt.spec_id() && contract_id == *consumer_stmt.contract_id() && abi_id == *consumer_stmt.abi_id()
            && ssa_blake3 == *consumer_stmt.ssa_blake3() && wasm_raw_blake3 == *consumer_stmt.wasm_raw_blake3() && wasm_raw_blake3 == re_raw
            && artifact_blake3 == *consumer_stmt.artifact_blake3() && artifact_blake3 == re_art && statement_blake3 == *consumer_stmt.statement_blake3()
            && export_name == consumer_stmt.export_name(),
        WasmT2AdmissionError::new(E_WASM_T2_BINDING_MISMATCH, "untrusted WASM T2 receipt identity/digest disagrees with consumer statement or raw .wasm bytes")
    );
    let checked_residuals = validate_residual_set(consumer_stmt.execution_mode(), residual_assumptions)?;
    ensure!(checked_residuals.as_slice() == consumer_stmt.residual_assumptions(), WasmT2AdmissionError::new(E_WASM_T2_RESIDUAL_MISMATCH, "residual_assumptions disagrees with consumer statement"));
    for &ax in axioms { ensure!(ax != "sorryAx" && WASM_T2_PERMITTED_AXIOMS.contains(&ax), WasmT2AdmissionError::new(E_WASM_T2_FORBIDDEN_AXIOM, format!("unpermitted axiom `{ax}`"))); }
    ensure!(nanoda_stack_size_bytes == WASM_T2_NANODA_STACK_BYTES && nanoda_passed && con_ron_passed && leanchecker_paranoid_passed, WasmT2AdmissionError::new(E_WASM_T2_KERNEL_GATE_FAILED, "triple-kernel gate or 8 MiB nanoda stack check failed"));
    ensure!(receipt_blake3.is_none_or(|c| c == compute_wasm_t2_receipt_blake3(consumer_stmt, live_replayed)), WasmT2AdmissionError::new(E_WASM_T2_RECEIPT_DIGEST_MISMATCH, "claimed receipt_blake3 mismatch"));
    Ok(build_receipt(consumer_stmt, false, checked_residuals, nanoda_stack_size_bytes))
}

pub fn admit_wasm_t2_with_token(consumer_stmt: &ConsumerWasmT2Statement, wasm_bytes: &[u8], token: &VerifiedWasmT2LiveReplayToken) -> Result<AdmittedWasmT2Receipt, WasmT2AdmissionError> {
    let _ = validate_wasm_binary_for_t2(wasm_bytes, consumer_stmt.import_policy(), consumer_stmt.export_name())?;
    let (re_raw, re_art) = (*blake3::hash(wasm_bytes).as_bytes(), compute_wasm_t2_artifact_blake3(consumer_stmt.ssa_blake3(), wasm_bytes));
    ensure!(
        ct_root_eq(&re_raw, consumer_stmt.wasm_raw_blake3()) && ct_root_eq(&re_art, consumer_stmt.artifact_blake3())
            && ct_root_eq(token.statement_blake3(), consumer_stmt.statement_blake3()) && ct_root_eq(token.artifact_blake3(), consumer_stmt.artifact_blake3()) && ct_root_eq(token.wasm_raw_blake3(), consumer_stmt.wasm_raw_blake3()),
        WasmT2AdmissionError::new(E_WASM_T2_BINDING_MISMATCH, "VerifiedWasmT2LiveReplayToken binding disagrees with consumer statement or raw .wasm bytes")
    );
    Ok(build_receipt(consumer_stmt, true, consumer_stmt.residual_assumptions().to_vec(), WASM_T2_NANODA_STACK_BYTES))
}
pub fn execute_admitted_wasm_t2_verified(admitted: &AdmittedWasmT2Receipt, wasm_bytes: &[u8], args: &[WasmCoreVal], mem: &mut [u8], mem_pages: u32, fuel: u64) -> Result<WasmExecOutcome, WasmT2AdmissionError> {
    ensure!(admitted.admitted() && admitted.independent_kernel_verified(), WasmT2AdmissionError::new(E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN, "refusing to execute unverified WASM T2 artifact"));
    ensure!(admitted.execution_mode() == WasmT2ExecutionMode::VerifiedWasmInterpCore, WasmT2AdmissionError::new(E_WASM_T2_UNSUPPORTED_EXEC_MODE, "requires VerifiedWasmInterpCore"));
    ensure!(*blake3::hash(wasm_bytes).as_bytes() == *admitted.wasm_raw_blake3(), WasmT2AdmissionError::new(E_WASM_T2_BINDING_MISMATCH, "wasm_bytes hash mismatch"));
    ensure!((mem_pages as u64).checked_mul(WASM_CORE_PAGE_SIZE) == Some(mem.len() as u64), WasmT2AdmissionError::new(E_WASM_T2_EXECUTION_FAILED, "mem.len() != mem_pages * 65536"));
    let meta = find_exported_func_core(wasm_bytes, admitted.import_policy(), admitted.export_name().as_bytes()).map_err(|e| map_interp_err(e, "verified exec export lookup"))?;
    let body_bytes = &wasm_bytes[meta.code_body_start..meta.code_body_end];
    let mut locals = vec![WasmCoreVal::I64(0); 2048];
    let (num_locals, expr_off) = init_func_locals_from_body(&meta, body_bytes, args, &mut locals).map_err(|e| WasmT2AdmissionError::new(E_WASM_T2_EXECUTION_FAILED, format!("{e:?}")))?;
    let (ops, targets, ops_len) = decode_and_guard_ops(&body_bytes[expr_off..], "verified exec decode", "verified exec wrap guard")?;
    let (mut val_stack, mut ctrl_stack) = (vec![WasmCoreVal::I64(0); 256], vec![WasmCtrlFrame { kind: WasmCtrlKind::Block, start_pc: 0, end_pc: 0, stack_height: 0, has_result: false, result_is_i64: false }; 128]);
    exec_wasm_ops_bounded(&ops, &targets, ops_len, &mut locals, num_locals, &mut val_stack, &mut ctrl_stack, mem, mem_pages, fuel, matches!(meta.result_type, WasmCoreValType::I64)).map_err(|e| WasmT2AdmissionError::new(E_WASM_T2_EXECUTION_FAILED, format!("{e:?}")))
}
