#![forbid(unsafe_code)]
use crate::{npkg_v3_core::DEV_CI_LMS_PUBKEY_BLAKE3, pqc_lms::*, recipe::*};
use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use noble_pcc_elf_core::tcb_parsers::{
    wasm_interp_core::*,
    wasm_t2_admit_core::{
        verify_wasm_t2_admission, verify_wasm_t2_custody, verify_wasm_t2_disclosures,
        verify_wasm_t2_header, RESIDUAL_BROWSER_WASM_JIT, RESIDUAL_PHYSICAL_CPU_SILICON,
        RESIDUAL_PINNED_VERIFIER_BINARIES, WASM_T2_TIER_HOST_JIT, WASM_T2_TIER_VERIFIED_INTERP,
    },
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
pub_err_codes!(
    E_WASM_T2_TIER_FORBIDDEN,
    E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
    E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL,
    E_WASM_T2_MISSING_BASELINE_RESIDUAL,
    E_WASM_T2_RESIDUAL_MISMATCH,
    E_WASM_T2_ROGUE_IMPORT,
    E_WASM_T2_ULEB128_OVERFLOW,
    E_WASM_T2_UNGUARDED_WRAP,
    E_WASM_T2_INVALID_MODULE,
    E_WASM_T2_EXPORT_NOT_FOUND,
    E_WASM_T2_INVALID_EXPORT_NAME,
    E_WASM_T2_SEMANTICS_MISMATCH,
    E_WASM_T2_BINDING_MISMATCH,
    E_WASM_T2_FORBIDDEN_AXIOM,
    E_WASM_T2_KERNEL_GATE_FAILED,
    E_WASM_T2_RECEIPT_DIGEST_MISMATCH,
    E_WASM_T2_LMS_AUTH_FAILED,
    E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN,
    E_WASM_T2_UNSUPPORTED_EXEC_MODE,
    E_WASM_T2_EXECUTION_FAILED
);
define_coded_error!(WasmT2AdmissionError);
#[inline]
fn werr(code: &'static str, msg: impl Into<String>) -> WasmT2AdmissionError {
    WasmT2AdmissionError::new(code, msg)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResidualAssumption {
    PhysicalCpuSilicon,
    MicroarchitecturalSideChannels,
    PinnedExternalVerifierBinaries,
    WasmHostJit,
    WasmVerifiedInterpreter,
}
impl_str_enum!(ResidualAssumption, canonical_str {
    PhysicalCpuSilicon => "physical_cpu_silicon",
    MicroarchitecturalSideChannels => "microarchitectural_side_channels",
    PinnedExternalVerifierBinaries => "pinned_external_verifier_binaries",
    WasmHostJit => "host_wasm_jit_outside_lean_tcb",
    WasmVerifiedInterpreter => "wasm_verified_interpreter",
});
impl ResidualAssumption {
    const BASELINE: [Self; 3] = [
        Self::PhysicalCpuSilicon,
        Self::MicroarchitecturalSideChannels,
        Self::PinnedExternalVerifierBinaries,
    ];
    const fn with_mode(extra: Self) -> [Self; 4] {
        [
            Self::PhysicalCpuSilicon,
            Self::MicroarchitecturalSideChannels,
            Self::PinnedExternalVerifierBinaries,
            extra,
        ]
    }
    pub fn mandatory_for_host_jit() -> [Self; 4] {
        Self::with_mode(Self::WasmHostJit)
    }
    pub fn mandatory_for_verified_interp() -> [Self; 4] {
        Self::with_mode(Self::WasmVerifiedInterpreter)
    }
}
const fn wasm_t2_verus_tier(mode: WasmT2ExecutionMode) -> u8 {
    match mode {
        WasmT2ExecutionMode::HostWasmJit => WASM_T2_TIER_HOST_JIT,
        WasmT2ExecutionMode::VerifiedWasmInterpCore => WASM_T2_TIER_VERIFIED_INTERP,
    }
}
fn wasm_t2_disclosure_mask(declared: &[ResidualAssumption]) -> u32 {
    let mut mask = 0u32;
    for r in declared {
        match r {
            ResidualAssumption::PhysicalCpuSilicon => mask |= RESIDUAL_PHYSICAL_CPU_SILICON,
            ResidualAssumption::PinnedExternalVerifierBinaries => {
                mask |= RESIDUAL_PINNED_VERIFIER_BINARIES
            }
            ResidualAssumption::WasmHostJit => mask |= RESIDUAL_BROWSER_WASM_JIT,
            ResidualAssumption::MicroarchitecturalSideChannels
            | ResidualAssumption::WasmVerifiedInterpreter => {}
        }
    }
    mask
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmT2ExecutionMode {
    HostWasmJit,
    VerifiedWasmInterpCore,
}
impl_str_enum!(WasmT2ExecutionMode, as_str {
    HostWasmJit => "host_wasm_jit",
    VerifiedWasmInterpCore => "verified_wasm_interp_core",
});
impl WasmT2ExecutionMode {
    pub const fn host_wasm_jit_outside_lean_tcb(self) -> bool {
        matches!(self, Self::HostWasmJit)
    }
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WasmT2Digests {
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    ssa_blake3: [u8; 32],
    wasm_raw_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    statement_blake3: [u8; 32],
}
impl WasmT2Digests {
    fn tuple(&self) -> [&[u8; 32]; 7] {
        [
            &self.spec_id,
            &self.contract_id,
            &self.abi_id,
            &self.ssa_blake3,
            &self.wasm_raw_blake3,
            &self.artifact_blake3,
            &self.statement_blake3,
        ]
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerWasmT2Statement {
    d: WasmT2Digests,
    export_name: String,
    import_policy: WasmImportAllowlistPolicy,
    execution_mode: WasmT2ExecutionMode,
    residual_assumptions: Vec<ResidualAssumption>,
    module_summary: WasmModuleSummary,
    lean_statement_signature: String,
}
impl_getters!(ConsumerWasmT2Statement {
    ref export_name: str,
    copy import_policy: WasmImportAllowlistPolicy,
    copy execution_mode: WasmT2ExecutionMode,
    ref residual_assumptions: [ResidualAssumption],
    copy module_summary: WasmModuleSummary,
    ref lean_statement_signature: str,
});
delegate_getters!(ConsumerWasmT2Statement => d {
    cref spec_id: [u8; 32],
    cref contract_id: [u8; 32],
    cref abi_id: [u8; 32],
    cref ssa_blake3: [u8; 32],
    cref wasm_raw_blake3: [u8; 32],
    cref artifact_blake3: [u8; 32],
    cref statement_blake3: [u8; 32],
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
    cref statement_blake3: [u8; 32],
    cref artifact_blake3: [u8; 32],
    cref wasm_raw_blake3: [u8; 32],
    ref lms_pubkey_blake3: str,
    ref lms_signature_blake3: str,
});
impl VerifiedWasmT2LiveReplayToken {
    pub fn verify_lms_signature(
        stmt: &ConsumerWasmT2Statement,
        pubkey: &LmsPublicKey,
        sig: &LmsSignature,
    ) -> Result<Self, WasmT2AdmissionError> {
        let v = verify_lms_signature(pubkey, sig, &wasm_t2_lms_signing_message(stmt))
            .map_err(|e| werr(E_WASM_T2_LMS_AUTH_FAILED, format!("WASM T2 LMS: {e}")))?;
        let _custody_w = verify_wasm_t2_custody(
            stmt.d.wasm_raw_blake3 != [0u8; 32],
            stmt.d.spec_id != [0u8; 32],
            !v.pubkey_blake3().is_empty(),
            v.pubkey_blake3() == encode_hex(&DEV_CI_LMS_PUBKEY_BLAKE3),
            true,
        )
        .map_err(|e| werr(E_WASM_T2_LMS_AUTH_FAILED, format!("WASM T2 custody: {e:?}")))?;
        Ok(Self {
            statement_blake3: stmt.d.statement_blake3,
            artifact_blake3: stmt.d.artifact_blake3,
            wasm_raw_blake3: stmt.d.wasm_raw_blake3,
            lms_pubkey_blake3: v.pubkey_blake3().to_string(),
            lms_signature_blake3: v.signature_blake3().to_string(),
        })
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedWasmT2Receipt {
    d: WasmT2Digests,
    receipt_blake3: [u8; 32],
    export_name: String,
    import_policy: WasmImportAllowlistPolicy,
    execution_mode: WasmT2ExecutionMode,
    residual_assumptions: Vec<ResidualAssumption>,
    live_replayed: bool,
    nanoda_stack_size_bytes: u64,
}
impl_getters!(AdmittedWasmT2Receipt {
    cref receipt_blake3: [u8; 32],
    ref export_name: str,
    copy import_policy: WasmImportAllowlistPolicy,
    copy execution_mode: WasmT2ExecutionMode,
    ref residual_assumptions: [ResidualAssumption],
    copy live_replayed: bool,
    copy nanoda_stack_size_bytes: u64,
});
delegate_getters!(AdmittedWasmT2Receipt => d {
    cref spec_id: [u8; 32],
    cref contract_id: [u8; 32],
    cref abi_id: [u8; 32],
    cref ssa_blake3: [u8; 32],
    cref wasm_raw_blake3: [u8; 32],
    cref artifact_blake3: [u8; 32],
    cref statement_blake3: [u8; 32],
});
impl AdmittedWasmT2Receipt {
    pub const fn schema(&self) -> &'static str {
        WASM_T2_RECEIPT_SCHEMA
    }
    pub const fn verification_tier(&self) -> &'static str {
        WASM_T2_TIER_CANONICAL
    }
    pub const fn semantics_module(&self) -> &'static str {
        WASM_T2_SEMANTICS_MODULE
    }
    pub const fn soundness_theorem(&self) -> &'static str {
        WASM_T2_SOUNDNESS_THEOREM
    }
    pub const fn verification_mode(&self) -> &'static str {
        if self.live_replayed {
            WASM_T2_LIVE_REPLAYED_MODE
        } else {
            WASM_T2_STRUCTURAL_ONLY_MODE
        }
    }
    pub const fn host_wasm_jit_outside_lean_tcb(&self) -> bool {
        self.execution_mode.host_wasm_jit_outside_lean_tcb()
    }
    pub const fn admitted(&self) -> bool {
        self.live_replayed
    }
    pub const fn independent_kernel_verified(&self) -> bool {
        self.live_replayed
    }
}
fn map_interp_err(err: WasmInterpError, ctx: &str) -> WasmT2AdmissionError {
    werr(
        match err {
            WasmInterpError::UnauthorizedImport => E_WASM_T2_ROGUE_IMPORT,
            WasmInterpError::Uleb128Overflow | WasmInterpError::Sleb128Overflow => {
                E_WASM_T2_ULEB128_OVERFLOW
            }
            WasmInterpError::UnguardedI32WrapI64 => E_WASM_T2_UNGUARDED_WRAP,
            WasmInterpError::ExportNotFound => E_WASM_T2_EXPORT_NOT_FOUND,
            _ => E_WASM_T2_INVALID_MODULE,
        },
        format!("{ctx}: {err:?}"),
    )
}
pub fn compute_wasm_t2_artifact_blake3(ssa_blake3: &[u8; 32], wasm_bytes: &[u8]) -> [u8; 32] {
    let mut h = hash_domain(WASM_T2_ARTIFACT_DOMAIN);
    hash_cstr(&mut h, WASM_T2_TIER_CANONICAL);
    hash_cstr(&mut h, &encode_hex(ssa_blake3));
    hash_u64(&mut h, wasm_bytes.len() as u64);
    h.update(wasm_bytes);
    *h.finalize().as_bytes()
}
const fn policy_tag(policy: WasmImportAllowlistPolicy) -> &'static str {
    match policy {
        WasmImportAllowlistPolicy::DenyAll => "pureNoImportPolicy",
        WasmImportAllowlistPolicy::EnvMemoryOnly => "envMemoryOnlyPolicy",
    }
}
fn validate_residual_set(
    mode: WasmT2ExecutionMode,
    declared: &[ResidualAssumption],
) -> Result<Vec<ResidualAssumption>, WasmT2AdmissionError> {
    let set: BTreeSet<_> = declared.iter().copied().collect();
    for b in ResidualAssumption::BASELINE {
        ensure!(
            set.contains(&b),
            werr(
                E_WASM_T2_MISSING_BASELINE_RESIDUAL,
                format!("missing `{}`", b.canonical_str())
            )
        );
    }
    let (req, code) = match mode {
        WasmT2ExecutionMode::HostWasmJit => (
            ResidualAssumption::WasmHostJit,
            E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
        ),
        WasmT2ExecutionMode::VerifiedWasmInterpCore => (
            ResidualAssumption::WasmVerifiedInterpreter,
            E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL,
        ),
    };
    ensure!(
        set.contains(&req),
        werr(code, format!("mode requires `{}`", req.canonical_str()))
    );
    let _disc_w =
        verify_wasm_t2_disclosures(wasm_t2_verus_tier(mode), wasm_t2_disclosure_mask(declared))
            .map_err(|e| werr(code, format!("Verus T2 disclosure gate: {e:?}")))?;
    Ok(set.into_iter().collect())
}
pub fn compute_wasm_t2_receipt_blake3(
    stmt: &ConsumerWasmT2Statement,
    live_replayed: bool,
) -> [u8; 32] {
    let mut h = hash_domain(WASM_T2_RECEIPT_DOMAIN);
    for s in [
        WASM_T2_RECEIPT_SCHEMA,
        WASM_T2_TIER_CANONICAL,
        WASM_T2_SEMANTICS_MODULE,
        WASM_T2_SOUNDNESS_THEOREM,
    ] {
        hash_cstr(&mut h, s);
    }
    for d in stmt.d.tuple() {
        h.update(d);
    }
    hash_len_cstr(&mut h, stmt.export_name());
    h.update(&[u8::from(live_replayed)]);
    hash_u64(&mut h, WASM_T2_NANODA_STACK_BYTES);
    *h.finalize().as_bytes()
}
pub fn wasm_t2_lms_signing_message(stmt: &ConsumerWasmT2Statement) -> Vec<u8> {
    let mut msg = Vec::with_capacity(280);
    msg.extend_from_slice(WASM_T2_LMS_SIGN_DOMAIN);
    for s in [WASM_T2_TIER_CANONICAL, WASM_T2_SEMANTICS_MODULE] {
        msg.extend_from_slice(s.as_bytes());
        msg.push(0);
    }
    for d in stmt.d.tuple() {
        msg.extend_from_slice(d);
    }
    msg
}
pub fn validate_wasm_export_name_ident(export_name: &str) -> Result<(), WasmT2AdmissionError> {
    ensure!(
        !export_name.is_empty(),
        werr(E_WASM_T2_EXPORT_NOT_FOUND, "empty export")
    );
    ensure!(
        export_name.len() <= 128 && is_ascii_alnum_us(export_name),
        werr(
            E_WASM_T2_INVALID_EXPORT_NAME,
            format!("invalid `{export_name}`")
        )
    );
    Ok(())
}
fn decode_and_guard_ops(
    expr: &[u8],
    ctx: &str,
) -> Result<(Vec<WasmCoreOp>, Vec<WasmCtrlTarget>, usize), WasmT2AdmissionError> {
    let cap = expr.len().saturating_add(16);
    let (mut ops, mut targets) = (
        vec![WasmCoreOp::Nop; cap],
        vec![
            WasmCtrlTarget {
                has_else: false,
                else_pc: 0,
                end_pc: 0
            };
            cap
        ],
    );
    let n =
        decode_wasm_body_ops(expr, &mut ops, &mut targets).map_err(|e| map_interp_err(e, ctx))?;
    check_guarded_i32_wrap_i64_ops(&ops, n).map_err(|e| map_interp_err(e, ctx))?;
    Ok((ops, targets, n))
}
pub fn validate_wasm_binary_for_t2(
    wasm_bytes: &[u8],
    import_policy: WasmImportAllowlistPolicy,
    export_name: &str,
) -> Result<WasmModuleSummary, WasmT2AdmissionError> {
    validate_wasm_export_name_ident(export_name)?;
    let _hdr_w = verify_wasm_t2_header(wasm_bytes)
        .map_err(|e| werr(E_WASM_T2_INVALID_MODULE, format!("WASM T2 header: {e:?}")))?;
    let summary = validate_wasm_module_core(wasm_bytes, import_policy)
        .map_err(|e| map_interp_err(e, "module"))?;
    for cidx in 0..summary.code_count as usize {
        let (cs, ce) = lookup_code_body_span_core(wasm_bytes, import_policy, cidx)
            .map_err(|e| map_interp_err(e, "code span"))?;
        let body = &wasm_bytes[cs..ce];
        let _ = decode_and_guard_ops(
            &body[skip_code_body_locals_prefix(body).map_err(|e| map_interp_err(e, "locals"))?..],
            "body",
        )?;
    }
    find_exported_func_core(wasm_bytes, import_policy, export_name.as_bytes())
        .map_err(|e| map_interp_err(e, "export"))?;
    Ok(summary)
}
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
    let ((residuals, module_summary), (wasm_raw_blake3, artifact_blake3)) = (
        (
            validate_residual_set(execution_mode, declared_residuals)?,
            validate_wasm_binary_for_t2(wasm_bytes, import_policy, export_name)?,
        ),
        (
            blake3_bytes(wasm_bytes),
            compute_wasm_t2_artifact_blake3(&ssa_blake3, wasm_bytes),
        ),
    );
    let mut h = hash_domain(WASM_T2_STATEMENT_DOMAIN);
    for s in [
        WASM_T2_TIER_CANONICAL,
        WASM_T2_SEMANTICS_MODULE,
        WASM_T2_SOUNDNESS_THEOREM,
        WASM_T2_BOUNDARY_CONST,
    ] {
        hash_cstr(&mut h, s);
    }
    hash_slices(
        &mut h,
        &[
            &spec_id,
            &contract_id,
            &abi_id,
            &ssa_blake3,
            &wasm_raw_blake3,
            &artifact_blake3,
        ],
    );
    hash_len_cstr(&mut h, export_name);
    hash_cstr(&mut h, policy_tag(import_policy));
    hash_cstr(&mut h, execution_mode.as_str());
    hash_u64(&mut h, residuals.len() as u64);
    for &r in &residuals {
        hash_len_cstr(&mut h, r.canonical_str());
    }
    let lean_statement_signature = format!(
        "theorem wasm_t2_{export_name}_certified : {WASM_T2_BOUNDARY_CONST}.tier = .T2_WASM_BYTECODE \
         /\\ {WASM_T2_BOUNDARY_CONST}.hostWasmJitOutsideLeanTcb = {} \
         /\\ {WASM_T2_VALIDATOR_FN} {WASM_T2_SEMANTICS_MODULE}.{} artifactBytes \"{export_name}\" coreExpr = true",
        execution_mode.host_wasm_jit_outside_lean_tcb(),
        policy_tag(import_policy)
    );
    Ok(ConsumerWasmT2Statement {
        d: WasmT2Digests {
            spec_id,
            contract_id,
            abi_id,
            ssa_blake3,
            wasm_raw_blake3,
            artifact_blake3,
            statement_blake3: *h.finalize().as_bytes(),
        },
        export_name: export_name.to_string(),
        import_policy,
        execution_mode,
        residual_assumptions: residuals,
        module_summary,
        lean_statement_signature,
    })
}
fn recheck_wasm_bytes(
    stmt: &ConsumerWasmT2Statement,
    wasm_bytes: &[u8],
) -> Result<([u8; 32], [u8; 32]), WasmT2AdmissionError> {
    let _ = validate_wasm_binary_for_t2(wasm_bytes, stmt.import_policy(), stmt.export_name())?;
    Ok((
        blake3_bytes(wasm_bytes),
        compute_wasm_t2_artifact_blake3(stmt.ssa_blake3(), wasm_bytes),
    ))
}
fn build_receipt(
    stmt: &ConsumerWasmT2Statement,
    live_replayed: bool,
    residual_assumptions: Vec<ResidualAssumption>,
    nanoda_stack_size_bytes: u64,
) -> AdmittedWasmT2Receipt {
    AdmittedWasmT2Receipt {
        d: stmt.d,
        receipt_blake3: compute_wasm_t2_receipt_blake3(stmt, live_replayed),
        export_name: stmt.export_name.clone(),
        import_policy: stmt.import_policy,
        execution_mode: stmt.execution_mode,
        residual_assumptions,
        live_replayed,
        nanoda_stack_size_bytes,
    }
}
pub fn admit_wasm_t2_receipt(
    stmt: &ConsumerWasmT2Statement,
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
    ensure!(
        schema == WASM_T2_RECEIPT_SCHEMA,
        werr(E_WASM_T2_BINDING_MISMATCH, format!("bad schema `{schema}`"))
    );
    ensure!(
        verification_tier == WASM_T2_TIER_CANONICAL,
        werr(
            E_WASM_T2_TIER_FORBIDDEN,
            format!("bad tier `{verification_tier}`")
        )
    );
    ensure!(
        semantics_module == WASM_T2_SEMANTICS_MODULE
            && soundness_theorem == WASM_T2_SOUNDNESS_THEOREM,
        werr(E_WASM_T2_SEMANTICS_MISMATCH, "semantics mismatch")
    );
    let (re_raw, re_art) = recheck_wasm_bytes(stmt, wasm_bytes)?;
    ensure!(
        [
            &spec_id,
            &contract_id,
            &abi_id,
            &ssa_blake3,
            &wasm_raw_blake3,
            &artifact_blake3,
            &statement_blake3
        ] == stmt.d.tuple()
            && wasm_raw_blake3 == re_raw
            && artifact_blake3 == re_art
            && export_name == stmt.export_name(),
        werr(E_WASM_T2_BINDING_MISMATCH, "receipt digest mismatch")
    );
    let residuals = validate_residual_set(stmt.execution_mode(), residual_assumptions)?;
    ensure!(
        residuals.as_slice() == stmt.residual_assumptions(),
        werr(E_WASM_T2_RESIDUAL_MISMATCH, "residual mismatch")
    );
    for &ax in axioms {
        ensure!(
            ax != "sorryAx" && WASM_T2_PERMITTED_AXIOMS.contains(&ax),
            werr(E_WASM_T2_FORBIDDEN_AXIOM, format!("bad axiom `{ax}`"))
        );
    }
    ensure!(
        nanoda_stack_size_bytes == WASM_T2_NANODA_STACK_BYTES
            && nanoda_passed
            && con_ron_passed
            && leanchecker_paranoid_passed,
        werr(E_WASM_T2_KERNEL_GATE_FAILED, "triple-kernel gate failed")
    );
    ensure!(
        receipt_blake3.is_none_or(|c| c == compute_wasm_t2_receipt_blake3(stmt, live_replayed)),
        werr(E_WASM_T2_RECEIPT_DIGEST_MISMATCH, "receipt_blake3 mismatch")
    );
    Ok(build_receipt(
        stmt,
        false,
        residuals,
        nanoda_stack_size_bytes,
    ))
}
pub fn admit_wasm_t2_with_token(
    stmt: &ConsumerWasmT2Statement,
    wasm_bytes: &[u8],
    token: &VerifiedWasmT2LiveReplayToken,
) -> Result<AdmittedWasmT2Receipt, WasmT2AdmissionError> {
    let (re_raw, re_art) = recheck_wasm_bytes(stmt, wasm_bytes)?;
    ensure!(
        ct_root_eq(&re_raw, stmt.wasm_raw_blake3())
            && ct_root_eq(&re_art, stmt.artifact_blake3())
            && ct_root_eq(token.statement_blake3(), stmt.statement_blake3())
            && ct_root_eq(token.artifact_blake3(), stmt.artifact_blake3())
            && ct_root_eq(token.wasm_raw_blake3(), stmt.wasm_raw_blake3()),
        werr(E_WASM_T2_BINDING_MISMATCH, "token mismatch")
    );
    let _admit_w = verify_wasm_t2_admission(
        wasm_bytes,
        wasm_t2_verus_tier(stmt.execution_mode()),
        wasm_t2_disclosure_mask(stmt.residual_assumptions()),
        re_raw != [0u8; 32],
        *stmt.spec_id() != [0u8; 32],
        !token.lms_pubkey_blake3().is_empty(),
        token.lms_pubkey_blake3() == encode_hex(&DEV_CI_LMS_PUBKEY_BLAKE3),
        true,
    )
    .map_err(|e| werr(E_WASM_T2_BINDING_MISMATCH, format!("WASM T2 admit: {e:?}")))?;
    Ok(build_receipt(
        stmt,
        true,
        stmt.residual_assumptions().to_vec(),
        WASM_T2_NANODA_STACK_BYTES,
    ))
}
pub fn execute_admitted_wasm_t2_verified(
    admitted: &AdmittedWasmT2Receipt,
    wasm_bytes: &[u8],
    args: &[WasmCoreVal],
    mem: &mut [u8],
    mem_pages: u32,
    fuel: u64,
) -> Result<WasmExecOutcome, WasmT2AdmissionError> {
    ensure!(
        admitted.admitted() && admitted.independent_kernel_verified(),
        werr(
            E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN,
            "unverified exec forbidden"
        )
    );
    ensure!(
        admitted.execution_mode() == WasmT2ExecutionMode::VerifiedWasmInterpCore,
        werr(
            E_WASM_T2_UNSUPPORTED_EXEC_MODE,
            "requires VerifiedWasmInterpCore"
        )
    );
    ensure!(
        blake3_bytes(wasm_bytes) == *admitted.wasm_raw_blake3(),
        werr(E_WASM_T2_BINDING_MISMATCH, "wasm_bytes mismatch")
    );
    ensure!(
        (mem_pages as u64).checked_mul(WASM_CORE_PAGE_SIZE) == Some(mem.len() as u64),
        werr(E_WASM_T2_EXECUTION_FAILED, "mem len mismatch")
    );
    let meta = find_exported_func_core(
        wasm_bytes,
        admitted.import_policy(),
        admitted.export_name().as_bytes(),
    )
    .map_err(|e| map_interp_err(e, "exec export"))?;
    let (body, mut locals) = (
        &wasm_bytes[meta.code_body_start..meta.code_body_end],
        vec![WasmCoreVal::I64(0); 2048],
    );
    let (num_locals, expr_off) = init_func_locals_from_body(&meta, body, args, &mut locals)
        .map_err(|e| werr(E_WASM_T2_EXECUTION_FAILED, format!("{e:?}")))?;
    let ((ops, targets, ops_len), mut val_stack, mut ctrl_stack) = (
        decode_and_guard_ops(&body[expr_off..], "exec")?,
        vec![WasmCoreVal::I64(0); 256],
        vec![
            WasmCtrlFrame {
                kind: WasmCtrlKind::Block,
                start_pc: 0,
                end_pc: 0,
                stack_height: 0,
                has_result: false,
                result_is_i64: false
            };
            128
        ],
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
        matches!(meta.result_type, WasmCoreValType::I64),
    )
    .map_err(|e| werr(E_WASM_T2_EXECUTION_FAILED, format!("{e:?}")))
}
