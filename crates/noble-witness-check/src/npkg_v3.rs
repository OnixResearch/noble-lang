#![forbid(unsafe_code)]
//! Standalone `.npkg` v3 Unconditional Embedded `NLD1` Replay & Default `spec_verified`
//! Release Admission Gate (`r[NPKGV3-LOADER-01]`, `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey as PccLmsPublicKey};
use noble_pcc_elf_core::npkg_header_core::NPKG_MAGIC_V3;
use noble_verify_core::lean_kernel_nostd::{checkpoint_base_env, BaseCheckpointRoots, BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits};
use noble_verify_core::npkg_core::{NpkgAuthVerdict, NpkgCoreIsaProfile, NpkgFatLayoutMode, NPKG_MAX_FILE_BYTES};
use noble_verify_core::npkg_v3_core::{
    enforce_default_spec_verified_mode, is_dev_ci_lms_pubkey_bytes, reject_legacy_v1_v2_container,
    verify_npkg_v3_and_admit, verify_npkg_v3_and_replay_nld1, verify_npkg_v3_structural_bytes,
    verify_npkg_v3_structural_only_unadmitted, NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3Error,
    NpkgV3ReplayPolicy, NpkgV3SpecVerifiedView, ReleaseAdmissionMode, ReleaseKeyCustodyProfile,
    DEV_CI_LMS_PUBKEY_BLAKE3, DEV_CI_LMS_PUBKEY_BLAKE3_HEX, E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1, E_NPKG_V3_REPLAY_FAILED, E_NPKG_V3_UNBOUND_STATEMENT,
    E_RELEASE_DEV_KEY_FORBIDDEN, E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
};
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature};
use noble_verify_core::OptionBNoStdExprAst;
use serde::Serialize;

use crate::bound::{CertifiedAccountingRule, CertifiedExecutionBound, CertifiedExecutionModel, CertifiedResourceUnit};
use crate::npkg::{
    mint_v3_replayed_witness, mint_v3_symbol_entry, uncovered_span_bytes, verify_npkg_bytes_with_policy_for_isa,
    verify_v3_pinned_spec_policy, NpkgAuthPolicy, NpkgReplayPolicy, NpkgVerifyPolicyRequest, V3ReplayedWitnessArgs,
    VerifiedNpkgWitness, NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC, NPKG_AUTH_MODE_LMS_PUBKEY, NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
};
use crate::{parse_strict_json, wc_getters, werr, WitnessCheckError};

pub const NPKG_V3_WITNESS_SCHEMA: &str = "noble-witness-check-npkg-v3/v1";
pub const NPKG_SPEC_VERIFIED_STATUS: &str = "spec_verified";
pub const NPKG_REPLAYED_STATEMENT_ONLY_STATUS: &str = "replayed_statement_bound_unadmitted";
pub const NPKG_REPLAYED_UNBOUND_STATUS: &str = "replayed_unbound_unadmitted";
pub const NPKG_V3_ADMISSION_POLICY_SCHEMA: &str = "noble-npkg-v3-admission-policy/v1";
pub const E_NPKG_V3_BASE_CLOSURE_MISMATCH: &str = "E_NPKG_V3_BASE_CLOSURE_MISMATCH";
pub const MAX_BASE_NDJSON_BYTES: u64 = 64 * 1024 * 1024;
const MAX_ADMISSION_POLICY_JSON_BYTES: u64 = 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgV3SymbolProof {
    symbol_name: String, isa_profile: String, target_root: String, spec_id: String,
    artifact_blake3: String, nld1_blake3: String, delta_checked_decls: usize, delta_checked_theorems: usize,
    axioms_used: Vec<String>, target_axioms_used: Vec<String>, meaning_closure_blake3: Option<String>, steps_used: u64,
}
impl VerifiedNpkgV3SymbolProof {
    wc_getters!(
        str symbol_name: &str; str isa_profile: &str; str target_root: &str; str spec_id: &str;
        str artifact_blake3: &str; str nld1_blake3: &str; copy delta_checked_decls: usize; copy delta_checked_theorems: usize;
        slice axioms_used: String; slice target_axioms_used: String; opt_str meaning_closure_blake3: &str; copy steps_used: u64;
    );
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgV3Witness {
    schema: &'static str, status: &'static str, statement_bound: bool, code_bound: bool,
    authenticated: bool, admitted: bool, verified: bool, spec_verified: bool,
    live_replayed: bool, independent_kernel_verified: bool, npkg_blake3: String,
    header_blake3: String, proof_table_blake3: String, spec_id: String, contract_id: String,
    abi_id: String, artifact_blake3: String, exec_text_blake3: String,
    exported_symbol_count: usize, replayed_symbol_count: usize, verified_symbol_count: usize,
    base_closure_blake3: String, symbol_proofs: Vec<VerifiedNpkgV3SymbolProof>,
}
impl VerifiedNpkgV3Witness {
    wc_getters!(
        copy schema: &'static str; copy status: &'static str; copy statement_bound: bool; copy code_bound: bool;
        copy authenticated: bool; copy admitted: bool; copy verified: bool; copy spec_verified: bool;
        copy live_replayed: bool; copy independent_kernel_verified: bool; str npkg_blake3: &str;
        str header_blake3: &str; str proof_table_blake3: &str; str spec_id: &str; str contract_id: &str;
        str abi_id: &str; str artifact_blake3: &str; str exec_text_blake3: &str;
        copy exported_symbol_count: usize; copy replayed_symbol_count: usize; copy verified_symbol_count: usize;
        str base_closure_blake3: &str; slice symbol_proofs: VerifiedNpkgV3SymbolProof;
    );
}

#[derive(Clone, Debug)]
pub struct NpkgReleaseCliOptions {
    pub release_mode: bool, pub strict_v3: bool, pub allow_unreplayed_auth_only: bool, pub require_con_ron: bool,
    pub con_ron_bin: Option<PathBuf>, pub timeout_ms: u64, pub base_ndjson_path: Option<String>,
    pub base_closure_blake3: Option<[u8; 32]>, pub admission_policy_json_path: Option<String>,
}

struct ParsedCliBoundSpec {
    unit: CertifiedResourceUnit, rule: CertifiedAccountingRule, model: CertifiedExecutionModel,
    steps_const: u64, theorem_ref: String, exec_fn: String, peak_stack_fn: String,
}
struct ParsedV3CliAdmissionPolicy {
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]>,
    bound: Option<ParsedCliBoundSpec>,
}

fn parse_expr_ast_json(val: &serde_json::Value, depth: usize) -> Result<OptionBNoStdExprAst, WitnessCheckError> {
    let pe = |m: &str| werr("E_POLICY_INVALID", m);
    if depth > 128 { return Err(pe("expected_statement AST depth exceeds 128")); }
    let (tag, body) = val.as_object().filter(|o| o.len() == 1).and_then(|o| o.iter().next()).ok_or_else(|| pe("AST node must be 1-key object"))?;
    let pair = |b: &serde_json::Value| -> Result<_, WitnessCheckError> {
        let a = b.as_array().filter(|x| x.len() == 2).ok_or_else(|| pe("expected 2-elem array"))?;
        Ok((parse_expr_ast_json(&a[0], depth.saturating_add(1))?, parse_expr_ast_json(&a[1], depth.saturating_add(1))?))
    };
    let req_s = |m: &str| body.as_str().ok_or_else(|| pe(m)).map(ToOwned::to_owned);
    let req_u = |m: &str| body.as_u64().ok_or_else(|| pe(m));
    match tag.as_str() {
        "const" => Ok(OptionBNoStdExprAst::Const(req_s("const must be string")?)),
        "nat" => Ok(OptionBNoStdExprAst::NatVal(req_s("nat must be string")?)),
        "str" => Ok(OptionBNoStdExprAst::StrVal(req_s("str must be string")?)),
        "bvar" => Ok(OptionBNoStdExprAst::BVar(req_u("bvar must be u64")?)),
        "sort" => Ok(OptionBNoStdExprAst::Sort(req_u("sort must be u64")?)),
        "app" => { let (f, a) = pair(body)?; Ok(OptionBNoStdExprAst::app(f, a)) }
        "lam" => { let (ty, b) = pair(body)?; Ok(OptionBNoStdExprAst::Lam { ty: Box::new(ty), body: Box::new(b) }) }
        "forall" => { let (ty, b) = pair(body)?; Ok(OptionBNoStdExprAst::ForallE { ty: Box::new(ty), body: Box::new(b) }) }
        other => Err(werr("E_POLICY_INVALID", format!("unsupported AST tag `{other}`"))),
    }
}

fn load_v3_cli_admission_policy(path: &str) -> Result<ParsedV3CliAdmissionPolicy, WitnessCheckError> {
    let raw = String::from_utf8(crate::read_bounded_bytes(Path::new(path), MAX_ADMISSION_POLICY_JSON_BYTES, "admission-policy-json", "E_POLICY_INVALID")?)
        .map_err(|e| werr("E_IO", format!("admission policy UTF-8 `{path}`: {e}")))?;
    let val = parse_strict_json(&raw, "E_POLICY_INVALID", "E_POLICY_INVALID", "admission-policy-json")?;
    let obj = val.as_object().ok_or_else(|| werr("E_POLICY_INVALID", "policy root must be object"))?;
    if obj.get("schema").and_then(serde_json::Value::as_str) != Some(NPKG_V3_ADMISSION_POLICY_SCHEMA) {
        return Err(werr("E_POLICY_INVALID", format!("policy schema must be `{NPKG_V3_ADMISSION_POLICY_SCHEMA}`")));
    }
    let syms = obj.get("symbols").and_then(serde_json::Value::as_array).ok_or_else(|| werr("E_POLICY_INVALID", "policy missing `symbols` array"))?;
    let (mut expected_statements, mut symbol_bindings, mut expected_symbol_spec_ids) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for entry in syms {
        let eo = entry.as_object().ok_or_else(|| werr("E_POLICY_INVALID", "symbol entry must be object"))?;
        let gs = |k: &str| eo.get(k).and_then(serde_json::Value::as_str);
        let key = (gs("isa").ok_or_else(|| werr("E_POLICY_INVALID", "missing isa"))?.to_owned(), gs("symbol").ok_or_else(|| werr("E_POLICY_INVALID", "missing symbol"))?.to_owned());
        if let Some(sv) = eo.get("expected_statement") { expected_statements.insert(key.clone(), parse_expr_ast_json(sv, 0)?); }
        if let Some(sid) = gs("spec_id") { expected_symbol_spec_ids.insert(key.clone(), noble_verify_core::decode_hex32_strict(sid).map_err(|_| werr("E_POLICY_INVALID", "invalid symbol spec_id hex"))?); }
        if let (Some(cdef), Some(lay), Some(pin_hex)) = (gs("code_def"), gs("code_layout"), gs("meaning_closure_blake3")) {
            let code_layout = match lay {
                "flat_u8" => noble_verify_core::ByteListLayout::FlatU8,
                "chunked_list_u8" => noble_verify_core::ByteListLayout::ChunkedListU8,
                _ => return Err(werr("E_POLICY_INVALID", format!("unknown code_layout `{lay}`"))),
            };
            let meaning_closure_blake3 = noble_verify_core::decode_hex32_strict(pin_hex).map_err(|_| werr("E_POLICY_INVALID", "invalid meaning_closure_blake3 hex"))?;
            symbol_bindings.insert(key, DeltaCodeBinding { code_def: cdef.to_owned(), code_layout, meaning_closure_blake3 });
        }
    }
    let bound = match obj.get("certified_bound") {
        None | Some(serde_json::Value::Null) => None,
        Some(bv) => {
            let bo = bv.as_object().ok_or_else(|| werr("E_POLICY_INVALID", "certified_bound must be object"))?;
            let model = match bo.get("execution_model").and_then(serde_json::Value::as_str) {
                Some("x86_64_store_world") => CertifiedExecutionModel::X86_64StoreWorld,
                Some("x86_64_regalloc_linked") => CertifiedExecutionModel::X86_64RegAllocLinked,
                Some("x86_64_native_admitted") => CertifiedExecutionModel::X86_64NativeAdmitted,
                _ => return Err(werr("E_POLICY_INVALID", "invalid certified_bound.execution_model")),
            };
            let req_s = |k: &str| bo.get(k).and_then(serde_json::Value::as_str).ok_or_else(|| werr("E_POLICY_INVALID", format!("missing certified_bound.{k}"))).map(ToOwned::to_owned);
            let steps_const = bo.get("steps_const").and_then(serde_json::Value::as_u64).ok_or_else(|| werr("E_POLICY_INVALID", "missing certified_bound.steps_const"))?;
            Some(ParsedCliBoundSpec { unit: CertifiedResourceUnit::InclusiveNativeInstructions, rule: CertifiedAccountingRule::InclusiveNativeInsnCount, model, steps_const, theorem_ref: req_s("theorem_ref")?, exec_fn: req_s("exec_fn")?, peak_stack_fn: req_s("peak_stack_fn")? })
        }
    };
    Ok(ParsedV3CliAdmissionPolicy { expected_statements, symbol_bindings, expected_symbol_spec_ids, bound })
}

pub fn map_v3_err(err: NpkgV3Error) -> WitnessCheckError { werr(err.code, err.message) }
pub fn is_npkg_v3_bytes(npkg_bytes: &[u8]) -> bool { npkg_bytes.len() >= 8 && npkg_bytes[0..8] == NPKG_MAGIC_V3 }
pub fn convert_pcc_pubkey_to_core(pk: &PccLmsPublicKey) -> Result<LmsPublicKey, WitnessCheckError> {
    LmsPublicKey::from_bytes(&pk.to_bytes()).map_err(|e| werr("E_WITNESS_INVALID_PUBKEY", format!("LMS pubkey conversion failed: {e}")))
}

pub fn check_pcc_lms_key_for_release(pubkey: &PccLmsPublicKey, custody: ReleaseKeyCustodyProfile) -> Result<(), WitnessCheckError> {
    match custody {
        ReleaseKeyCustodyProfile::ProductionRelease if is_dev_ci_lms_pubkey_bytes(&pubkey.to_bytes()) =>
            Err(werr(E_RELEASE_DEV_KEY_FORBIDDEN, format!("CI dev LMS public key (blake3={DEV_CI_LMS_PUBKEY_BLAKE3_HEX}) is forbidden in --release mode"))),
        ReleaseKeyCustodyProfile::ProductionRelease | ReleaseKeyCustodyProfile::DevTestOnly => Ok(()),
    }
}

/// Standalone `.npkg` v3 verification & unconditional `#![no_std]` `NoStdLeanKernel` CIC replay.
pub fn verify_npkg_v3_with_nostd_replay(
    npkg_bytes: &[u8], auth: &NpkgV3Auth<'_>, replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    let view: NpkgV3SpecVerifiedView<'_> = verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, replay_policy).map_err(map_v3_err)?;
    let s = view.structure();
    let symbol_proofs: Vec<VerifiedNpkgV3SymbolProof> = view.replayed_symbols().iter().map(|rec| {
        let rep = rec.kernel_report();
        VerifiedNpkgV3SymbolProof {
            symbol_name: rec.symbol_name().to_owned(), isa_profile: rec.isa_profile().as_str().to_owned(),
            target_root: rec.target_root().to_owned(), spec_id: encode_hex(rec.spec_id()),
            artifact_blake3: encode_hex(rec.artifact_blake3()), nld1_blake3: encode_hex(rec.nld1_blake3()),
            delta_checked_decls: rep.delta_checked_decls(), delta_checked_theorems: rep.delta_checked_theorems(),
            axioms_used: rep.axioms_used().to_vec(), target_axioms_used: rep.target_axioms_used().map(<[String]>::to_vec).unwrap_or_default(),
            meaning_closure_blake3: rep.meaning_closure_blake3().map(|d| encode_hex(&d)), steps_used: rep.steps_used(),
        }
    }).collect();
    let (statement_bound, code_bound, authenticated, admitted, spec_verified) =
        (view.statement_bound(), view.code_bound(), view.authenticated(), view.admitted(), view.spec_verified());
    let status = match (spec_verified, statement_bound) {
        (true, _) => NPKG_SPEC_VERIFIED_STATUS,
        (false, true) => NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
        (false, false) => NPKG_REPLAYED_UNBOUND_STATUS,
    };
    Ok(VerifiedNpkgV3Witness {
        schema: NPKG_V3_WITNESS_SCHEMA, status, statement_bound, code_bound, authenticated, admitted,
        verified: admitted, spec_verified, live_replayed: true, independent_kernel_verified: view.independent_kernel_verified(),
        npkg_blake3: blake3::hash(npkg_bytes).to_hex().to_string(), header_blake3: encode_hex(s.header_blake3()),
        proof_table_blake3: encode_hex(s.proof_table_blake3()), spec_id: encode_hex(s.spec_id()),
        contract_id: encode_hex(s.contract_id()), abi_id: encode_hex(s.abi_id()), artifact_blake3: encode_hex(s.artifact_blake3()),
        exec_text_blake3: encode_hex(s.exec_text_blake3()), exported_symbol_count: s.symbols().len(),
        replayed_symbol_count: symbol_proofs.len(), verified_symbol_count: if spec_verified { symbol_proofs.len() } else { 0 },
        base_closure_blake3: encode_hex(&replay_policy.base_checkpoint.closure_blake3()), symbol_proofs,
    })
}

fn verify_npkg_v3_with_lms_policy(
    npkg_bytes: &[u8], pubkey: &LmsPublicKey, signature: &LmsSignature, custody: ReleaseKeyCustodyProfile,
    base_checkpoint: &BaseEnvCheckpoint, expected_statements: Option<&BTreeMap<(String, String), OptionBNoStdExprAst>>,
    symbol_bindings: Option<&BTreeMap<(String, String), DeltaCodeBinding>>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_nostd_replay(npkg_bytes, &NpkgV3Auth::PinnedLmsSignatureV3 { pubkey, signature, custody },
        &NpkgV3ReplayPolicy { base_checkpoint, expected_symbol_spec_ids: None, expected_statements, symbol_bindings, limits: KernelCheckLimits::default_nostd() })
}

pub fn verify_npkg_v3_with_lms_bound(npkg_bytes: &[u8], pubkey: &LmsPublicKey, signature: &LmsSignature, custody: ReleaseKeyCustodyProfile, base_checkpoint: &BaseEnvCheckpoint, expected_statements: &BTreeMap<(String, String), OptionBNoStdExprAst>) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_lms_policy(npkg_bytes, pubkey, signature, custody, base_checkpoint, Some(expected_statements), None)
}
pub fn verify_npkg_v3_with_lms_code_bound(npkg_bytes: &[u8], pubkey: &LmsPublicKey, signature: &LmsSignature, custody: ReleaseKeyCustodyProfile, base_checkpoint: &BaseEnvCheckpoint, expected_statements: &BTreeMap<(String, String), OptionBNoStdExprAst>, symbol_bindings: &BTreeMap<(String, String), DeltaCodeBinding>) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_lms_policy(npkg_bytes, pubkey, signature, custody, base_checkpoint, Some(expected_statements), Some(symbol_bindings))
}
pub fn verify_npkg_v3_with_lms(npkg_bytes: &[u8], pubkey: &LmsPublicKey, signature: &LmsSignature, custody: ReleaseKeyCustodyProfile, base_checkpoint: &BaseEnvCheckpoint) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_lms_policy(npkg_bytes, pubkey, signature, custody, base_checkpoint, None, None)
}

fn load_base_checkpoint_with_raw(path: &str, expected_closure_blake3: Option<&[u8; 32]>) -> Result<(BaseEnvCheckpoint, Vec<u8>), WitnessCheckError> {
    let raw = crate::read_bounded_bytes(Path::new(path), MAX_BASE_NDJSON_BYTES, "base-ndjson", "E_IO")?;
    let cp = checkpoint_base_env(&raw, BaseCheckpointRoots::AllDeclsInDag, MAX_BASE_NDJSON_BYTES as usize, &KernelCheckLimits::default_nostd())
        .map_err(|e| werr(E_NPKG_V3_REPLAY_FAILED, format!("invalid base-ndjson checkpoint: {e}")))?;
    if let Some(exp) = expected_closure_blake3 {
        let act = cp.closure_blake3();
        if act != *exp { return Err(werr(E_NPKG_V3_BASE_CLOSURE_MISMATCH, format!("base-ndjson closure {} != pinned {}", encode_hex(&act), encode_hex(exp)))); }
    }
    Ok((cp, raw))
}

pub fn validate_safe_nld1_path_component(component: &str, label: &str) -> Result<(), WitnessCheckError> {
    if component.is_empty() || matches!(component, "." | "..") || component.contains("..") || component.contains('/') || component.contains('\\')
        || component.bytes().any(|b| !(b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')))
    { return Err(werr("E_WITNESS_INVALID_PATH_COMPONENT", format!("unsafe {label} `{component}` rejected"))); }
    Ok(())
}

fn extract_v3_lms_signature_from_approval(approval_slice: &[u8]) -> Result<LmsSignature, WitnessCheckError> {
    if approval_slice.is_empty() { return Err(werr("E_NPKG_APPROVAL_MISSING", ".npkg v3 approval section is empty")); }
    if let Ok(sig) = LmsSignature::from_bytes(approval_slice) { return Ok(sig); }
    let raw = core::str::from_utf8(approval_slice).map_err(|_| werr("E_NPKG_APPROVAL_INVALID", ".npkg v3 approval is invalid UTF-8"))?;
    let val = parse_strict_json(raw, "E_WITNESS_DUPLICATE_JSON_KEY", "E_NPKG_APPROVAL_INVALID", ".npkg v3 approval JSON")?;
    let sig_hex = val.get("signature_hex").or_else(|| val.get("lms_signature_hex")).and_then(serde_json::Value::as_str)
        .ok_or_else(|| werr("E_NPKG_APPROVAL_INVALID", ".npkg v3 approval JSON missing `signature_hex`"))?;
    LmsSignature::from_hex(sig_hex).map_err(|e| werr("E_NPKG_APPROVAL_INVALID", format!("invalid LMS signature hex: {e}")))
}

pub(crate) fn run_verify_npkg_cli_dispatch(req: &NpkgVerifyPolicyRequest<'_>, target_isa: Option<&str>, opts: &NpkgReleaseCliOptions) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    if opts.release_mode {
        match req.auth {
            NpkgAuthPolicy::LmsPubkey(pk) | NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: pk, pinned_specs: _ } => check_pcc_lms_key_for_release(pk, ReleaseKeyCustodyProfile::ProductionRelease)?,
            NpkgAuthPolicy::PinnedSpecZeroKey(_) => {}
        }
    }
    if opts.strict_v3 { reject_legacy_v1_v2_container(req.npkg_bytes).map_err(map_v3_err)?; }
    if !is_npkg_v3_bytes(req.npkg_bytes) {
        if opts.release_mode && !matches!(req.replay_policy, NpkgReplayPolicy::RequireLiveReplay(_)) {
            enforce_default_spec_verified_mode(if opts.allow_unreplayed_auth_only { ReleaseAdmissionMode::AllowUnreplayedAuthOnly } else { ReleaseAdmissionMode::RequireSpecVerifiedReplay }).map_err(map_v3_err)?;
        }
        return verify_npkg_bytes_with_policy_for_isa(req, target_isa);
    }
    let base_path = opts.base_ndjson_path.as_deref().ok_or_else(|| werr(E_NPKG_V3_REPLAY_FAILED, ".npkg v3 requires --base-ndjson for unconditional NLD1 replay"))?;
    let (base_checkpoint, raw_base_ndjson) = load_base_checkpoint_with_raw(base_path, opts.base_closure_blake3.as_ref())?;
    let s = verify_npkg_v3_structural_bytes(req.npkg_bytes).map_err(map_v3_err)?;
    let custody = if opts.release_mode { ReleaseKeyCustodyProfile::ProductionRelease } else { ReleaseKeyCustodyProfile::DevTestOnly };
    let (core_pk_and_sig, opt_pinned) = match req.auth {
        NpkgAuthPolicy::LmsPubkey(pk) => (Some((convert_pcc_pubkey_to_core(pk)?, extract_v3_lms_signature_from_approval(s.approval_slice())?)), None),
        NpkgAuthPolicy::PinnedSpecZeroKey(pinned) => (None, Some(pinned)),
        NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: pk, pinned_specs } => (Some((convert_pcc_pubkey_to_core(pk)?, extract_v3_lms_signature_from_approval(s.approval_slice())?)), Some(pinned_specs)),
    };
    if let Some(req_isa) = target_isa {
        if NpkgCoreIsaProfile::parse_strict(req_isa).is_none() { return Err(werr("E_NPKG_UNKNOWN_ISA", format!("unknown --target-isa `{req_isa}`"))); }
    } else if opt_pinned.is_some() && s.layout() == NpkgFatLayoutMode::FatMultiIsa {
        return Err(werr("E_NPKG_TARGET_ISA_REQUIRED", "fat multi-ISA .npkg v3 with --pinned-spec-manifest requires --target-isa"));
    }
    let (mut syms, mut sym_specs_bytes) = (Vec::with_capacity(s.symbols().len()), BTreeMap::new());
    for (sym, entry) in s.symbols().iter().zip(s.proof_entries().iter()) {
        if target_isa.is_some_and(|req_isa| sym.isa() != req_isa) { continue; }
        sym_specs_bytes.insert(sym.name().to_owned(), *entry.spec_id());
        syms.push(mint_v3_symbol_entry(sym.name().to_owned(), sym.exec_offset(), sym.size_bytes(), sym.stack_bound_bytes(), sym.isa().to_owned(), u64::from(sym.exec_offset()), encode_hex(entry.artifact_blake3())));
    }
    if syms.is_empty() { return Err(werr("E_NPKG_ISA_SLICE_NOT_FOUND", format!("no symbols matching --target-isa `{}`", target_isa.unwrap_or("<none>")))); }
    let verified_pinned_map = match opt_pinned {
        Some(pinned) => verify_v3_pinned_spec_policy(pinned, s.abi_id(), s.contract_id(), !s.witness_slice().is_empty(), &encode_hex(s.proof_table_blake3()), &syms, &sym_specs_bytes)?,
        None => None,
    };
    let v3_auth = match core_pk_and_sig.as_ref() {
        Some((pubkey, signature)) => NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey, signature, custody },
        None => NpkgV3Auth::ProofReplayWithOptionalPins { expected_spec_id: None, expected_exec_text_blake3: opt_pinned.map(|_| *s.exec_text_blake3()), expected_artifact_blake3: opt_pinned.map(|_| *s.artifact_blake3()) },
    };
    let (view, execution_model, exec_fn, peak_stack_fn, proven_execution_bound) = if let Some(ref pol_path) = opts.admission_policy_json_path {
        let p = load_v3_cli_admission_policy(pol_path)?;
        let adm = verify_npkg_v3_and_admit(req.npkg_bytes, &v3_auth, &NpkgV3AdmissionPolicy {
            base_checkpoint: &base_checkpoint, expected_symbol_spec_ids: (!p.expected_symbol_spec_ids.is_empty()).then_some(&p.expected_symbol_spec_ids),
            expected_statements: &p.expected_statements, symbol_bindings: &p.symbol_bindings, limits: KernelCheckLimits::default_nostd(),
        }).map_err(map_v3_err)?;
        let (em, ef, pf, cb) = match p.bound {
            Some(b) => { let c = CertifiedExecutionBound::from_admitted_npkg_v3(&adm, b.unit, b.rule, b.model, b.steps_const, &b.theorem_ref)?; (Some(b.model.as_str().to_owned()), Some(b.exec_fn), Some(b.peak_stack_fn), Some(c)) }
            None => (None, None, None, None),
        };
        (adm.view().clone(), em, ef, pf, cb)
    } else {
        (verify_npkg_v3_structural_only_unadmitted(req.npkg_bytes, &v3_auth, &base_checkpoint, KernelCheckLimits::default_nostd()).map_err(map_v3_err)?, None, None, None, None)
    };
    let independent_kernel_verified = if opts.require_con_ron {
        for (sym, entry) in s.symbols().iter().zip(s.proof_entries().iter()) {
            let label = format!("{}@{}", sym.name(), sym.isa());
            let (full_ndjson, exp_decls) = crate::con_ron_backstop::reconstruct_ndjson_from_base_and_nld1(&raw_base_ndjson, entry.nld1_slice())?;
            crate::con_ron_backstop::replay_ndjson_with_pinned_con_ron(&full_ndjson, exp_decls, opts.con_ron_bin.as_deref(), opts.timeout_ms, &label)?;
        }
        true
    } else { view.independent_kernel_verified() };
    let auth_mode = match (view.auth_verdict(), opt_pinned.is_some()) {
        (NpkgAuthVerdict::LmsVerified(_) | NpkgAuthVerdict::HssVerified(_), false) => NPKG_AUTH_MODE_LMS_PUBKEY,
        (NpkgAuthVerdict::LmsVerified(_) | NpkgAuthVerdict::HssVerified(_), true) => NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC,
        (NpkgAuthVerdict::Unauthenticated | NpkgAuthVerdict::KeylessBlake3Pin, true) => NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
        (NpkgAuthVerdict::Unauthenticated | NpkgAuthVerdict::KeylessBlake3Pin, false) => return Err(werr("E_NPKG_AUTH_REQUIRED", ".npkg v3 CLI verification requires verified LMS/HSS signature or PinnedSpecPolicy")),
    };
    Ok(mint_v3_replayed_witness(V3ReplayedWitnessArgs {
        auth_mode, statement_bound: view.statement_bound(), code_bound: view.code_bound(), independent_kernel_verified,
        npkg_blake3: blake3::hash(req.npkg_bytes).to_hex().to_string(), header_blake3: encode_hex(s.header_blake3()),
        spec_id: encode_hex(s.spec_id()), contract_id: encode_hex(s.contract_id()), abi_id: encode_hex(s.abi_id()),
        artifact_blake3: encode_hex(s.artifact_blake3()), exec_text_blake3: encode_hex(s.exec_text_blake3()),
        exec_text_off: s.exec_text_off(), exec_text_len: s.exec_text_len(), symbols: syms,
        uncovered_text_bytes: uncovered_span_bytes(s.exec_text_len(), s.symbols().iter().map(|sym| (sym.exec_offset(), sym.size_bytes()))),
        pinned_spec_ids: verified_pinned_map, target_isa: target_isa.map(ToOwned::to_owned),
        execution_model, exec_fn, peak_stack_fn, proven_execution_bound,
    }))
}

pub const RELEASE_DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = DEV_CI_LMS_PUBKEY_BLAKE3;
pub const RELEASE_DEV_CI_LMS_PUBKEY_BLAKE3_HEX: &str = DEV_CI_LMS_PUBKEY_BLAKE3_HEX;
pub const RELEASE_LEGACY_UNREPLAYED_RETIRED_CODE: &str = E_NPKG_LEGACY_UNREPLAYED_RETIRED;
pub const RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT_CODE: &str = E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT;
pub const RELEASE_DEV_KEY_FORBIDDEN_CODE: &str = E_RELEASE_DEV_KEY_FORBIDDEN;
pub const RELEASE_MISSING_NLD1_CODE: &str = E_NPKG_V3_MISSING_EMBEDDED_NLD1;
pub const RELEASE_UNBOUND_STATEMENT_CODE: &str = E_NPKG_V3_UNBOUND_STATEMENT;
pub const RELEASE_MAX_NPKG_BYTES: u64 = NPKG_MAX_FILE_BYTES;
pub type ReleaseIsaProfile = NpkgCoreIsaProfile;
