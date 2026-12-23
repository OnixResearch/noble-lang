#![forbid(unsafe_code)]
//! Standalone `.npkg` v3 Unconditional Embedded `NLD1` Replay & Default `spec_verified`
//! Release Admission Gate (`r[NPKGV3-LOADER-01]`, `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`).
//!
//! Enforces:
//! 1. Unconditional `#![no_std]` `NoStdLeanKernel` CIC replay of every embedded `NLD1` proof
//!    delta in `.npkg` v3 containers. A validly signed forgery whose proof fails replay fails
//!    closed; a forgery that keeps a valid proof but swaps the code is caught only by the
//!    `*_code_bound` entry points, which require theorems about the exact bytes (audit C1/C2).
//!    Statement-only replay reports `replayed_statement_bound_unadmitted`.
//! 2. Default `spec_verified` admission in `--release` mode (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`),
//!    gating unreplayed authentication behind explicit `--allow-unreplayed-auth-only` (`admitted: false`).
//! 3. Production dev-key firewall rejecting `DEV_CI_LMS_PUBKEY_BLAKE3` (`E_RELEASE_DEV_KEY_FORBIDDEN`).
//! 4. Production retirement of legacy unreplayed v1/v2 containers (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`).

use std::collections::BTreeMap;
use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};

use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey as PccLmsPublicKey};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, BaseEnvCheckpoint, DeltaCodeBinding,
    DeltaVerifyPolicy, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    NpkgAuthVerdict, NpkgCoreIsaProfile, NpkgFatLayoutMode, NPKG_MAX_FILE_BYTES,
};
use noble_verify_core::npkg_v3_core::{
    enforce_default_spec_verified_mode, is_dev_ci_lms_pubkey_bytes, reject_legacy_v1_v2_container,
    verify_npkg_v3_and_admit, verify_npkg_v3_and_replay_nld1, verify_npkg_v3_structural_bytes,
    NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3Error, NpkgV3ReplayPolicy, NpkgV3SpecVerifiedView,
    ReleaseAdmissionMode, ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3,
    DEV_CI_LMS_PUBKEY_BLAKE3_HEX, E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1, E_NPKG_V3_REPLAY_FAILED, E_NPKG_V3_UNBOUND_STATEMENT,
    E_RELEASE_DEV_KEY_FORBIDDEN, E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
};
use noble_verify_core::ports::NoStdLeanKernel;
use noble_verify_core::pqc_lms::{HssPublicKey, HssSignature, LmsPublicKey, LmsSignature};
use noble_verify_core::{OptionBNoStdExprAst, MAX_DELTA_WIRE_BYTES};
use noble_pcc_elf_core::npkg_header_core::NPKG_MAGIC_V3;
use serde::Serialize;

use crate::npkg::{
    mint_v3_replayed_witness, verify_npkg_bytes_with_policy_for_isa, verify_v3_pinned_spec_policy,
    NpkgAuthPolicy, NpkgReplayPolicy, NpkgVerifyPolicyRequest, V3ReplayedWitnessArgs,
    VerifiedNpkgSymbol, VerifiedNpkgWitness, NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC,
    NPKG_AUTH_MODE_LMS_PUBKEY, NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
};
use crate::{parse_strict_json, werr, WitnessCheckError};

pub const NPKG_V3_WITNESS_SCHEMA: &str = "noble-witness-check-npkg-v3/v1";
/// Every theorem matched the consumer statement AND is bound to its symbol's exact bytes and the
/// consumer's pinned meaning closure.
pub const NPKG_SPEC_VERIFIED_STATUS: &str = "spec_verified";
/// Statements matched, but nothing ties them to the symbols' bytes or to the expected
/// definitions of the constants they mention (audit C1/C2): never admitted.
pub const NPKG_REPLAYED_STATEMENT_ONLY_STATUS: &str = "replayed_statement_bound_unadmitted";
/// Kernel replay only, with no consumer statements: never admitted.
pub const NPKG_REPLAYED_UNBOUND_STATUS: &str = "replayed_unbound_unadmitted";
pub const MAX_BASE_NDJSON_BYTES: u64 = 64 * 1024 * 1024;

/// Sealed per-symbol `spec_verified` replay summary inside [`VerifiedNpkgV3Witness`]
/// (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgV3SymbolProof {
    symbol_name: String,
    isa_profile: String,
    target_root: String,
    spec_id: String,
    artifact_blake3: String,
    nld1_blake3: String,
    delta_checked_decls: usize,
    delta_checked_theorems: usize,
    /// Environment-wide permitted axioms (base and delta), not this theorem's dependencies.
    axioms_used: Vec<String>,
    /// Permitted axioms this symbol's theorem actually depends on.
    target_axioms_used: Vec<String>,
    /// Verified meaning-closure pin when the symbol was code-bound.
    meaning_closure_blake3: Option<String>,
    steps_used: u64,
}

impl VerifiedNpkgV3SymbolProof {
    pub fn symbol_name(&self) -> &str { &self.symbol_name }
    pub fn isa_profile(&self) -> &str { &self.isa_profile }
    pub fn target_root(&self) -> &str { &self.target_root }
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn nld1_blake3(&self) -> &str { &self.nld1_blake3 }
    pub const fn delta_checked_decls(&self) -> usize { self.delta_checked_decls }
    pub const fn delta_checked_theorems(&self) -> usize { self.delta_checked_theorems }
    pub fn axioms_used(&self) -> &[String] { &self.axioms_used }
    pub fn target_axioms_used(&self) -> &[String] { &self.target_axioms_used }
    pub fn meaning_closure_blake3(&self) -> Option<&str> { self.meaning_closure_blake3.as_deref() }
    pub const fn steps_used(&self) -> u64 { self.steps_used }
}

/// Sealed `.npkg` v3 `spec_verified` admission verdict minted SOLELY by
/// [`verify_npkg_v3_with_nostd_replay`] (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgV3Witness {
    schema: &'static str,
    status: &'static str,
    statement_bound: bool,
    code_bound: bool,
    authenticated: bool,
    admitted: bool,
    verified: bool,
    spec_verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    npkg_blake3: String,
    header_blake3: String,
    proof_table_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    exported_symbol_count: usize,
    replayed_symbol_count: usize,
    verified_symbol_count: usize,
    base_closure_blake3: String,
    symbol_proofs: Vec<VerifiedNpkgV3SymbolProof>,
}

impl VerifiedNpkgV3Witness {
    pub const fn schema(&self) -> &'static str { self.schema }
    pub const fn status(&self) -> &'static str { self.status }
    pub const fn statement_bound(&self) -> bool { self.statement_bound }
    pub const fn code_bound(&self) -> bool { self.code_bound }
    pub const fn authenticated(&self) -> bool { self.authenticated }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn verified(&self) -> bool { self.verified }
    pub const fn spec_verified(&self) -> bool { self.spec_verified }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub fn npkg_blake3(&self) -> &str { &self.npkg_blake3 }
    pub fn header_blake3(&self) -> &str { &self.header_blake3 }
    pub fn proof_table_blake3(&self) -> &str { &self.proof_table_blake3 }
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn contract_id(&self) -> &str { &self.contract_id }
    pub fn abi_id(&self) -> &str { &self.abi_id }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn exec_text_blake3(&self) -> &str { &self.exec_text_blake3 }
    pub const fn exported_symbol_count(&self) -> usize { self.exported_symbol_count }
    pub const fn replayed_symbol_count(&self) -> usize { self.replayed_symbol_count }
    pub const fn verified_symbol_count(&self) -> usize { self.verified_symbol_count }
    pub fn base_closure_blake3(&self) -> &str { &self.base_closure_blake3 }
    pub fn symbol_proofs(&self) -> &[VerifiedNpkgV3SymbolProof] { &self.symbol_proofs }
}

/// Closed release verification options parsed from CLI flags.
#[derive(Clone, Debug)]
pub struct NpkgReleaseCliOptions {
    pub release_mode: bool,
    pub strict_v3: bool,
    pub allow_unreplayed_auth_only: bool,
    /// When `true`, also replay every embedded/sidecar `NLD1` proof delta through pinned
    /// Aeneas-verified `con-ron --verified --jobs=1` (fail-closed if missing or rejected).
    pub require_con_ron: bool,
    pub con_ron_bin: Option<PathBuf>,
    pub timeout_ms: u64,
    pub base_ndjson_path: Option<String>,
    /// Consumer pin for the base checkpoint's closure digest (audit N3). A base shipped next to
    /// the code only guards against corruption; this pin must come from a trusted source.
    pub base_closure_blake3: Option<[u8; 32]>,
    pub nld1_dir_path: Option<String>,
    /// Optional consumer-owned `.npkg` v3 admission policy JSON (`noble-npkg-v3-admission-policy/v1`)
    /// supplying `expected_statements`, `symbol_bindings`, and `expected_symbol_spec_ids` for live
    /// code-bound `verify_npkg_v3_and_admit` admission (audit P1-4).
    pub admission_policy_json_path: Option<String>,
}

pub const NPKG_V3_ADMISSION_POLICY_SCHEMA: &str = "noble-npkg-v3-admission-policy/v1";
const MAX_ADMISSION_POLICY_JSON_BYTES: u64 = 1024 * 1024;

struct ParsedCliBoundSpec {
    unit: crate::bound::CertifiedResourceUnit,
    rule: crate::bound::CertifiedAccountingRule,
    model: crate::bound::CertifiedExecutionModel,
    steps_const: u64,
    theorem_ref: String,
    exec_fn: String,
    peak_stack_fn: String,
}

struct ParsedV3CliAdmissionPolicy {
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]>,
    bound: Option<ParsedCliBoundSpec>,
}

fn parse_expr_ast_json(val: &serde_json::Value, depth: usize) -> Result<OptionBNoStdExprAst, WitnessCheckError> {
    if depth > 128 { return Err(werr("E_POLICY_INVALID", "expected_statement AST depth exceeds 128")); }
    let obj = val.as_object().filter(|o| o.len() == 1).ok_or_else(|| werr("E_POLICY_INVALID", "AST node must be 1-key object"))?;
    let (tag, body) = obj.iter().next().ok_or_else(|| werr("E_POLICY_INVALID", "empty AST"))?;
    let next = depth.saturating_add(1);
    let pair = |b: &serde_json::Value| -> Result<(OptionBNoStdExprAst, OptionBNoStdExprAst), WitnessCheckError> {
        let a = b.as_array().filter(|x| x.len() == 2).ok_or_else(|| werr("E_POLICY_INVALID", "expected 2-elem array"))?;
        Ok((parse_expr_ast_json(&a[0], next)?, parse_expr_ast_json(&a[1], next)?))
    };
    match tag.as_str() {
        "const" => Ok(OptionBNoStdExprAst::Const(body.as_str().ok_or_else(|| werr("E_POLICY_INVALID", "const must be string"))?.to_owned())),
        "nat" => Ok(OptionBNoStdExprAst::NatVal(body.as_str().ok_or_else(|| werr("E_POLICY_INVALID", "nat must be string"))?.to_owned())),
        "str" => Ok(OptionBNoStdExprAst::StrVal(body.as_str().ok_or_else(|| werr("E_POLICY_INVALID", "str must be string"))?.to_owned())),
        "bvar" => Ok(OptionBNoStdExprAst::BVar(body.as_u64().ok_or_else(|| werr("E_POLICY_INVALID", "bvar must be u64"))?)),
        "sort" => Ok(OptionBNoStdExprAst::Sort(body.as_u64().ok_or_else(|| werr("E_POLICY_INVALID", "sort must be u64"))?)),
        "app" => { let (f, a) = pair(body)?; Ok(OptionBNoStdExprAst::app(f, a)) }
        "lam" => { let (ty, b) = pair(body)?; Ok(OptionBNoStdExprAst::Lam { ty: Box::new(ty), body: Box::new(b) }) }
        "forall" => { let (ty, b) = pair(body)?; Ok(OptionBNoStdExprAst::ForallE { ty: Box::new(ty), body: Box::new(b) }) }
        other => Err(werr("E_POLICY_INVALID", format!("unsupported AST tag `{other}`"))),
    }
}

fn load_v3_cli_admission_policy(path: &str) -> Result<ParsedV3CliAdmissionPolicy, WitnessCheckError> {
    let f = fs::File::open(path).map_err(|e| werr("E_IO", format!("open admission policy `{path}`: {e}")))?;
    let mut raw = String::new();
    f.take(MAX_ADMISSION_POLICY_JSON_BYTES.saturating_add(1)).read_to_string(&mut raw)
        .map_err(|e| werr("E_IO", format!("read admission policy `{path}`: {e}")))?;
    if (raw.len() as u64) > MAX_ADMISSION_POLICY_JSON_BYTES { return Err(werr("E_POLICY_INVALID", "admission policy JSON exceeds 1 MiB cap")); }
    let val = parse_strict_json(&raw, "E_POLICY_INVALID", "E_POLICY_INVALID", "admission-policy-json")?;
    let obj = val.as_object().ok_or_else(|| werr("E_POLICY_INVALID", "policy root must be object"))?;
    if obj.get("schema").and_then(serde_json::Value::as_str) != Some(NPKG_V3_ADMISSION_POLICY_SCHEMA) {
        return Err(werr("E_POLICY_INVALID", format!("policy schema must be `{NPKG_V3_ADMISSION_POLICY_SCHEMA}`")));
    }
    let syms = obj.get("symbols").and_then(serde_json::Value::as_array).ok_or_else(|| werr("E_POLICY_INVALID", "policy missing `symbols` array"))?;
    let (mut expected_statements, mut symbol_bindings, mut expected_symbol_spec_ids) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for entry in syms {
        let eo = entry.as_object().ok_or_else(|| werr("E_POLICY_INVALID", "symbol entry must be object"))?;
        let key = (
            eo.get("isa").and_then(serde_json::Value::as_str).ok_or_else(|| werr("E_POLICY_INVALID", "missing isa"))?.to_owned(),
            eo.get("symbol").and_then(serde_json::Value::as_str).ok_or_else(|| werr("E_POLICY_INVALID", "missing symbol"))?.to_owned(),
        );
        if let Some(stmt_v) = eo.get("expected_statement") { expected_statements.insert(key.clone(), parse_expr_ast_json(stmt_v, 0)?); }
        if let Some(sid_hex) = eo.get("spec_id").and_then(serde_json::Value::as_str) {
            expected_symbol_spec_ids.insert(key.clone(), noble_verify_core::decode_hex32_strict(sid_hex).map_err(|_| werr("E_POLICY_INVALID", "invalid symbol spec_id hex"))?);
        }
        if let (Some(cdef), Some(lay), Some(pin_hex)) = (
            eo.get("code_def").and_then(serde_json::Value::as_str),
            eo.get("code_layout").and_then(serde_json::Value::as_str),
            eo.get("meaning_closure_blake3").and_then(serde_json::Value::as_str),
        ) {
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
                Some("x86_64_store_world") => crate::bound::CertifiedExecutionModel::X86_64StoreWorld,
                Some("x86_64_regalloc_linked") => crate::bound::CertifiedExecutionModel::X86_64RegAllocLinked,
                Some("x86_64_native_admitted") => crate::bound::CertifiedExecutionModel::X86_64NativeAdmitted,
                _ => return Err(werr("E_POLICY_INVALID", "invalid certified_bound.execution_model")),
            };
            let req_s = |k: &str| bo.get(k).and_then(serde_json::Value::as_str).ok_or_else(|| werr("E_POLICY_INVALID", format!("missing certified_bound.{k}"))).map(ToOwned::to_owned);
            let steps_const = bo.get("steps_const").and_then(serde_json::Value::as_u64).ok_or_else(|| werr("E_POLICY_INVALID", "missing certified_bound.steps_const"))?;
            Some(ParsedCliBoundSpec {
                unit: crate::bound::CertifiedResourceUnit::InclusiveNativeInstructions,
                rule: crate::bound::CertifiedAccountingRule::InclusiveNativeInsnCount,
                model, steps_const, theorem_ref: req_s("theorem_ref")?, exec_fn: req_s("exec_fn")?, peak_stack_fn: req_s("peak_stack_fn")?,
            })
        }
    };
    Ok(ParsedV3CliAdmissionPolicy { expected_statements, symbol_bindings, expected_symbol_spec_ids, bound })
}

/// The `--base-ndjson` checkpoint's closure digest differs from `--base-closure-blake3`.
pub const E_NPKG_V3_BASE_CLOSURE_MISMATCH: &str = "E_NPKG_V3_BASE_CLOSURE_MISMATCH";

pub fn map_v3_err(err: NpkgV3Error) -> WitnessCheckError {
    werr(err.code, err.message)
}

/// Returns `true` when `npkg_bytes` begins with `.npkg` v3 magic (`NPKG\x03\x00\x00\x00`).
pub fn is_npkg_v3_bytes(npkg_bytes: &[u8]) -> bool {
    npkg_bytes.len() >= 8 && npkg_bytes[0..8] == NPKG_MAGIC_V3
}

/// Rejects the compiled-in CI dev LMS public key (`DEV_CI_LMS_PUBKEY_BLAKE3`) in release profiles.
pub fn check_pcc_lms_key_for_release(
    pubkey: &PccLmsPublicKey,
    custody: ReleaseKeyCustodyProfile,
) -> Result<(), WitnessCheckError> {
    match custody {
        ReleaseKeyCustodyProfile::ProductionRelease => {
            if is_dev_ci_lms_pubkey_bytes(&pubkey.to_bytes()) {
                return Err(werr(
                    E_RELEASE_DEV_KEY_FORBIDDEN,
                    format!(
                        "CI dev LMS public key (blake3={DEV_CI_LMS_PUBKEY_BLAKE3_HEX}) is forbidden in --release mode; supply an air-gapped SP 800-208 H10xH10 root key or keyless noble-pinned-spec-manifest/v2 pins"
                    ),
                ));
            }
            Ok(())
        }
        ReleaseKeyCustodyProfile::DevTestOnly => Ok(()),
    }
}

/// Standalone `.npkg` v3 verification & unconditional `#![no_std]` `NoStdLeanKernel` CIC replay.
pub fn verify_npkg_v3_with_nostd_replay(
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    let view: NpkgV3SpecVerifiedView<'_> =
        verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, replay_policy).map_err(map_v3_err)?;

    let s = view.structure();
    let npkg_blake3 = blake3::hash(npkg_bytes).to_hex().to_string();
    let mut symbol_proofs = Vec::with_capacity(view.replayed_symbols().len());
    for rec in view.replayed_symbols() {
        let rep = rec.kernel_report();
        symbol_proofs.push(VerifiedNpkgV3SymbolProof {
            symbol_name: rec.symbol_name().to_owned(),
            isa_profile: rec.isa_profile().as_str().to_owned(),
            target_root: rec.target_root().to_owned(),
            spec_id: encode_hex(rec.spec_id()),
            artifact_blake3: encode_hex(rec.artifact_blake3()),
            nld1_blake3: encode_hex(rec.nld1_blake3()),
            delta_checked_decls: rep.delta_checked_decls(),
            delta_checked_theorems: rep.delta_checked_theorems(),
            axioms_used: rep.axioms_used().to_vec(),
            target_axioms_used: rep.target_axioms_used().map(<[String]>::to_vec).unwrap_or_default(),
            meaning_closure_blake3: rep.meaning_closure_blake3().map(|d| encode_hex(&d)),
            steps_used: rep.steps_used(),
        });
    }

    let statement_bound = view.statement_bound();
    let code_bound = view.code_bound();
    let authenticated = view.authenticated();
    let admitted = view.admitted();
    let spec_verified = view.spec_verified();
    let status = match (spec_verified, statement_bound) {
        (true, _) => NPKG_SPEC_VERIFIED_STATUS,
        (false, true) => NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
        (false, false) => NPKG_REPLAYED_UNBOUND_STATUS,
    };

    Ok(VerifiedNpkgV3Witness {
        schema: NPKG_V3_WITNESS_SCHEMA,
        status,
        statement_bound,
        code_bound,
        authenticated,
        admitted,
        verified: admitted,
        spec_verified,
        live_replayed: true,
        independent_kernel_verified: view.independent_kernel_verified(),
        npkg_blake3,
        header_blake3: encode_hex(s.header_blake3()),
        proof_table_blake3: encode_hex(s.proof_table_blake3()),
        spec_id: encode_hex(s.spec_id()),
        contract_id: encode_hex(s.contract_id()),
        abi_id: encode_hex(s.abi_id()),
        artifact_blake3: encode_hex(s.artifact_blake3()),
        exec_text_blake3: encode_hex(s.exec_text_blake3()),
        exported_symbol_count: s.symbols().len(),
        replayed_symbol_count: symbol_proofs.len(),
        verified_symbol_count: if spec_verified { symbol_proofs.len() } else { 0 },
        base_closure_blake3: encode_hex(&replay_policy.base_checkpoint.closure_blake3()),
        symbol_proofs,
    })
}

/// Converts a `noble_pcc::pqc_lms::LmsPublicKey` into a `noble_verify_core::pqc_lms::LmsPublicKey`.
pub fn convert_pcc_pubkey_to_core(pk: &PccLmsPublicKey) -> Result<LmsPublicKey, WitnessCheckError> {
    LmsPublicKey::from_bytes(&pk.to_bytes())
        .map_err(|e| werr("E_WITNESS_INVALID_PUBKEY", format!("LMS pubkey conversion failed: {e}")))
}

/// Verifies a `.npkg` v3 container with a 1-level LMS key + statement-bound `NoStdLeanKernel`
/// replay. Statement binding alone never admits (status
/// [`NPKG_REPLAYED_STATEMENT_ONLY_STATUS`]); use [`verify_npkg_v3_with_lms_code_bound`] to admit.
pub fn verify_npkg_v3_with_lms_bound(
    npkg_bytes: &[u8],
    pubkey: &LmsPublicKey,
    signature: &LmsSignature,
    custody: ReleaseKeyCustodyProfile,
    base_checkpoint: &BaseEnvCheckpoint,
    expected_statements: &BTreeMap<(String, String), OptionBNoStdExprAst>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_nostd_replay(
        npkg_bytes,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        &NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: Some(expected_statements),
            symbol_bindings: None,
            limits: KernelCheckLimits::default_nostd(),
        },
    )
}

/// Verifies a `.npkg` v3 container with a 1-level LMS key, consumer statements AND consumer code
/// bindings: the only LMS entry point whose witness can be `spec_verified` and `admitted`.
pub fn verify_npkg_v3_with_lms_code_bound(
    npkg_bytes: &[u8],
    pubkey: &LmsPublicKey,
    signature: &LmsSignature,
    custody: ReleaseKeyCustodyProfile,
    base_checkpoint: &BaseEnvCheckpoint,
    expected_statements: &BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: &BTreeMap<(String, String), DeltaCodeBinding>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_nostd_replay(
        npkg_bytes,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        &NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: Some(expected_statements),
            symbol_bindings: Some(symbol_bindings),
            limits: KernelCheckLimits::default_nostd(),
        },
    )
}

/// Verifies a `.npkg` v3 container with a 2-level HSS key, consumer statements AND consumer code
/// bindings: the only HSS entry point whose witness can be `spec_verified` and `admitted`.
pub fn verify_npkg_v3_with_hss_code_bound(
    npkg_bytes: &[u8],
    pubkey: &HssPublicKey,
    signature: &HssSignature,
    custody: ReleaseKeyCustodyProfile,
    base_checkpoint: &BaseEnvCheckpoint,
    expected_statements: &BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: &BTreeMap<(String, String), DeltaCodeBinding>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_nostd_replay(
        npkg_bytes,
        &NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        &NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: Some(expected_statements),
            symbol_bindings: Some(symbol_bindings),
            limits: KernelCheckLimits::default_nostd(),
        },
    )
}

/// Verifies a `.npkg` v3 container with a 1-level LMS key + unconditional `NoStdLeanKernel` replay.
pub fn verify_npkg_v3_with_lms(
    npkg_bytes: &[u8],
    pubkey: &LmsPublicKey,
    signature: &LmsSignature,
    custody: ReleaseKeyCustodyProfile,
    base_checkpoint: &BaseEnvCheckpoint,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_nostd_replay(
        npkg_bytes,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        &NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits: KernelCheckLimits::default_nostd(),
        },
    )
}

fn read_bounded_bytes(path: &Path, max_bytes: u64, label: &str) -> Result<Vec<u8>, WitnessCheckError> {
    let file = fs::File::open(path)
        .map_err(|e| werr("E_IO", format!("failed opening {label} `{}`: {e}", path.display())))?;
    let mut buf = Vec::new();
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| werr("E_IO", format!("failed reading {label} `{}`: {e}", path.display())))?;
    if u64::try_from(buf.len()).unwrap_or(u64::MAX) > max_bytes {
        return Err(werr(
            "E_IO",
            format!("{label} `{}` exceeds {max_bytes}-byte cap", path.display()),
        ));
    }
    Ok(buf)
}

fn load_base_checkpoint_with_raw(
    path: &str,
    expected_closure_blake3: Option<&[u8; 32]>,
) -> Result<(BaseEnvCheckpoint, Vec<u8>), WitnessCheckError> {
    let raw = read_bounded_bytes(Path::new(path), MAX_BASE_NDJSON_BYTES, "base-ndjson")?;
    let checkpoint = checkpoint_base_env(
        &raw,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_BASE_NDJSON_BYTES as usize,
        &KernelCheckLimits::default_nostd(),
    )
    .map_err(|e| werr(E_NPKG_V3_REPLAY_FAILED, format!("invalid base-ndjson checkpoint: {e}")))?;
    if let Some(expected) = expected_closure_blake3 {
        let actual = checkpoint.closure_blake3();
        if actual != *expected {
            return Err(werr(
                E_NPKG_V3_BASE_CLOSURE_MISMATCH,
                format!(
                    "base-ndjson closure {} != pinned --base-closure-blake3 {}",
                    encode_hex(&actual),
                    encode_hex(expected)
                ),
            ));
        }
    }
    Ok((checkpoint, raw))
}

/// Strictly validates a single filesystem path component derived from untrusted container
/// metadata (`sym.name()` or `sym.isa()`): rejects empty, `.`, `..`, `/`, `\`, NUL, `..`
/// substrings, or any byte outside `[A-Za-z0-9._-]` BEFORE joining onto `nld1_dir`.
pub fn validate_safe_nld1_path_component(
    component: &str,
    label: &str,
) -> Result<(), WitnessCheckError> {
    if component.is_empty()
        || component == "."
        || component == ".."
        || component.contains("..")
        || component.contains('/')
        || component.contains('\\')
        || component.bytes().any(|b| {
            !(b.is_ascii_alphanumeric() || b == b'.' || b == b'_' || b == b'-')
        })
    {
        return Err(werr(
            "E_WITNESS_INVALID_PATH_COMPONENT",
            format!(
                "unsafe {label} `{component}` rejected before filesystem join (must match [A-Za-z0-9._-]+ with no `..`)"
            ),
        ));
    }
    Ok(())
}

/// Replays sidecar `<nld1_dir>/<symbol>.nld1` (or `<nld1_dir>/<isa>/<symbol>.nld1`) deltas
/// for 100% of symbols in a verified `.npkg` witness using `#![no_std]` `NoStdLeanKernel`.
fn replay_sidecar_nld1_dir(
    witness: &VerifiedNpkgWitness,
    nld1_dir: &Path,
    base_checkpoint: &BaseEnvCheckpoint,
) -> Result<usize, WitnessCheckError> {
    if witness.symbols().is_empty() {
        return Err(werr(
            E_NPKG_V3_MISSING_EMBEDDED_NLD1,
            "cannot admit package with zero exported symbols",
        ));
    }
    let kernel = NoStdLeanKernel::new();
    let limits = KernelCheckLimits::default_nostd();
    let mut replayed = 0usize;
    for sym in witness.symbols() {
        validate_safe_nld1_path_component(sym.isa(), "symbol isa")?;
        validate_safe_nld1_path_component(sym.name(), "symbol name")?;
        let isa_path = nld1_dir.join(sym.isa()).join(format!("{}.nld1", sym.name()));
        let flat_path = nld1_dir.join(format!("{}.nld1", sym.name()));
        let delta_path = if isa_path.is_file() {
            isa_path
        } else if flat_path.is_file() {
            flat_path
        } else {
            return Err(werr(
                E_NPKG_V3_MISSING_EMBEDDED_NLD1,
                format!(
                    "missing sidecar .nld1 proof delta for symbol `{}@{}` in `{}`",
                    sym.name(),
                    sym.isa(),
                    nld1_dir.display()
                ),
            ));
        };
        let delta_bytes = read_bounded_bytes(&delta_path, MAX_DELTA_WIRE_BYTES as u64, "nld1")?;
        let policy = DeltaVerifyPolicy {
            target_root: None,
            expected_statement: None,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        let report = kernel
            .verify_binary_delta_export(base_checkpoint, &delta_bytes, &policy)
            .map_err(|e| {
                werr(
                    E_NPKG_V3_REPLAY_FAILED,
                    format!(
                        "NoStdLeanKernel sidecar NLD1 replay failed for `{}@{}`: {e}",
                        sym.name(),
                        sym.isa()
                    ),
                )
            })?;
        if report.delta_checked_decls() == 0 || report.delta_checked_theorems() == 0 {
            return Err(werr(
                E_NPKG_V3_MISSING_EMBEDDED_NLD1,
                format!("sidecar .nld1 for `{}` proved zero new delta theorems", sym.name()),
            ));
        }
        replayed = replayed.saturating_add(1);
    }
    Ok(replayed)
}

fn extract_v3_lms_signature_from_approval(
    approval_slice: &[u8],
) -> Result<LmsSignature, WitnessCheckError> {
    if approval_slice.is_empty() {
        return Err(werr(
            "E_NPKG_APPROVAL_MISSING",
            ".npkg v3 approval section is empty; LMS signature required for --pubkey-json/--pubkey-hex auth",
        ));
    }
    if let Ok(sig) = LmsSignature::from_bytes(approval_slice) {
        return Ok(sig);
    }
    let raw_str = core::str::from_utf8(approval_slice).map_err(|_| {
        werr(
            "E_NPKG_APPROVAL_INVALID",
            ".npkg v3 approval section is neither raw LMS signature bytes nor valid UTF-8 JSON",
        )
    })?;
    let val = parse_strict_json(
        raw_str,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_NPKG_APPROVAL_INVALID",
        ".npkg v3 approval JSON",
    )?;
    let sig_hex = val
        .get("signature_hex")
        .or_else(|| val.get("lms_signature_hex"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            werr(
                "E_NPKG_APPROVAL_INVALID",
                ".npkg v3 approval JSON missing `signature_hex` string",
            )
        })?;
    LmsSignature::from_hex(sig_hex).map_err(|e| {
        werr(
            "E_NPKG_APPROVAL_INVALID",
            format!("invalid LMS signature hex in .npkg v3 approval section: {e}"),
        )
    })
}

/// CLI bridge called by `crates/noble-witness-check/src/npkg/cli.rs` to enforce:
/// - `.npkg` v3 unconditional embedded `NLD1` replay (`r[NPKGV3-LOADER-01]`)
/// - `--strict-v3` rejection of legacy v1/v2 containers (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`)
/// - `--release` production dev-key firewall (`E_RELEASE_DEV_KEY_FORBIDDEN`)
/// - `--release` default `spec_verified` replay (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`),
///   requiring explicit `--allow-unreplayed-auth-only` to downgrade (`admitted: false`).
pub(crate) fn run_verify_npkg_cli_dispatch(
    req: &NpkgVerifyPolicyRequest<'_>,
    target_isa: Option<&str>,
    opts: &NpkgReleaseCliOptions,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    if opts.release_mode {
        // 1. Production dev-key firewall on ANY LMS pubkey supplied in --release mode!
        match req.auth {
            NpkgAuthPolicy::LmsPubkey(pk)
            | NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: pk, pinned_specs: _ } => {
                check_pcc_lms_key_for_release(pk, ReleaseKeyCustodyProfile::ProductionRelease)?;
            }
            NpkgAuthPolicy::PinnedSpecZeroKey(_) => {}
        }
    }

    if opts.strict_v3 {
        reject_legacy_v1_v2_container(req.npkg_bytes).map_err(map_v3_err)?;
    }

    // Native `.npkg` v3 container: ALWAYS verify auth (`req.auth`) + `target_isa` +
    // replay 100% of embedded NLD1 deltas unconditionally!
    if is_npkg_v3_bytes(req.npkg_bytes) {
        let base_path = opts.base_ndjson_path.as_deref().ok_or_else(|| {
            werr(
                E_NPKG_V3_REPLAY_FAILED,
                ".npkg v3 requires --base-ndjson <BASE_EXPORT.ndjson> for unconditional NoStdLeanKernel NLD1 replay",
            )
        })?;
        let (base_checkpoint, raw_base_ndjson) =
            load_base_checkpoint_with_raw(base_path, opts.base_closure_blake3.as_ref())?;
        let s = verify_npkg_v3_structural_bytes(req.npkg_bytes).map_err(map_v3_err)?;
        let custody = if opts.release_mode {
            ReleaseKeyCustodyProfile::ProductionRelease
        } else {
            ReleaseKeyCustodyProfile::DevTestOnly
        };

        // Exhaustively dispatch `req.auth` — NEVER drop LMS pubkey or PinnedSpecPolicy!
        let (core_pk_and_sig, opt_pinned) = match req.auth {
            NpkgAuthPolicy::LmsPubkey(pcc_pk) => {
                let core_pk = convert_pcc_pubkey_to_core(pcc_pk)?;
                let sig = extract_v3_lms_signature_from_approval(s.approval_slice())?;
                (Some((core_pk, sig)), None)
            }
            NpkgAuthPolicy::PinnedSpecZeroKey(pinned) => (None, Some(pinned)),
            NpkgAuthPolicy::LmsPubkeyAndPinnedSpec {
                pubkey: pcc_pk,
                pinned_specs,
            } => {
                let core_pk = convert_pcc_pubkey_to_core(pcc_pk)?;
                let sig = extract_v3_lms_signature_from_approval(s.approval_slice())?;
                (Some((core_pk, sig)), Some(pinned_specs))
            }
        };

        let mut syms: Vec<VerifiedNpkgSymbol> = Vec::with_capacity(s.symbols().len());
        let mut sym_specs_bytes: BTreeMap<String, [u8; 32]> = BTreeMap::new();
        if let Some(req_isa) = target_isa {
            if NpkgCoreIsaProfile::parse_strict(req_isa).is_none() {
                return Err(werr("E_NPKG_UNKNOWN_ISA", format!("unknown --target-isa `{req_isa}`")));
            }
        } else if opt_pinned.is_some() && s.layout() == NpkgFatLayoutMode::FatMultiIsa {
            return Err(werr("E_NPKG_TARGET_ISA_REQUIRED", "fat multi-ISA .npkg v3 with --pinned-spec-manifest requires --target-isa"));
        }
        for (sym, entry) in s.symbols().iter().zip(s.proof_entries().iter()) {
            if let Some(req_isa) = target_isa {
                if sym.isa() != req_isa { continue; }
            }
            let slice_hex = encode_hex(entry.artifact_blake3());
            sym_specs_bytes.insert(sym.name().to_owned(), *entry.spec_id());
            syms.push(crate::npkg::mint_v3_symbol_entry(
                sym.name().to_owned(), sym.exec_offset(), sym.size_bytes(),
                sym.stack_bound_bytes(), sym.isa().to_owned(), u64::from(sym.exec_offset()), slice_hex,
            ));
        }
        if syms.is_empty() {
            return Err(werr("E_NPKG_ISA_SLICE_NOT_FOUND", format!(".npkg v3 contains no symbols matching --target-isa `{}`", target_isa.unwrap_or("<none>"))));
        }

        let proof_table_hex = encode_hex(s.proof_table_blake3());
        let verified_pinned_map = match opt_pinned {
            Some(pinned) => verify_v3_pinned_spec_policy(
                pinned, s.abi_id(), s.contract_id(), !s.witness_slice().is_empty(),
                &proof_table_hex, &syms, &sym_specs_bytes,
            )?,
            None => None,
        };

        let v3_auth = match core_pk_and_sig.as_ref() {
            Some((pk, sig)) => NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey: pk, signature: sig, custody },
            None => NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: None,
                expected_exec_text_blake3: if opt_pinned.is_some() { Some(*s.exec_text_blake3()) } else { None },
                expected_artifact_blake3: if opt_pinned.is_some() { Some(*s.artifact_blake3()) } else { None },
            },
        };

        let (view, cli_exec_model, cli_exec_fn, cli_peak_stack_fn, cli_bound) =
            if let Some(ref pol_path) = opts.admission_policy_json_path {
                let parsed_pol = load_v3_cli_admission_policy(pol_path)?;
                let spec_ids_opt = if parsed_pol.expected_symbol_spec_ids.is_empty() {
                    None
                } else {
                    Some(&parsed_pol.expected_symbol_spec_ids)
                };
                let adm_policy = NpkgV3AdmissionPolicy {
                    base_checkpoint: &base_checkpoint,
                    expected_symbol_spec_ids: spec_ids_opt,
                    expected_statements: &parsed_pol.expected_statements,
                    symbol_bindings: &parsed_pol.symbol_bindings,
                    limits: KernelCheckLimits::default_nostd(),
                };
                let admitted = verify_npkg_v3_and_admit(req.npkg_bytes, &v3_auth, &adm_policy)
                    .map_err(map_v3_err)?;
                let (em, ef, pf, cb) = match parsed_pol.bound {
                    Some(b) => {
                        let certified = crate::bound::CertifiedExecutionBound::from_admitted_npkg_v3(
                            &admitted, b.unit, b.rule, b.model, b.steps_const, &b.theorem_ref,
                        )?;
                        (Some(b.model.as_str().to_owned()), Some(b.exec_fn), Some(b.peak_stack_fn), Some(certified))
                    }
                    None => (None, None, None, None),
                };
                (admitted.view().clone(), em, ef, pf, cb)
            } else {
                let replay_policy = NpkgV3ReplayPolicy {
                    base_checkpoint: &base_checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: None,
                    symbol_bindings: None,
                    limits: KernelCheckLimits::default_nostd(),
                };
                let v = verify_npkg_v3_and_replay_nld1(req.npkg_bytes, &v3_auth, &replay_policy)
                    .map_err(map_v3_err)?;
                (v, None, None, None, None)
            };

        let con_ron_verified = if opts.require_con_ron {
            for (sym, entry) in s.symbols().iter().zip(s.proof_entries().iter()) {
                let label = format!("{}@{}", sym.name(), sym.isa());
                let (full_ndjson, expected_decls) = crate::con_ron_backstop::reconstruct_ndjson_from_base_and_nld1(&raw_base_ndjson, entry.nld1_slice())?;
                crate::con_ron_backstop::replay_ndjson_with_pinned_con_ron(&full_ndjson, expected_decls, opts.con_ron_bin.as_deref(), opts.timeout_ms, &label)?;
            }
            true
        } else { view.independent_kernel_verified() };

        let auth_mode = match (view.auth_verdict(), opt_pinned.is_some()) {
            (NpkgAuthVerdict::LmsVerified(_) | NpkgAuthVerdict::HssVerified(_), false) => NPKG_AUTH_MODE_LMS_PUBKEY,
            (NpkgAuthVerdict::LmsVerified(_) | NpkgAuthVerdict::HssVerified(_), true) => NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC,
            (NpkgAuthVerdict::Unauthenticated | NpkgAuthVerdict::KeylessBlake3Pin, true) => NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
            (NpkgAuthVerdict::Unauthenticated | NpkgAuthVerdict::KeylessBlake3Pin, false) => {
                return Err(werr("E_NPKG_AUTH_REQUIRED", ".npkg v3 CLI verification requires verified LMS/HSS signature or PinnedSpecPolicy"));
            }
        };

        let npkg_blake3 = blake3::hash(req.npkg_bytes).to_hex().to_string();
        return Ok(mint_v3_replayed_witness(V3ReplayedWitnessArgs {
            auth_mode,
            statement_bound: view.statement_bound(),
            code_bound: view.code_bound(),
            independent_kernel_verified: con_ron_verified,
            npkg_blake3,
            header_blake3: encode_hex(s.header_blake3()),
            spec_id: encode_hex(s.spec_id()),
            contract_id: encode_hex(s.contract_id()),
            abi_id: encode_hex(s.abi_id()),
            artifact_blake3: encode_hex(s.artifact_blake3()),
            exec_text_blake3: encode_hex(s.exec_text_blake3()),
            exec_text_off: s.exec_text_off(),
            exec_text_len: s.exec_text_len(),
            symbols: syms,
            uncovered_text_bytes: crate::npkg::uncovered_span_bytes(
                s.exec_text_len(),
                s.symbols().iter().map(|sym| (sym.exec_offset(), sym.size_bytes())),
            ),
            pinned_spec_ids: verified_pinned_map,
            target_isa: target_isa.map(ToOwned::to_owned),
            execution_model: cli_exec_model,
            exec_fn: cli_exec_fn,
            peak_stack_fn: cli_peak_stack_fn,
            proven_execution_bound: cli_bound,
        }));
    }

    // Legacy v1/v2 path: in --release mode, default requires live spec_verified replay!
    if opts.release_mode {
        let has_sidecar_nld1 = opts.nld1_dir_path.is_some() && opts.base_ndjson_path.is_some();
        let has_triple_replay = matches!(req.replay_policy, NpkgReplayPolicy::RequireLiveReplay(_));
        if !has_sidecar_nld1 && !has_triple_replay {
            let mode = if opts.allow_unreplayed_auth_only {
                ReleaseAdmissionMode::AllowUnreplayedAuthOnly
            } else {
                ReleaseAdmissionMode::RequireSpecVerifiedReplay
            };
            enforce_default_spec_verified_mode(mode).map_err(map_v3_err)?;
        }
        if has_sidecar_nld1 {
            let base_witness = verify_npkg_bytes_with_policy_for_isa(req, target_isa)?;
            let base_path = opts.base_ndjson_path.as_deref().ok_or_else(|| {
                werr(E_NPKG_V3_REPLAY_FAILED, "missing --base-ndjson")
            })?;
            let nld1_dir = opts.nld1_dir_path.as_deref().ok_or_else(|| {
                werr(E_NPKG_V3_MISSING_EMBEDDED_NLD1, "missing --nld1-dir")
            })?;
            let (ckpt, _raw_base) =
                load_base_checkpoint_with_raw(base_path, opts.base_closure_blake3.as_ref())?;
            let replayed_count = replay_sidecar_nld1_dir(&base_witness, Path::new(nld1_dir), &ckpt)?;
            if replayed_count != base_witness.exported_symbol_count() {
                return Err(werr(
                    E_NPKG_V3_MISSING_EMBEDDED_NLD1,
                    "sidecar NLD1 replay coverage incomplete",
                ));
            }
            // Sidecar NLD1 replay without consumer-owned `expected_statements` is NOT
            // statement-bound and NOT triple-kernel verified — never mint `admitted = true`!
            return Ok(mint_v3_replayed_witness(V3ReplayedWitnessArgs {
                auth_mode: base_witness.auth_mode(),
                statement_bound: false,
                code_bound: false,
                independent_kernel_verified: false,
                npkg_blake3: base_witness.npkg_blake3().to_owned(),
                header_blake3: base_witness.header_blake3().to_owned(),
                spec_id: base_witness.spec_id().to_owned(),
                contract_id: base_witness.contract_id().to_owned(),
                abi_id: base_witness.abi_id().to_owned(),
                artifact_blake3: base_witness.artifact_blake3().to_owned(),
                exec_text_blake3: base_witness.exec_text_blake3().to_owned(),
                exec_text_off: base_witness.exec_text_off(),
                exec_text_len: base_witness.exec_text_len(),
                symbols: base_witness.symbols().to_vec(),
                uncovered_text_bytes: base_witness.uncovered_text_bytes(),
                pinned_spec_ids: base_witness.pinned_spec_ids().cloned(),
                target_isa: base_witness.target_isa().map(ToOwned::to_owned),
                execution_model: None,
                exec_fn: None,
                peak_stack_fn: None,
                proven_execution_bound: None,
            }));
        }
    }

    verify_npkg_bytes_with_policy_for_isa(req, target_isa)
}

/// Re-exports for consumers & tests.
pub const RELEASE_DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = DEV_CI_LMS_PUBKEY_BLAKE3;
pub const RELEASE_DEV_CI_LMS_PUBKEY_BLAKE3_HEX: &str = DEV_CI_LMS_PUBKEY_BLAKE3_HEX;
pub const RELEASE_LEGACY_UNREPLAYED_RETIRED_CODE: &str = E_NPKG_LEGACY_UNREPLAYED_RETIRED;
pub const RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT_CODE: &str =
    E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT;
pub const RELEASE_DEV_KEY_FORBIDDEN_CODE: &str = E_RELEASE_DEV_KEY_FORBIDDEN;
pub const RELEASE_MISSING_NLD1_CODE: &str = E_NPKG_V3_MISSING_EMBEDDED_NLD1;
pub const RELEASE_UNBOUND_STATEMENT_CODE: &str = E_NPKG_V3_UNBOUND_STATEMENT;
pub const RELEASE_MAX_NPKG_BYTES: u64 = NPKG_MAX_FILE_BYTES;
pub type ReleaseIsaProfile = NpkgCoreIsaProfile;
