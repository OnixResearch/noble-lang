#![forbid(unsafe_code)]
//! Standalone Out-of-Tree Proof-Carrying Code Witness Checker (`noble-witness-check`).
//!
//! Strict TCB dependency isolation: depends ONLY on `noble-pcc`, `noble-pcc-elf-core`,
//! `noble-ssa`, `blake3`, `serde`, and `serde_json` — ZERO dependency on `noble-lower`,
//! `noble-research`, `noble-pcc-legacy`, or `noble-embed`.

pub mod bound;
pub mod live_replay_so;
pub mod multisym_so;
pub mod native_refine_cli;
pub mod npkg; pub mod npkg_v3;
pub mod option_b;
pub mod package_so;
pub mod parallel_kernel;
pub mod show_export;

use std::fmt;

use noble_pcc::pcc_elf::{PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256, PINNED_LEAN_435_BINARY_SHA256, PINNED_LEAN_435_STORE_PREFIX, PINNED_LIBINIT_SHARED_435_SHA256, PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256};
use noble_pcc::pcc_leaf::PCC_LEAF_RECEIPT_SCHEMA;
use noble_pcc::pcc_linked::PCC_LINKED_RECEIPT_SCHEMA;
use noble_pcc::pcc_store_world::PCC_STORE_WORLD_RECEIPT_SCHEMA;
use noble_pcc::pcc_store_world_regalloc::PCC_REGALLOC_RECEIPT_SCHEMA;
use noble_pcc::pqc_lms::{decode_hex, encode_hex, LmsPublicKey, LMOTS_SHAKE_N32_W8, LMS_ALGORITHM_LABEL, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_SHAKE_M32_H5};
use noble_pcc::release::option_b_sandbox::OptionBPinnedBaseClosure;
use noble_pcc::release::receipt::{verify_lms_signed_release_receipt, FormatValidatedUnreplayed, LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA, UntrustedLmsSignedReceiptEnvelope, VerificationDepth};
use noble_pcc::release::spec_manifest::{verify_spec_profile_manifest_json, BoundObligationSexp, HardeningPolicy, SPEC_PROFILE_MANIFEST_SCHEMA};
use noble_pcc::release::{ReleaseDenial, ReleasePolicy, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_RECEIPT_SCHEMA, RELEASE_TRUST_MODEL};
use noble_pcc::strict_json::{parse_strict_json_object, StrictJsonError};
use noble_ssa_ast::SwImportId;
use serde::{Deserialize, Serialize};

pub use bound::{derive_bound_theorem_digest, derive_certified_bound_blake3, BoundTheoremDigestInputs, CertifiedAccountingRule, CertifiedBoundSpec, CertifiedExecutionBound, CertifiedExecutionModel, CertifiedResourceUnit};

pub use live_replay_so::{compute_optb_theorem_ast_blake3_from_ndjson, run_verify_package_so_cli, PackageSoLiveReplayConfig, UntrustedSymbolOptionBExport, VerifiedReplayKernelPins, LIVE_OPTION_B_DUAL_KERNEL_MODE, STATEMENT_CHECKED_UNADMITTED_STATUS};
pub use multisym_so::{canonical_symbol_receipt_bundle_signing_message, compute_symbol_receipt_bundle_blake3, verify_package_so_with_certified_bound, verify_package_so_with_live_replay, verify_package_so_with_receipts, ReplayRequirement, SymbolReceiptBundleSigningInputs, SymbolReceiptDigestInput, UntrustedSymbolReceiptBundle, UntrustedSymbolReceiptEntry, VerifiedSymbolReceiptEntry, VerifiedSymbolReceiptsSummary, OFFLINE_SYMBOL_RECEIPTS_MODE, SYMBOL_RECEIPTS_AUTHENTICATED_STATUS, SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN, SYMBOL_RECEIPT_BUNDLE_LMS_SIGNING_DOMAIN, SYMBOL_RECEIPT_BUNDLE_SCHEMA};
pub use native_refine_cli::{
    certify_native_refine_from_inputs, run_certify_native_refine_cli, NativeRefineCertifyRequest,
    VerifiedNativeRefineCliVerdict, DEFAULT_BOUND_MAX_S, DEFAULT_MAX_EXPORT_BYTES,
    DEFAULT_MAX_STACK_BYTES, NATIVE_REFINE_CERTIFIED_STATUS, NATIVE_REFINE_CLI_RECEIPT_SCHEMA,
    NATIVE_REFINE_STATEMENT_ONLY_STATUS,
};
pub use noble_pcc::release::receipt::VerificationDepth as WitnessVerificationDepth;
pub use npkg::{parse_lms_pubkey_json, run_verify_npkg_cli, verify_npkg_bytes, NpkgReplayPolicy, NpkgVerifyRequest, VerifiedNpkgSymbol, VerifiedNpkgWitness, FLAG_ELF_DYN, FLAG_ELF_EXEC, FLAG_HAS_APPROVAL, FLAG_HAS_EXEC_TEXT, FLAG_HAS_WITNESS, KNOWN_FLAGS_MASK, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_LIVE_REPLAYED_STATUS, NPKG_MAGIC, NPKG_PAGE_SIZE, NPKG_STATIC_UNREPLAYED_STATUS, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION, NPKG_WITNESS_SCHEMA};
pub use option_b::{certify_option_b_export_witness, verify_option_b_export_standalone, verify_option_b_export_with_binding, LiveReplayConfig, OptionBStandaloneRequest, VerifiedOptionBExportWitness};
pub use package_so::{canonical_boundary_package_signing_message, compute_impl_cert_blake3, verify_package_so_bytes, BoundaryPackageSigningInputs, UntrustedBoundaryPackageLmsEnvelope, VerifiedPackageSoWitness, BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN, BOUNDARY_PACKAGE_SCHEMA, TRIPLE_KERNEL_ADMITTED_STATUS, UNVERIFIED_BUILD_ARTIFACT_STATUS};
pub use parallel_kernel::{
    check_delta_dag_parallel, check_export_dag_parallel, check_ndjson_batch_against_base_parallel,
    NotIndependentKernelVerified, ParallelCheckConfig, ParallelDeltaTask, ParallelItemVerdict,
    ParallelKernelError, ParallelKernelVerdict, Schedule, E_PARALLEL_INVALID_CONFIG,
    MAX_CHAOS_PAUSE_MICROS, MAX_PARALLEL_JOBS, PARALLEL_ITEM_DIGEST_DOMAIN,
    PARALLEL_KERNEL_VERDICT_SCHEMA, PARALLEL_VERDICT_DIGEST_DOMAIN,
};
pub use show_export::{
    assert_strict_ascii_json, classify_audit_text, escape_audit_text,
    is_invisible_or_bidi_or_control, run_show_export_cli, show_ndjson_export, show_nld1_export,
    AlwaysFalseFlag, AlwaysTrueFlag, IdentifierAuditFlags, ShowAuditAxiomEntry,
    ShowAuditDeclEntry, ShowExportAuditReport, ShowExportInputFormat,
    DEFAULT_SHOW_MAX_EXPORT_BYTES, E_SHOW_DANGLING_CONST, E_SHOW_LIMIT_EXCEEDED,
    E_SHOW_NON_ASCII_OUTPUT, E_SHOW_ROOT_NOT_FOUND, E_SHOW_SHADOWED_DECL, MAX_SHOW_CONE_DECLS,
    MAX_SHOW_PRINT_NODES, SHOW_CONE_DIGEST_DOMAIN, SHOW_DECL_DIGEST_DOMAIN,
    SHOW_EXPORT_READ_ONLY_STATUS, SHOW_EXPORT_SCHEMA,
};

pub const SELF_DISCLOSURE_SCHEMA: &str = "noble-witness-check-self-disclosure/v1";
pub const OFFLINE_STRUCTURAL_MODE: &str = "offline_structural_check_only";
pub const OFFLINE_FORMAT_VALIDATED_STATUS: &str = "format_validated_unreplayed";
pub const EXPORT_DAG_UNREPLAYED_MODE: &str = "export_dag_checked_unreplayed";
pub const TRIPLE_KERNEL_LIVE_REPLAYED_MODE: &str = "triple_kernel_live_replayed";
pub const ALLOWED_WRAPPER_RECEIPT_SCHEMAS: &[&str] = &[PCC_STORE_WORLD_RECEIPT_SCHEMA, PCC_REGALLOC_RECEIPT_SCHEMA, PCC_LEAF_RECEIPT_SCHEMA, PCC_LINKED_RECEIPT_SCHEMA];

/// Fail-closed structured error emitted by `noble-witness-check`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessCheckError {
    pub code: &'static str,
    pub message: String,
}

impl WitnessCheckError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self { code, message: message.into() }
    }

    pub(crate) fn from_denial(denial: ReleaseDenial) -> Self {
        Self { code: denial.code, message: denial.message }
    }
}

impl fmt::Display for WitnessCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for WitnessCheckError {}

pub(crate) fn werr(code: &'static str, msg: impl Into<String>) -> WitnessCheckError {
    WitnessCheckError::new(code, msg)
}

pub(crate) fn parse_strict_json(
    raw_json: &str,
    dup_code: &'static str,
    syntax_code: &'static str,
    label: &str,
) -> Result<serde_json::Value, WitnessCheckError> {
    parse_strict_json_object(raw_json).map_err(|err| match err {
        StrictJsonError::DuplicateKey(key) => werr(dup_code, format!("{label} JSON contains duplicate key `{key}`")),
        StrictJsonError::NonObjectRoot => werr(syntax_code, format!("{label} JSON root must be an object")),
        StrictJsonError::Syntax(msg) => werr(syntax_code, format!("{label} JSON syntax error: {msg}")),
    })
}

pub(crate) fn decode_strict_hex_32(hex: &str, field: &str) -> Result<[u8; 32], WitnessCheckError> {
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(werr("E_WITNESS_INVALID_HEX", format!("field `{field}` must be 64 lowercase hex chars, got len {}", hex.len())));
    }
    let raw = decode_hex(hex).map_err(|e| werr("E_WITNESS_INVALID_HEX", format!("field `{field}` hex decode failed: {e}")))?;
    if raw.len() != 32 {
        return Err(werr("E_WITNESS_INVALID_HEX", format!("field `{field}` decoded to {} bytes (expected 32)", raw.len())));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&raw);
    Ok(out)
}

/// Parse a caller-pinned SP 800-208 `LMS_SHAKE_M32_H5` public key from hex (112 hex chars / 56 bytes).
pub fn parse_lms_pubkey_hex(hex: &str) -> Result<LmsPublicKey, WitnessCheckError> {
    LmsPublicKey::from_hex(hex.trim()).map_err(|e| werr(e.code, e.message))
}

/// Unified closed enum over all sealed witness verdicts (`Serialize` ONLY — ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "check_kind", rename_all = "snake_case")]
pub enum VerifiedWitnessCheck {
    LmsManifest(VerifiedManifestWitness),
    Receipt(VerifiedReceiptWitness),
    PackageSo(VerifiedPackageSoWitness),
    Npkg(VerifiedNpkgWitness),
    OptionBExport(VerifiedOptionBExportWitness),
    NativeRefine(VerifiedNativeRefineCliVerdict),
}

/// Sealed verdict minted SOLELY by [`verify_lms_manifest_json`] (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedManifestWitness {
    status: &'static str,
    verified: bool,
    schema: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    manifest_blake3: String,
    semantics_closure_blake3: String,
    target_theorem_ast_blake3: String,
    obligations_count: usize,
    allowed_sw_imports_count: usize,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_policy: HardeningPolicy,
    lms_algorithm: String,
    lms_leaf_index_q: u32,
    lms_pubkey_blake3: String,
    obligation_sexp_blake3: Option<String>,
}

impl VerifiedManifestWitness {
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn contract_id(&self) -> &str { &self.contract_id }
    pub fn abi_id(&self) -> &str { &self.abi_id }
    pub fn manifest_blake3(&self) -> &str { &self.manifest_blake3 }
    pub const fn obligations_count(&self) -> usize { self.obligations_count }
    pub const fn lms_leaf_index_q(&self) -> u32 { self.lms_leaf_index_q }
}

/// Fail-closed verification of a JSON-encoded SP 800-208 LMS-signed `SpecProfileManifest`.
pub fn verify_lms_manifest_json(
    raw_json: &str,
    pubkey: &LmsPublicKey,
    resolved_sw_imports: &[SwImportId],
    obligation_sexp: Option<&str>,
) -> Result<VerifiedManifestWitness, WitnessCheckError> {
    let manifest = verify_spec_profile_manifest_json(raw_json, pubkey, resolved_sw_imports)
        .map_err(WitnessCheckError::from_denial)?;
    let (obligations_count, obligation_sexp_blake3) = match obligation_sexp {
        Some(raw_sexp) => {
            let ob = BoundObligationSexp::parse_and_verify_against_manifest(raw_sexp, &manifest)
                .map_err(|e| werr(e.code, e.message))?;
            (ob.clauses().len(), Some(ob.canonical_blake3_hex()))
        }
        None => (1usize.saturating_add(manifest.allowed_sw_imports().len()), None),
    };
    let sig = manifest.lms_signature();
    Ok(VerifiedManifestWitness {
        status: "verified",
        verified: true,
        schema: manifest.schema().to_string(),
        spec_id: encode_hex(manifest.spec_id()),
        contract_id: encode_hex(manifest.contract_id()),
        abi_id: encode_hex(manifest.abi_id()),
        manifest_blake3: manifest.manifest_blake3_hex().to_string(),
        semantics_closure_blake3: encode_hex(manifest.semantics_closure_blake3()),
        target_theorem_ast_blake3: encode_hex(manifest.target_theorem_ast_blake3()),
        obligations_count,
        allowed_sw_imports_count: manifest.allowed_sw_imports().len(),
        max_stack_bytes: manifest.max_stack_bytes(),
        max_unverified_rx_bytes: manifest.max_unverified_rx_bytes(),
        hardening_policy: manifest.hardening_policy(),
        lms_algorithm: sig.algorithm().to_string(),
        lms_leaf_index_q: sig.leaf_index_q(),
        lms_pubkey_blake3: sig.pubkey_blake3().to_string(),
        obligation_sexp_blake3,
    })
}

/// Options passed to [`verify_receipt_json`].
#[derive(Clone, Debug)]
pub struct ReceiptCheckOptions<'a> {
    pub expected_claim_id_hex: Option<&'a str>,
    pub expected_artifact_blake3_hex: Option<&'a str>,
    pub manifest_json: Option<&'a str>,
    pub lms_pubkey_hex: Option<&'a str>,
    pub resolved_sw_imports: &'a [SwImportId],
}

/// Optional verified LMS manifest cross-binding attached to a [`VerifiedReceiptWitness`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedManifestReceiptBinding {
    manifest_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    semantics_closure_blake3: String,
    lms_leaf_index_q: u32,
}

/// Sealed offline structural receipt verdict (`Serialize` ONLY, ZERO `Deserialize`).
/// `admitted`, `live_replayed`, and `independent_kernel_verified` are ALWAYS `false`,
/// and `status` is ALWAYS `"format_validated_unreplayed"`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedReceiptWitness {
    status: &'static str,
    admitted: bool,
    verification_mode: &'static str,
    claimed_verification_depth: VerificationDepth,
    live_replayed: bool,
    independent_kernel_verified: bool,
    all_expected_pins_supplied: bool,
    schema: String,
    subject_kind: String,
    trust_model: String,
    artifact_blake3: String,
    claim_id: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    receipt_blake3: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    certified_bound_blake3: Option<String>,
    nanoda_stack_size_bytes: u64,
    con_ron_declarations_checked: usize,
    con_ron_passed_claimed: bool,
    leanchecker_paranoid_passed_claimed: bool,
    axioms: Vec<String>,
    lms_envelope_authenticated: bool,
    manifest_binding: Option<VerifiedManifestReceiptBinding>,
}

impl VerifiedReceiptWitness {
    pub const fn status(&self) -> &'static str { self.status }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn verification_mode(&self) -> &'static str { self.verification_mode }
    pub const fn claimed_verification_depth(&self) -> VerificationDepth { self.claimed_verification_depth }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub const fn all_expected_pins_supplied(&self) -> bool { self.all_expected_pins_supplied }
    pub fn claim_id(&self) -> &str { &self.claim_id }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn receipt_blake3(&self) -> &str { &self.receipt_blake3 }
    pub fn certified_bound_blake3(&self) -> Option<&str> { self.certified_bound_blake3.as_deref() }
    pub const fn lms_envelope_authenticated(&self) -> bool { self.lms_envelope_authenticated }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedWrapperRecheck {
    nanoda_passed: bool,
    nanoda_stack_size_bytes: u64,
    con_ron_passed: Option<bool>,
    leanchecker_paranoid_passed: bool,
    axioms: Vec<String>,
    export_blake3: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    leanchecker_paranoid_sha256: String,
}

fn validate_axioms_allowlist(axioms: &[String]) -> Result<(), WitnessCheckError> {
    for ax in axioms {
        if ax == "sorryAx" || !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
            return Err(werr("E_RELEASE_RECEIPT_FORBIDDEN_AXIOM", format!("receipt declares unpermitted axiom `{ax}`")));
        }
    }
    Ok(())
}

fn revalidate_v2_receipt(
    untrusted: &UntrustedReceipt,
    policy: &ReleasePolicy,
    expected_artifact_hex: Option<&str>,
    expected_claim_hex: Option<&str>,
) -> Result<(FormatValidatedUnreplayed, [u8; 32], [u8; 32]), WitnessCheckError> {
    validate_axioms_allowlist(&untrusted.axioms)?;
    let exp_art = match expected_artifact_hex {
        Some(hex) => decode_strict_hex_32(hex, "expected_artifact_blake3")?,
        None => decode_strict_hex_32(&untrusted.artifact_blake3, "artifact_blake3")?,
    };
    let exp_claim = match expected_claim_hex {
        Some(hex) => decode_strict_hex_32(hex, "expected_claim_id")?,
        None => decode_strict_hex_32(&untrusted.claim_id, "claim_id")?,
    };
    let validated = untrusted
        .revalidate_against(policy, exp_art, exp_claim)
        .map_err(WitnessCheckError::from_denial)?;
    Ok((validated, exp_art, exp_claim))
}

fn verify_wrapper_receipt(
    parsed_val: &serde_json::Value,
    policy: &ReleasePolicy,
    expected_artifact_hex: Option<&str>,
    expected_claim_hex: Option<&str>,
) -> Result<(FormatValidatedUnreplayed, Vec<String>), WitnessCheckError> {
    let status = parsed_val.get("status").and_then(serde_json::Value::as_str)
        .ok_or_else(|| werr("E_WITNESS_RECEIPT_STATUS", "wrapper receipt missing `status`"))?;
    let verified_flag = parsed_val.get("verified").and_then(serde_json::Value::as_bool)
        .ok_or_else(|| werr("E_WITNESS_RECEIPT_STATUS", "wrapper receipt missing `verified`"))?;
    if status != "verified" || !verified_flag {
        return Err(werr("E_WITNESS_RECEIPT_STATUS", format!("wrapper receipt not verified (status=`{status}`, verified={verified_flag})")));
    }
    let trust_model = parsed_val.get("trust_model").and_then(serde_json::Value::as_str)
        .ok_or_else(|| werr("E_RELEASE_RECEIPT_TRUST_MODEL", "wrapper receipt missing `trust_model`"))?;
    if trust_model != RELEASE_TRUST_MODEL {
        return Err(werr("E_RELEASE_RECEIPT_TRUST_MODEL", format!("wrapper receipt trust_model `{trust_model}` != `{RELEASE_TRUST_MODEL}`")));
    }
    let ind: UntrustedWrapperRecheck = serde_json::from_value(
        parsed_val.get("independent_kernel_recheck").cloned()
            .ok_or_else(|| werr("E_WITNESS_RECEIPT_PARSE", "missing independent_kernel_recheck"))?,
    ).map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("invalid independent_kernel_recheck: {e}")))?;
    let UntrustedWrapperRecheck {
        nanoda_passed, nanoda_stack_size_bytes, con_ron_passed, leanchecker_paranoid_passed,
        axioms: ind_axioms, export_blake3: ind_export_b3, leanexport_sha256, nanoda_sha256,
        leanchecker_paranoid_sha256,
    } = ind;
    if !nanoda_passed { return Err(werr("E_WITNESS_KERNEL_FAILED", "nanoda_passed != true")); }
    if nanoda_stack_size_bytes != RELEASE_NANODA_STACK_BYTES { return Err(werr("E_RELEASE_RECEIPT_STACK_LIMIT", format!("nanoda_stack_size_bytes ({nanoda_stack_size_bytes}) != {RELEASE_NANODA_STACK_BYTES}"))); }
    if con_ron_passed != Some(true) { return Err(werr("E_WITNESS_CON_RON_REQUIRED", format!("con_ron_passed must be Some(true), got {con_ron_passed:?}"))); }
    if !leanchecker_paranoid_passed { return Err(werr("E_WITNESS_KERNEL_FAILED", "leanchecker_paranoid_passed != true")); }
    if leanexport_sha256 != policy.expected_leanexport_sha256 || nanoda_sha256 != policy.expected_nanoda_sha256 || leanchecker_paranoid_sha256 != policy.expected_leanchecker_paranoid_sha256 {
        return Err(werr("E_RELEASE_RECEIPT_TOOLCHAIN_PIN", "independent_kernel_recheck toolchain SHA-256 mismatch"));
    }
    validate_axioms_allowlist(&ind_axioms)?;
    let untrusted: UntrustedReceipt = serde_json::from_value(
        parsed_val.get("release_receipt").cloned()
            .ok_or_else(|| werr("E_WITNESS_RECEIPT_PARSE", "missing embedded release_receipt"))?,
    ).map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("embedded release_receipt decoding failed: {e}")))?;
    if untrusted.export_blake3 != ind_export_b3 || untrusted.axioms != ind_axioms {
        return Err(werr("E_WITNESS_RECEIPT_MISMATCH", "independent_kernel_recheck disagrees with embedded release_receipt"));
    }
    let (validated, _, _) = revalidate_v2_receipt(&untrusted, policy, expected_artifact_hex, expected_claim_hex)?;
    Ok((validated, untrusted.axioms))
}

/// Fail-closed offline structural verification of a canonical `ReleaseReceipt`, LMS-signed
/// receipt envelope, or `noble-pcc` triple-kernel wrapper receipt.
pub fn verify_receipt_json(
    raw_json: &str,
    opts: &ReceiptCheckOptions<'_>,
) -> Result<VerifiedReceiptWitness, WitnessCheckError> {
    let ReceiptCheckOptions {
        expected_claim_id_hex,
        expected_artifact_blake3_hex,
        manifest_json,
        lms_pubkey_hex,
        resolved_sw_imports,
    } = *opts;

    let parsed_val = parse_strict_json(raw_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_WITNESS_INVALID_JSON", "receipt")?;
    let policy = ReleasePolicy::pinned_435();
    let schema_str = parsed_val.get("schema").and_then(serde_json::Value::as_str)
        .ok_or_else(|| werr("E_RELEASE_RECEIPT_SCHEMA", "receipt JSON missing string `schema`"))?
        .to_string();

    let (validated, axioms, lms_envelope_authenticated) = if schema_str == RELEASE_RECEIPT_SCHEMA {
        let untrusted: UntrustedReceipt = serde_json::from_value(parsed_val)
            .map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("v2 ReleaseReceipt decoding failed: {e}")))?;
        let (validated, _, _) = revalidate_v2_receipt(&untrusted, &policy, expected_artifact_blake3_hex, expected_claim_id_hex)?;
        (validated, untrusted.axioms, false)
    } else if schema_str == LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA {
        let pubkey_hex = lms_pubkey_hex.ok_or_else(|| werr("E_WITNESS_MISSING_LMS_PUBKEY", "LMS receipt envelope requires --lms-pubkey-hex"))?;
        let pubkey = parse_lms_pubkey_hex(pubkey_hex)?;
        let envelope: UntrustedLmsSignedReceiptEnvelope = serde_json::from_value(parsed_val)
            .map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("LMS receipt envelope decoding failed: {e}")))?;
        let (validated, exp_art, exp_claim) = revalidate_v2_receipt(&envelope.receipt, &policy, expected_artifact_blake3_hex, expected_claim_id_hex)?;
        let _sig = verify_lms_signed_release_receipt(&envelope, &pubkey, &policy, exp_art, exp_claim)
            .map_err(WitnessCheckError::from_denial)?;
        (validated, envelope.receipt.axioms, true)
    } else if ALLOWED_WRAPPER_RECEIPT_SCHEMAS.contains(&schema_str.as_str()) {
        let (validated, axioms) = verify_wrapper_receipt(&parsed_val, &policy, expected_artifact_blake3_hex, expected_claim_id_hex)?;
        (validated, axioms, false)
    } else {
        return Err(werr("E_RELEASE_RECEIPT_SCHEMA", format!("unsupported receipt schema `{schema_str}`")));
    };

    let manifest_binding = match manifest_json {
        Some(raw_manifest) => {
            let pubkey_hex = lms_pubkey_hex.ok_or_else(|| werr("E_WITNESS_MISSING_LMS_PUBKEY", "cross-checking --manifest requires --lms-pubkey-hex"))?;
            let pubkey = parse_lms_pubkey_hex(pubkey_hex)?;
            let manifest = verify_spec_profile_manifest_json(raw_manifest, &pubkey, resolved_sw_imports)
                .map_err(WitnessCheckError::from_denial)?;
            let sem_hex = encode_hex(manifest.semantics_closure_blake3());
            if validated.source_closure_blake3() != sem_hex
                || (validated.subject_kind() == "option_b_verified_export" && validated.base_closure_blake3() != sem_hex)
            {
                return Err(werr("E_WITNESS_MANIFEST_CLOSURE_MISMATCH", format!("receipt closure disagrees with LMS manifest semantics_closure_blake3 `{sem_hex}`")));
            }
            Some(VerifiedManifestReceiptBinding {
                manifest_blake3: manifest.manifest_blake3_hex().to_string(),
                spec_id: encode_hex(manifest.spec_id()),
                contract_id: encode_hex(manifest.contract_id()),
                abi_id: encode_hex(manifest.abi_id()),
                semantics_closure_blake3: sem_hex,
                lms_leaf_index_q: manifest.lms_signature().leaf_index_q(),
            })
        }
        None => None,
    };

    let all_expected_pins_supplied =
        expected_artifact_blake3_hex.is_some() && expected_claim_id_hex.is_some();

    Ok(VerifiedReceiptWitness {
        status: OFFLINE_FORMAT_VALIDATED_STATUS,
        admitted: false,
        verification_mode: OFFLINE_STRUCTURAL_MODE,
        claimed_verification_depth: validated.verification_depth(),
        live_replayed: false,
        independent_kernel_verified: false,
        all_expected_pins_supplied,
        schema: schema_str,
        subject_kind: validated.subject_kind().to_string(),
        trust_model: validated.trust_model().to_string(),
        artifact_blake3: validated.artifact_blake3_hex(),
        claim_id: validated.claim_id_hex(),
        source_closure_blake3: validated.source_closure_blake3().to_string(),
        base_closure_blake3: validated.base_closure_blake3().to_string(),
        receipt_blake3: validated.receipt_blake3().to_string(),
        certified_bound_blake3: validated.certified_bound_blake3().map(ToOwned::to_owned),
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_declarations_checked: validated.con_ron_declarations_checked(),
        con_ron_passed_claimed: true,
        leanchecker_paranoid_passed_claimed: true,
        axioms,
        lms_envelope_authenticated,
        manifest_binding,
    })
}

/// Pinned SHA-256 digests of the Lean 4.35 + triple-kernel toolchain closure.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PinnedToolchainDisclosure {
    lean_435_store_prefix: &'static str,
    lean_binary_sha256: &'static str,
    libleanshared_sha256: &'static str,
    libinit_shared_sha256: &'static str,
    leanexport_sha256: &'static str,
    nanoda_sha256: &'static str,
    con_ron_sha256: &'static str,
    leanchecker_paranoid_sha256: &'static str,
}

/// Exact TCB self-disclosure emitted by `noble-witness-check self-disclosure` (`Serialize` ONLY).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfDisclosure {
    schema: &'static str,
    crate_name: &'static str,
    crate_version: &'static str,
    forbid_unsafe_code: bool,
    zero_compiler_deps: bool,
    allowed_dependencies: [&'static str; 7],
    forbidden_dependencies: [&'static str; 4],
    pinned_trust_model: &'static str,
    pinned_receipt_schema: &'static str,
    pinned_manifest_schema: &'static str,
    pinned_lms_algorithm: &'static str,
    pinned_lms_typecode: u32,
    pinned_lmots_typecode: u32,
    pinned_lms_signature_kind: &'static str,
    pinned_nanoda_stack_size_bytes: u64,
    permitted_axioms: [&'static str; 3],
    pinned_toolchain: PinnedToolchainDisclosure,
    pinned_option_b_store_world_closure_id: &'static str,
    pinned_option_b_store_world_closure_blake3: String,
}

impl SelfDisclosure {
    pub const fn forbid_unsafe_code(&self) -> bool { self.forbid_unsafe_code }
    pub const fn zero_compiler_deps(&self) -> bool { self.zero_compiler_deps }
    pub const fn pinned_nanoda_stack_size_bytes(&self) -> u64 { self.pinned_nanoda_stack_size_bytes }
    pub const fn pinned_lms_algorithm(&self) -> &'static str { self.pinned_lms_algorithm }
    pub const fn pinned_lean_binary_sha256(&self) -> &'static str { self.pinned_toolchain.lean_binary_sha256 }
}

/// Construct the canonical compiled-in TCB self-disclosure document.
pub fn self_disclosure() -> SelfDisclosure {
    let sw_closure = OptionBPinnedBaseClosure::compiled_in_store_world();
    SelfDisclosure {
        schema: SELF_DISCLOSURE_SCHEMA,
        crate_name: "noble-witness-check",
        crate_version: env!("CARGO_PKG_VERSION"),
        forbid_unsafe_code: true,
        zero_compiler_deps: true,
        allowed_dependencies: ["noble-pcc", "noble-pcc-elf-core", "noble-ssa-ast", "noble-verify-core", "blake3", "serde", "serde_json"],
        forbidden_dependencies: ["noble-lower", "noble-research", "noble-pcc-legacy", "noble-embed"],
        pinned_trust_model: RELEASE_TRUST_MODEL,
        pinned_receipt_schema: RELEASE_RECEIPT_SCHEMA,
        pinned_manifest_schema: SPEC_PROFILE_MANIFEST_SCHEMA,
        pinned_lms_algorithm: LMS_ALGORITHM_LABEL,
        pinned_lms_typecode: LMS_SHAKE_M32_H5,
        pinned_lmots_typecode: LMOTS_SHAKE_N32_W8,
        pinned_lms_signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        pinned_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        permitted_axioms: RELEASE_PERMITTED_AXIOMS,
        pinned_toolchain: PinnedToolchainDisclosure {
            lean_435_store_prefix: PINNED_LEAN_435_STORE_PREFIX,
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256,
            libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256,
            libinit_shared_sha256: PINNED_LIBINIT_SHARED_435_SHA256,
            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256,
            nanoda_sha256: PINNED_NANODA_435_SHA256,
            con_ron_sha256: PINNED_CON_RON_435_SHA256,
            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256,
        },
        pinned_option_b_store_world_closure_id: sw_closure.closure_id(),
        pinned_option_b_store_world_closure_blake3: encode_hex(&sw_closure.closure_blake3()),
    }
}

#[cfg(test)]
mod tcb_boundary_tests {
    #[test]
    fn noble_witness_check_has_strict_tcb_dependency_isolation() {
        let manifest_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
        let manifest = std::fs::read_to_string(&manifest_path).expect("read Cargo.toml");
        for forbidden in [
            "noble-lower", "noble_lower", "noble-research", "noble_research",
            "noble-pcc-legacy", "noble_pcc_legacy", "noble-embed", "noble_embed",
        ] {
            assert!(!manifest.contains(forbidden), "TCB VIOLATION: Cargo.toml must never depend on `{forbidden}`");
        }
        let deps = manifest.split("[dependencies]").nth(1).expect("missing [dependencies]");
        let deps = deps.split('[').next().unwrap_or(deps);
        let allowed = ["noble-pcc", "noble-pcc-elf-core", "noble-ssa-ast", "noble-verify-core", "blake3", "serde", "serde_json"];
        for line in deps.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            let name = trimmed.split(['=', '.']).next().unwrap_or("").trim();
            assert_ne!(name, "noble-ssa", "TCB VIOLATION: noble-witness-check must depend on noble-ssa-ast, never noble-ssa");
            assert_ne!(name, "noble-pcc-core", "TCB VIOLATION: noble-witness-check must depend on minimal noble-pcc-elf-core, never full OS noble-pcc-core");
            assert!(allowed.contains(&name), "TCB VIOLATION: unexpected dependency `{name}`");
        }
    }

    #[test]
    fn noble_witness_check_has_zero_allow_attributes_in_src() {
        let src_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        for entry in std::fs::read_dir(&src_dir).expect("read src dir") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|s| s.to_str()) == Some("rs") {
                let text = std::fs::read_to_string(&path).expect("read rs file");
                assert!(text.starts_with("#![forbid(unsafe_code)]"), "{} missing forbid(unsafe_code)", path.display());
                for (idx, line) in text.lines().enumerate() {
                    assert!(!line.trim_start().starts_with("#[allow("), "forbidden #[allow] at {}:{}", path.display(), idx + 1);
                }
            }
        }
    }
}
