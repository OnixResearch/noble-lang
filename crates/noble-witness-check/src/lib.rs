#![forbid(unsafe_code)]
//! Standalone Out-of-Tree Proof-Carrying Code Witness Checker (`noble-witness-check`).

pub mod bound;
pub mod con_ron_backstop;
pub mod npkg;
pub mod npkg_v3;
pub mod option_b;
pub mod package_so;

use std::{fmt, fs, io::Read as _, path::Path};

use noble_pcc::pcc_elf::{PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256, PINNED_LEAN_435_BINARY_SHA256, PINNED_LEAN_435_STORE_PREFIX, PINNED_LIBINIT_SHARED_435_SHA256, PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256};
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey, LMOTS_SHAKE_N32_W8, LMS_ALGORITHM_LABEL, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_SHAKE_M32_H5};
use noble_pcc::release::custody::{PCC_LEAF_RECEIPT_SCHEMA, PCC_LINKED_RECEIPT_SCHEMA, PCC_REGALLOC_RECEIPT_SCHEMA, PCC_STORE_WORLD_RECEIPT_SCHEMA};
use noble_pcc::release::option_b_sandbox::OptionBPinnedBaseClosure;
use noble_pcc::release::receipt::{verify_lms_signed_release_receipt, FormatValidatedUnreplayed, UntrustedLmsSignedReceiptEnvelope, VerificationDepth, LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA};
use noble_pcc::release::spec_manifest::{verify_spec_profile_manifest_json, HardeningPolicy, SPEC_PROFILE_MANIFEST_SCHEMA};
use noble_pcc::release::{ReleaseDenial, ReleasePolicy, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_RECEIPT_SCHEMA, RELEASE_TRUST_MODEL};
use noble_pcc::strict_json::parse_strict_json_mapped;
use noble_ssa_ast::SwImportId;
use serde::{Deserialize, Serialize};

pub use bound::{derive_bound_theorem_digest, derive_certified_bound_blake3, BoundTheoremDigestInputs, CertifiedAccountingRule, CertifiedExecutionBound, CertifiedExecutionModel, CertifiedResourceUnit};
pub use noble_pcc::release::receipt::VerificationDepth as WitnessVerificationDepth;
pub use npkg::{compute_symbol_receipt_bundle_blake3, parse_lms_pubkey_json, run_verify_npkg_cli, verify_npkg_bytes, NpkgReplayPolicy, NpkgVerifyRequest, PackageSoLiveReplayConfig, SymbolReceiptDigestInput, VerifiedNpkgSymbol, VerifiedNpkgWitness, FLAG_ELF_DYN, FLAG_ELF_EXEC, FLAG_HAS_APPROVAL, FLAG_HAS_EXEC_TEXT, FLAG_HAS_WITNESS, KNOWN_FLAGS_MASK, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_PAGE_SIZE, NPKG_STATIC_UNREPLAYED_STATUS, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION, NPKG_WITNESS_SCHEMA, SYMBOL_RECEIPT_BUNDLE_SCHEMA};
pub use option_b::{compute_optb_theorem_ast_blake3_from_ndjson, verify_option_b_export_standalone, verify_option_b_export_with_binding, LiveReplayConfig, OptionBStandaloneRequest, VerifiedOptionBExportWitness};
pub use package_so::{canonical_boundary_package_signing_message, compute_impl_cert_blake3, run_verify_package_so_cli, verify_package_so_bytes, BoundaryPackageSigningInputs, UntrustedBoundaryPackageLmsEnvelope, VerifiedPackageSoWitness, BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN, BOUNDARY_PACKAGE_SCHEMA, TRIPLE_KERNEL_ADMITTED_STATUS, UNVERIFIED_BUILD_ARTIFACT_STATUS};

pub const SELF_DISCLOSURE_SCHEMA: &str = "noble-witness-check-self-disclosure/v1";
pub const OFFLINE_STRUCTURAL_MODE: &str = "offline_structural_check_only";
pub const OFFLINE_FORMAT_VALIDATED_STATUS: &str = "format_validated_unreplayed";
pub const EXPORT_DAG_UNREPLAYED_MODE: &str = "export_dag_checked_unreplayed";
pub const TRIPLE_KERNEL_LIVE_REPLAYED_MODE: &str = "triple_kernel_live_replayed";
pub const ALLOWED_WRAPPER_RECEIPT_SCHEMAS: &[&str] = &[PCC_STORE_WORLD_RECEIPT_SCHEMA, PCC_REGALLOC_RECEIPT_SCHEMA, PCC_LEAF_RECEIPT_SCHEMA, PCC_LINKED_RECEIPT_SCHEMA];

macro_rules! wc_getters {
    ($($k:ident $n:ident : $t:ty);* $(;)?) => { $( wc_getters!(@1 $k $n : $t); )* };
    (@1 copy $n:ident : $t:ty) => { pub const fn $n(&self) -> $t { self.$n } };
    (@1 str $n:ident : $t:ty) => { pub fn $n(&self) -> &str { &self.$n } };
    (@1 opt_str $n:ident : $t:ty) => { pub fn $n(&self) -> Option<&str> { self.$n.as_deref() } };
    (@1 opt_ref $n:ident : $t:ty) => { pub fn $n(&self) -> Option<&$t> { self.$n.as_ref() } };
    (@1 slice $n:ident : $t:ty) => { pub fn $n(&self) -> &[$t] { &self.$n } };
}
pub(crate) use wc_getters;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessCheckError { pub code: &'static str, pub message: String }
impl WitnessCheckError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self { Self { code, message: message.into() } }
    pub(crate) fn from_denial(denial: ReleaseDenial) -> Self { Self { code: denial.code, message: denial.message } }
}
impl fmt::Display for WitnessCheckError { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.code, self.message) } }
impl std::error::Error for WitnessCheckError {}
pub(crate) fn werr(code: &'static str, msg: impl Into<String>) -> WitnessCheckError { WitnessCheckError::new(code, msg) }

pub fn check_flag_allowlist(rest: &[String], cmd: &str, value_flags: &[&str], bool_flags: &[&str]) -> Result<(), WitnessCheckError> {
    noble_pcc::cli::check_flag_allowlist(rest, cmd, value_flags, bool_flags, "E_USAGE").map_err(|e| werr("E_USAGE", e.message))
}
pub(crate) fn read_bounded_bytes(path: &Path, max_bytes: u64, label: &str, too_large_code: &'static str) -> Result<Vec<u8>, WitnessCheckError> {
    let mut buf = Vec::new();
    fs::File::open(path).map_err(|e| werr("E_IO", format!("open {label} `{}`: {e}", path.display())))?
        .take(max_bytes.saturating_add(1)).read_to_end(&mut buf).map_err(|e| werr("E_IO", format!("read {label} `{}`: {e}", path.display())))?;
    if u64::try_from(buf.len()).unwrap_or(u64::MAX) > max_bytes { return Err(werr(too_large_code, format!("{label} `{}` exceeds {max_bytes}-byte cap", path.display()))); }
    Ok(buf)
}
pub(crate) fn parse_strict_json(raw_json: &str, dup_code: &'static str, syntax_code: &'static str, label: &str) -> Result<serde_json::Value, WitnessCheckError> {
    parse_strict_json_mapped(raw_json, dup_code, syntax_code, label, WitnessCheckError::new)
}
pub(crate) fn decode_strict_hex_32(hex: &str, field: &str) -> Result<[u8; 32], WitnessCheckError> {
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(werr("E_WITNESS_INVALID_HEX", format!("field `{field}` must be 64 lowercase hex chars, got len {}", hex.len())));
    }
    noble_verify_core::option_b_dag::decode_hex32_strict(hex).map_err(|e| werr("E_WITNESS_INVALID_HEX", format!("field `{field}` hex decode failed: {e}")))
}
pub fn parse_lms_pubkey_hex(hex: &str) -> Result<LmsPublicKey, WitnessCheckError> { LmsPublicKey::from_hex(hex.trim()).map_err(|e| werr(e.code, e.message)) }

#[derive(Clone, Debug, PartialEq, Eq, Serialize)] #[serde(tag = "check_kind", rename_all = "snake_case")]
pub enum VerifiedWitnessCheck { LmsManifest(VerifiedManifestWitness), Receipt(VerifiedReceiptWitness), PackageSo(VerifiedPackageSoWitness), Npkg(VerifiedNpkgWitness), OptionBExport(VerifiedOptionBExportWitness) }

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedManifestWitness {
    status: &'static str, verified: bool, schema: String, spec_id: String, contract_id: String, abi_id: String, manifest_blake3: String,
    semantics_closure_blake3: String, target_theorem_ast_blake3: String, obligations_count: usize, allowed_sw_imports_count: usize,
    max_stack_bytes: u64, max_unverified_rx_bytes: u64, hardening_policy: HardeningPolicy, lms_algorithm: String, lms_leaf_index_q: u32, lms_pubkey_blake3: String,
}
impl VerifiedManifestWitness { wc_getters!(str spec_id: &str; str contract_id: &str; str abi_id: &str; str manifest_blake3: &str; copy obligations_count: usize; copy lms_leaf_index_q: u32;); }

pub fn verify_lms_manifest_json(raw_json: &str, pubkey: &LmsPublicKey, resolved_sw_imports: &[SwImportId]) -> Result<VerifiedManifestWitness, WitnessCheckError> {
    let m = verify_spec_profile_manifest_json(raw_json, pubkey, resolved_sw_imports).map_err(WitnessCheckError::from_denial)?;
    let sig = m.lms_signature();
    Ok(VerifiedManifestWitness {
        status: "verified", verified: true, schema: m.schema().into(), spec_id: encode_hex(m.spec_id()), contract_id: encode_hex(m.contract_id()),
        abi_id: encode_hex(m.abi_id()), manifest_blake3: m.manifest_blake3_hex().into(), semantics_closure_blake3: encode_hex(m.semantics_closure_blake3()),
        target_theorem_ast_blake3: encode_hex(m.target_theorem_ast_blake3()), obligations_count: 1usize.saturating_add(m.allowed_sw_imports().len()),
        allowed_sw_imports_count: m.allowed_sw_imports().len(), max_stack_bytes: m.max_stack_bytes(), max_unverified_rx_bytes: m.max_unverified_rx_bytes(),
        hardening_policy: m.hardening_policy(), lms_algorithm: sig.algorithm().into(), lms_leaf_index_q: sig.leaf_index_q(), lms_pubkey_blake3: sig.pubkey_blake3().into(),
    })
}

#[derive(Clone, Debug)]
pub struct ReceiptCheckOptions<'a> { pub expected_claim_id_hex: Option<&'a str>, pub expected_artifact_blake3_hex: Option<&'a str>, pub manifest_json: Option<&'a str>, pub lms_pubkey_hex: Option<&'a str>, pub resolved_sw_imports: &'a [SwImportId] }

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedManifestReceiptBinding { manifest_blake3: String, spec_id: String, contract_id: String, abi_id: String, semantics_closure_blake3: String, lms_leaf_index_q: u32 }

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedReceiptWitness {
    status: &'static str, admitted: bool, verification_mode: &'static str, claimed_verification_depth: VerificationDepth, live_replayed: bool,
    independent_kernel_verified: bool, all_expected_pins_supplied: bool, schema: String, subject_kind: String, trust_model: String,
    artifact_blake3: String, claim_id: String, source_closure_blake3: String, base_closure_blake3: String, receipt_blake3: String,
    #[serde(skip_serializing_if = "Option::is_none")] certified_bound_blake3: Option<String>,
    nanoda_stack_size_bytes: u64, con_ron_declarations_checked: usize, con_ron_passed_claimed: bool, leanchecker_paranoid_passed_claimed: bool,
    axioms: Vec<String>, lms_envelope_authenticated: bool, manifest_binding: Option<VerifiedManifestReceiptBinding>,
}
impl VerifiedReceiptWitness {
    wc_getters!(copy status: &'static str; copy admitted: bool; copy verification_mode: &'static str; copy claimed_verification_depth: VerificationDepth; copy live_replayed: bool; copy independent_kernel_verified: bool; copy all_expected_pins_supplied: bool; str claim_id: &str; str artifact_blake3: &str; str receipt_blake3: &str; opt_str certified_bound_blake3: &str; copy lms_envelope_authenticated: bool;);
}

#[derive(Clone, Debug, Deserialize)] #[serde(deny_unknown_fields)]
struct UntrustedWrapperRecheck { nanoda_passed: bool, nanoda_stack_size_bytes: u64, con_ron_passed: Option<bool>, leanchecker_paranoid_passed: bool, axioms: Vec<String>, export_blake3: String, leanexport_sha256: String, nanoda_sha256: String, leanchecker_paranoid_sha256: String }

fn validate_axioms_allowlist(axioms: &[String]) -> Result<(), WitnessCheckError> {
    for ax in axioms { if ax == "sorryAx" || !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) { return Err(werr("E_RELEASE_RECEIPT_FORBIDDEN_AXIOM", format!("unpermitted axiom `{ax}`"))); } }
    Ok(())
}
fn revalidate_v2_receipt(untrusted: &UntrustedReceipt, policy: &ReleasePolicy, expected_artifact_hex: Option<&str>, expected_claim_hex: Option<&str>) -> Result<(FormatValidatedUnreplayed, [u8; 32], [u8; 32]), WitnessCheckError> {
    validate_axioms_allowlist(&untrusted.axioms)?;
    let exp_art = decode_strict_hex_32(expected_artifact_hex.unwrap_or(&untrusted.artifact_blake3), if expected_artifact_hex.is_some() { "expected_artifact_blake3" } else { "artifact_blake3" })?;
    let exp_claim = decode_strict_hex_32(expected_claim_hex.unwrap_or(&untrusted.claim_id), if expected_claim_hex.is_some() { "expected_claim_id" } else { "claim_id" })?;
    Ok((untrusted.revalidate_against(policy, exp_art, exp_claim).map_err(WitnessCheckError::from_denial)?, exp_art, exp_claim))
}

fn verify_wrapper_receipt(v: &serde_json::Value, policy: &ReleasePolicy, exp_art: Option<&str>, exp_claim: Option<&str>) -> Result<(FormatValidatedUnreplayed, Vec<String>), WitnessCheckError> {
    let status = v.get("status").and_then(serde_json::Value::as_str).ok_or_else(|| werr("E_WITNESS_RECEIPT_STATUS", "missing `status`"))?;
    let vf = v.get("verified").and_then(serde_json::Value::as_bool).ok_or_else(|| werr("E_WITNESS_RECEIPT_STATUS", "missing `verified`"))?;
    if status != "verified" || !vf { return Err(werr("E_WITNESS_RECEIPT_STATUS", format!("wrapper receipt not verified ({status}, {vf})"))); }
    let tm = v.get("trust_model").and_then(serde_json::Value::as_str).ok_or_else(|| werr("E_RELEASE_RECEIPT_TRUST_MODEL", "missing `trust_model`"))?;
    if tm != RELEASE_TRUST_MODEL { return Err(werr("E_RELEASE_RECEIPT_TRUST_MODEL", format!("trust_model `{tm}` != `{RELEASE_TRUST_MODEL}`"))); }
    let UntrustedWrapperRecheck { nanoda_passed, nanoda_stack_size_bytes, con_ron_passed, leanchecker_paranoid_passed, axioms: ind_axioms, export_blake3: ind_export_b3, leanexport_sha256, nanoda_sha256, leanchecker_paranoid_sha256 } =
        serde_json::from_value(v.get("independent_kernel_recheck").cloned().ok_or_else(|| werr("E_WITNESS_RECEIPT_PARSE", "missing independent_kernel_recheck"))?).map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("invalid independent_kernel_recheck: {e}")))?;
    if !nanoda_passed || !leanchecker_paranoid_passed { return Err(werr("E_WITNESS_KERNEL_FAILED", "kernel check != true")); }
    if nanoda_stack_size_bytes != RELEASE_NANODA_STACK_BYTES { return Err(werr("E_RELEASE_RECEIPT_STACK_LIMIT", format!("nanoda_stack_size_bytes ({nanoda_stack_size_bytes}) != {RELEASE_NANODA_STACK_BYTES}"))); }
    if con_ron_passed != Some(true) { return Err(werr("E_WITNESS_CON_RON_REQUIRED", format!("con_ron_passed must be Some(true), got {con_ron_passed:?}"))); }
    if leanexport_sha256 != policy.expected_leanexport_sha256 || nanoda_sha256 != policy.expected_nanoda_sha256 || leanchecker_paranoid_sha256 != policy.expected_leanchecker_paranoid_sha256 { return Err(werr("E_RELEASE_RECEIPT_TOOLCHAIN_PIN", "independent_kernel_recheck toolchain SHA-256 mismatch")); }
    validate_axioms_allowlist(&ind_axioms)?;
    let untrusted: UntrustedReceipt = serde_json::from_value(v.get("release_receipt").cloned().ok_or_else(|| werr("E_WITNESS_RECEIPT_PARSE", "missing release_receipt"))?).map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("embedded release_receipt: {e}")))?;
    if untrusted.export_blake3 != ind_export_b3 || untrusted.axioms != ind_axioms { return Err(werr("E_WITNESS_RECEIPT_MISMATCH", "independent_kernel_recheck disagrees with release_receipt")); }
    Ok((revalidate_v2_receipt(&untrusted, policy, exp_art, exp_claim)?.0, untrusted.axioms))
}

pub fn verify_receipt_json(raw_json: &str, opts: &ReceiptCheckOptions<'_>) -> Result<VerifiedReceiptWitness, WitnessCheckError> {
    let ReceiptCheckOptions { expected_claim_id_hex, expected_artifact_blake3_hex, manifest_json, lms_pubkey_hex, resolved_sw_imports } = *opts;
    let parsed_val = parse_strict_json(raw_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_WITNESS_INVALID_JSON", "receipt")?;
    let policy = ReleasePolicy::pinned_435();
    let schema_str = parsed_val.get("schema").and_then(serde_json::Value::as_str).ok_or_else(|| werr("E_RELEASE_RECEIPT_SCHEMA", "missing string `schema`"))?.to_string();
    let (validated, axioms, lms_envelope_authenticated) = if schema_str == RELEASE_RECEIPT_SCHEMA {
        let untrusted: UntrustedReceipt = serde_json::from_value(parsed_val).map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("v2 ReleaseReceipt: {e}")))?;
        (revalidate_v2_receipt(&untrusted, &policy, expected_artifact_blake3_hex, expected_claim_id_hex)?.0, untrusted.axioms, false)
    } else if schema_str == LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA {
        let pubkey = parse_lms_pubkey_hex(lms_pubkey_hex.ok_or_else(|| werr("E_WITNESS_MISSING_LMS_PUBKEY", "LMS receipt envelope requires --lms-pubkey-hex"))?)?;
        let env: UntrustedLmsSignedReceiptEnvelope = serde_json::from_value(parsed_val).map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("LMS envelope: {e}")))?;
        let (v, exp_art, exp_claim) = revalidate_v2_receipt(&env.receipt, &policy, expected_artifact_blake3_hex, expected_claim_id_hex)?;
        let _ = verify_lms_signed_release_receipt(&env, &pubkey, &policy, exp_art, exp_claim).map_err(WitnessCheckError::from_denial)?;
        (v, env.receipt.axioms, true)
    } else if ALLOWED_WRAPPER_RECEIPT_SCHEMAS.contains(&schema_str.as_str()) {
        let (v, ax) = verify_wrapper_receipt(&parsed_val, &policy, expected_artifact_blake3_hex, expected_claim_id_hex)?; (v, ax, false)
    } else { return Err(werr("E_RELEASE_RECEIPT_SCHEMA", format!("unsupported receipt schema `{schema_str}`"))); };
    let manifest_binding = manifest_json.map(|raw_manifest| -> Result<_, WitnessCheckError> {
        let pubkey = parse_lms_pubkey_hex(lms_pubkey_hex.ok_or_else(|| werr("E_WITNESS_MISSING_LMS_PUBKEY", "--manifest requires --lms-pubkey-hex"))?)?;
        let m = verify_spec_profile_manifest_json(raw_manifest, &pubkey, resolved_sw_imports).map_err(WitnessCheckError::from_denial)?;
        let sem_hex = encode_hex(m.semantics_closure_blake3());
        if validated.source_closure_blake3() != sem_hex || (validated.subject_kind() == "option_b_verified_export" && validated.base_closure_blake3() != sem_hex) { return Err(werr("E_WITNESS_MANIFEST_CLOSURE_MISMATCH", format!("receipt closure != `{sem_hex}`"))); }
        Ok(VerifiedManifestReceiptBinding { manifest_blake3: m.manifest_blake3_hex().into(), spec_id: encode_hex(m.spec_id()), contract_id: encode_hex(m.contract_id()), abi_id: encode_hex(m.abi_id()), semantics_closure_blake3: sem_hex, lms_leaf_index_q: m.lms_signature().leaf_index_q() })
    }).transpose()?;
    Ok(VerifiedReceiptWitness {
        status: OFFLINE_FORMAT_VALIDATED_STATUS, admitted: false, verification_mode: OFFLINE_STRUCTURAL_MODE, claimed_verification_depth: validated.verification_depth(),
        live_replayed: false, independent_kernel_verified: false, all_expected_pins_supplied: expected_artifact_blake3_hex.is_some() && expected_claim_id_hex.is_some(),
        schema: schema_str, subject_kind: validated.subject_kind().into(), trust_model: validated.trust_model().into(), artifact_blake3: validated.artifact_blake3_hex(),
        claim_id: validated.claim_id_hex(), source_closure_blake3: validated.source_closure_blake3().into(), base_closure_blake3: validated.base_closure_blake3().into(),
        receipt_blake3: validated.receipt_blake3().into(), certified_bound_blake3: validated.certified_bound_blake3().map(ToOwned::to_owned),
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES, con_ron_declarations_checked: validated.con_ron_declarations_checked(),
        con_ron_passed_claimed: true, leanchecker_paranoid_passed_claimed: true, axioms, lms_envelope_authenticated, manifest_binding,
    })
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PinnedToolchainDisclosure { lean_435_store_prefix: &'static str, lean_binary_sha256: &'static str, libleanshared_sha256: &'static str, libinit_shared_sha256: &'static str, leanexport_sha256: &'static str, nanoda_sha256: &'static str, con_ron_sha256: &'static str, leanchecker_paranoid_sha256: &'static str }

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfDisclosure {
    schema: &'static str, crate_name: &'static str, crate_version: &'static str, forbid_unsafe_code: bool, zero_compiler_deps: bool,
    allowed_dependencies: [&'static str; 7], forbidden_dependencies: [&'static str; 4], pinned_trust_model: &'static str, pinned_receipt_schema: &'static str,
    pinned_manifest_schema: &'static str, pinned_lms_algorithm: &'static str, pinned_lms_typecode: u32, pinned_lmots_typecode: u32,
    pinned_lms_signature_kind: &'static str, pinned_nanoda_stack_size_bytes: u64, permitted_axioms: [&'static str; 3],
    pinned_toolchain: PinnedToolchainDisclosure, pinned_option_b_store_world_closure_id: &'static str, pinned_option_b_store_world_closure_blake3: String,
}
impl SelfDisclosure {
    wc_getters!(copy forbid_unsafe_code: bool; copy zero_compiler_deps: bool; copy pinned_nanoda_stack_size_bytes: u64; copy pinned_lms_algorithm: &'static str;);
    pub const fn pinned_lean_binary_sha256(&self) -> &'static str { self.pinned_toolchain.lean_binary_sha256 }
}

pub fn self_disclosure() -> SelfDisclosure {
    let sw = OptionBPinnedBaseClosure::compiled_in_store_world();
    SelfDisclosure {
        schema: SELF_DISCLOSURE_SCHEMA, crate_name: "noble-witness-check", crate_version: env!("CARGO_PKG_VERSION"), forbid_unsafe_code: true, zero_compiler_deps: true,
        allowed_dependencies: ["noble-pcc", "noble-pcc-elf-core", "noble-ssa-ast", "noble-verify-core", "blake3", "serde", "serde_json"],
        forbidden_dependencies: ["noble-lower", "noble-research", "noble-pcc-legacy", "noble-embed"],
        pinned_trust_model: RELEASE_TRUST_MODEL, pinned_receipt_schema: RELEASE_RECEIPT_SCHEMA, pinned_manifest_schema: SPEC_PROFILE_MANIFEST_SCHEMA,
        pinned_lms_algorithm: LMS_ALGORITHM_LABEL, pinned_lms_typecode: LMS_SHAKE_M32_H5, pinned_lmots_typecode: LMOTS_SHAKE_N32_W8,
        pinned_lms_signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, pinned_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES, permitted_axioms: RELEASE_PERMITTED_AXIOMS,
        pinned_toolchain: PinnedToolchainDisclosure { lean_435_store_prefix: PINNED_LEAN_435_STORE_PREFIX, lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256, libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256, libinit_shared_sha256: PINNED_LIBINIT_SHARED_435_SHA256, leanexport_sha256: PINNED_LEANEXPORT_435_SHA256, nanoda_sha256: PINNED_NANODA_435_SHA256, con_ron_sha256: PINNED_CON_RON_435_SHA256, leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256 },
        pinned_option_b_store_world_closure_id: sw.closure_id(), pinned_option_b_store_world_closure_blake3: encode_hex(&sw.closure_blake3()),
    }
}
