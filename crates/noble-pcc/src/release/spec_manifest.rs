#![forbid(unsafe_code)]
//! Data-Driven, 100% BLAKE3 Hash-Addressed LMS-Signed `SpecProfileManifest`.

use std::collections::{BTreeMap, BTreeSet};

pub use noble_ssa_ast::SwImportId;
use serde::{Deserialize, Serialize};

use crate::pqc_lms::{
    canonical_spec_manifest_signing_message, decode_hex, encode_hex, verify_lms_signature,
    LmsPublicKey, LmsSignature, VerifiedLmsSignature, E_LMS_ROOT_MISMATCH,
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};
use crate::strict_json::{parse_strict_json_object, StrictJsonError};

use super::custody::ReleaseDenial;

pub const SPEC_PROFILE_MANIFEST_SCHEMA: &str = "noble-pcc-spec-profile-manifest/v1";
pub const SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN: &str = "noble-spec-profile-manifest-digest/v1";
pub const MAX_MANIFEST_SW_IMPORTS: usize = 256;

pub const E_MANIFEST_DUPLICATE_JSON_KEY: &str = "E_MANIFEST_DUPLICATE_JSON_KEY";
pub const E_MANIFEST_UNKNOWN_JSON_FIELD: &str = "E_MANIFEST_UNKNOWN_JSON_FIELD";
pub const E_MANIFEST_INVALID_JSON: &str = "E_MANIFEST_INVALID_JSON";
pub const E_MANIFEST_SCHEMA_MISMATCH: &str = "E_MANIFEST_SCHEMA_MISMATCH";
pub const E_MANIFEST_SIGNATURE_KIND_MISMATCH: &str = "E_MANIFEST_SIGNATURE_KIND_MISMATCH";
pub const E_MANIFEST_INVALID_HEX: &str = "E_MANIFEST_INVALID_HEX";
pub const E_MANIFEST_SW_IMPORT_DUPLICATE: &str = "E_MANIFEST_SW_IMPORT_DUPLICATE";
pub const E_MANIFEST_TOO_MANY_SW_IMPORTS: &str = "E_MANIFEST_TOO_MANY_SW_IMPORTS";
pub const E_MANIFEST_SW_IMPORT_UNRESOLVED: &str = "E_MANIFEST_SW_IMPORT_UNRESOLVED";
pub const E_MANIFEST_DIGEST_MISMATCH: &str = "E_MANIFEST_DIGEST_MISMATCH";
pub const E_MANIFEST_SIGNATURE_MALFORMED: &str = "E_MANIFEST_SIGNATURE_MALFORMED";
pub const E_MANIFEST_SIGNATURE_INVALID: &str = "E_MANIFEST_SIGNATURE_INVALID";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct HardeningPolicy {
    pub require_pku_no_wrpkru: bool,
    pub require_constant_time: bool,
    pub require_zero_indirect_gadgets: bool,
    pub require_spectre_v1_slh: bool,
    pub require_w_xor_x: bool,
}

impl HardeningPolicy {
    pub const fn strict_all() -> Self {
        Self { require_pku_no_wrpkru: true, require_constant_time: true, require_zero_indirect_gadgets: true, require_spectre_v1_slh: true, require_w_xor_x: true }
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { require_pku_no_wrpkru, require_constant_time, require_zero_indirect_gadgets, require_spectre_v1_slh, require_w_xor_x } = *self;
        h.update(&[u8::from(require_pku_no_wrpkru), u8::from(require_constant_time), u8::from(require_zero_indirect_gadgets), u8::from(require_spectre_v1_slh), u8::from(require_w_xor_x)]);
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestDisplayMetadata { pub label: Option<String>, pub notes: Option<String> }

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedSpecProfileManifest {
    pub schema: String, pub spec_id: String, pub contract_id: String, pub abi_id: String,
    pub semantics_closure_blake3: String, pub target_theorem_ast_blake3: String,
    pub allowed_sw_imports: Vec<String>, pub max_stack_bytes: u64, pub max_unverified_rx_bytes: u64,
    pub hardening_policy: HardeningPolicy, pub manifest_blake3: String, pub signature_kind: String,
    pub lms_signature_hex: String, pub display_metadata: Option<ManifestDisplayMetadata>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecProfileIdentityInput {
    pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32],
    pub semantics_closure_blake3: [u8; 32], pub target_theorem_ast_blake3: [u8; 32],
    pub allowed_sw_imports: Vec<[u8; 32]>, pub max_stack_bytes: u64,
    pub max_unverified_rx_bytes: u64, pub hardening_policy: HardeningPolicy,
}

pub fn compute_spec_profile_manifest_blake3(input: &SpecProfileIdentityInput) -> [u8; 32] {
    let SpecProfileIdentityInput {
        spec_id, contract_id, abi_id, semantics_closure_blake3, target_theorem_ast_blake3,
        ref allowed_sw_imports, max_stack_bytes, max_unverified_rx_bytes, hardening_policy,
    } = *input;
    let mut sorted = allowed_sw_imports.clone();
    sorted.sort_unstable();
    let mut h = blake3::Hasher::new();
    h.update(SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN.as_bytes()); h.update(&[0u8]);
    for b in [&spec_id, &contract_id, &abi_id, &semantics_closure_blake3, &target_theorem_ast_blake3] {
        h.update(b); h.update(&[0u8]);
    }
    h.update(&(sorted.len() as u64).to_le_bytes());
    for imp in &sorted { h.update(imp); }
    h.update(&[0u8]);
    h.update(&max_stack_bytes.to_le_bytes()); h.update(&max_unverified_rx_bytes.to_le_bytes());
    h.update(&[0u8]);
    hardening_policy.hash_into(&mut h);
    *h.finalize().as_bytes()
}

fn serialize_sw_import_ids<S: serde::Serializer>(ids: &[SwImportId], s: S) -> Result<S::Ok, S::Error> {
    use serde::ser::SerializeSeq as _;
    let mut seq = s.serialize_seq(Some(ids.len()))?;
    for id in ids { seq.serialize_element(&id.to_hex())?; }
    seq.end()
}

/// Cryptographically authenticated `SpecProfileManifest` witness (`Serialize` ONLY, private fields).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedSpecProfileManifest {
    schema: String, manifest_blake3: String, spec_id: String, contract_id: String, abi_id: String,
    semantics_closure_blake3: String, target_theorem_ast_blake3: String,
    #[serde(serialize_with = "serialize_sw_import_ids")]
    allowed_sw_imports: Vec<SwImportId>,
    max_stack_bytes: u64, max_unverified_rx_bytes: u64, hardening_policy: HardeningPolicy,
    lms_signature: VerifiedLmsSignature,
    #[serde(skip)] manifest_blake3_bytes: [u8; 32],
    #[serde(skip)] spec_id_bytes: [u8; 32],
    #[serde(skip)] contract_id_bytes: [u8; 32],
    #[serde(skip)] abi_id_bytes: [u8; 32],
    #[serde(skip)] semantics_closure_blake3_bytes: [u8; 32],
    #[serde(skip)] target_theorem_ast_blake3_bytes: [u8; 32],
}

impl VerifiedSpecProfileManifest {
    pub fn schema(&self) -> &str { &self.schema }
    pub fn manifest_blake3(&self) -> &[u8; 32] { &self.manifest_blake3_bytes }
    pub fn manifest_blake3_hex(&self) -> &str { &self.manifest_blake3 }
    pub fn spec_id(&self) -> &[u8; 32] { &self.spec_id_bytes }
    pub fn contract_id(&self) -> &[u8; 32] { &self.contract_id_bytes }
    pub fn abi_id(&self) -> &[u8; 32] { &self.abi_id_bytes }
    pub fn semantics_closure_blake3(&self) -> &[u8; 32] { &self.semantics_closure_blake3_bytes }
    pub fn target_theorem_ast_blake3(&self) -> &[u8; 32] { &self.target_theorem_ast_blake3_bytes }
    pub fn allowed_sw_imports(&self) -> &[SwImportId] { &self.allowed_sw_imports }
    pub const fn max_stack_bytes(&self) -> u64 { self.max_stack_bytes }
    pub const fn max_unverified_rx_bytes(&self) -> u64 { self.max_unverified_rx_bytes }
    pub const fn hardening_policy(&self) -> HardeningPolicy { self.hardening_policy }
    pub fn lms_signature(&self) -> &VerifiedLmsSignature { &self.lms_signature }
}

fn decode_strict_lower_hex_32(hex: &str, field: &str) -> Result<[u8; 32], ReleaseDenial> {
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(ReleaseDenial::new(E_MANIFEST_INVALID_HEX, format!("manifest `{field}` must be 64 lowercase hex chars")));
    }
    let raw = decode_hex(hex).map_err(|e| ReleaseDenial::new(E_MANIFEST_INVALID_HEX, format!("manifest `{field}` hex decode: {e}")))?;
    raw.try_into().map_err(|_| ReleaseDenial::new(E_MANIFEST_INVALID_HEX, format!("manifest `{field}` expected 32 bytes")))
}

pub fn parse_untrusted_spec_profile_manifest_json(raw_json: &str) -> Result<UntrustedSpecProfileManifest, ReleaseDenial> {
    let val = parse_strict_json_object(raw_json).map_err(|err| match err {
        StrictJsonError::DuplicateKey(k) => ReleaseDenial::new(E_MANIFEST_DUPLICATE_JSON_KEY, format!("duplicate key `{k}` in manifest JSON")),
        StrictJsonError::NonObjectRoot => ReleaseDenial::new(E_MANIFEST_INVALID_JSON, "manifest JSON root must be an object"),
        StrictJsonError::Syntax(m) => ReleaseDenial::new(E_MANIFEST_INVALID_JSON, format!("manifest JSON syntax error: {m}")),
    })?;
    serde_json::from_value(val).map_err(|e| {
        let msg = e.to_string();
        ReleaseDenial::new(if msg.contains("unknown field") { E_MANIFEST_UNKNOWN_JSON_FIELD } else { E_MANIFEST_INVALID_JSON }, format!("manifest JSON decode error: {msg}"))
    })
}

pub fn verify_spec_profile_manifest_json(raw_json: &str, pubkey: &LmsPublicKey, resolved_sw_imports: &[SwImportId]) -> Result<VerifiedSpecProfileManifest, ReleaseDenial> {
    verify_spec_profile_manifest(&parse_untrusted_spec_profile_manifest_json(raw_json)?, pubkey, resolved_sw_imports)
}

pub fn verify_spec_profile_manifest(
    untrusted: &UntrustedSpecProfileManifest, pubkey: &LmsPublicKey, resolved_sw_imports: &[SwImportId],
) -> Result<VerifiedSpecProfileManifest, ReleaseDenial> {
    let UntrustedSpecProfileManifest {
        ref schema, ref spec_id, ref contract_id, ref abi_id, ref semantics_closure_blake3,
        ref target_theorem_ast_blake3, ref allowed_sw_imports, max_stack_bytes, max_unverified_rx_bytes,
        hardening_policy, ref manifest_blake3, ref signature_kind, ref lms_signature_hex, display_metadata: _,
    } = *untrusted;

    if schema != SPEC_PROFILE_MANIFEST_SCHEMA { return Err(ReleaseDenial::new(E_MANIFEST_SCHEMA_MISMATCH, format!("unexpected schema `{schema}`"))); }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND { return Err(ReleaseDenial::new(E_MANIFEST_SIGNATURE_KIND_MISMATCH, format!("unexpected signature_kind `{signature_kind}`"))); }
    if allowed_sw_imports.len() > MAX_MANIFEST_SW_IMPORTS { return Err(ReleaseDenial::new(E_MANIFEST_TOO_MANY_SW_IMPORTS, format!("allowed_sw_imports count {} > {MAX_MANIFEST_SW_IMPORTS}", allowed_sw_imports.len()))); }

    let spec_id_bytes = decode_strict_lower_hex_32(spec_id, "spec_id")?;
    let contract_id_bytes = decode_strict_lower_hex_32(contract_id, "contract_id")?;
    let abi_id_bytes = decode_strict_lower_hex_32(abi_id, "abi_id")?;
    let semantics_closure_bytes = decode_strict_lower_hex_32(semantics_closure_blake3, "semantics_closure_blake3")?;
    let target_theorem_ast_bytes = decode_strict_lower_hex_32(target_theorem_ast_blake3, "target_theorem_ast_blake3")?;
    let claimed_manifest_bytes = decode_strict_lower_hex_32(manifest_blake3, "manifest_blake3")?;

    let (mut import_set, mut import_list) = (BTreeSet::new(), Vec::with_capacity(allowed_sw_imports.len()));
    for (idx, imp_hex) in allowed_sw_imports.iter().enumerate() {
        let raw = decode_strict_lower_hex_32(imp_hex, &format!("allowed_sw_imports[{idx}]"))?;
        if !import_set.insert(raw) { return Err(ReleaseDenial::new(E_MANIFEST_SW_IMPORT_DUPLICATE, format!("duplicate SwImportId `{imp_hex}`"))); }
        import_list.push(raw);
    }
    import_list.sort_unstable();

    let recomputed = compute_spec_profile_manifest_blake3(&SpecProfileIdentityInput {
        spec_id: spec_id_bytes, contract_id: contract_id_bytes, abi_id: abi_id_bytes,
        semantics_closure_blake3: semantics_closure_bytes, target_theorem_ast_blake3: target_theorem_ast_bytes,
        allowed_sw_imports: import_list.clone(), max_stack_bytes, max_unverified_rx_bytes, hardening_policy,
    });
    if recomputed != claimed_manifest_bytes {
        return Err(ReleaseDenial::new(E_MANIFEST_DIGEST_MISMATCH, format!("manifest_blake3 `{manifest_blake3}` != `{}`", encode_hex(&recomputed))));
    }
    let sig = LmsSignature::from_hex(lms_signature_hex).map_err(|e| ReleaseDenial::new(E_MANIFEST_SIGNATURE_MALFORMED, format!("invalid LMS sig: {e}")))?;
    let msg = canonical_spec_manifest_signing_message(&recomputed, &spec_id_bytes, &contract_id_bytes, &abi_id_bytes);
    let lms_signature = verify_lms_signature(pubkey, &sig, &msg).map_err(|e| {
        ReleaseDenial::new(if e.code == E_LMS_ROOT_MISMATCH { E_MANIFEST_SIGNATURE_INVALID } else { E_MANIFEST_SIGNATURE_MALFORMED }, format!("LMS verify failed: {e}"))
    })?;
    let catalog: BTreeMap<[u8; 32], SwImportId> = resolved_sw_imports.iter().map(|&id| (*id.as_bytes(), id)).collect();
    let mut verified_imports = Vec::with_capacity(import_list.len());
    for raw in &import_list {
        let Some(&res) = catalog.get(raw) else {
            return Err(ReleaseDenial::new(E_MANIFEST_SW_IMPORT_UNRESOLVED, format!("SwImportId `{}` absent from catalog", encode_hex(raw))));
        };
        verified_imports.push(res);
    }
    Ok(VerifiedSpecProfileManifest {
        schema: schema.clone(), manifest_blake3: encode_hex(&recomputed), spec_id: encode_hex(&spec_id_bytes),
        contract_id: encode_hex(&contract_id_bytes), abi_id: encode_hex(&abi_id_bytes),
        semantics_closure_blake3: encode_hex(&semantics_closure_bytes), target_theorem_ast_blake3: encode_hex(&target_theorem_ast_bytes),
        allowed_sw_imports: verified_imports, max_stack_bytes, max_unverified_rx_bytes, hardening_policy, lms_signature,
        manifest_blake3_bytes: recomputed, spec_id_bytes, contract_id_bytes, abi_id_bytes,
        semantics_closure_blake3_bytes: semantics_closure_bytes, target_theorem_ast_blake3_bytes: target_theorem_ast_bytes,
    })
}
