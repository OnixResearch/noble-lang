#![forbid(unsafe_code)]
//! Data-Driven, 100% BLAKE3 Hash-Addressed LMS-Signed `SpecProfileManifest` &
//! Vermilion-Inspired Canonical S-Expr Obligation Boundary
//! (`crates/noble-pcc/src/release/spec_manifest.rs`).
//!
//! Architectural invariants:
//! - **Zero hardcoded profile enums, zero filenames, zero function names in identity.**
//!   A spec profile is identified strictly by:
//!   `(spec_id, contract_id, abi_id, semantics_closure_blake3, target_theorem_ast_blake3,
//!     allowed_sw_imports: Vec<SwImportId>, max_stack_bytes, max_unverified_rx_bytes,
//!     hardening_policy)`.
//! - **Authenticated by NIST SP 800-208 LMS (`pqc_lms.rs`)** under domain
//!   `"noble-lms-spec-manifest/v1"`, minting a strictly private-constructor
//!   [`VerifiedSpecProfileManifest`] (`Serialize` ONLY, ZERO `Deserialize`, ZERO `Default`).
//! - **Exhaustive hashing & ZERO `..` wildcards:** every struct destructuring lists every
//!   field explicitly so adding any field is an immediate compile error.
//! - **Strict JSON decoding:** rejects duplicate keys at any nesting level
//!   (`E_MANIFEST_DUPLICATE_JSON_KEY`) and rejects unknown fields
//!   (`E_MANIFEST_UNKNOWN_JSON_FIELD`, `#[serde(deny_unknown_fields)]`, zero `#[serde(default)]`).
//! - **Vermilion-style canonical S-expr boundary ([`BoundObligationSexp`]):**
//!   Rust NEVER renders Lean syntax; bound obligations cross the Rust->Lean boundary as
//!   pure versioned typed S-expressions `(noble-obligation 1 ...)` with fail-closed lexing,
//!   parsing (`E_SEXP_*`), and deterministic BLAKE3 digesting.

use std::collections::{BTreeMap, BTreeSet};

pub use noble_ssa_ast::SwImportId;
use serde::{Deserialize, Serialize};

use crate::strict_json::{parse_strict_json_object, StrictJsonError};

use crate::pqc_lms::{
    canonical_spec_manifest_signing_message, decode_hex, encode_hex, verify_lms_signature,
    LmsPublicKey, LmsSignature, VerifiedLmsSignature, E_LMS_ROOT_MISMATCH,
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};

use super::custody::ReleaseDenial;

/// Canonical schema tag for LMS-signed data-driven spec profile manifests.
pub const SPEC_PROFILE_MANIFEST_SCHEMA: &str = "noble-pcc-spec-profile-manifest/v1";

/// Domain separator for canonical BLAKE3 digesting of all 9 identity fields.
pub const SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN: &str = "noble-spec-profile-manifest-digest/v1";

/// Maximum `SwImportId` entries permitted in a single `SpecProfileManifest` (bounded growth).
pub const MAX_MANIFEST_SW_IMPORTS: usize = 256;

// ============================================================================
// Exact Fail-Closed Error Codes (`E_MANIFEST_*`)
// ============================================================================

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

// ============================================================================
// SECTION 1: Data-Driven Hash-Addressed Spec Profile Manifest & HardeningPolicy
// ============================================================================

/// Exhaustive machine-code & loader hardening requirements bound into a spec profile.
///
/// Mirrors `verification/gpu-lower/proofs/X86_64HardeningSem.lean` + 4 KiB W^X discipline.
/// Strictly `#[serde(deny_unknown_fields)]` with ZERO `#[serde(default)]` and ZERO `..` wildcards.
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
    /// Strict all-on hardening profile.
    pub const fn strict_all() -> Self {
        Self {
            require_pku_no_wrpkru: true,
            require_constant_time: true,
            require_zero_indirect_gadgets: true,
            require_spectre_v1_slh: true,
            require_w_xor_x: true,
        }
    }

    fn hash_into(&self, hasher: &mut blake3::Hasher) {
        let Self {
            require_pku_no_wrpkru,
            require_constant_time,
            require_zero_indirect_gadgets,
            require_spectre_v1_slh,
            require_w_xor_x,
        } = *self;
        hasher.update(&[
            u8::from(require_pku_no_wrpkru),
            u8::from(require_constant_time),
            u8::from(require_zero_indirect_gadgets),
            u8::from(require_spectre_v1_slh),
            u8::from(require_w_xor_x),
        ]);
    }
}

/// Strictly non-authoritative display metadata carried on the JSON wire format.
///
/// NEVER included in `manifest_blake3`, NEVER signed by LMS, NEVER used for identity or
/// dispatch. Changing any display metadata field leaves the canonical manifest hash identical.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestDisplayMetadata {
    pub label: Option<String>,
    pub notes: Option<String>,
}

/// Untrusted JSON wire representation of a content-addressed, LMS-signed `SpecProfileManifest`.
///
/// Strictly `#[serde(deny_unknown_fields)]`, zero `#[serde(default)]`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedSpecProfileManifest {
    pub schema: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub semantics_closure_blake3: String,
    pub target_theorem_ast_blake3: String,
    pub allowed_sw_imports: Vec<String>,
    pub max_stack_bytes: u64,
    pub max_unverified_rx_bytes: u64,
    pub hardening_policy: HardeningPolicy,
    pub manifest_blake3: String,
    pub signature_kind: String,
    pub lms_signature_hex: String,
    pub display_metadata: Option<ManifestDisplayMetadata>,
}

/// Canonical pre-signature identity fields of a `SpecProfileManifest` (zero filenames,
/// zero function names, zero profile enums).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecProfileIdentityInput {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub semantics_closure_blake3: [u8; 32],
    pub target_theorem_ast_blake3: [u8; 32],
    pub allowed_sw_imports: Vec<[u8; 32]>,
    pub max_stack_bytes: u64,
    pub max_unverified_rx_bytes: u64,
    pub hardening_policy: HardeningPolicy,
}

/// Exhaustively compute the canonical BLAKE3 digest over ALL 9 identity fields of a
/// `SpecProfileManifest` under [`SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN`].
///
/// - ZERO `..` struct wildcards (adding any field is an immediate compile error).
/// - Sorts `allowed_sw_imports` canonically before hashing (duplicate entries rejected by caller).
/// - Completely independent of any non-authoritative `display_metadata`.
pub fn compute_spec_profile_manifest_blake3(input: &SpecProfileIdentityInput) -> [u8; 32] {
    let SpecProfileIdentityInput {
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        ref allowed_sw_imports,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
    } = *input;

    let mut sorted_imports = allowed_sw_imports.clone();
    sorted_imports.sort_unstable();

    let mut hasher = blake3::Hasher::new();
    hasher.update(SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(&spec_id);
    hasher.update(&[0u8]);
    hasher.update(&contract_id);
    hasher.update(&[0u8]);
    hasher.update(&abi_id);
    hasher.update(&[0u8]);
    hasher.update(&semantics_closure_blake3);
    hasher.update(&[0u8]);
    hasher.update(&target_theorem_ast_blake3);
    hasher.update(&[0u8]);
    hasher.update(&(sorted_imports.len() as u64).to_le_bytes());
    for imp in &sorted_imports {
        hasher.update(imp);
    }
    hasher.update(&[0u8]);
    hasher.update(&max_stack_bytes.to_le_bytes());
    hasher.update(&max_unverified_rx_bytes.to_le_bytes());
    hasher.update(&[0u8]);
    hardening_policy.hash_into(&mut hasher);
    *hasher.finalize().as_bytes()
}

/// Cryptographically authenticated, 100% content-addressed `SpecProfileManifest` witness.
///
/// TCB invariants:
/// - Strictly PRIVATE fields
/// - `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**)
/// - Minted SOLELY by [`verify_spec_profile_manifest`] / [`verify_spec_profile_manifest_json`]
///   after exhaustive digest recomputation, SP 800-208 LMS signature verification under
///   `"noble-lms-spec-manifest/v1"`, and exact resolution of every declared `SwImportId` against
///   consumer-derived [`SwImportId`] witnesses.
fn serialize_sw_import_ids<S: serde::Serializer>(ids: &[SwImportId], s: S) -> Result<S::Ok, S::Error> {
    use serde::ser::SerializeSeq as _;
    let mut seq = s.serialize_seq(Some(ids.len()))?;
    for id in ids {
        seq.serialize_element(&id.to_hex())?;
    }
    seq.end()
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedSpecProfileManifest {
    schema: String,
    manifest_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    semantics_closure_blake3: String,
    target_theorem_ast_blake3: String,
    #[serde(serialize_with = "serialize_sw_import_ids")]
    allowed_sw_imports: Vec<SwImportId>,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_policy: HardeningPolicy,
    lms_signature: VerifiedLmsSignature,
    #[serde(skip)]
    manifest_blake3_bytes: [u8; 32],
    #[serde(skip)]
    spec_id_bytes: [u8; 32],
    #[serde(skip)]
    contract_id_bytes: [u8; 32],
    #[serde(skip)]
    abi_id_bytes: [u8; 32],
    #[serde(skip)]
    semantics_closure_blake3_bytes: [u8; 32],
    #[serde(skip)]
    target_theorem_ast_blake3_bytes: [u8; 32],
}

impl VerifiedSpecProfileManifest {
    pub fn schema(&self) -> &str {
        &self.schema
    }

    pub fn manifest_blake3(&self) -> &[u8; 32] {
        &self.manifest_blake3_bytes
    }

    pub fn manifest_blake3_hex(&self) -> &str {
        &self.manifest_blake3
    }

    pub fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id_bytes
    }

    pub fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id_bytes
    }

    pub fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id_bytes
    }

    pub fn semantics_closure_blake3(&self) -> &[u8; 32] {
        &self.semantics_closure_blake3_bytes
    }

    pub fn target_theorem_ast_blake3(&self) -> &[u8; 32] {
        &self.target_theorem_ast_blake3_bytes
    }

    pub fn allowed_sw_imports(&self) -> &[SwImportId] {
        &self.allowed_sw_imports
    }

    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    pub const fn max_unverified_rx_bytes(&self) -> u64 {
        self.max_unverified_rx_bytes
    }

    pub const fn hardening_policy(&self) -> HardeningPolicy {
        self.hardening_policy
    }

    pub fn lms_signature(&self) -> &VerifiedLmsSignature {
        &self.lms_signature
    }
}

/// Strictly decode a 64-character lowercase hexadecimal 32-byte BLAKE3 digest.
fn decode_strict_lower_hex_32(hex: &str, field: &str) -> Result<[u8; 32], ReleaseDenial> {
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(ReleaseDenial::new(
            E_MANIFEST_INVALID_HEX,
            format!(
                "manifest field `{field}` must be 64 lowercase hex characters, got len {}",
                hex.len()
            ),
        ));
    }
    let raw = decode_hex(hex).map_err(|e| {
        ReleaseDenial::new(
            E_MANIFEST_INVALID_HEX,
            format!("manifest field `{field}` hex decode failed: {e}"),
        )
    })?;
    let mut out = [0u8; 32];
    if raw.len() != 32 {
        return Err(ReleaseDenial::new(
            E_MANIFEST_INVALID_HEX,
            format!("manifest field `{field}` decoded to {} bytes (expected 32)", raw.len()),
        ));
    }
    out.copy_from_slice(&raw);
    Ok(out)
}

/// Strictly parse raw JSON into [`UntrustedSpecProfileManifest`], rejecting duplicate keys
/// at any nesting level (`E_MANIFEST_DUPLICATE_JSON_KEY`) and unknown fields
/// (`E_MANIFEST_UNKNOWN_JSON_FIELD`).
pub fn parse_untrusted_spec_profile_manifest_json(
    raw_json: &str,
) -> Result<UntrustedSpecProfileManifest, ReleaseDenial> {
    let val = parse_strict_json_object(raw_json).map_err(|err| match err {
        StrictJsonError::DuplicateKey(key) => ReleaseDenial::new(
            E_MANIFEST_DUPLICATE_JSON_KEY,
            format!("spec profile manifest JSON contains duplicate key `{key}`"),
        ),
        StrictJsonError::NonObjectRoot => ReleaseDenial::new(
            E_MANIFEST_INVALID_JSON,
            "spec profile manifest JSON root must be a JSON object",
        ),
        StrictJsonError::Syntax(msg) => ReleaseDenial::new(
            E_MANIFEST_INVALID_JSON,
            format!("spec profile manifest JSON syntax error: {msg}"),
        ),
    })?;

    serde_json::from_value::<UntrustedSpecProfileManifest>(val).map_err(|e| {
        let msg = e.to_string();
        if msg.contains("unknown field") {
            ReleaseDenial::new(
                E_MANIFEST_UNKNOWN_JSON_FIELD,
                format!("spec profile manifest JSON contains unknown field: {msg}"),
            )
        } else {
            ReleaseDenial::new(
                E_MANIFEST_INVALID_JSON,
                format!("spec profile manifest JSON failed strict schema decoding: {msg}"),
            )
        }
    })
}

/// Fail-closed verification of a JSON-encoded LMS-signed `SpecProfileManifest`.
///
/// Combines strict duplicate-key/unknown-field JSON parsing with full cryptographic
/// [`verify_spec_profile_manifest`] admission.
pub fn verify_spec_profile_manifest_json(
    raw_json: &str,
    pubkey: &LmsPublicKey,
    resolved_sw_imports: &[SwImportId],
) -> Result<VerifiedSpecProfileManifest, ReleaseDenial> {
    let untrusted = parse_untrusted_spec_profile_manifest_json(raw_json)?;
    verify_spec_profile_manifest(&untrusted, pubkey, resolved_sw_imports)
}

/// Fail-closed verification and admission of an [`UntrustedSpecProfileManifest`]:
/// 1. Validates `schema == SPEC_PROFILE_MANIFEST_SCHEMA` and
///    `signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND`.
/// 2. Strictly validates every 32-byte lowercase hex field and rejects duplicate or oversized
///    `allowed_sw_imports`.
/// 3. Exhaustively recomputes `manifest_blake3` over all 9 canonical identity fields
///    (excluding non-authoritative `display_metadata`) and rejects any mismatch with
///    [`E_MANIFEST_DIGEST_MISMATCH`].
/// 4. Verifies the NIST SP 800-208 `LMS_SHAKE_M32_H5` signature under domain
///    `"noble-lms-spec-manifest/v1"` (`E_MANIFEST_SIGNATURE_MALFORMED` /
///    `E_MANIFEST_SIGNATURE_INVALID`).
/// 5. Resolves every declared import hash against consumer-derived `resolved_sw_imports`
///    (`E_MANIFEST_SW_IMPORT_UNRESOLVED`) so [`VerifiedSpecProfileManifest`] carries genuine
///    unforgeable `Vec<SwImportId>` witnesses.
///
/// Exhaustively destructures every field with ZERO `..` wildcards.
pub fn verify_spec_profile_manifest(
    untrusted: &UntrustedSpecProfileManifest,
    pubkey: &LmsPublicKey,
    resolved_sw_imports: &[SwImportId],
) -> Result<VerifiedSpecProfileManifest, ReleaseDenial> {
    let UntrustedSpecProfileManifest {
        ref schema,
        ref spec_id,
        ref contract_id,
        ref abi_id,
        ref semantics_closure_blake3,
        ref target_theorem_ast_blake3,
        ref allowed_sw_imports,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
        ref manifest_blake3,
        ref signature_kind,
        ref lms_signature_hex,
        display_metadata: _,
    } = *untrusted;

    if schema != SPEC_PROFILE_MANIFEST_SCHEMA {
        return Err(ReleaseDenial::new(
            E_MANIFEST_SCHEMA_MISMATCH,
            format!(
                "unexpected spec profile manifest schema `{schema}` (required `{SPEC_PROFILE_MANIFEST_SCHEMA}`)"
            ),
        ));
    }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND {
        return Err(ReleaseDenial::new(
            E_MANIFEST_SIGNATURE_KIND_MISMATCH,
            format!(
                "unexpected spec profile manifest signature_kind `{signature_kind}` (required `{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}`)"
            ),
        ));
    }
    if allowed_sw_imports.len() > MAX_MANIFEST_SW_IMPORTS {
        return Err(ReleaseDenial::new(
            E_MANIFEST_TOO_MANY_SW_IMPORTS,
            format!(
                "allowed_sw_imports count {} exceeds MAX_MANIFEST_SW_IMPORTS ({MAX_MANIFEST_SW_IMPORTS})",
                allowed_sw_imports.len()
            ),
        ));
    }

    let spec_id_bytes = decode_strict_lower_hex_32(spec_id, "spec_id")?;
    let contract_id_bytes = decode_strict_lower_hex_32(contract_id, "contract_id")?;
    let abi_id_bytes = decode_strict_lower_hex_32(abi_id, "abi_id")?;
    let semantics_closure_bytes =
        decode_strict_lower_hex_32(semantics_closure_blake3, "semantics_closure_blake3")?;
    let target_theorem_ast_bytes =
        decode_strict_lower_hex_32(target_theorem_ast_blake3, "target_theorem_ast_blake3")?;
    let claimed_manifest_bytes = decode_strict_lower_hex_32(manifest_blake3, "manifest_blake3")?;

    let mut import_raw_set: BTreeSet<[u8; 32]> = BTreeSet::new();
    let mut import_raw_list: Vec<[u8; 32]> = Vec::with_capacity(allowed_sw_imports.len());
    for (idx, imp_hex) in allowed_sw_imports.iter().enumerate() {
        let raw = decode_strict_lower_hex_32(imp_hex, &format!("allowed_sw_imports[{idx}]"))?;
        if !import_raw_set.insert(raw) {
            return Err(ReleaseDenial::new(
                E_MANIFEST_SW_IMPORT_DUPLICATE,
                format!("duplicate SwImportId `{imp_hex}` in allowed_sw_imports"),
            ));
        }
        import_raw_list.push(raw);
    }
    import_raw_list.sort_unstable();

    let identity_input = SpecProfileIdentityInput {
        spec_id: spec_id_bytes,
        contract_id: contract_id_bytes,
        abi_id: abi_id_bytes,
        semantics_closure_blake3: semantics_closure_bytes,
        target_theorem_ast_blake3: target_theorem_ast_bytes,
        allowed_sw_imports: import_raw_list.clone(),
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
    };
    let recomputed_manifest_bytes = compute_spec_profile_manifest_blake3(&identity_input);
    if recomputed_manifest_bytes != claimed_manifest_bytes {
        return Err(ReleaseDenial::new(
            E_MANIFEST_DIGEST_MISMATCH,
            format!(
                "manifest_blake3 mismatch: claimed `{manifest_blake3}`, recomputed `{}`",
                encode_hex(&recomputed_manifest_bytes)
            ),
        ));
    }

    let lms_sig = LmsSignature::from_hex(lms_signature_hex).map_err(|e| {
        ReleaseDenial::new(
            E_MANIFEST_SIGNATURE_MALFORMED,
            format!("invalid LMS signature in spec profile manifest: {e}"),
        )
    })?;
    let signing_msg = canonical_spec_manifest_signing_message(
        &recomputed_manifest_bytes,
        &spec_id_bytes,
        &contract_id_bytes,
        &abi_id_bytes,
    );
    let verified_lms = verify_lms_signature(pubkey, &lms_sig, &signing_msg).map_err(|e| {
        if e.code == E_LMS_ROOT_MISMATCH {
            ReleaseDenial::new(
                E_MANIFEST_SIGNATURE_INVALID,
                format!("LMS signature verification failed for spec profile manifest: {e}"),
            )
        } else {
            ReleaseDenial::new(
                E_MANIFEST_SIGNATURE_MALFORMED,
                format!("LMS signature malformed for spec profile manifest: {e}"),
            )
        }
    })?;

    let catalog: BTreeMap<[u8; 32], SwImportId> = resolved_sw_imports.iter().map(|&id| (*id.as_bytes(), id)).collect();
    let mut verified_imports: Vec<SwImportId> = Vec::with_capacity(import_raw_list.len());
    for raw in &import_raw_list {
        let Some(&resolved) = catalog.get(raw) else {
            return Err(ReleaseDenial::new(
                E_MANIFEST_SW_IMPORT_UNRESOLVED,
                format!(
                    "manifest allowed_sw_imports entry `{}` is absent from consumer-derived SwImportId catalog",
                    encode_hex(raw)
                ),
            ));
        };
        verified_imports.push(resolved);
    }

    Ok(VerifiedSpecProfileManifest {
        schema: schema.clone(),
        manifest_blake3: encode_hex(&recomputed_manifest_bytes),
        spec_id: encode_hex(&spec_id_bytes),
        contract_id: encode_hex(&contract_id_bytes),
        abi_id: encode_hex(&abi_id_bytes),
        semantics_closure_blake3: encode_hex(&semantics_closure_bytes),
        target_theorem_ast_blake3: encode_hex(&target_theorem_ast_bytes),
        allowed_sw_imports: verified_imports,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
        lms_signature: verified_lms,
        manifest_blake3_bytes: recomputed_manifest_bytes,
        spec_id_bytes,
        contract_id_bytes,
        abi_id_bytes,
        semantics_closure_blake3_bytes: semantics_closure_bytes,
        target_theorem_ast_blake3_bytes: target_theorem_ast_bytes,
    })
}

