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
use std::fmt;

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

/// Version number for the Vermilion-style canonical S-expression obligation format.
pub const NOBLE_OBLIGATION_SEXP_VERSION: u32 = 1;

/// Domain separator for [`BoundObligationSexp::canonical_blake3`].
pub const BOUND_OBLIGATION_SEXP_DIGEST_DOMAIN: &str = "noble-bound-obligation-sexp/v1";

/// Domain separator for canonical [`ObligationExprSexp`] theorem expression digests.
pub const OBLIGATION_EXPR_SEXP_DIGEST_DOMAIN: &str = "noble-obligation-expr-sexp/v1";

/// Maximum S-expression nesting depth accepted by [`UntrustedObligationSexp::parse_canonical_sexp`].
pub const MAX_SEXP_DEPTH: usize = 64;

/// Maximum S-expression input byte length accepted by [`UntrustedObligationSexp::parse_canonical_sexp`].
pub const MAX_SEXP_INPUT_BYTES: usize = 4 * 1024 * 1024;

/// Maximum byte length of any single S-expression string/symbol/int token.
pub const MAX_SEXP_TOKEN_LEN: usize = 4096;

/// Maximum arguments in an `(app ...)` or `(and ...)` expression.
pub const MAX_SEXP_APP_ARGS: usize = 256;

/// Maximum S-expression token count accepted by [`UntrustedObligationSexp::parse_canonical_sexp`].
pub const MAX_SEXP_TOKENS: usize = 65_536;

/// Maximum obligation clauses accepted in a single [`BoundObligationSexp`].
pub const MAX_OBLIGATION_CLAUSES: usize = 256;

/// Starting depth for expression nodes inside `(noble-obligation 1 ... (clauses (theorem-target _ <expr>)))`
/// so `validate_expr`, `SexpCursor::parse_node`, and `decode_expr_node` share exact round-trip depth bounds.
const SEXP_EXPR_BASE_DEPTH: usize = 4;

// ============================================================================
// Exact Fail-Closed Error Codes (`E_MANIFEST_*` & `E_SEXP_*`)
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

pub const E_SEXP_EMPTY_INPUT: &str = "E_SEXP_EMPTY_INPUT";
pub const E_SEXP_UNTERMINATED_STRING: &str = "E_SEXP_UNTERMINATED_STRING";
pub const E_SEXP_INVALID_ESCAPE: &str = "E_SEXP_INVALID_ESCAPE";
pub const E_SEXP_UNEXPECTED_CHAR: &str = "E_SEXP_UNEXPECTED_CHAR";
pub const E_SEXP_UNEXPECTED_EOF: &str = "E_SEXP_UNEXPECTED_EOF";
pub const E_SEXP_UNBALANCED_PAREN: &str = "E_SEXP_UNBALANCED_PAREN";
pub const E_SEXP_TRAILING_TOKENS: &str = "E_SEXP_TRAILING_TOKENS";
pub const E_SEXP_DEPTH_EXCEEDED: &str = "E_SEXP_DEPTH_EXCEEDED";
pub const E_SEXP_TOKEN_LIMIT_EXCEEDED: &str = "E_SEXP_TOKEN_LIMIT_EXCEEDED";
pub const E_SEXP_UNKNOWN_HEAD: &str = "E_SEXP_UNKNOWN_HEAD";
pub const E_SEXP_UNSUPPORTED_VERSION: &str = "E_SEXP_UNSUPPORTED_VERSION";
pub const E_SEXP_INVALID_ARITY: &str = "E_SEXP_INVALID_ARITY";
pub const E_SEXP_INVALID_INTEGER: &str = "E_SEXP_INVALID_INTEGER";
pub const E_SEXP_INVALID_BOOL: &str = "E_SEXP_INVALID_BOOL";
pub const E_SEXP_INVALID_HEX: &str = "E_SEXP_INVALID_HEX";
pub const E_SEXP_INVALID_SYMBOL: &str = "E_SEXP_INVALID_SYMBOL";
pub const E_SEXP_DUPLICATE_IMPORT: &str = "E_SEXP_DUPLICATE_IMPORT";
pub const E_SEXP_LIMIT_EXCEEDED: &str = "E_SEXP_LIMIT_EXCEEDED";
pub const E_SEXP_MANIFEST_MISMATCH: &str = "E_SEXP_MANIFEST_MISMATCH";
pub const E_SEXP_CLAUSE_MISMATCH: &str = "E_SEXP_CLAUSE_MISMATCH";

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

// ============================================================================
// SECTION 2: Vermilion-Inspired Canonical S-Expr Obligation Boundary
// ============================================================================

/// Structured fail-closed error for [`BoundObligationSexp`] validation, lexing, and parsing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SexpError {
    pub code: &'static str,
    pub message: String,
}

impl SexpError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for SexpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for SexpError {}

/// Pure typed expression tree inside a [`BoundObligationSexp`] clause (zero Lean syntax strings).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum ObligationExprSexp {
    /// `(hash "<64-lower-hex>")`
    Hash([u8; 32]),
    /// `(nat <u64>)`
    Nat(u64),
    /// `(bool true|false)`
    Bool(bool),
    /// `(bvar <u64>)`
    BVar(u64),
    /// `(app <symbol> <args...>)`
    App {
        head: String,
        args: Vec<ObligationExprSexp>,
    },
    /// `(eq <lhs> <rhs>)`
    Eq {
        lhs: Box<ObligationExprSexp>,
        rhs: Box<ObligationExprSexp>,
    },
    /// `(le <lhs> <rhs>)`
    Le {
        lhs: Box<ObligationExprSexp>,
        rhs: Box<ObligationExprSexp>,
    },
    /// `(and <conjuncts...>)` (non-empty)
    And(Vec<ObligationExprSexp>),
}

/// Typed obligation clause carried inside a [`BoundObligationSexp`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum ObligationClauseSexp {
    /// `(artifact-bytes "<64-lower-hex>" <u64>)`
    ArtifactBytes {
        digest: [u8; 32],
        byte_len: u64,
    },
    /// `(stack-bound <u64>)`
    StackBound {
        max_bytes: u64,
    },
    /// `(unverified-rx-bound <u64>)`
    UnverifiedRxBound {
        max_bytes: u64,
    },
    /// `(import-binding "<64-lower-hex>" <u64>)`
    ImportBinding {
        sw_import_id: [u8; 32],
        callee_offset: u64,
    },
    /// `(theorem-target "<64-lower-hex>" <expr>)`
    TheoremTarget {
        ast_blake3: [u8; 32],
        expr: ObligationExprSexp,
    },
}

/// Unauthenticated S-expression parsed from untrusted wire text.
///
/// Cannot be used where a [`BoundObligationSexp`] is required until authenticated via
/// [`UntrustedObligationSexp::verify_against_manifest`] against an LMS-verified
/// [`VerifiedSpecProfileManifest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedObligationSexp {
    inner: BoundObligationSexp,
}

impl UntrustedObligationSexp {
    /// Fail-closed lexer and parser for canonical Vermilion-style `(noble-obligation 1 ...)`
    /// S-expressions. Produces an unauthenticated [`UntrustedObligationSexp`] that MUST be
    /// bound to a [`VerifiedSpecProfileManifest`] via [`Self::verify_against_manifest`].
    pub fn parse_canonical_sexp(input: &str) -> Result<Self, SexpError> {
        let tokens = tokenize_sexp(input)?;
        if tokens.is_empty() {
            return Err(SexpError::new(
                E_SEXP_EMPTY_INPUT,
                "canonical S-expr input is empty",
            ));
        }
        let mut cursor = SexpCursor { tokens: &tokens, pos: 0 };
        let root = cursor.parse_node(0)?;
        if cursor.pos < cursor.tokens.len() {
            return Err(SexpError::new(
                E_SEXP_TRAILING_TOKENS,
                format!(
                    "unexpected trailing token(s) after top-level S-expr at token index {}",
                    cursor.pos
                ),
            ));
        }
        Ok(Self {
            inner: decode_bound_obligation_root(&root)?,
        })
    }

    /// Authenticate this untrusted parsed obligation against an LMS-verified
    /// [`VerifiedSpecProfileManifest`], checking exhaustive field equality, manifest digest,
    /// and all clause-vs-header invariants with ZERO `..` wildcards.
    pub fn verify_against_manifest(
        self,
        manifest: &VerifiedSpecProfileManifest,
    ) -> Result<BoundObligationSexp, SexpError> {
        let BoundObligationSexp {
            version,
            manifest_blake3,
            spec_id,
            contract_id,
            abi_id,
            semantics_closure_blake3,
            target_theorem_ast_blake3,
            artifact_blake3: _,
            ref allowed_sw_imports,
            max_stack_bytes,
            max_unverified_rx_bytes,
            hardening_policy,
            clauses: _,
        } = self.inner;
        let mut manifest_imports: Vec<[u8; 32]> = manifest
            .allowed_sw_imports()
            .iter()
            .map(|id| *id.as_bytes())
            .collect();
        manifest_imports.sort_unstable();
        if version != NOBLE_OBLIGATION_SEXP_VERSION
            || manifest_blake3 != *manifest.manifest_blake3()
            || spec_id != *manifest.spec_id()
            || contract_id != *manifest.contract_id()
            || abi_id != *manifest.abi_id()
            || semantics_closure_blake3 != *manifest.semantics_closure_blake3()
            || target_theorem_ast_blake3 != *manifest.target_theorem_ast_blake3()
            || allowed_sw_imports != &manifest_imports
            || max_stack_bytes != manifest.max_stack_bytes()
            || max_unverified_rx_bytes != manifest.max_unverified_rx_bytes()
            || hardening_policy != manifest.hardening_policy()
        {
            return Err(SexpError::new(
                E_SEXP_MANIFEST_MISMATCH,
                "untrusted S-expr obligation header does not match verified LMS SpecProfileManifest",
            ));
        }
        validate_obligation_consistency(&self.inner)?;
        Ok(self.inner)
    }
}

/// Vermilion-style pure typed S-expression representation of a content-addressed bound
/// verification obligation (`(noble-obligation 1 ...)`).
///
/// Strictly private-constructor authenticated witness: minted ONLY via
/// [`BoundObligationSexp::from_verified_manifest`] or
/// [`BoundObligationSexp::parse_and_verify_against_manifest`] (requiring an LMS-verified
/// [`VerifiedSpecProfileManifest`]).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundObligationSexp {
    version: u32,
    manifest_blake3: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    semantics_closure_blake3: [u8; 32],
    target_theorem_ast_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    allowed_sw_imports: Vec<[u8; 32]>,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_policy: HardeningPolicy,
    clauses: Vec<ObligationClauseSexp>,
}

fn is_valid_sexp_symbol(sym: &str) -> bool {
    let bytes = sym.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    let first = bytes[0];
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
}

fn validate_expr(expr: &ObligationExprSexp, depth: usize) -> Result<(), SexpError> {
    if depth > MAX_SEXP_DEPTH {
        return Err(SexpError::new(
            E_SEXP_DEPTH_EXCEEDED,
            format!("obligation S-expr depth exceeded MAX_SEXP_DEPTH ({MAX_SEXP_DEPTH})"),
        ));
    }
    match expr {
        ObligationExprSexp::Hash(_)
        | ObligationExprSexp::Nat(_)
        | ObligationExprSexp::Bool(_)
        | ObligationExprSexp::BVar(_) => Ok(()),
        ObligationExprSexp::App { head, args } => {
            if !is_valid_sexp_symbol(head) {
                return Err(SexpError::new(
                    E_SEXP_INVALID_SYMBOL,
                    format!("invalid S-expr app head symbol `{head}`"),
                ));
            }
            if args.len() > MAX_SEXP_APP_ARGS {
                return Err(SexpError::new(
                    E_SEXP_LIMIT_EXCEEDED,
                    format!("`app` arg count {} exceeds MAX_SEXP_APP_ARGS ({MAX_SEXP_APP_ARGS})", args.len()),
                ));
            }
            for arg in args {
                validate_expr(arg, depth.saturating_add(1))?;
            }
            Ok(())
        }
        ObligationExprSexp::Eq { lhs, rhs } | ObligationExprSexp::Le { lhs, rhs } => {
            validate_expr(lhs, depth.saturating_add(1))?;
            validate_expr(rhs, depth.saturating_add(1))
        }
        ObligationExprSexp::And(items) => {
            if items.is_empty() {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`and` S-expr requires at least one conjunct",
                ));
            }
            if items.len() > MAX_SEXP_APP_ARGS {
                return Err(SexpError::new(
                    E_SEXP_LIMIT_EXCEEDED,
                    format!("`and` conjunct count {} exceeds MAX_SEXP_APP_ARGS ({MAX_SEXP_APP_ARGS})", items.len()),
                ));
            }
            for item in items {
                validate_expr(item, depth.saturating_add(1))?;
            }
            Ok(())
        }
    }
}

fn validate_clause(clause: &ObligationClauseSexp) -> Result<(), SexpError> {
    match clause {
        ObligationClauseSexp::ArtifactBytes {
            digest: _,
            byte_len: _,
        }
        | ObligationClauseSexp::StackBound { max_bytes: _ }
        | ObligationClauseSexp::UnverifiedRxBound { max_bytes: _ }
        | ObligationClauseSexp::ImportBinding {
            sw_import_id: _,
            callee_offset: _,
        } => Ok(()),
        ObligationClauseSexp::TheoremTarget {
            ast_blake3: _,
            expr,
        } => validate_expr(expr, SEXP_EXPR_BASE_DEPTH),
    }
}

/// Canonical digest over the exact typed theorem expression carried by an obligation clause.
pub fn compute_obligation_expr_blake3(expr: &ObligationExprSexp) -> [u8; 32] {
    let mut canonical = String::new();
    write_expr_sexp(&mut canonical, expr);
    let mut hasher = blake3::Hasher::new();
    hasher.update(OBLIGATION_EXPR_SEXP_DIGEST_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(canonical.as_bytes());
    *hasher.finalize().as_bytes()
}

fn validate_obligation_consistency(ob: &BoundObligationSexp) -> Result<(), SexpError> {
    let BoundObligationSexp {
        version: _,
        manifest_blake3,
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        artifact_blake3,
        ref allowed_sw_imports,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
        ref clauses,
    } = *ob;
    let recomputed = compute_spec_profile_manifest_blake3(&SpecProfileIdentityInput {
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        allowed_sw_imports: allowed_sw_imports.clone(),
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
    });
    if recomputed != manifest_blake3 {
        return Err(SexpError::new(
            E_SEXP_MANIFEST_MISMATCH,
            "S-expr `manifest` digest does not match recomputed SpecProfileManifest identity digest",
        ));
    }
    for clause in clauses {
        validate_clause(clause)?;
        match clause {
            ObligationClauseSexp::ArtifactBytes { digest, byte_len: _ } => {
                if digest != &artifact_blake3 {
                    return Err(SexpError::new(
                        E_SEXP_CLAUSE_MISMATCH,
                        "`artifact-bytes` clause digest does not match obligation `artifact` digest",
                    ));
                }
            }
            ObligationClauseSexp::StackBound { max_bytes } => {
                if *max_bytes > max_stack_bytes {
                    return Err(SexpError::new(
                        E_SEXP_CLAUSE_MISMATCH,
                        format!("`stack-bound` ({max_bytes}) exceeds manifest `max-stack-bytes` ({max_stack_bytes})"),
                    ));
                }
            }
            ObligationClauseSexp::UnverifiedRxBound { max_bytes } => {
                if *max_bytes > max_unverified_rx_bytes {
                    return Err(SexpError::new(
                        E_SEXP_CLAUSE_MISMATCH,
                        format!(
                            "`unverified-rx-bound` ({max_bytes}) exceeds manifest `max-unverified-rx-bytes` ({max_unverified_rx_bytes})"
                        ),
                    ));
                }
            }
            ObligationClauseSexp::ImportBinding {
                sw_import_id,
                callee_offset: _,
            } => {
                if allowed_sw_imports.binary_search(sw_import_id).is_err() {
                    return Err(SexpError::new(
                        E_SEXP_CLAUSE_MISMATCH,
                        "`import-binding` SwImportId is not in manifest `sw-imports`",
                    ));
                }
            }
            ObligationClauseSexp::TheoremTarget { ast_blake3, expr } => {
                if ast_blake3 != &target_theorem_ast_blake3 {
                    return Err(SexpError::new(
                        E_SEXP_CLAUSE_MISMATCH,
                        "`theorem-target` ast_blake3 does not match manifest `theorem-ast`",
                    ));
                }
                let actual_expr_blake3 = compute_obligation_expr_blake3(expr);
                if &actual_expr_blake3 != ast_blake3 {
                    return Err(SexpError::new(
                        E_SEXP_CLAUSE_MISMATCH,
                        format!(
                            "`theorem-target` expr digest `{}` does not match ast_blake3 `{}`",
                            encode_hex(&actual_expr_blake3),
                            encode_hex(ast_blake3)
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}

fn write_sexp_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            other => out.push(other),
        }
    }
    out.push('"');
}

fn write_sexp_hex32(out: &mut String, bytes: &[u8; 32]) {
    write_sexp_string(out, &encode_hex(bytes));
}

fn write_sexp_bool(out: &mut String, b: bool) {
    out.push_str(if b { "true" } else { "false" });
}

fn write_expr_sexp(out: &mut String, expr: &ObligationExprSexp) {
    match expr {
        ObligationExprSexp::Hash(bytes) => {
            out.push_str("(hash ");
            write_sexp_hex32(out, bytes);
            out.push(')');
        }
        ObligationExprSexp::Nat(n) => {
            out.push_str("(nat ");
            out.push_str(&n.to_string());
            out.push(')');
        }
        ObligationExprSexp::Bool(b) => {
            out.push_str("(bool ");
            write_sexp_bool(out, *b);
            out.push(')');
        }
        ObligationExprSexp::BVar(idx) => {
            out.push_str("(bvar ");
            out.push_str(&idx.to_string());
            out.push(')');
        }
        ObligationExprSexp::App { head, args } => {
            out.push_str("(app ");
            out.push_str(head);
            for arg in args {
                out.push(' ');
                write_expr_sexp(out, arg);
            }
            out.push(')');
        }
        ObligationExprSexp::Eq { lhs, rhs } => {
            out.push_str("(eq ");
            write_expr_sexp(out, lhs);
            out.push(' ');
            write_expr_sexp(out, rhs);
            out.push(')');
        }
        ObligationExprSexp::Le { lhs, rhs } => {
            out.push_str("(le ");
            write_expr_sexp(out, lhs);
            out.push(' ');
            write_expr_sexp(out, rhs);
            out.push(')');
        }
        ObligationExprSexp::And(items) => {
            out.push_str("(and");
            for item in items {
                out.push(' ');
                write_expr_sexp(out, item);
            }
            out.push(')');
        }
    }
}

fn write_clause_sexp(out: &mut String, clause: &ObligationClauseSexp) {
    match clause {
        ObligationClauseSexp::ArtifactBytes { digest, byte_len } => {
            out.push_str("(artifact-bytes ");
            write_sexp_hex32(out, digest);
            out.push(' ');
            out.push_str(&byte_len.to_string());
            out.push(')');
        }
        ObligationClauseSexp::StackBound { max_bytes } => {
            out.push_str("(stack-bound ");
            out.push_str(&max_bytes.to_string());
            out.push(')');
        }
        ObligationClauseSexp::UnverifiedRxBound { max_bytes } => {
            out.push_str("(unverified-rx-bound ");
            out.push_str(&max_bytes.to_string());
            out.push(')');
        }
        ObligationClauseSexp::ImportBinding {
            sw_import_id,
            callee_offset,
        } => {
            out.push_str("(import-binding ");
            write_sexp_hex32(out, sw_import_id);
            out.push(' ');
            out.push_str(&callee_offset.to_string());
            out.push(')');
        }
        ObligationClauseSexp::TheoremTarget { ast_blake3, expr } => {
            out.push_str("(theorem-target ");
            write_sexp_hex32(out, ast_blake3);
            out.push(' ');
            write_expr_sexp(out, expr);
            out.push(')');
        }
    }
}

impl BoundObligationSexp {
    /// Construct a validated [`BoundObligationSexp`] strictly from a
    /// [`VerifiedSpecProfileManifest`], target `artifact_blake3`, and structured `clauses`.
    pub fn from_verified_manifest(
        manifest: &VerifiedSpecProfileManifest,
        artifact_blake3: [u8; 32],
        clauses: Vec<ObligationClauseSexp>,
    ) -> Result<Self, SexpError> {
        if clauses.len() > MAX_OBLIGATION_CLAUSES {
            return Err(SexpError::new(
                E_SEXP_LIMIT_EXCEEDED,
                format!(
                    "obligation clause count {} exceeds MAX_OBLIGATION_CLAUSES ({MAX_OBLIGATION_CLAUSES})",
                    clauses.len()
                ),
            ));
        }
        let mut allowed_sw_imports: Vec<[u8; 32]> = manifest
            .allowed_sw_imports()
            .iter()
            .map(|id| *id.as_bytes())
            .collect();
        allowed_sw_imports.sort_unstable();
        let ob = Self {
            version: NOBLE_OBLIGATION_SEXP_VERSION,
            manifest_blake3: *manifest.manifest_blake3(),
            spec_id: *manifest.spec_id(),
            contract_id: *manifest.contract_id(),
            abi_id: *manifest.abi_id(),
            semantics_closure_blake3: *manifest.semantics_closure_blake3(),
            target_theorem_ast_blake3: *manifest.target_theorem_ast_blake3(),
            artifact_blake3,
            allowed_sw_imports,
            max_stack_bytes: manifest.max_stack_bytes(),
            max_unverified_rx_bytes: manifest.max_unverified_rx_bytes(),
            hardening_policy: manifest.hardening_policy(),
            clauses,
        };
        validate_obligation_consistency(&ob)?;
        Ok(ob)
    }

    pub const fn version(&self) -> u32 {
        self.version
    }

    pub fn manifest_blake3(&self) -> &[u8; 32] {
        &self.manifest_blake3
    }

    pub fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    pub fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub fn semantics_closure_blake3(&self) -> &[u8; 32] {
        &self.semantics_closure_blake3
    }

    pub fn target_theorem_ast_blake3(&self) -> &[u8; 32] {
        &self.target_theorem_ast_blake3
    }

    pub fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub fn allowed_sw_imports(&self) -> &[[u8; 32]] {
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

    pub fn clauses(&self) -> &[ObligationClauseSexp] {
        &self.clauses
    }

    /// Deterministically serialize to canonical Vermilion-style S-expression text.
    /// Exhaustively destructures every field with ZERO `..` wildcards.
    pub fn to_canonical_sexp(&self) -> String {
        let Self {
            version,
            manifest_blake3,
            spec_id,
            contract_id,
            abi_id,
            semantics_closure_blake3,
            target_theorem_ast_blake3,
            artifact_blake3,
            ref allowed_sw_imports,
            max_stack_bytes,
            max_unverified_rx_bytes,
            hardening_policy,
            ref clauses,
        } = *self;

        let HardeningPolicy {
            require_pku_no_wrpkru,
            require_constant_time,
            require_zero_indirect_gadgets,
            require_spectre_v1_slh,
            require_w_xor_x,
        } = hardening_policy;

        let mut out = String::with_capacity(1024);
        out.push_str("(noble-obligation ");
        out.push_str(&version.to_string());
        out.push_str(" (manifest ");
        write_sexp_hex32(&mut out, &manifest_blake3);
        out.push_str(") (spec ");
        write_sexp_hex32(&mut out, &spec_id);
        out.push_str(") (contract ");
        write_sexp_hex32(&mut out, &contract_id);
        out.push_str(") (abi ");
        write_sexp_hex32(&mut out, &abi_id);
        out.push_str(") (semantics-closure ");
        write_sexp_hex32(&mut out, &semantics_closure_blake3);
        out.push_str(") (theorem-ast ");
        write_sexp_hex32(&mut out, &target_theorem_ast_blake3);
        out.push_str(") (artifact ");
        write_sexp_hex32(&mut out, &artifact_blake3);
        out.push_str(") (sw-imports");
        let mut sorted_imports = allowed_sw_imports.clone();
        sorted_imports.sort_unstable();
        for imp in &sorted_imports {
            out.push(' ');
            write_sexp_hex32(&mut out, imp);
        }
        out.push_str(") (max-stack-bytes ");
        out.push_str(&max_stack_bytes.to_string());
        out.push_str(") (max-unverified-rx-bytes ");
        out.push_str(&max_unverified_rx_bytes.to_string());
        out.push_str(") (hardening (pku-no-wrpkru ");
        write_sexp_bool(&mut out, require_pku_no_wrpkru);
        out.push_str(") (constant-time ");
        write_sexp_bool(&mut out, require_constant_time);
        out.push_str(") (zero-indirect-gadgets ");
        write_sexp_bool(&mut out, require_zero_indirect_gadgets);
        out.push_str(") (spectre-v1-slh ");
        write_sexp_bool(&mut out, require_spectre_v1_slh);
        out.push_str(") (w-xor-x ");
        write_sexp_bool(&mut out, require_w_xor_x);
        out.push_str(")) (clauses");
        for clause in clauses {
            out.push(' ');
            write_clause_sexp(&mut out, clause);
        }
        out.push_str("))");
        out
    }

    /// Deterministic domain-separated BLAKE3 digest over the canonical S-expression bytes.
    pub fn canonical_blake3(&self) -> [u8; 32] {
        let canonical = self.to_canonical_sexp();
        let mut hasher = blake3::Hasher::new();
        hasher.update(BOUND_OBLIGATION_SEXP_DIGEST_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(canonical.as_bytes());
        *hasher.finalize().as_bytes()
    }

    /// Deterministic lowercase hex representation of [`Self::canonical_blake3`].
    pub fn canonical_blake3_hex(&self) -> String {
        encode_hex(&self.canonical_blake3())
    }

    /// Fail-closed parser that authenticates an untrusted canonical `(noble-obligation 1 ...)`
    /// S-expression strictly against an LMS-verified [`VerifiedSpecProfileManifest`].
    pub fn parse_and_verify_against_manifest(
        input: &str,
        manifest: &VerifiedSpecProfileManifest,
    ) -> Result<Self, SexpError> {
        UntrustedObligationSexp::parse_canonical_sexp(input)?.verify_against_manifest(manifest)
    }
}

// ============================================================================
// SECTION 3: Bounded Fail-Closed S-Expr Tokenizer & Recursive-Descent Parser
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum SexpToken {
    LParen,
    RParen,
    Int(u64),
    Sym(String),
    Str(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SexpNode {
    Int(u64),
    Sym(String),
    Str(String),
    List(Vec<SexpNode>),
}

fn tokenize_sexp(input: &str) -> Result<Vec<SexpToken>, SexpError> {
    if input.len() > MAX_SEXP_INPUT_BYTES {
        return Err(SexpError::new(
            E_SEXP_LIMIT_EXCEEDED,
            format!(
                "S-expr input byte length {} exceeds MAX_SEXP_INPUT_BYTES ({MAX_SEXP_INPUT_BYTES})",
                input.len()
            ),
        ));
    }
    let bytes = input.as_bytes();
    let mut tokens: Vec<SexpToken> = Vec::new();
    let mut i = 0usize;

    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i = i.saturating_add(1);
            continue;
        }
        if b == b';' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i = i.saturating_add(1);
            }
            continue;
        }
        if tokens.len() >= MAX_SEXP_TOKENS {
            return Err(SexpError::new(
                E_SEXP_TOKEN_LIMIT_EXCEEDED,
                format!("S-expr token count exceeded MAX_SEXP_TOKENS ({MAX_SEXP_TOKENS})"),
            ));
        }
        match b {
            b'(' => {
                tokens.push(SexpToken::LParen);
                i = i.saturating_add(1);
            }
            b')' => {
                tokens.push(SexpToken::RParen);
                i = i.saturating_add(1);
            }
            b'"' => {
                i = i.saturating_add(1);
                let mut out = String::new();
                let mut closed = false;
                while i < bytes.len() {
                    let ch = input[i..].chars().next().ok_or_else(|| {
                        SexpError::new(E_SEXP_UNTERMINATED_STRING, "unterminated S-expr string")
                    })?;
                    i = i.saturating_add(ch.len_utf8());
                    if ch == '"' {
                        closed = true;
                        break;
                    }
                    if ch == '\\' {
                        let esc = input[i..].chars().next().ok_or_else(|| {
                            SexpError::new(
                                E_SEXP_UNTERMINATED_STRING,
                                "unterminated escape in S-expr string",
                            )
                        })?;
                        i = i.saturating_add(esc.len_utf8());
                        match esc {
                            '\\' => out.push('\\'),
                            '"' => out.push('"'),
                            'n' => out.push('\n'),
                            other => {
                                return Err(SexpError::new(
                                    E_SEXP_INVALID_ESCAPE,
                                    format!("unsupported S-expr string escape `\\{other}`"),
                                ));
                            }
                        }
                    } else {
                        out.push(ch);
                    }
                    if out.len() > MAX_SEXP_TOKEN_LEN {
                        return Err(SexpError::new(
                            E_SEXP_LIMIT_EXCEEDED,
                            format!("S-expr string token length exceeded MAX_SEXP_TOKEN_LEN ({MAX_SEXP_TOKEN_LEN})"),
                        ));
                    }
                }
                if !closed {
                    return Err(SexpError::new(
                        E_SEXP_UNTERMINATED_STRING,
                        "unterminated S-expr string literal",
                    ));
                }
                tokens.push(SexpToken::Str(out));
            }
            b'0'..=b'9' => {
                let start = i;
                while i < bytes.len()
                    && !bytes[i].is_ascii_whitespace()
                    && !matches!(bytes[i], b'(' | b')' | b';' | b'"')
                {
                    i = i.saturating_add(1);
                    if i.saturating_sub(start) > MAX_SEXP_TOKEN_LEN {
                        return Err(SexpError::new(
                            E_SEXP_LIMIT_EXCEEDED,
                            format!("S-expr integer token length exceeded MAX_SEXP_TOKEN_LEN ({MAX_SEXP_TOKEN_LEN})"),
                        ));
                    }
                }
                let raw = &input[start..i];
                if !raw.bytes().all(|c| c.is_ascii_digit()) {
                    return Err(SexpError::new(
                        E_SEXP_INVALID_INTEGER,
                        format!("malformed S-expr integer token `{raw}`"),
                    ));
                }
                if raw.len() > 1 && raw.starts_with('0') {
                    return Err(SexpError::new(
                        E_SEXP_INVALID_INTEGER,
                        format!("non-canonical leading-zero S-expr integer `{raw}`"),
                    ));
                }
                let val = raw.parse::<u64>().map_err(|e| {
                    SexpError::new(
                        E_SEXP_INVALID_INTEGER,
                        format!("S-expr integer `{raw}` out of u64 range: {e}"),
                    )
                })?;
                tokens.push(SexpToken::Int(val));
            }
            b'A'..=b'Z' | b'a'..=b'z' | b'_' => {
                let start = i;
                while i < bytes.len()
                    && !bytes[i].is_ascii_whitespace()
                    && !matches!(bytes[i], b'(' | b')' | b';' | b'"')
                {
                    i = i.saturating_add(1);
                    if i.saturating_sub(start) > MAX_SEXP_TOKEN_LEN {
                        return Err(SexpError::new(
                            E_SEXP_LIMIT_EXCEEDED,
                            format!("S-expr symbol token length exceeded MAX_SEXP_TOKEN_LEN ({MAX_SEXP_TOKEN_LEN})"),
                        ));
                    }
                }
                let sym = &input[start..i];
                if !is_valid_sexp_symbol(sym) {
                    return Err(SexpError::new(
                        E_SEXP_INVALID_SYMBOL,
                        format!("invalid S-expr symbol `{sym}`"),
                    ));
                }
                tokens.push(SexpToken::Sym(sym.to_string()));
            }
            other => {
                return Err(SexpError::new(
                    E_SEXP_UNEXPECTED_CHAR,
                    format!("unexpected character 0x{other:02x} at byte offset {i}"),
                ));
            }
        }
    }

    Ok(tokens)
}

struct SexpCursor<'a> {
    tokens: &'a [SexpToken],
    pos: usize,
}

impl<'a> SexpCursor<'a> {
    fn parse_node(&mut self, depth: usize) -> Result<SexpNode, SexpError> {
        if depth > MAX_SEXP_DEPTH {
            return Err(SexpError::new(
                E_SEXP_DEPTH_EXCEEDED,
                format!("S-expr nesting depth exceeded MAX_SEXP_DEPTH ({MAX_SEXP_DEPTH})"),
            ));
        }
        let tok = self.tokens.get(self.pos).ok_or_else(|| {
            SexpError::new(E_SEXP_UNEXPECTED_EOF, "unexpected end of S-expr input")
        })?;
        self.pos = self.pos.saturating_add(1);
        match tok {
            SexpToken::LParen => {
                let mut items = Vec::with_capacity(self.tokens.len().saturating_sub(self.pos).min(16));
                loop {
                    let next = self.tokens.get(self.pos).ok_or_else(|| {
                        SexpError::new(
                            E_SEXP_UNBALANCED_PAREN,
                            "unclosed `(` in S-expr input",
                        )
                    })?;
                    if matches!(next, SexpToken::RParen) {
                        self.pos = self.pos.saturating_add(1);
                        return Ok(SexpNode::List(items));
                    }
                    items.push(self.parse_node(depth.saturating_add(1))?);
                }
            }
            SexpToken::RParen => Err(SexpError::new(
                E_SEXP_UNBALANCED_PAREN,
                "unexpected closing `)` in S-expr input",
            )),
            SexpToken::Int(n) => Ok(SexpNode::Int(*n)),
            SexpToken::Sym(s) => Ok(SexpNode::Sym(s.clone())),
            SexpToken::Str(s) => Ok(SexpNode::Str(s.clone())),
        }
    }
}

fn expect_list<'a>(node: &'a SexpNode, ctx: &str) -> Result<&'a [SexpNode], SexpError> {
    match node {
        SexpNode::List(items) if !items.is_empty() => Ok(items),
        SexpNode::List(_) => Err(SexpError::new(E_SEXP_INVALID_ARITY, format!("empty S-expr list where `{ctx}` form was expected"))),
        SexpNode::Sym(_) | SexpNode::Str(_) | SexpNode::Int(_) => Err(SexpError::new(E_SEXP_INVALID_ARITY, format!("expected S-expr list for `{ctx}`"))),
    }
}

fn expect_head<'a>(items: &'a [SexpNode], ctx: &str) -> Result<&'a str, SexpError> {
    match items.first() {
        Some(SexpNode::Sym(head)) => Ok(head.as_str()),
        Some(SexpNode::List(_) | SexpNode::Str(_) | SexpNode::Int(_)) | None => Err(SexpError::new(E_SEXP_UNKNOWN_HEAD, format!("expected symbol head in `{ctx}` form"))),
    }
}

fn expect_exact_form<'a>(
    node: &'a SexpNode,
    expected_head: &str,
    expected_args: usize,
) -> Result<&'a [SexpNode], SexpError> {
    let items = expect_list(node, expected_head)?;
    let head = expect_head(items, expected_head)?;
    if head != expected_head {
        return Err(SexpError::new(
            E_SEXP_UNKNOWN_HEAD,
            format!("expected S-expr head `{expected_head}`, got `{head}`"),
        ));
    }
    if items.len() != expected_args.saturating_add(1) {
        return Err(SexpError::new(
            E_SEXP_INVALID_ARITY,
            format!(
                "S-expr `{expected_head}` expects {expected_args} argument(s), got {}",
                (items.len()).saturating_sub(1)
            ),
        ));
    }
    Ok(&items[1..])
}

fn expect_u64(node: &SexpNode, ctx: &str) -> Result<u64, SexpError> {
    match node {
        SexpNode::Int(n) => Ok(*n),
        SexpNode::List(_) | SexpNode::Sym(_) | SexpNode::Str(_) => Err(SexpError::new(E_SEXP_INVALID_INTEGER, format!("expected unsigned integer for `{ctx}`"))),
    }
}

fn expect_bool(node: &SexpNode, ctx: &str) -> Result<bool, SexpError> {
    match node {
        SexpNode::Sym(s) if s == "true" => Ok(true),
        SexpNode::Sym(s) if s == "false" => Ok(false),
        SexpNode::Sym(_) | SexpNode::List(_) | SexpNode::Str(_) | SexpNode::Int(_) => Err(SexpError::new(E_SEXP_INVALID_BOOL, format!("expected `true` or `false` for `{ctx}`"))),
    }
}

fn expect_hex32(node: &SexpNode, ctx: &str) -> Result<[u8; 32], SexpError> {
    let SexpNode::Str(hex) = node else {
        return Err(SexpError::new(
            E_SEXP_INVALID_HEX,
            format!("expected 64-char lowercase hex string for `{ctx}`"),
        ));
    };
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(SexpError::new(
            E_SEXP_INVALID_HEX,
            format!("invalid 64-char lowercase hex digest in `{ctx}`"),
        ));
    }
    let raw = decode_hex(hex).map_err(|e| {
        SexpError::new(
            E_SEXP_INVALID_HEX,
            format!("hex decode failed in `{ctx}`: {e}"),
        )
    })?;
    let mut out = [0u8; 32];
    if raw.len() != 32 {
        return Err(SexpError::new(
            E_SEXP_INVALID_HEX,
            format!("decoded digest in `{ctx}` was {} bytes (expected 32)", raw.len()),
        ));
    }
    out.copy_from_slice(&raw);
    Ok(out)
}

fn decode_expr_node(node: &SexpNode, depth: usize) -> Result<ObligationExprSexp, SexpError> {
    if depth > MAX_SEXP_DEPTH {
        return Err(SexpError::new(
            E_SEXP_DEPTH_EXCEEDED,
            format!("obligation expr depth exceeded MAX_SEXP_DEPTH ({MAX_SEXP_DEPTH})"),
        ));
    }
    let items = expect_list(node, "expr")?;
    let head = expect_head(items, "expr")?;
    match head {
        "hash" => {
            if items.len() != 2 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`hash` expects exactly 1 hex string argument",
                ));
            }
            Ok(ObligationExprSexp::Hash(expect_hex32(&items[1], "hash")?))
        }
        "nat" => {
            if items.len() != 2 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`nat` expects exactly 1 u64 argument",
                ));
            }
            Ok(ObligationExprSexp::Nat(expect_u64(&items[1], "nat")?))
        }
        "bool" => {
            if items.len() != 2 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`bool` expects exactly 1 boolean argument",
                ));
            }
            Ok(ObligationExprSexp::Bool(expect_bool(&items[1], "bool")?))
        }
        "bvar" => {
            if items.len() != 2 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`bvar` expects exactly 1 u64 argument",
                ));
            }
            Ok(ObligationExprSexp::BVar(expect_u64(&items[1], "bvar")?))
        }
        "app" => {
            if items.len() < 2 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`app` expects a head symbol followed by 0 or more args",
                ));
            }
            if (items.len()).saturating_sub(2) > MAX_SEXP_APP_ARGS {
                return Err(SexpError::new(
                    E_SEXP_LIMIT_EXCEEDED,
                    format!("`app` arg count {} exceeds MAX_SEXP_APP_ARGS ({MAX_SEXP_APP_ARGS})", (items.len()).saturating_sub(2)),
                ));
            }
            let SexpNode::Sym(app_head) = &items[1] else {
                return Err(SexpError::new(
                    E_SEXP_INVALID_SYMBOL,
                    "`app` head must be a valid symbol",
                ));
            };
            let mut args = Vec::with_capacity((items.len()).saturating_sub(2));
            for arg_node in &items[2..] {
                args.push(decode_expr_node(arg_node, depth.saturating_add(1))?);
            }
            Ok(ObligationExprSexp::App {
                head: app_head.clone(),
                args,
            })
        }
        "eq" => {
            if items.len() != 3 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`eq` expects exactly 2 expression arguments",
                ));
            }
            Ok(ObligationExprSexp::Eq {
                lhs: Box::new(decode_expr_node(&items[1], depth.saturating_add(1))?),
                rhs: Box::new(decode_expr_node(&items[2], depth.saturating_add(1))?),
            })
        }
        "le" => {
            if items.len() != 3 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`le` expects exactly 2 expression arguments",
                ));
            }
            Ok(ObligationExprSexp::Le {
                lhs: Box::new(decode_expr_node(&items[1], depth.saturating_add(1))?),
                rhs: Box::new(decode_expr_node(&items[2], depth.saturating_add(1))?),
            })
        }
        "and" => {
            if items.len() < 2 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`and` expects at least 1 expression argument",
                ));
            }
            if (items.len()).saturating_sub(1) > MAX_SEXP_APP_ARGS {
                return Err(SexpError::new(
                    E_SEXP_LIMIT_EXCEEDED,
                    format!("`and` conjunct count {} exceeds MAX_SEXP_APP_ARGS ({MAX_SEXP_APP_ARGS})", (items.len()).saturating_sub(1)),
                ));
            }
            let mut conjuncts = Vec::with_capacity((items.len()).saturating_sub(1));
            for item in &items[1..] {
                conjuncts.push(decode_expr_node(item, depth.saturating_add(1))?);
            }
            Ok(ObligationExprSexp::And(conjuncts))
        }
        unknown => Err(SexpError::new(
            E_SEXP_UNKNOWN_HEAD,
            format!("unknown obligation expression S-expr head `{unknown}`"),
        )),
    }
}

fn decode_clause_node(node: &SexpNode) -> Result<ObligationClauseSexp, SexpError> {
    let items = expect_list(node, "clause")?;
    let head = expect_head(items, "clause")?;
    match head {
        "artifact-bytes" => {
            if items.len() != 3 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`artifact-bytes` expects (digest, byte_len)",
                ));
            }
            Ok(ObligationClauseSexp::ArtifactBytes {
                digest: expect_hex32(&items[1], "artifact-bytes.digest")?,
                byte_len: expect_u64(&items[2], "artifact-bytes.byte_len")?,
            })
        }
        "stack-bound" => {
            if items.len() != 2 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`stack-bound` expects (max_bytes)",
                ));
            }
            Ok(ObligationClauseSexp::StackBound {
                max_bytes: expect_u64(&items[1], "stack-bound.max_bytes")?,
            })
        }
        "unverified-rx-bound" => {
            if items.len() != 2 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`unverified-rx-bound` expects (max_bytes)",
                ));
            }
            Ok(ObligationClauseSexp::UnverifiedRxBound {
                max_bytes: expect_u64(&items[1], "unverified-rx-bound.max_bytes")?,
            })
        }
        "import-binding" => {
            if items.len() != 3 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`import-binding` expects (sw_import_id, callee_offset)",
                ));
            }
            Ok(ObligationClauseSexp::ImportBinding {
                sw_import_id: expect_hex32(&items[1], "import-binding.sw_import_id")?,
                callee_offset: expect_u64(&items[2], "import-binding.callee_offset")?,
            })
        }
        "theorem-target" => {
            if items.len() != 3 {
                return Err(SexpError::new(
                    E_SEXP_INVALID_ARITY,
                    "`theorem-target` expects (ast_blake3, expr)",
                ));
            }
            Ok(ObligationClauseSexp::TheoremTarget {
                ast_blake3: expect_hex32(&items[1], "theorem-target.ast_blake3")?,
                expr: decode_expr_node(&items[2], SEXP_EXPR_BASE_DEPTH)?,
            })
        }
        unknown => Err(SexpError::new(
            E_SEXP_UNKNOWN_HEAD,
            format!("unknown obligation clause S-expr head `{unknown}`"),
        )),
    }
}

fn decode_hardening_node(node: &SexpNode) -> Result<HardeningPolicy, SexpError> {
    let args = expect_exact_form(node, "hardening", 5)?;
    let pku = expect_bool(
        &expect_exact_form(&args[0], "pku-no-wrpkru", 1)?[0],
        "pku-no-wrpkru",
    )?;
    let ct = expect_bool(
        &expect_exact_form(&args[1], "constant-time", 1)?[0],
        "constant-time",
    )?;
    let zg = expect_bool(
        &expect_exact_form(&args[2], "zero-indirect-gadgets", 1)?[0],
        "zero-indirect-gadgets",
    )?;
    let slh = expect_bool(
        &expect_exact_form(&args[3], "spectre-v1-slh", 1)?[0],
        "spectre-v1-slh",
    )?;
    let wx = expect_bool(
        &expect_exact_form(&args[4], "w-xor-x", 1)?[0],
        "w-xor-x",
    )?;
    Ok(HardeningPolicy {
        require_pku_no_wrpkru: pku,
        require_constant_time: ct,
        require_zero_indirect_gadgets: zg,
        require_spectre_v1_slh: slh,
        require_w_xor_x: wx,
    })
}

fn decode_bound_obligation_root(node: &SexpNode) -> Result<BoundObligationSexp, SexpError> {
    let items = expect_list(node, "noble-obligation")?;
    let head = expect_head(items, "noble-obligation")?;
    if head != "noble-obligation" {
        return Err(SexpError::new(
            E_SEXP_UNKNOWN_HEAD,
            format!("unexpected top-level S-expr head `{head}` (expected `noble-obligation`)"),
        ));
    }
    if items.len() != 14 {
        return Err(SexpError::new(
            E_SEXP_INVALID_ARITY,
            format!(
                "`noble-obligation` expects version + 12 canonical sections (14 elements), got {}",
                items.len()
            ),
        ));
    }
    let version_u64 = expect_u64(&items[1], "version")?;
    if version_u64 != u64::from(NOBLE_OBLIGATION_SEXP_VERSION) {
        return Err(SexpError::new(
            E_SEXP_UNSUPPORTED_VERSION,
            format!(
                "unsupported noble-obligation S-expr version {version_u64} (expected {NOBLE_OBLIGATION_SEXP_VERSION})"
            ),
        ));
    }

    let manifest_blake3 = expect_hex32(&expect_exact_form(&items[2], "manifest", 1)?[0], "manifest")?;
    let spec_id = expect_hex32(&expect_exact_form(&items[3], "spec", 1)?[0], "spec")?;
    let contract_id = expect_hex32(&expect_exact_form(&items[4], "contract", 1)?[0], "contract")?;
    let abi_id = expect_hex32(&expect_exact_form(&items[5], "abi", 1)?[0], "abi")?;
    let semantics_closure_blake3 = expect_hex32(
        &expect_exact_form(&items[6], "semantics-closure", 1)?[0],
        "semantics-closure",
    )?;
    let target_theorem_ast_blake3 = expect_hex32(
        &expect_exact_form(&items[7], "theorem-ast", 1)?[0],
        "theorem-ast",
    )?;
    let artifact_blake3 =
        expect_hex32(&expect_exact_form(&items[8], "artifact", 1)?[0], "artifact")?;

    let sw_imports_items = expect_list(&items[9], "sw-imports")?;
    let sw_head = expect_head(sw_imports_items, "sw-imports")?;
    if sw_head != "sw-imports" {
        return Err(SexpError::new(
            E_SEXP_UNKNOWN_HEAD,
            format!("expected `sw-imports` section, got `{sw_head}`"),
        ));
    }
    let sw_count = (sw_imports_items.len()).saturating_sub(1);
    if sw_count > MAX_MANIFEST_SW_IMPORTS {
        return Err(SexpError::new(
            E_SEXP_LIMIT_EXCEEDED,
            format!("sw-imports count {sw_count} exceeds MAX_MANIFEST_SW_IMPORTS ({MAX_MANIFEST_SW_IMPORTS})"),
        ));
    }
    let mut seen_imports: BTreeSet<[u8; 32]> = BTreeSet::new();
    let mut allowed_sw_imports: Vec<[u8; 32]> = Vec::with_capacity(sw_count);
    for (idx, imp_node) in sw_imports_items[1..].iter().enumerate() {
        let imp = expect_hex32(imp_node, &format!("sw-imports[{idx}]"))?;
        if !seen_imports.insert(imp) {
            return Err(SexpError::new(
                E_SEXP_DUPLICATE_IMPORT,
                format!("duplicate SwImportId `{}` in sw-imports S-expr", encode_hex(&imp)),
            ));
        }
        allowed_sw_imports.push(imp);
    }
    allowed_sw_imports.sort_unstable();

    let max_stack_bytes = expect_u64(
        &expect_exact_form(&items[10], "max-stack-bytes", 1)?[0],
        "max-stack-bytes",
    )?;
    let max_unverified_rx_bytes = expect_u64(
        &expect_exact_form(&items[11], "max-unverified-rx-bytes", 1)?[0],
        "max-unverified-rx-bytes",
    )?;
    let hardening_policy = decode_hardening_node(&items[12])?;

    let clauses_items = expect_list(&items[13], "clauses")?;
    let clauses_head = expect_head(clauses_items, "clauses")?;
    if clauses_head != "clauses" {
        return Err(SexpError::new(
            E_SEXP_UNKNOWN_HEAD,
            format!("expected `clauses` section, got `{clauses_head}`"),
        ));
    }
    let clause_count = (clauses_items.len()).saturating_sub(1);
    if clause_count > MAX_OBLIGATION_CLAUSES {
        return Err(SexpError::new(
            E_SEXP_LIMIT_EXCEEDED,
            format!("clauses count {clause_count} exceeds MAX_OBLIGATION_CLAUSES ({MAX_OBLIGATION_CLAUSES})"),
        ));
    }
    let mut clauses = Vec::with_capacity(clause_count);
    for clause_node in &clauses_items[1..] {
        clauses.push(decode_clause_node(clause_node)?);
    }

    let ob = BoundObligationSexp {
        version: NOBLE_OBLIGATION_SEXP_VERSION,
        manifest_blake3,
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        artifact_blake3,
        allowed_sw_imports,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
        clauses,
    };
    validate_obligation_consistency(&ob)?;
    Ok(ob)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcc_store_world_regalloc::derive_canonical_sw_import_id_for_program;
    use crate::pqc_lms::LmsKeypair;
    use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};

    fn hash_label(label: &[u8]) -> [u8; 32] {
        *blake3::hash(label).as_bytes()
    }

    fn flip_lsb_hex(hex: &str) -> String {
        let mut raw = decode_hex(hex).expect("valid hex");
        raw[0] ^= 0x01;
        encode_hex(&raw)
    }

    fn derive_test_sw_import_id(ssa: &str) -> SwImportId {
        let builtins = BuiltinCalleeResolver::with_builtin_proved_kernels();
        let prog = parse_store_world_ssa_with_resolver(ssa, &builtins).expect("parse test .nssa");
        let (import_id, _contract, _effects) =
            derive_canonical_sw_import_id_for_program(&prog).expect("derive genuine SwImportId");
        import_id
    }

    struct SignedManifestFixture {
        manifest: UntrustedSpecProfileManifest,
        pubkey: LmsPublicKey,
        resolved_imports: Vec<SwImportId>,
        manifest_bytes: [u8; 32],
    }

    fn build_signed_fixture() -> SignedManifestFixture {
        build_signed_fixture_with_target(compute_obligation_expr_blake3(
            &ObligationExprSexp::Bool(true),
        ))
    }

    fn build_signed_fixture_with_target(
        target_theorem_ast_blake3: [u8; 32],
    ) -> SignedManifestFixture {
        let imp_a = derive_test_sw_import_id(
            "fn child_a(buf.u8 %a, buf.u8 %b, %c: i64, %d: i64) -> i64 {\n  ret %c\n}\n",
        );
        let imp_b = derive_test_sw_import_id(
            "fn child_b(buf.u8 %a, buf.u8 %b, %c: i64, %d: i64) -> i64 {\n  ret %d\n}\n",
        );
        let resolved_imports = vec![imp_a, imp_b];

        let spec_id = hash_label(b"noble-spec/v1:test-spec");
        let contract_id = hash_label(b"noble-contract/v1:test-contract");
        let abi_id = hash_label(b"noble-abi/v1:test-abi");
        let semantics_closure_blake3 = hash_label(b"noble-semantics-closure/v1:test");
        let max_stack_bytes = 1536u64;
        let max_unverified_rx_bytes = 0u64;
        let hardening_policy = HardeningPolicy::strict_all();

        let id_input = SpecProfileIdentityInput {
            spec_id,
            contract_id,
            abi_id,
            semantics_closure_blake3,
            target_theorem_ast_blake3,
            allowed_sw_imports: vec![*imp_a.as_bytes(), *imp_b.as_bytes()],
            max_stack_bytes,
            max_unverified_rx_bytes,
            hardening_policy,
        };
        let manifest_bytes = compute_spec_profile_manifest_blake3(&id_input);

        let mut kp = LmsKeypair::from_seed_deterministic(
            [0x33u8; 16],
            hash_label(b"noble-spec-manifest-test-lms-seed/v1"),
        );
        let pubkey = kp.public_key();
        let signing_msg =
            canonical_spec_manifest_signing_message(&manifest_bytes, &spec_id, &contract_id, &abi_id);
        let sig = kp
            .sign_lms_message_for_key(5, [0x99u8; 32], &signing_msg)
            .expect("sign manifest");

        let manifest = UntrustedSpecProfileManifest {
            schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
            spec_id: encode_hex(&spec_id),
            contract_id: encode_hex(&contract_id),
            abi_id: encode_hex(&abi_id),
            semantics_closure_blake3: encode_hex(&semantics_closure_blake3),
            target_theorem_ast_blake3: encode_hex(&target_theorem_ast_blake3),
            allowed_sw_imports: vec![imp_a.to_hex(), imp_b.to_hex()],
            max_stack_bytes,
            max_unverified_rx_bytes,
            hardening_policy,
            manifest_blake3: encode_hex(&manifest_bytes),
            signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
            lms_signature_hex: sig.to_hex(),
            display_metadata: Some(ManifestDisplayMetadata {
                label: Some("nvme-queue-profile-alpha".to_string()),
                notes: Some("display only; never hashed".to_string()),
            }),
        };

        SignedManifestFixture {
            manifest,
            pubkey,
            resolved_imports,
            manifest_bytes,
        }
    }

    fn recompute_wire_digest(m: &UntrustedSpecProfileManifest) -> String {
        let imports: Vec<[u8; 32]> = m
            .allowed_sw_imports
            .iter()
            .map(|h| decode_strict_lower_hex_32(h, "imp").expect("valid imp hex"))
            .collect();
        let input = SpecProfileIdentityInput {
            spec_id: decode_strict_lower_hex_32(&m.spec_id, "spec_id").expect("spec_id"),
            contract_id: decode_strict_lower_hex_32(&m.contract_id, "contract_id")
                .expect("contract_id"),
            abi_id: decode_strict_lower_hex_32(&m.abi_id, "abi_id").expect("abi_id"),
            semantics_closure_blake3: decode_strict_lower_hex_32(
                &m.semantics_closure_blake3,
                "semantics_closure_blake3",
            )
            .expect("semantics_closure_blake3"),
            target_theorem_ast_blake3: decode_strict_lower_hex_32(
                &m.target_theorem_ast_blake3,
                "target_theorem_ast_blake3",
            )
            .expect("target_theorem_ast_blake3"),
            allowed_sw_imports: imports,
            max_stack_bytes: m.max_stack_bytes,
            max_unverified_rx_bytes: m.max_unverified_rx_bytes,
            hardening_policy: m.hardening_policy,
        };
        encode_hex(&compute_spec_profile_manifest_blake3(&input))
    }

    #[test]
    fn valid_lms_signed_manifest_admits_and_display_metadata_never_alters_hash() {
        let fx = build_signed_fixture();
        let json = serde_json::to_string(&fx.manifest).expect("serialize manifest");
        let verified = verify_spec_profile_manifest_json(&json, &fx.pubkey, &fx.resolved_imports)
            .expect("valid LMS-signed manifest MUST admit");

        assert_eq!(verified.schema(), SPEC_PROFILE_MANIFEST_SCHEMA);
        assert_eq!(verified.manifest_blake3(), &fx.manifest_bytes);
        assert_eq!(verified.max_stack_bytes(), 1536);
        assert_eq!(verified.max_unverified_rx_bytes(), 0);
        assert_eq!(verified.hardening_policy(), HardeningPolicy::strict_all());
        assert_eq!(verified.allowed_sw_imports().len(), 2);
        assert_eq!(verified.lms_signature().leaf_index_q(), 5);

        // Mutating or removing display_metadata MUST NOT alter canonical hash or break LMS verification!
        let mut meta_changed = fx.manifest.clone();
        meta_changed.display_metadata = Some(ManifestDisplayMetadata {
            label: Some("completely-different-ui-label".to_string()),
            notes: Some("mutated notes without re-signing".to_string()),
        });
        let verified_meta = verify_spec_profile_manifest(
            &meta_changed,
            &fx.pubkey,
            &fx.resolved_imports,
        )
        .expect("mutating display_metadata MUST keep manifest valid");
        assert_eq!(verified_meta.manifest_blake3(), verified.manifest_blake3());

        let mut meta_removed = fx.manifest.clone();
        meta_removed.display_metadata = None;
        let verified_none = verify_spec_profile_manifest(
            &meta_removed,
            &fx.pubkey,
            &fx.resolved_imports,
        )
        .expect("removing display_metadata MUST keep manifest valid");
        assert_eq!(verified_none.manifest_blake3(), verified.manifest_blake3());
    }

    #[test]
    fn one_bit_tamper_on_every_single_manifest_field_fails_closed() {
        let fx = build_signed_fixture();

        // Each mutator applies a 1-bit tamper to one canonical identity field.
        // We assert BOTH:
        //   (a) raw field tamper without updating manifest_blake3 -> E_MANIFEST_DIGEST_MISMATCH
        //   (b) field tamper WITH recomputed manifest_blake3 (no private key) -> E_MANIFEST_SIGNATURE_INVALID
        type Mutator = (&'static str, fn(&mut UntrustedSpecProfileManifest));
        let field_mutators: &[Mutator] = &[
            ("spec_id", |m| m.spec_id = flip_lsb_hex(&m.spec_id)),
            ("contract_id", |m| m.contract_id = flip_lsb_hex(&m.contract_id)),
            ("abi_id", |m| m.abi_id = flip_lsb_hex(&m.abi_id)),
            ("semantics_closure_blake3", |m| {
                m.semantics_closure_blake3 = flip_lsb_hex(&m.semantics_closure_blake3);
            }),
            ("target_theorem_ast_blake3", |m| {
                m.target_theorem_ast_blake3 = flip_lsb_hex(&m.target_theorem_ast_blake3);
            }),
            ("allowed_sw_imports[0]", |m| {
                m.allowed_sw_imports[0] = flip_lsb_hex(&m.allowed_sw_imports[0]);
            }),
            ("max_stack_bytes", |m| m.max_stack_bytes ^= 1),
            ("max_unverified_rx_bytes", |m| m.max_unverified_rx_bytes ^= 1),
            ("hardening.require_pku_no_wrpkru", |m| {
                m.hardening_policy.require_pku_no_wrpkru =
                    !m.hardening_policy.require_pku_no_wrpkru;
            }),
            ("hardening.require_constant_time", |m| {
                m.hardening_policy.require_constant_time =
                    !m.hardening_policy.require_constant_time;
            }),
            ("hardening.require_zero_indirect_gadgets", |m| {
                m.hardening_policy.require_zero_indirect_gadgets =
                    !m.hardening_policy.require_zero_indirect_gadgets;
            }),
            ("hardening.require_spectre_v1_slh", |m| {
                m.hardening_policy.require_spectre_v1_slh =
                    !m.hardening_policy.require_spectre_v1_slh;
            }),
            ("hardening.require_w_xor_x", |m| {
                m.hardening_policy.require_w_xor_x = !m.hardening_policy.require_w_xor_x;
            }),
        ];

        for (label, mutate) in field_mutators {
            // (a) Un-rehashed 1-bit tamper -> E_MANIFEST_DIGEST_MISMATCH
            let mut bad_raw = fx.manifest.clone();
            mutate(&mut bad_raw);
            let err_raw = verify_spec_profile_manifest(&bad_raw, &fx.pubkey, &fx.resolved_imports)
                .expect_err(&format!("un-rehashed 1-bit tamper on `{label}` MUST fail"));
            assert_eq!(
                err_raw.code, E_MANIFEST_DIGEST_MISMATCH,
                "un-rehashed `{label}` returned {}: {}",
                err_raw.code, err_raw.message
            );

            // (b) Re-hashed 1-bit tamper without re-signing -> E_MANIFEST_SIGNATURE_INVALID
            let mut bad_rehashed = bad_raw;
            bad_rehashed.manifest_blake3 = recompute_wire_digest(&bad_rehashed);
            let err_sig =
                verify_spec_profile_manifest(&bad_rehashed, &fx.pubkey, &fx.resolved_imports)
                    .expect_err(&format!("re-hashed 1-bit tamper on `{label}` MUST fail LMS"));
            assert_eq!(
                err_sig.code, E_MANIFEST_SIGNATURE_INVALID,
                "re-hashed `{label}` returned {}: {}",
                err_sig.code, err_sig.message
            );
        }

        // 1-bit tamper on LMS signature payload (randomizer C byte) -> E_MANIFEST_SIGNATURE_INVALID
        let mut bad_sig = fx.manifest.clone();
        let mut sig_bytes = decode_hex(&bad_sig.lms_signature_hex).expect("sig hex");
        sig_bytes[8] ^= 0x01;
        bad_sig.lms_signature_hex = encode_hex(&sig_bytes);
        let err = verify_spec_profile_manifest(&bad_sig, &fx.pubkey, &fx.resolved_imports)
            .expect_err("1-bit tampered LMS signature MUST fail");
        assert_eq!(err.code, E_MANIFEST_SIGNATURE_INVALID);

        // 1-bit tamper on LMS public key root T[1] -> E_MANIFEST_SIGNATURE_INVALID
        let mut pub_bytes = fx.pubkey.to_bytes();
        pub_bytes[55] ^= 0x01;
        let bad_pubkey = LmsPublicKey::from_bytes(&pub_bytes).expect("parse tampered pubkey");
        let err = verify_spec_profile_manifest(&fx.manifest, &bad_pubkey, &fx.resolved_imports)
            .expect_err("1-bit tampered LMS pubkey MUST fail");
        assert_eq!(err.code, E_MANIFEST_SIGNATURE_INVALID);

        // Malformed LMS signature (OOB leaf q = 32) -> E_MANIFEST_SIGNATURE_MALFORMED
        let mut bad_q = fx.manifest.clone();
        let mut q_bytes = decode_hex(&bad_q.lms_signature_hex).expect("sig hex");
        q_bytes[0..4].copy_from_slice(&32u32.to_be_bytes());
        bad_q.lms_signature_hex = encode_hex(&q_bytes);
        let err = verify_spec_profile_manifest(&bad_q, &fx.pubkey, &fx.resolved_imports)
            .expect_err("OOB leaf index MUST fail");
        assert_eq!(err.code, E_MANIFEST_SIGNATURE_MALFORMED);
    }

    #[test]
    fn manifest_json_rejects_duplicate_keys_unknown_fields_and_unresolved_imports() {
        let fx = build_signed_fixture();
        let valid_json = serde_json::to_string(&fx.manifest).expect("serialize");

        // 1. Duplicate JSON key -> E_MANIFEST_DUPLICATE_JSON_KEY
        let dup_json = format!(
            "{{\"max_stack_bytes\": 9999, {}",
            &valid_json[1..]
        );
        let err = verify_spec_profile_manifest_json(&dup_json, &fx.pubkey, &fx.resolved_imports)
            .expect_err("duplicate JSON key MUST fail closed");
        assert_eq!(err.code, E_MANIFEST_DUPLICATE_JSON_KEY);

        // 2. Unknown JSON field -> E_MANIFEST_UNKNOWN_JSON_FIELD
        let unk_json = format!(
            "{{\"evil_backdoor\": true, {}",
            &valid_json[1..]
        );
        let err = verify_spec_profile_manifest_json(&unk_json, &fx.pubkey, &fx.resolved_imports)
            .expect_err("unknown JSON field MUST fail closed");
        assert_eq!(err.code, E_MANIFEST_UNKNOWN_JSON_FIELD);

        // 3. Valid LMS-signed manifest with missing SwImportId in consumer catalog -> E_MANIFEST_SW_IMPORT_UNRESOLVED
        let partial_catalog = &fx.resolved_imports[..1];
        let err = verify_spec_profile_manifest(&fx.manifest, &fx.pubkey, partial_catalog)
            .expect_err("unresolved SwImportId MUST fail closed");
        assert_eq!(err.code, E_MANIFEST_SW_IMPORT_UNRESOLVED);

        // 4. Duplicate SwImportId in allowed_sw_imports -> E_MANIFEST_SW_IMPORT_DUPLICATE
        let mut dup_imp = fx.manifest.clone();
        dup_imp.allowed_sw_imports[1] = dup_imp.allowed_sw_imports[0].clone();
        let err = verify_spec_profile_manifest(&dup_imp, &fx.pubkey, &fx.resolved_imports)
            .expect_err("duplicate SwImportId MUST fail closed");
        assert_eq!(err.code, E_MANIFEST_SW_IMPORT_DUPLICATE);

        // 5. Wrong schema -> E_MANIFEST_SCHEMA_MISMATCH
        let mut bad_schema = fx.manifest.clone();
        bad_schema.schema = "noble-pcc-spec-profile-manifest/v99".to_string();
        assert_eq!(
            verify_spec_profile_manifest(&bad_schema, &fx.pubkey, &fx.resolved_imports)
                .unwrap_err()
                .code,
            E_MANIFEST_SCHEMA_MISMATCH
        );

        // 6. Wrong signature_kind -> E_MANIFEST_SIGNATURE_KIND_MISMATCH
        let mut bad_kind = fx.manifest.clone();
        bad_kind.signature_kind = "ed25519_legacy".to_string();
        assert_eq!(
            verify_spec_profile_manifest(&bad_kind, &fx.pubkey, &fx.resolved_imports)
                .unwrap_err()
                .code,
            E_MANIFEST_SIGNATURE_KIND_MISMATCH
        );

        // 7. Uppercase hex in spec_id -> E_MANIFEST_INVALID_HEX
        let mut upper_hex = fx.manifest.clone();
        upper_hex.spec_id = upper_hex.spec_id.to_ascii_uppercase();
        assert_eq!(
            verify_spec_profile_manifest(&upper_hex, &fx.pubkey, &fx.resolved_imports)
                .unwrap_err()
                .code,
            E_MANIFEST_INVALID_HEX
        );
    }

    #[test]
    fn bound_obligation_sexp_roundtrip_deterministic_digest_and_fail_closed_negatives() {
        let expr_ast = ObligationExprSexp::And(vec![
            ObligationExprSexp::Eq {
                lhs: Box::new(ObligationExprSexp::App {
                    head: "validateRALinked".to_string(),
                    args: vec![
                        ObligationExprSexp::Hash(hash_label(b"elf-text-artifact/v1")),
                        ObligationExprSexp::BVar(0),
                    ],
                }),
                rhs: Box::new(ObligationExprSexp::Bool(true)),
            },
            ObligationExprSexp::Le {
                lhs: Box::new(ObligationExprSexp::App {
                    head: "peakStackBytes".to_string(),
                    args: vec![ObligationExprSexp::BVar(0)],
                }),
                rhs: Box::new(ObligationExprSexp::Nat(1536)),
            },
        ]);
        let fx = build_signed_fixture_with_target(compute_obligation_expr_blake3(&expr_ast));
        let verified = verify_spec_profile_manifest(&fx.manifest, &fx.pubkey, &fx.resolved_imports)
            .expect("valid manifest");
        let artifact = hash_label(b"elf-text-artifact/v1");
        let thm_ast = *verified.target_theorem_ast_blake3();

        let obligation = BoundObligationSexp::from_verified_manifest(
            &verified,
            artifact,
            vec![
                ObligationClauseSexp::ArtifactBytes {
                    digest: artifact,
                    byte_len: 4096,
                },
                ObligationClauseSexp::StackBound { max_bytes: 1536 },
                ObligationClauseSexp::UnverifiedRxBound { max_bytes: 0 },
                ObligationClauseSexp::ImportBinding {
                    sw_import_id: *fx.resolved_imports[0].as_bytes(),
                    callee_offset: 128,
                },
                ObligationClauseSexp::TheoremTarget {
                    ast_blake3: thm_ast,
                    expr: expr_ast.clone(),
                },
            ],
        )
        .expect("construct BoundObligationSexp");

        let sexp_text = obligation.to_canonical_sexp();
        assert!(sexp_text.starts_with("(noble-obligation 1 "));
        // Pure data contract: NEVER renders Lean keywords like `theorem` or `import`!
        assert!(!sexp_text.contains("theorem "));
        assert!(!sexp_text.contains(":="));

        let reparsed = BoundObligationSexp::parse_and_verify_against_manifest(&sexp_text, &verified)
            .expect("canonical S-expr MUST round-trip and authenticate cleanly");
        assert_eq!(reparsed, obligation);
        assert_eq!(reparsed.canonical_blake3(), obligation.canonical_blake3());
        assert_eq!(
            reparsed.canonical_blake3_hex(),
            obligation.canonical_blake3_hex()
        );

        // Comments and extra whitespace round-trip to the exact same canonical AST & digest!
        let commented = format!("; vermilion-style header comment\n  {sexp_text}  \n");
        let reparsed_ws =
            BoundObligationSexp::parse_and_verify_against_manifest(&commented, &verified)
                .expect("whitespace/commented S-expr MUST parse");
        assert_eq!(reparsed_ws.canonical_blake3(), obligation.canonical_blake3());

        // Fail-closed negative controls covering every `E_SEXP_*` failure mode:
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp("   ; only comment\n")
                .unwrap_err()
                .code,
            E_SEXP_EMPTY_INPUT
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp("(unknown-root 1)")
                .unwrap_err()
                .code,
            E_SEXP_UNKNOWN_HEAD
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&sexp_text.replacen(
                "(noble-obligation 1 ",
                "(noble-obligation 2 ",
                1
            ))
            .unwrap_err()
            .code,
            E_SEXP_UNSUPPORTED_VERSION
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&sexp_text.replacen(
                "(stack-bound 1536)",
                "(evil-clause 1536)",
                1
            ))
            .unwrap_err()
            .code,
            E_SEXP_UNKNOWN_HEAD
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&sexp_text.replacen(
                "(bvar 0)",
                "(evil-expr 0)",
                1
            ))
            .unwrap_err()
            .code,
            E_SEXP_UNKNOWN_HEAD
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&format!("{sexp_text} (extra)"))
                .unwrap_err()
                .code,
            E_SEXP_TRAILING_TOKENS
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&sexp_text[..sexp_text.len() - 1])
                .unwrap_err()
                .code,
            E_SEXP_UNBALANCED_PAREN
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp("(noble-obligation \"unterminated)")
                .unwrap_err()
                .code,
            E_SEXP_UNTERMINATED_STRING
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp("(noble-obligation \"bad\\xescape\")")
                .unwrap_err()
                .code,
            E_SEXP_INVALID_ESCAPE
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp("(noble-obligation @badchar)")
                .unwrap_err()
                .code,
            E_SEXP_UNEXPECTED_CHAR
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&sexp_text.replacen(
                "(max-stack-bytes 1536)",
                "(max-stack-bytes 01536)",
                1
            ))
            .unwrap_err()
            .code,
            E_SEXP_INVALID_INTEGER
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&sexp_text.replacen(
                "(w-xor-x true)",
                "(w-xor-x maybe)",
                1
            ))
            .unwrap_err()
            .code,
            E_SEXP_INVALID_BOOL
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&sexp_text.replacen(
                &encode_hex(&artifact),
                "deadbeef",
                1
            ))
            .unwrap_err()
            .code,
            E_SEXP_INVALID_HEX
        );
        // Duplicate SwImportId in `(sw-imports ...)` -> E_SEXP_DUPLICATE_IMPORT
        let imp0 = fx.resolved_imports[0].to_hex();
        let imp1 = fx.resolved_imports[1].to_hex();
        let dup_imp_sexp = sexp_text.replacen(&imp1, &imp0, 1);
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&dup_imp_sexp)
                .unwrap_err()
                .code,
            E_SEXP_DUPLICATE_IMPORT
        );
        // Excessive nesting depth -> E_SEXP_DEPTH_EXCEEDED
        let deep = format!(
            "{}1{}",
            "(".repeat(MAX_SEXP_DEPTH + 4),
            ")".repeat(MAX_SEXP_DEPTH + 4)
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&deep)
                .unwrap_err()
                .code,
            E_SEXP_DEPTH_EXCEEDED
        );
    }

    #[test]
    fn p1_2_and_p2_2_sexp_manifest_binding_clause_consistency_and_bounds_regression() {
        let fx = build_signed_fixture();
        let verified = verify_spec_profile_manifest(&fx.manifest, &fx.pubkey, &fx.resolved_imports)
            .expect("valid manifest");
        let artifact = hash_label(b"elf-text-artifact/v1");
        let wrong_hash = hash_label(b"wrong-hash/v1");
        let thm_ast = *verified.target_theorem_ast_blake3();

        // P1-2a: Forged manifest_blake3 in S-expr text MUST fail closed with E_SEXP_MANIFEST_MISMATCH
        let valid_ob = BoundObligationSexp::from_verified_manifest(
            &verified,
            artifact,
            vec![
                ObligationClauseSexp::ArtifactBytes {
                    digest: artifact,
                    byte_len: 64,
                },
                ObligationClauseSexp::StackBound { max_bytes: 1024 },
                ObligationClauseSexp::UnverifiedRxBound { max_bytes: 0 },
                ObligationClauseSexp::ImportBinding {
                    sw_import_id: *fx.resolved_imports[0].as_bytes(),
                    callee_offset: 64,
                },
                ObligationClauseSexp::TheoremTarget {
                    ast_blake3: thm_ast,
                    expr: ObligationExprSexp::Bool(true),
                },
            ],
        )
        .expect("consistent obligation");
        let sexp_text = valid_ob.to_canonical_sexp();
        let forged_manifest_sexp = sexp_text.replacen(
            &encode_hex(&fx.manifest_bytes),
            &encode_hex(&wrong_hash),
            1,
        );
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&forged_manifest_sexp)
                .unwrap_err()
                .code,
            E_SEXP_MANIFEST_MISMATCH
        );

        // P1-2b: Self-consistent S-expr with different max_stack_bytes MUST fail verification against `verified`
        let mut alt_manifest = fx.manifest.clone();
        alt_manifest.max_stack_bytes = 2048;
        let alt_digest = recompute_wire_digest(&alt_manifest);
        let alt_sexp = sexp_text
            .replacen(&encode_hex(&fx.manifest_bytes), &alt_digest, 1)
            .replacen("(max-stack-bytes 1536)", "(max-stack-bytes 2048)", 1);
        let untrusted_alt = UntrustedObligationSexp::parse_canonical_sexp(&alt_sexp)
            .expect("self-consistent untrusted S-expr parses to UntrustedObligationSexp only");
        assert_eq!(
            untrusted_alt
                .verify_against_manifest(&verified)
                .unwrap_err()
                .code,
            E_SEXP_MANIFEST_MISMATCH
        );

        // P1-2c: All 5 clause-vs-header consistency violations MUST fail closed with E_SEXP_CLAUSE_MISMATCH
        assert_eq!(
            BoundObligationSexp::from_verified_manifest(
                &verified,
                artifact,
                vec![ObligationClauseSexp::ArtifactBytes {
                    digest: wrong_hash,
                    byte_len: 64,
                }],
            )
            .unwrap_err()
            .code,
            E_SEXP_CLAUSE_MISMATCH
        );
        assert_eq!(
            BoundObligationSexp::from_verified_manifest(
                &verified,
                artifact,
                vec![ObligationClauseSexp::StackBound { max_bytes: 1537 }],
            )
            .unwrap_err()
            .code,
            E_SEXP_CLAUSE_MISMATCH
        );
        assert_eq!(
            BoundObligationSexp::from_verified_manifest(
                &verified,
                artifact,
                vec![ObligationClauseSexp::UnverifiedRxBound { max_bytes: 1 }],
            )
            .unwrap_err()
            .code,
            E_SEXP_CLAUSE_MISMATCH
        );
        assert_eq!(
            BoundObligationSexp::from_verified_manifest(
                &verified,
                artifact,
                vec![ObligationClauseSexp::ImportBinding {
                    sw_import_id: wrong_hash,
                    callee_offset: 0,
                }],
            )
            .unwrap_err()
            .code,
            E_SEXP_CLAUSE_MISMATCH
        );
        assert_eq!(
            BoundObligationSexp::from_verified_manifest(
                &verified,
                artifact,
                vec![ObligationClauseSexp::TheoremTarget {
                    ast_blake3: wrong_hash,
                    expr: ObligationExprSexp::Bool(true),
                }],
            )
            .unwrap_err()
            .code,
            E_SEXP_CLAUSE_MISMATCH
        );
        assert_eq!(
            BoundObligationSexp::from_verified_manifest(
                &verified,
                artifact,
                vec![ObligationClauseSexp::TheoremTarget {
                    ast_blake3: thm_ast,
                    expr: ObligationExprSexp::Bool(false),
                }],
            )
            .unwrap_err()
            .code,
            E_SEXP_CLAUSE_MISMATCH
        );

        // P2-2a: Exact max-depth expression round-trips cleanly; depth + 1 fails E_SEXP_DEPTH_EXCEEDED
        let mut expr_max = ObligationExprSexp::Nat(7);
        for _ in 0..(MAX_SEXP_DEPTH - SEXP_EXPR_BASE_DEPTH) {
            expr_max = ObligationExprSexp::And(vec![expr_max]);
        }
        let fx_depth = build_signed_fixture_with_target(compute_obligation_expr_blake3(&expr_max));
        let verified_depth = verify_spec_profile_manifest(
            &fx_depth.manifest,
            &fx_depth.pubkey,
            &fx_depth.resolved_imports,
        )
        .expect("valid depth manifest");
        let thm_ast_depth = *verified_depth.target_theorem_ast_blake3();
        let max_depth_ob = BoundObligationSexp::from_verified_manifest(
            &verified_depth,
            artifact,
            vec![ObligationClauseSexp::TheoremTarget {
                ast_blake3: thm_ast_depth,
                expr: expr_max.clone(),
            }],
        )
        .expect("exact max-depth expression MUST construct");
        let reparsed_max = BoundObligationSexp::parse_and_verify_against_manifest(
            &max_depth_ob.to_canonical_sexp(),
            &verified_depth,
        )
        .expect("exact max-depth expression MUST round-trip cleanly");
        assert_eq!(reparsed_max, max_depth_ob);

        let too_deep = ObligationExprSexp::And(vec![expr_max]);
        assert_eq!(
            BoundObligationSexp::from_verified_manifest(
                &verified_depth,
                artifact,
                vec![ObligationClauseSexp::TheoremTarget {
                    ast_blake3: thm_ast_depth,
                    expr: too_deep,
                }],
            )
            .unwrap_err()
            .code,
            E_SEXP_DEPTH_EXCEEDED
        );

        // P2-2b: Token length, input length, and app-arg bounds fail closed with E_SEXP_LIMIT_EXCEEDED
        let huge_str = format!("\"{}\"", "a".repeat(MAX_SEXP_TOKEN_LEN + 1));
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&huge_str)
                .unwrap_err()
                .code,
            E_SEXP_LIMIT_EXCEEDED
        );
        let huge_input = " ".repeat(MAX_SEXP_INPUT_BYTES + 1);
        assert_eq!(
            UntrustedObligationSexp::parse_canonical_sexp(&huge_input)
                .unwrap_err()
                .code,
            E_SEXP_LIMIT_EXCEEDED
        );
        let too_many_args = ObligationExprSexp::App {
            head: "f".to_string(),
            args: vec![ObligationExprSexp::Nat(0); MAX_SEXP_APP_ARGS + 1],
        };
        assert_eq!(
            BoundObligationSexp::from_verified_manifest(
                &verified_depth,
                artifact,
                vec![ObligationClauseSexp::TheoremTarget {
                    ast_blake3: thm_ast_depth,
                    expr: too_many_args,
                }],
            )
            .unwrap_err()
            .code,
            E_SEXP_LIMIT_EXCEEDED
        );
    }
}
