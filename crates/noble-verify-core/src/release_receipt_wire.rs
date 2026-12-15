#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` canonical v2 Option B release receipt wire representation
//! and digest computation (`noble-verify-core::release_receipt_wire`).
//!
//! Single source of truth shared by:
//! - `crates/noble-pcc/src/release/receipt.rs` (`ReleaseReceipt`, `UntrustedReceipt`)
//! - `tools/noble-iroh-store/src/witness_adapter.rs` (Option B live-subprocess verifier)
//!
//! Security boundary:
//! - [`ReleaseReceiptWireV2`] is strictly an **UNTRUSTED deserialized wire input** — NEVER a
//!   verified receipt! Parsing a `ReleaseReceiptWireV2` proves ZERO Lean / `nanoda_bin` /
//!   `con-ron` / `leanchecker-paranoid` verification and ONLY feeds
//!   `UntrustedReceipt::revalidate_against` or `witness_adapter` live-subprocess verification.
//! - ZERO `Deserialize` derives on verified proof-witness or receipt types (`ReleaseReceipt`,
//!   `AdmissionReceipt`, `AdmissionCapability`, `VerifiedImplSlot`).
//! - ZERO `#[allow(...)]` attributes, ZERO `..` struct wildcards, ZERO `serde` / POSIX deps.

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use crate::resource_bound::ProvenBound;
use crate::witness_envelope::mini_json::{
    parse_strict_json, parse_u64_decimal_strict, JsonValue, MiniJsonError,
};

/// Canonical schema tag for v2 triple-kernel `ReleaseReceipt`.
pub const RELEASE_RECEIPT_SCHEMA: &str = "noble-pcc-release-receipt/v2";

/// Domain tag for canonical v2 `receipt_blake3` computation over EVERY field.
pub const RELEASE_RECEIPT_DIGEST_DOMAIN: &str = "noble-pcc-release-receipt-digest/v2";

/// Domain separator for canonical `ProvenBound` commitment stored inside
/// `ReleaseReceipt.certified_bound_blake3` (hashed into `receipt_blake3`).
pub const CERTIFIED_BOUND_COMMITMENT_DOMAIN: &str = "noble-certified-bound-commitment/v1";

/// Bounded capacity cap on `axioms` array elements parsed from untrusted wire JSON.
pub const MAX_RECEIPT_AXIOMS: usize = 64;

/// Denial code: untrusted receipt wire bytes are not valid UTF-8.
pub const E_RECEIPT_WIRE_UTF8: &str = "E_RECEIPT_WIRE_UTF8";
/// Denial code: malformed JSON syntax or nesting depth exceeded.
pub const E_RECEIPT_WIRE_JSON_SYNTAX: &str = "E_RECEIPT_WIRE_JSON_SYNTAX";
/// Denial code: duplicate JSON object key rejected fail-closed.
pub const E_RECEIPT_WIRE_DUPLICATE_KEY: &str = "E_RECEIPT_WIRE_DUPLICATE_KEY";
/// Denial code: unknown JSON object field rejected fail-closed (`deny_unknown_fields`).
pub const E_RECEIPT_WIRE_UNKNOWN_FIELD: &str = "E_RECEIPT_WIRE_UNKNOWN_FIELD";
/// Denial code: required JSON object field omitted.
pub const E_RECEIPT_WIRE_MISSING_FIELD: &str = "E_RECEIPT_WIRE_MISSING_FIELD";
/// Denial code: JSON field has wrong type or integer range.
pub const E_RECEIPT_WIRE_INVALID_TYPE: &str = "E_RECEIPT_WIRE_INVALID_TYPE";
/// Denial code: `axioms` list exceeds [`MAX_RECEIPT_AXIOMS`].
pub const E_RECEIPT_WIRE_TOO_MANY_AXIOMS: &str = "E_RECEIPT_WIRE_TOO_MANY_AXIOMS";

const _: () = {
    let a = CERTIFIED_BOUND_COMMITMENT_DOMAIN.as_bytes();
    let b = crate::vcgen_refine_pipeline::CERTIFIED_BOUND_COMMITMENT_DOMAIN.as_bytes();
    assert!(a.len() == b.len());
    let mut i = 0;
    while i < a.len() {
        assert!(a[i] == b[i]);
        i += 1;
    }
};

/// Fail-closed wire parsing error for [`ReleaseReceiptWireV2`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseReceiptWireError {
    pub code: &'static str,
    pub message: String,
}

impl ReleaseReceiptWireError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ReleaseReceiptWireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for ReleaseReceiptWireError {}

/// Compute the canonical `ProvenBound` commitment digest committed inside `certified_bound_blake3`.
pub fn compute_certified_bound_blake3(
    claim_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    unit: &str,
    accounting_rule: &str,
    execution_model: &str,
    expr_json: &str,
    theorem_ref: &str,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(CERTIFIED_BOUND_COMMITMENT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(claim_id);
    h.update(artifact_blake3);
    for field in [
        unit,
        accounting_rule,
        execution_model,
        expr_json.trim(),
        theorem_ref.trim(),
    ] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

/// Compute the canonical `certified_bound_blake3` commitment for a validated [`ProvenBound`].
pub fn compute_proven_bound_commitment(
    claim_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    bound: &ProvenBound,
) -> [u8; 32] {
    compute_certified_bound_blake3(
        claim_id,
        artifact_blake3,
        bound.unit().as_str(),
        bound.accounting_rule().as_str(),
        bound.execution_model().label(),
        &bound.expr().to_canonical_json(),
        bound.theorem_ref(),
    )
}

/// Borrowed core field view hashed into `receipt_blake3` by [`compute_receipt_blake3_with_bound`].
pub struct ReceiptDigestInput<'a> {
    pub schema: &'a str,
    pub subject_kind: &'a str,
    pub trust_model: &'a str,
    pub artifact_blake3: &'a str,
    pub claim_id: &'a str,
    pub source_closure_blake3: &'a str,
    pub base_closure_blake3: &'a str,
    pub export_blake3: &'a str,
    pub lean_binary_sha256: &'a str,
    pub libleanshared_sha256: &'a str,
    pub leanexport_sha256: &'a str,
    pub nanoda_sha256: &'a str,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_sha256: &'a str,
    pub con_ron_declarations_checked: usize,
    pub leanchecker_paranoid_sha256: &'a str,
    pub axioms: &'a [String],
}

/// Canonical v2 digest over EVERY receipt field including optional `verification_depth`,
/// `statement_authority`, and `certified_bound_blake3` (ZERO `..` wildcards!).
///
/// Backwards-compatible when any of the three optional metadata tags is `None`.
pub fn compute_receipt_blake3_with_bound(
    input: ReceiptDigestInput<'_>,
    verification_depth_str: Option<&str>,
    statement_authority_str: Option<&str>,
    certified_bound_blake3: Option<&str>,
) -> String {
    let ReceiptDigestInput {
        schema,
        subject_kind,
        trust_model,
        artifact_blake3,
        claim_id,
        source_closure_blake3,
        base_closure_blake3,
        export_blake3,
        lean_binary_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256,
        nanoda_stack_size_bytes,
        con_ron_sha256,
        con_ron_declarations_checked,
        leanchecker_paranoid_sha256,
        axioms,
    } = input;

    let mut h = blake3::Hasher::new();
    h.update(RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    for field in [
        schema,
        subject_kind,
        trust_model,
        artifact_blake3,
        claim_id,
        source_closure_blake3,
        base_closure_blake3,
        export_blake3,
        lean_binary_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256,
        con_ron_sha256,
        leanchecker_paranoid_sha256,
    ] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&nanoda_stack_size_bytes.to_le_bytes());
    h.update(&(con_ron_declarations_checked as u64).to_le_bytes());
    h.update(&(axioms.len() as u64).to_le_bytes());
    for ax in axioms {
        h.update(&(ax.len() as u64).to_le_bytes());
        h.update(ax.as_bytes());
        h.update(&[0u8]);
    }
    for (tag_label, opt_val) in [
        (&b"verification_depth\0"[..], verification_depth_str),
        (&b"statement_authority\0"[..], statement_authority_str),
        (&b"certified_bound_blake3\0"[..], certified_bound_blake3),
    ] {
        if let Some(val) = opt_val {
            h.update(tag_label);
            h.update(&(val.len() as u64).to_le_bytes());
            h.update(val.as_bytes());
            h.update(&[0u8]);
        }
    }
    h.finalize().to_hex().to_string()
}

/// Strictly **UNTRUSTED** deserialized wire representation of a `noble-pcc-release-receipt/v2`
/// JSON object.
///
/// **WARNING — ZERO VERIFICATION AUTHORITY:**
/// Parsing or holding a [`ReleaseReceiptWireV2`] proves **ZERO** verification, **ZERO** kernel
/// replay, and **ZERO** policy compliance. It exists ONLY as an untrusted wire input feeding
/// `UntrustedReceipt::revalidate_against` or `witness_adapter` live-subprocess verification.
/// Verified receipt / admission types (`ReleaseReceipt`, `AdmissionReceipt`,
/// `AdmissionCapability`, `VerifiedImplSlot`) MUST NEVER derive `Deserialize`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseReceiptWireV2 {
    pub schema: String,
    pub subject_kind: String,
    pub trust_model: String,
    pub verification_depth: Option<String>,
    pub statement_authority: Option<String>,
    pub certified_bound_blake3: Option<String>,
    pub artifact_blake3: String,
    pub claim_id: String,
    pub source_closure_blake3: String,
    pub base_closure_blake3: String,
    pub export_blake3: String,
    pub lean_binary_sha256: String,
    pub libleanshared_sha256: String,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_sha256: String,
    pub con_ron_declarations_checked: usize,
    pub leanchecker_paranoid_sha256: String,
    pub axioms: Vec<String>,
    pub receipt_blake3: String,
}

const KNOWN_WIRE_FIELDS: [&str; 21] = [
    "schema",
    "subject_kind",
    "trust_model",
    "verification_depth",
    "statement_authority",
    "certified_bound_blake3",
    "artifact_blake3",
    "claim_id",
    "source_closure_blake3",
    "base_closure_blake3",
    "export_blake3",
    "lean_binary_sha256",
    "libleanshared_sha256",
    "leanexport_sha256",
    "nanoda_sha256",
    "nanoda_stack_size_bytes",
    "con_ron_sha256",
    "con_ron_declarations_checked",
    "leanchecker_paranoid_sha256",
    "axioms",
    "receipt_blake3",
];

fn req_str(
    map: &BTreeMap<String, JsonValue>,
    key: &'static str,
) -> Result<String, ReleaseReceiptWireError> {
    let val = map.get(key).ok_or_else(|| {
        ReleaseReceiptWireError::new(
            E_RECEIPT_WIRE_MISSING_FIELD,
            format!("missing required receipt field `{key}`"),
        )
    })?;
    match val {
        JsonValue::Str(s) => Ok(s.clone()),
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::IntRaw(_)
        | JsonValue::Array(_)
        | JsonValue::Object(_) => Err(ReleaseReceiptWireError::new(
            E_RECEIPT_WIRE_INVALID_TYPE,
            format!("receipt field `{key}` must be a JSON string"),
        )),
    }
}

fn opt_str(
    map: &BTreeMap<String, JsonValue>,
    key: &'static str,
) -> Result<Option<String>, ReleaseReceiptWireError> {
    match map.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Str(s)) => Ok(Some(s.clone())),
        Some(
            JsonValue::Bool(_)
            | JsonValue::IntRaw(_)
            | JsonValue::Array(_)
            | JsonValue::Object(_),
        ) => Err(ReleaseReceiptWireError::new(
            E_RECEIPT_WIRE_INVALID_TYPE,
            format!("optional receipt field `{key}` must be a JSON string or null"),
        )),
    }
}

fn req_u64(
    map: &BTreeMap<String, JsonValue>,
    key: &'static str,
) -> Result<u64, ReleaseReceiptWireError> {
    let val = map.get(key).ok_or_else(|| {
        ReleaseReceiptWireError::new(
            E_RECEIPT_WIRE_MISSING_FIELD,
            format!("missing required receipt field `{key}`"),
        )
    })?;
    match val {
        JsonValue::IntRaw(raw) => parse_u64_decimal_strict(raw).map_err(|e| {
            ReleaseReceiptWireError::new(
                E_RECEIPT_WIRE_INVALID_TYPE,
                format!("invalid unsigned integer for `{key}`: {e:?}"),
            )
        }),
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::Str(_)
        | JsonValue::Array(_)
        | JsonValue::Object(_) => Err(ReleaseReceiptWireError::new(
            E_RECEIPT_WIRE_INVALID_TYPE,
            format!("receipt field `{key}` must be an unsigned JSON integer"),
        )),
    }
}

fn req_usize(
    map: &BTreeMap<String, JsonValue>,
    key: &'static str,
) -> Result<usize, ReleaseReceiptWireError> {
    let v = req_u64(map, key)?;
    usize::try_from(v).map_err(|_| {
        ReleaseReceiptWireError::new(
            E_RECEIPT_WIRE_INVALID_TYPE,
            format!("receipt field `{key}` value `{v}` exceeds usize::MAX"),
        )
    })
}

fn req_string_array(
    map: &BTreeMap<String, JsonValue>,
    key: &'static str,
) -> Result<Vec<String>, ReleaseReceiptWireError> {
    let val = map.get(key).ok_or_else(|| {
        ReleaseReceiptWireError::new(
            E_RECEIPT_WIRE_MISSING_FIELD,
            format!("missing required receipt field `{key}`"),
        )
    })?;
    let items = match val {
        JsonValue::Array(items) => items,
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::IntRaw(_)
        | JsonValue::Str(_)
        | JsonValue::Object(_) => {
            return Err(ReleaseReceiptWireError::new(
                E_RECEIPT_WIRE_INVALID_TYPE,
                format!("receipt field `{key}` must be a JSON array of strings"),
            ));
        }
    };
    if items.len() > MAX_RECEIPT_AXIOMS {
        return Err(ReleaseReceiptWireError::new(
            E_RECEIPT_WIRE_TOO_MANY_AXIOMS,
            format!(
                "receipt field `{key}` length {} exceeds cap {}",
                items.len(),
                MAX_RECEIPT_AXIOMS
            ),
        ));
    }
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        match item {
            JsonValue::Str(s) => out.push(s.clone()),
            JsonValue::Null
            | JsonValue::Bool(_)
            | JsonValue::IntRaw(_)
            | JsonValue::Array(_)
            | JsonValue::Object(_) => {
                return Err(ReleaseReceiptWireError::new(
                    E_RECEIPT_WIRE_INVALID_TYPE,
                    format!("every element of receipt field `{key}` must be a JSON string"),
                ));
            }
        }
    }
    Ok(out)
}

impl ReleaseReceiptWireV2 {
    /// Parse an untrusted UTF-8 JSON object into [`ReleaseReceiptWireV2`].
    ///
    /// Strictly fail-closed: rejects duplicate object keys, unknown fields, missing required
    /// fields, wrong JSON types, negative/overflow integers, and `axioms.len() > MAX_RECEIPT_AXIOMS`.
    pub fn from_json_str(raw: &str) -> Result<Self, ReleaseReceiptWireError> {
        let parsed = parse_strict_json(raw).map_err(|e| match e {
            MiniJsonError::DuplicateKey(k) => ReleaseReceiptWireError::new(
                E_RECEIPT_WIRE_DUPLICATE_KEY,
                format!("duplicate JSON key `{k}` in release receipt"),
            ),
            MiniJsonError::DepthExceeded => ReleaseReceiptWireError::new(
                E_RECEIPT_WIRE_JSON_SYNTAX,
                "release receipt JSON nesting depth exceeded",
            ),
            MiniJsonError::Syntax(msg) | MiniJsonError::IntegerOverflow(msg) => {
                ReleaseReceiptWireError::new(E_RECEIPT_WIRE_JSON_SYNTAX, msg)
            }
        })?;

        let map = parsed.as_object().map_err(|_| {
            ReleaseReceiptWireError::new(
                E_RECEIPT_WIRE_INVALID_TYPE,
                "release receipt JSON root must be an object",
            )
        })?;

        for key in map.keys() {
            if !KNOWN_WIRE_FIELDS.contains(&key.as_str()) {
                return Err(ReleaseReceiptWireError::new(
                    E_RECEIPT_WIRE_UNKNOWN_FIELD,
                    format!("unknown field `{key}` in release receipt wire JSON"),
                ));
            }
        }

        Ok(Self {
            schema: req_str(map, "schema")?,
            subject_kind: req_str(map, "subject_kind")?,
            trust_model: req_str(map, "trust_model")?,
            verification_depth: opt_str(map, "verification_depth")?,
            statement_authority: opt_str(map, "statement_authority")?,
            certified_bound_blake3: opt_str(map, "certified_bound_blake3")?,
            artifact_blake3: req_str(map, "artifact_blake3")?,
            claim_id: req_str(map, "claim_id")?,
            source_closure_blake3: req_str(map, "source_closure_blake3")?,
            base_closure_blake3: req_str(map, "base_closure_blake3")?,
            export_blake3: req_str(map, "export_blake3")?,
            lean_binary_sha256: req_str(map, "lean_binary_sha256")?,
            libleanshared_sha256: req_str(map, "libleanshared_sha256")?,
            leanexport_sha256: req_str(map, "leanexport_sha256")?,
            nanoda_sha256: req_str(map, "nanoda_sha256")?,
            nanoda_stack_size_bytes: req_u64(map, "nanoda_stack_size_bytes")?,
            con_ron_sha256: req_str(map, "con_ron_sha256")?,
            con_ron_declarations_checked: req_usize(map, "con_ron_declarations_checked")?,
            leanchecker_paranoid_sha256: req_str(map, "leanchecker_paranoid_sha256")?,
            axioms: req_string_array(map, "axioms")?,
            receipt_blake3: req_str(map, "receipt_blake3")?,
        })
    }

    /// Parse untrusted UTF-8 JSON bytes into [`ReleaseReceiptWireV2`].
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, ReleaseReceiptWireError> {
        let s = core::str::from_utf8(raw).map_err(|e| {
            ReleaseReceiptWireError::new(
                E_RECEIPT_WIRE_UTF8,
                format!("release receipt wire bytes are not valid UTF-8: {e}"),
            )
        })?;
        Self::from_json_str(s)
    }

    /// Recompute the canonical v2 `receipt_blake3` digest over EVERY field of this wire record
    /// using exhaustive destructuring (ZERO `..` wildcards!).
    pub fn recompute_receipt_blake3(&self) -> String {
        let ReleaseReceiptWireV2 {
            schema,
            subject_kind,
            trust_model,
            verification_depth,
            statement_authority,
            certified_bound_blake3,
            artifact_blake3,
            claim_id,
            source_closure_blake3,
            base_closure_blake3,
            export_blake3,
            lean_binary_sha256,
            libleanshared_sha256,
            leanexport_sha256,
            nanoda_sha256,
            nanoda_stack_size_bytes,
            con_ron_sha256,
            con_ron_declarations_checked,
            leanchecker_paranoid_sha256,
            axioms,
            receipt_blake3: _,
        } = self;

        compute_receipt_blake3_with_bound(
            ReceiptDigestInput {
                schema: schema.as_str(),
                subject_kind: subject_kind.as_str(),
                trust_model: trust_model.as_str(),
                artifact_blake3: artifact_blake3.as_str(),
                claim_id: claim_id.as_str(),
                source_closure_blake3: source_closure_blake3.as_str(),
                base_closure_blake3: base_closure_blake3.as_str(),
                export_blake3: export_blake3.as_str(),
                lean_binary_sha256: lean_binary_sha256.as_str(),
                libleanshared_sha256: libleanshared_sha256.as_str(),
                leanexport_sha256: leanexport_sha256.as_str(),
                nanoda_sha256: nanoda_sha256.as_str(),
                nanoda_stack_size_bytes: *nanoda_stack_size_bytes,
                con_ron_sha256: con_ron_sha256.as_str(),
                con_ron_declarations_checked: *con_ron_declarations_checked,
                leanchecker_paranoid_sha256: leanchecker_paranoid_sha256.as_str(),
                axioms: axioms.as_slice(),
            },
            verification_depth.as_deref(),
            statement_authority.as_deref(),
            certified_bound_blake3.as_deref(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evidence::ExecutionModel;
    use crate::resource_bound::{AccountingRule, BoundExpr, InputDomain, ResourceUnit};
    use crate::vcgen_refine_pipeline::compute_certified_bound_commitment;
    use alloc::vec;

    fn sample_wire() -> ReleaseReceiptWireV2 {
        let mut wire = ReleaseReceiptWireV2 {
            schema: RELEASE_RECEIPT_SCHEMA.to_string(),
            subject_kind: "option_b_verified_export".to_string(),
            trust_model: "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid".to_string(),
            verification_depth: Some("spec_verified".to_string()),
            statement_authority: Some("consumer_generated".to_string()),
            certified_bound_blake3: Some(blake3::hash(b"sample-bound").to_hex().to_string()),
            artifact_blake3: blake3::hash(b"art").to_hex().to_string(),
            claim_id: blake3::hash(b"claim").to_hex().to_string(),
            source_closure_blake3: blake3::hash(b"src").to_hex().to_string(),
            base_closure_blake3: blake3::hash(b"base").to_hex().to_string(),
            export_blake3: blake3::hash(b"exp").to_hex().to_string(),
            lean_binary_sha256: "1".repeat(64),
            libleanshared_sha256: "2".repeat(64),
            leanexport_sha256: "3".repeat(64),
            nanoda_sha256: "4".repeat(64),
            nanoda_stack_size_bytes: 8 * 1024 * 1024,
            con_ron_sha256: "5".repeat(64),
            con_ron_declarations_checked: 1337,
            leanchecker_paranoid_sha256: "6".repeat(64),
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            receipt_blake3: String::new(),
        };
        wire.receipt_blake3 = wire.recompute_receipt_blake3();
        wire
    }

    fn wire_to_json(w: &ReleaseReceiptWireV2) -> String {
        let mut opt_fields = String::new();
        if let Some(ref d) = w.verification_depth {
            opt_fields.push_str(&format!("\"verification_depth\":\"{d}\","));
        }
        if let Some(ref a) = w.statement_authority {
            opt_fields.push_str(&format!("\"statement_authority\":\"{a}\","));
        }
        if let Some(ref b) = w.certified_bound_blake3 {
            opt_fields.push_str(&format!("\"certified_bound_blake3\":\"{b}\","));
        }
        let axioms_json: Vec<String> = w.axioms.iter().map(|a| format!("\"{a}\"")).collect();
        format!(
            concat!(
                "{{\"schema\":\"{}\",\"subject_kind\":\"{}\",\"trust_model\":\"{}\",",
                "{}",
                "\"artifact_blake3\":\"{}\",\"claim_id\":\"{}\",\"source_closure_blake3\":\"{}\",",
                "\"base_closure_blake3\":\"{}\",\"export_blake3\":\"{}\",",
                "\"lean_binary_sha256\":\"{}\",\"libleanshared_sha256\":\"{}\",",
                "\"leanexport_sha256\":\"{}\",\"nanoda_sha256\":\"{}\",",
                "\"nanoda_stack_size_bytes\":{},\"con_ron_sha256\":\"{}\",",
                "\"con_ron_declarations_checked\":{},\"leanchecker_paranoid_sha256\":\"{}\",",
                "\"axioms\":[{}],\"receipt_blake3\":\"{}\"}}"
            ),
            w.schema,
            w.subject_kind,
            w.trust_model,
            opt_fields,
            w.artifact_blake3,
            w.claim_id,
            w.source_closure_blake3,
            w.base_closure_blake3,
            w.export_blake3,
            w.lean_binary_sha256,
            w.libleanshared_sha256,
            w.leanexport_sha256,
            w.nanoda_sha256,
            w.nanoda_stack_size_bytes,
            w.con_ron_sha256,
            w.con_ron_declarations_checked,
            w.leanchecker_paranoid_sha256,
            axioms_json.join(","),
            w.receipt_blake3,
        )
    }

    #[test]
    fn wire_json_roundtrip_and_digest_sensitivity() {
        let wire = sample_wire();
        let json = wire_to_json(&wire);
        let parsed = ReleaseReceiptWireV2::from_json_bytes(json.as_bytes()).expect("parse wire");
        assert_eq!(parsed, wire);
        assert_eq!(parsed.recompute_receipt_blake3(), wire.receipt_blake3);

        // Mutating any optional metadata field alters receipt_blake3.
        let mut no_depth = wire.clone();
        no_depth.verification_depth = None;
        assert_ne!(no_depth.recompute_receipt_blake3(), wire.receipt_blake3);

        let mut legacy_auth = wire.clone();
        legacy_auth.statement_authority = Some("legacy_caller_supplied".to_string());
        assert_ne!(legacy_auth.recompute_receipt_blake3(), wire.receipt_blake3);

        let mut no_bound = wire.clone();
        no_bound.certified_bound_blake3 = None;
        assert_ne!(no_bound.recompute_receipt_blake3(), wire.receipt_blake3);

        // Omitted optional fields parse cleanly as None.
        let mut minimal = wire;
        minimal.verification_depth = None;
        minimal.statement_authority = None;
        minimal.certified_bound_blake3 = None;
        minimal.receipt_blake3 = minimal.recompute_receipt_blake3();
        let min_json = wire_to_json(&minimal);
        let parsed_min = ReleaseReceiptWireV2::from_json_str(&min_json).expect("parse minimal");
        assert_eq!(parsed_min, minimal);
        assert_eq!(parsed_min.recompute_receipt_blake3(), minimal.receipt_blake3);
    }

    #[test]
    fn wire_json_rejects_unknown_duplicate_missing_and_bad_types() {
        let wire = sample_wire();
        let json = wire_to_json(&wire);

        // Unknown field -> E_RECEIPT_WIRE_UNKNOWN_FIELD
        let with_extra = json.replacen('}', ",\"extra_untrusted\":1}", 1);
        let err = ReleaseReceiptWireV2::from_json_str(&with_extra).unwrap_err();
        assert_eq!(err.code, E_RECEIPT_WIRE_UNKNOWN_FIELD);

        // Duplicate key -> E_RECEIPT_WIRE_DUPLICATE_KEY
        let with_dup = json.replacen('}', ",\"schema\":\"noble-pcc-release-receipt/v2\"}", 1);
        let err = ReleaseReceiptWireV2::from_json_str(&with_dup).unwrap_err();
        assert_eq!(err.code, E_RECEIPT_WIRE_DUPLICATE_KEY);

        // Missing required field -> E_RECEIPT_WIRE_MISSING_FIELD
        let missing_schema = json.replace(
            "\"schema\":\"noble-pcc-release-receipt/v2\",",
            "",
        );
        let err = ReleaseReceiptWireV2::from_json_str(&missing_schema).unwrap_err();
        assert_eq!(err.code, E_RECEIPT_WIRE_MISSING_FIELD);

        // String where integer required -> E_RECEIPT_WIRE_INVALID_TYPE
        let bad_int = json.replace(
            "\"nanoda_stack_size_bytes\":8388608",
            "\"nanoda_stack_size_bytes\":\"8388608\"",
        );
        let err = ReleaseReceiptWireV2::from_json_str(&bad_int).unwrap_err();
        assert_eq!(err.code, E_RECEIPT_WIRE_INVALID_TYPE);

        // Non-UTF-8 bytes -> E_RECEIPT_WIRE_UTF8
        let err = ReleaseReceiptWireV2::from_json_bytes(&[0xff, 0xfe]).unwrap_err();
        assert_eq!(err.code, E_RECEIPT_WIRE_UTF8);
    }

    #[test]
    fn proven_bound_commitment_matches_vcgen_pipeline_bit_exact() {
        let claim_id = *blake3::hash(b"claim-parity").as_bytes();
        let artifact_blake3 = *blake3::hash(b"artifact-parity").as_bytes();
        let dom = InputDomain::new("parity_dom", BTreeMap::new()).expect("domain");
        let bound = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom,
            BoundExpr::Const(64),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "NobleCert.parity_bound".to_string(),
        )
        .expect("bound");
        let a = compute_proven_bound_commitment(&claim_id, &artifact_blake3, &bound);
        let b = compute_certified_bound_commitment(&claim_id, &artifact_blake3, &bound);
        assert_eq!(a, b);
    }
}
