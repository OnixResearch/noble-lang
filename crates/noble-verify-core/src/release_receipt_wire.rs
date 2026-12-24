#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` canonical v2 Option B release receipt wire representation
//! and digest computation (`noble-verify-core::release_receipt_wire`).
//!
//! [`ReleaseReceiptWireV2`] is strictly an **UNTRUSTED deserialized wire input** — NEVER a
//! verified receipt! Zero `Deserialize` on verified proof-witness or receipt types.

use alloc::{collections::BTreeMap, format, string::{String, ToString}, vec::Vec};

use crate::recipe::{define_coded_error, hash_domain, hash_len_cstr};
use crate::resource_bound::ProvenBound;
use crate::witness_envelope::mini_json::{
    parse_strict_json, parse_u64_decimal_strict, JsonValue, MiniJsonError,
};

pub const RELEASE_RECEIPT_SCHEMA: &str = "noble-pcc-release-receipt/v2";
pub const RELEASE_RECEIPT_DIGEST_DOMAIN: &str = "noble-pcc-release-receipt-digest/v2";
pub const CERTIFIED_BOUND_COMMITMENT_DOMAIN: &str = "noble-certified-bound-commitment/v1";
pub const MAX_RECEIPT_AXIOMS: usize = 64;

pub const E_RECEIPT_WIRE_UTF8: &str = "E_RECEIPT_WIRE_UTF8";
pub const E_RECEIPT_WIRE_JSON_SYNTAX: &str = "E_RECEIPT_WIRE_JSON_SYNTAX";
pub const E_RECEIPT_WIRE_DUPLICATE_KEY: &str = "E_RECEIPT_WIRE_DUPLICATE_KEY";
pub const E_RECEIPT_WIRE_UNKNOWN_FIELD: &str = "E_RECEIPT_WIRE_UNKNOWN_FIELD";
pub const E_RECEIPT_WIRE_MISSING_FIELD: &str = "E_RECEIPT_WIRE_MISSING_FIELD";
pub const E_RECEIPT_WIRE_INVALID_TYPE: &str = "E_RECEIPT_WIRE_INVALID_TYPE";
pub const E_RECEIPT_WIRE_TOO_MANY_AXIOMS: &str = "E_RECEIPT_WIRE_TOO_MANY_AXIOMS";

define_coded_error!(ReleaseReceiptWireError, core_error);

pub fn compute_certified_bound_blake3(
    claim_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    unit: &str,
    accounting_rule: &str,
    execution_model: &str,
    expr_json: &str,
    theorem_ref: &str,
) -> [u8; 32] {
    let mut h = hash_domain(CERTIFIED_BOUND_COMMITMENT_DOMAIN);
    h.update(claim_id);
    h.update(artifact_blake3);
    for field in [unit, accounting_rule, execution_model, expr_json.trim(), theorem_ref.trim()] {
        hash_len_cstr(&mut h, field);
    }
    *h.finalize().as_bytes()
}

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

pub fn compute_receipt_blake3_with_bound(
    input: ReceiptDigestInput<'_>,
    verification_depth_str: Option<&str>,
    statement_authority_str: Option<&str>,
    certified_bound_blake3: Option<&str>,
) -> String {
    let ReceiptDigestInput {
        schema, subject_kind, trust_model, artifact_blake3, claim_id, source_closure_blake3,
        base_closure_blake3, export_blake3, lean_binary_sha256, libleanshared_sha256,
        leanexport_sha256, nanoda_sha256, nanoda_stack_size_bytes, con_ron_sha256,
        con_ron_declarations_checked, leanchecker_paranoid_sha256, axioms,
    } = input;
    let mut h = hash_domain(RELEASE_RECEIPT_DIGEST_DOMAIN);
    for field in [
        schema, subject_kind, trust_model, artifact_blake3, claim_id, source_closure_blake3,
        base_closure_blake3, export_blake3, lean_binary_sha256, libleanshared_sha256,
        leanexport_sha256, nanoda_sha256, con_ron_sha256, leanchecker_paranoid_sha256,
    ] {
        hash_len_cstr(&mut h, field);
    }
    h.update(&nanoda_stack_size_bytes.to_le_bytes());
    h.update(&(con_ron_declarations_checked as u64).to_le_bytes());
    h.update(&(axioms.len() as u64).to_le_bytes());
    for ax in axioms { hash_len_cstr(&mut h, ax); }
    for (tag_label, opt_val) in [
        (&b"verification_depth\0"[..], verification_depth_str),
        (&b"statement_authority\0"[..], statement_authority_str),
        (&b"certified_bound_blake3\0"[..], certified_bound_blake3),
    ] {
        if let Some(val) = opt_val {
            h.update(tag_label);
            hash_len_cstr(&mut h, val);
        }
    }
    h.finalize().to_hex().to_string()
}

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
    "schema", "subject_kind", "trust_model", "verification_depth", "statement_authority",
    "certified_bound_blake3", "artifact_blake3", "claim_id", "source_closure_blake3",
    "base_closure_blake3", "export_blake3", "lean_binary_sha256", "libleanshared_sha256",
    "leanexport_sha256", "nanoda_sha256", "nanoda_stack_size_bytes", "con_ron_sha256",
    "con_ron_declarations_checked", "leanchecker_paranoid_sha256", "axioms", "receipt_blake3",
];

fn get_req<'a>(map: &'a BTreeMap<String, JsonValue>, key: &'static str) -> Result<&'a JsonValue, ReleaseReceiptWireError> {
    map.get(key).ok_or_else(|| ReleaseReceiptWireError::new(E_RECEIPT_WIRE_MISSING_FIELD, format!("missing required receipt field `{key}`")))
}

fn req_str(map: &BTreeMap<String, JsonValue>, key: &'static str) -> Result<String, ReleaseReceiptWireError> {
    get_req(map, key)?.as_str().map(str::to_string)
        .map_err(|_| ReleaseReceiptWireError::new(E_RECEIPT_WIRE_INVALID_TYPE, format!("receipt field `{key}` must be a JSON string")))
}

fn opt_str(map: &BTreeMap<String, JsonValue>, key: &'static str) -> Result<Option<String>, ReleaseReceiptWireError> {
    match map.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => v.as_str().map(|s| Some(s.to_string()))
            .map_err(|_| ReleaseReceiptWireError::new(E_RECEIPT_WIRE_INVALID_TYPE, format!("optional receipt field `{key}` must be a JSON string or null"))),
    }
}

fn req_u64(map: &BTreeMap<String, JsonValue>, key: &'static str) -> Result<u64, ReleaseReceiptWireError> {
    match get_req(map, key)? {
        JsonValue::IntRaw(raw) => parse_u64_decimal_strict(raw)
            .map_err(|e| ReleaseReceiptWireError::new(E_RECEIPT_WIRE_INVALID_TYPE, format!("invalid unsigned integer for `{key}`: {e:?}"))),
        JsonValue::Null | JsonValue::Bool(_) | JsonValue::Str(_) | JsonValue::Array(_) | JsonValue::Object(_) => {
            Err(ReleaseReceiptWireError::new(E_RECEIPT_WIRE_INVALID_TYPE, format!("receipt field `{key}` must be an unsigned JSON integer")))
        }
    }
}

fn req_usize(map: &BTreeMap<String, JsonValue>, key: &'static str) -> Result<usize, ReleaseReceiptWireError> {
    let v = req_u64(map, key)?;
    usize::try_from(v).map_err(|_| ReleaseReceiptWireError::new(E_RECEIPT_WIRE_INVALID_TYPE, format!("receipt field `{key}` value `{v}` exceeds usize::MAX")))
}

fn req_string_array(map: &BTreeMap<String, JsonValue>, key: &'static str) -> Result<Vec<String>, ReleaseReceiptWireError> {
    let items = get_req(map, key)?.as_array()
        .map_err(|_| ReleaseReceiptWireError::new(E_RECEIPT_WIRE_INVALID_TYPE, format!("receipt field `{key}` must be a JSON array of strings")))?;
    if items.len() > MAX_RECEIPT_AXIOMS {
        return Err(ReleaseReceiptWireError::new(E_RECEIPT_WIRE_TOO_MANY_AXIOMS, format!("receipt field `{key}` length {} exceeds cap {MAX_RECEIPT_AXIOMS}", items.len())));
    }
    items.iter().map(|item| {
        item.as_str().map(str::to_string)
            .map_err(|_| ReleaseReceiptWireError::new(E_RECEIPT_WIRE_INVALID_TYPE, format!("every element of receipt field `{key}` must be a JSON string")))
    }).collect()
}

impl ReleaseReceiptWireV2 {
    pub fn from_json_str(raw: &str) -> Result<Self, ReleaseReceiptWireError> {
        let parsed = parse_strict_json(raw).map_err(|e| match e {
            MiniJsonError::DuplicateKey(k) => ReleaseReceiptWireError::new(E_RECEIPT_WIRE_DUPLICATE_KEY, format!("duplicate JSON key `{k}` in release receipt")),
            MiniJsonError::DepthExceeded => ReleaseReceiptWireError::new(E_RECEIPT_WIRE_JSON_SYNTAX, "release receipt JSON nesting depth exceeded"),
            MiniJsonError::Syntax(msg) | MiniJsonError::IntegerOverflow(msg) => ReleaseReceiptWireError::new(E_RECEIPT_WIRE_JSON_SYNTAX, msg),
        })?;
        let map = if noble_pcc_elf_core::tcb_parsers::strict_json_core::validate_strict_json_document(raw.as_bytes(), 64).is_ok() {
            parsed.as_object()
        } else {
            Err(MiniJsonError::Syntax(String::from("strict json")))
        }.map_err(|_| ReleaseReceiptWireError::new(E_RECEIPT_WIRE_INVALID_TYPE, "release receipt JSON root must be an object"))?;

        for key in map.keys() {
            if !KNOWN_WIRE_FIELDS.contains(&key.as_str()) {
                return Err(ReleaseReceiptWireError::new(E_RECEIPT_WIRE_UNKNOWN_FIELD, format!("unknown field `{key}` in release receipt wire JSON")));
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

    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, ReleaseReceiptWireError> {
        let s = core::str::from_utf8(raw)
            .map_err(|e| ReleaseReceiptWireError::new(E_RECEIPT_WIRE_UTF8, format!("release receipt wire bytes are not valid UTF-8: {e}")))?;
        Self::from_json_str(s)
    }

    pub fn recompute_receipt_blake3(&self) -> String {
        let Self {
            schema, subject_kind, trust_model, verification_depth, statement_authority,
            certified_bound_blake3, artifact_blake3, claim_id, source_closure_blake3,
            base_closure_blake3, export_blake3, lean_binary_sha256, libleanshared_sha256,
            leanexport_sha256, nanoda_sha256, nanoda_stack_size_bytes, con_ron_sha256,
            con_ron_declarations_checked, leanchecker_paranoid_sha256, axioms, receipt_blake3: _,
        } = self;
        compute_receipt_blake3_with_bound(
            ReceiptDigestInput {
                schema, subject_kind, trust_model, artifact_blake3, claim_id,
                source_closure_blake3, base_closure_blake3, export_blake3, lean_binary_sha256,
                libleanshared_sha256, leanexport_sha256, nanoda_sha256,
                nanoda_stack_size_bytes: *nanoda_stack_size_bytes, con_ron_sha256,
                con_ron_declarations_checked: *con_ron_declarations_checked,
                leanchecker_paranoid_sha256, axioms,
            },
            verification_depth.as_deref(),
            statement_authority.as_deref(),
            certified_bound_blake3.as_deref(),
        )
    }
}
