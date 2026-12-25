#![forbid(unsafe_code)]
use crate::{
    recipe::*,
    resource_bound::ProvenBound,
    witness_envelope::{mini_json::*, MAX_STRICT_JSON_DEPTH},
};
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use noble_pcc_elf_core::tcb_parsers::strict_json_core::{
    validate_strict_json_document, StrictJsonCoreError,
};
pub const RELEASE_RECEIPT_SCHEMA: &str = "noble-pcc-release-receipt/v2";
pub const RELEASE_RECEIPT_DIGEST_DOMAIN: &str = "noble-pcc-release-receipt-digest/v2";
pub const CERTIFIED_BOUND_COMMITMENT_DOMAIN: &str = "noble-certified-bound-commitment/v1";
pub const MAX_RECEIPT_AXIOMS: usize = 64;
pub_err_codes!(
    E_RECEIPT_WIRE_UTF8,
    E_RECEIPT_WIRE_JSON_SYNTAX,
    E_RECEIPT_WIRE_DUPLICATE_KEY,
    E_RECEIPT_WIRE_UNKNOWN_FIELD,
    E_RECEIPT_WIRE_MISSING_FIELD,
    E_RECEIPT_WIRE_INVALID_TYPE,
    E_RECEIPT_WIRE_TOO_MANY_AXIOMS
);
define_coded_error!(ReleaseReceiptWireError, core_error);
impl JsonErrMap for ReleaseReceiptWireError {
    fn from_json(err: MiniJsonError) -> Self {
        match err {
            MiniJsonError::DuplicateKey(k) => {
                Self::new(E_RECEIPT_WIRE_DUPLICATE_KEY, format!("duplicate key `{k}`"))
            }
            MiniJsonError::DepthExceeded => {
                Self::new(E_RECEIPT_WIRE_JSON_SYNTAX, "JSON depth exceeded")
            }
            MiniJsonError::Syntax(m) | MiniJsonError::IntegerOverflow(m) => {
                Self::new(E_RECEIPT_WIRE_INVALID_TYPE, m)
            }
        }
    }
    fn missing(k: &str, _: &str) -> Self {
        Self::new(E_RECEIPT_WIRE_MISSING_FIELD, format!("missing `{k}`"))
    }
    fn unknown(k: &str, _: &str) -> Self {
        Self::new(E_RECEIPT_WIRE_UNKNOWN_FIELD, format!("unknown field `{k}`"))
    }
}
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
    hash_slices(&mut h, &[claim_id, artifact_blake3]);
    for f in [
        unit,
        accounting_rule,
        execution_model,
        expr_json.trim(),
        theorem_ref.trim(),
    ] {
        hash_len_cstr(&mut h, f);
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
    let mut h = hash_domain(RELEASE_RECEIPT_DIGEST_DOMAIN);
    for f in [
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
        hash_len_cstr(&mut h, f);
    }
    for v in [
        nanoda_stack_size_bytes,
        con_ron_declarations_checked as u64,
        axioms.len() as u64,
    ] {
        hash_u64(&mut h, v);
    }
    for ax in axioms {
        hash_len_cstr(&mut h, ax);
    }
    for (tag, opt) in [
        (&b"verification_depth\0"[..], verification_depth_str),
        (&b"statement_authority\0"[..], statement_authority_str),
        (&b"certified_bound_blake3\0"[..], certified_bound_blake3),
    ] {
        if let Some(val) = opt {
            h.update(tag);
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
fn req_int(o: StrictObj<'_>, k: &str) -> Result<u64, ReleaseReceiptWireError> {
    match o.req::<ReleaseReceiptWireError>(k)? {
        JsonValue::IntRaw(r) => parse_u64_decimal_strict(r).map_err(|e| {
            ReleaseReceiptWireError::new(
                E_RECEIPT_WIRE_INVALID_TYPE,
                format!("`{k}` bad u64: {e:?}"),
            )
        }),
        _ => Err(ReleaseReceiptWireError::new(
            E_RECEIPT_WIRE_INVALID_TYPE,
            format!("`{k}` must be u64"),
        )),
    }
}
fn opt_str(o: StrictObj<'_>, k: &str) -> Result<Option<String>, ReleaseReceiptWireError> {
    o.opt_with(k, |v| {
        v.as_str()
            .map(str::to_string)
            .map_err(ReleaseReceiptWireError::from_json)
    })
}
impl ReleaseReceiptWireV2 {
    pub fn from_json_str(raw: &str) -> Result<Self, ReleaseReceiptWireError> {
        if let Err(err) = validate_strict_json_document(raw.as_bytes(), MAX_STRICT_JSON_DEPTH) {
            return Err(ReleaseReceiptWireError::new(
                if matches!(err, StrictJsonCoreError::DuplicateKey) {
                    E_RECEIPT_WIRE_DUPLICATE_KEY
                } else {
                    E_RECEIPT_WIRE_JSON_SYNTAX
                },
                format!("strict JSON: {err:?}"),
            ));
        }
        let parsed = parse_strict_json(raw).map_err(|e| {
            ReleaseReceiptWireError::new(
                if matches!(e, MiniJsonError::DuplicateKey(_)) {
                    E_RECEIPT_WIRE_DUPLICATE_KEY
                } else {
                    E_RECEIPT_WIRE_JSON_SYNTAX
                },
                format!("{e:?}"),
            )
        })?;
        let o =
            StrictObj::from_val::<ReleaseReceiptWireError>(&parsed, &KNOWN_WIRE_FIELDS, "receipt")?;
        let con_ron_declarations_checked =
            usize::try_from(req_int(o, "con_ron_declarations_checked")?).map_err(|_| {
                ReleaseReceiptWireError::new(
                    E_RECEIPT_WIRE_INVALID_TYPE,
                    "con_ron_declarations_checked > usize",
                )
            })?;
        let raw_axioms = o.arr::<ReleaseReceiptWireError>("axioms")?;
        ensure!(
            raw_axioms.len() <= MAX_RECEIPT_AXIOMS,
            ReleaseReceiptWireError::new(
                E_RECEIPT_WIRE_TOO_MANY_AXIOMS,
                format!("axioms > {MAX_RECEIPT_AXIOMS}")
            )
        );
        let axioms = raw_axioms
            .iter()
            .map(|i| {
                i.as_str()
                    .map(str::to_string)
                    .map_err(ReleaseReceiptWireError::from_json)
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            schema: o.string("schema")?,
            subject_kind: o.string("subject_kind")?,
            trust_model: o.string("trust_model")?,
            verification_depth: opt_str(o, "verification_depth")?,
            statement_authority: opt_str(o, "statement_authority")?,
            certified_bound_blake3: opt_str(o, "certified_bound_blake3")?,
            artifact_blake3: o.string("artifact_blake3")?,
            claim_id: o.string("claim_id")?,
            source_closure_blake3: o.string("source_closure_blake3")?,
            base_closure_blake3: o.string("base_closure_blake3")?,
            export_blake3: o.string("export_blake3")?,
            lean_binary_sha256: o.string("lean_binary_sha256")?,
            libleanshared_sha256: o.string("libleanshared_sha256")?,
            leanexport_sha256: o.string("leanexport_sha256")?,
            nanoda_sha256: o.string("nanoda_sha256")?,
            nanoda_stack_size_bytes: req_int(o, "nanoda_stack_size_bytes")?,
            con_ron_sha256: o.string("con_ron_sha256")?,
            con_ron_declarations_checked,
            leanchecker_paranoid_sha256: o.string("leanchecker_paranoid_sha256")?,
            axioms,
            receipt_blake3: o.string("receipt_blake3")?,
        })
    }
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, ReleaseReceiptWireError> {
        Self::from_json_str(core::str::from_utf8(raw).map_err(|e| {
            ReleaseReceiptWireError::new(E_RECEIPT_WIRE_UTF8, format!("bad UTF-8: {e}"))
        })?)
    }
    pub fn recompute_receipt_blake3(&self) -> String {
        let Self {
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
                nanoda_stack_size_bytes: *nanoda_stack_size_bytes,
                con_ron_sha256,
                con_ron_declarations_checked: *con_ron_declarations_checked,
                leanchecker_paranoid_sha256,
                axioms,
            },
            verification_depth.as_deref(),
            statement_authority.as_deref(),
            certified_bound_blake3.as_deref(),
        )
    }
}
