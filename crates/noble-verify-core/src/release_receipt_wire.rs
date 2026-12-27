#![forbid(unsafe_code)]
use crate::{
    option_b_dag::Ops,
    recipe::*,
    resource_bound::{utf8_bytes_to_string, ProvenBound},
    witness_envelope::{mini_json::*, MAX_STRICT_JSON_DEPTH},
};
use noble_pcc_elf_core::tcb_parsers::{
    optb_dag_env_core::env_lower_hex_nibble,
    strict_json_core::{validate_strict_json_document, StrictJsonCoreError},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_RECEIPT_SCHEMA: &'static str = "noble-pcc-release-receipt/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_RECEIPT_DIGEST_DOMAIN: &'static str = "noble-pcc-release-receipt-digest/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CERTIFIED_BOUND_COMMITMENT_DOMAIN: &'static str = "noble-certified-bound-commitment/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_RECEIPT_AXIOMS: U = 64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RECEIPT_WIRE_UTF8: &'static str = "E_RECEIPT_WIRE_UTF8";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RECEIPT_WIRE_JSON_SYNTAX: &'static str = "E_RECEIPT_WIRE_JSON_SYNTAX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RECEIPT_WIRE_DUPLICATE_KEY: &'static str = "E_RECEIPT_WIRE_DUPLICATE_KEY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RECEIPT_WIRE_UNKNOWN_FIELD: &'static str = "E_RECEIPT_WIRE_UNKNOWN_FIELD";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RECEIPT_WIRE_MISSING_FIELD: &'static str = "E_RECEIPT_WIRE_MISSING_FIELD";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RECEIPT_WIRE_INVALID_TYPE: &'static str = "E_RECEIPT_WIRE_INVALID_TYPE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RECEIPT_WIRE_TOO_MANY_AXIOMS: &'static str = "E_RECEIPT_WIRE_TOO_MANY_AXIOMS";
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EU: &'static str = E_RECEIPT_WIRE_UTF8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ES: &'static str = E_RECEIPT_WIRE_JSON_SYNTAX;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ED: &'static str = E_RECEIPT_WIRE_DUPLICATE_KEY;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EK: &'static str = E_RECEIPT_WIRE_UNKNOWN_FIELD;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EM: &'static str = E_RECEIPT_WIRE_MISSING_FIELD;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ET: &'static str = E_RECEIPT_WIRE_INVALID_TYPE;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EA: &'static str = E_RECEIPT_WIRE_TOO_MANY_AXIOMS;
pub type ReleaseReceiptWireError = crate::recipe::CodedError<11>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait _Ek<T>: crate::recipe::ToEk<T> + Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn k(self, k: &'static str) -> Result<T, ReleaseReceiptWireError> {
        self.ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, I: crate::recipe::ToEk<T>> _Ek<T> for I {}
type E = ReleaseReceiptWireError;
type R<T> = Result<T, E>;
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<crate::witness_envelope::mini_json::MiniJsonError> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(_v: crate::witness_envelope::mini_json::MiniJsonError) -> Self {
        vstd::prelude::arbitrary()
    }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<crate::witness_envelope::mini_json::MiniJsonError> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: crate::witness_envelope::mini_json::MiniJsonError) -> Self {
        crate::witness_envelope::mini_json::from_mini_json_err(e, [ED, ES, ET, ET])
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl crate::witness_envelope::mini_json::JsonErrMap for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn missing(k: &str) -> Self {
        Self::new(EM, k)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn unknown(k: &str) -> Self {
        Self::new(EK, k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hex32(b: &B3) -> String {
    let mut out = [0u8; 64];
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= 32, decreases 32 - i))]
    while i < 32 {
        let v = b[i];
        out[i * 2] = env_lower_hex_nibble(v / 16);
        out[i * 2 + 1] = env_lower_hex_nibble(v % 16);
        i = i + 1;
    }
    utf8_bytes_to_string(&out)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn is_ascii_ws(b: u8) -> B {
    b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d || b == 0x0b || b == 0x0c
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn trim_ws(s: &str) -> &str {
    let bs = s.as_bytes();
    let n = bs.len();
    let mut start: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant start <= n, n == bs@.len(), decreases n - start))]
    while start < n && is_ascii_ws(bs[start]) {
        start = start + 1;
    }
    let mut end: U = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant start <= end <= n, n == bs@.len(), decreases end - start))]
    while end > start && is_ascii_ws(bs[end - 1]) {
        end = end - 1;
    }
    if start > s.len() || end > s.len() || !s.is_char_boundary(start) || !s.is_char_boundary(end) {
        return s;
    }
    let (_, rest) = s.split_at(start);
    let len = end - start;
    if len > rest.len() || !rest.is_char_boundary(len) {
        return s;
    }
    rest.split_at(len).0
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn validate_doc_bytes(raw: &str) -> R<()> {
    match validate_strict_json_document(raw.as_bytes(), MAX_STRICT_JSON_DEPTH) {
        Ok(()) => Ok(()),
        Err(StrictJsonCoreError::DuplicateKey) => Err(E::ke(ED)),
        Err(_) => Err(E::ke(ES)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn parse_doc(raw: &str) -> R<JsonValue> {
    validate_doc_bytes(raw)?;
    match parse_strict_json(raw) {
        Ok(v) => Ok(v),
        Err(MiniJsonError::DuplicateKey(_)) => Err(E::ke(ED)),
        Err(_) => Err(E::ke(ES)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_certified_bound_blake3(
    cid: &B3,
    ab3: &B3,
    u: &str,
    ar: &str,
    em: &str,
    ej: &str,
    tr: &str,
) -> B3 {
    let mut h = H::dom(CERTIFIED_BOUND_COMMITMENT_DOMAIN);
    h.bs(&[cid, ab3]);
    h.lcss(&[u, ar, em, trim_ws(ej), trim_ws(tr)]);
    h.fin()
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_proven_bound_commitment(cid: &B3, ab3: &B3, b: &ProvenBound) -> B3 {
    let j = b.expr().to_canonical_json();
    compute_certified_bound_blake3(
        cid,
        ab3,
        b.unit().as_str(),
        b.accounting_rule().as_str(),
        b.execution_model().label(),
        j.as_str(),
        b.theorem_ref(),
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    pub con_ron_sha256: &'a str,
    pub leanchecker_paranoid_sha256: &'a str,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_declarations_checked: U,
    pub axioms: &'a [String],
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_receipt_blake3_with_bound(
    i: ReceiptDigestInput<'_>,
    vd: O<&str>,
    sa: O<&str>,
    cb: O<&str>,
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
        con_ron_sha256,
        leanchecker_paranoid_sha256,
        nanoda_stack_size_bytes,
        con_ron_declarations_checked,
        axioms,
    } = i;
    let mut h = H::dom(RELEASE_RECEIPT_DIGEST_DOMAIN);
    h.lcss(&[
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
    ]);
    h.u64s(&[
        nanoda_stack_size_bytes,
        con_ron_declarations_checked as u64,
        axioms.len() as u64,
    ]);
    let mut k: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= axioms@.len(), decreases axioms@.len() - k))]
    while k < axioms.len() {
        h.lcs(axioms[k].as_str());
        k = k + 1;
    }
    let tags: [&str; 3] = [
        "verification_depth\0",
        "statement_authority\0",
        "certified_bound_blake3\0",
    ];
    let vals: [O<&str>; 3] = [vd, sa, cb];
    let mut j: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= 3, decreases 3 - j))]
    while j < 3 {
        if let Some(v) = vals[j] {
            h.u(tags[j].as_bytes());
            h.lcs(v);
        }
        j = j + 1;
    }
    hex32(&h.fin())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseReceiptWireV2 {
    pub schema: String,
    pub subject_kind: String,
    pub trust_model: String,
    pub artifact_blake3: String,
    pub claim_id: String,
    pub source_closure_blake3: String,
    pub base_closure_blake3: String,
    pub export_blake3: String,
    pub lean_binary_sha256: String,
    pub libleanshared_sha256: String,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub con_ron_sha256: String,
    pub leanchecker_paranoid_sha256: String,
    pub verification_depth: O<String>,
    pub statement_authority: O<String>,
    pub certified_bound_blake3: O<String>,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_declarations_checked: U,
    pub axioms: V<String>,
    pub receipt_blake3: String,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
const KNOWN: [&'static str; 21] = [
    "schema",
    "subject_kind",
    "trust_model",
    "artifact_blake3",
    "claim_id",
    "source_closure_blake3",
    "base_closure_blake3",
    "export_blake3",
    "lean_binary_sha256",
    "libleanshared_sha256",
    "leanexport_sha256",
    "nanoda_sha256",
    "con_ron_sha256",
    "leanchecker_paranoid_sha256",
    "verification_depth",
    "statement_authority",
    "certified_bound_blake3",
    "nanoda_stack_size_bytes",
    "con_ron_declarations_checked",
    "axioms",
    "receipt_blake3",
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReleaseReceiptWireV2 {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_json_str(raw: &str) -> R<Self> {
        let parsed = parse_doc(raw)?;
        let o: StrictObj<'_, E> = StrictObj::from_val(&parsed, &KNOWN)?;
        let cd_u64 = req_int(o, "con_ron_declarations_checked")?;
        let cd = match dcl::recipe_checked_u64_to_usize(cd_u64) {
            Some(v) => v,
            None => return Err(E::ke(ET)),
        };
        let ra = o.arr("axioms")?;
        if !(ra.len() <= MAX_RECEIPT_AXIOMS) {
            return Err(crate::recipe::ErrKey::ke(EA));
        }
        let mut ax: V<String> = V::new();
        let mut i: U = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ra@.len(), decreases ra@.len() - i))]
        while i < ra.len() {
            let s = match ra[i].as_str() {
                Ok(v) => v,
                Err(e) => return Err(E::from(e)),
            };
            ax.push(s.into());
            i = i + 1;
        }
        Ok(Self {
            schema: o.string("schema")?,
            subject_kind: o.string("subject_kind")?,
            trust_model: o.string("trust_model")?,
            artifact_blake3: o.string("artifact_blake3")?,
            claim_id: o.string("claim_id")?,
            source_closure_blake3: o.string("source_closure_blake3")?,
            base_closure_blake3: o.string("base_closure_blake3")?,
            export_blake3: o.string("export_blake3")?,
            lean_binary_sha256: o.string("lean_binary_sha256")?,
            libleanshared_sha256: o.string("libleanshared_sha256")?,
            leanexport_sha256: o.string("leanexport_sha256")?,
            nanoda_sha256: o.string("nanoda_sha256")?,
            con_ron_sha256: o.string("con_ron_sha256")?,
            leanchecker_paranoid_sha256: o.string("leanchecker_paranoid_sha256")?,
            verification_depth: opt_str(o, "verification_depth")?,
            statement_authority: opt_str(o, "statement_authority")?,
            certified_bound_blake3: opt_str(o, "certified_bound_blake3")?,
            nanoda_stack_size_bytes: req_int(o, "nanoda_stack_size_bytes")?,
            con_ron_declarations_checked: cd,
            axioms: ax,
            receipt_blake3: o.string("receipt_blake3")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_json_bytes(raw: &[u8]) -> R<Self> {
        match crate::option_b_dag::s_from_utf8_ops(&Ops, raw) {
            Some(s) => Self::from_json_str(s.as_str()),
            None => Err(E::ke(EU)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn recompute_receipt_blake3(&self) -> String {
        let Self {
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
            verification_depth,
            statement_authority,
            certified_bound_blake3,
            nanoda_stack_size_bytes,
            con_ron_declarations_checked,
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
                con_ron_sha256: con_ron_sha256.as_str(),
                leanchecker_paranoid_sha256: leanchecker_paranoid_sha256.as_str(),
                nanoda_stack_size_bytes: *nanoda_stack_size_bytes,
                con_ron_declarations_checked: *con_ron_declarations_checked,
                axioms: axioms.as_slice(),
            },
            crate::recipe::opt_as_str(verification_depth),
            crate::recipe::opt_as_str(statement_authority),
            crate::recipe::opt_as_str(certified_bound_blake3),
        )
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn json_to_string(v: &JsonValue) -> R<String> {
    match v.as_str() {
        Ok(s) => Ok(s.into()),
        Err(e) => Err(E::from(e)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn opt_str(o: StrictObj<'_, E>, k: &str) -> R<O<String>> {
    match o.opt_get(k) {
        None => Ok(None),
        Some(v) => Ok(Some(json_to_string(v)?)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn req_int(o: StrictObj<'_, E>, k: &str) -> R<u64> {
    match o.req(k)? {
        JsonValue::IntRaw(r) => match parse_u64_decimal_strict(r) {
            Ok(v) => Ok(v),
            Err(_) => Err(E::ke(ET)),
        },
        _ => Err(E::ke(ET)),
    }
}
