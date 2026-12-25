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
pub_strs!(
    RELEASE_RECEIPT_SCHEMA = "noble-pcc-release-receipt/v2",
    RELEASE_RECEIPT_DIGEST_DOMAIN = "noble-pcc-release-receipt-digest/v2",
    CERTIFIED_BOUND_COMMITMENT_DOMAIN = "noble-certified-bound-commitment/v1",
);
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
define_coded_error!(ReleaseReceiptWireError, core_error, fn rerr);
type E = ReleaseReceiptWireError;
type WRes<T> = Result<T, E>;
const E_SYN: &str = E_RECEIPT_WIRE_JSON_SYNTAX;
const E_DUP: &str = E_RECEIPT_WIRE_DUPLICATE_KEY;
const E_TY: &str = E_RECEIPT_WIRE_INVALID_TYPE;
fn ferr(c: &'static str, lbl: &str, k: &str) -> E {
    rerr(c, format!("{lbl} `{k}`"))
}
fn jerr(dup: bool, m: String) -> E {
    rerr(if dup { E_DUP } else { E_SYN }, m)
}
impl JsonErrMap for E {
    fn from_json(err: MiniJsonError) -> Self {
        match err {
            MiniJsonError::DuplicateKey(k) => ferr(E_DUP, "duplicate key", &k),
            MiniJsonError::DepthExceeded => rerr(E_SYN, "JSON depth exceeded"),
            MiniJsonError::Syntax(m) | MiniJsonError::IntegerOverflow(m) => rerr(E_TY, m),
        }
    }
    fn missing(k: &str, _: &str) -> Self {
        ferr(E_RECEIPT_WIRE_MISSING_FIELD, "missing", k)
    }
    fn unknown(k: &str, _: &str) -> Self {
        ferr(E_RECEIPT_WIRE_UNKNOWN_FIELD, "unknown field", k)
    }
}
fn hlcs(h: &mut H, s: &str) {
    h.ls(s).b(0);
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
macro_rules! define_receipt_wire {
    (
        pre: [$($p:ident),+],
        mid: [$($m:ident),+],
        post: [$($q:ident),+],
        opt: [$($o:ident),+]
    ) => {
        pub struct ReceiptDigestInput<'a> {
            $(pub $p: &'a str,)+
            $(pub $m: &'a str,)+
            pub nanoda_stack_size_bytes: u64,
            pub con_ron_sha256: &'a str,
            pub con_ron_declarations_checked: usize,
            $(pub $q: &'a str,)+
            pub axioms: &'a [String],
        }
        pub fn compute_receipt_blake3_with_bound(
            input: ReceiptDigestInput<'_>,
            verification_depth_str: Option<&str>,
            statement_authority_str: Option<&str>,
            certified_bound_blake3: Option<&str>,
        ) -> String {
            let ReceiptDigestInput {
                $($p,)+
                $($m,)+
                nanoda_stack_size_bytes,
                con_ron_sha256,
                con_ron_declarations_checked,
                $($q,)+
                axioms,
            } = input;
            let mut h = H::dom(RELEASE_RECEIPT_DIGEST_DOMAIN);
            for f in [$($p,)+ $($m,)+ con_ron_sha256, $($q,)+] {
                hlcs(&mut h, f);
            }
            h.u64s(&[
                nanoda_stack_size_bytes,
                con_ron_declarations_checked as u64,
                axioms.len() as u64,
            ]);
            for ax in axioms {
                hlcs(&mut h, ax);
            }
            for (tag, opt) in [
                (&b"verification_depth\0"[..], verification_depth_str),
                (&b"statement_authority\0"[..], statement_authority_str),
                (&b"certified_bound_blake3\0"[..], certified_bound_blake3),
            ] {
                if let Some(val) = opt {
                    h.u(tag);
                    hlcs(&mut h, val);
                }
            }
            blake3::Hash::from_bytes(h.fin()).to_hex().to_string()
        }
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct ReleaseReceiptWireV2 {
            $(pub $p: String,)+
            $(pub $o: Option<String>,)+
            $(pub $m: String,)+
            pub nanoda_stack_size_bytes: u64,
            pub con_ron_sha256: String,
            pub con_ron_declarations_checked: usize,
            $(pub $q: String,)+
            pub axioms: Vec<String>,
            pub receipt_blake3: String,
        }
        const KNOWN_WIRE_FIELDS: &[&str] = &[
            $(stringify!($p),)+
            $(stringify!($o),)+
            $(stringify!($m),)+
            "nanoda_stack_size_bytes",
            "con_ron_sha256",
            "con_ron_declarations_checked",
            $(stringify!($q),)+
            "axioms",
            "receipt_blake3",
        ];
        impl ReleaseReceiptWireV2 {
            pub fn from_json_str(raw: &str) -> WRes<Self> {
                let parsed = parse_wire_json(raw)?;
                let o = StrictObj::from_val::<E>(&parsed, KNOWN_WIRE_FIELDS, "receipt")?;
                let con_ron_declarations_checked =
                    usize::try_from(req_int(o, "con_ron_declarations_checked")?)
                        .map_err(|_| rerr(E_TY, "con_ron_declarations_checked > usize"))?;
                let raw_axioms = o.arr::<E>("axioms")?;
                ensure!(
                    raw_axioms.len() <= MAX_RECEIPT_AXIOMS,
                    rerr(
                        E_RECEIPT_WIRE_TOO_MANY_AXIOMS,
                        format!("axioms > {MAX_RECEIPT_AXIOMS}")
                    )
                );
                let axioms = raw_axioms
                    .iter()
                    .map(|i| i.as_str().map(str::to_string).map_err(E::from_json))
                    .collect::<WRes<Vec<_>>>()?;
                Ok(Self {
                    $($p: o.string(stringify!($p))?,)+
                    $($o: opt_str(o, stringify!($o))?,)+
                    $($m: o.string(stringify!($m))?,)+
                    nanoda_stack_size_bytes: req_int(o, "nanoda_stack_size_bytes")?,
                    con_ron_sha256: o.string("con_ron_sha256")?,
                    con_ron_declarations_checked,
                    $($q: o.string(stringify!($q))?,)+
                    axioms,
                    receipt_blake3: o.string("receipt_blake3")?,
                })
            }
            pub fn from_json_bytes(raw: &[u8]) -> WRes<Self> {
                Self::from_json_str(
                    core::str::from_utf8(raw)
                        .map_err(|e| rerr(E_RECEIPT_WIRE_UTF8, format!("bad UTF-8: {e}")))?,
                )
            }
            pub fn recompute_receipt_blake3(&self) -> String {
                let Self {
                    $($p,)+
                    $($o,)+
                    $($m,)+
                    nanoda_stack_size_bytes,
                    con_ron_sha256,
                    con_ron_declarations_checked,
                    $($q,)+
                    axioms,
                    receipt_blake3: _,
                } = self;
                compute_receipt_blake3_with_bound(
                    ReceiptDigestInput {
                        $($p,)+
                        $($m,)+
                        nanoda_stack_size_bytes: *nanoda_stack_size_bytes,
                        con_ron_sha256,
                        con_ron_declarations_checked: *con_ron_declarations_checked,
                        $($q,)+
                        axioms,
                    },
                    $($o.as_deref(),)+
                )
            }
        }
    };
}
define_receipt_wire!(
    pre: [schema, subject_kind, trust_model],
    mid: [
        artifact_blake3,
        claim_id,
        source_closure_blake3,
        base_closure_blake3,
        export_blake3,
        lean_binary_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256
    ],
    post: [leanchecker_paranoid_sha256],
    opt: [verification_depth, statement_authority, certified_bound_blake3]
);
fn parse_wire_json(raw: &str) -> WRes<JsonValue> {
    validate_strict_json_document(raw.as_bytes(), MAX_STRICT_JSON_DEPTH).map_err(|err| {
        jerr(
            matches!(err, StrictJsonCoreError::DuplicateKey),
            format!("strict JSON: {err:?}"),
        )
    })?;
    parse_strict_json(raw).map_err(|e| {
        jerr(
            matches!(e, MiniJsonError::DuplicateKey(_)),
            format!("{e:?}"),
        )
    })
}
fn req_int(o: StrictObj<'_>, k: &str) -> WRes<u64> {
    match o.req::<E>(k)? {
        JsonValue::IntRaw(r) => {
            parse_u64_decimal_strict(r).map_err(|e| rerr(E_TY, format!("`{k}` bad u64: {e:?}")))
        }
        _ => Err(rerr(E_TY, format!("`{k}` must be u64"))),
    }
}
fn opt_str(o: StrictObj<'_>, k: &str) -> WRes<Option<String>> {
    o.opt_with(k, |v| v.as_str().map(str::to_string).map_err(E::from_json))
}
