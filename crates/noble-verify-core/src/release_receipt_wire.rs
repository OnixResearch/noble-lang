#![forbid(unsafe_code)]
use crate::{
    option_b_dag::t::*,
    recipe::*,
    resource_bound::ProvenBound,
    witness_envelope::{mini_json::*, MAX_STRICT_JSON_DEPTH},
};
use noble_pcc_elf_core::tcb_parsers::strict_json_core::{
    validate_strict_json_document, StrictJsonCoreError,
};
pub_strs!(
    RELEASE_RECEIPT_SCHEMA = "noble-pcc-release-receipt/v2",
    RELEASE_RECEIPT_DIGEST_DOMAIN = "noble-pcc-release-receipt-digest/v2",
    CERTIFIED_BOUND_COMMITMENT_DOMAIN = "noble-certified-bound-commitment/v1",
);
pub const MAX_RECEIPT_AXIOMS: U = 64;
pub_codes!(
    E_RECEIPT_WIRE_UTF8 => EU,
    E_RECEIPT_WIRE_JSON_SYNTAX => ES,
    E_RECEIPT_WIRE_DUPLICATE_KEY => ED,
    E_RECEIPT_WIRE_UNKNOWN_FIELD => EK,
    E_RECEIPT_WIRE_MISSING_FIELD => EM,
    E_RECEIPT_WIRE_INVALID_TYPE => ET,
    E_RECEIPT_WIRE_TOO_MANY_AXIOMS => EA,
);
define_coded_error!(ReleaseReceiptWireError, core_error);
type E = ReleaseReceiptWireError;
type R<T> = Result<T, E>;
impl_json_err_map!(E, dup: ED, depth: ES, ovf: ET, syn: ET, miss: EM, unk: EK);
fn parse_doc(raw: &str) -> R<JsonValue> {
    let dup = |b| E::ke(if b { ED } else { ES });
    validate_strict_json_document(raw.as_bytes(), MAX_STRICT_JSON_DEPTH)
        .map_err(|e| dup(matches!(e, StrictJsonCoreError::DuplicateKey)))?;
    parse_strict_json(raw).map_err(|e| dup(matches!(e, MiniJsonError::DuplicateKey(_))))
}
fn hlcs(h: &mut H, s: &str) {
    h.ls(s).b(0);
}
pub fn compute_certified_bound_blake3(
    cid: &B3,
    ab3: &B3,
    u: &str,
    ar: &str,
    em: &str,
    ej: &str,
    tr: &str,
) -> B3 {
    let mut h = hash_domain(CERTIFIED_BOUND_COMMITMENT_DOMAIN);
    hash_slices(&mut h, &[cid, ab3]);
    for f in [u, ar, em, ej.trim(), tr.trim()] {
        hash_len_cstr(&mut h, f);
    }
    *h.finalize().as_bytes()
}
pub fn compute_proven_bound_commitment(cid: &B3, ab3: &B3, b: &ProvenBound) -> B3 {
    compute_certified_bound_blake3(
        cid,
        ab3,
        b.unit().as_str(),
        b.accounting_rule().as_str(),
        b.execution_model().label(),
        &b.expr().to_canonical_json(),
        b.theorem_ref(),
    )
}
macro_rules! def_wire {
    (s: [$($s:ident),+], o: [$($o:ident),+], $ns:ident, $cd:ident, $ax:ident, $rb:ident) => {
        pub struct ReceiptDigestInput<'a> {
            $(pub $s: &'a str,)+
            pub $ns: u64,
            pub $cd: U,
            pub $ax: &'a [String],
        }
        pub fn compute_receipt_blake3_with_bound(
            i: ReceiptDigestInput<'_>,
            vd: O<&str>,
            sa: O<&str>,
            cb: O<&str>,
        ) -> String {
            let ReceiptDigestInput { $($s,)+ $ns, $cd, $ax } = i;
            let mut h = H::dom(RELEASE_RECEIPT_DIGEST_DOMAIN);
            for f in [$($s,)+] {
                hlcs(&mut h, f);
            }
            h.u64s(&[$ns, $cd as u64, $ax.len() as u64]);
            for ax in $ax {
                hlcs(&mut h, ax);
            }
            for (tag, val) in [$(concat!(stringify!($o), "\0").as_bytes()),+]
                .into_iter()
                .zip([vd, sa, cb])
            {
                if let Some(v) = val {
                    h.u(tag);
                    hlcs(&mut h, v);
                }
            }
            blake3::Hash::from_bytes(h.fin()).to_hex().to_string()
        }
        der_eq! {
            pub struct ReleaseReceiptWireV2 {
                $(pub $s: String,)+
                $(pub $o: O<String>,)+
                pub $ns: u64,
                pub $cd: U,
                pub $ax: V<String>,
                pub $rb: String,
            }
        }
        const KNOWN: &[&str] = &[
            $(stringify!($s),)+
            $(stringify!($o),)+
            stringify!($ns),
            stringify!($cd),
            stringify!($ax),
            stringify!($rb),
        ];
        impl ReleaseReceiptWireV2 {
            pub fn from_json_str(raw: &str) -> R<Self> {
                let parsed = parse_doc(raw)?;
                let o = StrictObj::from_val::<E>(&parsed, KNOWN, "")?;
                let jstr = |v: &JsonValue| v.as_str().map(str::to_string).map_err(E::from_json);
                let cd = U::try_from(req_int(o, stringify!($cd))?).ek(ET)?;
                let ra = o.arr::<E>(stringify!($ax))?;
                ck!(ra.len() <= MAX_RECEIPT_AXIOMS, EA);
                Ok(Self {
                    $($s: o.string(stringify!($s))?,)+
                    $($o: o.opt_with(stringify!($o), jstr)?,)+
                    $ns: req_int(o, stringify!($ns))?,
                    $cd: cd,
                    $ax: ra.iter().map(jstr).collect::<R<_>>()?,
                    $rb: o.string(stringify!($rb))?,
                })
            }
            pub fn from_json_bytes(raw: &[u8]) -> R<Self> {
                Self::from_json_str(core::str::from_utf8(raw).ek(EU)?)
            }
            pub fn recompute_receipt_blake3(&self) -> String {
                let Self { $($s,)+ $($o,)+ $ns, $cd, $ax, $rb: _ } = self;
                compute_receipt_blake3_with_bound(
                    ReceiptDigestInput { $($s,)+ $ns: *$ns, $cd: *$cd, $ax },
                    $($o.as_deref(),)+
                )
            }
        }
    };
}
def_wire!(
    s: [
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
        leanchecker_paranoid_sha256
    ],
    o: [
        verification_depth,
        statement_authority,
        certified_bound_blake3
    ],
    nanoda_stack_size_bytes,
    con_ron_declarations_checked,
    axioms,
    receipt_blake3
);
fn req_int(o: StrictObj<'_>, k: &str) -> R<u64> {
    match o.req::<E>(k)? {
        JsonValue::IntRaw(r) => parse_u64_decimal_strict(r).ek(ET),
        _ => Err(E::ke(ET)),
    }
}
