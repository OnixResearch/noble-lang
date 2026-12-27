#![forbid(unsafe_code)]
use crate::{
    option_b_dag::Ops,
    recipe::*,
    resource_bound::{utf8_bytes_to_string, ProvenBound},
    witness_envelope::{mini_json::*, MAX_STRICT_JSON_DEPTH},
};
use noble_pcc_elf_core::tcb_parsers::{
    dag_cic_env_core::CoreStrOps,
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
define_coded_error!(@v ReleaseReceiptWireError, core_error, k);
type E = ReleaseReceiptWireError;
type R<T> = Result<T, E>;
impl_json_err_map!(@v E, dup: ED, depth: ES, ovf: ET, syn: ET, miss: EM, unk: EK);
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
macro_rules! def_wire {
    (s: [$($s:ident),+], o: [$($o:ident),+], $ns:ident, $cd:ident, $ax:ident, $rb:ident) => {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub struct ReceiptDigestInput<'a> {
            $(pub $s: &'a str,)+
            pub $ns: u64,
            pub $cd: U,
            pub $ax: &'a [String],
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn compute_receipt_blake3_with_bound(
            i: ReceiptDigestInput<'_>,
            vd: O<&str>,
            sa: O<&str>,
            cb: O<&str>,
        ) -> String {
            let ReceiptDigestInput { $($s,)+ $ns, $cd, $ax } = i;
            let mut h = H::dom(RELEASE_RECEIPT_DIGEST_DOMAIN);
            h.lcss(&[$($s,)+]);
            h.u64s(&[$ns, $cd as u64, $ax.len() as u64]);
            let mut k: U = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= $ax@.len(), decreases $ax@.len() - k))]
            while k < $ax.len() {
                h.lcs($ax[k].as_str());
                k = k + 1;
            }
            let tags: [&str; 3] = [$(concat!(stringify!($o), "\0")),+];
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
        der_eq! {
            @v
            pub struct ReleaseReceiptWireV2 {
                $(pub $s: String,)+
                $(pub $o: O<String>,)+
                pub $ns: u64,
                pub $cd: U,
                pub $ax: V<String>,
                pub $rb: String,
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        const KNOWN: [&'static str; 21] = [
            $(stringify!($s),)+ $(stringify!($o),)+
            stringify!($ns), stringify!($cd), stringify!($ax), stringify!($rb),
        ];
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl ReleaseReceiptWireV2 {
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub fn from_json_str(raw: &str) -> R<Self> {
                let parsed = parse_doc(raw)?;
                let o: StrictObj<'_, E> = StrictObj::from_val(&parsed, &KNOWN)?;
                let cd_u64 = req_int(o, stringify!($cd))?;
                let cd = match dcl::recipe_checked_u64_to_usize(cd_u64) {
                    Some(v) => v,
                    None => return Err(E::ke(ET)),
                };
                let ra = o.arr(stringify!($ax))?;
                ck!(ra.len() <= MAX_RECEIPT_AXIOMS, EA);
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
                    $($s: o.string(stringify!($s))?,)+
                    $($o: opt_str(o, stringify!($o))?,)+
                    $ns: req_int(o, stringify!($ns))?,
                    $cd: cd,
                    $ax: ax,
                    $rb: o.string(stringify!($rb))?,
                })
            }
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub fn from_json_bytes(raw: &[u8]) -> R<Self> {
                match utf8_via_ops(&Ops, raw) {
                    Some(s) => Self::from_json_str(s.as_str()),
                    None => Err(E::ke(EU)),
                }
            }
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub fn recompute_receipt_blake3(&self) -> String {
                let Self { $($s,)+ $($o,)+ $ns, $cd, $ax, $rb: _ } = self;
                compute_receipt_blake3_with_bound(
                    ReceiptDigestInput {
                        $($s: $s.as_str(),)+
                        $ns: *$ns,
                        $cd: *$cd,
                        $ax: $ax.as_slice(),
                    },
                    $(match $o { Some(v) => Some(v.as_str()), None => None },)+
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn utf8_via_ops<O: CoreStrOps<String>>(ops: &O, raw: &[u8]) -> Option<String> {
    ops.s_from_utf8(raw)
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
