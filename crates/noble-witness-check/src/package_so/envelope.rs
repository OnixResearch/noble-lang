use super::{
    werr, VerifiedPackageIdentity, BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA,
    BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA, BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN,
    BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2,
};
use crate::{dec32, dec_opt32, from_json, req_wc, WRes};
use noble_pcc::pqc_lms::{
    verify_lms_signature, LmsPublicKey, LmsSignature, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};
use serde::{Deserialize, Serialize};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryPackageSigningInputs {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub dossier_blake3: [u8; 32],
    pub so_blake3: [u8; 32],
    pub impl_cert_blake3: [u8; 32],
    pub merkle_v2_blake3: [u8; 32],
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: [u8; 32],
    pub symbol_text_blake3: [u8; 32],
    pub claim_id: [u8; 32],
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryPackageSigningInputsV2 {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub dossier_blake3: Option<[u8; 32]>,
    pub so_blake3: [u8; 32],
    pub impl_cert_blake3: Option<[u8; 32]>,
    pub merkle_v2_blake3: Option<[u8; 32]>,
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: Option<[u8; 32]>,
    pub symbol_text_blake3: [u8; 32],
    pub claim_id: Option<[u8; 32]>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedBoundaryPackageLmsEnvelope {
    pub schema: String,
    pub signature_kind: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: String,
    pub so_blake3: String,
    pub impl_cert_blake3: String,
    pub merkle_v2_blake3: String,
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: String,
    pub symbol_text_blake3: String,
    pub claim_id: String,
    pub lms_signature_hex: String,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedBoundaryPackageLmsEnvelopeV2 {
    pub schema: String,
    pub signature_kind: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: Option<String>,
    pub so_blake3: String,
    pub impl_cert_blake3: Option<String>,
    pub merkle_v2_blake3: Option<String>,
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: Option<String>,
    pub symbol_text_blake3: String,
    pub claim_id: Option<String>,
    pub lms_signature_hex: String,
}
fn push_opt_hashes(m: &mut Vec<u8>, tag: u8, xs: &[Option<[u8; 32]>]) {
    for p in xs {
        match p {
            Some(b) => {
                m.push(tag);
                m.extend_from_slice(b);
            }
            None => m.push(0),
        }
    }
}
fn encode_msg(
    dom: &str,
    head: [Option<[u8; 32]>; 7],
    stack: u64,
    tail: [Option<[u8; 32]>; 3],
    tag: u8,
) -> Vec<u8> {
    let mut m = dom.as_bytes().to_vec();
    push_opt_hashes(&mut m, tag, &head);
    m.push(0);
    m.extend_from_slice(&stack.to_le_bytes());
    push_opt_hashes(&mut m, tag, &tail);
    m
}
impl BoundaryPackageSigningInputs {
    pub(super) const fn identity(&self) -> VerifiedPackageIdentity {
        VerifiedPackageIdentity {
            spec_id: self.spec_id,
            contract_id: self.contract_id,
            abi_id: self.abi_id,
            so_blake3: self.so_blake3,
            symbol_text_blake3: self.symbol_text_blake3,
        }
    }
}
pub fn canonical_boundary_package_signing_message(i: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let BoundaryPackageSigningInputs {
        spec_id: s,
        contract_id: c,
        abi_id: a,
        dossier_blake3: d,
        so_blake3: so,
        impl_cert_blake3: ic,
        merkle_v2_blake3: mv,
        static_stack_bound_bytes: st,
        receipt_blake3: r,
        symbol_text_blake3: sy,
        claim_id: cl,
    } = *i;
    encode_msg(
        BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN,
        [s, c, a, d, so, ic, mv].map(Some),
        st,
        [r, sy, cl].map(Some),
        0,
    )
}
pub fn canonical_boundary_package_signing_message_v2(
    i: &BoundaryPackageSigningInputsV2,
) -> Vec<u8> {
    let BoundaryPackageSigningInputsV2 {
        spec_id: s,
        contract_id: c,
        abi_id: a,
        dossier_blake3: d,
        so_blake3: so,
        impl_cert_blake3: ic,
        merkle_v2_blake3: mv,
        static_stack_bound_bytes: st,
        receipt_blake3: r,
        symbol_text_blake3: sy,
        claim_id: cl,
    } = *i;
    encode_msg(
        BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2,
        [Some(s), Some(c), Some(a), d, Some(so), ic, mv],
        st,
        [r, Some(sy), cl],
        1,
    )
}
fn check_env(
    schema: &str,
    exp: &str,
    kind: &str,
    sig_hex: &str,
    pk: &LmsPublicKey,
    msg: &[u8],
) -> WRes<(u32, String)> {
    req_wc!(
        schema == exp,
        "E_WITNESS_PACKAGE_SCHEMA",
        format!("unexpected LMS schema `{schema}`")
    );
    req_wc!(
        kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        "E_WITNESS_LMS_SIGNATURE_KIND",
        format!("unexpected signature_kind `{kind}`")
    );
    let v = verify_lms_signature(
        pk,
        &LmsSignature::from_hex(sig_hex).map_err(|e| werr(e.code, e.message))?,
        msg,
    )
    .map_err(|e| werr(e.code, e.message))?;
    Ok((v.leaf_index_q(), v.pubkey_blake3().into()))
}
pub(super) fn verify_lms_boundary_envelope(
    env: &UntrustedBoundaryPackageLmsEnvelope,
    pk: &LmsPublicKey,
) -> WRes<(BoundaryPackageSigningInputs, u32, String)> {
    let UntrustedBoundaryPackageLmsEnvelope {
        ref schema,
        ref signature_kind,
        ref spec_id,
        ref contract_id,
        ref abi_id,
        ref dossier_blake3,
        ref so_blake3,
        ref impl_cert_blake3,
        ref merkle_v2_blake3,
        static_stack_bound_bytes,
        ref receipt_blake3,
        ref symbol_text_blake3,
        ref claim_id,
        ref lms_signature_hex,
    } = *env;
    let i = BoundaryPackageSigningInputs {
        spec_id: dec32!(spec_id),
        contract_id: dec32!(contract_id),
        abi_id: dec32!(abi_id),
        dossier_blake3: dec32!(dossier_blake3),
        so_blake3: dec32!(so_blake3),
        impl_cert_blake3: dec32!(impl_cert_blake3),
        merkle_v2_blake3: dec32!(merkle_v2_blake3),
        static_stack_bound_bytes,
        receipt_blake3: dec32!(receipt_blake3),
        symbol_text_blake3: dec32!(symbol_text_blake3),
        claim_id: dec32!(claim_id),
    };
    let (q, pkb) = check_env(
        schema,
        BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA,
        signature_kind,
        lms_signature_hex,
        pk,
        &canonical_boundary_package_signing_message(&i),
    )?;
    Ok((i, q, pkb))
}
pub(super) fn verify_lms_boundary_envelope_any(
    schema: &str,
    val: serde_json::Value,
    pk: &LmsPublicKey,
) -> WRes<(VerifiedPackageIdentity, u32, String)> {
    if schema == BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
        let (i, q, p) = verify_lms_boundary_envelope(
            &from_json(val, "E_WITNESS_PACKAGE_PARSE", "LMS envelope")?,
            pk,
        )?;
        return Ok((i.identity(), q, p));
    }
    let UntrustedBoundaryPackageLmsEnvelopeV2 {
        schema,
        signature_kind,
        spec_id,
        contract_id,
        abi_id,
        dossier_blake3,
        so_blake3,
        impl_cert_blake3,
        merkle_v2_blake3,
        static_stack_bound_bytes,
        receipt_blake3,
        symbol_text_blake3,
        claim_id,
        lms_signature_hex,
    } = from_json(val, "E_WITNESS_PACKAGE_PARSE", "LMS v2")?;
    let i = BoundaryPackageSigningInputsV2 {
        spec_id: dec32!(spec_id),
        contract_id: dec32!(contract_id),
        abi_id: dec32!(abi_id),
        dossier_blake3: dec_opt32!(dossier_blake3),
        so_blake3: dec32!(so_blake3),
        impl_cert_blake3: dec_opt32!(impl_cert_blake3),
        merkle_v2_blake3: dec_opt32!(merkle_v2_blake3),
        static_stack_bound_bytes,
        receipt_blake3: dec_opt32!(receipt_blake3),
        symbol_text_blake3: dec32!(symbol_text_blake3),
        claim_id: dec_opt32!(claim_id),
    };
    let (q, p) = check_env(
        &schema,
        BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA,
        &signature_kind,
        &lms_signature_hex,
        pk,
        &canonical_boundary_package_signing_message_v2(&i),
    )?;
    Ok((
        VerifiedPackageIdentity {
            spec_id: i.spec_id,
            contract_id: i.contract_id,
            abi_id: i.abi_id,
            so_blake3: i.so_blake3,
            symbol_text_blake3: i.symbol_text_blake3,
        },
        q,
        p,
    ))
}
