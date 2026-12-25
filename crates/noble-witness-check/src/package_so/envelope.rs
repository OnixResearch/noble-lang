use super::{
    decode_strict_hex_32, werr, VerifiedPackageIdentity, WitnessCheckError,
    BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA,
    BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN, BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2,
};
use crate::{decode_opt_hex_32, from_json, req_wc};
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
fn encode_v2(dom: &str, i: &BoundaryPackageSigningInputsV2, tag: u8) -> Vec<u8> {
    let BoundaryPackageSigningInputsV2 {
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
    } = *i;
    let put = |m: &mut Vec<u8>, xs: &[Option<[u8; 32]>]| {
        for p in xs {
            if let Some(b) = p {
                m.push(tag);
                m.extend_from_slice(b);
            } else {
                m.push(0);
            }
        }
    };
    let mut m = dom.as_bytes().to_vec();
    put(
        &mut m,
        &[
            Some(spec_id),
            Some(contract_id),
            Some(abi_id),
            dossier_blake3,
            Some(so_blake3),
            impl_cert_blake3,
            merkle_v2_blake3,
        ],
    );
    m.push(0);
    m.extend_from_slice(&static_stack_bound_bytes.to_le_bytes());
    put(
        &mut m,
        &[receipt_blake3, Some(symbol_text_blake3), claim_id],
    );
    m
}
pub fn canonical_boundary_package_signing_message(i: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let BoundaryPackageSigningInputs {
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
    } = *i;
    encode_v2(
        BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN,
        &BoundaryPackageSigningInputsV2 {
            spec_id,
            contract_id,
            abi_id,
            dossier_blake3: Some(dossier_blake3),
            so_blake3,
            impl_cert_blake3: Some(impl_cert_blake3),
            merkle_v2_blake3: Some(merkle_v2_blake3),
            static_stack_bound_bytes,
            receipt_blake3: Some(receipt_blake3),
            symbol_text_blake3,
            claim_id: Some(claim_id),
        },
        0,
    )
}
pub fn canonical_boundary_package_signing_message_v2(
    i: &BoundaryPackageSigningInputsV2,
) -> Vec<u8> {
    encode_v2(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2, i, 1)
}
fn check_env(
    schema: &str,
    exp: &str,
    kind: &str,
    sig_hex: &str,
    pk: &LmsPublicKey,
    msg: &[u8],
) -> Result<(u32, String), WitnessCheckError> {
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
) -> Result<(BoundaryPackageSigningInputs, u32, String), WitnessCheckError> {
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
    let d = decode_strict_hex_32;
    let i = BoundaryPackageSigningInputs {
        spec_id: d(spec_id, "spec_id")?,
        contract_id: d(contract_id, "contract_id")?,
        abi_id: d(abi_id, "abi_id")?,
        dossier_blake3: d(dossier_blake3, "dossier_blake3")?,
        so_blake3: d(so_blake3, "so_blake3")?,
        impl_cert_blake3: d(impl_cert_blake3, "impl_cert_blake3")?,
        merkle_v2_blake3: d(merkle_v2_blake3, "merkle_v2_blake3")?,
        static_stack_bound_bytes,
        receipt_blake3: d(receipt_blake3, "receipt_blake3")?,
        symbol_text_blake3: d(symbol_text_blake3, "symbol_text_blake3")?,
        claim_id: d(claim_id, "claim_id")?,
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
) -> Result<(VerifiedPackageIdentity, u32, String), WitnessCheckError> {
    if schema == BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
        let (i, q, p) = verify_lms_boundary_envelope(
            &from_json(val, "E_WITNESS_PACKAGE_PARSE", "LMS envelope")?,
            pk,
        )?;
        return Ok((
            VerifiedPackageIdentity {
                spec_id: i.spec_id,
                contract_id: i.contract_id,
                abi_id: i.abi_id,
                so_blake3: i.so_blake3,
                symbol_text_blake3: i.symbol_text_blake3,
            },
            q,
            p,
        ));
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
    let (d, o) = (decode_strict_hex_32, decode_opt_hex_32);
    let i = BoundaryPackageSigningInputsV2 {
        spec_id: d(&spec_id, "spec_id")?,
        contract_id: d(&contract_id, "contract_id")?,
        abi_id: d(&abi_id, "abi_id")?,
        dossier_blake3: o(dossier_blake3.as_deref(), "dossier_blake3")?,
        so_blake3: d(&so_blake3, "so_blake3")?,
        impl_cert_blake3: o(impl_cert_blake3.as_deref(), "impl_cert_blake3")?,
        merkle_v2_blake3: o(merkle_v2_blake3.as_deref(), "merkle_v2_blake3")?,
        static_stack_bound_bytes,
        receipt_blake3: o(receipt_blake3.as_deref(), "receipt_blake3")?,
        symbol_text_blake3: d(&symbol_text_blake3, "symbol_text_blake3")?,
        claim_id: o(claim_id.as_deref(), "claim_id")?,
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
