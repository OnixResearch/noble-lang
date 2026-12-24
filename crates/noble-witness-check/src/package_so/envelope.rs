//! Detached envelope authentication. Neither schema can confer proof admission.
use noble_pcc::pqc_lms::{verify_lms_signature, LmsPublicKey, LmsSignature, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND};
use serde::{Deserialize, Serialize};
use crate::req_wc;
use super::{decode_strict_hex_32, werr, WitnessCheckError, BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA, BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN, BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryPackageSigningInputs { pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32], pub dossier_blake3: [u8; 32], pub so_blake3: [u8; 32], pub impl_cert_blake3: [u8; 32], pub merkle_v2_blake3: [u8; 32], pub static_stack_bound_bytes: u64, pub receipt_blake3: [u8; 32], pub symbol_text_blake3: [u8; 32], pub claim_id: [u8; 32] }
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)] #[serde(deny_unknown_fields)]
pub struct UntrustedBoundaryPackageLmsEnvelope { pub schema: String, pub signature_kind: String, pub spec_id: String, pub contract_id: String, pub abi_id: String, pub dossier_blake3: String, pub so_blake3: String, pub impl_cert_blake3: String, pub merkle_v2_blake3: String, pub static_stack_bound_bytes: u64, pub receipt_blake3: String, pub symbol_text_blake3: String, pub claim_id: String, pub lms_signature_hex: String }
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)] #[serde(deny_unknown_fields)]
pub struct UntrustedBoundaryPackageLmsEnvelopeV2 { pub schema: String, pub signature_kind: String, pub spec_id: String, pub contract_id: String, pub abi_id: String, pub dossier_blake3: Option<String>, pub so_blake3: String, pub impl_cert_blake3: Option<String>, pub merkle_v2_blake3: Option<String>, pub static_stack_bound_bytes: u64, pub receipt_blake3: Option<String>, pub symbol_text_blake3: String, pub claim_id: Option<String>, pub lms_signature_hex: String }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryPackageSigningInputsV2 { pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32], pub dossier_blake3: Option<[u8; 32]>, pub so_blake3: [u8; 32], pub impl_cert_blake3: Option<[u8; 32]>, pub merkle_v2_blake3: Option<[u8; 32]>, pub static_stack_bound_bytes: u64, pub receipt_blake3: Option<[u8; 32]>, pub symbol_text_blake3: [u8; 32], pub claim_id: Option<[u8; 32]> }

pub fn canonical_boundary_package_signing_message(inputs: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let BoundaryPackageSigningInputs { spec_id, contract_id, abi_id, dossier_blake3, so_blake3, impl_cert_blake3, merkle_v2_blake3, static_stack_bound_bytes, receipt_blake3, symbol_text_blake3, claim_id } = *inputs;
    let mut msg = Vec::with_capacity(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN.len().saturating_add(339));
    msg.extend_from_slice(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN.as_bytes());
    for p in [&spec_id, &contract_id, &abi_id, &dossier_blake3, &so_blake3, &impl_cert_blake3, &merkle_v2_blake3] { msg.push(0); msg.extend_from_slice(p); }
    msg.push(0); msg.extend_from_slice(&static_stack_bound_bytes.to_le_bytes());
    for p in [&receipt_blake3, &symbol_text_blake3, &claim_id] { msg.push(0); msg.extend_from_slice(p); }
    msg
}
fn push_opt32(msg: &mut Vec<u8>, p: Option<[u8; 32]>) { if let Some(b) = p { msg.push(1); msg.extend_from_slice(&b); } else { msg.push(0); } }
pub fn canonical_boundary_package_signing_message_v2(inputs: &BoundaryPackageSigningInputsV2) -> Vec<u8> {
    let BoundaryPackageSigningInputsV2 { spec_id, contract_id, abi_id, dossier_blake3, so_blake3, impl_cert_blake3, merkle_v2_blake3, static_stack_bound_bytes, receipt_blake3, symbol_text_blake3, claim_id } = *inputs;
    let mut msg = Vec::with_capacity(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2.len().saturating_add(256));
    msg.extend_from_slice(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2.as_bytes());
    for p in [Some(spec_id), Some(contract_id), Some(abi_id), dossier_blake3, Some(so_blake3), impl_cert_blake3, merkle_v2_blake3] { push_opt32(&mut msg, p); }
    msg.push(0); msg.extend_from_slice(&static_stack_bound_bytes.to_le_bytes());
    for p in [receipt_blake3, Some(symbol_text_blake3), claim_id] { push_opt32(&mut msg, p); }
    msg
}
fn check_env(schema: &str, exp: &str, kind: &str, sig_hex: &str, pk: &LmsPublicKey, msg: &[u8]) -> Result<(u32, String), WitnessCheckError> {
    req_wc!(schema == exp, "E_WITNESS_PACKAGE_SCHEMA", format!("unexpected LMS envelope schema `{schema}`"));
    req_wc!(kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, "E_WITNESS_LMS_SIGNATURE_KIND", format!("unexpected LMS signature_kind `{kind}`"));
    let v = verify_lms_signature(pk, &LmsSignature::from_hex(sig_hex).map_err(|e| werr(e.code, e.message))?, msg).map_err(|e| werr(e.code, e.message))?;
    Ok((v.leaf_index_q(), v.pubkey_blake3().into()))
}
pub(super) fn verify_lms_boundary_envelope(env: &UntrustedBoundaryPackageLmsEnvelope, pk: &LmsPublicKey) -> Result<(BoundaryPackageSigningInputs, u32, String), WitnessCheckError> {
    let UntrustedBoundaryPackageLmsEnvelope { ref schema, ref signature_kind, ref spec_id, ref contract_id, ref abi_id, ref dossier_blake3, ref so_blake3, ref impl_cert_blake3, ref merkle_v2_blake3, static_stack_bound_bytes, ref receipt_blake3, ref symbol_text_blake3, ref claim_id, ref lms_signature_hex } = *env;
    let d = decode_strict_hex_32;
    let inputs = BoundaryPackageSigningInputs { spec_id: d(spec_id, "spec_id")?, contract_id: d(contract_id, "contract_id")?, abi_id: d(abi_id, "abi_id")?, dossier_blake3: d(dossier_blake3, "dossier_blake3")?, so_blake3: d(so_blake3, "so_blake3")?, impl_cert_blake3: d(impl_cert_blake3, "impl_cert_blake3")?, merkle_v2_blake3: d(merkle_v2_blake3, "merkle_v2_blake3")?, static_stack_bound_bytes, receipt_blake3: d(receipt_blake3, "receipt_blake3")?, symbol_text_blake3: d(symbol_text_blake3, "symbol_text_blake3")?, claim_id: d(claim_id, "claim_id")? };
    let (q, pkb) = check_env(schema, BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, signature_kind, lms_signature_hex, pk, &canonical_boundary_package_signing_message(&inputs))?;
    Ok((inputs, q, pkb))
}
pub(super) fn verify_lms_boundary_envelope_v2(env: &UntrustedBoundaryPackageLmsEnvelopeV2, pk: &LmsPublicKey) -> Result<(BoundaryPackageSigningInputsV2, u32, String), WitnessCheckError> {
    let UntrustedBoundaryPackageLmsEnvelopeV2 { ref schema, ref signature_kind, ref spec_id, ref contract_id, ref abi_id, ref dossier_blake3, ref so_blake3, ref impl_cert_blake3, ref merkle_v2_blake3, static_stack_bound_bytes, ref receipt_blake3, ref symbol_text_blake3, ref claim_id, ref lms_signature_hex } = *env;
    let (d, o) = (decode_strict_hex_32, |h: &Option<String>, f: &str| h.as_deref().map(|r| decode_strict_hex_32(r, f)).transpose());
    let inputs = BoundaryPackageSigningInputsV2 { spec_id: d(spec_id, "spec_id")?, contract_id: d(contract_id, "contract_id")?, abi_id: d(abi_id, "abi_id")?, dossier_blake3: o(dossier_blake3, "dossier_blake3")?, so_blake3: d(so_blake3, "so_blake3")?, impl_cert_blake3: o(impl_cert_blake3, "impl_cert_blake3")?, merkle_v2_blake3: o(merkle_v2_blake3, "merkle_v2_blake3")?, static_stack_bound_bytes, receipt_blake3: o(receipt_blake3, "receipt_blake3")?, symbol_text_blake3: d(symbol_text_blake3, "symbol_text_blake3")?, claim_id: o(claim_id, "claim_id")? };
    let (q, pkb) = check_env(schema, BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA, signature_kind, lms_signature_hex, pk, &canonical_boundary_package_signing_message_v2(&inputs))?;
    Ok((inputs, q, pkb))
}
