//! Detached envelope authentication. Neither schema can confer proof admission.
use noble_pcc::pqc_lms::{verify_lms_signature, LmsPublicKey, LmsSignature, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND};
use serde::{Deserialize, Serialize};
use super::{
    decode_strict_hex_32, werr, WitnessCheckError, BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA,
    BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA, BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN,
    BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2,
};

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

pub fn canonical_boundary_package_signing_message(inputs: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let BoundaryPackageSigningInputs {
        spec_id, contract_id, abi_id, dossier_blake3, so_blake3, impl_cert_blake3,
        merkle_v2_blake3, static_stack_bound_bytes, receipt_blake3, symbol_text_blake3, claim_id,
    } = *inputs;
    let mut msg = Vec::with_capacity(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN.len().saturating_add(339));
    msg.extend_from_slice(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN.as_bytes());
    for part in [&spec_id, &contract_id, &abi_id, &dossier_blake3, &so_blake3, &impl_cert_blake3, &merkle_v2_blake3] {
        msg.push(0u8);
        msg.extend_from_slice(part);
    }
    msg.push(0u8);
    msg.extend_from_slice(&static_stack_bound_bytes.to_le_bytes());
    for part in [&receipt_blake3, &symbol_text_blake3, &claim_id] {
        msg.push(0u8);
        msg.extend_from_slice(part);
    }
    msg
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

fn push_opt32(msg: &mut Vec<u8>, part: Option<[u8; 32]>) {
    match part {
        Some(bytes) => { msg.push(1u8); msg.extend_from_slice(&bytes); }
        None => msg.push(0u8),
    }
}

pub fn canonical_boundary_package_signing_message_v2(inputs: &BoundaryPackageSigningInputsV2) -> Vec<u8> {
    let BoundaryPackageSigningInputsV2 {
        spec_id, contract_id, abi_id, dossier_blake3, so_blake3, impl_cert_blake3,
        merkle_v2_blake3, static_stack_bound_bytes, receipt_blake3, symbol_text_blake3, claim_id,
    } = *inputs;
    let mut msg = Vec::with_capacity(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2.len().saturating_add(256));
    msg.extend_from_slice(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2.as_bytes());
    for part in [Some(spec_id), Some(contract_id), Some(abi_id), dossier_blake3, Some(so_blake3), impl_cert_blake3, merkle_v2_blake3] {
        push_opt32(&mut msg, part);
    }
    msg.push(0u8);
    msg.extend_from_slice(&static_stack_bound_bytes.to_le_bytes());
    for part in [receipt_blake3, Some(symbol_text_blake3), claim_id] {
        push_opt32(&mut msg, part);
    }
    msg
}

fn check_envelope_header_and_sig(
    schema: &str, expected_schema: &str, signature_kind: &str, lms_signature_hex: &str, pubkey: &LmsPublicKey, msg: &[u8],
) -> Result<(u32, String), WitnessCheckError> {
    if schema != expected_schema { return Err(werr("E_WITNESS_PACKAGE_SCHEMA", format!("unexpected LMS envelope schema `{schema}`"))); }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND { return Err(werr("E_WITNESS_LMS_SIGNATURE_KIND", format!("unexpected LMS signature_kind `{signature_kind}`"))); }
    let sig = LmsSignature::from_hex(lms_signature_hex).map_err(|e| werr(e.code, e.message))?;
    let verified = verify_lms_signature(pubkey, &sig, msg).map_err(|e| werr(e.code, e.message))?;
    Ok((verified.leaf_index_q(), verified.pubkey_blake3().to_string()))
}

pub(super) fn verify_lms_boundary_envelope(
    envelope: &UntrustedBoundaryPackageLmsEnvelope, pubkey: &LmsPublicKey,
) -> Result<(BoundaryPackageSigningInputs, u32, String), WitnessCheckError> {
    let UntrustedBoundaryPackageLmsEnvelope {
        ref schema, ref signature_kind, ref spec_id, ref contract_id, ref abi_id,
        ref dossier_blake3, ref so_blake3, ref impl_cert_blake3, ref merkle_v2_blake3,
        static_stack_bound_bytes, ref receipt_blake3, ref symbol_text_blake3, ref claim_id,
        ref lms_signature_hex,
    } = *envelope;
    let inputs = BoundaryPackageSigningInputs {
        spec_id: decode_strict_hex_32(spec_id, "spec_id")?, contract_id: decode_strict_hex_32(contract_id, "contract_id")?,
        abi_id: decode_strict_hex_32(abi_id, "abi_id")?, dossier_blake3: decode_strict_hex_32(dossier_blake3, "dossier_blake3")?,
        so_blake3: decode_strict_hex_32(so_blake3, "so_blake3")?, impl_cert_blake3: decode_strict_hex_32(impl_cert_blake3, "impl_cert_blake3")?,
        merkle_v2_blake3: decode_strict_hex_32(merkle_v2_blake3, "merkle_v2_blake3")?, static_stack_bound_bytes,
        receipt_blake3: decode_strict_hex_32(receipt_blake3, "receipt_blake3")?,
        symbol_text_blake3: decode_strict_hex_32(symbol_text_blake3, "symbol_text_blake3")?,
        claim_id: decode_strict_hex_32(claim_id, "claim_id")?,
    };
    let (leaf_q, pk_b3) = check_envelope_header_and_sig(
        schema, BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, signature_kind, lms_signature_hex, pubkey,
        &canonical_boundary_package_signing_message(&inputs),
    )?;
    Ok((inputs, leaf_q, pk_b3))
}

pub(super) fn verify_lms_boundary_envelope_v2(
    envelope: &UntrustedBoundaryPackageLmsEnvelopeV2, pubkey: &LmsPublicKey,
) -> Result<(BoundaryPackageSigningInputsV2, u32, String), WitnessCheckError> {
    let UntrustedBoundaryPackageLmsEnvelopeV2 {
        ref schema, ref signature_kind, ref spec_id, ref contract_id, ref abi_id,
        ref dossier_blake3, ref so_blake3, ref impl_cert_blake3, ref merkle_v2_blake3,
        static_stack_bound_bytes, ref receipt_blake3, ref symbol_text_blake3, ref claim_id,
        ref lms_signature_hex,
    } = *envelope;
    let opt = |hex: &Option<String>, f: &str| hex.as_deref().map(|r| decode_strict_hex_32(r, f)).transpose();
    let inputs = BoundaryPackageSigningInputsV2 {
        spec_id: decode_strict_hex_32(spec_id, "spec_id")?, contract_id: decode_strict_hex_32(contract_id, "contract_id")?,
        abi_id: decode_strict_hex_32(abi_id, "abi_id")?, dossier_blake3: opt(dossier_blake3, "dossier_blake3")?,
        so_blake3: decode_strict_hex_32(so_blake3, "so_blake3")?, impl_cert_blake3: opt(impl_cert_blake3, "impl_cert_blake3")?,
        merkle_v2_blake3: opt(merkle_v2_blake3, "merkle_v2_blake3")?, static_stack_bound_bytes,
        receipt_blake3: opt(receipt_blake3, "receipt_blake3")?,
        symbol_text_blake3: decode_strict_hex_32(symbol_text_blake3, "symbol_text_blake3")?,
        claim_id: opt(claim_id, "claim_id")?,
    };
    let (leaf_q, pk_b3) = check_envelope_header_and_sig(
        schema, BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA, signature_kind, lms_signature_hex, pubkey,
        &canonical_boundary_package_signing_message_v2(&inputs),
    )?;
    Ok((inputs, leaf_q, pk_b3))
}
