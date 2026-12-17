use alloc::{format, vec::Vec};

use noble_pcc_elf_core::blake3_core::blake3_hash_256;
use noble_pcc_elf_core::pqc_lms_core::{
    ct_root_eq, verify_hss_l2_signature_wire, verify_lms_signature_wire, HSS_PUBKEY_BYTES,
    LMS_PUBKEY_BYTES,
};

use crate::types::{
    deny, AdmitAuth, AdmitError, AdmitErrorKind, MinimalAuthVerdict, MinimalElfKind,
    MinimalFatLayout,
};

pub const NPKG_LMS_SIGNING_DOMAIN_V3: &[u8] = b"noble-lms-npkg/v3";

/// Exact BLAKE3-256 of the deterministic dev/CI `LMS_SHAKE_M32_H5` 56-byte public key.
/// Rejected unconditionally in production admission (`E_RELEASE_DEV_KEY_FORBIDDEN`).
pub const DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = [
    0x68, 0xb0, 0x37, 0xbd, 0x70, 0xad, 0xb2, 0xf7,
    0x5b, 0x65, 0x67, 0x68, 0x00, 0xf5, 0xb6, 0xb3,
    0x62, 0x38, 0x52, 0xfc, 0x83, 0x98, 0x41, 0x52,
    0x76, 0x36, 0x8c, 0xce, 0x70, 0xf5, 0x4a, 0xd8,
];

/// All 14 fields cryptographically bound by `"noble-lms-npkg/v3"` (358 B, ZERO `..` wildcards).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V3SigningInputs {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub approval_blake3: [u8; 32],
    pub proof_table_blake3: [u8; 32],
    pub layout: MinimalFatLayout,
    pub elf_kind: MinimalElfKind,
    pub version: u32,
    pub verification_depth: u32,
}

pub fn is_dev_ci_pubkey_wire(pk_bytes: &[u8]) -> bool {
    let top_pk = if pk_bytes.len() == HSS_PUBKEY_BYTES {
        &pk_bytes[4..HSS_PUBKEY_BYTES]
    } else if pk_bytes.len() == LMS_PUBKEY_BYTES {
        pk_bytes
    } else {
        return false;
    };
    ct_root_eq(&blake3_hash_256(top_pk), &DEV_CI_LMS_PUBKEY_BLAKE3)
}

pub fn canonical_v3_signing_message(inputs: &V3SigningInputs) -> Vec<u8> {
    let V3SigningInputs {
        spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3,
        symtab_blake3, witness_blake3, approval_blake3, proof_table_blake3, layout, elf_kind,
        version, verification_depth,
    } = *inputs;
    let mut msg = Vec::with_capacity(358);
    msg.extend_from_slice(NPKG_LMS_SIGNING_DOMAIN_V3);
    msg.push(0u8);
    for d in [
        spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3,
        symtab_blake3, witness_blake3, approval_blake3, proof_table_blake3,
    ] {
        msg.extend_from_slice(&d);
        msg.push(0u8);
    }
    msg.push(layout.wire_byte());
    msg.push(elf_kind.wire_byte());
    msg.extend_from_slice(&version.to_le_bytes());
    msg.extend_from_slice(&verification_depth.to_le_bytes());
    msg
}

pub fn verify_v3_auth(inputs: &V3SigningInputs, auth: &AdmitAuth<'_>) -> Result<MinimalAuthVerdict, AdmitError> {
    match *auth {
        AdmitAuth::KeylessPinnedSpec { expected_spec_id, expected_exec_text_blake3, expected_artifact_blake3 } => {
            if !ct_root_eq(&inputs.spec_id, &expected_spec_id) {
                return deny(AdmitErrorKind::SpecIdMismatch, "container spec_id pin mismatch");
            }
            if let Some(exp) = expected_exec_text_blake3 {
                if !ct_root_eq(&inputs.exec_text_blake3, &exp) {
                    return deny(AdmitErrorKind::ArtifactBindingMismatch, "exec_text_blake3 pin mismatch");
                }
            }
            if let Some(exp) = expected_artifact_blake3 {
                if !ct_root_eq(&inputs.artifact_blake3, &exp) {
                    return deny(AdmitErrorKind::ArtifactBindingMismatch, "artifact_blake3 pin mismatch");
                }
            }
            Ok(MinimalAuthVerdict::KeylessPinnedSpec)
        }
        AdmitAuth::LmsV3 { pubkey_bytes, sig_bytes } => {
            if is_dev_ci_pubkey_wire(pubkey_bytes) {
                return deny(AdmitErrorKind::DevKeyForbidden, "DEV_CI_LMS_PUBKEY_BLAKE3 unconditionally rejected");
            }
            let msg = canonical_v3_signing_message(inputs);
            let hdr = verify_lms_signature_wire(pubkey_bytes, sig_bytes, &msg)
                .map_err(|e| AdmitError::new(AdmitErrorKind::LmsSignatureInvalid, format!("LMS v3 failed: {e:?}")))?;
            Ok(MinimalAuthVerdict::LmsVerified(hdr))
        }
        AdmitAuth::HssL2V3 { pubkey_bytes, sig_bytes } => {
            if is_dev_ci_pubkey_wire(pubkey_bytes) {
                return deny(AdmitErrorKind::DevKeyForbidden, "DEV_CI_LMS_PUBKEY_BLAKE3 HSS root rejected");
            }
            let msg = canonical_v3_signing_message(inputs);
            let ok = verify_hss_l2_signature_wire(pubkey_bytes, sig_bytes, &msg)
                .map_err(|e| AdmitError::new(AdmitErrorKind::LmsSignatureInvalid, format!("HSS L2 v3 failed: {e:?}")))?;
            Ok(MinimalAuthVerdict::HssL2Verified(ok))
        }
    }
}
