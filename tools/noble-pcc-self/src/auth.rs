use alloc::{format, vec::Vec};

pub use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::DEV_CI_LMS_PUBKEY_BLAKE3;
use noble_pcc_elf_core::tcb_parsers::pcc_self_cic_core::pcc_self_verify_v3_auth_core;
pub use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::NpkgLmsSigningInputsV3 as V3SigningInputs;
use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::{
    encode_npkg_lms_signing_message_v3_core, is_dev_ci_hss_pubkey_core, is_dev_ci_lms_pubkey_core,
};

use crate::types::{AdmitAuth, AdmitError, MinimalAuthVerdict};

pub const NPKG_LMS_SIGNING_DOMAIN_V3: &[u8] = b"noble-lms-npkg/v3";

pub fn is_dev_ci_pubkey_wire(pk_bytes: &[u8]) -> bool {
    is_dev_ci_lms_pubkey_core(pk_bytes) || is_dev_ci_hss_pubkey_core(pk_bytes)
}

pub fn canonical_v3_signing_message(inputs: &V3SigningInputs) -> Vec<u8> {
    encode_npkg_lms_signing_message_v3_core(inputs, false).to_vec()
}

pub fn verify_v3_auth(
    inputs: &V3SigningInputs,
    auth: &AdmitAuth<'_>,
) -> Result<MinimalAuthVerdict, AdmitError> {
    pcc_self_verify_v3_auth_core(inputs, auth)
        .map_err(|kind| AdmitError::new(kind, format!("v3 auth failed: {}", kind.code())))
}
