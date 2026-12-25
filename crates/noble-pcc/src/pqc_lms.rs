use noble_verify_core::pqc_lms as core_lms;
pub use noble_verify_core::pqc_lms::{
    canonical_approval_signing_message, canonical_receipt_signing_message,
    canonical_spec_manifest_signing_message, ct_root_eq, decode_hex, encode_hex, keccak_f1600,
    sha3_384, sha3_512, shake256, shake256_32, HssPublicKey, HssSignature, LmsError, LmsPublicKey,
    LmsSignature, LmsTreeHeight, PqcLmsError, E_HSS_BAD_LEVELS, E_HSS_BAD_NSP,
    E_HSS_BAD_PUBKEY_LEN, E_HSS_BAD_SIG_LEN, E_HSS_HEIGHT_MISMATCH, E_LMS_BAD_HEX,
    E_LMS_BAD_PUBKEY_LEN, E_LMS_BAD_PUBKEY_TYPE, E_LMS_BAD_SIG_LEN, E_LMS_BAD_SIG_TYPE,
    E_LMS_MSG_TOO_LONG, E_LMS_OOB_LEAF, E_LMS_ROOT_MISMATCH,
    HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10, HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5,
    HSS_L2_H10_ALGORITHM_LABEL, HSS_L2_H10_SIGNATURE_BYTES, HSS_L2_H5_ALGORITHM_LABEL,
    HSS_L2_H5_SIGNATURE_BYTES, HSS_L2_LEVELS, HSS_L2_NSP, HSS_PUBKEY_BYTES, LMOTS_N, LMOTS_P,
    LMOTS_SHAKE_N32_W8, LMS_ALGORITHM_LABEL, LMS_APPROVAL_SIGNING_DOMAIN,
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_H10_ALGORITHM_LABEL, LMS_H10_MAX_LEAVES,
    LMS_H10_SIGNATURE_BYTES, LMS_H10_TREE_HEIGHT, LMS_MAX_LEAVES, LMS_MAX_MSG_BYTES,
    LMS_PUBKEY_BYTES, LMS_RECEIPT_SIGNING_DOMAIN, LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H5,
    LMS_SIGNATURE_BYTES, LMS_SIG_PREFIX_BYTES, LMS_SPEC_MANIFEST_DOMAIN, LMS_TREE_HEIGHT,
};
use serde::{Deserialize, Serialize};
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedLmsDossierApproval {
    pub schema: String,
    pub dossier_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub approved_by: String,
    pub approved_at_utc: String,
    pub signature_kind: String,
    pub lms_signature_hex: String,
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::pqc_lms::VerifiedLmsSignature; fn forge() -> VerifiedLmsSignature { VerifiedLmsSignature { algorithm: String::new(), lms_type: 0, lmots_type: 0, leaf_index_q: 0, tree_i_hex: String::new(), root_hex: String::new(), pubkey_blake3: String::new(), message_blake3: String::new(), signature_blake3: String::new() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsSignature {
    algorithm: String,
    lms_type: u32,
    lmots_type: u32,
    leaf_index_q: u32,
    tree_i_hex: String,
    root_hex: String,
    pubkey_blake3: String,
    message_blake3: String,
    signature_blake3: String,
}
impl VerifiedLmsSignature {
    fn from_core(v: &core_lms::VerifiedLmsSignature) -> Self {
        Self {
            algorithm: v.algorithm().into(),
            lms_type: v.lms_type(),
            lmots_type: v.lmots_type(),
            leaf_index_q: v.leaf_index_q(),
            tree_i_hex: v.tree_i_hex().into(),
            root_hex: v.root_hex().into(),
            pubkey_blake3: v.pubkey_blake3().into(),
            message_blake3: v.message_blake3().into(),
            signature_blake3: v.signature_blake3().into(),
        }
    }
    getters!(
        str algorithm: &str;
        copy lms_type: u32;
        copy lmots_type: u32;
        copy leaf_index_q: u32;
        str tree_i_hex: &str;
        str root_hex: &str;
        str pubkey_blake3: &str;
        str message_blake3: &str;
        str signature_blake3: &str;
    );
}
pub fn verify_lms_signature(
    pubkey: &LmsPublicKey,
    sig: &LmsSignature,
    msg: &[u8],
) -> Result<VerifiedLmsSignature, LmsError> {
    core_lms::verify_lms_signature(pubkey, sig, msg).map(|v| VerifiedLmsSignature::from_core(&v))
}
fn serialize_tree_height<S: serde::Serializer>(h: &LmsTreeHeight, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(match h {
        LmsTreeHeight::H5 => "H5",
        LmsTreeHeight::H10 => "H10",
    })
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::pqc_lms::{LmsTreeHeight, VerifiedHssAudit, VerifiedLmsSignature}; fn forge(level0_verification: VerifiedLmsSignature, level1_verification: VerifiedLmsSignature) -> VerifiedHssAudit { VerifiedHssAudit { algorithm: String::new(), levels: 2, tree_height: LmsTreeHeight::H5, level0_leaf_q: 0, level1_leaf_q: 0, root_pubkey_blake3: String::new(), child_pubkey_blake3: String::new(), message_blake3: String::new(), signature_blake3: String::new(), level0_verification, level1_verification } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedHssAudit {
    algorithm: String,
    levels: u32,
    #[serde(serialize_with = "serialize_tree_height")]
    tree_height: LmsTreeHeight,
    level0_leaf_q: u32,
    level1_leaf_q: u32,
    root_pubkey_blake3: String,
    child_pubkey_blake3: String,
    message_blake3: String,
    signature_blake3: String,
    level0_verification: VerifiedLmsSignature,
    level1_verification: VerifiedLmsSignature,
}
impl VerifiedHssAudit {
    getters!(
        str algorithm: &str;
        copy levels: u32;
        copy tree_height: LmsTreeHeight;
        copy level0_leaf_q: u32;
        copy level1_leaf_q: u32;
        str root_pubkey_blake3: &str;
        str child_pubkey_blake3: &str;
        str message_blake3: &str;
        str signature_blake3: &str;
        cref level0_verification: VerifiedLmsSignature;
        cref level1_verification: VerifiedLmsSignature;
    );
}
pub fn verify_hss_signature(
    root_pk: &HssPublicKey,
    msg: &[u8],
    sig: &HssSignature,
) -> Result<VerifiedHssAudit, PqcLmsError> {
    let a = core_lms::verify_hss_signature(root_pk, msg, sig)?;
    Ok(VerifiedHssAudit {
        algorithm: a.algorithm().into(),
        levels: a.levels(),
        tree_height: a.tree_height(),
        level0_leaf_q: a.level0_leaf_q(),
        level1_leaf_q: a.level1_leaf_q(),
        root_pubkey_blake3: a.root_pubkey_blake3().into(),
        child_pubkey_blake3: a.child_pubkey_blake3().into(),
        message_blake3: a.message_blake3().into(),
        signature_blake3: a.signature_blake3().into(),
        level0_verification: VerifiedLmsSignature::from_core(a.level0_verification()),
        level1_verification: VerifiedLmsSignature::from_core(a.level1_verification()),
    })
}
