#![forbid(unsafe_code)]
//! Trusted `serde`-enabled facade over the `#![no_std]` zero-POSIX cryptographic core in
//! `noble_verify_core::pqc_lms` (NIST FIPS 202 Keccak-f[1600]/SHA3-384/SHA3-512/SHAKE256 and
//! NIST SP 800-208 / RFC 8554 1-level LMS & 2-level HSS verification).
//!
//! All Keccak sponge math, Winternitz LM-OTS chain recovery, Merkle path verification, and
//! constant-time 256-bit root comparison (`ct_root_eq`) live strictly in
//! `crates/noble-verify-core/src/pqc_lms.rs` (`#![no_std]` + `alloc`, zero `serde`, zero POSIX).
//!
//! TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.
//! - Private-constructor validated newtypes (`LmsPublicKey`, `LmsSignature`, `HssPublicKey`,
//!   `HssSignature`).
//! - `VerifiedLmsSignature` and `VerifiedHssAudit` have private fields, `Serialize` ONLY
//!   (ZERO `Deserialize`, ZERO `Default`), and are minted SOLELY by [`verify_lms_signature`]
//!   / [`verify_hss_signature`] after delegating to `noble_verify_core::pqc_lms`.

use noble_verify_core::pqc_lms as core_lms;
use serde::{Deserialize, Serialize};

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

/// Untrusted JSON wire representation of a CNSA 2.0 NIST SP 800-208 `LMS_SHAKE_M32_H5`
/// detached dossier approval (`signature_kind = "lms_shake_m32_h5_cnsa2"`).
///
/// Strictly `#[serde(deny_unknown_fields)]`, zero `#[serde(default)]`.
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

/// Sealed cryptographic witness proving that an `LMS_SHAKE_M32_H5` / `H10` +
/// `LMOTS_SHAKE_N32_W8` signature verified against a specific [`LmsPublicKey`] and message.
///
/// - Strictly PRIVATE fields; `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**).
/// - Minted SOLELY by [`verify_lms_signature`] / [`verify_hss_signature`].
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
            algorithm: v.algorithm().to_string(),
            lms_type: v.lms_type(),
            lmots_type: v.lmots_type(),
            leaf_index_q: v.leaf_index_q(),
            tree_i_hex: v.tree_i_hex().to_string(),
            root_hex: v.root_hex().to_string(),
            pubkey_blake3: v.pubkey_blake3().to_string(),
            message_blake3: v.message_blake3().to_string(),
            signature_blake3: v.signature_blake3().to_string(),
        }
    }
    pub fn algorithm(&self) -> &str { &self.algorithm }
    pub const fn lms_type(&self) -> u32 { self.lms_type }
    pub const fn lmots_type(&self) -> u32 { self.lmots_type }
    pub const fn leaf_index_q(&self) -> u32 { self.leaf_index_q }
    pub fn tree_i_hex(&self) -> &str { &self.tree_i_hex }
    pub fn root_hex(&self) -> &str { &self.root_hex }
    pub fn pubkey_blake3(&self) -> &str { &self.pubkey_blake3 }
    pub fn message_blake3(&self) -> &str { &self.message_blake3 }
    pub fn signature_blake3(&self) -> &str { &self.signature_blake3 }
}

/// Strictly read-only NIST SP 800-208 / RFC 8554 `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` +
/// `LMOTS_SHAKE_N32_W8` signature verifier delegating directly to `noble_verify_core::pqc_lms`.
pub fn verify_lms_signature(
    pubkey: &LmsPublicKey,
    sig: &LmsSignature,
    msg: &[u8],
) -> Result<VerifiedLmsSignature, LmsError> {
    let verified = core_lms::verify_lms_signature(pubkey, sig, msg)?;
    Ok(VerifiedLmsSignature::from_core(&verified))
}

fn serialize_tree_height<S: serde::Serializer>(
    height: &LmsTreeHeight,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    match height {
        LmsTreeHeight::H5 => serializer.serialize_str("H5"),
        LmsTreeHeight::H10 => serializer.serialize_str("H10"),
    }
}

/// Sealed cryptographic audit token proving that a 2-level SP 800-208 HSS signature
/// verified end-to-end against a specific [`HssPublicKey`] and message.
///
/// - Strictly PRIVATE fields; `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**).
/// - Minted SOLELY by [`verify_hss_signature`].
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
    pub fn algorithm(&self) -> &str { &self.algorithm }
    pub const fn levels(&self) -> u32 { self.levels }
    pub const fn tree_height(&self) -> LmsTreeHeight { self.tree_height }
    pub const fn level0_leaf_q(&self) -> u32 { self.level0_leaf_q }
    pub const fn level1_leaf_q(&self) -> u32 { self.level1_leaf_q }
    pub fn root_pubkey_blake3(&self) -> &str { &self.root_pubkey_blake3 }
    pub fn child_pubkey_blake3(&self) -> &str { &self.child_pubkey_blake3 }
    pub fn message_blake3(&self) -> &str { &self.message_blake3 }
    pub fn signature_blake3(&self) -> &str { &self.signature_blake3 }
    pub const fn level0_verification(&self) -> &VerifiedLmsSignature { &self.level0_verification }
    pub const fn level1_verification(&self) -> &VerifiedLmsSignature { &self.level1_verification }
}

/// Strictly read-only NIST SP 800-208 / RFC 8554 2-level HSS (`L = 2`) verifier delegating
/// directly to `noble_verify_core::pqc_lms::verify_hss_signature`.
pub fn verify_hss_signature(
    root_pk: &HssPublicKey,
    msg: &[u8],
    sig: &HssSignature,
) -> Result<VerifiedHssAudit, PqcLmsError> {
    let audit = core_lms::verify_hss_signature(root_pk, msg, sig)?;
    Ok(VerifiedHssAudit {
        algorithm: audit.algorithm().to_string(),
        levels: audit.levels(),
        tree_height: audit.tree_height(),
        level0_leaf_q: audit.level0_leaf_q(),
        level1_leaf_q: audit.level1_leaf_q(),
        root_pubkey_blake3: audit.root_pubkey_blake3().to_string(),
        child_pubkey_blake3: audit.child_pubkey_blake3().to_string(),
        message_blake3: audit.message_blake3().to_string(),
        signature_blake3: audit.signature_blake3().to_string(),
        level0_verification: VerifiedLmsSignature::from_core(audit.level0_verification()),
        level1_verification: VerifiedLmsSignature::from_core(audit.level1_verification()),
    })
}



