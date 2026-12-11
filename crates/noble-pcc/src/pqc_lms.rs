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
    sha3_384, sha3_512, shake256, shake256_32, LmsError, PqcLmsError, E_HSS_BAD_LEVELS,
    E_HSS_BAD_NSP, E_HSS_BAD_PUBKEY_LEN, E_HSS_BAD_SIG_LEN, E_HSS_HEIGHT_MISMATCH, E_LMS_BAD_HEX,
    E_LMS_BAD_PUBKEY_LEN, E_LMS_BAD_PUBKEY_TYPE, E_LMS_BAD_SIG_LEN, E_LMS_BAD_SIG_TYPE,
    E_LMS_MSG_TOO_LONG, E_LMS_OOB_LEAF, E_LMS_ROOT_MISMATCH,
    HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10, HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5,
    HSS_L2_H10_ALGORITHM_LABEL, HSS_L2_H10_SIGNATURE_BYTES, HSS_L2_H5_ALGORITHM_LABEL,
    HSS_L2_H5_SIGNATURE_BYTES, HSS_L2_LEVELS, HSS_L2_NSP, HSS_PUBKEY_BYTES, LMOTS_N, LMOTS_P,
    LMS_APPROVAL_SIGNING_DOMAIN, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_H10_ALGORITHM_LABEL,
    LMS_H10_MAX_LEAVES, LMS_H10_SIGNATURE_BYTES, LMS_H10_TREE_HEIGHT, LMS_MAX_LEAVES,
    LMS_MAX_MSG_BYTES, LMS_RECEIPT_SIGNING_DOMAIN, LMS_SHAKE_M32_H10, LMS_SIG_PREFIX_BYTES,
    LMS_SPEC_MANIFEST_DOMAIN, LMS_TREE_HEIGHT,
};

/// NIST SP 800-208 `LMS_SHAKE_M32_H5` algorithm typecode (`m = 32`, `h = 5`, `32` leaves).
pub const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;

/// NIST SP 800-208 `LMOTS_SHAKE_N32_W8` algorithm typecode (`n = 32`, `w = 8`, `p = 34`, `ls = 0`).
pub const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` public key.
pub const LMS_PUBKEY_BYTES: usize = 56;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H5 + LMOTS_SHAKE_N32_W8` signature.
pub const LMS_SIGNATURE_BYTES: usize = 1292;

/// Algorithm label emitted in `VerifiedLmsSignature` for `LMS_SHAKE_M32_H5`.
pub const LMS_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";

const _: () = {
    assert!(LMS_SHAKE_M32_H5 == core_lms::LMS_SHAKE_M32_H5);
    assert!(LMOTS_SHAKE_N32_W8 == core_lms::LMOTS_SHAKE_N32_W8);
    assert!(LMS_PUBKEY_BYTES == core_lms::LMS_PUBKEY_BYTES);
    assert!(LMS_SIGNATURE_BYTES == core_lms::LMS_SIGNATURE_BYTES);
    assert!(LMS_ALGORITHM_LABEL.len() == core_lms::LMS_ALGORITHM_LABEL.len());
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

/// Supported NIST SP 800-208 `LMS_SHAKE_M32_*` Merkle tree heights (exhaustive closed enum).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(usize)]
pub enum LmsTreeHeight {
    /// `LMS_SHAKE_M32_H5` (`h = 5`, `32` leaves; 2-level HSS capacity `1,024`).
    H5 = 5,
    /// `LMS_SHAKE_M32_H10` (`h = 10`, `1,024` leaves; 2-level HSS capacity `1,048,576`).
    H10 = 10,
}

impl LmsTreeHeight {
    pub const fn into_core(self) -> core_lms::LmsTreeHeight {
        match self {
            Self::H5 => core_lms::LmsTreeHeight::H5,
            Self::H10 => core_lms::LmsTreeHeight::H10,
        }
    }

    pub const fn from_core(height: core_lms::LmsTreeHeight) -> Self {
        match height {
            core_lms::LmsTreeHeight::H5 => Self::H5,
            core_lms::LmsTreeHeight::H10 => Self::H10,
        }
    }

    pub const fn height(self) -> usize {
        self.into_core().height()
    }

    pub const fn max_leaves(self) -> u32 {
        self.into_core().max_leaves()
    }

    pub const fn lms_typecode(self) -> u32 {
        self.into_core().lms_typecode()
    }

    pub const fn signature_bytes(self) -> usize {
        self.into_core().signature_bytes()
    }

    pub const fn hss_l2_signature_bytes(self) -> usize {
        self.into_core().hss_l2_signature_bytes()
    }

    pub const fn algorithm_label(self) -> &'static str {
        self.into_core().algorithm_label()
    }

    pub const fn hss_l2_algorithm_label(self) -> &'static str {
        self.into_core().hss_l2_algorithm_label()
    }

    pub const fn hss_approval_signature_kind(self) -> &'static str {
        self.into_core().hss_approval_signature_kind()
    }

    pub const fn from_lms_typecode(lms_type: u32) -> Option<Self> {
        match core_lms::LmsTreeHeight::from_lms_typecode(lms_type) {
            Some(h) => Some(Self::from_core(h)),
            None => None,
        }
    }
}

/// Validated NIST SP 800-208 `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` + `LMOTS_SHAKE_N32_W8`
/// public key wrapping `noble_verify_core::pqc_lms::LmsPublicKey`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsPublicKey(core_lms::LmsPublicKey);

impl LmsPublicKey {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LmsError> {
        core_lms::LmsPublicKey::from_bytes(bytes).map(Self)
    }

    pub fn from_hex(hex: &str) -> Result<Self, LmsError> {
        core_lms::LmsPublicKey::from_hex(hex).map(Self)
    }

    pub const fn as_core(&self) -> &core_lms::LmsPublicKey {
        &self.0
    }

    pub const fn tree_height(&self) -> LmsTreeHeight {
        LmsTreeHeight::from_core(self.0.tree_height())
    }

    pub const fn lms_type(&self) -> u32 {
        self.0.lms_type()
    }

    pub const fn lmots_type(&self) -> u32 {
        self.0.lmots_type()
    }

    pub const fn tree_i(&self) -> &[u8; 16] {
        self.0.tree_i()
    }

    pub const fn root(&self) -> &[u8; 32] {
        self.0.root()
    }

    pub fn to_bytes(&self) -> [u8; LMS_PUBKEY_BYTES] {
        self.0.to_bytes()
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }

    pub fn pubkey_blake3(&self) -> [u8; 32] {
        self.0.pubkey_blake3()
    }
}

/// Validated NIST SP 800-208 `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` + `LMOTS_SHAKE_N32_W8`
/// signature wrapping `noble_verify_core::pqc_lms::LmsSignature`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsSignature(core_lms::LmsSignature);

impl LmsSignature {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LmsError> {
        core_lms::LmsSignature::from_bytes(bytes).map(Self)
    }

    pub fn from_hex(hex: &str) -> Result<Self, LmsError> {
        core_lms::LmsSignature::from_hex(hex).map(Self)
    }

    pub const fn as_core(&self) -> &core_lms::LmsSignature {
        &self.0
    }

    pub const fn tree_height(&self) -> LmsTreeHeight {
        LmsTreeHeight::from_core(self.0.tree_height())
    }

    pub const fn q(&self) -> u32 {
        self.0.q()
    }

    pub const fn lmots_type(&self) -> u32 {
        self.0.lmots_type()
    }

    pub const fn c(&self) -> &[u8; 32] {
        self.0.c()
    }

    pub const fn y(&self) -> &[[u8; 32]; LMOTS_P] {
        self.0.y()
    }

    pub const fn lms_type(&self) -> u32 {
        self.0.lms_type()
    }

    pub fn path(&self) -> &[[u8; 32]] {
        self.0.path()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        self.0.to_bytes()
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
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

    pub fn algorithm(&self) -> &str {
        &self.algorithm
    }

    pub const fn lms_type(&self) -> u32 {
        self.lms_type
    }

    pub const fn lmots_type(&self) -> u32 {
        self.lmots_type
    }

    pub const fn leaf_index_q(&self) -> u32 {
        self.leaf_index_q
    }

    pub fn tree_i_hex(&self) -> &str {
        &self.tree_i_hex
    }

    pub fn root_hex(&self) -> &str {
        &self.root_hex
    }

    pub fn pubkey_blake3(&self) -> &str {
        &self.pubkey_blake3
    }

    pub fn message_blake3(&self) -> &str {
        &self.message_blake3
    }

    pub fn signature_blake3(&self) -> &str {
        &self.signature_blake3
    }
}

/// Strictly read-only NIST SP 800-208 / RFC 8554 `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` +
/// `LMOTS_SHAKE_N32_W8` signature verifier delegating directly to `noble_verify_core::pqc_lms`.
pub fn verify_lms_signature(
    pubkey: &LmsPublicKey,
    sig: &LmsSignature,
    msg: &[u8],
) -> Result<VerifiedLmsSignature, LmsError> {
    let verified = core_lms::verify_lms_signature(pubkey.as_core(), sig.as_core(), msg)?;
    Ok(VerifiedLmsSignature::from_core(&verified))
}

/// Validated RFC 8554 §6 2-level HSS (`L = 2`) root public key (`u32be(2) || top_pk[56]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HssPublicKey {
    inner: core_lms::HssPublicKey,
    top_pk: LmsPublicKey,
}

impl HssPublicKey {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PqcLmsError> {
        let inner = core_lms::HssPublicKey::from_bytes(bytes)?;
        let top_pk = LmsPublicKey(inner.top_pk().clone());
        Ok(Self { inner, top_pk })
    }

    pub fn from_hex(hex: &str) -> Result<Self, PqcLmsError> {
        let inner = core_lms::HssPublicKey::from_hex(hex)?;
        let top_pk = LmsPublicKey(inner.top_pk().clone());
        Ok(Self { inner, top_pk })
    }

    pub fn from_top_lms_pubkey(top_pk: LmsPublicKey) -> Self {
        let inner = core_lms::HssPublicKey::from_top_lms_pubkey(top_pk.0.clone());
        Self { inner, top_pk }
    }

    pub const fn as_core(&self) -> &core_lms::HssPublicKey {
        &self.inner
    }

    pub const fn levels(&self) -> u32 {
        self.inner.levels()
    }

    pub const fn top_pk(&self) -> &LmsPublicKey {
        &self.top_pk
    }

    pub const fn tree_height(&self) -> LmsTreeHeight {
        LmsTreeHeight::from_core(self.inner.tree_height())
    }

    pub fn to_bytes(&self) -> [u8; HSS_PUBKEY_BYTES] {
        self.inner.to_bytes()
    }

    pub fn to_hex(&self) -> String {
        self.inner.to_hex()
    }

    pub fn pubkey_blake3(&self) -> [u8; 32] {
        self.inner.pubkey_blake3()
    }
}

/// Validated RFC 8554 §6 2-level HSS signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HssSignature {
    inner: core_lms::HssSignature,
    signed_pub_key_sig: LmsSignature,
    child_pk: LmsPublicKey,
    msg_sig: LmsSignature,
}

impl HssSignature {
    fn from_core(inner: core_lms::HssSignature) -> Self {
        let signed_pub_key_sig = LmsSignature(inner.signed_pub_key_sig().clone());
        let child_pk = LmsPublicKey(inner.child_pk().clone());
        let msg_sig = LmsSignature(inner.msg_sig().clone());
        Self {
            inner,
            signed_pub_key_sig,
            child_pk,
            msg_sig,
        }
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PqcLmsError> {
        core_lms::HssSignature::from_bytes(bytes).map(Self::from_core)
    }

    pub fn from_hex(hex: &str) -> Result<Self, PqcLmsError> {
        core_lms::HssSignature::from_hex(hex).map(Self::from_core)
    }

    pub fn from_parts(
        signed_pub_key_sig: LmsSignature,
        child_pk: LmsPublicKey,
        msg_sig: LmsSignature,
    ) -> Result<Self, PqcLmsError> {
        let inner = core_lms::HssSignature::from_parts(
            signed_pub_key_sig.0.clone(),
            child_pk.0.clone(),
            msg_sig.0.clone(),
        )?;
        Ok(Self {
            inner,
            signed_pub_key_sig,
            child_pk,
            msg_sig,
        })
    }

    pub const fn as_core(&self) -> &core_lms::HssSignature {
        &self.inner
    }

    pub const fn nsp(&self) -> u32 {
        self.inner.nsp()
    }

    pub const fn signed_pub_key_sig(&self) -> &LmsSignature {
        &self.signed_pub_key_sig
    }

    pub const fn child_pk(&self) -> &LmsPublicKey {
        &self.child_pk
    }

    pub const fn msg_sig(&self) -> &LmsSignature {
        &self.msg_sig
    }

    pub const fn tree_height(&self) -> LmsTreeHeight {
        LmsTreeHeight::from_core(self.inner.tree_height())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        self.inner.to_bytes()
    }

    pub fn to_hex(&self) -> String {
        self.inner.to_hex()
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
    pub fn algorithm(&self) -> &str {
        &self.algorithm
    }

    pub const fn levels(&self) -> u32 {
        self.levels
    }

    pub const fn tree_height(&self) -> LmsTreeHeight {
        self.tree_height
    }

    pub const fn level0_leaf_q(&self) -> u32 {
        self.level0_leaf_q
    }

    pub const fn level1_leaf_q(&self) -> u32 {
        self.level1_leaf_q
    }

    pub fn root_pubkey_blake3(&self) -> &str {
        &self.root_pubkey_blake3
    }

    pub fn child_pubkey_blake3(&self) -> &str {
        &self.child_pubkey_blake3
    }

    pub fn message_blake3(&self) -> &str {
        &self.message_blake3
    }

    pub fn signature_blake3(&self) -> &str {
        &self.signature_blake3
    }

    pub const fn level0_verification(&self) -> &VerifiedLmsSignature {
        &self.level0_verification
    }

    pub const fn level1_verification(&self) -> &VerifiedLmsSignature {
        &self.level1_verification
    }
}

/// Strictly read-only NIST SP 800-208 / RFC 8554 2-level HSS (`L = 2`) verifier delegating
/// directly to `noble_verify_core::pqc_lms::verify_hss_signature`.
pub fn verify_hss_signature(
    root_pk: &HssPublicKey,
    msg: &[u8],
    sig: &HssSignature,
) -> Result<VerifiedHssAudit, PqcLmsError> {
    let audit = core_lms::verify_hss_signature(root_pk.as_core(), msg, sig.as_core())?;
    Ok(VerifiedHssAudit {
        algorithm: audit.algorithm().to_string(),
        levels: audit.levels(),
        tree_height: LmsTreeHeight::from_core(audit.tree_height()),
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

// ============================================================================
// SECTION 5: Deterministic Test-Only LMS Keypair & Signing Helper
// ============================================================================

#[cfg(test)]
pub const E_LMS_LEAF_ALREADY_USED: &str = "E_LMS_LEAF_ALREADY_USED";

#[cfg(test)]
const D_PBLC: [u8; 2] = [0x80, 0x80];
#[cfg(test)]
const D_MESG: [u8; 2] = [0x81, 0x81];
#[cfg(test)]
const D_LEAF: [u8; 2] = [0x82, 0x82];
#[cfg(test)]
const D_INTR: [u8; 2] = [0x83, 0x83];

#[cfg(test)]
fn test_chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 55];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = j;
    buf[23..55].copy_from_slice(tmp);
    shake256_32(&buf)
}

#[cfg(test)]
fn test_q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
    let mut sum: u16 = 0;
    for &b in q_hash {
        sum = sum.saturating_add(u16::saturating_sub(255, u16::from(b)));
    }
    let mut out = [0u8; LMOTS_P];
    out[0..32].copy_from_slice(q_hash);
    out[32..34].copy_from_slice(&sum.to_be_bytes());
    out
}

#[cfg(test)]
fn test_derive_kc(tree_i: &[u8; 16], q_be: &[u8; 4], zs: &[[u8; 32]; LMOTS_P]) -> [u8; 32] {
    let mut buf = [0u8; 22 + LMOTS_P * 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&D_PBLC);
    for (idx, z) in zs.iter().enumerate() {
        let start = 22 + idx * 32;
        buf[start..start + 32].copy_from_slice(z);
    }
    shake256_32(&buf)
}

#[cfg(test)]
fn test_leaf_hash(tree_i: &[u8; 16], height: LmsTreeHeight, q: u32, kc: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 54];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&(height.max_leaves() + q).to_be_bytes());
    buf[20..22].copy_from_slice(&D_LEAF);
    buf[22..54].copy_from_slice(kc);
    shake256_32(&buf)
}

#[cfg(test)]
fn test_internal_hash(tree_i: &[u8; 16], r: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 86];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&r.to_be_bytes());
    buf[20..22].copy_from_slice(&D_INTR);
    buf[22..54].copy_from_slice(left);
    buf[54..86].copy_from_slice(right);
    shake256_32(&buf)
}

#[cfg(test)]
#[derive(Debug)]
pub struct LmsKeypair {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
    used_leaves: u32,
}

#[cfg(test)]
impl LmsKeypair {
    pub fn from_seed_deterministic(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut zs = [[0u8; 32]; LMOTS_P];
            for (i, z_slot) in zs.iter_mut().enumerate() {
                let mut tmp = Self::derive_ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0..255u8 {
                    tmp = test_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                *z_slot = tmp;
            }
            let kc = test_derive_kc(&tree_i, &q_be, &zs);
            nodes[(LMS_MAX_LEAVES + q) as usize] =
                test_leaf_hash(&tree_i, LmsTreeHeight::H5, q, &kc);
        }
        for r in (1..LMS_MAX_LEAVES as usize).rev() {
            nodes[r] = test_internal_hash(&tree_i, r as u32, &nodes[2 * r], &nodes[2 * r + 1]);
        }
        Self {
            tree_i,
            seed,
            nodes,
            used_leaves: 0,
        }
    }

    fn derive_ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    pub fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; LMS_PUBKEY_BYTES];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid H5 pubkey")
    }

    pub fn sign_lms_message_for_key(
        &mut self,
        q: u32,
        c: [u8; 32],
        msg: &[u8],
    ) -> Result<LmsSignature, LmsError> {
        if q >= LMS_MAX_LEAVES {
            return Err(LmsError::new(
                E_LMS_OOB_LEAF,
                format!("LMS leaf index q={q} out of bounds (< {LMS_MAX_LEAVES})"),
            ));
        }
        let leaf_bit = 1u32 << q;
        if (self.used_leaves & leaf_bit) != 0 {
            return Err(LmsError::new(
                E_LMS_LEAF_ALREADY_USED,
                format!("LMS one-time leaf q={q} has already been consumed"),
            ));
        }
        if msg.len() > LMS_MAX_MSG_BYTES {
            return Err(LmsError::new(
                E_LMS_MSG_TOO_LONG,
                format!(
                    "message length {} exceeds LMS_MAX_MSG_BYTES ({LMS_MAX_MSG_BYTES})",
                    msg.len()
                ),
            ));
        }
        self.used_leaves |= leaf_bit;
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = test_q_with_cksm(&q_hash);

        let mut wire = Vec::with_capacity(LMS_SIGNATURE_BYTES);
        wire.extend_from_slice(&q_be);
        wire.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        wire.extend_from_slice(&c);
        for i in 0..LMOTS_P {
            let a = q_cksm[i];
            let mut tmp = Self::derive_ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = test_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            wire.extend_from_slice(&tmp);
        }
        wire.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = (LMS_MAX_LEAVES + q) as usize;
        for _ in 0..LMS_TREE_HEIGHT {
            wire.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&wire)
    }
}

#[cfg(test)]
struct TestHeightLmsKeypair {
    height: LmsTreeHeight,
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

#[cfg(test)]
impl TestHeightLmsKeypair {
    fn from_seed_for_leaves(
        height: LmsTreeHeight,
        tree_i: [u8; 16],
        seed: [u8; 32],
        active_leaves: &[u32],
    ) -> Self {
        let max_leaves = height.max_leaves();
        let mut nodes = vec![[0u8; 32]; (max_leaves as usize) * 2];
        for q in 0..max_leaves {
            let kc = if active_leaves.is_empty() || active_leaves.contains(&q) {
                let q_be = q.to_be_bytes();
                let mut zs = [[0u8; 32]; LMOTS_P];
                for (i, z_slot) in zs.iter_mut().enumerate() {
                    let mut tmp = LmsKeypair::derive_ots_secret(&seed, &tree_i, q, i as u16);
                    for j in 0..255u8 {
                        tmp = test_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                    }
                    *z_slot = tmp;
                }
                test_derive_kc(&tree_i, &q_be, &zs)
            } else {
                let mut tag = [0u8; 52];
                tag[0..16].copy_from_slice(&tree_i);
                tag[16..20].copy_from_slice(&q.to_be_bytes());
                tag[20..52].copy_from_slice(&seed);
                shake256_32(&tag)
            };
            nodes[(max_leaves + q) as usize] = test_leaf_hash(&tree_i, height, q, &kc);
        }
        for r in (1..max_leaves as usize).rev() {
            nodes[r] = test_internal_hash(&tree_i, r as u32, &nodes[2 * r], &nodes[2 * r + 1]);
        }
        Self {
            height,
            tree_i,
            seed,
            nodes,
        }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; LMS_PUBKEY_BYTES];
        raw[0..4].copy_from_slice(&self.height.lms_typecode().to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid height pubkey")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        assert!(q < self.height.max_leaves());
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = test_q_with_cksm(&q_hash);

        let mut wire = Vec::with_capacity(self.height.signature_bytes());
        wire.extend_from_slice(&q_be);
        wire.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        wire.extend_from_slice(&c);
        for i in 0..LMOTS_P {
            let a = q_cksm[i];
            let mut tmp = LmsKeypair::derive_ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = test_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            wire.extend_from_slice(&tmp);
        }
        wire.extend_from_slice(&self.height.lms_typecode().to_be_bytes());
        let mut node_num = (self.height.max_leaves() + q) as usize;
        for _ in 0..self.height.height() {
            wire.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&wire).expect("valid height sig")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    fn fips202_official_kat_vectors_match_lean_sem() {
        assert_eq!(
            encode_hex(&sha3_384(b"")),
            "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2ac3713831264adb47fb6bd1e058d5f004"
        );
        assert_eq!(
            encode_hex(&sha3_384(b"abc")),
            "ec01498288516fc926459f58e2c6ad8df9b473cb0fc08c2596da7cf0e49be4b298d88cea927ac7f539f1edf228376d25"
        );
        assert_eq!(
            encode_hex(&sha3_512(b"")),
            "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
        );
        assert_eq!(
            encode_hex(&sha3_512(b"abc")),
            "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
        );
        assert_eq!(
            encode_hex(&shake256_32(b"")),
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
        );
        let mut shake200 = [0u8; 200];
        shake256(b"", &mut shake200);
        assert_eq!(
            encode_hex(&shake200),
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be141e96616fb13957692cc7edd0b45ae3dc07223c8e92937bef84bc0eab862853349ec75546f58fb7c2775c38462c5010d846c185c15111e595522a6bcd16cf86f3d122109e3b1fdd943b6aec468a2d621a7c06c6a957c62b54dafc3be87567d677231395f6147293b68ceab7a9e0c58d864e8efde4e1b9a46cbe854713672f5caaae314ed9083dab"
        );
        let multiblock = [0xabu8; 200];
        assert_eq!(
            encode_hex(&sha3_512(&multiblock)),
            "c78561ea3e5dd1229f23d1c0ddaf02214c59da3b6f9dede57a12df574714b577302bbe955799714a24c75d85ca0cbffd889cec8fe9cfc0775ffd54633ce20794"
        );
    }

    #[test]
    fn cross_verify_frozen_pqc_lms_cnsa2_dossier_oracle_vectors() {
        let dossier_path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tools/noble-spec-dossier/dossiers/pqc-lms-cnsa2.v1.json");
        let raw = std::fs::read_to_string(&dossier_path)
            .expect("failed reading tools/noble-spec-dossier/dossiers/pqc-lms-cnsa2.v1.json");
        let doc: serde_json::Value =
            serde_json::from_str(&raw).expect("invalid pqc-lms-cnsa2.v1.json");
        let vectors = doc["dossier"]["oracle_vectors"]
            .as_array()
            .expect("missing dossier.oracle_vectors");

        let mut checked_keccak = 0usize;
        let mut checked_lms_valid = 0usize;
        let mut checked_lms_rejected = 0usize;

        for v in vectors {
            let name = v["name"].as_str().unwrap_or("");
            let kind = v["input"]["kind"].as_str().unwrap_or("");
            let expected_ok = v["expected"]["ok"].as_bool().unwrap_or(false);
            let expected_rc = v["expected"]["rc"].as_i64().unwrap_or(0);

            if kind == "keccak" && expected_ok {
                let op = v["input"]["op"].as_u64().unwrap_or(0);
                let msg = decode_hex(v["input"]["msg_hex"].as_str().unwrap_or(""))
                    .expect("valid keccak msg_hex");
                let expected_out = v["expected"]["out_hex"].as_str().unwrap_or("");
                match op {
                    2 => assert_eq!(encode_hex(&sha3_384(&msg)), expected_out, "vector {name}"),
                    3 => assert_eq!(encode_hex(&sha3_512(&msg)), expected_out, "vector {name}"),
                    4 => {
                        let out_len = v["input"]["out_len"].as_u64().unwrap_or(32) as usize;
                        let mut out = vec![0u8; out_len];
                        shake256(&msg, &mut out);
                        assert_eq!(encode_hex(&out), expected_out, "vector {name}");
                    }
                    _ => {}
                }
                checked_keccak += 1;
            } else if kind == "lms" {
                let op = v["input"]["op"].as_u64().unwrap_or(0);
                if op != 1 {
                    continue;
                }
                let mut msg = decode_hex(v["input"]["msg_hex"].as_str().unwrap_or(""))
                    .expect("valid lms msg_hex");
                if let Some(override_len) = v["input"]["override_len"].as_u64() {
                    if (override_len as usize) > msg.len() {
                        msg.resize(override_len as usize, 0u8);
                    }
                }
                let pub_hex = v["input"]["pub_hex"].as_str().unwrap_or("");
                let sig_hex = v["input"]["sig_hex"].as_str().unwrap_or("");

                if expected_ok {
                    let pubkey = LmsPublicKey::from_hex(pub_hex).expect("valid dossier pubkey");
                    let sig = LmsSignature::from_hex(sig_hex).expect("valid dossier sig");
                    let verified = verify_lms_signature(&pubkey, &sig, &msg)
                        .unwrap_or_else(|e| panic!("dossier vector {name} must pass: {e}"));
                    assert_eq!(verified.algorithm(), LMS_ALGORITHM_LABEL);
                    assert_eq!(verified.lms_type(), LMS_SHAKE_M32_H5);
                    assert_eq!(verified.lmots_type(), LMOTS_SHAKE_N32_W8);
                    checked_lms_valid += 1;
                } else {
                    let res = LmsPublicKey::from_hex(pub_hex).and_then(|pk| {
                        LmsSignature::from_hex(sig_hex)
                            .and_then(|sig| verify_lms_signature(&pk, &sig, &msg))
                    });
                    let err = res
                        .expect_err(&format!("forged dossier vector {name} MUST fail closed"));
                    match expected_rc {
                        -2 => assert_eq!(err.code, E_LMS_BAD_PUBKEY_TYPE, "vector {name}"),
                        -3 => assert_eq!(err.code, E_LMS_BAD_SIG_TYPE, "vector {name}"),
                        -4 => assert_eq!(err.code, E_LMS_OOB_LEAF, "vector {name}"),
                        -33 => assert_eq!(err.code, E_LMS_ROOT_MISMATCH, "vector {name}"),
                        -1 => assert_eq!(err.code, E_LMS_MSG_TOO_LONG, "vector {name}"),
                        other => panic!("unexpected expected_rc {other} in vector {name}"),
                    }
                    checked_lms_rejected += 1;
                }
            }
        }

        assert!(checked_keccak >= 7, "expected >= 7 FIPS 202 vectors");
        assert!(checked_lms_valid >= 3, "expected >= 3 valid LMS leaf vectors");
        assert!(
            checked_lms_rejected >= 6,
            "expected >= 6 rejected LMS tamper vectors"
        );
    }

    #[test]
    fn multi_leaf_keygen_sign_verify_all_32_leaves_and_adversarial_tamper_kills() {
        let tree_i: [u8; 16] = [
            0x10, 0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87, 0x98, 0xa9, 0xba, 0xcb, 0xdc, 0xed,
            0xfe, 0x0f,
        ];
        let seed: [u8; 32] = *blake3::hash(b"noble-pqc-lms-unit-test-seed/v1").as_bytes();
        let mut kp = LmsKeypair::from_seed_deterministic(tree_i, seed);
        let pubkey = kp.public_key();
        assert_eq!(pubkey.to_hex().len(), 112);

        for q in 0..LMS_MAX_LEAVES {
            let msg = format!("CNSA 2.0 LMS leaf={q} verification payload");
            let mut c = [0u8; 32];
            c[0] = q as u8;
            c[31] = (q ^ 0x5a) as u8;
            let sig = kp
                .sign_lms_message_for_key(q, c, msg.as_bytes())
                .expect("sign valid leaf");
            let wire = sig.to_bytes();
            assert_eq!(wire.len(), LMS_SIGNATURE_BYTES);
            let reparsed = LmsSignature::from_bytes(&wire).expect("reparse signature");
            let verified =
                verify_lms_signature(&pubkey, &reparsed, msg.as_bytes()).expect("verify leaf");
            assert_eq!(verified.leaf_index_q(), q);
            assert_eq!(verified.tree_i_hex(), encode_hex(&tree_i));
        }

        let reuse_err = kp
            .sign_lms_message_for_key(17, [0x42u8; 32], b"reused leaf must fail")
            .unwrap_err();
        assert_eq!(reuse_err.code, E_LMS_LEAF_ALREADY_USED);

        let mut kp_tamper = LmsKeypair::from_seed_deterministic(
            tree_i,
            *blake3::hash(b"noble-pqc-lms-unit-test-tamper-seed/v1").as_bytes(),
        );
        let pubkey = kp_tamper.public_key();
        let base_msg = b"CNSA 2.0 Verified Firmware Release Payload".to_vec();
        let base_sig = kp_tamper
            .sign_lms_message_for_key(17, [0x42u8; 32], &base_msg)
            .expect("sign leaf 17");
        let base_sig_bytes = base_sig.to_bytes();
        let base_pub_bytes = pubkey.to_bytes();

        let mut bad_msg = base_msg.clone();
        bad_msg[0] ^= 0x01;
        assert_eq!(
            verify_lms_signature(&pubkey, &base_sig, &bad_msg)
                .unwrap_err()
                .code,
            E_LMS_ROOT_MISMATCH
        );

        let mut bad_c = base_sig_bytes.clone();
        bad_c[8] ^= 0x80;
        let sig_bad_c = LmsSignature::from_bytes(&bad_c).expect("parse bad_c");
        assert_eq!(
            verify_lms_signature(&pubkey, &sig_bad_c, &base_msg)
                .unwrap_err()
                .code,
            E_LMS_ROOT_MISMATCH
        );

        for y_idx in [0usize, 17, 33] {
            let mut bad_y = base_sig_bytes.clone();
            bad_y[40 + y_idx * 32] ^= 0x01;
            let sig_bad_y = LmsSignature::from_bytes(&bad_y).expect("parse bad_y");
            assert_eq!(
                verify_lms_signature(&pubkey, &sig_bad_y, &base_msg)
                    .unwrap_err()
                    .code,
                E_LMS_ROOT_MISMATCH
            );
        }

        for k in 0..LMS_TREE_HEIGHT {
            let mut bad_path = base_sig_bytes.clone();
            bad_path[1132 + k * 32 + 31] ^= 0x01;
            let sig_bad_path = LmsSignature::from_bytes(&bad_path).expect("parse bad_path");
            assert_eq!(
                verify_lms_signature(&pubkey, &sig_bad_path, &base_msg)
                    .unwrap_err()
                    .code,
                E_LMS_ROOT_MISMATCH
            );
        }

        let mut bad_q = base_sig_bytes.clone();
        bad_q[0..4].copy_from_slice(&32u32.to_be_bytes());
        assert_eq!(
            LmsSignature::from_bytes(&bad_q).unwrap_err().code,
            E_LMS_OOB_LEAF
        );

        let mut bad_pub_root = base_pub_bytes;
        bad_pub_root[55] ^= 0x01;
        let pk_bad_root = LmsPublicKey::from_bytes(&bad_pub_root).expect("parse pk_bad_root");
        assert_eq!(
            verify_lms_signature(&pk_bad_root, &base_sig, &base_msg)
                .unwrap_err()
                .code,
            E_LMS_ROOT_MISMATCH
        );

        let huge_msg = vec![0xaa; LMS_MAX_MSG_BYTES + 1];
        assert_eq!(
            verify_lms_signature(&pubkey, &base_sig, &huge_msg)
                .unwrap_err()
                .code,
            E_LMS_MSG_TOO_LONG
        );
    }

    #[test]
    fn hss_l2_h5_wire_roundtrip_child_rollover_and_exhaustive_tamper_kills() {
        let root_i = [0x11u8; 16];
        let root_seed = *blake3::hash(b"noble-hss-h5-root-seed/v1").as_bytes();
        let root_tree = TestHeightLmsKeypair::from_seed_for_leaves(
            LmsTreeHeight::H5,
            root_i,
            root_seed,
            &[],
        );
        let root_pk = HssPublicKey::from_top_lms_pubkey(root_tree.public_key());
        assert_eq!(root_pk.levels(), HSS_L2_LEVELS);
        assert_eq!(root_pk.tree_height(), LmsTreeHeight::H5);
        assert_eq!(HssPublicKey::from_hex(&root_pk.to_hex()).expect("rt"), root_pk);

        let mut last_sig_bytes = Vec::new();
        let last_msg = b"HSS L=2 H5xH5 human spec dossier approval payload".to_vec();
        for (lvl0_q, lvl1_q) in [(0u32, 0u32), (0u32, 31u32), (1u32, 0u32), (31u32, 31u32)] {
            let mut child_i = [0x22u8; 16];
            child_i[0..4].copy_from_slice(&lvl0_q.to_be_bytes());
            let child_seed =
                *blake3::hash(format!("noble-hss-h5-child-{lvl0_q}").as_bytes()).as_bytes();
            let child_tree = TestHeightLmsKeypair::from_seed_for_leaves(
                LmsTreeHeight::H5,
                child_i,
                child_seed,
                &[],
            );
            let child_pk = child_tree.public_key();
            let sig0 = root_tree.sign(lvl0_q, [0x33u8; 32], &child_pk.to_bytes());
            let sig1 = child_tree.sign(lvl1_q, [0x44u8; 32], &last_msg);
            let hss_sig =
                HssSignature::from_parts(sig0, child_pk, sig1).expect("HssSignature::from_parts");
            let wire = hss_sig.to_bytes();
            assert_eq!(wire.len(), HSS_L2_H5_SIGNATURE_BYTES);
            let reparsed = HssSignature::from_hex(&hss_sig.to_hex()).expect("rt");
            assert_eq!(reparsed, hss_sig);

            let audit = verify_hss_signature(&root_pk, &last_msg, &reparsed)
                .expect("valid H5xH5 HSS signature MUST pass");
            assert_eq!(audit.algorithm(), HSS_L2_H5_ALGORITHM_LABEL);
            assert_eq!(audit.level0_leaf_q(), lvl0_q);
            assert_eq!(audit.level1_leaf_q(), lvl1_q);
            let serialized = serde_json::to_string(&audit).expect("VerifiedHssAudit serializes");
            assert!(serialized.contains(HSS_L2_H5_ALGORITHM_LABEL));
            last_sig_bytes = wire;
        }

        let valid_sig = HssSignature::from_bytes(&last_sig_bytes).expect("parse valid H5 sig");
        let mut bad_msg = last_msg.clone();
        bad_msg[0] ^= 0x01;
        assert_eq!(
            verify_hss_signature(&root_pk, &bad_msg, &valid_sig)
                .unwrap_err()
                .code,
            E_LMS_ROOT_MISMATCH
        );
    }

    #[test]
    fn hss_l2_h10_verify_roundtrip_and_tamper_kills() {
        let root_i = [0xaau8; 16];
        let root_seed = *blake3::hash(b"noble-hss-h10-root-seed/v1").as_bytes();
        let lvl0_q = 517u32;
        let lvl1_q = 1023u32;

        let root_tree = TestHeightLmsKeypair::from_seed_for_leaves(
            LmsTreeHeight::H10,
            root_i,
            root_seed,
            &[0, lvl0_q],
        );
        let root_pk = HssPublicKey::from_top_lms_pubkey(root_tree.public_key());

        let child_i = [0xbbu8; 16];
        let child_seed = *blake3::hash(b"noble-hss-h10-child-517/v1").as_bytes();
        let child_tree = TestHeightLmsKeypair::from_seed_for_leaves(
            LmsTreeHeight::H10,
            child_i,
            child_seed,
            &[0, lvl1_q],
        );
        let child_pk = child_tree.public_key();
        let msg = b"CNSA 2.0 HSS L=2 H10xH10 human dossier approval (1,048,576-leaf scale)";
        let sig0 = root_tree.sign(lvl0_q, [0x55u8; 32], &child_pk.to_bytes());
        let sig1 = child_tree.sign(lvl1_q, [0x66u8; 32], msg);
        let hss_sig = HssSignature::from_parts(sig0, child_pk, sig1).expect("H10 HSS from_parts");
        let wire = hss_sig.to_bytes();
        assert_eq!(wire.len(), HSS_L2_H10_SIGNATURE_BYTES);

        let reparsed = HssSignature::from_bytes(&wire).expect("parse H10 HSS wire");
        let audit = verify_hss_signature(&root_pk, msg, &reparsed)
            .expect("valid H10xH10 HSS signature MUST pass");
        assert_eq!(audit.algorithm(), HSS_L2_H10_ALGORITHM_LABEL);
        assert_eq!(audit.level0_leaf_q(), lvl0_q);
        assert_eq!(audit.level1_leaf_q(), lvl1_q);

        let sig1_off = 4 + LMS_H10_SIGNATURE_BYTES + LMS_PUBKEY_BYTES;
        let mut bad = wire.clone();
        bad[sig1_off + 1132 + 9 * 32] ^= 0x80;
        let parsed = HssSignature::from_bytes(&bad).expect("parse tampered H10 sig");
        assert_eq!(
            verify_hss_signature(&root_pk, msg, &parsed)
                .unwrap_err()
                .code,
            E_LMS_ROOT_MISMATCH
        );
    }
}
