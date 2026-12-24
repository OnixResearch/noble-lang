#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` NIST FIPS 202 and SP 800-208 / RFC 8554 1-level LMS & 2-level HSS
//! verification wrapper delegating cryptographic primitives directly to Verus-verified
//! `noble_pcc_elf_core::pqc_lms_core`.

use alloc::{format, string::{String, ToString}, vec::Vec};

use noble_pcc_elf_core::pqc_lms_core::{self, CoreLmsTreeHeight, PqcLmsCoreError};
use noble_pcc_elf_core::tcb_parsers::strict_json_core::decode_hex_nibble;

use crate::recipe::{define_coded_error, impl_getters};

pub use noble_pcc_elf_core::pqc_lms_core::{
    keccak_f1600, sha3_384, sha3_512, shake256, shake256_32, HSS_L2_H10_SIGNATURE_BYTES,
    HSS_L2_H5_SIGNATURE_BYTES, HSS_L2_LEVELS, HSS_L2_NSP, HSS_PUBKEY_BYTES, LMOTS_N, LMOTS_P,
    LMS_H10_MAX_LEAVES, LMS_H10_SIGNATURE_BYTES, LMS_H10_TREE_HEIGHT, LMS_MAX_LEAVES,
    LMS_MAX_MSG_BYTES, LMS_SHAKE_M32_H10, LMS_SIG_PREFIX_BYTES, LMS_TREE_HEIGHT,
};

// Pinned by docs/tcb.lock (checked textually by noble-ci-gates check-tcb-rule-ledger).
pub const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;
pub const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;
pub const LMS_PUBKEY_BYTES: usize = 56;
pub const LMS_SIGNATURE_BYTES: usize = 1292;

const _: () = assert!(
    LMS_SHAKE_M32_H5 == pqc_lms_core::LMS_SHAKE_M32_H5
        && LMOTS_SHAKE_N32_W8 == pqc_lms_core::LMOTS_SHAKE_N32_W8
        && LMS_PUBKEY_BYTES == pqc_lms_core::LMS_PUBKEY_BYTES
        && LMS_SIGNATURE_BYTES == pqc_lms_core::LMS_SIGNATURE_BYTES
);

pub const LMS_DOSSIER_APPROVAL_SIGNATURE_KIND: &str = "lms_shake_m32_h5_cnsa2";
pub const HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5: &str = "hss_l2_lms_shake_m32_h5_cnsa2";
pub const HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10: &str = "hss_l2_lms_shake_m32_h10_cnsa2";
pub const LMS_APPROVAL_SIGNING_DOMAIN: &str = "noble-lms-approval/v1";
pub const LMS_RECEIPT_SIGNING_DOMAIN: &str = "noble-lms-receipt/v1";
pub const LMS_SPEC_MANIFEST_DOMAIN: &str = "noble-lms-spec-manifest/v1";
pub const LMS_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";
pub const LMS_H10_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8";
pub const HSS_L2_H5_ALGORITHM_LABEL: &str = "HSS_L2(LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8)";
pub const HSS_L2_H10_ALGORITHM_LABEL: &str = "HSS_L2(LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8)";

pub const E_LMS_BAD_HEX: &str = "E_LMS_BAD_HEX";
pub const E_LMS_BAD_PUBKEY_LEN: &str = "E_LMS_BAD_PUBKEY_LEN";
pub const E_LMS_BAD_PUBKEY_TYPE: &str = "E_LMS_BAD_PUBKEY_TYPE";
pub const E_LMS_BAD_SIG_LEN: &str = "E_LMS_BAD_SIG_LEN";
pub const E_LMS_BAD_SIG_TYPE: &str = "E_LMS_BAD_SIG_TYPE";
pub const E_LMS_OOB_LEAF: &str = "E_LMS_OOB_LEAF";
pub const E_LMS_MSG_TOO_LONG: &str = "E_LMS_MSG_TOO_LONG";
pub const E_LMS_ROOT_MISMATCH: &str = "E_LMS_ROOT_MISMATCH";
pub const E_HSS_BAD_LEVELS: &str = "E_HSS_BAD_LEVELS";
pub const E_HSS_BAD_NSP: &str = "E_HSS_BAD_NSP";
pub const E_HSS_BAD_PUBKEY_LEN: &str = "E_HSS_BAD_PUBKEY_LEN";
pub const E_HSS_BAD_SIG_LEN: &str = "E_HSS_BAD_SIG_LEN";
pub const E_HSS_HEIGHT_MISMATCH: &str = "E_HSS_HEIGHT_MISMATCH";

pub type PqcLmsError = LmsError;
define_coded_error!(LmsError, core_error);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(usize)]
pub enum LmsTreeHeight {
    H5 = 5,
    H10 = 10,
}

impl LmsTreeHeight {
    pub const fn height(self) -> usize {
        match self { Self::H5 => LMS_TREE_HEIGHT, Self::H10 => LMS_H10_TREE_HEIGHT }
    }
    pub const fn max_leaves(self) -> u32 {
        match self { Self::H5 => LMS_MAX_LEAVES, Self::H10 => LMS_H10_MAX_LEAVES }
    }
    pub const fn lms_typecode(self) -> u32 {
        match self { Self::H5 => LMS_SHAKE_M32_H5, Self::H10 => LMS_SHAKE_M32_H10 }
    }
    pub const fn signature_bytes(self) -> usize {
        match self { Self::H5 => LMS_SIGNATURE_BYTES, Self::H10 => LMS_H10_SIGNATURE_BYTES }
    }
    pub const fn hss_l2_signature_bytes(self) -> usize {
        match self { Self::H5 => HSS_L2_H5_SIGNATURE_BYTES, Self::H10 => HSS_L2_H10_SIGNATURE_BYTES }
    }
    pub const fn algorithm_label(self) -> &'static str {
        match self { Self::H5 => LMS_ALGORITHM_LABEL, Self::H10 => LMS_H10_ALGORITHM_LABEL }
    }
    pub const fn hss_l2_algorithm_label(self) -> &'static str {
        match self { Self::H5 => HSS_L2_H5_ALGORITHM_LABEL, Self::H10 => HSS_L2_H10_ALGORITHM_LABEL }
    }
    pub const fn hss_approval_signature_kind(self) -> &'static str {
        match self {
            Self::H5 => HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5,
            Self::H10 => HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10,
        }
    }
    pub const fn from_lms_typecode(lms_type: u32) -> Option<Self> {
        match lms_type { LMS_SHAKE_M32_H5 => Some(Self::H5), LMS_SHAKE_M32_H10 => Some(Self::H10), _ => None }
    }
    const fn from_core(h: CoreLmsTreeHeight) -> Self {
        match h { CoreLmsTreeHeight::H5 => Self::H5, CoreLmsTreeHeight::H10 => Self::H10 }
    }
}

fn map_pqc_core_err(err: PqcLmsCoreError, ctx: &str) -> LmsError {
    let code = match err {
        PqcLmsCoreError::BadPubkeyLen => E_LMS_BAD_PUBKEY_LEN,
        PqcLmsCoreError::BadPubkeyType => E_LMS_BAD_PUBKEY_TYPE,
        PqcLmsCoreError::BadSigLen => E_LMS_BAD_SIG_LEN,
        PqcLmsCoreError::BadSigType => E_LMS_BAD_SIG_TYPE,
        PqcLmsCoreError::OobLeaf => E_LMS_OOB_LEAF,
        PqcLmsCoreError::MsgTooLong => E_LMS_MSG_TOO_LONG,
        PqcLmsCoreError::RootMismatch => E_LMS_ROOT_MISMATCH,
        PqcLmsCoreError::BadHssLevels => E_HSS_BAD_LEVELS,
        PqcLmsCoreError::BadHssNsp => E_HSS_BAD_NSP,
        PqcLmsCoreError::BadHssPubkeyLen => E_HSS_BAD_PUBKEY_LEN,
        PqcLmsCoreError::BadHssSigLen => E_HSS_BAD_SIG_LEN,
        PqcLmsCoreError::HssHeightMismatch => E_HSS_HEIGHT_MISMATCH,
    };
    LmsError::new(code, format!("{ctx}: {err:?}"))
}

pub fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        out.push(char::from(HEX[usize::from(b >> 4)]));
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
    }
    out
}

pub fn decode_hex(hex: &str) -> Result<Vec<u8>, LmsError> {
    let bytes = hex.as_bytes();
    if !bytes.len().is_multiple_of(2) {
        return Err(LmsError::new(E_LMS_BAD_HEX, format!("odd-length hex string ({} chars)", bytes.len())));
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = decode_hex_nibble(pair[0]).map_err(|_| LmsError::new(E_LMS_BAD_HEX, format!("invalid hex byte 0x{:02x}", pair[0])))?;
        let lo = decode_hex_nibble(pair[1]).map_err(|_| LmsError::new(E_LMS_BAD_HEX, format!("invalid hex byte 0x{:02x}", pair[1])))?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

pub fn ct_root_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    core::hint::black_box(pqc_lms_core::ct_eq_32(core::hint::black_box(a), core::hint::black_box(b)))
}

/// Rejects the forbidden dev/CI LMS pubkey via Verus-verified constant-time digest firewall.
pub fn is_dev_ci_lms_pubkey_bytes(pubkey_bytes_56: &[u8]) -> bool {
    let digest = *blake3::hash(pubkey_bytes_56).as_bytes();
    core::hint::black_box(pqc_lms_core::is_dev_ci_digest_ct(core::hint::black_box(&digest)))
}

/// Rejects the forbidden dev/CI 2-level HSS pubkey via Verus-verified HSS parser + firewall.
pub fn is_dev_ci_hss_pubkey_bytes(pubkey_bytes_60: &[u8]) -> bool {
    pqc_lms_core::parse_hss_l2_pubkey_wire(pubkey_bytes_60).is_ok()
        && is_dev_ci_lms_pubkey_bytes(&pubkey_bytes_60[4..HSS_PUBKEY_BYTES])
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsPublicKey {
    tree_height: LmsTreeHeight,
    lmots_type: u32,
    tree_i: [u8; 16],
    root: [u8; 32],
}

impl_getters!(LmsPublicKey {
    copy tree_height: LmsTreeHeight,
    copy lmots_type: u32,
    cref tree_i: [u8; 16],
    cref root: [u8; 32],
});

impl LmsPublicKey {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LmsError> {
        let pk = pqc_lms_core::parse_lms_pubkey_wire(bytes)
            .map_err(|e| map_pqc_core_err(e, "invalid LMS public key"))?;
        Ok(Self {
            tree_height: LmsTreeHeight::from_core(pk.height),
            lmots_type: pk.lmots_type,
            tree_i: pk.tree_i,
            root: pk.root,
        })
    }
    pub fn from_hex(hex: &str) -> Result<Self, LmsError> { Self::from_bytes(&decode_hex(hex.trim())?) }
    pub const fn lms_type(&self) -> u32 { self.tree_height.lms_typecode() }
    pub fn to_bytes(&self) -> [u8; LMS_PUBKEY_BYTES] {
        let mut out = [0u8; LMS_PUBKEY_BYTES];
        out[0..4].copy_from_slice(&self.lms_type().to_be_bytes());
        out[4..8].copy_from_slice(&self.lmots_type.to_be_bytes());
        out[8..24].copy_from_slice(&self.tree_i);
        out[24..56].copy_from_slice(&self.root);
        out
    }
    pub fn to_hex(&self) -> String { encode_hex(&self.to_bytes()) }
    pub fn pubkey_blake3(&self) -> [u8; 32] { *blake3::hash(&self.to_bytes()).as_bytes() }
}

fn copy_blocks_32<const N: usize>(bytes: &[u8], base: usize) -> [[u8; 32]; N] {
    let mut out = [[0u8; 32]; N];
    for (i, slot) in out.iter_mut().enumerate() {
        let start = base.saturating_add(i.saturating_mul(32));
        slot.copy_from_slice(&bytes[start..start.saturating_add(32)]);
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum LmsAuthPath {
    H5([[u8; 32]; LMS_TREE_HEIGHT]),
    H10([[u8; 32]; LMS_H10_TREE_HEIGHT]),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsSignature {
    q: u32,
    lmots_type: u32,
    c: [u8; 32],
    y: [[u8; 32]; LMOTS_P],
    path: LmsAuthPath,
}

impl_getters!(LmsSignature {
    copy q: u32,
    copy lmots_type: u32,
    cref c: [u8; 32],
    cref y: [[u8; 32]; LMOTS_P],
});

impl LmsSignature {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LmsError> {
        let hdr = pqc_lms_core::validate_lms_signature_wire(bytes)
            .map_err(|e| map_pqc_core_err(e, "invalid LMS signature"))?;
        let mut c = [0u8; 32];
        c.copy_from_slice(&bytes[8..40]);
        let path = match LmsTreeHeight::from_core(hdr.height) {
            LmsTreeHeight::H5 => LmsAuthPath::H5(copy_blocks_32(bytes, LMS_SIG_PREFIX_BYTES)),
            LmsTreeHeight::H10 => LmsAuthPath::H10(copy_blocks_32(bytes, LMS_SIG_PREFIX_BYTES)),
        };
        Ok(Self { q: hdr.q, lmots_type: hdr.lmots_type, c, y: copy_blocks_32(bytes, 40), path })
    }
    pub fn from_hex(hex: &str) -> Result<Self, LmsError> { Self::from_bytes(&decode_hex(hex.trim())?) }
    pub const fn tree_height(&self) -> LmsTreeHeight {
        match self.path { LmsAuthPath::H5(_) => LmsTreeHeight::H5, LmsAuthPath::H10(_) => LmsTreeHeight::H10 }
    }
    pub const fn lms_type(&self) -> u32 { self.tree_height().lms_typecode() }
    pub fn path(&self) -> &[[u8; 32]] {
        match &self.path { LmsAuthPath::H5(p) => p, LmsAuthPath::H10(p) => p }
    }
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.tree_height().signature_bytes());
        out.extend_from_slice(&self.q.to_be_bytes());
        out.extend_from_slice(&self.lmots_type.to_be_bytes());
        out.extend_from_slice(&self.c);
        for yi in &self.y { out.extend_from_slice(yi); }
        out.extend_from_slice(&self.lms_type().to_be_bytes());
        for pk in self.path() { out.extend_from_slice(pk); }
        out
    }
    pub fn to_hex(&self) -> String { encode_hex(&self.to_bytes()) }
}

#[derive(Clone, Debug, PartialEq, Eq)]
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

impl_getters!(VerifiedLmsSignature {
    ref algorithm: str,
    copy lms_type: u32,
    copy lmots_type: u32,
    copy leaf_index_q: u32,
    ref tree_i_hex: str,
    ref root_hex: str,
    ref pubkey_blake3: str,
    ref message_blake3: str,
    ref signature_blake3: str,
});

fn mint_verified_lms(
    pk: &LmsPublicKey,
    leaf_index_q: u32,
    message_blake3: String,
    sig_wire: &[u8],
) -> VerifiedLmsSignature {
    let h = pk.tree_height();
    VerifiedLmsSignature {
        algorithm: h.algorithm_label().to_string(),
        lms_type: h.lms_typecode(),
        lmots_type: pk.lmots_type(),
        leaf_index_q,
        tree_i_hex: encode_hex(pk.tree_i()),
        root_hex: encode_hex(pk.root()),
        pubkey_blake3: encode_hex(&pk.pubkey_blake3()),
        message_blake3,
        signature_blake3: encode_hex(blake3::hash(sig_wire).as_bytes()),
    }
}

pub fn verify_lms_signature(
    pubkey: &LmsPublicKey,
    sig: &LmsSignature,
    msg: &[u8],
) -> Result<VerifiedLmsSignature, LmsError> {
    let pk_wire = pubkey.to_bytes();
    let sig_wire = sig.to_bytes();
    let hdr = pqc_lms_core::verify_lms_signature_wire(&pk_wire, &sig_wire, msg)
        .map_err(|e| map_pqc_core_err(e, "LMS signature verification failed"))?;
    Ok(mint_verified_lms(pubkey, hdr.q, encode_hex(blake3::hash(msg).as_bytes()), &sig_wire))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HssPublicKey {
    levels: u32,
    top_pk: LmsPublicKey,
}

impl_getters!(HssPublicKey { copy levels: u32, cref top_pk: LmsPublicKey });

impl HssPublicKey {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PqcLmsError> {
        let pk = pqc_lms_core::parse_hss_l2_pubkey_wire(bytes)
            .map_err(|e| map_pqc_core_err(e, "invalid HSS public key"))?;
        Ok(Self {
            levels: HSS_L2_LEVELS,
            top_pk: LmsPublicKey {
                tree_height: LmsTreeHeight::from_core(pk.height),
                lmots_type: pk.lmots_type,
                tree_i: pk.tree_i,
                root: pk.root,
            },
        })
    }
    pub fn from_hex(hex: &str) -> Result<Self, PqcLmsError> { Self::from_bytes(&decode_hex(hex.trim())?) }
    pub const fn from_top_lms_pubkey(top_pk: LmsPublicKey) -> Self { Self { levels: HSS_L2_LEVELS, top_pk } }
    pub const fn tree_height(&self) -> LmsTreeHeight { self.top_pk.tree_height() }
    pub fn to_bytes(&self) -> [u8; HSS_PUBKEY_BYTES] {
        let mut out = [0u8; HSS_PUBKEY_BYTES];
        out[0..4].copy_from_slice(&self.levels.to_be_bytes());
        out[4..HSS_PUBKEY_BYTES].copy_from_slice(&self.top_pk.to_bytes());
        out
    }
    pub fn to_hex(&self) -> String { encode_hex(&self.to_bytes()) }
    pub fn pubkey_blake3(&self) -> [u8; 32] { *blake3::hash(&self.to_bytes()).as_bytes() }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HssSignature {
    nsp: u32,
    signed_pub_key_sig: LmsSignature,
    child_pk: LmsPublicKey,
    msg_sig: LmsSignature,
}

impl_getters!(HssSignature {
    copy nsp: u32,
    cref signed_pub_key_sig: LmsSignature,
    cref child_pk: LmsPublicKey,
    cref msg_sig: LmsSignature,
});

impl HssSignature {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PqcLmsError> {
        let lay = pqc_lms_core::validate_hss_l2_signature_wire(bytes)
            .map_err(|e| map_pqc_core_err(e, "invalid HSS signature"))?;
        Self::from_parts(
            LmsSignature::from_bytes(&bytes[4..lay.sig0_end])?,
            LmsPublicKey::from_bytes(&bytes[lay.sig0_end..lay.child_pk_end])?,
            LmsSignature::from_bytes(&bytes[lay.child_pk_end..])?,
        )
    }
    pub fn from_hex(hex: &str) -> Result<Self, PqcLmsError> { Self::from_bytes(&decode_hex(hex.trim())?) }
    pub fn from_parts(
        signed_pub_key_sig: LmsSignature,
        child_pk: LmsPublicKey,
        msg_sig: LmsSignature,
    ) -> Result<Self, PqcLmsError> {
        let h = signed_pub_key_sig.tree_height();
        if child_pk.tree_height() != h || msg_sig.tree_height() != h {
            return Err(LmsError::new(
                E_HSS_HEIGHT_MISMATCH,
                format!("HSS height mismatch: sig_0={h:?}, child_pk={:?}, msg_sig={:?}", child_pk.tree_height(), msg_sig.tree_height()),
            ));
        }
        Ok(Self { nsp: HSS_L2_NSP, signed_pub_key_sig, child_pk, msg_sig })
    }
    pub const fn tree_height(&self) -> LmsTreeHeight { self.signed_pub_key_sig.tree_height() }
    pub fn to_bytes(&self) -> Vec<u8> {
        let (sig0, pk1, sig1) = (self.signed_pub_key_sig.to_bytes(), self.child_pk.to_bytes(), self.msg_sig.to_bytes());
        let mut out = Vec::with_capacity(4usize.saturating_add(sig0.len()).saturating_add(pk1.len()).saturating_add(sig1.len()));
        out.extend_from_slice(&self.nsp.to_be_bytes());
        out.extend_from_slice(&sig0);
        out.extend_from_slice(&pk1);
        out.extend_from_slice(&sig1);
        out
    }
    pub fn to_hex(&self) -> String { encode_hex(&self.to_bytes()) }
}

#[derive(Clone, Debug, PartialEq, Eq)]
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

impl_getters!(VerifiedHssAudit {
    ref algorithm: str,
    copy levels: u32,
    copy tree_height: LmsTreeHeight,
    copy level0_leaf_q: u32,
    copy level1_leaf_q: u32,
    ref root_pubkey_blake3: str,
    ref child_pubkey_blake3: str,
    ref message_blake3: str,
    ref signature_blake3: str,
    cref level0_verification: VerifiedLmsSignature,
    cref level1_verification: VerifiedLmsSignature,
});

pub fn verify_hss_signature(
    root_pk: &HssPublicKey,
    msg: &[u8],
    sig: &HssSignature,
) -> Result<VerifiedHssAudit, PqcLmsError> {
    let HssPublicKey { levels, ref top_pk } = *root_pk;
    let HssSignature { nsp: _, ref signed_pub_key_sig, ref child_pk, ref msg_sig } = *sig;
    let (root_wire, hss_sig_wire) = (root_pk.to_bytes(), sig.to_bytes());
    let verified = pqc_lms_core::verify_hss_l2_signature_wire(&root_wire, &hss_sig_wire, msg)
        .map_err(|e| map_pqc_core_err(e, "HSS signature verification failed"))?;
    let height = LmsTreeHeight::from_core(verified.height);
    let message_blake3 = encode_hex(blake3::hash(msg).as_bytes());
    let level0_verification = mint_verified_lms(
        top_pk,
        verified.level0_q,
        encode_hex(blake3::hash(&child_pk.to_bytes()).as_bytes()),
        &signed_pub_key_sig.to_bytes(),
    );
    let level1_verification = mint_verified_lms(
        child_pk,
        verified.level1_q,
        message_blake3.clone(),
        &msg_sig.to_bytes(),
    );
    Ok(VerifiedHssAudit {
        algorithm: height.hss_l2_algorithm_label().to_string(),
        levels,
        tree_height: height,
        level0_leaf_q: verified.level0_q,
        level1_leaf_q: verified.level1_q,
        root_pubkey_blake3: encode_hex(&root_pk.pubkey_blake3()),
        child_pubkey_blake3: encode_hex(&child_pk.pubkey_blake3()),
        message_blake3,
        signature_blake3: encode_hex(blake3::hash(&hss_sig_wire).as_bytes()),
        level0_verification,
        level1_verification,
    })
}

fn concat_domain_digests(domain: &str, digests: &[&[u8; 32]]) -> Vec<u8> {
    let mut out = Vec::with_capacity(domain.len().saturating_add(1).saturating_add(digests.len().saturating_mul(32)));
    out.extend_from_slice(domain.as_bytes());
    out.push(0u8);
    for d in digests { out.extend_from_slice(*d); }
    out
}

pub fn canonical_approval_signing_message(
    dossier_blake3: &[u8; 32],
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    approved_by: &str,
    approved_at_utc: &str,
) -> Result<Vec<u8>, LmsError> {
    let mut out = concat_domain_digests(LMS_APPROVAL_SIGNING_DOMAIN, &[dossier_blake3, spec_id, contract_id, abi_id]);
    for (label, s) in [("approved_by", approved_by), ("approved_at_utc", approved_at_utc)] {
        let len = u32::try_from(s.len())
            .map_err(|_| LmsError::new(E_LMS_MSG_TOO_LONG, format!("{label} length {} exceeds u32::MAX", s.len())))?;
        out.extend_from_slice(&len.to_be_bytes());
        out.extend_from_slice(s.as_bytes());
    }
    Ok(out)
}

pub fn canonical_receipt_signing_message(
    receipt_blake3: &[u8; 32],
    artifact_blake3: &[u8; 32],
    claim_id: &[u8; 32],
) -> Vec<u8> {
    concat_domain_digests(LMS_RECEIPT_SIGNING_DOMAIN, &[receipt_blake3, artifact_blake3, claim_id])
}

pub fn canonical_spec_manifest_signing_message(
    manifest_blake3: &[u8; 32],
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
) -> Vec<u8> {
    concat_domain_digests(LMS_SPEC_MANIFEST_DOMAIN, &[manifest_blake3, spec_id, contract_id, abi_id])
}
