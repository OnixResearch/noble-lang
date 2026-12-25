#![forbid(unsafe_code)]
use crate::recipe::*;
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
pub use noble_pcc_elf_core::pqc_lms_core::{
    keccak_f1600, sha3_384, sha3_512, shake256, shake256_32, HSS_L2_H10_SIGNATURE_BYTES,
    HSS_L2_H5_SIGNATURE_BYTES, HSS_L2_LEVELS, HSS_L2_NSP, HSS_PUBKEY_BYTES, LMOTS_N, LMOTS_P,
    LMS_H10_MAX_LEAVES, LMS_H10_SIGNATURE_BYTES, LMS_H10_TREE_HEIGHT, LMS_MAX_LEAVES,
    LMS_MAX_MSG_BYTES, LMS_SHAKE_M32_H10, LMS_SIG_PREFIX_BYTES, LMS_TREE_HEIGHT,
};
use noble_pcc_elf_core::{
    pqc_lms_core::{self, CoreLmsTreeHeight, PqcLmsCoreError},
    tcb_parsers::strict_json_core::decode_hex_nibble,
};
pub const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;
pub const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;
pub const LMS_PUBKEY_BYTES: usize = 56;
pub const LMS_SIGNATURE_BYTES: usize = 1292;
pub const LMS_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";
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
pub const LMS_H10_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8";
pub const HSS_L2_H5_ALGORITHM_LABEL: &str = "HSS_L2(LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8)";
pub const HSS_L2_H10_ALGORITHM_LABEL: &str = "HSS_L2(LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8)";
pub_err_codes!(
    E_LMS_BAD_HEX,
    E_LMS_BAD_PUBKEY_LEN,
    E_LMS_BAD_PUBKEY_TYPE,
    E_LMS_BAD_SIG_LEN,
    E_LMS_BAD_SIG_TYPE,
    E_LMS_OOB_LEAF,
    E_LMS_MSG_TOO_LONG,
    E_LMS_ROOT_MISMATCH,
    E_HSS_BAD_LEVELS,
    E_HSS_BAD_NSP,
    E_HSS_BAD_PUBKEY_LEN,
    E_HSS_BAD_SIG_LEN,
    E_HSS_HEIGHT_MISMATCH
);
pub type PqcLmsError = LmsError;
define_coded_error!(LmsError, core_error);
macro_rules! impl_hex_wire {
    ($ty:ident) => {
        impl $ty {
            pub fn from_hex(hex: &str) -> Result<Self, LmsError> {
                Self::from_bytes(&decode_hex(hex.trim())?)
            }
            pub fn to_hex(&self) -> String {
                encode_hex(&self.to_bytes())
            }
        }
    };
    ($ty:ident, pubkey) => {
        impl_hex_wire!($ty);
        impl $ty {
            pub fn pubkey_blake3(&self) -> [u8; 32] {
                blake3_bytes(&self.to_bytes())
            }
        }
    };
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(usize)]
pub enum LmsTreeHeight {
    H5 = 5,
    H10 = 10,
}
impl LmsTreeHeight {
    const fn meta(
        self,
    ) -> (
        usize,
        u32,
        u32,
        usize,
        usize,
        &'static str,
        &'static str,
        &'static str,
    ) {
        match self {
            Self::H5 => (
                LMS_TREE_HEIGHT,
                LMS_MAX_LEAVES,
                LMS_SHAKE_M32_H5,
                LMS_SIGNATURE_BYTES,
                HSS_L2_H5_SIGNATURE_BYTES,
                LMS_ALGORITHM_LABEL,
                HSS_L2_H5_ALGORITHM_LABEL,
                HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5,
            ),
            Self::H10 => (
                LMS_H10_TREE_HEIGHT,
                LMS_H10_MAX_LEAVES,
                LMS_SHAKE_M32_H10,
                LMS_H10_SIGNATURE_BYTES,
                HSS_L2_H10_SIGNATURE_BYTES,
                LMS_H10_ALGORITHM_LABEL,
                HSS_L2_H10_ALGORITHM_LABEL,
                HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10,
            ),
        }
    }
    pub const fn height(self) -> usize {
        self.meta().0
    }
    pub const fn max_leaves(self) -> u32 {
        self.meta().1
    }
    pub const fn lms_typecode(self) -> u32 {
        self.meta().2
    }
    pub const fn signature_bytes(self) -> usize {
        self.meta().3
    }
    pub const fn hss_l2_signature_bytes(self) -> usize {
        self.meta().4
    }
    pub const fn algorithm_label(self) -> &'static str {
        self.meta().5
    }
    pub const fn hss_l2_algorithm_label(self) -> &'static str {
        self.meta().6
    }
    pub const fn hss_approval_signature_kind(self) -> &'static str {
        self.meta().7
    }
    pub const fn from_lms_typecode(t: u32) -> Option<Self> {
        match t {
            LMS_SHAKE_M32_H5 => Some(Self::H5),
            LMS_SHAKE_M32_H10 => Some(Self::H10),
            _ => None,
        }
    }
    const fn from_core(h: CoreLmsTreeHeight) -> Self {
        match h {
            CoreLmsTreeHeight::H5 => Self::H5,
            CoreLmsTreeHeight::H10 => Self::H10,
        }
    }
}
fn map_pqc_core_err(err: PqcLmsCoreError, ctx: &str) -> LmsError {
    use PqcLmsCoreError as E;
    LmsError::new(
        match err {
            E::BadPubkeyLen => E_LMS_BAD_PUBKEY_LEN,
            E::BadPubkeyType => E_LMS_BAD_PUBKEY_TYPE,
            E::BadSigLen => E_LMS_BAD_SIG_LEN,
            E::BadSigType => E_LMS_BAD_SIG_TYPE,
            E::OobLeaf => E_LMS_OOB_LEAF,
            E::MsgTooLong => E_LMS_MSG_TOO_LONG,
            E::RootMismatch => E_LMS_ROOT_MISMATCH,
            E::BadHssLevels => E_HSS_BAD_LEVELS,
            E::BadHssNsp => E_HSS_BAD_NSP,
            E::BadHssPubkeyLen => E_HSS_BAD_PUBKEY_LEN,
            E::BadHssSigLen => E_HSS_BAD_SIG_LEN,
            E::HssHeightMismatch => E_HSS_HEIGHT_MISMATCH,
        },
        format!("{ctx}: {err:?}"),
    )
}
pub fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    bytes
        .iter()
        .flat_map(|&b| {
            [
                char::from(HEX[usize::from(b >> 4)]),
                char::from(HEX[usize::from(b & 0x0f)]),
            ]
        })
        .collect()
}
pub fn decode_hex(hex: &str) -> Result<Vec<u8>, LmsError> {
    let b = hex.as_bytes();
    ensure!(
        b.len().is_multiple_of(2),
        LmsError::new(E_LMS_BAD_HEX, format!("odd hex len ({})", b.len()))
    );
    let nib = |c: u8| {
        decode_hex_nibble(c).map_err(|_| LmsError::new(E_LMS_BAD_HEX, format!("bad hex 0x{c:02x}")))
    };
    b.chunks_exact(2)
        .map(|p| Ok((nib(p[0])? << 4) | nib(p[1])?))
        .collect()
}
pub fn ct_root_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    core::hint::black_box(pqc_lms_core::ct_eq_32(
        core::hint::black_box(a),
        core::hint::black_box(b),
    ))
}
pub fn is_dev_ci_lms_pubkey_bytes(pk56: &[u8]) -> bool {
    let d = blake3_bytes(pk56);
    core::hint::black_box(pqc_lms_core::is_dev_ci_digest_ct(core::hint::black_box(&d)))
}
pub fn is_dev_ci_hss_pubkey_bytes(pk60: &[u8]) -> bool {
    pqc_lms_core::parse_hss_l2_pubkey_wire(pk60).is_ok()
        && is_dev_ci_lms_pubkey_bytes(&pk60[4..HSS_PUBKEY_BYTES])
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
impl_hex_wire!(LmsPublicKey, pubkey);
impl LmsPublicKey {
    fn from_core(pk: pqc_lms_core::CoreLmsPubkey) -> Self {
        Self {
            tree_height: LmsTreeHeight::from_core(pk.height),
            lmots_type: pk.lmots_type,
            tree_i: pk.tree_i,
            root: pk.root,
        }
    }
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LmsError> {
        pqc_lms_core::parse_lms_pubkey_wire(bytes)
            .map(Self::from_core)
            .map_err(|e| map_pqc_core_err(e, "invalid LMS pubkey"))
    }
    pub const fn lms_type(&self) -> u32 {
        self.tree_height.lms_typecode()
    }
    pub fn to_bytes(&self) -> [u8; LMS_PUBKEY_BYTES] {
        let mut out = [0u8; LMS_PUBKEY_BYTES];
        out[0..4].copy_from_slice(&self.lms_type().to_be_bytes());
        out[4..8].copy_from_slice(&self.lmots_type.to_be_bytes());
        out[8..24].copy_from_slice(&self.tree_i);
        out[24..56].copy_from_slice(&self.root);
        out
    }
}
fn copy_blocks_32<const N: usize>(bytes: &[u8], base: usize) -> [[u8; 32]; N] {
    core::array::from_fn(|i| {
        let mut b = [0u8; 32];
        b.copy_from_slice(&bytes[base + i * 32..base + (i + 1) * 32]);
        b
    })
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
impl_hex_wire!(LmsSignature);
impl LmsSignature {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LmsError> {
        let hdr = pqc_lms_core::validate_lms_signature_wire(bytes)
            .map_err(|e| map_pqc_core_err(e, "invalid LMS sig"))?;
        let [c] = copy_blocks_32::<1>(bytes, 8);
        let path = match LmsTreeHeight::from_core(hdr.height) {
            LmsTreeHeight::H5 => LmsAuthPath::H5(copy_blocks_32(bytes, LMS_SIG_PREFIX_BYTES)),
            LmsTreeHeight::H10 => LmsAuthPath::H10(copy_blocks_32(bytes, LMS_SIG_PREFIX_BYTES)),
        };
        Ok(Self {
            q: hdr.q,
            lmots_type: hdr.lmots_type,
            c,
            y: copy_blocks_32(bytes, 40),
            path,
        })
    }
    pub const fn tree_height(&self) -> LmsTreeHeight {
        match self.path {
            LmsAuthPath::H5(_) => LmsTreeHeight::H5,
            LmsAuthPath::H10(_) => LmsTreeHeight::H10,
        }
    }
    pub const fn lms_type(&self) -> u32 {
        self.tree_height().lms_typecode()
    }
    pub fn path(&self) -> &[[u8; 32]] {
        match &self.path {
            LmsAuthPath::H5(p) => p,
            LmsAuthPath::H10(p) => p,
        }
    }
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.tree_height().signature_bytes());
        out.extend_from_slice(&self.q.to_be_bytes());
        out.extend_from_slice(&self.lmots_type.to_be_bytes());
        out.extend_from_slice(&self.c);
        for yi in &self.y {
            out.extend_from_slice(yi);
        }
        out.extend_from_slice(&self.lms_type().to_be_bytes());
        for pk in self.path() {
            out.extend_from_slice(pk);
        }
        out
    }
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
        signature_blake3: encode_hex(&blake3_bytes(sig_wire)),
    }
}
pub fn verify_lms_signature(
    pubkey: &LmsPublicKey,
    sig: &LmsSignature,
    msg: &[u8],
) -> Result<VerifiedLmsSignature, LmsError> {
    let (pk_wire, sig_wire) = (pubkey.to_bytes(), sig.to_bytes());
    let hdr = pqc_lms_core::verify_lms_signature_wire(&pk_wire, &sig_wire, msg)
        .map_err(|e| map_pqc_core_err(e, "LMS failed"))?;
    Ok(mint_verified_lms(
        pubkey,
        hdr.q,
        encode_hex(&blake3_bytes(msg)),
        &sig_wire,
    ))
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HssPublicKey {
    levels: u32,
    top_pk: LmsPublicKey,
}
impl_getters!(HssPublicKey { copy levels: u32, cref top_pk: LmsPublicKey });
impl_hex_wire!(HssPublicKey, pubkey);
impl HssPublicKey {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PqcLmsError> {
        Ok(Self {
            levels: HSS_L2_LEVELS,
            top_pk: LmsPublicKey::from_core(
                pqc_lms_core::parse_hss_l2_pubkey_wire(bytes)
                    .map_err(|e| map_pqc_core_err(e, "invalid HSS pubkey"))?,
            ),
        })
    }
    pub const fn from_top_lms_pubkey(top_pk: LmsPublicKey) -> Self {
        Self {
            levels: HSS_L2_LEVELS,
            top_pk,
        }
    }
    pub const fn tree_height(&self) -> LmsTreeHeight {
        self.top_pk.tree_height()
    }
    pub fn to_bytes(&self) -> [u8; HSS_PUBKEY_BYTES] {
        let mut out = [0u8; HSS_PUBKEY_BYTES];
        out[0..4].copy_from_slice(&self.levels.to_be_bytes());
        out[4..HSS_PUBKEY_BYTES].copy_from_slice(&self.top_pk.to_bytes());
        out
    }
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
impl_hex_wire!(HssSignature);
impl HssSignature {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PqcLmsError> {
        let lay = pqc_lms_core::validate_hss_l2_signature_wire(bytes)
            .map_err(|e| map_pqc_core_err(e, "invalid HSS sig"))?;
        Self::from_parts(
            LmsSignature::from_bytes(&bytes[4..lay.sig0_end])?,
            LmsPublicKey::from_bytes(&bytes[lay.sig0_end..lay.child_pk_end])?,
            LmsSignature::from_bytes(&bytes[lay.child_pk_end..])?,
        )
    }
    pub fn from_parts(
        signed_pub_key_sig: LmsSignature,
        child_pk: LmsPublicKey,
        msg_sig: LmsSignature,
    ) -> Result<Self, PqcLmsError> {
        let h = signed_pub_key_sig.tree_height();
        ensure!(
            child_pk.tree_height() == h && msg_sig.tree_height() == h,
            LmsError::new(E_HSS_HEIGHT_MISMATCH, "HSS height mismatch")
        );
        Ok(Self {
            nsp: HSS_L2_NSP,
            signed_pub_key_sig,
            child_pk,
            msg_sig,
        })
    }
    pub const fn tree_height(&self) -> LmsTreeHeight {
        self.signed_pub_key_sig.tree_height()
    }
    pub fn to_bytes(&self) -> Vec<u8> {
        let (s0, pk1, s1) = (
            self.signed_pub_key_sig.to_bytes(),
            self.child_pk.to_bytes(),
            self.msg_sig.to_bytes(),
        );
        let mut out = Vec::with_capacity(4 + s0.len() + pk1.len() + s1.len());
        for s in [&self.nsp.to_be_bytes()[..], &s0, &pk1, &s1] {
            out.extend_from_slice(s);
        }
        out
    }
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
    let (
        HssPublicKey { levels, top_pk },
        HssSignature {
            nsp: _,
            signed_pub_key_sig,
            child_pk,
            msg_sig,
        },
    ) = (root_pk, sig);
    let (root_wire, hss_sig_wire) = (root_pk.to_bytes(), sig.to_bytes());
    let v = pqc_lms_core::verify_hss_l2_signature_wire(&root_wire, &hss_sig_wire, msg)
        .map_err(|e| map_pqc_core_err(e, "HSS failed"))?;
    let (height, message_blake3) = (
        LmsTreeHeight::from_core(v.height),
        encode_hex(&blake3_bytes(msg)),
    );
    let (level0_verification, level1_verification) = (
        mint_verified_lms(
            top_pk,
            v.level0_q,
            encode_hex(&blake3_bytes(&child_pk.to_bytes())),
            &signed_pub_key_sig.to_bytes(),
        ),
        mint_verified_lms(
            child_pk,
            v.level1_q,
            message_blake3.clone(),
            &msg_sig.to_bytes(),
        ),
    );
    Ok(VerifiedHssAudit {
        algorithm: height.hss_l2_algorithm_label().to_string(),
        levels: *levels,
        tree_height: height,
        level0_leaf_q: v.level0_q,
        level1_leaf_q: v.level1_q,
        root_pubkey_blake3: encode_hex(&root_pk.pubkey_blake3()),
        child_pubkey_blake3: encode_hex(&child_pk.pubkey_blake3()),
        message_blake3,
        signature_blake3: encode_hex(&blake3_bytes(&hss_sig_wire)),
        level0_verification,
        level1_verification,
    })
}
fn concat_domain_digests(domain: &str, digests: &[&[u8; 32]]) -> Vec<u8> {
    let mut out = Vec::with_capacity(domain.len() + 1 + digests.len() * 32);
    out.extend_from_slice(domain.as_bytes());
    out.push(0);
    for d in digests {
        out.extend_from_slice(*d);
    }
    out
}
pub fn canonical_approval_signing_message(
    dossier_b3: &[u8; 32],
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    approved_by: &str,
    approved_at_utc: &str,
) -> Result<Vec<u8>, LmsError> {
    let mut out = concat_domain_digests(
        LMS_APPROVAL_SIGNING_DOMAIN,
        &[dossier_b3, spec_id, contract_id, abi_id],
    );
    for (lbl, s) in [
        ("approved_by", approved_by),
        ("approved_at_utc", approved_at_utc),
    ] {
        let len = u32::try_from(s.len())
            .map_err(|_| LmsError::new(E_LMS_MSG_TOO_LONG, format!("{lbl} > u32")))?;
        out.extend_from_slice(&len.to_be_bytes());
        out.extend_from_slice(s.as_bytes());
    }
    Ok(out)
}
pub fn canonical_receipt_signing_message(r: &[u8; 32], a: &[u8; 32], c: &[u8; 32]) -> Vec<u8> {
    concat_domain_digests(LMS_RECEIPT_SIGNING_DOMAIN, &[r, a, c])
}
pub fn canonical_spec_manifest_signing_message(
    m: &[u8; 32],
    s: &[u8; 32],
    c: &[u8; 32],
    a: &[u8; 32],
) -> Vec<u8> {
    concat_domain_digests(LMS_SPEC_MANIFEST_DOMAIN, &[m, s, c, a])
}
