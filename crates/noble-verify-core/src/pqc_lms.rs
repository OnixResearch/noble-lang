#![forbid(unsafe_code)]
use crate::recipe::*;
use alloc::{format, string::String, vec::Vec};
pub use noble_pcc_elf_core::pqc_lms_core::{
    keccak_f1600, sha3_384, sha3_512, shake256, shake256_32, HSS_L2_H10_SIGNATURE_BYTES,
    HSS_L2_H5_SIGNATURE_BYTES, HSS_L2_LEVELS, HSS_L2_NSP, HSS_PUBKEY_BYTES, LMOTS_N, LMOTS_P,
    LMS_H10_MAX_LEAVES, LMS_H10_SIGNATURE_BYTES, LMS_H10_TREE_HEIGHT, LMS_MAX_LEAVES,
    LMS_MAX_MSG_BYTES, LMS_SHAKE_M32_H10, LMS_SIG_PREFIX_BYTES, LMS_TREE_HEIGHT,
};
use noble_pcc_elf_core::{
    pqc_lms_core::{self as cl, CoreLmsTreeHeight, PqcLmsCoreError},
    tcb_parsers::strict_json_core::decode_hex_nibble,
};
pub const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;
pub const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;
pub const LMS_PUBKEY_BYTES: usize = 56;
pub const LMS_SIGNATURE_BYTES: usize = 1292;
const _: () = assert!(
    LMS_SHAKE_M32_H5 == cl::LMS_SHAKE_M32_H5
        && LMOTS_SHAKE_N32_W8 == cl::LMOTS_SHAKE_N32_W8
        && LMS_PUBKEY_BYTES == cl::LMS_PUBKEY_BYTES
        && LMS_SIGNATURE_BYTES == cl::LMS_SIGNATURE_BYTES
);
pub const LMS_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";
pub_strs!(
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND = "lms_shake_m32_h5_cnsa2",
    HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5 = "hss_l2_lms_shake_m32_h5_cnsa2",
    HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10 = "hss_l2_lms_shake_m32_h10_cnsa2",
    LMS_APPROVAL_SIGNING_DOMAIN = "noble-lms-approval/v1",
    LMS_RECEIPT_SIGNING_DOMAIN = "noble-lms-receipt/v1",
    LMS_SPEC_MANIFEST_DOMAIN = "noble-lms-spec-manifest/v1",
    LMS_H10_ALGORITHM_LABEL = "LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8",
    HSS_L2_H5_ALGORITHM_LABEL = "HSS_L2(LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8)",
    HSS_L2_H10_ALGORITHM_LABEL = "HSS_L2(LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8)",
);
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
define_coded_error!(LmsError, core_error, fn lmserr);
use LmsError as LE;
macro_rules! impl_hex_wire {
    ($ty:ident) => {
        impl $ty {
            pub fn from_hex(hex: &str) -> Result<Self, LE> {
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
use LmsTreeHeight as TH;
macro_rules! height_accessors {
    ($($m:ident : $t:ty = $i:tt),+ $(,)?) => {
        $(pub const fn $m(self) -> $t { Self::META[matches!(self, Self::H10) as usize].$i })+
    };
}
impl LmsTreeHeight {
    const META: [(
        usize,
        u32,
        u32,
        usize,
        usize,
        &'static str,
        &'static str,
        &'static str,
    ); 2] = [
        (
            LMS_TREE_HEIGHT,
            LMS_MAX_LEAVES,
            LMS_SHAKE_M32_H5,
            LMS_SIGNATURE_BYTES,
            HSS_L2_H5_SIGNATURE_BYTES,
            LMS_ALGORITHM_LABEL,
            HSS_L2_H5_ALGORITHM_LABEL,
            HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5,
        ),
        (
            LMS_H10_TREE_HEIGHT,
            LMS_H10_MAX_LEAVES,
            LMS_SHAKE_M32_H10,
            LMS_H10_SIGNATURE_BYTES,
            HSS_L2_H10_SIGNATURE_BYTES,
            LMS_H10_ALGORITHM_LABEL,
            HSS_L2_H10_ALGORITHM_LABEL,
            HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10,
        ),
    ];
    height_accessors!(
        height: usize = 0,
        max_leaves: u32 = 1,
        lms_typecode: u32 = 2,
        signature_bytes: usize = 3,
        hss_l2_signature_bytes: usize = 4,
        algorithm_label: &'static str = 5,
        hss_l2_algorithm_label: &'static str = 6,
        hss_approval_signature_kind: &'static str = 7,
    );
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
fn map_err(err: PqcLmsCoreError, ctx: &str) -> LE {
    use PqcLmsCoreError as E;
    lmserr(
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
    const H: &[u8; 16] = b"0123456789abcdef";
    bytes
        .iter()
        .flat_map(|&b| {
            [
                char::from(H[(b >> 4) as usize]),
                char::from(H[(b & 15) as usize]),
            ]
        })
        .collect()
}
pub fn decode_hex(hex: &str) -> Result<Vec<u8>, LE> {
    let b = hex.as_bytes();
    ensure!(
        b.len().is_multiple_of(2),
        lmserr(E_LMS_BAD_HEX, format!("odd {}", b.len()))
    );
    let nib = |c| decode_hex_nibble(c).map_err(|_| lmserr(E_LMS_BAD_HEX, format!("0x{c:02x}")));
    b.chunks_exact(2)
        .map(|p| Ok((nib(p[0])? << 4) | nib(p[1])?))
        .collect()
}
pub fn ct_root_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    core::hint::black_box(cl::ct_eq_32(
        core::hint::black_box(a),
        core::hint::black_box(b),
    ))
}
pub fn is_dev_ci_lms_pubkey_bytes(pk56: &[u8]) -> bool {
    let d = blake3_bytes(pk56);
    core::hint::black_box(cl::is_dev_ci_digest_ct(core::hint::black_box(&d)))
}
pub fn is_dev_ci_hss_pubkey_bytes(pk60: &[u8]) -> bool {
    cl::parse_hss_l2_pubkey_wire(pk60).is_ok()
        && is_dev_ci_lms_pubkey_bytes(&pk60[4..HSS_PUBKEY_BYTES])
}
sealed_record! {
    pub struct LmsPublicKey {
        copy tree_height: TH,
        copy lmots_type: u32,
        cref tree_i: [u8; 16],
        cref root: [u8; 32],
    }
}
impl_hex_wire!(LmsPublicKey, pubkey);
impl LmsPublicKey {
    fn from_core(pk: cl::CoreLmsPubkey) -> Self {
        Self {
            tree_height: TH::from_core(pk.height),
            lmots_type: pk.lmots_type,
            tree_i: pk.tree_i,
            root: pk.root,
        }
    }
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LE> {
        cl::parse_lms_pubkey_wire(bytes)
            .map(Self::from_core)
            .map_err(|e| map_err(e, "LMS pk"))
    }
    pub const fn lms_type(&self) -> u32 {
        self.tree_height.lms_typecode()
    }
    pub fn to_bytes(&self) -> [u8; LMS_PUBKEY_BYTES] {
        let mut o = [0u8; LMS_PUBKEY_BYTES];
        o[0..4].copy_from_slice(&self.lms_type().to_be_bytes());
        o[4..8].copy_from_slice(&self.lmots_type.to_be_bytes());
        o[8..24].copy_from_slice(&self.tree_i);
        o[24..56].copy_from_slice(&self.root);
        o
    }
}
fn copy_b32<const N: usize>(bytes: &[u8], base: usize) -> [[u8; 32]; N] {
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
sealed_record! {
    pub struct LmsSignature {
        copy q: u32,
        copy lmots_type: u32,
        cref c: [u8; 32],
        cref y: [[u8; 32]; LMOTS_P],
        raw path: LmsAuthPath,
    }
}
impl_hex_wire!(LmsSignature);
impl LmsSignature {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LE> {
        let h = cl::validate_lms_signature_wire(bytes).map_err(|e| map_err(e, "LMS sig"))?;
        let [c] = copy_b32::<1>(bytes, 8);
        let path = match TH::from_core(h.height) {
            TH::H5 => LmsAuthPath::H5(copy_b32(bytes, LMS_SIG_PREFIX_BYTES)),
            TH::H10 => LmsAuthPath::H10(copy_b32(bytes, LMS_SIG_PREFIX_BYTES)),
        };
        Ok(Self {
            q: h.q,
            lmots_type: h.lmots_type,
            c,
            y: copy_b32(bytes, 40),
            path,
        })
    }
    pub const fn tree_height(&self) -> TH {
        match self.path {
            LmsAuthPath::H5(_) => TH::H5,
            LmsAuthPath::H10(_) => TH::H10,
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
        let mut o = Vec::with_capacity(self.tree_height().signature_bytes());
        for s in [
            &self.q.to_be_bytes()[..],
            &self.lmots_type.to_be_bytes(),
            &self.c,
        ] {
            o.extend_from_slice(s);
        }
        self.y.iter().for_each(|x| o.extend_from_slice(x));
        o.extend_from_slice(&self.lms_type().to_be_bytes());
        self.path().iter().for_each(|x| o.extend_from_slice(x));
        o
    }
}
sealed_record! {
    pub struct VerifiedLmsSignature {
        raw tree_height: TH,
        copy lmots_type: u32,
        copy leaf_index_q: u32,
        ref tree_i_hex: String => str,
        ref root_hex: String => str,
        ref pubkey_blake3: String => str,
        ref message_blake3: String => str,
        ref signature_blake3: String => str,
    }
}
impl VerifiedLmsSignature {
    pub fn algorithm(&self) -> &str {
        self.tree_height.algorithm_label()
    }
    pub const fn lms_type(&self) -> u32 {
        self.tree_height.lms_typecode()
    }
}
fn mint_lms(pk: &LmsPublicKey, q: u32, msg_b3: String, sw: &[u8]) -> VerifiedLmsSignature {
    VerifiedLmsSignature {
        tree_height: pk.tree_height(),
        lmots_type: pk.lmots_type(),
        leaf_index_q: q,
        tree_i_hex: encode_hex(pk.tree_i()),
        root_hex: encode_hex(pk.root()),
        pubkey_blake3: encode_hex(&pk.pubkey_blake3()),
        message_blake3: msg_b3,
        signature_blake3: encode_hex(&blake3_bytes(sw)),
    }
}
pub fn verify_lms_signature(
    pk: &LmsPublicKey,
    sig: &LmsSignature,
    msg: &[u8],
) -> Result<VerifiedLmsSignature, LE> {
    let (pw, sw) = (pk.to_bytes(), sig.to_bytes());
    let h = cl::verify_lms_signature_wire(&pw, &sw, msg).map_err(|e| map_err(e, "LMS"))?;
    Ok(mint_lms(pk, h.q, encode_hex(&blake3_bytes(msg)), &sw))
}
sealed_record! {
    pub struct HssPublicKey {
        copy levels: u32,
        cref top_pk: LmsPublicKey,
    }
}
impl_hex_wire!(HssPublicKey, pubkey);
impl HssPublicKey {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LE> {
        Ok(Self::from_top_lms_pubkey(LmsPublicKey::from_core(
            cl::parse_hss_l2_pubkey_wire(bytes).map_err(|e| map_err(e, "HSS pk"))?,
        )))
    }
    pub const fn from_top_lms_pubkey(top_pk: LmsPublicKey) -> Self {
        Self {
            levels: HSS_L2_LEVELS,
            top_pk,
        }
    }
    pub const fn tree_height(&self) -> TH {
        self.top_pk.tree_height()
    }
    pub fn to_bytes(&self) -> [u8; HSS_PUBKEY_BYTES] {
        let mut o = [0u8; HSS_PUBKEY_BYTES];
        o[0..4].copy_from_slice(&self.levels.to_be_bytes());
        o[4..HSS_PUBKEY_BYTES].copy_from_slice(&self.top_pk.to_bytes());
        o
    }
}
sealed_record! {
    pub struct HssSignature {
        copy nsp: u32,
        cref signed_pub_key_sig: LmsSignature,
        cref child_pk: LmsPublicKey,
        cref msg_sig: LmsSignature,
    }
}
impl_hex_wire!(HssSignature);
impl HssSignature {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LE> {
        let l = cl::validate_hss_l2_signature_wire(bytes).map_err(|e| map_err(e, "HSS sig"))?;
        Self::from_parts(
            LmsSignature::from_bytes(&bytes[4..l.sig0_end])?,
            LmsPublicKey::from_bytes(&bytes[l.sig0_end..l.child_pk_end])?,
            LmsSignature::from_bytes(&bytes[l.child_pk_end..])?,
        )
    }
    pub fn from_parts(s0: LmsSignature, cpk: LmsPublicKey, s1: LmsSignature) -> Result<Self, LE> {
        let h = s0.tree_height();
        ensure!(
            cpk.tree_height() == h && s1.tree_height() == h,
            lmserr(E_HSS_HEIGHT_MISMATCH, "height")
        );
        Ok(Self {
            nsp: HSS_L2_NSP,
            signed_pub_key_sig: s0,
            child_pk: cpk,
            msg_sig: s1,
        })
    }
    pub const fn tree_height(&self) -> TH {
        self.signed_pub_key_sig.tree_height()
    }
    pub fn to_bytes(&self) -> Vec<u8> {
        let (s0, p1, s1) = (
            self.signed_pub_key_sig.to_bytes(),
            self.child_pk.to_bytes(),
            self.msg_sig.to_bytes(),
        );
        let mut o = Vec::with_capacity(4 + s0.len() + p1.len() + s1.len());
        for s in [&self.nsp.to_be_bytes()[..], &s0, &p1, &s1] {
            o.extend_from_slice(s);
        }
        o
    }
}
sealed_record! {
    pub struct VerifiedHssAudit {
        copy levels: u32,
        copy tree_height: TH,
        copy level0_leaf_q: u32,
        copy level1_leaf_q: u32,
        ref root_pubkey_blake3: String => str,
        ref child_pubkey_blake3: String => str,
        ref message_blake3: String => str,
        ref signature_blake3: String => str,
        cref level0_verification: VerifiedLmsSignature,
        cref level1_verification: VerifiedLmsSignature,
    }
}
impl VerifiedHssAudit {
    pub fn algorithm(&self) -> &str {
        self.tree_height.hss_l2_algorithm_label()
    }
}
pub fn verify_hss_signature(
    root_pk: &HssPublicKey,
    msg: &[u8],
    sig: &HssSignature,
) -> Result<VerifiedHssAudit, LE> {
    let (
        HssPublicKey { levels, top_pk },
        HssSignature {
            nsp: _,
            signed_pub_key_sig,
            child_pk,
            msg_sig,
        },
    ) = (root_pk, sig);
    let (rw, sw) = (root_pk.to_bytes(), sig.to_bytes());
    let v = cl::verify_hss_l2_signature_wire(&rw, &sw, msg).map_err(|e| map_err(e, "HSS"))?;
    let m_hex = encode_hex(&blake3_bytes(msg));
    Ok(VerifiedHssAudit {
        levels: *levels,
        tree_height: TH::from_core(v.height),
        level0_leaf_q: v.level0_q,
        level1_leaf_q: v.level1_q,
        root_pubkey_blake3: encode_hex(&root_pk.pubkey_blake3()),
        child_pubkey_blake3: encode_hex(&child_pk.pubkey_blake3()),
        level0_verification: mint_lms(
            top_pk,
            v.level0_q,
            encode_hex(&blake3_bytes(&child_pk.to_bytes())),
            &signed_pub_key_sig.to_bytes(),
        ),
        level1_verification: mint_lms(child_pk, v.level1_q, m_hex.clone(), &msg_sig.to_bytes()),
        message_blake3: m_hex,
        signature_blake3: encode_hex(&blake3_bytes(&sw)),
    })
}
fn domain_digests(d: &str, ds: &[&[u8; 32]]) -> Vec<u8> {
    let mut o = Vec::with_capacity(d.len() + 1 + ds.len() * 32);
    o.extend_from_slice(d.as_bytes());
    o.push(0);
    ds.iter().for_each(|x| o.extend_from_slice(*x));
    o
}
pub fn canonical_approval_signing_message(
    d: &[u8; 32],
    s: &[u8; 32],
    c: &[u8; 32],
    a: &[u8; 32],
    by: &str,
    at: &str,
) -> Result<Vec<u8>, LE> {
    let mut o = domain_digests(LMS_APPROVAL_SIGNING_DOMAIN, &[d, s, c, a]);
    for (l, x) in [("approved_by", by), ("approved_at_utc", at)] {
        let n =
            u32::try_from(x.len()).map_err(|_| lmserr(E_LMS_MSG_TOO_LONG, format!("{l}>u32")))?;
        o.extend_from_slice(&n.to_be_bytes());
        o.extend_from_slice(x.as_bytes());
    }
    Ok(o)
}
pub fn canonical_receipt_signing_message(r: &[u8; 32], a: &[u8; 32], c: &[u8; 32]) -> Vec<u8> {
    domain_digests(LMS_RECEIPT_SIGNING_DOMAIN, &[r, a, c])
}
pub fn canonical_spec_manifest_signing_message(
    m: &[u8; 32],
    s: &[u8; 32],
    c: &[u8; 32],
    a: &[u8; 32],
) -> Vec<u8> {
    domain_digests(LMS_SPEC_MANIFEST_DOMAIN, &[m, s, c, a])
}
