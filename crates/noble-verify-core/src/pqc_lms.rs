#![forbid(unsafe_code)]
use crate::{option_b_dag::t::*, recipe::*};
use core::hint::black_box as bb;
pub use noble_pcc_elf_core::pqc_lms_core::{
    keccak_f1600, sha3_384, sha3_512, shake256, shake256_32, HSS_L2_H10_SIGNATURE_BYTES,
    HSS_L2_H5_SIGNATURE_BYTES, HSS_L2_LEVELS, HSS_L2_NSP, HSS_PUBKEY_BYTES, LMOTS_N, LMOTS_P,
    LMS_H10_MAX_LEAVES, LMS_H10_SIGNATURE_BYTES, LMS_H10_TREE_HEIGHT, LMS_MAX_LEAVES,
    LMS_MAX_MSG_BYTES, LMS_SHAKE_M32_H10, LMS_SIG_PREFIX_BYTES, LMS_TREE_HEIGHT,
};
use noble_pcc_elf_core::{
    pqc_lms_core::{self as cl, CoreLmsTreeHeight as Cth, PqcLmsCoreError as Ce},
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
pub_codes!(
    E_LMS_BAD_HEX => BH,
    E_LMS_BAD_PUBKEY_LEN => BPL,
    E_LMS_BAD_PUBKEY_TYPE => BPT,
    E_LMS_BAD_SIG_LEN => BSL,
    E_LMS_BAD_SIG_TYPE => BST,
    E_LMS_OOB_LEAF => OOB,
    E_LMS_MSG_TOO_LONG => MTL,
    E_LMS_ROOT_MISMATCH => RM,
    E_HSS_BAD_LEVELS => HBL,
    E_HSS_BAD_NSP => HBN,
    E_HSS_BAD_PUBKEY_LEN => HPL,
    E_HSS_BAD_SIG_LEN => HSL,
    E_HSS_HEIGHT_MISMATCH => HHM,
);
pub type PqcLmsError = LmsError;
define_coded_error!(LmsError, core_error);
use {
    HssPublicKey as Hpk, HssSignature as Hsg, LmsError as E, LmsPublicKey as Pk,
    LmsSignature as Sg, LmsTreeHeight as TH, VerifiedHssAudit as Vha, VerifiedLmsSignature as Vls,
};
type R<T> = Result<T, E>;
macro_rules! hex_wire {
    ($t:ident) => {
        impl $t {
            pub fn from_hex(hex: &str) -> R<Self> {
                Self::from_bytes(&decode_hex(hex.trim())?)
            }
            pub fn to_hex(&self) -> String {
                encode_hex(&self.to_bytes())
            }
        }
    };
    ($t:ident, pk) => {
        hex_wire!($t);
        impl $t {
            pub fn pubkey_blake3(&self) -> B3 {
                blake3_bytes(&self.to_bytes())
            }
        }
    };
}
der_c! {
    #[derive(Hash)]
    #[repr(usize)]
    pub enum LmsTreeHeight { H5 = 5, H10 = 10 }
}
macro_rules! ha {
    ($($m:ident : $t:ty = ($a:expr, $b:expr)),+ $(,)?) => {
        $(pub const fn $m(self) -> $t { match self { Self::H5 => $a, Self::H10 => $b } })+
    };
}
impl TH {
    ha!(
        height: U = (LMS_TREE_HEIGHT, LMS_H10_TREE_HEIGHT),
        max_leaves: u32 = (LMS_MAX_LEAVES, LMS_H10_MAX_LEAVES),
        lms_typecode: u32 = (LMS_SHAKE_M32_H5, LMS_SHAKE_M32_H10),
        signature_bytes: U = (LMS_SIGNATURE_BYTES, LMS_H10_SIGNATURE_BYTES),
        hss_l2_signature_bytes: U = (HSS_L2_H5_SIGNATURE_BYTES, HSS_L2_H10_SIGNATURE_BYTES),
        algorithm_label: &'static str = (LMS_ALGORITHM_LABEL, LMS_H10_ALGORITHM_LABEL),
        hss_l2_algorithm_label: &'static str = (HSS_L2_H5_ALGORITHM_LABEL, HSS_L2_H10_ALGORITHM_LABEL),
        hss_approval_signature_kind: &'static str = (HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5, HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10),
    );
    pub const fn from_lms_typecode(t: u32) -> O<Self> {
        match t {
            LMS_SHAKE_M32_H5 => Some(Self::H5),
            LMS_SHAKE_M32_H10 => Some(Self::H10),
            _ => None,
        }
    }
    const fn from_core(h: Cth) -> Self {
        match h {
            Cth::H5 => Self::H5,
            Cth::H10 => Self::H10,
        }
    }
}
fn me(e: Ce) -> E {
    use Ce::*;
    E::ke(match e {
        BadPubkeyLen => BPL,
        BadPubkeyType => BPT,
        BadSigLen => BSL,
        BadSigType => BST,
        OobLeaf => OOB,
        MsgTooLong => MTL,
        RootMismatch => RM,
        BadHssLevels => HBL,
        BadHssNsp => HBN,
        BadHssPubkeyLen => HPL,
        BadHssSigLen => HSL,
        HssHeightMismatch => HHM,
    })
}
fn hb3(b: &[u8]) -> String {
    encode_hex(&blake3_bytes(b))
}
fn cat(ps: &[&[u8]]) -> V<u8> {
    let mut o = V::with_capacity(ps.iter().map(|s| s.len()).sum());
    ps.iter().for_each(|s| o.extend_from_slice(s));
    o
}
pub fn encode_hex(bs: &[u8]) -> String {
    const H: &[u8; 16] = b"0123456789abcdef";
    bs.iter()
        .flat_map(|&b| [H[(b >> 4) as U] as char, H[(b & 15) as U] as char])
        .collect()
}
pub fn decode_hex(hex: &str) -> R<V<u8>> {
    let b = hex.as_bytes();
    ck!(b.len().is_multiple_of(2), BH);
    b.chunks_exact(2)
        .map(|p| Ok((decode_hex_nibble(p[0]).ek(BH)? << 4) | decode_hex_nibble(p[1]).ek(BH)?))
        .collect()
}
pub fn ct_root_eq(a: &B3, b: &B3) -> B {
    bb(cl::ct_eq_32(bb(a), bb(b)))
}
pub fn is_dev_ci_lms_pubkey_bytes(pk: &[u8]) -> B {
    bb(cl::is_dev_ci_digest_ct(bb(&blake3_bytes(pk))))
}
pub fn is_dev_ci_hss_pubkey_bytes(pk: &[u8]) -> B {
    cl::parse_hss_l2_pubkey_wire(pk).is_ok() && is_dev_ci_lms_pubkey_bytes(&pk[4..HSS_PUBKEY_BYTES])
}
sealed_record! {
    pub struct LmsPublicKey(
        0 copy tree_height: TH,
        1 copy lmots_type: u32,
        2 cref tree_i: [u8; 16],
        3 cref root: B3,
    )
}
hex_wire!(Pk, pk);
impl Pk {
    fn from_core(p: cl::CoreLmsPubkey) -> Self {
        Self(TH::from_core(p.height), p.lmots_type, p.tree_i, p.root)
    }
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        cl::parse_lms_pubkey_wire(b)
            .map(Self::from_core)
            .map_err(me)
    }
    cim!(s; pub lms_type() -> u32 => s.0.lms_typecode());
    pub fn to_bytes(&self) -> [u8; LMS_PUBKEY_BYTES] {
        let mut o = [0; LMS_PUBKEY_BYTES];
        o[..4].copy_from_slice(&self.lms_type().to_be_bytes());
        o[4..8].copy_from_slice(&self.1.to_be_bytes());
        o[8..24].copy_from_slice(&self.2);
        o[24..56].copy_from_slice(&self.3);
        o
    }
}
fn cb32(s: &[u8]) -> B3 {
    let mut b = [0; 32];
    b.copy_from_slice(s);
    b
}
sealed_record! {
    pub struct LmsSignature(
        0 copy q: u32,
        1 copy lmots_type: u32,
        2 cref c: B3,
        3 cref y: [B3; LMOTS_P],
        4 copy tree_height: TH,
        5 ref path: V<B3> => [B3],
    )
}
hex_wire!(Sg);
impl Sg {
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        let h = cl::validate_lms_signature_wire(b).map_err(me)?;
        Ok(Self(
            h.q,
            h.lmots_type,
            cb32(&b[8..40]),
            core::array::from_fn(|i| cb32(&b[40 + i * 32..72 + i * 32])),
            TH::from_core(h.height),
            b[LMS_SIG_PREFIX_BYTES..]
                .chunks_exact(32)
                .map(cb32)
                .collect(),
        ))
    }
    cim!(s; pub lms_type() -> u32 => s.4.lms_typecode());
    pub fn to_bytes(&self) -> V<u8> {
        let mut o = cat(&[&self.0.to_be_bytes(), &self.1.to_be_bytes(), &self.2]);
        self.3.iter().for_each(|x| o.extend_from_slice(x));
        o.extend_from_slice(&self.lms_type().to_be_bytes());
        self.5.iter().for_each(|x| o.extend_from_slice(x));
        o
    }
}
sealed_record! {
    pub struct VerifiedLmsSignature(
        0 raw tree_height: TH,
        1 copy lmots_type: u32,
        2 copy leaf_index_q: u32,
        3 ref tree_i_hex: String => str,
        4 ref root_hex: String => str,
        5 ref pubkey_blake3: String => str,
        6 ref message_blake3: String => str,
        7 ref signature_blake3: String => str,
    )
}
impl Vls {
    im!(s; pub algorithm() -> &str => s.0.algorithm_label());
    cim!(s; pub lms_type() -> u32 => s.0.lms_typecode());
}
fn mint_lms(pk: &Pk, q: u32, mb: String, sw: &[u8]) -> Vls {
    Vls(
        pk.0,
        pk.1,
        q,
        encode_hex(&pk.2),
        encode_hex(&pk.3),
        encode_hex(&pk.pubkey_blake3()),
        mb,
        hb3(sw),
    )
}
pub fn verify_lms_signature(pk: &Pk, sig: &Sg, msg: &[u8]) -> R<Vls> {
    let (pw, sw) = (pk.to_bytes(), sig.to_bytes());
    let h = cl::verify_lms_signature_wire(&pw, &sw, msg).map_err(me)?;
    Ok(mint_lms(pk, h.q, hb3(msg), &sw))
}
sealed_record! {
    pub struct HssPublicKey(
        0 copy levels: u32,
        1 cref top_pk: Pk,
    )
}
hex_wire!(Hpk, pk);
impl Hpk {
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        Ok(Self::from_top_lms_pubkey(Pk::from_core(
            cl::parse_hss_l2_pubkey_wire(b).map_err(me)?,
        )))
    }
    pub const fn from_top_lms_pubkey(p: Pk) -> Self {
        Self(HSS_L2_LEVELS, p)
    }
    cim!(s; pub tree_height() -> TH => s.1.0);
    pub fn to_bytes(&self) -> [u8; HSS_PUBKEY_BYTES] {
        let mut o = [0u8; HSS_PUBKEY_BYTES];
        o[..4].copy_from_slice(&self.0.to_be_bytes());
        o[4..HSS_PUBKEY_BYTES].copy_from_slice(&self.1.to_bytes());
        o
    }
}
sealed_record! {
    pub struct HssSignature(
        0 copy nsp: u32,
        1 cref signed_pub_key_sig: Sg,
        2 cref child_pk: Pk,
        3 cref msg_sig: Sg,
    )
}
hex_wire!(Hsg);
impl Hsg {
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        let l = cl::validate_hss_l2_signature_wire(b).map_err(me)?;
        Self::from_parts(
            Sg::from_bytes(&b[4..l.sig0_end])?,
            Pk::from_bytes(&b[l.sig0_end..l.child_pk_end])?,
            Sg::from_bytes(&b[l.child_pk_end..])?,
        )
    }
    pub fn from_parts(s0: Sg, cpk: Pk, s1: Sg) -> R<Self> {
        let h = s0.4;
        ck!(cpk.0 == h && s1.4 == h, HHM);
        Ok(Self(HSS_L2_NSP, s0, cpk, s1))
    }
    cim!(s; pub tree_height() -> TH => s.1.4);
    pub fn to_bytes(&self) -> V<u8> {
        cat(&[
            &self.0.to_be_bytes(),
            &self.1.to_bytes(),
            &self.2.to_bytes(),
            &self.3.to_bytes(),
        ])
    }
}
sealed_record! {
    pub struct VerifiedHssAudit(
        0 copy levels: u32,
        1 copy tree_height: TH,
        2 copy level0_leaf_q: u32,
        3 copy level1_leaf_q: u32,
        4 ref root_pubkey_blake3: String => str,
        5 ref child_pubkey_blake3: String => str,
        6 ref message_blake3: String => str,
        7 ref signature_blake3: String => str,
        8 cref level0_verification: Vls,
        9 cref level1_verification: Vls,
    )
}
impl Vha {
    im!(s; pub algorithm() -> &str => s.1.hss_l2_algorithm_label());
}
pub fn verify_hss_signature(rpk: &Hpk, msg: &[u8], sig: &Hsg) -> R<Vha> {
    let (rw, sw, mh, e) = (
        rpk.to_bytes(),
        sig.to_bytes(),
        hb3(msg),
        4 + sig.1 .4.signature_bytes(),
    );
    let p = e + LMS_PUBKEY_BYTES;
    let v = cl::verify_hss_l2_signature_wire(&rw, &sw, msg).map_err(me)?;
    let ch = hb3(&sw[e..p]);
    Ok(Vha(
        rpk.0,
        TH::from_core(v.height),
        v.level0_q,
        v.level1_q,
        hb3(&rw),
        ch.clone(),
        mh.clone(),
        hb3(&sw),
        mint_lms(&rpk.1, v.level0_q, ch, &sw[4..e]),
        mint_lms(&sig.2, v.level1_q, mh, &sw[p..]),
    ))
}
fn dmsg(d: &str, ds: &[&B3]) -> V<u8> {
    let mut o = cat(&[d.as_bytes(), &[0]]);
    ds.iter().for_each(|x| o.extend_from_slice(*x));
    o
}
pub fn canonical_approval_signing_message(
    d: &B3,
    s: &B3,
    c: &B3,
    a: &B3,
    by: &str,
    at: &str,
) -> R<V<u8>> {
    let mut o = dmsg(LMS_APPROVAL_SIGNING_DOMAIN, &[d, s, c, a]);
    for x in [by, at] {
        o.extend_from_slice(&u32::try_from(x.len()).ek(MTL)?.to_be_bytes());
        o.extend_from_slice(x.as_bytes());
    }
    Ok(o)
}
pub fn canonical_receipt_signing_message(r: &B3, a: &B3, c: &B3) -> V<u8> {
    dmsg(LMS_RECEIPT_SIGNING_DOMAIN, &[r, a, c])
}
pub fn canonical_spec_manifest_signing_message(m: &B3, s: &B3, c: &B3, a: &B3) -> V<u8> {
    dmsg(LMS_SPEC_MANIFEST_DOMAIN, &[m, s, c, a])
}
