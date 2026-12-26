#![forbid(unsafe_code)]
use crate::recipe::*;
use core::hint::black_box as bb;
pub use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::lms_pub::*;
use noble_pcc_elf_core::{pqc_lms_core as cl, tcb_parsers::store_lms_delta_core::lms_api as lc};
pub const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;
pub const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;
pub const LMS_PUBKEY_BYTES: usize = 56;
pub const LMS_SIGNATURE_BYTES: usize = 1292;
pub const LMS_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";
pub type PqcLmsError = LmsError;
define_coded_error!(LmsError, core_error, k);
use {
    HssPublicKey as Hpk, HssSignature as Hsg, LmsError as E, LmsPublicKey as Pk,
    LmsSignature as Sg, LmsTreeHeight as TH, VerifiedHssAudit as Vha, VerifiedLmsSignature as Vls,
};
type R<T> = Result<T, E>;
impl From<lc::Ce> for E {
    fn from(e: lc::Ce) -> Self {
        Self::ke(lc::err_code(e))
    }
}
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
pub(crate) fn cat(ps: &[&[u8]]) -> V<u8> {
    let mut o = V::with_capacity(ps.iter().map(|s| s.len()).sum());
    ps.iter().for_each(|s| o.extend_from_slice(s));
    o
}
fn astr(b: &[u8]) -> String {
    String::from_utf8(b.to_vec()).unwrap_or_default()
}
fn buf_enc(cap: U, f: impl FnOnce(&mut [u8]) -> U) -> V<u8> {
    let mut o = vec![0; cap];
    let _ = f(&mut o);
    o
}
fn buf_try(cap: U, f: impl FnOnce(&mut [u8]) -> Result<U, &'static str>) -> R<V<u8>> {
    let mut o = vec![0; cap];
    let n = f(&mut o).map_err(E::ke)?;
    o.truncate(n);
    Ok(o)
}
pub fn encode_hex(bs: &[u8]) -> String {
    astr(&buf_enc(bs.len().saturating_mul(2), |o| lc::hex_enc(bs, o)))
}
pub fn decode_hex(hex: &str) -> R<V<u8>> {
    let b = hex.as_bytes();
    buf_try(b.len() / 2, |o| lc::hex_dec(b, o))
}
pub fn ct_root_eq(a: &B3, b: &B3) -> B {
    bb(cl::ct_eq_32(bb(a), bb(b)))
}
pub fn is_dev_ci_lms_pubkey_bytes(pk: &[u8]) -> B {
    bb(lc::dev_lms(bb(pk)))
}
pub fn is_dev_ci_hss_pubkey_bytes(pk: &[u8]) -> B {
    bb(lc::dev_hss(bb(pk)))
}
der_eq! {
    pub struct LmsPublicKey(pub(crate) lc::LmsPkCore);
    pub struct LmsSignature(pub(crate) lc::LmsSigCore);
}
hex_wire!(Pk, pk);
delegate_getters!(LmsPublicKey => 0 {
    const tree_height: TH, const lmots_type: u32, const tree_i: &[u8; 16], const root: &B3,
    const lms_type: u32, fn to_bytes: [u8; LMS_PUBKEY_BYTES],
});
impl Pk {
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        Ok(Self(lc::LmsPkCore::from_core(cl::parse_lms_pubkey_wire(
            b,
        )?)))
    }
}
hex_wire!(Sg);
delegate_getters!(LmsSignature => 0 {
    const q: u32, const lmots_type: u32, const c: &B3, const y: &[B3; LMOTS_P],
    const tree_height: TH, const lms_type: u32, fn path: &[B3],
});
impl Sg {
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        Ok(Self(lc::sig_parse(b)?))
    }
    im!(s; pub to_bytes() -> V<u8> => buf_enc(s.0.height.signature_bytes(), |o| lc::sig_enc(&s.0, o)));
}
sealed_record! {
    pub struct VerifiedLmsSignature(
        0 raw tree_height: TH, 1 copy lmots_type: u32, 2 copy leaf_index_q: u32,
        3 ref tree_i_hex: String => str, 4 ref root_hex: String => str,
        5 ref pubkey_blake3: String => str, 6 ref message_blake3: String => str, 7 ref signature_blake3: String => str,
    )
}
impl Vls {
    im!(s; pub algorithm() -> &str => s.0.algorithm_label());
    cim!(s; pub lms_type() -> u32 => s.0.lms_typecode());
}
fn from_hb(h: lc::LmsHexBundle) -> Vls {
    let [r, p, m, s] = h.hex4.map(|x| astr(&x));
    Vls(
        h.height,
        h.lmots_type,
        h.leaf_q,
        astr(&h.tree_i_hex),
        r,
        p,
        m,
        s,
    )
}
pub(crate) fn lms_vd(pk: &Pk, w: &lc::LmsWit) -> Vls {
    from_hb(lc::lms_hex(&pk.0, w))
}
pub fn verify_lms_signature(pk: &Pk, sig: &Sg, msg: &[u8]) -> R<Vls> {
    Ok(lms_vd(pk, &lc::lms_parsed_ok(&pk.0, &sig.0, msg)?))
}
sealed_record! {
    pub struct HssPublicKey(0 copy levels: u32, 1 cref top_pk: Pk)
}
hex_wire!(Hpk, pk);
impl Hpk {
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        Ok(Self::from_top_lms_pubkey(Pk(lc::hpk_parse(b)?)))
    }
    pub const fn from_top_lms_pubkey(p: Pk) -> Self {
        Self(HSS_L2_LEVELS, p)
    }
    cim!(s; pub tree_height() -> TH => s.1 .0.height);
    im!(s; pub to_bytes() -> [u8; HSS_PUBKEY_BYTES] => lc::hpk_enc(s.0, &s.1.to_bytes()));
}
sealed_record! {
    pub struct HssSignature(0 copy nsp: u32, 1 cref signed_pub_key_sig: Sg, 2 cref child_pk: Pk, 3 cref msg_sig: Sg)
}
hex_wire!(Hsg);
impl Hsg {
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        let (s0, cp, s1) = lc::hsig_parse(b)?;
        Ok(Self(HSS_L2_NSP, Sg(s0), Pk(cp), Sg(s1)))
    }
    pub fn from_parts(s0: Sg, cpk: Pk, s1: Sg) -> R<Self> {
        lc::hss_heights(s0.tree_height(), cpk.0.height, s1.tree_height())?;
        Ok(Self(HSS_L2_NSP, s0, cpk, s1))
    }
    cim!(s; pub tree_height() -> TH => s.1.tree_height());
    im!(s; pub to_bytes() -> V<u8> => buf_enc(s.1.tree_height().hss_l2_signature_bytes(), |o| lc::hsig_enc(s.0, &s.1 .0, &s.2 .0, &s.3 .0, o)));
}
sealed_record! {
    pub struct VerifiedHssAudit(
        0 copy levels: u32, 1 copy tree_height: TH, 2 copy level0_leaf_q: u32, 3 copy level1_leaf_q: u32,
        4 ref root_pubkey_blake3: String => str, 5 ref child_pubkey_blake3: String => str,
        6 ref message_blake3: String => str, 7 ref signature_blake3: String => str,
        8 cref level0_verification: Vls, 9 cref level1_verification: Vls,
    )
}
impl Vha {
    im!(s; pub algorithm() -> &str => s.1.hss_l2_algorithm_label());
}
pub(crate) fn hss_vd(rpk: &Hpk, cpk: &Pk, w: &lc::LmsWit) -> Vha {
    let h = lc::hss_hex(&rpk.1 .0, &cpk.0, w);
    let [r, c, m, s] = h.hex4.map(|x| astr(&x));
    Vha(
        h.levels,
        h.height,
        h.q0,
        h.q1,
        r,
        c,
        m,
        s,
        from_hb(h.lv0),
        from_hb(h.lv1),
    )
}
pub fn verify_hss_signature(rpk: &Hpk, msg: &[u8], sig: &Hsg) -> R<Vha> {
    Ok(hss_vd(
        rpk,
        &sig.2,
        &lc::hss_parsed_ok(&rpk.1 .0, &sig.1 .0, &sig.2 .0, &sig.3 .0, msg)?,
    ))
}
pub fn canonical_approval_signing_message(
    d: &B3,
    s: &B3,
    c: &B3,
    a: &B3,
    by: &str,
    at: &str,
) -> R<V<u8>> {
    buf_try(lc::appr_len(by.len(), at.len()).map_err(E::ke)?, |o| {
        lc::appr_msg(d, s, c, a, by.as_bytes(), at.as_bytes(), o)
    })
}
pub fn canonical_receipt_signing_message(r: &B3, a: &B3, c: &B3) -> V<u8> {
    lc::rcpt_msg(r, a, c).to_vec()
}
pub fn canonical_spec_manifest_signing_message(m: &B3, s: &B3, c: &B3, a: &B3) -> V<u8> {
    lc::spec_msg(m, s, c, a).to_vec()
}
