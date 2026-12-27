#![forbid(unsafe_code)]
use crate::recipe::*;
pub use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::lms_pub::*;
use noble_pcc_elf_core::{pqc_lms_core as cl, tcb_parsers::store_lms_delta_core::lms_api as lc};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_PUBKEY_BYTES: usize = 56;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SIGNATURE_BYTES: usize = 1292;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_ALGORITHM_LABEL: &'static str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";
pub type PqcLmsError = LmsError;
define_coded_error!(@v LmsError, core_error, k);
use {
    HssPublicKey as Hpk, HssSignature as Hsg, LmsError as E, LmsPublicKey as Pk,
    LmsSignature as Sg, LmsTreeHeight as TH, VerifiedHssAudit as Vha, VerifiedLmsSignature as Vls,
};
type R<T> = Result<T, E>;
#[cfg(verus_keep_ghost)]
verus! {
/// The core-error conversion makes no functional claim beyond the `ErrKey` code mapping.
impl vstd::std_specs::convert::FromSpecImpl<lc::Ce> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }

    closed spec fn from_spec(v: lc::Ce) -> Self {
        arbitrary()
    }
}
} // verus!
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<lc::Ce> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: lc::Ce) -> Self {
        Self::ke(lc::err_code(e))
    }
}
macro_rules! hex_wire {
    ($t:ident) => {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl $t {
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub fn from_hex(hex: &str) -> R<Self> {
                let raw = decode_hex_bytes(trim_ascii_ws(hex.as_bytes()))?;
                Self::from_bytes(raw.as_slice())
            }
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub fn to_hex(&self) -> String {
                let b = self.to_bytes();
                encode_hex(&b)
            }
        }
    };
    ($t:ident, pk) => {
        hex_wire!($t);
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl $t {
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub fn pubkey_blake3(&self) -> B3 {
                let b = self.to_bytes();
                blake3_bytes(&b)
            }
        }
    };
}
/// `Display` shim that renders already-validated ASCII bytes (hex digests, ident signatures) as
/// text; `vstd` specifies `ToString::to_string` but not `core::str::from_utf8`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct AsciiText<'a>(pub(crate) &'a [u8]);
impl core::fmt::Display for AsciiText<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(core::str::from_utf8(self.0).unwrap_or_default())
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn astr(b: &[u8]) -> String {
    AsciiText(b).to_string()
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn bytes_to_vec(b: &[u8]) -> V<u8> {
    let mut o: V<u8> = V::new();
    o.extend_from_slice(b);
    o
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn is_ascii_ws(c: u8) -> B {
    c == 0x20 || (c >= 0x09 && c <= 0x0d)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn trim_ascii_ws(b: &[u8]) -> &[u8] {
    let mut s: U = 0;
    let mut e: U = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant s <= e, e == b@.len(), decreases e - s))]
    while s < e && is_ascii_ws(b[s]) {
        s = s + 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant s <= e, e <= b@.len(), decreases e - s))]
    while e > s && is_ascii_ws(b[e - 1]) {
        e = e - 1;
    }
    &b[s..e]
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_hex(bs: &[u8]) -> String {
    let cap = match bs.len().checked_mul(2) {
        Some(c) => c,
        None => return String::new(),
    };
    let mut o: V<u8> = vec![0u8; cap];
    let n = lc::hex_enc(bs, o.as_mut_slice());
    astr(&o[0..n])
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn decode_hex_bytes(b: &[u8]) -> R<V<u8>> {
    let mut o: V<u8> = vec![0u8; b.len() / 2];
    let n = match lc::hex_dec(b, o.as_mut_slice()) {
        Ok(n) => n,
        Err(k) => return Err(E::ke(k)),
    };
    o.truncate(n);
    Ok(o)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_hex(hex: &str) -> R<V<u8>> {
    decode_hex_bytes(hex.as_bytes())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn ct_root_eq(a: &B3, b: &B3) -> B {
    cl::ct_eq_32(a, b)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_dev_ci_lms_pubkey_bytes(pk: &[u8]) -> B {
    lc::dev_lms(pk)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_dev_ci_hss_pubkey_bytes(pk: &[u8]) -> B {
    lc::dev_hss(pk)
}
der_eq! {
    @v
    pub struct LmsPublicKey(pub(crate) lc::LmsPkCore);
    pub struct LmsSignature(pub(crate) lc::LmsSigCore);
}
hex_wire!(Pk, pk);
delegate_getters!(@v LmsPublicKey => 0 {
    const tree_height: TH, const lmots_type: u32, const tree_i: &[u8; 16], const root: &B3,
    const lms_type: u32, fn to_bytes: [u8; LMS_PUBKEY_BYTES],
});
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        let p = cl::parse_lms_pubkey_wire(b)?;
        Ok(Self(lc::LmsPkCore::from_core(p)))
    }
}
hex_wire!(Sg);
delegate_getters!(@v LmsSignature => 0 {
    const q: u32, const lmots_type: u32, const c: &B3, const y: &[B3; LMOTS_P],
    const tree_height: TH, const lms_type: u32, fn path: &[B3],
});
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Sg {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        let s = lc::sig_parse(b)?;
        Ok(Self(s))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_bytes(&self) -> V<u8> {
        let mut o: V<u8> = vec![0u8; self.0.height.signature_bytes()];
        let _n = lc::sig_enc(&self.0, o.as_mut_slice());
        o
    }
}
sealed_record! {
    @v
    pub struct VerifiedLmsSignature(
        0 raw tree_height: TH, 1 copy lmots_type: u32, 2 copy leaf_index_q: u32,
        3 ref tree_i_hex: String => str, 4 ref root_hex: String => str,
        5 ref pubkey_blake3: String => str, 6 ref message_blake3: String => str, 7 ref signature_blake3: String => str,
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Vls {
    im!(@v s; pub algorithm() -> &str => s.0.algorithm_label());
    cim!(@v s; pub lms_type() -> u32 => s.0.lms_typecode());
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn from_hb(h: &lc::LmsHexBundle) -> Vls {
    Vls(
        h.height,
        h.lmots_type,
        h.leaf_q,
        astr(&h.tree_i_hex),
        astr(&h.hex4[0]),
        astr(&h.hex4[1]),
        astr(&h.hex4[2]),
        astr(&h.hex4[3]),
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn lms_vd(pk: &Pk, w: &lc::LmsWit) -> Vls {
    from_hb(&lc::lms_hex(&pk.0, w))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_lms_signature(pk: &Pk, sig: &Sg, msg: &[u8]) -> R<Vls> {
    let w = lc::lms_parsed_ok(&pk.0, &sig.0, msg)?;
    Ok(lms_vd(pk, &w))
}
sealed_record! {
    @v
    pub struct HssPublicKey(0 copy levels: u32, 1 cref top_pk: Pk)
}
hex_wire!(Hpk, pk);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Hpk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        let p = lc::hpk_parse(b)?;
        Ok(Self::from_top_lms_pubkey(Pk(p)))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_top_lms_pubkey(p: Pk) -> Self {
        Self(HSS_L2_LEVELS, p)
    }
    cim!(@v s; pub tree_height() -> TH => s.1 .0.height);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_bytes(&self) -> [u8; HSS_PUBKEY_BYTES] {
        let top = self.1.to_bytes();
        lc::hpk_enc(self.0, &top)
    }
}
sealed_record! {
    @v
    pub struct HssSignature(0 copy nsp: u32, 1 cref signed_pub_key_sig: Sg, 2 cref child_pk: Pk, 3 cref msg_sig: Sg)
}
hex_wire!(Hsg);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Hsg {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        let (s0, cp, s1) = lc::hsig_parse(b)?;
        Ok(Self(HSS_L2_NSP, Sg(s0), Pk(cp), Sg(s1)))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_parts(s0: Sg, cpk: Pk, s1: Sg) -> R<Self> {
        let _h = lc::hss_heights(s0.0.height, cpk.0.height, s1.0.height)?;
        Ok(Self(HSS_L2_NSP, s0, cpk, s1))
    }
    cim!(@v s; pub tree_height() -> TH => s.1.tree_height());
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_bytes(&self) -> V<u8> {
        let (s0, cpk, s1) = (&self.1 .0, &self.2 .0, &self.3 .0);
        // `from_bytes`/`from_parts` already enforce equal heights; re-derive it for the encoder.
        let h = match lc::hss_heights(s0.height, cpk.height, s1.height) {
            Ok(h) => h,
            Err(_) => return V::new(),
        };
        let mut o: V<u8> = vec![0u8; h.hss_l2_signature_bytes()];
        let _n = lc::hsig_enc(self.0, s0, cpk, s1, o.as_mut_slice());
        o
    }
}
sealed_record! {
    @v
    pub struct VerifiedHssAudit(
        0 copy levels: u32, 1 copy tree_height: TH, 2 copy level0_leaf_q: u32, 3 copy level1_leaf_q: u32,
        4 ref root_pubkey_blake3: String => str, 5 ref child_pubkey_blake3: String => str,
        6 ref message_blake3: String => str, 7 ref signature_blake3: String => str,
        8 cref level0_verification: Vls, 9 cref level1_verification: Vls,
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Vha {
    im!(@v s; pub algorithm() -> &str => s.1.hss_l2_algorithm_label());
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn hss_vd(rpk: &Hpk, cpk: &Pk, w: &lc::LmsWit) -> Vha {
    let h = lc::hss_hex(&rpk.1 .0, &cpk.0, w);
    Vha(
        h.levels,
        h.height,
        h.q0,
        h.q1,
        astr(&h.hex4[0]),
        astr(&h.hex4[1]),
        astr(&h.hex4[2]),
        astr(&h.hex4[3]),
        from_hb(&h.lv0),
        from_hb(&h.lv1),
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_hss_signature(rpk: &Hpk, msg: &[u8], sig: &Hsg) -> R<Vha> {
    let w = lc::hss_parsed_ok(&rpk.1 .0, &sig.1 .0, &sig.2 .0, &sig.3 .0, msg)?;
    Ok(hss_vd(rpk, &sig.2, &w))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn canonical_approval_signing_message(
    d: &B3,
    s: &B3,
    c: &B3,
    a: &B3,
    by: &str,
    at: &str,
) -> R<V<u8>> {
    let cap = match lc::appr_len(by.len(), at.len()) {
        Ok(n) => n,
        Err(k) => return Err(E::ke(k)),
    };
    let mut o: V<u8> = vec![0u8; cap];
    let n = match lc::appr_msg(d, s, c, a, by.as_bytes(), at.as_bytes(), o.as_mut_slice()) {
        Ok(n) => n,
        Err(k) => return Err(E::ke(k)),
    };
    o.truncate(n);
    Ok(o)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn canonical_receipt_signing_message(r: &B3, a: &B3, c: &B3) -> V<u8> {
    let m = lc::rcpt_msg(r, a, c);
    bytes_to_vec(&m)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn canonical_spec_manifest_signing_message(m: &B3, s: &B3, c: &B3, a: &B3) -> V<u8> {
    let msg = lc::spec_msg(m, s, c, a);
    bytes_to_vec(&msg)
}
