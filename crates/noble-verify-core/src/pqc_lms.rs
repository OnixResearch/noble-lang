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
pub type LmsError = crate::recipe::CodedError<10>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait _Ek<T>: crate::recipe::ToEk<T> + Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn k(self, k: &'static str) -> Result<T, LmsError> {
        self.ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, I: crate::recipe::ToEk<T>> _Ek<T> for I {}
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
trait FromWireBytes: Sized {
    fn from_wire_bytes(b: &[u8]) -> R<Self>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn decode_wire_hex<T: FromWireBytes>(hex: &str) -> R<T> {
    let raw = decode_hex_bytes(trim_ascii_ws(hex.as_bytes()))?;
    T::from_wire_bytes(raw.as_slice())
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsPublicKey(pub(crate) lc::LmsPkCore);
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsSignature(pub(crate) lc::LmsSigCore);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FromWireBytes for Pk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_wire_bytes(b: &[u8]) -> R<Self> {
        Self::from_bytes(b)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_hex(hex: &str) -> R<Self> {
        decode_wire_hex(hex)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_hex(&self) -> String {
        let b = self.to_bytes();
        encode_hex(&b)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pubkey_blake3(&self) -> B3 {
        let b = self.to_bytes();
        blake3_bytes(&b)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LmsPublicKey {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_height(&self) -> TH {
        self.0.tree_height()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lmots_type(&self) -> u32 {
        self.0.lmots_type()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_i(&self) -> &[u8; 16] {
        self.0.tree_i()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn root(&self) -> &B3 {
        self.0.root()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_type(&self) -> u32 {
        self.0.lms_type()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_bytes(&self) -> [u8; LMS_PUBKEY_BYTES] {
        self.0.to_bytes()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_bytes(b: &[u8]) -> R<Self> {
        let p = cl::parse_lms_pubkey_wire(b)?;
        Ok(Self(lc::LmsPkCore::from_core(p)))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FromWireBytes for Sg {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_wire_bytes(b: &[u8]) -> R<Self> {
        Self::from_bytes(b)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Sg {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_hex(hex: &str) -> R<Self> {
        decode_wire_hex(hex)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_hex(&self) -> String {
        let b = self.to_bytes();
        encode_hex(&b)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LmsSignature {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn q(&self) -> u32 {
        self.0.q()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lmots_type(&self) -> u32 {
        self.0.lmots_type()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn c(&self) -> &B3 {
        self.0.c()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn y(&self) -> &[B3; LMOTS_P] {
        self.0.y()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_height(&self) -> TH {
        self.0.tree_height()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_type(&self) -> u32 {
        self.0.lms_type()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn path(&self) -> &[B3] {
        self.0.path()
    }
}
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedLmsSignature(TH, u32, u32, String, String, String, String, String);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLmsSignature {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lmots_type(&self) -> u32 {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn leaf_index_q(&self) -> u32 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tree_i_hex(&self) -> &str {
        &self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn root_hex(&self) -> &str {
        &self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pubkey_blake3(&self) -> &str {
        &self.5
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn message_blake3(&self) -> &str {
        &self.6
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn signature_blake3(&self) -> &str {
        &self.7
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Vls {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn algorithm(&self) -> &str {
        self.0.algorithm_label()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_type(&self) -> u32 {
        self.0.lms_typecode()
    }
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HssPublicKey(u32, Pk);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HssPublicKey {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn levels(&self) -> u32 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn top_pk(&self) -> &Pk {
        &self.1
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FromWireBytes for Hpk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_wire_bytes(b: &[u8]) -> R<Self> {
        Self::from_bytes(b)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Hpk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_hex(hex: &str) -> R<Self> {
        decode_wire_hex(hex)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_hex(&self) -> String {
        let b = self.to_bytes();
        encode_hex(&b)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Hpk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pubkey_blake3(&self) -> B3 {
        let b = self.to_bytes();
        blake3_bytes(&b)
    }
}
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_height(&self) -> TH {
        self.1 .0.height
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_bytes(&self) -> [u8; HSS_PUBKEY_BYTES] {
        let top = self.1.to_bytes();
        lc::hpk_enc(self.0, &top)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HssSignature(u32, Sg, Pk, Sg);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HssSignature {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nsp(&self) -> u32 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn signed_pub_key_sig(&self) -> &Sg {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn child_pk(&self) -> &Pk {
        &self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn msg_sig(&self) -> &Sg {
        &self.3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FromWireBytes for Hsg {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_wire_bytes(b: &[u8]) -> R<Self> {
        Self::from_bytes(b)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Hsg {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_hex(hex: &str) -> R<Self> {
        decode_wire_hex(hex)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_hex(&self) -> String {
        let b = self.to_bytes();
        encode_hex(&b)
    }
}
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_height(&self) -> TH {
        self.1.tree_height()
    }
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedHssAudit(u32, TH, u32, u32, String, String, String, String, Vls, Vls);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedHssAudit {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn levels(&self) -> u32 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_height(&self) -> TH {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn level0_leaf_q(&self) -> u32 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn level1_leaf_q(&self) -> u32 {
        self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn root_pubkey_blake3(&self) -> &str {
        &self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn child_pubkey_blake3(&self) -> &str {
        &self.5
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn message_blake3(&self) -> &str {
        &self.6
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn signature_blake3(&self) -> &str {
        &self.7
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn level0_verification(&self) -> &Vls {
        &self.8
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn level1_verification(&self) -> &Vls {
        &self.9
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Vha {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn algorithm(&self) -> &str {
        self.1.hss_l2_algorithm_label()
    }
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
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn spec_is_ascii_ws(c: u8) -> bool {
        c == 32u8 || c == 9u8 || c == 13u8 || c == 10u8
    }
    pub open spec fn spec_is_hex_digit(c: u8) -> bool {
        (48u8 <= c && c <= 57u8)
            || (97u8 <= c && c <= 102u8)
            || (65u8 <= c && c <= 70u8)
    }
    pub proof fn lemma_ws_excludes_hex_digits(c: u8)
        requires
            spec_is_hex_digit(c),
        ensures
            !spec_is_ascii_ws(c),
    {
    }
    pub proof fn lemma_ws_excludes_decimal_digits(c: u8)
        requires
            48u8 <= c <= 57u8,
        ensures
            !spec_is_ascii_ws(c),
    {
    }
    pub proof fn lemma_ws_excludes_upper_hex(c: u8)
        requires
            65u8 <= c <= 70u8,
        ensures
            !spec_is_ascii_ws(c),
    {
    }
    pub proof fn lemma_ws_excludes_lower_hex(c: u8)
        requires
            97u8 <= c <= 102u8,
        ensures
            !spec_is_ascii_ws(c),
    {
    }
    pub proof fn lemma_ws_excludes_nul()
        ensures
            !spec_is_ascii_ws(0u8),
    {
    }
    pub proof fn lemma_ws_members()
        ensures
            spec_is_ascii_ws(32u8),
            spec_is_ascii_ws(9u8),
            spec_is_ascii_ws(13u8),
            spec_is_ascii_ws(10u8),
    {
    }
    pub proof fn lemma_lms_pubkey_bytes_exact()
        ensures
            LMS_PUBKEY_BYTES == 56usize,
            LMS_PUBKEY_BYTES > 32usize,
    {
    }
    pub proof fn lemma_lms_sig_bytes_exact()
        ensures
            LMS_SIGNATURE_BYTES == 1292usize,
            LMS_SIGNATURE_BYTES > LMS_PUBKEY_BYTES,
    {
    }
    pub proof fn lemma_lms_typecodes_distinct()
        ensures
            LMS_SHAKE_M32_H5 != LMOTS_SHAKE_N32_W8,
            LMS_SHAKE_M32_H5 == 0x0000_000fu32,
            LMOTS_SHAKE_N32_W8 == 0x0000_000cu32,
    {
    }
    pub proof fn lemma_hss_l2_levels_two()
        ensures
            HSS_L2_LEVELS == 2u32,
            HSS_PUBKEY_BYTES == 60usize,
    {
    }
}
