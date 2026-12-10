#![forbid(unsafe_code)]
//! Pure-Rust, zero-external-dependency NIST FIPS 202 (Keccak-f[1600], SHA3-384, SHA3-512,
//! SHAKE256) and NIST SP 800-208 / IETF RFC 8554 LMS (`LMS_SHAKE_M32_H5`,
//! `LMS_SHAKE_M32_H10` + `LMOTS_SHAKE_N32_W8`) and 2-level HSS (`L = 2`) post-quantum
//! signature verification for trusted `noble-pcc`.
//!
//! Matches `verification/gpu-lower/proofs/NoblePqcLmsSem.lean` and
//! `kernels/crypto/lms_verify.nssa` bit-for-bit.
//!
//! TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.
//! - Private-constructor validated newtypes (`LmsPublicKey`, `LmsSignature`, `HssPublicKey`,
//!   `HssSignature`).
//! - `VerifiedLmsSignature` and `VerifiedHssAudit` have private fields, `Serialize` ONLY
//!   (ZERO `Deserialize`, ZERO `Default`), and are minted SOLELY by [`verify_lms_signature`]
//!   / [`verify_hss_signature`] after constant-time 256-bit Merkle root comparison (`ct_root_eq`).

use std::fmt;

use serde::{Deserialize, Serialize};

/// NIST SP 800-208 `LMS_SHAKE_M32_H5` algorithm typecode (`m = 32`, `h = 5`, `32` leaves).
pub const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;

/// NIST SP 800-208 `LMS_SHAKE_M32_H10` algorithm typecode (`m = 32`, `h = 10`, `1,024` leaves).
pub const LMS_SHAKE_M32_H10: u32 = 0x0000_0010;

/// NIST SP 800-208 `LMOTS_SHAKE_N32_W8` algorithm typecode (`n = 32`, `w = 8`, `p = 34`, `ls = 0`).
pub const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;

/// Merkle tree height `h = 5` (`2^5 = 32` leaves).
pub const LMS_TREE_HEIGHT: usize = 5;

/// Merkle tree height `h = 10` (`2^10 = 1,024` leaves).
pub const LMS_H10_TREE_HEIGHT: usize = 10;

/// Maximum number of leaves in `LMS_SHAKE_M32_H5` (`2^5 = 32`).
pub const LMS_MAX_LEAVES: u32 = 32;

/// Maximum number of leaves in `LMS_SHAKE_M32_H10` (`2^10 = 1,024`).
pub const LMS_H10_MAX_LEAVES: u32 = 1024;

/// Hash output length `n = m = 32` bytes (256 bits).
pub const LMOTS_N: usize = 32;

/// Winternitz chain count `p = 34` (`32` hash bytes + `2` checksum bytes for `w = 8, ls = 0`).
pub const LMOTS_P: usize = 34;

/// Fixed prefix byte length before the Merkle authentication path in an LMS signature:
/// `u32be(q) || u32be(lmots_type) || C[32] || y[34][32] || u32be(lms_type)` = 1132 bytes.
pub const LMS_SIG_PREFIX_BYTES: usize = 4 + 4 + 32 + LMOTS_P * 32 + 4;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` public key:
/// `u32be(lms_type) || u32be(lmots_type) || I[16] || T[1][32]` = 56 bytes (112 hex chars).
pub const LMS_PUBKEY_BYTES: usize = 56;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H5 + LMOTS_SHAKE_N32_W8` signature:
/// `u32be(q) || u32be(lmots_type) || C[32] || y[34][32] || u32be(lms_type) || path[5][32]`
/// = `4 + 4 + 32 + 1088 + 4 + 160` = 1292 bytes (2584 hex chars).
pub const LMS_SIGNATURE_BYTES: usize = 1292;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H10 + LMOTS_SHAKE_N32_W8` signature:
/// `u32be(q) || u32be(lmots_type) || C[32] || y[34][32] || u32be(lms_type) || path[10][32]`
/// = `4 + 4 + 32 + 1088 + 4 + 320` = 1452 bytes (2904 hex chars).
pub const LMS_H10_SIGNATURE_BYTES: usize = 1452;

/// RFC 8554 §6 2-level HSS hierarchy depth (`L = 2`).
pub const HSS_L2_LEVELS: u32 = 2;

/// RFC 8554 §6 2-level HSS signed-public-key count (`nsp = L - 1 = 1`).
pub const HSS_L2_NSP: u32 = 1;

/// Exact serialized byte length of an RFC 8554 §6 HSS public key:
/// `u32be(L) || pub_0[56]` = 60 bytes (120 hex chars).
pub const HSS_PUBKEY_BYTES: usize = 4 + LMS_PUBKEY_BYTES;

/// Exact serialized byte length of a 2-level `H=5` HSS signature (`1,024` total OTS leaves):
/// `u32be(nsp=1) || sig_0[1292] || pub_1[56] || sig_1[1292]` = 2644 bytes.
pub const HSS_L2_H5_SIGNATURE_BYTES: usize = 4 + LMS_SIGNATURE_BYTES + LMS_PUBKEY_BYTES + LMS_SIGNATURE_BYTES;

/// Exact serialized byte length of a 2-level `H=10` HSS signature (`1,048,576` total OTS leaves):
/// `u32be(nsp=1) || sig_0[1452] || pub_1[56] || sig_1[1452]` = 2964 bytes.
pub const HSS_L2_H10_SIGNATURE_BYTES: usize = 4 + LMS_H10_SIGNATURE_BYTES + LMS_PUBKEY_BYTES + LMS_H10_SIGNATURE_BYTES;

/// Maximum message byte length matching `NoblePqcLmsSem.lean` (`lmsVerify`).
pub const LMS_MAX_MSG_BYTES: usize = 1024;

/// Signature kind tag for CNSA 2.0 LMS-signed detached dossier approvals and release receipts.
pub const LMS_DOSSIER_APPROVAL_SIGNATURE_KIND: &str = "lms_shake_m32_h5_cnsa2";

/// Signature kind tag for CNSA 2.0 2-level HSS (`H=5`) detached dossier approvals.
pub const HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5: &str = "hss_l2_lms_shake_m32_h5_cnsa2";

/// Signature kind tag for CNSA 2.0 2-level HSS (`H=10`) detached dossier approvals.
pub const HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10: &str = "hss_l2_lms_shake_m32_h10_cnsa2";

/// Canonical domain separator for LMS-signed detached dossier approvals.
pub const LMS_APPROVAL_SIGNING_DOMAIN: &str = "noble-lms-approval/v1";

/// Canonical domain separator for LMS-signed offline release receipt envelopes.
pub const LMS_RECEIPT_SIGNING_DOMAIN: &str = "noble-lms-receipt/v1";

/// Canonical domain separator for LMS-signed content-addressed spec profile manifests.
pub const LMS_SPEC_MANIFEST_DOMAIN: &str = "noble-lms-spec-manifest/v1";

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

/// Algorithm label emitted in `VerifiedLmsSignature` for `LMS_SHAKE_M32_H5`.
pub const LMS_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";

/// Algorithm label emitted in `VerifiedLmsSignature` for `LMS_SHAKE_M32_H10`.
pub const LMS_H10_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8";

/// Algorithm label emitted in `VerifiedHssAudit` for 2-level `H=5` HSS.
pub const HSS_L2_H5_ALGORITHM_LABEL: &str = "HSS_L2(LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8)";

/// Algorithm label emitted in `VerifiedHssAudit` for 2-level `H=10` HSS.
pub const HSS_L2_H10_ALGORITHM_LABEL: &str = "HSS_L2(LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8)";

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
    pub const fn height(self) -> usize {
        match self {
            Self::H5 => LMS_TREE_HEIGHT,
            Self::H10 => LMS_H10_TREE_HEIGHT,
        }
    }

    pub const fn max_leaves(self) -> u32 {
        match self {
            Self::H5 => LMS_MAX_LEAVES,
            Self::H10 => LMS_H10_MAX_LEAVES,
        }
    }

    pub const fn lms_typecode(self) -> u32 {
        match self {
            Self::H5 => LMS_SHAKE_M32_H5,
            Self::H10 => LMS_SHAKE_M32_H10,
        }
    }

    pub const fn signature_bytes(self) -> usize {
        match self {
            Self::H5 => LMS_SIGNATURE_BYTES,
            Self::H10 => LMS_H10_SIGNATURE_BYTES,
        }
    }

    pub const fn hss_l2_signature_bytes(self) -> usize {
        match self {
            Self::H5 => HSS_L2_H5_SIGNATURE_BYTES,
            Self::H10 => HSS_L2_H10_SIGNATURE_BYTES,
        }
    }

    pub const fn algorithm_label(self) -> &'static str {
        match self {
            Self::H5 => LMS_ALGORITHM_LABEL,
            Self::H10 => LMS_H10_ALGORITHM_LABEL,
        }
    }

    pub const fn hss_l2_algorithm_label(self) -> &'static str {
        match self {
            Self::H5 => HSS_L2_H5_ALGORITHM_LABEL,
            Self::H10 => HSS_L2_H10_ALGORITHM_LABEL,
        }
    }

    pub const fn hss_approval_signature_kind(self) -> &'static str {
        match self {
            Self::H5 => HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5,
            Self::H10 => HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10,
        }
    }

    pub const fn from_lms_typecode(lms_type: u32) -> Option<Self> {
        match lms_type {
            LMS_SHAKE_M32_H5 => Some(Self::H5),
            LMS_SHAKE_M32_H10 => Some(Self::H10),
            _ => None,
        }
    }
}

const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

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

/// Canonical alias matching SP 800-208 HSS/LMS verification API signatures.
pub type PqcLmsError = LmsError;

/// Structured fail-closed error for CNSA 2.0 LMS parsing and verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsError {
    pub code: &'static str,
    pub message: String,
}

impl LmsError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for LmsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for LmsError {}

// ============================================================================
// SECTION 1: Exact NIST FIPS 202 Keccak-f[1600], SHA3-384, SHA3-512, SHAKE256
// ============================================================================

/// FIPS 202 §3.2.5 iota round constants `RC[0..23]`.
const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// Exact 24-round FIPS 202 Keccak-f[1600] permutation on 25 little-endian 64-bit lanes.
pub fn keccak_f1600(st: &mut [u64; 25]) {
    for &rc in &KECCAK_RC {
        // Theta
        let c0 = st[0] ^ st[5] ^ st[10] ^ st[15] ^ st[20];
        let c1 = st[1] ^ st[6] ^ st[11] ^ st[16] ^ st[21];
        let c2 = st[2] ^ st[7] ^ st[12] ^ st[17] ^ st[22];
        let c3 = st[3] ^ st[8] ^ st[13] ^ st[18] ^ st[23];
        let c4 = st[4] ^ st[9] ^ st[14] ^ st[19] ^ st[24];

        let d0 = c4 ^ c1.rotate_left(1);
        let d1 = c0 ^ c2.rotate_left(1);
        let d2 = c1 ^ c3.rotate_left(1);
        let d3 = c2 ^ c4.rotate_left(1);
        let d4 = c3 ^ c0.rotate_left(1);

        let t0 = st[0] ^ d0;
        let t1 = st[1] ^ d1;
        let t2 = st[2] ^ d2;
        let t3 = st[3] ^ d3;
        let t4 = st[4] ^ d4;
        let t5 = st[5] ^ d0;
        let t6 = st[6] ^ d1;
        let t7 = st[7] ^ d2;
        let t8 = st[8] ^ d3;
        let t9 = st[9] ^ d4;
        let t10 = st[10] ^ d0;
        let t11 = st[11] ^ d1;
        let t12 = st[12] ^ d2;
        let t13 = st[13] ^ d3;
        let t14 = st[14] ^ d4;
        let t15 = st[15] ^ d0;
        let t16 = st[16] ^ d1;
        let t17 = st[17] ^ d2;
        let t18 = st[18] ^ d3;
        let t19 = st[19] ^ d4;
        let t20 = st[20] ^ d0;
        let t21 = st[21] ^ d1;
        let t22 = st[22] ^ d2;
        let t23 = st[23] ^ d3;
        let t24 = st[24] ^ d4;

        // Rho + Pi
        let b0 = t0;
        let b10 = t1.rotate_left(1);
        let b20 = t2.rotate_left(62);
        let b5 = t3.rotate_left(28);
        let b15 = t4.rotate_left(27);
        let b16 = t5.rotate_left(36);
        let b1 = t6.rotate_left(44);
        let b11 = t7.rotate_left(6);
        let b21 = t8.rotate_left(55);
        let b6 = t9.rotate_left(20);
        let b7 = t10.rotate_left(3);
        let b17 = t11.rotate_left(10);
        let b2 = t12.rotate_left(43);
        let b12 = t13.rotate_left(25);
        let b22 = t14.rotate_left(39);
        let b23 = t15.rotate_left(41);
        let b8 = t16.rotate_left(45);
        let b18 = t17.rotate_left(15);
        let b3 = t18.rotate_left(21);
        let b13 = t19.rotate_left(8);
        let b14 = t20.rotate_left(18);
        let b24 = t21.rotate_left(2);
        let b9 = t22.rotate_left(61);
        let b19 = t23.rotate_left(56);
        let b4 = t24.rotate_left(14);

        // Chi + Iota
        st[0] = (b0 ^ (!b1 & b2)) ^ rc;
        st[1] = b1 ^ (!b2 & b3);
        st[2] = b2 ^ (!b3 & b4);
        st[3] = b3 ^ (!b4 & b0);
        st[4] = b4 ^ (!b0 & b1);

        st[5] = b5 ^ (!b6 & b7);
        st[6] = b6 ^ (!b7 & b8);
        st[7] = b7 ^ (!b8 & b9);
        st[8] = b8 ^ (!b9 & b5);
        st[9] = b9 ^ (!b5 & b6);

        st[10] = b10 ^ (!b11 & b12);
        st[11] = b11 ^ (!b12 & b13);
        st[12] = b12 ^ (!b13 & b14);
        st[13] = b13 ^ (!b14 & b10);
        st[14] = b14 ^ (!b10 & b11);

        st[15] = b15 ^ (!b16 & b17);
        st[16] = b16 ^ (!b17 & b18);
        st[17] = b17 ^ (!b18 & b19);
        st[18] = b18 ^ (!b19 & b15);
        st[19] = b19 ^ (!b15 & b16);

        st[20] = b20 ^ (!b21 & b22);
        st[21] = b21 ^ (!b22 & b23);
        st[22] = b22 ^ (!b23 & b24);
        st[23] = b23 ^ (!b24 & b20);
        st[24] = b24 ^ (!b20 & b21);
    }
}

#[inline]
fn xor_byte_into_state(st: &mut [u64; 25], pos: usize, b: u8) {
    let lane = pos / 8;
    let shift = ((pos % 8)).saturating_mul(8);
    st[lane] ^= u64::from(b) << shift;
}

#[inline]
fn read_byte_from_state(st: &[u64; 25], pos: usize) -> u8 {
    st[pos / 8].to_le_bytes()[pos % 8]
}

/// Exact FIPS 202 Keccak sponge (`rate` in bytes, `pad_byte` domain suffix).
fn keccak_sponge(rate: usize, pad_byte: u8, input: &[u8], output: &mut [u8]) {
    let mut st = [0u64; 25];
    let mut offset = 0usize;
    while input.len().saturating_sub(offset) >= rate {
        for i in 0..rate {
            xor_byte_into_state(&mut st, i, input[offset.saturating_add(i)]);
        }
        keccak_f1600(&mut st);
        offset = offset.saturating_add(rate);
    }
    let rem = (input.len()).saturating_sub(offset);
    for i in 0..rem {
        xor_byte_into_state(&mut st, i, input[offset.saturating_add(i)]);
    }
    xor_byte_into_state(&mut st, rem, pad_byte);
    xor_byte_into_state(&mut st, rate.saturating_sub(1), 0x80);
    keccak_f1600(&mut st);

    let mut out_off = 0usize;
    while out_off < output.len() {
        let take = (output.len()).saturating_sub(out_off).min(rate);
        for i in 0..take {
            output[out_off.saturating_add(i)] = read_byte_from_state(&st, i);
        }
        out_off = out_off.saturating_add(take);
        if out_off < output.len() {
            keccak_f1600(&mut st);
        }
    }
}

/// Exact FIPS 202 SHA3-384 (rate 104 bytes, pad `0x06`, 48-byte digest).
pub fn sha3_384(msg: &[u8]) -> [u8; 48] {
    let mut out = [0u8; 48];
    keccak_sponge(104, 0x06, msg, &mut out);
    out
}

/// Exact FIPS 202 SHA3-512 (rate 72 bytes, pad `0x06`, 64-byte digest).
pub fn sha3_512(msg: &[u8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    keccak_sponge(72, 0x06, msg, &mut out);
    out
}

/// Exact FIPS 202 SHAKE256 XOF (rate 136 bytes, pad `0x1f`, arbitrary `out.len()`).
pub fn shake256(msg: &[u8], out: &mut [u8]) {
    keccak_sponge(136, 0x1f, msg, out);
}

/// 32-byte (256-bit) SHAKE256 hash used by NIST SP 800-208 `LMS_SHAKE_M32_*`.
pub fn shake256_32(msg: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256(msg, &mut out);
    out
}

// ============================================================================
// SECTION 2: Hex & Constant-Time Helpers
// ============================================================================

/// Encode bytes as lowercase hexadecimal.
pub fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity((bytes.len()).saturating_mul(2));
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decode a strict even-length hexadecimal string (ASCII `[0-9a-fA-F]` only).
pub fn decode_hex(hex: &str) -> Result<Vec<u8>, LmsError> {
    let bytes = hex.as_bytes();
    if !bytes.len().is_multiple_of(2) {
        return Err(LmsError::new(
            E_LMS_BAD_HEX,
            format!("odd-length hex string ({} chars)", bytes.len()),
        ));
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, LmsError> {
    match b {
        b'0'..=b'9' => Ok(b.saturating_sub(b'0')),
        b'a'..=b'f' => Ok((b.saturating_sub(b'a')).saturating_add(10)),
        b'A'..=b'F' => Ok((b.saturating_sub(b'A')).saturating_add(10)),
        other => Err(LmsError::new(
            E_LMS_BAD_HEX,
            format!("invalid hex byte 0x{other:02x}"),
        )),
    }
}

/// Constant-time 256-bit Merkle root comparison via XOR-OR accumulator (no early exit).
pub fn ct_root_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0;
    for i in 0..32 {
        diff = std::hint::black_box(diff | (a[i] ^ b[i]));
    }
    std::hint::black_box(diff) == 0
}

fn read_u32_be(buf: &[u8], off: usize) -> u32 {
    u32::from_be_bytes([buf[off], buf[off.saturating_add(1)], buf[off.saturating_add(2)], buf[off.saturating_add(3)]])
}

// ============================================================================
// SECTION 3: Validated SP 800-208 LMS Newtypes & Verification Authority
// ============================================================================

/// Validated NIST SP 800-208 `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` + `LMOTS_SHAKE_N32_W8`
/// public key.
///
/// Strictly private fields; constructible ONLY via [`LmsPublicKey::from_bytes`],
/// [`LmsPublicKey::from_hex`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsPublicKey {
    tree_height: LmsTreeHeight,
    lmots_type: u32,
    tree_i: [u8; 16],
    root: [u8; 32],
}

impl LmsPublicKey {
    /// Parse and validate a 56-byte RFC 8554 / SP 800-208 `LMS_SHAKE_M32_H5` or `H10` public key.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LmsError> {
        if bytes.len() != LMS_PUBKEY_BYTES {
            return Err(LmsError::new(
                E_LMS_BAD_PUBKEY_LEN,
                format!(
                    "expected {LMS_PUBKEY_BYTES}-byte LMS public key, got {} bytes",
                    bytes.len()
                ),
            ));
        }
        let lms_type = read_u32_be(bytes, 0);
        let lmots_type = read_u32_be(bytes, 4);
        let Some(tree_height) = LmsTreeHeight::from_lms_typecode(lms_type) else {
            return Err(LmsError::new(
                E_LMS_BAD_PUBKEY_TYPE,
                format!(
                    "unsupported LMS public key typecode lms=0x{lms_type:08x}; required 0x{LMS_SHAKE_M32_H5:08x} (H5) or 0x{LMS_SHAKE_M32_H10:08x} (H10)"
                ),
            ));
        };
        if lmots_type != LMOTS_SHAKE_N32_W8 {
            return Err(LmsError::new(
                E_LMS_BAD_PUBKEY_TYPE,
                format!(
                    "unsupported LMS public key lmots=0x{lmots_type:08x}; required 0x{LMOTS_SHAKE_N32_W8:08x}"
                ),
            ));
        }
        let mut tree_i = [0u8; 16];
        tree_i.copy_from_slice(&bytes[8..24]);
        let mut root = [0u8; 32];
        root.copy_from_slice(&bytes[24..56]);
        Ok(Self {
            tree_height,
            lmots_type,
            tree_i,
            root,
        })
    }

    /// Parse and validate a 112-char hexadecimal `LMS_SHAKE_M32_H5` / `H10` public key.
    pub fn from_hex(hex: &str) -> Result<Self, LmsError> {
        let raw = decode_hex(hex.trim())?;
        Self::from_bytes(&raw)
    }

    pub fn tree_height(&self) -> LmsTreeHeight {
        self.tree_height
    }

    pub fn lms_type(&self) -> u32 {
        self.tree_height.lms_typecode()
    }

    pub fn lmots_type(&self) -> u32 {
        self.lmots_type
    }

    pub fn tree_i(&self) -> &[u8; 16] {
        &self.tree_i
    }

    pub fn root(&self) -> &[u8; 32] {
        &self.root
    }

    pub fn to_bytes(&self) -> [u8; LMS_PUBKEY_BYTES] {
        let mut out = [0u8; LMS_PUBKEY_BYTES];
        out[0..4].copy_from_slice(&self.lms_type().to_be_bytes());
        out[4..8].copy_from_slice(&self.lmots_type.to_be_bytes());
        out[8..24].copy_from_slice(&self.tree_i);
        out[24..56].copy_from_slice(&self.root);
        out
    }

    pub fn to_hex(&self) -> String {
        encode_hex(&self.to_bytes())
    }

    pub fn pubkey_blake3(&self) -> [u8; 32] {
        *blake3::hash(&self.to_bytes()).as_bytes()
    }
}

/// Exact fixed-size Merkle authentication path matching [`LmsTreeHeight`].
#[derive(Clone, Debug, PartialEq, Eq)]
enum LmsAuthPath {
    H5([[u8; 32]; LMS_TREE_HEIGHT]),
    H10([[u8; 32]; LMS_H10_TREE_HEIGHT]),
}

impl LmsAuthPath {
    fn as_slice(&self) -> &[[u8; 32]] {
        match self {
            Self::H5(p) => p,
            Self::H10(p) => p,
        }
    }

    const fn tree_height(&self) -> LmsTreeHeight {
        match self {
            Self::H5(_) => LmsTreeHeight::H5,
            Self::H10(_) => LmsTreeHeight::H10,
        }
    }
}

/// Validated NIST SP 800-208 `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` + `LMOTS_SHAKE_N32_W8`
/// signature.
///
/// Strictly private fields; validates exact wire layout (`1292` B for `H5`, `1452` B for `H10`),
/// typecodes, and leaf index `q < 2^H` upon construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsSignature {
    q: u32,
    lmots_type: u32,
    c: [u8; 32],
    y: [[u8; 32]; LMOTS_P],
    path: LmsAuthPath,
}

impl LmsSignature {
    /// Parse and validate an RFC 8554 / SP 800-208 `LMS_SHAKE_M32_H5` or `H10` signature.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LmsError> {
        if bytes.len() < LMS_SIG_PREFIX_BYTES {
            return Err(LmsError::new(
                E_LMS_BAD_SIG_LEN,
                format!(
                    "truncated LMS signature ({} bytes < minimum prefix {LMS_SIG_PREFIX_BYTES})",
                    bytes.len()
                ),
            ));
        }
        let q = read_u32_be(bytes, 0);
        let lmots_type = read_u32_be(bytes, 4);
        let lms_type = read_u32_be(bytes, 1128);
        let Some(tree_height) = LmsTreeHeight::from_lms_typecode(lms_type) else {
            return Err(LmsError::new(
                E_LMS_BAD_SIG_TYPE,
                format!(
                    "unsupported LMS signature typecode lms=0x{lms_type:08x}; required 0x{LMS_SHAKE_M32_H5:08x} (H5) or 0x{LMS_SHAKE_M32_H10:08x} (H10)"
                ),
            ));
        };
        if lmots_type != LMOTS_SHAKE_N32_W8 {
            return Err(LmsError::new(
                E_LMS_BAD_SIG_TYPE,
                format!(
                    "unsupported LMS signature lmots=0x{lmots_type:08x}; required 0x{LMOTS_SHAKE_N32_W8:08x}"
                ),
            ));
        }
        let expected_len = tree_height.signature_bytes();
        if bytes.len() != expected_len {
            return Err(LmsError::new(
                E_LMS_BAD_SIG_LEN,
                format!(
                    "expected {expected_len}-byte LMS signature for {:?}, got {} bytes",
                    tree_height,
                    bytes.len()
                ),
            ));
        }
        let max_leaves = tree_height.max_leaves();
        if q >= max_leaves {
            return Err(LmsError::new(
                E_LMS_OOB_LEAF,
                format!("LMS leaf index q={q} out of bounds (must be < {max_leaves})"),
            ));
        }
        let mut c = [0u8; 32];
        c.copy_from_slice(&bytes[8..40]);
        let mut y = [[0u8; 32]; LMOTS_P];
        for (i, slot) in y.iter_mut().enumerate() {
            let start = usize::saturating_add(40, i.saturating_mul(32));
            slot.copy_from_slice(&bytes[start..start.saturating_add(32)]);
        }
        let path = match tree_height {
            LmsTreeHeight::H5 => {
                let mut arr = [[0u8; 32]; LMS_TREE_HEIGHT];
                for (k, slot) in arr.iter_mut().enumerate() {
                    let start = usize::saturating_add(LMS_SIG_PREFIX_BYTES, k.saturating_mul(32));
                    slot.copy_from_slice(&bytes[start..start.saturating_add(32)]);
                }
                LmsAuthPath::H5(arr)
            }
            LmsTreeHeight::H10 => {
                let mut arr = [[0u8; 32]; LMS_H10_TREE_HEIGHT];
                for (k, slot) in arr.iter_mut().enumerate() {
                    let start = usize::saturating_add(LMS_SIG_PREFIX_BYTES, k.saturating_mul(32));
                    slot.copy_from_slice(&bytes[start..start.saturating_add(32)]);
                }
                LmsAuthPath::H10(arr)
            }
        };
        Ok(Self {
            q,
            lmots_type,
            c,
            y,
            path,
        })
    }

    /// Parse and validate a hexadecimal `LMS_SHAKE_M32_H5` / `H10` signature.
    pub fn from_hex(hex: &str) -> Result<Self, LmsError> {
        let raw = decode_hex(hex.trim())?;
        Self::from_bytes(&raw)
    }

    pub fn tree_height(&self) -> LmsTreeHeight {
        self.path.tree_height()
    }

    pub fn q(&self) -> u32 {
        self.q
    }

    pub fn lmots_type(&self) -> u32 {
        self.lmots_type
    }

    pub fn c(&self) -> &[u8; 32] {
        &self.c
    }

    pub fn y(&self) -> &[[u8; 32]; LMOTS_P] {
        &self.y
    }

    pub fn lms_type(&self) -> u32 {
        self.path.tree_height().lms_typecode()
    }

    pub fn path(&self) -> &[[u8; 32]] {
        self.path.as_slice()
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
        for pk in self.path.as_slice() {
            out.extend_from_slice(pk);
        }
        out
    }

    pub fn to_hex(&self) -> String {
        encode_hex(&self.to_bytes())
    }
}

/// Sealed cryptographic witness proving that an `LMS_SHAKE_M32_H5` + `LMOTS_SHAKE_N32_W8`
/// signature verified against a specific [`LmsPublicKey`] and message.
///
/// - Strictly PRIVATE fields
/// - `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**)
/// - Minted SOLELY by [`verify_lms_signature`] after constant-time 256-bit Merkle root equality.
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
    pub fn algorithm(&self) -> &str {
        &self.algorithm
    }

    pub fn lms_type(&self) -> u32 {
        self.lms_type
    }

    pub fn lmots_type(&self) -> u32 {
        self.lmots_type
    }

    pub fn leaf_index_q(&self) -> u32 {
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

/// Single LM-OTS chain step: `SHAKE256_32(I || u32be(q) || u16be(i) || u8(j) || tmp)`.
fn lmots_chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = j;
    buf[23..55].copy_from_slice(tmp);
    shake256_32(&buf)
}

/// Winternitz checksum `Q || u16be(sum_{k=0..31}(255 - Q[k]))` for `LMOTS_SHAKE_N32_W8` (`ls = 0`).
fn lmots_q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
    let mut sum: u16 = 0;
    for &b in q_hash {
        sum = sum.saturating_add(u16::saturating_sub(255, u16::from(b)));
    }
    let mut out = [0u8; LMOTS_P];
    out[0..32].copy_from_slice(q_hash);
    out[32..34].copy_from_slice(&sum.to_be_bytes());
    out
}

/// Compute `Kc = SHAKE256_32(I || u32be(q) || D_PBLC || z[0] || ... || z[33])`.
fn lmots_derive_kc(tree_i: &[u8; 16], q_be: &[u8; 4], zs: &[[u8; 32]; LMOTS_P]) -> [u8; 32] {
    let mut buf = [0u8; 16 + 4 + 2 + LMOTS_P * 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&D_PBLC);
    for (idx, z) in zs.iter().enumerate() {
        let start = usize::saturating_add(22, idx.saturating_mul(32));
        buf[start..start.saturating_add(32)].copy_from_slice(z);
    }
    shake256_32(&buf)
}

/// Compute `leaf = SHAKE256_32(I || u32be(2^H + q) || D_LEAF || Kc)`.
fn lms_leaf_hash(tree_i: &[u8; 16], height: LmsTreeHeight, q: u32, kc: &[u8; 32]) -> [u8; 32] {
    let node_num = height.max_leaves().saturating_add(q);
    let mut buf = [0u8; 16 + 4 + 2 + 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&node_num.to_be_bytes());
    buf[20..22].copy_from_slice(&D_LEAF);
    buf[22..54].copy_from_slice(kc);
    shake256_32(&buf)
}

/// Compute `internal = SHAKE256_32(I || u32be(r) || D_INTR || left || right)`.
fn lms_internal_hash(tree_i: &[u8; 16], r: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 16 + 4 + 2 + 32 + 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&r.to_be_bytes());
    buf[20..22].copy_from_slice(&D_INTR);
    buf[22..54].copy_from_slice(left);
    buf[54..86].copy_from_slice(right);
    shake256_32(&buf)
}

/// Compute candidate Merkle root `Tc` from `(tree_i, sig, msg)`.
fn lms_compute_root(tree_i: &[u8; 16], sig: &LmsSignature, msg: &[u8]) -> [u8; 32] {
    let LmsSignature {
        q,
        lmots_type: _,
        ref c,
        ref y,
        ref path,
    } = *sig;

    let height = path.tree_height();
    let q_be = q.to_be_bytes();

    // Q = SHAKE256_32(I || u32be(q) || D_MESG || C || msg)
    let mut q_in = Vec::with_capacity(usize::saturating_add(16 + 4 + 2 + 32, msg.len()));
    q_in.extend_from_slice(tree_i);
    q_in.extend_from_slice(&q_be);
    q_in.extend_from_slice(&D_MESG);
    q_in.extend_from_slice(c);
    q_in.extend_from_slice(msg);
    let q_hash = shake256_32(&q_in);
    let q_cksm = lmots_q_with_cksm(&q_hash);

    // Recover 34 LM-OTS chain endpoints z[0..33]
    let mut zs = [[0u8; 32]; LMOTS_P];
    for (i, i_u16) in (0..LMOTS_P).zip(0u16..) {
        let a = q_cksm[i];
        let mut tmp = y[i];
        let mut j = a;
        while j < 255 {
            tmp = lmots_chain_step(tree_i, &q_be, i_u16, j, &tmp);
            j = j.saturating_add(1);
        }
        zs[i] = tmp;
    }

    let kc = lmots_derive_kc(tree_i, &q_be, &zs);
    let mut node_num = height.max_leaves().saturating_add(q);
    let mut cur = lms_leaf_hash(tree_i, height, q, &kc);

    for sibling in path.as_slice() {
        let is_odd = (node_num & 1) == 1;
        node_num >>= 1;
        cur = if is_odd {
            lms_internal_hash(tree_i, node_num, sibling, &cur)
        } else {
            lms_internal_hash(tree_i, node_num, &cur, sibling)
        };
    }
    cur
}

/// Strictly read-only NIST SP 800-208 / RFC 8554 `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` +
/// `LMOTS_SHAKE_N32_W8` signature verifier.
///
/// Performs constant-time 256-bit Merkle root comparison via [`ct_root_eq`]. Mints
/// [`VerifiedLmsSignature`] ONLY when all typecodes, bounds, and the Merkle root match.
pub fn verify_lms_signature(
    pubkey: &LmsPublicKey,
    sig: &LmsSignature,
    msg: &[u8],
) -> Result<VerifiedLmsSignature, LmsError> {
    let LmsPublicKey {
        tree_height,
        lmots_type: pub_lmots_type,
        ref tree_i,
        ref root,
    } = *pubkey;

    if msg.len() > LMS_MAX_MSG_BYTES {
        return Err(LmsError::new(
            E_LMS_MSG_TOO_LONG,
            format!(
                "message length {} exceeds LMS_MAX_MSG_BYTES ({LMS_MAX_MSG_BYTES})",
                msg.len()
            ),
        ));
    }
    if pub_lmots_type != LMOTS_SHAKE_N32_W8 {
        return Err(LmsError::new(
            E_LMS_BAD_PUBKEY_TYPE,
            "public key lmots_type disagrees with LMOTS_SHAKE_N32_W8",
        ));
    }
    if sig.lmots_type() != LMOTS_SHAKE_N32_W8 || sig.tree_height() != tree_height {
        return Err(LmsError::new(
            E_LMS_BAD_SIG_TYPE,
            format!(
                "signature typecodes (lmots=0x{:08x}, lms=0x{:08x}) disagree with public key {:?}",
                sig.lmots_type(),
                sig.lms_type(),
                tree_height
            ),
        ));
    }
    let max_leaves = tree_height.max_leaves();
    if sig.q() >= max_leaves {
        return Err(LmsError::new(
            E_LMS_OOB_LEAF,
            format!("LMS leaf index q={} out of bounds (< {max_leaves})", sig.q()),
        ));
    }

    let computed_root = lms_compute_root(tree_i, sig, msg);
    if !ct_root_eq(&computed_root, root) {
        return Err(LmsError::new(
            E_LMS_ROOT_MISMATCH,
            "computed LMS Merkle root disagrees with public key root T[1]",
        ));
    }

    let pubkey_blake3 = blake3::Hash::from_bytes(pubkey.pubkey_blake3())
        .to_hex()
        .to_string();
    let message_blake3 = blake3::hash(msg).to_hex().to_string();
    let signature_blake3 = blake3::hash(&sig.to_bytes()).to_hex().to_string();

    Ok(VerifiedLmsSignature {
        algorithm: tree_height.algorithm_label().to_string(),
        lms_type: tree_height.lms_typecode(),
        lmots_type: pub_lmots_type,
        leaf_index_q: sig.q(),
        tree_i_hex: encode_hex(tree_i),
        root_hex: encode_hex(root),
        pubkey_blake3,
        message_blake3,
        signature_blake3,
    })
}

// ============================================================================
// SECTION 3B: NIST SP 800-208 / RFC 8554 2-Level HSS (`L = 2`) Verification
// ============================================================================

/// Validated RFC 8554 §6 2-level HSS (`L = 2`) root public key (`u32be(2) || top_pk[56]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HssPublicKey {
    levels: u32,
    top_pk: LmsPublicKey,
}

impl HssPublicKey {
    /// Parse a 60-byte RFC 8554 §6 2-level HSS public key (`u32be(L=2) || pub_0[56]`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PqcLmsError> {
        if bytes.len() != HSS_PUBKEY_BYTES {
            return Err(LmsError::new(
                E_HSS_BAD_PUBKEY_LEN,
                format!(
                    "expected {HSS_PUBKEY_BYTES}-byte HSS public key, got {} bytes",
                    bytes.len()
                ),
            ));
        }
        let levels = read_u32_be(bytes, 0);
        if levels != HSS_L2_LEVELS {
            return Err(LmsError::new(
                E_HSS_BAD_LEVELS,
                format!("unsupported HSS hierarchy levels={levels}; required L={HSS_L2_LEVELS}"),
            ));
        }
        let top_pk = LmsPublicKey::from_bytes(&bytes[4..HSS_PUBKEY_BYTES])?;
        Ok(Self { levels, top_pk })
    }

    /// Parse a 120-char hexadecimal RFC 8554 §6 2-level HSS public key.
    pub fn from_hex(hex: &str) -> Result<Self, PqcLmsError> {
        let raw = decode_hex(hex.trim())?;
        Self::from_bytes(&raw)
    }

    /// Construct a validated 2-level HSS public key from a validated top-level [`LmsPublicKey`].
    pub fn from_top_lms_pubkey(top_pk: LmsPublicKey) -> Self {
        Self {
            levels: HSS_L2_LEVELS,
            top_pk,
        }
    }

    pub fn levels(&self) -> u32 {
        self.levels
    }

    pub fn top_pk(&self) -> &LmsPublicKey {
        &self.top_pk
    }

    pub fn tree_height(&self) -> LmsTreeHeight {
        self.top_pk.tree_height()
    }

    pub fn to_bytes(&self) -> [u8; HSS_PUBKEY_BYTES] {
        let mut out = [0u8; HSS_PUBKEY_BYTES];
        out[0..4].copy_from_slice(&self.levels.to_be_bytes());
        out[4..HSS_PUBKEY_BYTES].copy_from_slice(&self.top_pk.to_bytes());
        out
    }

    pub fn to_hex(&self) -> String {
        encode_hex(&self.to_bytes())
    }

    pub fn pubkey_blake3(&self) -> [u8; 32] {
        *blake3::hash(&self.to_bytes()).as_bytes()
    }
}

/// Validated RFC 8554 §6 2-level HSS signature:
/// `u32be(nsp=1) || sig_0 (root LMS sig over pub_1) || pub_1[56] || sig_1 (child LMS sig over msg)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HssSignature {
    nsp: u32,
    signed_pub_key_sig: LmsSignature,
    child_pk: LmsPublicKey,
    msg_sig: LmsSignature,
}

impl HssSignature {
    /// Parse a validated RFC 8554 §6 2-level HSS signature wire buffer (`2644` B for `H5`, `2964` B for `H10`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PqcLmsError> {
        let min_prefix = usize::saturating_add(4, LMS_SIG_PREFIX_BYTES);
        if bytes.len() < min_prefix {
            return Err(LmsError::new(
                E_HSS_BAD_SIG_LEN,
                format!("truncated HSS signature ({} bytes < {min_prefix})", bytes.len()),
            ));
        }
        let nsp = read_u32_be(bytes, 0);
        if nsp != HSS_L2_NSP {
            return Err(LmsError::new(
                E_HSS_BAD_NSP,
                format!("unsupported HSS nsp={nsp}; required nsp={HSS_L2_NSP} for L={HSS_L2_LEVELS}"),
            ));
        }
        let sig0_lms_type = read_u32_be(bytes, usize::saturating_add(4, 1128));
        let Some(top_height) = LmsTreeHeight::from_lms_typecode(sig0_lms_type) else {
            return Err(LmsError::new(
                E_LMS_BAD_SIG_TYPE,
                format!("unsupported HSS level-0 lms_type=0x{sig0_lms_type:08x}"),
            ));
        };
        let sig0_end = usize::saturating_add(4, top_height.signature_bytes());
        let child_pk_end = usize::saturating_add(sig0_end, LMS_PUBKEY_BYTES);
        if bytes.len() < child_pk_end {
            return Err(LmsError::new(
                E_HSS_BAD_SIG_LEN,
                format!(
                    "truncated HSS signature ({} bytes < {child_pk_end} for {:?})",
                    bytes.len(),
                    top_height
                ),
            ));
        }
        let signed_pub_key_sig = LmsSignature::from_bytes(&bytes[4..sig0_end])?;
        let child_pk = LmsPublicKey::from_bytes(&bytes[sig0_end..child_pk_end])?;
        let msg_sig = LmsSignature::from_bytes(&bytes[child_pk_end..])?;
        Ok(Self {
            nsp,
            signed_pub_key_sig,
            child_pk,
            msg_sig,
        })
    }

    /// Parse a hexadecimal RFC 8554 §6 2-level HSS signature.
    pub fn from_hex(hex: &str) -> Result<Self, PqcLmsError> {
        let raw = decode_hex(hex.trim())?;
        Self::from_bytes(&raw)
    }

    /// Construct a validated 2-level HSS signature from its three authenticated LMS parts.
    pub fn from_parts(
        signed_pub_key_sig: LmsSignature,
        child_pk: LmsPublicKey,
        msg_sig: LmsSignature,
    ) -> Result<Self, PqcLmsError> {
        let h = signed_pub_key_sig.tree_height();
        if child_pk.tree_height() != h || msg_sig.tree_height() != h {
            return Err(LmsError::new(
                E_HSS_HEIGHT_MISMATCH,
                format!(
                    "HSS signature component height mismatch: sig_0={:?}, child_pk={:?}, msg_sig={:?}",
                    h,
                    child_pk.tree_height(),
                    msg_sig.tree_height()
                ),
            ));
        }
        Ok(Self {
            nsp: HSS_L2_NSP,
            signed_pub_key_sig,
            child_pk,
            msg_sig,
        })
    }

    pub fn nsp(&self) -> u32 {
        self.nsp
    }

    pub fn signed_pub_key_sig(&self) -> &LmsSignature {
        &self.signed_pub_key_sig
    }

    pub fn child_pk(&self) -> &LmsPublicKey {
        &self.child_pk
    }

    pub fn msg_sig(&self) -> &LmsSignature {
        &self.msg_sig
    }

    pub fn tree_height(&self) -> LmsTreeHeight {
        self.signed_pub_key_sig.tree_height()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let sig0 = self.signed_pub_key_sig.to_bytes();
        let pk1 = self.child_pk.to_bytes();
        let sig1 = self.msg_sig.to_bytes();
        let cap = usize::saturating_add(
            4,
            usize::saturating_add(sig0.len(), usize::saturating_add(pk1.len(), sig1.len())),
        );
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(&self.nsp.to_be_bytes());
        out.extend_from_slice(&sig0);
        out.extend_from_slice(&pk1);
        out.extend_from_slice(&sig1);
        out
    }

    pub fn to_hex(&self) -> String {
        encode_hex(&self.to_bytes())
    }
}

/// Sealed cryptographic audit token proving that a 2-level SP 800-208 HSS signature
/// verified end-to-end against a specific [`HssPublicKey`] and message.
///
/// - Strictly PRIVATE fields
/// - `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**)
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

    pub fn levels(&self) -> u32 {
        self.levels
    }

    pub fn tree_height(&self) -> LmsTreeHeight {
        self.tree_height
    }

    pub fn level0_leaf_q(&self) -> u32 {
        self.level0_leaf_q
    }

    pub fn level1_leaf_q(&self) -> u32 {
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

    pub fn level0_verification(&self) -> &VerifiedLmsSignature {
        &self.level0_verification
    }

    pub fn level1_verification(&self) -> &VerifiedLmsSignature {
        &self.level1_verification
    }
}

/// Strictly read-only NIST SP 800-208 / RFC 8554 2-level HSS (`L = 2`) verifier.
///
/// Checks:
/// 1. `root_pk.levels == 2`, `sig.nsp == 1`, exact tree-height & algorithm typecodes (`H5` or `H10`),
/// 2. `verify_lms_signature(&root_pk.top_pk, &sig.signed_pub_key_sig, &child_pk_wire_bytes)`,
/// 3. `verify_lms_signature(&sig.child_pk, &sig.msg_sig, msg)`,
/// and mints [`VerifiedHssAudit`] ONLY if both LMS verifications pass constant-time root checks.
pub fn verify_hss_signature(
    root_pk: &HssPublicKey,
    msg: &[u8],
    sig: &HssSignature,
) -> Result<VerifiedHssAudit, PqcLmsError> {
    let HssPublicKey { levels, ref top_pk } = *root_pk;
    let HssSignature {
        nsp,
        ref signed_pub_key_sig,
        ref child_pk,
        ref msg_sig,
    } = *sig;

    if levels != HSS_L2_LEVELS {
        return Err(LmsError::new(
            E_HSS_BAD_LEVELS,
            format!("expected HSS levels={HSS_L2_LEVELS}, got {levels}"),
        ));
    }
    if nsp != HSS_L2_NSP {
        return Err(LmsError::new(
            E_HSS_BAD_NSP,
            format!("expected HSS nsp={HSS_L2_NSP}, got {nsp}"),
        ));
    }
    let height = top_pk.tree_height();
    if signed_pub_key_sig.tree_height() != height
        || child_pk.tree_height() != height
        || msg_sig.tree_height() != height
    {
        return Err(LmsError::new(
            E_HSS_HEIGHT_MISMATCH,
            format!(
                "HSS tree height mismatch: root={:?}, sig_0={:?}, child_pk={:?}, msg_sig={:?}",
                height,
                signed_pub_key_sig.tree_height(),
                child_pk.tree_height(),
                msg_sig.tree_height()
            ),
        ));
    }

    let child_pk_wire = child_pk.to_bytes();
    let level0_verification = verify_lms_signature(top_pk, signed_pub_key_sig, &child_pk_wire)?;
    let level1_verification = verify_lms_signature(child_pk, msg_sig, msg)?;

    let root_pubkey_blake3 = blake3::Hash::from_bytes(root_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    let child_pubkey_blake3 = blake3::Hash::from_bytes(child_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    let message_blake3 = blake3::hash(msg).to_hex().to_string();
    let signature_blake3 = blake3::hash(&sig.to_bytes()).to_hex().to_string();

    Ok(VerifiedHssAudit {
        algorithm: height.hss_l2_algorithm_label().to_string(),
        levels,
        tree_height: height,
        level0_leaf_q: signed_pub_key_sig.q(),
        level1_leaf_q: msg_sig.q(),
        root_pubkey_blake3,
        child_pubkey_blake3,
        message_blake3,
        signature_blake3,
        level0_verification,
        level1_verification,
    })
}

// ============================================================================
// SECTION 4: Canonical Domain-Separated Signing Messages
// ============================================================================

/// Build the canonical domain-separated signing message (`noble-lms-approval/v1`) for
/// an LMS-signed detached spec dossier approval.
pub fn canonical_approval_signing_message(
    dossier_blake3: &[u8; 32],
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    approved_by: &str,
    approved_at_utc: &str,
) -> Result<Vec<u8>, LmsError> {
    let approved_by_len = u32::try_from(approved_by.len()).map_err(|_| {
        LmsError::new(
            E_LMS_MSG_TOO_LONG,
            format!(
                "approved_by length {} exceeds u32::MAX",
                approved_by.len()
            ),
        )
    })?;
    let approved_at_len = u32::try_from(approved_at_utc.len()).map_err(|_| {
        LmsError::new(
            E_LMS_MSG_TOO_LONG,
            format!(
                "approved_at_utc length {} exceeds u32::MAX",
                approved_at_utc.len()
            ),
        )
    })?;
    let mut out = Vec::with_capacity(
        ((((((LMS_APPROVAL_SIGNING_DOMAIN.len()).saturating_add(1)).saturating_add(128)).saturating_add(4)).saturating_add(approved_by.len())).saturating_add(4)).saturating_add(approved_at_utc.len()),
    );
    out.extend_from_slice(LMS_APPROVAL_SIGNING_DOMAIN.as_bytes());
    out.push(0u8);
    out.extend_from_slice(dossier_blake3);
    out.extend_from_slice(spec_id);
    out.extend_from_slice(contract_id);
    out.extend_from_slice(abi_id);
    out.extend_from_slice(&approved_by_len.to_be_bytes());
    out.extend_from_slice(approved_by.as_bytes());
    out.extend_from_slice(&approved_at_len.to_be_bytes());
    out.extend_from_slice(approved_at_utc.as_bytes());
    Ok(out)
}

/// Build the canonical domain-separated signing message (`noble-lms-receipt/v1`) for
/// an LMS-signed offline release receipt envelope.
pub fn canonical_receipt_signing_message(
    receipt_blake3: &[u8; 32],
    artifact_blake3: &[u8; 32],
    claim_id: &[u8; 32],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(((LMS_RECEIPT_SIGNING_DOMAIN.len()).saturating_add(1)).saturating_add(96));
    out.extend_from_slice(LMS_RECEIPT_SIGNING_DOMAIN.as_bytes());
    out.push(0u8);
    out.extend_from_slice(receipt_blake3);
    out.extend_from_slice(artifact_blake3);
    out.extend_from_slice(claim_id);
    out
}

/// Build the canonical domain-separated signing message (`noble-lms-spec-manifest/v1`) for
/// an LMS-signed content-addressed spec profile manifest.
pub fn canonical_spec_manifest_signing_message(
    manifest_blake3: &[u8; 32],
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(((LMS_SPEC_MANIFEST_DOMAIN.len()).saturating_add(1)).saturating_add(128));
    out.extend_from_slice(LMS_SPEC_MANIFEST_DOMAIN.as_bytes());
    out.push(0u8);
    out.extend_from_slice(manifest_blake3);
    out.extend_from_slice(spec_id);
    out.extend_from_slice(contract_id);
    out.extend_from_slice(abi_id);
    out
}

// ============================================================================
// SECTION 5: Deterministic Test/Tooling LMS Keypair & Signing Helper
// ============================================================================

/// Error code for attempting to reuse an already-consumed one-time LM-OTS leaf.
#[cfg(test)]
pub const E_LMS_LEAF_ALREADY_USED: &str = "E_LMS_LEAF_ALREADY_USED";

/// Deterministic test-only helper holding an `LMS_SHAKE_M32_H5` Merkle tree keypair.
///
/// Strictly `#[cfg(test)]` so production `noble-pcc` is verification-only (zero private-key
/// signing code compiled into release builds) and tracks consumed leaves via `used_leaves`
/// so one-time LM-OTS leaves can never be reused.
#[cfg(test)]
#[derive(Debug)]
pub struct LmsKeypair {
    tree_i: [u8; 16],
    seed: [u8; 32],
    /// 1-indexed Merkle tree nodes `T[1..63]` (`nodes[0]` unused, `nodes[1]` = root,
    /// `nodes[32..64]` = leaves `q = 0..31`).
    nodes: [[u8; 32]; 64],
    /// Irreversible bitmask of consumed one-time leaves (`bit q == 1` => leaf `q` spent).
    used_leaves: u32,
}

#[cfg(test)]
impl LmsKeypair {
    /// Derive a deterministic 32-leaf `LMS_SHAKE_M32_H5` keypair from `(tree_i, seed)`.
    pub fn from_seed_deterministic(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut zs = [[0u8; 32]; LMOTS_P];
            for (i, z_slot) in zs.iter_mut().enumerate() {
                let mut tmp = Self::derive_ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0..255u8 {
                    tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                *z_slot = tmp;
            }
            let kc = lmots_derive_kc(&tree_i, &q_be, &zs);
            nodes[(LMS_MAX_LEAVES + q) as usize] =
                lms_leaf_hash(&tree_i, LmsTreeHeight::H5, q, &kc);
        }
        for r in (1..LMS_MAX_LEAVES as usize).rev() {
            nodes[r] = lms_internal_hash(&tree_i, r as u32, &nodes[2 * r], &nodes[2 * r + 1]);
        }
        Self {
            tree_i,
            seed,
            nodes,
            used_leaves: 0,
        }
    }

    /// RFC 8554 Appendix A deterministic OTS secret derivation:
    /// `SHAKE256_32(I || u32be(q) || u16be(i) || 0xff || SEED)`.
    fn derive_ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    /// Return the validated [`LmsPublicKey`] for this keypair.
    pub fn public_key(&self) -> LmsPublicKey {
        LmsPublicKey {
            tree_height: LmsTreeHeight::H5,
            lmots_type: LMOTS_SHAKE_N32_W8,
            tree_i: self.tree_i,
            root: self.nodes[1],
        }
    }

    /// Sign `msg` with one-time leaf index `q < 32` and randomizer `c` (test-only helper).
    ///
    /// Irreversibly marks leaf `q` consumed and refuses reuse with [`E_LMS_LEAF_ALREADY_USED`].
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
        let mut q_in = Vec::with_capacity(16 + 4 + 2 + 32 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = lmots_q_with_cksm(&q_hash);

        let mut y = [[0u8; 32]; LMOTS_P];
        for i in 0..LMOTS_P {
            let a = q_cksm[i];
            let mut tmp = Self::derive_ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = lmots_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            y[i] = tmp;
        }

        let mut path = [[0u8; 32]; LMS_TREE_HEIGHT];
        let mut node_num = (LMS_MAX_LEAVES + q) as usize;
        for slot in &mut path {
            let sibling_idx = node_num ^ 1;
            *slot = self.nodes[sibling_idx];
            node_num >>= 1;
        }

        Ok(LmsSignature {
            q,
            lmots_type: LMOTS_SHAKE_N32_W8,
            c,
            y,
            path: LmsAuthPath::H5(path),
        })
    }
}

/// Test-only height-parameterized (`H5` or `H10`) LMS signer for HSS verification unit tests.
#[cfg(test)]
struct TestHeightLmsKeypair {
    height: LmsTreeHeight,
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

#[cfg(test)]
impl TestHeightLmsKeypair {
    /// Build a Merkle tree where `active_leaves` have real RFC 8554 Appendix A LM-OTS
    /// endpoints and any remaining unexercised leaves use deterministic leaf commitments
    /// (keeps `H=10` debug-mode unit tests fast while preserving exact RFC 8554 Merkle paths).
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
                        tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                    }
                    *z_slot = tmp;
                }
                lmots_derive_kc(&tree_i, &q_be, &zs)
            } else {
                let mut tag = [0u8; 52];
                tag[0..16].copy_from_slice(&tree_i);
                tag[16..20].copy_from_slice(&q.to_be_bytes());
                tag[20..52].copy_from_slice(&seed);
                shake256_32(&tag)
            };
            nodes[(max_leaves + q) as usize] = lms_leaf_hash(&tree_i, height, q, &kc);
        }
        for r in (1..max_leaves as usize).rev() {
            nodes[r] = lms_internal_hash(&tree_i, r as u32, &nodes[2 * r], &nodes[2 * r + 1]);
        }
        Self {
            height,
            tree_i,
            seed,
            nodes,
        }
    }

    fn public_key(&self) -> LmsPublicKey {
        LmsPublicKey {
            tree_height: self.height,
            lmots_type: LMOTS_SHAKE_N32_W8,
            tree_i: self.tree_i,
            root: self.nodes[1],
        }
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        assert!(q < self.height.max_leaves());
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(16 + 4 + 2 + 32 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = lmots_q_with_cksm(&q_hash);

        let mut y = [[0u8; 32]; LMOTS_P];
        for i in 0..LMOTS_P {
            let a = q_cksm[i];
            let mut tmp = LmsKeypair::derive_ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = lmots_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            y[i] = tmp;
        }

        let mut node_num = (self.height.max_leaves() + q) as usize;
        let path = match self.height {
            LmsTreeHeight::H5 => {
                let mut arr = [[0u8; 32]; LMS_TREE_HEIGHT];
                for slot in &mut arr {
                    *slot = self.nodes[node_num ^ 1];
                    node_num >>= 1;
                }
                LmsAuthPath::H5(arr)
            }
            LmsTreeHeight::H10 => {
                let mut arr = [[0u8; 32]; LMS_H10_TREE_HEIGHT];
                for slot in &mut arr {
                    *slot = self.nodes[node_num ^ 1];
                    node_num >>= 1;
                }
                LmsAuthPath::H10(arr)
            }
        };
        LmsSignature {
            q,
            lmots_type: LMOTS_SHAKE_N32_W8,
            c,
            y,
            path,
        }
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
        // Multi-block SHA3-512 (200 bytes of 0xab)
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

        // Verify all 32 leaves q = 0..31 roundtrip through wire bytes & hex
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

        // One-time leaf reuse MUST fail closed with E_LMS_LEAF_ALREADY_USED
        let reuse_err = kp
            .sign_lms_message_for_key(17, [0x42u8; 32], b"reused leaf must fail")
            .unwrap_err();
        assert_eq!(reuse_err.code, E_LMS_LEAF_ALREADY_USED);

        // Adversarial 1-bit tamper kill suite on fresh tree leaf q = 17
        let mut kp_tamper = LmsKeypair::from_seed_deterministic(
            tree_i,
            *blake3::hash(b"noble-pqc-lms-unit-test-tamper-seed/v1").as_bytes(),
        );
        let pubkey = kp_tamper.public_key();
        let base_msg = b"CNSA 2.0 Verified Firmware Release Payload".to_vec();
        let base_c = [0x42u8; 32];
        let base_sig = kp_tamper
            .sign_lms_message_for_key(17, base_c, &base_msg)
            .expect("sign leaf 17");
        let base_sig_bytes = base_sig.to_bytes();
        let base_pub_bytes = pubkey.to_bytes();

        // 1. 1-bit tamper in message
        let mut bad_msg = base_msg.clone();
        bad_msg[0] ^= 0x01;
        let err = verify_lms_signature(&pubkey, &base_sig, &bad_msg).unwrap_err();
        assert_eq!(err.code, E_LMS_ROOT_MISMATCH);

        // 2. 1-bit tamper in randomizer C (bytes 8..40)
        let mut bad_c = base_sig_bytes.clone();
        bad_c[8] ^= 0x80;
        let sig_bad_c = LmsSignature::from_bytes(&bad_c).expect("parse bad_c");
        assert_eq!(
            verify_lms_signature(&pubkey, &sig_bad_c, &base_msg)
                .unwrap_err()
                .code,
            E_LMS_ROOT_MISMATCH
        );

        // 3. 1-bit tamper in OTS chain y[0] and y[33]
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

        // 4. 1-bit tamper in Merkle authentication path[0..5]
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

        // 5. Out-of-bounds leaf index q = 32
        let mut bad_q = base_sig_bytes.clone();
        bad_q[0..4].copy_from_slice(&32u32.to_be_bytes());
        assert_eq!(
            LmsSignature::from_bytes(&bad_q).unwrap_err().code,
            E_LMS_OOB_LEAF
        );

        // 6. Wrong lms_type / lmots_type in signature
        let mut bad_sig_ots = base_sig_bytes.clone();
        bad_sig_ots[4..8].copy_from_slice(&0x0000_000bu32.to_be_bytes());
        assert_eq!(
            LmsSignature::from_bytes(&bad_sig_ots).unwrap_err().code,
            E_LMS_BAD_SIG_TYPE
        );
        let mut bad_sig_lms = base_sig_bytes.clone();
        bad_sig_lms[1128..1132].copy_from_slice(&0x0000_000eu32.to_be_bytes());
        assert_eq!(
            LmsSignature::from_bytes(&bad_sig_lms).unwrap_err().code,
            E_LMS_BAD_SIG_TYPE
        );

        // 7. Tampered tree identifier I in public key
        let mut bad_pub_i = base_pub_bytes;
        bad_pub_i[8] ^= 0x01;
        let pk_bad_i = LmsPublicKey::from_bytes(&bad_pub_i).expect("parse pk_bad_i");
        assert_eq!(
            verify_lms_signature(&pk_bad_i, &base_sig, &base_msg)
                .unwrap_err()
                .code,
            E_LMS_ROOT_MISMATCH
        );

        // 8. Tampered root T[1] in public key (1-bit flip)
        let mut bad_pub_root = base_pub_bytes;
        bad_pub_root[55] ^= 0x01;
        let pk_bad_root = LmsPublicKey::from_bytes(&bad_pub_root).expect("parse pk_bad_root");
        assert_eq!(
            verify_lms_signature(&pk_bad_root, &base_sig, &base_msg)
                .unwrap_err()
                .code,
            E_LMS_ROOT_MISMATCH
        );

        // 9. Wrong public key typecodes
        let mut bad_pub_lms = base_pub_bytes;
        bad_pub_lms[0..4].copy_from_slice(&0x0000_000eu32.to_be_bytes());
        assert_eq!(
            LmsPublicKey::from_bytes(&bad_pub_lms).unwrap_err().code,
            E_LMS_BAD_PUBKEY_TYPE
        );

        // 10. Oversized message (> 1024 bytes)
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
        assert_eq!(root_pk.to_bytes().len(), HSS_PUBKEY_BYTES);
        assert_eq!(root_pk.to_hex().len(), HSS_PUBKEY_BYTES * 2);
        let root_pk_rt = HssPublicKey::from_hex(&root_pk.to_hex()).expect("HSS pubkey roundtrip");
        assert_eq!(root_pk_rt, root_pk);

        // Exercise child tree 0 (leaf 31) and child tree 1 (leaf 0) — 1,024-leaf 2-level hierarchy
        let mut last_sig_bytes = Vec::new();
        let last_msg = b"HSS L=2 H5xH5 human spec dossier approval payload".to_vec();
        for (lvl0_q, lvl1_q) in [(0u32, 0u32), (0u32, 31u32), (1u32, 0u32), (31u32, 31u32)] {
            let mut child_i = [0x22u8; 16];
            child_i[0..4].copy_from_slice(&lvl0_q.to_be_bytes());
            let child_seed = *blake3::hash(format!("noble-hss-h5-child-{lvl0_q}").as_bytes()).as_bytes();
            let child_tree = TestHeightLmsKeypair::from_seed_for_leaves(
                LmsTreeHeight::H5,
                child_i,
                child_seed,
                &[],
            );
            let child_pk = child_tree.public_key();
            let sig0 = root_tree.sign(lvl0_q, [0x33u8; 32], &child_pk.to_bytes());
            let sig1 = child_tree.sign(lvl1_q, [0x44u8; 32], &last_msg);
            let hss_sig = HssSignature::from_parts(sig0, child_pk.clone(), sig1).expect("HssSignature::from_parts");
            let wire = hss_sig.to_bytes();
            assert_eq!(wire.len(), HSS_L2_H5_SIGNATURE_BYTES);
            let reparsed = HssSignature::from_hex(&hss_sig.to_hex()).expect("HssSignature wire roundtrip");
            assert_eq!(reparsed, hss_sig);

            let audit = verify_hss_signature(&root_pk, &last_msg, &reparsed)
                .expect("valid H5xH5 HSS signature MUST pass");
            assert_eq!(audit.algorithm(), HSS_L2_H5_ALGORITHM_LABEL);
            assert_eq!(audit.levels(), HSS_L2_LEVELS);
            assert_eq!(audit.tree_height(), LmsTreeHeight::H5);
            assert_eq!(audit.level0_leaf_q(), lvl0_q);
            assert_eq!(audit.level1_leaf_q(), lvl1_q);
            assert_eq!(audit.level0_verification().leaf_index_q(), lvl0_q);
            assert_eq!(audit.level1_verification().leaf_index_q(), lvl1_q);
            let serialized = serde_json::to_string(&audit).expect("VerifiedHssAudit serializes");
            assert!(serialized.contains(HSS_L2_H5_ALGORITHM_LABEL));
            last_sig_bytes = wire;
        }

        let valid_sig = HssSignature::from_bytes(&last_sig_bytes).expect("parse valid H5 sig");

        // 1. Tamper `levels` in HssPublicKey (1 and 3 -> E_HSS_BAD_LEVELS)
        for bad_levels in [0u32, 1, 3] {
            let mut bad_pk = root_pk.to_bytes();
            bad_pk[0..4].copy_from_slice(&bad_levels.to_be_bytes());
            assert_eq!(HssPublicKey::from_bytes(&bad_pk).unwrap_err().code, E_HSS_BAD_LEVELS);
        }

        // 2. Tamper `nsp` in HssSignature (0 and 2 -> E_HSS_BAD_NSP)
        for bad_nsp in [0u32, 2] {
            let mut bad = last_sig_bytes.clone();
            bad[0..4].copy_from_slice(&bad_nsp.to_be_bytes());
            assert_eq!(HssSignature::from_bytes(&bad).unwrap_err().code, E_HSS_BAD_NSP);
        }

        // 3. 1-bit tamper in root sig_0 (C, OTS y, Merkle path) -> E_LMS_ROOT_MISMATCH
        for off in [4 + 8, 4 + 40, 4 + 1132, 4 + LMS_SIGNATURE_BYTES - 1] {
            let mut bad = last_sig_bytes.clone();
            bad[off] ^= 0x01;
            let parsed = HssSignature::from_bytes(&bad).expect("parse sig0-tampered HSS sig");
            assert_eq!(
                verify_hss_signature(&root_pk, &last_msg, &parsed).unwrap_err().code,
                E_LMS_ROOT_MISMATCH,
                "sig_0 tamper at byte {off} MUST fail closed"
            );
        }

        // 4. 1-bit tamper in child_pk (tree_i and root T[1]) -> E_LMS_ROOT_MISMATCH
        let child_pk_off = 4 + LMS_SIGNATURE_BYTES;
        for rel in [8usize, 24, 55] {
            let mut bad = last_sig_bytes.clone();
            bad[child_pk_off + rel] ^= 0x01;
            let parsed = HssSignature::from_bytes(&bad).expect("parse child_pk-tampered HSS sig");
            assert_eq!(
                verify_hss_signature(&root_pk, &last_msg, &parsed).unwrap_err().code,
                E_LMS_ROOT_MISMATCH,
                "child_pk tamper at rel {rel} MUST fail closed"
            );
        }

        // 5. 1-bit tamper in child sig_1 (C, OTS y, Merkle path) -> E_LMS_ROOT_MISMATCH
        let sig1_off = child_pk_off + LMS_PUBKEY_BYTES;
        for rel in [8usize, 40, 1132, LMS_SIGNATURE_BYTES - 1] {
            let mut bad = last_sig_bytes.clone();
            bad[sig1_off + rel] ^= 0x01;
            let parsed = HssSignature::from_bytes(&bad).expect("parse sig1-tampered HSS sig");
            assert_eq!(
                verify_hss_signature(&root_pk, &last_msg, &parsed).unwrap_err().code,
                E_LMS_ROOT_MISMATCH,
                "sig_1 tamper at rel {rel} MUST fail closed"
            );
        }

        // 6. 1-bit tamper in message -> E_LMS_ROOT_MISMATCH
        let mut bad_msg = last_msg.clone();
        bad_msg[0] ^= 0x01;
        assert_eq!(
            verify_hss_signature(&root_pk, &bad_msg, &valid_sig).unwrap_err().code,
            E_LMS_ROOT_MISMATCH
        );

        // 7. Trailing byte or truncation -> E_LMS_BAD_SIG_LEN / E_HSS_BAD_SIG_LEN
        let mut trailing = last_sig_bytes.clone();
        trailing.push(0x00);
        assert_eq!(HssSignature::from_bytes(&trailing).unwrap_err().code, E_LMS_BAD_SIG_LEN);
        assert_eq!(
            HssSignature::from_bytes(&last_sig_bytes[..last_sig_bytes.len() - 1])
                .unwrap_err()
                .code,
            E_LMS_BAD_SIG_LEN
        );
        assert_eq!(HssSignature::from_bytes(&last_sig_bytes[..100]).unwrap_err().code, E_HSS_BAD_SIG_LEN);
    }

    #[test]
    fn hss_l2_h10_verify_roundtrip_and_tamper_kills() {
        // Real 2-level SP 800-208 H=10 x H=10 (1,048,576 total leaves per root key!)
        let root_i = [0xaau8; 16];
        let root_seed = *blake3::hash(b"noble-hss-h10-root-seed/v1").as_bytes();
        let lvl0_q = 517u32; // > 32, proving H10 tree capacity beyond H5!
        let lvl1_q = 1023u32; // last leaf of H=10 child tree!

        let root_tree = TestHeightLmsKeypair::from_seed_for_leaves(
            LmsTreeHeight::H10,
            root_i,
            root_seed,
            &[0, lvl0_q],
        );
        let root_pk = HssPublicKey::from_top_lms_pubkey(root_tree.public_key());
        assert_eq!(root_pk.tree_height(), LmsTreeHeight::H10);
        assert_eq!(root_pk.top_pk().lms_type(), LMS_SHAKE_M32_H10);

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
        assert_eq!(audit.tree_height(), LmsTreeHeight::H10);
        assert_eq!(audit.level0_leaf_q(), lvl0_q);
        assert_eq!(audit.level1_leaf_q(), lvl1_q);

        // Cross-height rejection: H5 root public key MUST reject H10 HSS signature
        let h5_root = TestHeightLmsKeypair::from_seed_for_leaves(
            LmsTreeHeight::H5,
            [0x12u8; 16],
            [0x34u8; 32],
            &[0],
        );
        let h5_pk = HssPublicKey::from_top_lms_pubkey(h5_root.public_key());
        assert_eq!(
            verify_hss_signature(&h5_pk, msg, &reparsed).unwrap_err().code,
            E_HSS_HEIGHT_MISMATCH
        );

        // OOB leaf q = 1024 on H10 signature MUST fail with E_LMS_OOB_LEAF
        let mut oob_wire = wire.clone();
        let sig1_off = 4 + LMS_H10_SIGNATURE_BYTES + LMS_PUBKEY_BYTES;
        oob_wire[sig1_off..sig1_off + 4].copy_from_slice(&1024u32.to_be_bytes());
        assert_eq!(
            HssSignature::from_bytes(&oob_wire).unwrap_err().code,
            E_LMS_OOB_LEAF
        );

        // 1-bit tamper in H10 root sig, child_pk, child sig, and message MUST fail closed
        for off in [
            4 + 1132 + 9 * 32,              // top level 10th Merkle sibling!
            4 + LMS_H10_SIGNATURE_BYTES + 24, // child_pk root byte 0
            sig1_off + 1132 + 9 * 32,       // child level 10th Merkle sibling!
        ] {
            let mut bad = wire.clone();
            bad[off] ^= 0x80;
            let parsed = HssSignature::from_bytes(&bad).expect("parse tampered H10 sig");
            assert_eq!(
                verify_hss_signature(&root_pk, msg, &parsed).unwrap_err().code,
                E_LMS_ROOT_MISMATCH
            );
        }
        let mut bad_msg = msg.to_vec();
        let last_idx = bad_msg.len() - 1;
        bad_msg[last_idx] ^= 0x01;
        assert_eq!(
            verify_hss_signature(&root_pk, &bad_msg, &reparsed).unwrap_err().code,
            E_LMS_ROOT_MISMATCH
        );
    }
}
