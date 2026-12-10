#![forbid(unsafe_code)]
//! Pure-Rust, zero-external-dependency NIST FIPS 202 (Keccak-f[1600], SHA3-384, SHA3-512,
//! SHAKE256) and NIST SP 800-208 / IETF RFC 8554 LMS (`LMS_SHAKE_M32_H5` +
//! `LMOTS_SHAKE_N32_W8`) post-quantum signature verification for trusted `noble-pcc`.
//!
//! Matches `verification/gpu-lower/proofs/NoblePqcLmsSem.lean` and
//! `kernels/crypto/lms_verify.nssa` bit-for-bit.
//!
//! TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.
//! - Private-constructor validated newtypes (`LmsPublicKey`, `LmsSignature`).
//! - `VerifiedLmsSignature` has private fields, `Serialize` ONLY (ZERO `Deserialize`, ZERO
//!   `Default`), and is minted SOLELY by [`verify_lms_signature`] after constant-time 256-bit
//!   Merkle root comparison (`ct_root_eq`).

use std::fmt;

use serde::{Deserialize, Serialize};

/// NIST SP 800-208 `LMS_SHAKE_M32_H5` algorithm typecode (`m = 32`, `h = 5`, `32` leaves).
pub const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;

/// NIST SP 800-208 `LMOTS_SHAKE_N32_W8` algorithm typecode (`n = 32`, `w = 8`, `p = 34`, `ls = 0`).
pub const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;

/// Merkle tree height `h = 5` (`2^5 = 32` leaves).
pub const LMS_TREE_HEIGHT: usize = 5;

/// Maximum number of leaves in `LMS_SHAKE_M32_H5` (`2^5 = 32`).
pub const LMS_MAX_LEAVES: u32 = 32;

/// Hash output length `n = m = 32` bytes (256 bits).
pub const LMOTS_N: usize = 32;

/// Winternitz chain count `p = 34` (`32` hash bytes + `2` checksum bytes for `w = 8, ls = 0`).
pub const LMOTS_P: usize = 34;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H5` public key:
/// `u32be(lms_type) || u32be(lmots_type) || I[16] || T[1][32]` = 56 bytes (112 hex chars).
pub const LMS_PUBKEY_BYTES: usize = 56;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H5 + LMOTS_SHAKE_N32_W8` signature:
/// `u32be(q) || u32be(lmots_type) || C[32] || y[34][32] || u32be(lms_type) || path[5][32]`
/// = `4 + 4 + 32 + 1088 + 4 + 160` = 1292 bytes (2584 hex chars).
pub const LMS_SIGNATURE_BYTES: usize = 1292;

/// Maximum message byte length matching `NoblePqcLmsSem.lean` (`lmsVerify`).
pub const LMS_MAX_MSG_BYTES: usize = 1024;

/// Signature kind tag for CNSA 2.0 LMS-signed detached dossier approvals and release receipts.
pub const LMS_DOSSIER_APPROVAL_SIGNATURE_KIND: &str = "lms_shake_m32_h5_cnsa2";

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

/// Algorithm label emitted in `VerifiedLmsSignature`.
pub const LMS_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";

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

/// Validated NIST SP 800-208 `LMS_SHAKE_M32_H5` + `LMOTS_SHAKE_N32_W8` public key.
///
/// Strictly private fields; constructible ONLY via [`LmsPublicKey::from_bytes`],
/// [`LmsPublicKey::from_hex`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsPublicKey {
    lms_type: u32,
    lmots_type: u32,
    tree_i: [u8; 16],
    root: [u8; 32],
}

impl LmsPublicKey {
    /// Parse and validate a 56-byte RFC 8554 / SP 800-208 `LMS_SHAKE_M32_H5` public key.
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
        if lms_type != LMS_SHAKE_M32_H5 || lmots_type != LMOTS_SHAKE_N32_W8 {
            return Err(LmsError::new(
                E_LMS_BAD_PUBKEY_TYPE,
                format!(
                    "unsupported LMS public key typecodes (lms=0x{lms_type:08x}, lmots=0x{lmots_type:08x}); required (0x{LMS_SHAKE_M32_H5:08x}, 0x{LMOTS_SHAKE_N32_W8:08x})"
                ),
            ));
        }
        let mut tree_i = [0u8; 16];
        tree_i.copy_from_slice(&bytes[8..24]);
        let mut root = [0u8; 32];
        root.copy_from_slice(&bytes[24..56]);
        Ok(Self {
            lms_type,
            lmots_type,
            tree_i,
            root,
        })
    }

    /// Parse and validate a 112-char hexadecimal `LMS_SHAKE_M32_H5` public key.
    pub fn from_hex(hex: &str) -> Result<Self, LmsError> {
        let raw = decode_hex(hex.trim())?;
        Self::from_bytes(&raw)
    }

    pub fn lms_type(&self) -> u32 {
        self.lms_type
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
        out[0..4].copy_from_slice(&self.lms_type.to_be_bytes());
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

/// Validated NIST SP 800-208 `LMS_SHAKE_M32_H5` + `LMOTS_SHAKE_N32_W8` signature.
///
/// Strictly private fields; validates exact 1292-byte wire layout, typecodes, and leaf
/// index `q < 32` upon construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmsSignature {
    q: u32,
    lmots_type: u32,
    c: [u8; 32],
    y: [[u8; 32]; LMOTS_P],
    lms_type: u32,
    path: [[u8; 32]; LMS_TREE_HEIGHT],
}

impl LmsSignature {
    /// Parse and validate a 1292-byte RFC 8554 / SP 800-208 `LMS_SHAKE_M32_H5` signature.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LmsError> {
        if bytes.len() != LMS_SIGNATURE_BYTES {
            return Err(LmsError::new(
                E_LMS_BAD_SIG_LEN,
                format!(
                    "expected {LMS_SIGNATURE_BYTES}-byte LMS signature, got {} bytes",
                    bytes.len()
                ),
            ));
        }
        let q = read_u32_be(bytes, 0);
        let lmots_type = read_u32_be(bytes, 4);
        let lms_type = read_u32_be(bytes, 1128);
        if lmots_type != LMOTS_SHAKE_N32_W8 || lms_type != LMS_SHAKE_M32_H5 {
            return Err(LmsError::new(
                E_LMS_BAD_SIG_TYPE,
                format!(
                    "unsupported LMS signature typecodes (lmots=0x{lmots_type:08x}, lms=0x{lms_type:08x}); required (0x{LMOTS_SHAKE_N32_W8:08x}, 0x{LMS_SHAKE_M32_H5:08x})"
                ),
            ));
        }
        if q >= LMS_MAX_LEAVES {
            return Err(LmsError::new(
                E_LMS_OOB_LEAF,
                format!("LMS leaf index q={q} out of bounds (must be < {LMS_MAX_LEAVES})"),
            ));
        }
        let mut c = [0u8; 32];
        c.copy_from_slice(&bytes[8..40]);
        let mut y = [[0u8; 32]; LMOTS_P];
        for (i, slot) in y.iter_mut().enumerate() {
            let start = usize::saturating_add(40, i.saturating_mul(32));
            slot.copy_from_slice(&bytes[start..start.saturating_add(32)]);
        }
        let mut path = [[0u8; 32]; LMS_TREE_HEIGHT];
        for (k, slot) in path.iter_mut().enumerate() {
            let start = usize::saturating_add(1132, k.saturating_mul(32));
            slot.copy_from_slice(&bytes[start..start.saturating_add(32)]);
        }
        Ok(Self {
            q,
            lmots_type,
            c,
            y,
            lms_type,
            path,
        })
    }

    /// Parse and validate a 2584-char hexadecimal `LMS_SHAKE_M32_H5` signature.
    pub fn from_hex(hex: &str) -> Result<Self, LmsError> {
        let raw = decode_hex(hex.trim())?;
        Self::from_bytes(&raw)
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
        self.lms_type
    }

    pub fn path(&self) -> &[[u8; 32]; LMS_TREE_HEIGHT] {
        &self.path
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(LMS_SIGNATURE_BYTES);
        out.extend_from_slice(&self.q.to_be_bytes());
        out.extend_from_slice(&self.lmots_type.to_be_bytes());
        out.extend_from_slice(&self.c);
        for yi in &self.y {
            out.extend_from_slice(yi);
        }
        out.extend_from_slice(&self.lms_type.to_be_bytes());
        for pk in &self.path {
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

/// Compute `leaf = SHAKE256_32(I || u32be(32 + q) || D_LEAF || Kc)`.
fn lms_leaf_hash(tree_i: &[u8; 16], q: u32, kc: &[u8; 32]) -> [u8; 32] {
    let node_num = u32::saturating_add(LMS_MAX_LEAVES, q);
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
        lms_type: _,
        ref path,
    } = *sig;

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
    let mut node_num = u32::saturating_add(LMS_MAX_LEAVES, q);
    let mut cur = lms_leaf_hash(tree_i, q, &kc);

    for sibling in path {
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

/// Strictly read-only NIST SP 800-208 / RFC 8554 `LMS_SHAKE_M32_H5` + `LMOTS_SHAKE_N32_W8`
/// signature verifier.
///
/// Performs constant-time 256-bit Merkle root comparison via [`ct_root_eq`]. Mints
/// [`VerifiedLmsSignature`] ONLY when all typecodes, bounds, and the Merkle root match.
pub fn verify_lms_signature(
    pubkey: &LmsPublicKey,
    sig: &LmsSignature,
    msg: &[u8],
) -> Result<VerifiedLmsSignature, LmsError> {
    let LmsPublicKey {
        lms_type: pub_lms_type,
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
    if pub_lms_type != LMS_SHAKE_M32_H5 || pub_lmots_type != LMOTS_SHAKE_N32_W8 {
        return Err(LmsError::new(
            E_LMS_BAD_PUBKEY_TYPE,
            "public key typecodes disagree with LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8",
        ));
    }
    if sig.lmots_type() != LMOTS_SHAKE_N32_W8 || sig.lms_type() != LMS_SHAKE_M32_H5 {
        return Err(LmsError::new(
            E_LMS_BAD_SIG_TYPE,
            "signature typecodes disagree with LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8",
        ));
    }
    if sig.q() >= LMS_MAX_LEAVES {
        return Err(LmsError::new(
            E_LMS_OOB_LEAF,
            format!("LMS leaf index q={} out of bounds (< {LMS_MAX_LEAVES})", sig.q()),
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
        algorithm: LMS_ALGORITHM_LABEL.to_string(),
        lms_type: pub_lms_type,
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
            nodes[(LMS_MAX_LEAVES + q) as usize] = lms_leaf_hash(&tree_i, q, &kc);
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
            lms_type: LMS_SHAKE_M32_H5,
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
            lms_type: LMS_SHAKE_M32_H5,
            path,
        })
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
}
