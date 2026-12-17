#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc`, zero-POSIX, zero-`serde` NIST FIPS 202 (Keccak-f[1600],
//! SHA3-384, SHA3-512, SHAKE256) and NIST SP 800-208 / IETF RFC 8554 LMS
//! (`LMS_SHAKE_M32_H5`, `LMS_SHAKE_M32_H10` + `LMOTS_SHAKE_N32_W8`) and 2-level HSS
//! (`L = 2`) post-quantum signature verification core.
//!
//! Matches `verification/gpu-lower/proofs/NoblePqcLmsSem.lean` and
//! `kernels/crypto/lms_verify.nssa` bit-for-bit.
//!
//! TCB Invariants:
//! - `#![no_std]` + `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.
//! - Private-constructor validated newtypes (`LmsPublicKey`, `LmsSignature`, `HssPublicKey`,
//!   `HssSignature`).
//! - `VerifiedLmsSignature` and `VerifiedHssAudit` have strictly private fields, ZERO `Default`,
//!   and are minted SOLELY by [`verify_lms_signature`] / [`verify_hss_signature`] after
//!   constant-time 256-bit Merkle root comparison (`ct_root_eq`).

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::pqc_lms_core::{self, CoreLmsTreeHeight, PqcLmsCoreError};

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
pub const HSS_L2_H5_SIGNATURE_BYTES: usize =
    4 + LMS_SIGNATURE_BYTES + LMS_PUBKEY_BYTES + LMS_SIGNATURE_BYTES;

/// Exact serialized byte length of a 2-level `H=10` HSS signature (`1,048,576` total OTS leaves):
/// `u32be(nsp=1) || sig_0[1452] || pub_1[56] || sig_1[1452]` = 2964 bytes.
pub const HSS_L2_H10_SIGNATURE_BYTES: usize =
    4 + LMS_H10_SIGNATURE_BYTES + LMS_PUBKEY_BYTES + LMS_H10_SIGNATURE_BYTES;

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

/// Algorithm label emitted in `VerifiedLmsSignature` for `LMS_SHAKE_M32_H5`.
pub const LMS_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";

/// Algorithm label emitted in `VerifiedLmsSignature` for `LMS_SHAKE_M32_H10`.
pub const LMS_H10_ALGORITHM_LABEL: &str = "LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8";

/// Algorithm label emitted in `VerifiedHssAudit` for 2-level `H=5` HSS.
pub const HSS_L2_H5_ALGORITHM_LABEL: &str = "HSS_L2(LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8)";

/// Algorithm label emitted in `VerifiedHssAudit` for 2-level `H=10` HSS.
pub const HSS_L2_H10_ALGORITHM_LABEL: &str = "HSS_L2(LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8)";

/// Supported NIST SP 800-208 `LMS_SHAKE_M32_*` Merkle tree heights (exhaustive closed enum).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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

    const fn from_core(h: CoreLmsTreeHeight) -> Self {
        match h {
            CoreLmsTreeHeight::H5 => Self::H5,
            CoreLmsTreeHeight::H10 => Self::H10,
        }
    }

    #[cfg(test)]
    const fn to_core(self) -> CoreLmsTreeHeight {
        match self {
            Self::H5 => CoreLmsTreeHeight::H5,
            Self::H10 => CoreLmsTreeHeight::H10,
        }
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

#[cfg(test)]
const D_MESG: [u8; 2] = pqc_lms_core::D_MESG;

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

impl core::error::Error for LmsError {}

// ============================================================================
// SECTION 1: Verus-Verified NIST FIPS 202 Keccak-f[1600], SHA3-384, SHA3-512, SHAKE256
// ============================================================================

/// Exact 24-round FIPS 202 Keccak-f[1600] permutation on 25 little-endian 64-bit lanes.
/// Delegates directly to the Verus-verified `#![no_std]` core in `noble_pcc_elf_core::pqc_lms_core`.
pub fn keccak_f1600(st: &mut [u64; 25]) {
    pqc_lms_core::keccak_f1600(st);
}

/// Exact FIPS 202 SHA3-384 (rate 104 bytes, pad `0x06`, 48-byte digest).
pub fn sha3_384(msg: &[u8]) -> [u8; 48] {
    pqc_lms_core::sha3_384(msg)
}

/// Exact FIPS 202 SHA3-512 (rate 72 bytes, pad `0x06`, 64-byte digest).
pub fn sha3_512(msg: &[u8]) -> [u8; 64] {
    pqc_lms_core::sha3_512(msg)
}

/// Exact FIPS 202 SHAKE256 XOF (rate 136 bytes, pad `0x1f`, arbitrary `out.len()`).
pub fn shake256(msg: &[u8], out: &mut [u8]) {
    pqc_lms_core::shake256(msg, out);
}

/// 32-byte (256-bit) SHAKE256 hash used by NIST SP 800-208 `LMS_SHAKE_M32_*`.
pub fn shake256_32(msg: &[u8]) -> [u8; 32] {
    pqc_lms_core::shake256_32(msg)
}

// ============================================================================
// SECTION 2: Hex & Constant-Time Helpers
// ============================================================================

/// Encode bytes as lowercase hexadecimal.
pub fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        out.push(char::from(HEX[usize::from(b >> 4)]));
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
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
        b'a'..=b'f' => Ok(b.saturating_sub(b'a').saturating_add(10)),
        b'A'..=b'F' => Ok(b.saturating_sub(b'A').saturating_add(10)),
        other => Err(LmsError::new(
            E_LMS_BAD_HEX,
            format!("invalid hex byte 0x{other:02x}"),
        )),
    }
}

/// Constant-time 256-bit Merkle root comparison via Verus-verified XOR-OR accumulator.
pub fn ct_root_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    core::hint::black_box(pqc_lms_core::ct_root_eq(
        core::hint::black_box(a),
        core::hint::black_box(b),
    ))
}

fn read_u32_be(buf: &[u8], off: usize) -> u32 {
    u32::from_be_bytes([
        buf[off],
        buf[off.saturating_add(1)],
        buf[off.saturating_add(2)],
        buf[off.saturating_add(3)],
    ])
}

// ============================================================================
// SECTION 3: Validated SP 800-208 LMS Newtypes & Verification Authority
// ============================================================================

/// Validated NIST SP 800-208 `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` + `LMOTS_SHAKE_N32_W8`
/// public key.
///
/// Strictly private fields; constructible ONLY via [`LmsPublicKey::from_bytes`] or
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
        let pk = pqc_lms_core::parse_lms_pubkey_wire(bytes)
            .map_err(|e| map_pqc_core_err(e, "invalid LMS public key"))?;
        Ok(Self {
            tree_height: LmsTreeHeight::from_core(pk.height),
            lmots_type: pk.lmots_type,
            tree_i: pk.tree_i,
            root: pk.root,
        })
    }

    /// Parse and validate a 112-char hexadecimal `LMS_SHAKE_M32_H5` / `H10` public key.
    pub fn from_hex(hex: &str) -> Result<Self, LmsError> {
        let raw = decode_hex(hex.trim())?;
        Self::from_bytes(&raw)
    }

    pub const fn tree_height(&self) -> LmsTreeHeight {
        self.tree_height
    }

    pub const fn lms_type(&self) -> u32 {
        self.tree_height.lms_typecode()
    }

    pub const fn lmots_type(&self) -> u32 {
        self.lmots_type
    }

    pub const fn tree_i(&self) -> &[u8; 16] {
        &self.tree_i
    }

    pub const fn root(&self) -> &[u8; 32] {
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
        let hdr = pqc_lms_core::validate_lms_signature_wire(bytes)
            .map_err(|e| map_pqc_core_err(e, "invalid LMS signature"))?;
        let tree_height = LmsTreeHeight::from_core(hdr.height);
        let q = hdr.q;
        let lmots_type = hdr.lmots_type;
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
                    let start =
                        usize::saturating_add(LMS_SIG_PREFIX_BYTES, k.saturating_mul(32));
                    slot.copy_from_slice(&bytes[start..start.saturating_add(32)]);
                }
                LmsAuthPath::H5(arr)
            }
            LmsTreeHeight::H10 => {
                let mut arr = [[0u8; 32]; LMS_H10_TREE_HEIGHT];
                for (k, slot) in arr.iter_mut().enumerate() {
                    let start =
                        usize::saturating_add(LMS_SIG_PREFIX_BYTES, k.saturating_mul(32));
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

    pub const fn tree_height(&self) -> LmsTreeHeight {
        self.path.tree_height()
    }

    pub const fn q(&self) -> u32 {
        self.q
    }

    pub const fn lmots_type(&self) -> u32 {
        self.lmots_type
    }

    pub const fn c(&self) -> &[u8; 32] {
        &self.c
    }

    pub const fn y(&self) -> &[[u8; 32]; LMOTS_P] {
        &self.y
    }

    pub const fn lms_type(&self) -> u32 {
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

/// Sealed cryptographic witness proving that an `LMS_SHAKE_M32_H5` / `H10` +
/// `LMOTS_SHAKE_N32_W8` signature verified against a specific [`LmsPublicKey`] and message.
///
/// - Strictly PRIVATE fields; ZERO `Default`.
/// - Minted SOLELY by [`verify_lms_signature`] after constant-time 256-bit Merkle root equality.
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

impl VerifiedLmsSignature {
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
/// `LMOTS_SHAKE_N32_W8` signature verifier.
///
/// Delegates directly to the Verus-verified `#![no_std]` core
/// [`noble_pcc_elf_core::pqc_lms_core::verify_lms_signature_wire`], minting
/// [`VerifiedLmsSignature`] ONLY when all typecodes, bounds, and the constant-time Merkle root match.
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

    let pk_wire = pubkey.to_bytes();
    let sig_wire = sig.to_bytes();
    let verified_hdr = pqc_lms_core::verify_lms_signature_wire(&pk_wire, &sig_wire, msg)
        .map_err(|e| map_pqc_core_err(e, "LMS signature verification failed"))?;

    let pubkey_blake3 = encode_hex(&pubkey.pubkey_blake3());
    let message_blake3 = encode_hex(blake3::hash(msg).as_bytes());
    let signature_blake3 = encode_hex(blake3::hash(&sig_wire).as_bytes());

    Ok(VerifiedLmsSignature {
        algorithm: tree_height.algorithm_label().to_string(),
        lms_type: tree_height.lms_typecode(),
        lmots_type: pub_lmots_type,
        leaf_index_q: verified_hdr.q,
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
    pub const fn from_top_lms_pubkey(top_pk: LmsPublicKey) -> Self {
        Self {
            levels: HSS_L2_LEVELS,
            top_pk,
        }
    }

    pub const fn levels(&self) -> u32 {
        self.levels
    }

    pub const fn top_pk(&self) -> &LmsPublicKey {
        &self.top_pk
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
                format!(
                    "unsupported HSS nsp={nsp}; required nsp={HSS_L2_NSP} for L={HSS_L2_LEVELS}"
                ),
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
        Self::from_parts(signed_pub_key_sig, child_pk, msg_sig)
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

    pub const fn nsp(&self) -> u32 {
        self.nsp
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
/// - Strictly PRIVATE fields; ZERO `Default`.
/// - Minted SOLELY by [`verify_hss_signature`].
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

/// Strictly read-only NIST SP 800-208 / RFC 8554 2-level HSS (`L = 2`) verifier.
/// Delegates directly to the Verus-verified `#![no_std]` core
/// [`noble_pcc_elf_core::pqc_lms_core::verify_hss_l2_signature_wire`].
pub fn verify_hss_signature(
    root_pk: &HssPublicKey,
    msg: &[u8],
    sig: &HssSignature,
) -> Result<VerifiedHssAudit, PqcLmsError> {
    let HssPublicKey { levels, ref top_pk } = *root_pk;
    let HssSignature {
        nsp: _,
        ref signed_pub_key_sig,
        ref child_pk,
        ref msg_sig,
    } = *sig;

    let root_wire = root_pk.to_bytes();
    let hss_sig_wire = sig.to_bytes();
    let verified = pqc_lms_core::verify_hss_l2_signature_wire(&root_wire, &hss_sig_wire, msg)
        .map_err(|e| map_pqc_core_err(e, "HSS signature verification failed"))?;

    let height = LmsTreeHeight::from_core(verified.height);
    let child_pk_wire = child_pk.to_bytes();
    let sig0_wire = signed_pub_key_sig.to_bytes();
    let sig1_wire = msg_sig.to_bytes();
    let level0_verification = VerifiedLmsSignature {
        algorithm: height.algorithm_label().to_string(),
        lms_type: height.lms_typecode(),
        lmots_type: top_pk.lmots_type(),
        leaf_index_q: verified.level0_q,
        tree_i_hex: encode_hex(top_pk.tree_i()),
        root_hex: encode_hex(top_pk.root()),
        pubkey_blake3: encode_hex(&top_pk.pubkey_blake3()),
        message_blake3: encode_hex(blake3::hash(&child_pk_wire).as_bytes()),
        signature_blake3: encode_hex(blake3::hash(&sig0_wire).as_bytes()),
    };
    let message_blake3 = encode_hex(blake3::hash(msg).as_bytes());
    let level1_verification = VerifiedLmsSignature {
        algorithm: height.algorithm_label().to_string(),
        lms_type: height.lms_typecode(),
        lmots_type: child_pk.lmots_type(),
        leaf_index_q: verified.level1_q,
        tree_i_hex: encode_hex(child_pk.tree_i()),
        root_hex: encode_hex(child_pk.root()),
        pubkey_blake3: encode_hex(&child_pk.pubkey_blake3()),
        message_blake3: message_blake3.clone(),
        signature_blake3: encode_hex(blake3::hash(&sig1_wire).as_bytes()),
    };

    let root_pubkey_blake3 = encode_hex(&root_pk.pubkey_blake3());
    let child_pubkey_blake3 = encode_hex(&child_pk.pubkey_blake3());
    let signature_blake3 = encode_hex(blake3::hash(&hss_sig_wire).as_bytes());

    Ok(VerifiedHssAudit {
        algorithm: height.hss_l2_algorithm_label().to_string(),
        levels,
        tree_height: height,
        level0_leaf_q: verified.level0_q,
        level1_leaf_q: verified.level1_q,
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
            format!("approved_by length {} exceeds u32::MAX", approved_by.len()),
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
    let cap = LMS_APPROVAL_SIGNING_DOMAIN
        .len()
        .saturating_add(1)
        .saturating_add(128)
        .saturating_add(4)
        .saturating_add(approved_by.len())
        .saturating_add(4)
        .saturating_add(approved_at_utc.len());
    let mut out = Vec::with_capacity(cap);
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
    let mut out = Vec::with_capacity(
        LMS_RECEIPT_SIGNING_DOMAIN
            .len()
            .saturating_add(1)
            .saturating_add(96),
    );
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
    let mut out = Vec::with_capacity(
        LMS_SPEC_MANIFEST_DOMAIN
            .len()
            .saturating_add(1)
            .saturating_add(128),
    );
    out.extend_from_slice(LMS_SPEC_MANIFEST_DOMAIN.as_bytes());
    out.push(0u8);
    out.extend_from_slice(manifest_blake3);
    out.extend_from_slice(spec_id);
    out.extend_from_slice(contract_id);
    out.extend_from_slice(abi_id);
    out
}

#[cfg(test)]
pub(crate) mod test_signer {
    use super::*;
    use alloc::vec;

    pub struct TestLmsTree {
        height: LmsTreeHeight,
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: Vec<[u8; 32]>,
    }

    impl TestLmsTree {
        fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
        }

        pub fn from_seed_for_leaves(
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
                        let mut tmp = Self::derive_secret(&seed, &tree_i, q, i as u16);
                        for j in 0..255u8 {
                            tmp = pqc_lms_core::lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                        }
                        *z_slot = tmp;
                    }
                    pqc_lms_core::lmots_derive_kc(&tree_i, &q_be, &zs)
                } else {
                    let mut tag = [0u8; 52];
                    tag[0..16].copy_from_slice(&tree_i);
                    tag[16..20].copy_from_slice(&q.to_be_bytes());
                    tag[20..52].copy_from_slice(&seed);
                    shake256_32(&tag)
                };
                nodes[(max_leaves + q) as usize] =
                    pqc_lms_core::lms_leaf_hash(&tree_i, height.to_core(), q, &kc);
            }
            for r in (1..max_leaves as usize).rev() {
                nodes[r] = pqc_lms_core::lms_internal_hash(
                    &tree_i,
                    r as u32,
                    &nodes[2 * r],
                    &nodes[2 * r + 1],
                );
            }
            Self {
                height,
                tree_i,
                seed,
                nodes,
            }
        }

        pub fn public_key(&self) -> LmsPublicKey {
            LmsPublicKey {
                tree_height: self.height,
                lmots_type: LMOTS_SHAKE_N32_W8,
                tree_i: self.tree_i,
                root: self.nodes[1],
            }
        }

        pub fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
            assert!(q < self.height.max_leaves());
            let q_be = q.to_be_bytes();
            let mut q_in = Vec::with_capacity(54 + msg.len());
            q_in.extend_from_slice(&self.tree_i);
            q_in.extend_from_slice(&q_be);
            q_in.extend_from_slice(&D_MESG);
            q_in.extend_from_slice(&c);
            q_in.extend_from_slice(msg);
            let q_hash = shake256_32(&q_in);
            let q_cksm = pqc_lms_core::lmots_q_with_cksm(&q_hash);

            let mut y = [[0u8; 32]; LMOTS_P];
            for (i, slot) in y.iter_mut().enumerate() {
                let a = q_cksm[i];
                let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
                for j in 0..a {
                    tmp = pqc_lms_core::lmots_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
                }
                *slot = tmp;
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
}

#[cfg(test)]
mod tests {
    use super::test_signer::TestLmsTree;
    use super::*;

    #[test]
    fn fips202_kats_and_lms_hss_nostd_core_roundtrip() {
        assert_eq!(
            encode_hex(&sha3_384(b"abc")),
            "ec01498288516fc926459f58e2c6ad8df9b473cb0fc08c2596da7cf0e49be4b298d88cea927ac7f539f1edf228376d25"
        );
        assert_eq!(
            encode_hex(&sha3_512(b"abc")),
            "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
        );
        assert_eq!(
            encode_hex(&shake256_32(b"")),
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
        );

        let root_tree = TestLmsTree::from_seed_for_leaves(
            LmsTreeHeight::H5,
            [0x11u8; 16],
            [0x22u8; 32],
            &[0, 7],
        );
        let child_tree = TestLmsTree::from_seed_for_leaves(
            LmsTreeHeight::H5,
            [0x33u8; 16],
            [0x44u8; 32],
            &[0, 19],
        );
        let root_pk = HssPublicKey::from_top_lms_pubkey(root_tree.public_key());
        let child_pk = child_tree.public_key();
        let msg = b"zero-posix nostd SP 800-208 HSS verification test";
        let sig0 = root_tree.sign(7, [0x55u8; 32], &child_pk.to_bytes());
        let sig1 = child_tree.sign(19, [0x66u8; 32], msg);
        let hss_sig = HssSignature::from_parts(sig0, child_pk, sig1).expect("HSS parts");

        let audit = verify_hss_signature(&root_pk, msg, &hss_sig).expect("HSS verify");
        assert_eq!(audit.level0_leaf_q(), 7);
        assert_eq!(audit.level1_leaf_q(), 19);

        let mut bad_msg = msg.to_vec();
        bad_msg[0] ^= 0x01;
        assert_eq!(
            verify_hss_signature(&root_pk, &bad_msg, &hss_sig)
                .unwrap_err()
                .code,
            E_LMS_ROOT_MISMATCH
        );

        // P3-10: HssSignature::from_bytes MUST enforce homogeneous tree height matching from_parts.
        let child_h10 = TestLmsTree::from_seed_for_leaves(
            LmsTreeHeight::H10,
            [0x77u8; 16],
            [0x88u8; 32],
            &[0],
        );
        let child_pk_h10 = child_h10.public_key();
        let sig0_h5 = root_tree.sign(0, [0x56u8; 32], &child_pk_h10.to_bytes());
        let sig1_h10 = child_h10.sign(0, [0x67u8; 32], msg);
        let mut mixed_wire = Vec::new();
        mixed_wire.extend_from_slice(&HSS_L2_NSP.to_be_bytes());
        mixed_wire.extend_from_slice(&sig0_h5.to_bytes());
        mixed_wire.extend_from_slice(&child_pk_h10.to_bytes());
        mixed_wire.extend_from_slice(&sig1_h10.to_bytes());
        assert_eq!(
            HssSignature::from_bytes(&mixed_wire).unwrap_err().code,
            E_HSS_HEIGHT_MISMATCH
        );
    }
}
