//! Verus-verified Pure `#![no_std]` Zero-Dependency NIST FIPS 202
//! (`keccak_f1600`, `sha3_384`, `sha3_512`, `shake256`, `shake256_32`) and
//! NIST SP 800-208 / RFC 8554 (`LMOTS_SHAKE_N32_W8`, `LMS_SHAKE_M32_H5`,
//! `LMS_SHAKE_M32_H10`, 2-level HSS) + Constant-Time Root Comparison Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` /
//! `#[cfg_attr(verus_keep_ghost, verus_verify)]`, verified by Verus
//! (`--no-cheating`) and compiled by `rustc` with zero `std`, zero `alloc`,
//! zero `unsafe`, zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// NIST SP 800-208 `LMS_SHAKE_M32_H5` algorithm typecode (`m = 32`, `h = 5`, `32` leaves).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;

/// NIST SP 800-208 `LMS_SHAKE_M32_H10` algorithm typecode (`m = 32`, `h = 10`, `1,024` leaves).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SHAKE_M32_H10: u32 = 0x0000_0010;

/// NIST SP 800-208 `LMOTS_SHAKE_N32_W8` algorithm typecode (`n = 32`, `w = 8`, `p = 34`, `ls = 0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;

/// Merkle tree height `h = 5` (`2^5 = 32` leaves).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_TREE_HEIGHT: usize = 5;

/// Merkle tree height `h = 10` (`2^10 = 1,024` leaves).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_H10_TREE_HEIGHT: usize = 10;

/// Maximum number of leaves in `LMS_SHAKE_M32_H5` (`2^5 = 32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_MAX_LEAVES: u32 = 32;

/// Maximum number of leaves in `LMS_SHAKE_M32_H10` (`2^10 = 1,024`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_H10_MAX_LEAVES: u32 = 1024;

/// Hash output length `n = m = 32` bytes (256 bits).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMOTS_N: usize = 32;

/// Winternitz chain count `p = 34` (`32` hash bytes + `2` checksum bytes for `w = 8, ls = 0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMOTS_P: usize = 34;

/// Fixed prefix byte length before the Merkle authentication path in an LMS signature:
/// `u32be(q) || u32be(lmots_type) || C[32] || y[34][32] || u32be(lms_type)` = 1132 bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SIG_PREFIX_BYTES: usize = 4 + 4 + 32 + LMOTS_P * 32 + 4;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10` public key:
/// `u32be(lms_type) || u32be(lmots_type) || I[16] || T[1][32]` = 56 bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_PUBKEY_BYTES: usize = 56;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H5 + LMOTS_SHAKE_N32_W8` signature (`1292` B).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SIGNATURE_BYTES: usize = LMS_SIG_PREFIX_BYTES + LMS_TREE_HEIGHT * 32;

/// Exact serialized byte length of an `LMS_SHAKE_M32_H10 + LMOTS_SHAKE_N32_W8` signature (`1452` B).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_H10_SIGNATURE_BYTES: usize = LMS_SIG_PREFIX_BYTES + LMS_H10_TREE_HEIGHT * 32;

/// RFC 8554 §6 2-level HSS hierarchy depth (`L = 2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HSS_L2_LEVELS: u32 = 2;

/// RFC 8554 §6 2-level HSS signed-public-key count (`nsp = L - 1 = 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HSS_L2_NSP: u32 = 1;

/// Exact serialized byte length of an RFC 8554 §6 HSS public key (`60` B).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HSS_PUBKEY_BYTES: usize = 4 + LMS_PUBKEY_BYTES;

/// Exact serialized byte length of a 2-level `H=5` HSS signature (`2644` B).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HSS_L2_H5_SIGNATURE_BYTES: usize =
    4 + LMS_SIGNATURE_BYTES + LMS_PUBKEY_BYTES + LMS_SIGNATURE_BYTES;

/// Exact serialized byte length of a 2-level `H=10` HSS signature (`2964` B).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HSS_L2_H10_SIGNATURE_BYTES: usize =
    4 + LMS_H10_SIGNATURE_BYTES + LMS_PUBKEY_BYTES + LMS_H10_SIGNATURE_BYTES;

/// Maximum message byte length matching `NoblePqcLmsSem.lean` (`lmsVerify`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_MAX_MSG_BYTES: usize = 1024;

/// SP 800-208 domain tag `D_PBLC` (`0x8080`) for LM-OTS public key compression.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const D_PBLC: [u8; 2] = [0x80u8, 0x80u8];

/// SP 800-208 domain tag `D_MESG` (`0x8181`) for randomized message hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const D_MESG: [u8; 2] = [0x81u8, 0x81u8];

/// SP 800-208 domain tag `D_LEAF` (`0x8282`) for LMS leaf node hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const D_LEAF: [u8; 2] = [0x82u8, 0x82u8];

/// SP 800-208 domain tag `D_INTR` (`0x8383`) for LMS internal Merkle node hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const D_INTR: [u8; 2] = [0x83u8, 0x83u8];

/// FIPS 202 Keccak-f[1600] state width in bytes (`25 * 8 = 200`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const KECCAK_STATE_BYTES: usize = 200;

/// FIPS 202 SHA3-384 sponge rate in bytes (`104`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHA3_384_RATE: usize = 104;

/// FIPS 202 SHA3-512 sponge rate in bytes (`72`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHA3_512_RATE: usize = 72;

/// FIPS 202 SHAKE256 sponge rate in bytes (`136`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHAKE256_RATE: usize = 136;

/// FIPS 202 SHA3 domain padding byte (`0x06`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHA3_PAD_BYTE: u8 = 0x06;

/// FIPS 202 SHAKE domain padding byte (`0x1f`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHAKE_PAD_BYTE: u8 = 0x1f;

/// FIPS 202 §3.2.5 iota round constants `RC[0..23]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001u64,
    0x0000_0000_0000_8082u64,
    0x8000_0000_0000_808au64,
    0x8000_0000_8000_8000u64,
    0x0000_0000_0000_808bu64,
    0x0000_0000_8000_0001u64,
    0x8000_0000_8000_8081u64,
    0x8000_0000_0000_8009u64,
    0x0000_0000_0000_008au64,
    0x0000_0000_0000_0088u64,
    0x0000_0000_8000_8009u64,
    0x0000_0000_8000_000au64,
    0x0000_0000_8000_808bu64,
    0x8000_0000_0000_008bu64,
    0x8000_0000_0000_8089u64,
    0x8000_0000_0000_8003u64,
    0x8000_0000_0000_8002u64,
    0x8000_0000_0000_0080u64,
    0x0000_0000_0000_800au64,
    0x8000_0000_8000_000au64,
    0x8000_0000_8000_8081u64,
    0x8000_0000_0000_8080u64,
    0x0000_0000_8000_0001u64,
    0x8000_0000_8000_8008u64,
];

/// Closed enum of supported SP 800-208 `LMS_SHAKE_M32_*` tree heights.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreLmsTreeHeight {
    H5,
    H10,
}

/// Narrow closed error enum for pure `#![no_std]` LMS / 2-level HSS wire verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqcLmsCoreError {
    BadPubkeyLen,
    BadPubkeyType,
    BadSigLen,
    BadSigType,
    OobLeaf,
    MsgTooLong,
    RootMismatch,
    BadHssLevels,
    BadHssNsp,
    BadHssPubkeyLen,
    BadHssSigLen,
    HssHeightMismatch,
}

/// Parsed and validated SP 800-208 LMS public key header (`56` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreLmsPubkey {
    pub height: CoreLmsTreeHeight,
    pub lmots_type: u32,
    pub tree_i: [u8; 16],
    pub root: [u8; 32],
}

/// Validated SP 800-208 LMS signature header (`1292` B for `H5`, `1452` B for `H10`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreLmsSigHeader {
    pub height: CoreLmsTreeHeight,
    pub q: u32,
    pub lmots_type: u32,
}

/// Validated 2-level HSS verification outcome (`L = 2`, `nsp = 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreHssL2Verified {
    pub height: CoreLmsTreeHeight,
    pub level0_q: u32,
    pub level1_q: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact Merkle tree height (`5` or `10`).
pub open spec fn spec_lms_height(h: CoreLmsTreeHeight) -> usize {
    match h {
        CoreLmsTreeHeight::H5 => LMS_TREE_HEIGHT,
        CoreLmsTreeHeight::H10 => LMS_H10_TREE_HEIGHT,
    }
}

/// Exact maximum leaf count (`32` for `H5`, `1024` for `H10`).
pub open spec fn spec_lms_max_leaves(h: CoreLmsTreeHeight) -> u32 {
    match h {
        CoreLmsTreeHeight::H5 => LMS_MAX_LEAVES,
        CoreLmsTreeHeight::H10 => LMS_H10_MAX_LEAVES,
    }
}

/// Exact LMS signature wire byte length (`1292` for `H5`, `1452` for `H10`).
pub open spec fn spec_lms_sig_bytes(h: CoreLmsTreeHeight) -> usize {
    match h {
        CoreLmsTreeHeight::H5 => LMS_SIGNATURE_BYTES,
        CoreLmsTreeHeight::H10 => LMS_H10_SIGNATURE_BYTES,
    }
}

/// Exact 2-level HSS signature wire byte length (`2644` for `H5`, `2964` for `H10`).
pub open spec fn spec_hss_l2_sig_bytes(h: CoreLmsTreeHeight) -> usize {
    match h {
        CoreLmsTreeHeight::H5 => HSS_L2_H5_SIGNATURE_BYTES,
        CoreLmsTreeHeight::H10 => HSS_L2_H10_SIGNATURE_BYTES,
    }
}

/// Exact big-endian `u32` decoding of `b[off..off+4]`.
pub open spec fn spec_u32_be(b: Seq<u8>, off: int) -> u32 {
    (((b[off] as u32) << 24u32)
        | ((b[off + 1] as u32) << 16u32)
        | ((b[off + 2] as u32) << 8u32)
        | (b[off + 3] as u32))
}

/// Mapping from SP 800-208 `lms_type` code to [`CoreLmsTreeHeight`].
pub open spec fn spec_height_from_typecode(lms_type: u32) -> Option<CoreLmsTreeHeight> {
    if lms_type == LMS_SHAKE_M32_H5 {
        Some(CoreLmsTreeHeight::H5)
    } else if lms_type == LMS_SHAKE_M32_H10 {
        Some(CoreLmsTreeHeight::H10)
    } else {
        None
    }
}

/// Bitwise constant-time accumulator lemma for `ct_root_eq`.
proof fn lemma_ct_or_xor_zero_iff(acc: u8, x: u8, y: u8)
    ensures
        ((acc | (x ^ y)) == 0u8) <==> (acc == 0u8 && x == y),
{
    assert((((acc | (x ^ y)) == 0u8) <==> (acc == 0u8 && x == y))) by (bit_vector);
}

/// Proves exact SP 800-208 wire byte lengths and pairwise distinctness of all four
/// domain tags (`D_PBLC`, `D_MESG`, `D_LEAF`, `D_INTR`).
pub proof fn lemma_lms_wire_sizes_and_domains_exact()
    ensures
        LMS_SIG_PREFIX_BYTES == 1132usize,
        LMS_SIGNATURE_BYTES == 1292usize,
        LMS_H10_SIGNATURE_BYTES == 1452usize,
        HSS_PUBKEY_BYTES == 60usize,
        HSS_L2_H5_SIGNATURE_BYTES == 2644usize,
        HSS_L2_H10_SIGNATURE_BYTES == 2964usize,
        D_PBLC[0] != D_MESG[0] && D_PBLC[0] != D_LEAF[0] && D_PBLC[0] != D_INTR[0],
        D_MESG[0] != D_LEAF[0] && D_MESG[0] != D_INTR[0] && D_LEAF[0] != D_INTR[0],
{
}

/// Proves that the `LMOTS_SHAKE_N32_W8` Winternitz checksum is strictly bounded by
/// `32 * 255 = 8160 < 65536` and therefore can never overflow `u16`.
pub proof fn lemma_lmots_checksum_max_bound()
    ensures
        (LMOTS_N as int) * 255 == 8160,
        8160 <= u16::MAX as int,
{
}

/// Proves that `ct_root_eq` spec equality is reflexive and symmetric.
pub proof fn lemma_ct_root_eq_reflexive_symmetric(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == 32,
        b.len() == 32,
    ensures
        a =~= a,
        (a =~= b) <==> (b =~= a),
{
}

/// Proves that every valid 2-level HSS signature partitions exact byte ranges
/// `[0..4]` (`nsp`), `[4..sig0_end]` (`sig_0`), `[sig0_end..child_pk_end]` (`child_pk`),
/// and `[child_pk_end..total]` (`sig_1`) with zero slack or overlap.
pub proof fn lemma_hss_l2_wire_partition_exact(h: CoreLmsTreeHeight)
    ensures
        4usize + spec_lms_sig_bytes(h) + LMS_PUBKEY_BYTES + spec_lms_sig_bytes(h)
            == spec_hss_l2_sig_bytes(h),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1u32 <= n && n < 64u32,
))]
#[inline]
fn rotl64(x: u64, n: u32) -> u64 {
    (x << n) | (x >> (64u32 - n))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[inline]
fn u32_to_be4(v: u32) -> [u8; 4] {
    [
        ((v >> 24u32) & 0xffu32) as u8,
        ((v >> 16u32) & 0xffu32) as u8,
        ((v >> 8u32) & 0xffu32) as u8,
        (v & 0xffu32) as u8,
    ]
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[inline]
fn u16_to_be2(v: u16) -> [u8; 2] {
    [((v >> 8u16) & 0xffu16) as u8, (v & 0xffu16) as u8]
}

/// Checked big-endian `u32` read at `buf[off..off+4]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(v) => (off as int) + 4 <= buf@.len() && v == spec_u32_be(buf@, off as int),
            None => (off as int) + 4 > buf@.len(),
        }
))]
pub fn read_u32_be(buf: &[u8], off: usize) -> Option<u32> {
    if off > buf.len() || buf.len() - off < 4 {
        return None;
    }
    let b0 = buf[off] as u32;
    let b1 = buf[off + 1] as u32;
    let b2 = buf[off + 2] as u32;
    let b3 = buf[off + 3] as u32;
    Some((b0 << 24u32) | (b1 << 16u32) | (b2 << 8u32) | b3)
}

/// Exact 24-round NIST FIPS 202 Keccak-f[1600] permutation on 25 little-endian 64-bit lanes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn keccak_f1600(st: &mut [u64; 25]) {
    let mut round: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= round <= 24,
        decreases 24 - round,
    ))]
    while round < 24 {
        let rc = KECCAK_RC[round];

        let c0 = st[0] ^ st[5] ^ st[10] ^ st[15] ^ st[20];
        let c1 = st[1] ^ st[6] ^ st[11] ^ st[16] ^ st[21];
        let c2 = st[2] ^ st[7] ^ st[12] ^ st[17] ^ st[22];
        let c3 = st[3] ^ st[8] ^ st[13] ^ st[18] ^ st[23];
        let c4 = st[4] ^ st[9] ^ st[14] ^ st[19] ^ st[24];

        let d0 = c4 ^ rotl64(c1, 1);
        let d1 = c0 ^ rotl64(c2, 1);
        let d2 = c1 ^ rotl64(c3, 1);
        let d3 = c2 ^ rotl64(c4, 1);
        let d4 = c3 ^ rotl64(c0, 1);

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

        let b0 = t0;
        let b10 = rotl64(t1, 1);
        let b20 = rotl64(t2, 62);
        let b5 = rotl64(t3, 28);
        let b15 = rotl64(t4, 27);
        let b16 = rotl64(t5, 36);
        let b1 = rotl64(t6, 44);
        let b11 = rotl64(t7, 6);
        let b21 = rotl64(t8, 55);
        let b6 = rotl64(t9, 20);
        let b7 = rotl64(t10, 3);
        let b17 = rotl64(t11, 10);
        let b2 = rotl64(t12, 43);
        let b12 = rotl64(t13, 25);
        let b22 = rotl64(t14, 39);
        let b23 = rotl64(t15, 41);
        let b8 = rotl64(t16, 45);
        let b18 = rotl64(t17, 15);
        let b3 = rotl64(t18, 21);
        let b13 = rotl64(t19, 8);
        let b14 = rotl64(t20, 18);
        let b24 = rotl64(t21, 2);
        let b9 = rotl64(t22, 61);
        let b19 = rotl64(t23, 56);
        let b4 = rotl64(t24, 14);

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

        round = round + 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        pos < KECCAK_STATE_BYTES,
))]
#[inline]
fn xor_byte_into_state(st: &mut [u64; 25], pos: usize, b: u8) {
    let lane = pos / 8;
    let shift = ((pos % 8) * 8) as u64;
    st[lane] = st[lane] ^ ((b as u64) << shift);
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        pos < KECCAK_STATE_BYTES,
))]
#[inline]
fn read_byte_from_state(st: &[u64; 25], pos: usize) -> u8 {
    let lane = pos / 8;
    let shift = ((pos % 8) * 8) as u64;
    ((st[lane] >> shift) & 0xffu64) as u8
}

/// Checked panic-free FIPS 202 Keccak sponge (`0 < rate < 200`, `pad_byte` domain suffix).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (0 < rate && rate < KECCAK_STATE_BYTES),
        final(output)@.len() == old(output)@.len(),
))]
pub fn keccak_sponge_checked(rate: usize, pad_byte: u8, input: &[u8], output: &mut [u8]) -> bool {
    if rate == 0 || rate >= KECCAK_STATE_BYTES {
        return false;
    }
    let mut st = [0u64; 25];
    let in_len = input.len();
    let mut offset: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            in_len == input@.len(),
            0 < rate < KECCAK_STATE_BYTES,
            offset <= in_len,
        decreases in_len - offset,
    ))]
    while in_len - offset >= rate {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                in_len == input@.len(),
                0 < rate < KECCAK_STATE_BYTES,
                offset + rate <= in_len,
                0 <= i <= rate,
            decreases rate - i,
        ))]
        while i < rate {
            xor_byte_into_state(&mut st, i, input[offset + i]);
            i = i + 1;
        }
        keccak_f1600(&mut st);
        offset = offset + rate;
    }

    let rem = in_len - offset;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            in_len == input@.len(),
            0 < rate < KECCAK_STATE_BYTES,
            offset + rem == in_len,
            rem < rate,
            0 <= i <= rem,
        decreases rem - i,
    ))]
    while i < rem {
        xor_byte_into_state(&mut st, i, input[offset + i]);
        i = i + 1;
    }
    xor_byte_into_state(&mut st, rem, pad_byte);
    xor_byte_into_state(&mut st, rate - 1, 0x80u8);
    keccak_f1600(&mut st);

    let out_len = output.len();
    let mut out_off: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out_len == output@.len(),
            out_len == old(output)@.len(),
            0 < rate < KECCAK_STATE_BYTES,
            0 <= out_off <= out_len,
        decreases out_len - out_off,
    ))]
    while out_off < out_len {
        let rem_out = out_len - out_off;
        let take = if rem_out < rate { rem_out } else { rate };
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                out_len == output@.len(),
                out_len == old(output)@.len(),
                0 < rate < KECCAK_STATE_BYTES,
                out_off + take <= out_len,
                take <= rate,
                0 <= j <= take,
            decreases take - j,
        ))]
        while j < take {
            output[out_off + j] = read_byte_from_state(&st, j);
            j = j + 1;
        }
        out_off = out_off + take;
        if out_off < out_len {
            keccak_f1600(&mut st);
        }
    }
    true
}

/// Exact FIPS 202 SHA3-384 (rate 104 bytes, pad `0x06`, 48-byte digest).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn sha3_384(msg: &[u8]) -> [u8; 48] {
    let mut out = [0u8; 48];
    let _ = keccak_sponge_checked(SHA3_384_RATE, SHA3_PAD_BYTE, msg, &mut out);
    out
}

/// Exact FIPS 202 SHA3-512 (rate 72 bytes, pad `0x06`, 64-byte digest).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn sha3_512(msg: &[u8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let _ = keccak_sponge_checked(SHA3_512_RATE, SHA3_PAD_BYTE, msg, &mut out);
    out
}

/// Exact FIPS 202 SHAKE256 XOF (rate 136 bytes, pad `0x1f`, arbitrary `out.len()`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(out)@.len() == old(out)@.len(),
))]
pub fn shake256(msg: &[u8], out: &mut [u8]) {
    let _ = keccak_sponge_checked(SHAKE256_RATE, SHAKE_PAD_BYTE, msg, out);
}

/// 32-byte (256-bit) SHAKE256 digest used by NIST SP 800-208 `LMS_SHAKE_M32_*`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn shake256_32(msg: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let _ = keccak_sponge_checked(SHAKE256_RATE, SHAKE_PAD_BYTE, msg, &mut out);
    out
}

/// Constant-time 256-bit Merkle root comparison via branchless XOR-OR accumulator
/// (visits all 32 bytes with zero secret-dependent early exit).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@ =~= b@),
))]
pub fn ct_root_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0u8;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i as int ==> #[trigger] a@[k] == b@[k]),
        decreases 32 - i,
    ))]
    while i < 32 {
        let next_diff = diff | (a[i] ^ b[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_ct_or_xor_zero_iff(diff, a@[i as int], b@[i as int]);
        }
        diff = next_diff;
        i = i + 1;
    }
    diff == 0u8
}

/// Resolve SP 800-208 `LMS_SHAKE_M32_*` typecode to [`CoreLmsTreeHeight`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_height_from_typecode(lms_type),
))]
pub fn tree_height_from_typecode(lms_type: u32) -> Option<CoreLmsTreeHeight> {
    if lms_type == LMS_SHAKE_M32_H5 {
        Some(CoreLmsTreeHeight::H5)
    } else if lms_type == LMS_SHAKE_M32_H10 {
        Some(CoreLmsTreeHeight::H10)
    } else {
        None
    }
}

/// Exact Merkle tree height (`5` or `10`) for `h`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_lms_height(h),
))]
pub fn lms_tree_height_levels(h: CoreLmsTreeHeight) -> usize {
    match h {
        CoreLmsTreeHeight::H5 => LMS_TREE_HEIGHT,
        CoreLmsTreeHeight::H10 => LMS_H10_TREE_HEIGHT,
    }
}

/// Exact maximum leaf count (`32` for `H5`, `1024` for `H10`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_lms_max_leaves(h),
))]
pub fn lms_max_leaves(h: CoreLmsTreeHeight) -> u32 {
    match h {
        CoreLmsTreeHeight::H5 => LMS_MAX_LEAVES,
        CoreLmsTreeHeight::H10 => LMS_H10_MAX_LEAVES,
    }
}

/// Exact LMS signature wire byte length (`1292` for `H5`, `1452` for `H10`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_lms_sig_bytes(h),
))]
pub fn lms_signature_wire_bytes(h: CoreLmsTreeHeight) -> usize {
    match h {
        CoreLmsTreeHeight::H5 => LMS_SIGNATURE_BYTES,
        CoreLmsTreeHeight::H10 => LMS_H10_SIGNATURE_BYTES,
    }
}

/// Parse and validate a 56-byte SP 800-208 `LMS_SHAKE_M32_H5` / `H10` public key.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(pk) => {
                bytes@.len() == LMS_PUBKEY_BYTES
                    && spec_height_from_typecode(spec_u32_be(bytes@, 0)) == Some(pk.height)
                    && pk.lmots_type == LMOTS_SHAKE_N32_W8
                    && spec_u32_be(bytes@, 4) == LMOTS_SHAKE_N32_W8
                    && (forall|k: int| 0 <= k < 16 ==> #[trigger] pk.tree_i@[k] == bytes@[8 + k])
                    && (forall|k: int| 0 <= k < 32 ==> #[trigger] pk.root@[k] == bytes@[24 + k])
            },
            Err(PqcLmsCoreError::BadPubkeyLen) => bytes@.len() != LMS_PUBKEY_BYTES,
            Err(PqcLmsCoreError::BadPubkeyType) => {
                bytes@.len() == LMS_PUBKEY_BYTES
                    && (spec_height_from_typecode(spec_u32_be(bytes@, 0)).is_none()
                        || spec_u32_be(bytes@, 4) != LMOTS_SHAKE_N32_W8)
            },
            Err(_) => false,
        }
))]
pub fn parse_lms_pubkey_wire(bytes: &[u8]) -> Result<CoreLmsPubkey, PqcLmsCoreError> {
    if bytes.len() != LMS_PUBKEY_BYTES {
        return Err(PqcLmsCoreError::BadPubkeyLen);
    }
    let lms_type = match read_u32_be(bytes, 0) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadPubkeyLen),
    };
    let lmots_type = match read_u32_be(bytes, 4) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadPubkeyLen),
    };
    let height = match tree_height_from_typecode(lms_type) {
        Some(h) => h,
        None => return Err(PqcLmsCoreError::BadPubkeyType),
    };
    if lmots_type != LMOTS_SHAKE_N32_W8 {
        return Err(PqcLmsCoreError::BadPubkeyType);
    }
    let mut tree_i = [0u8; 16];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() == LMS_PUBKEY_BYTES,
            0 <= i <= 16,
            forall|k: int| 0 <= k < i as int ==> #[trigger] tree_i@[k] == bytes@[8 + k],
        decreases 16 - i,
    ))]
    while i < 16 {
        tree_i[i] = bytes[8 + i];
        i = i + 1;
    }
    let mut root = [0u8; 32];
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() == LMS_PUBKEY_BYTES,
            0 <= j <= 32,
            forall|k: int| 0 <= k < j as int ==> #[trigger] root@[k] == bytes@[24 + k],
        decreases 32 - j,
    ))]
    while j < 32 {
        root[j] = bytes[24 + j];
        j = j + 1;
    }
    Ok(CoreLmsPubkey {
        height,
        lmots_type,
        tree_i,
        root,
    })
}

/// Validate SP 800-208 LMS signature wire framing (`1292` B for `H5`, `1452` B for `H10`),
/// typecodes, and leaf index `q < 2^H`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(hdr) => {
                bytes@.len() == spec_lms_sig_bytes(hdr.height)
                    && bytes@.len() >= LMS_SIG_PREFIX_BYTES
                    && hdr.q == spec_u32_be(bytes@, 0)
                    && hdr.lmots_type == LMOTS_SHAKE_N32_W8
                    && spec_u32_be(bytes@, 4) == LMOTS_SHAKE_N32_W8
                    && spec_height_from_typecode(spec_u32_be(bytes@, 1128)) == Some(hdr.height)
                    && hdr.q < spec_lms_max_leaves(hdr.height)
            },
            Err(_) => {
                bytes@.len() < LMS_SIG_PREFIX_BYTES
                    || spec_height_from_typecode(spec_u32_be(bytes@, 1128)).is_none()
                    || spec_u32_be(bytes@, 4) != LMOTS_SHAKE_N32_W8
                    || match spec_height_from_typecode(spec_u32_be(bytes@, 1128)) {
                        Some(h) => {
                            bytes@.len() != spec_lms_sig_bytes(h)
                                || spec_u32_be(bytes@, 0) >= spec_lms_max_leaves(h)
                        },
                        None => true,
                    }
            },
        }
))]
pub fn validate_lms_signature_wire(bytes: &[u8]) -> Result<CoreLmsSigHeader, PqcLmsCoreError> {
    if bytes.len() < LMS_SIG_PREFIX_BYTES {
        return Err(PqcLmsCoreError::BadSigLen);
    }
    let q = match read_u32_be(bytes, 0) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadSigLen),
    };
    let lmots_type = match read_u32_be(bytes, 4) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadSigLen),
    };
    let lms_type = match read_u32_be(bytes, 1128) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadSigLen),
    };
    let height = match tree_height_from_typecode(lms_type) {
        Some(h) => h,
        None => return Err(PqcLmsCoreError::BadSigType),
    };
    if lmots_type != LMOTS_SHAKE_N32_W8 {
        return Err(PqcLmsCoreError::BadSigType);
    }
    if bytes.len() != lms_signature_wire_bytes(height) {
        return Err(PqcLmsCoreError::BadSigLen);
    }
    if q >= lms_max_leaves(height) {
        return Err(PqcLmsCoreError::OobLeaf);
    }
    Ok(CoreLmsSigHeader {
        height,
        q,
        lmots_type,
    })
}

/// Winternitz checksum `Q || u16be(sum_{k=0..31}(255 - Q[k]))` for `LMOTS_SHAKE_N32_W8` (`ls = 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        forall|k: int| 0 <= k < 32 ==> #[trigger] res@[k] == q_hash@[k],
))]
pub fn lmots_q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
    let mut sum: u16 = 0;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= 32,
            (sum as int) <= (k as int) * 255,
        decreases 32 - k,
    ))]
    while k < 32 {
        let diff: u16 = 255u16 - (q_hash[k] as u16);
        sum = sum + diff;
        k = k + 1;
    }
    let mut out = [0u8; LMOTS_P];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|m: int| 0 <= m < i as int ==> #[trigger] out@[m] == q_hash@[m],
        decreases 32 - i,
    ))]
    while i < 32 {
        out[i] = q_hash[i];
        i = i + 1;
    }
    let cksm = u16_to_be2(sum);
    out[32] = cksm[0];
    out[33] = cksm[1];
    out
}

/// Single LM-OTS chain step: `SHAKE256_32(I || u32be(q) || u16be(i) || u8(j) || tmp)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn lmots_chain_step(
    tree_i: &[u8; 16],
    q_be: &[u8; 4],
    i: u16,
    j: u8,
    tmp: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 55];
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 0 <= k <= 16, decreases 16 - k))]
    while k < 16 {
        buf[k] = tree_i[k];
        k = k + 1;
    }
    buf[16] = q_be[0];
    buf[17] = q_be[1];
    buf[18] = q_be[2];
    buf[19] = q_be[3];
    let i_be = u16_to_be2(i);
    buf[20] = i_be[0];
    buf[21] = i_be[1];
    buf[22] = j;
    let mut m: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 0 <= m <= 32, decreases 32 - m))]
    while m < 32 {
        buf[23 + m] = tmp[m];
        m = m + 1;
    }
    shake256_32(&buf)
}

/// Compute `Kc = SHAKE256_32(I || u32be(q) || D_PBLC || z[0] || ... || z[33])`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn lmots_derive_kc(tree_i: &[u8; 16], q_be: &[u8; 4], zs: &[[u8; 32]; LMOTS_P]) -> [u8; 32] {
    let mut buf = [0u8; 22 + LMOTS_P * 32];
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 0 <= k <= 16, decreases 16 - k))]
    while k < 16 {
        buf[k] = tree_i[k];
        k = k + 1;
    }
    buf[16] = q_be[0];
    buf[17] = q_be[1];
    buf[18] = q_be[2];
    buf[19] = q_be[3];
    buf[20] = D_PBLC[0];
    buf[21] = D_PBLC[1];
    let mut idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= idx <= LMOTS_P,
        decreases LMOTS_P - idx,
    ))]
    while idx < LMOTS_P {
        let start = 22 + idx * 32;
        let mut b: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= idx < LMOTS_P,
                start == 22 + idx * 32,
                0 <= b <= 32,
            decreases 32 - b,
        ))]
        while b < 32 {
            buf[start + b] = zs[idx][b];
            b = b + 1;
        }
        idx = idx + 1;
    }
    shake256_32(&buf)
}

/// Compute `leaf = SHAKE256_32(I || u32be(2^H + q) || D_LEAF || Kc)`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        q < spec_lms_max_leaves(height),
))]
pub fn lms_leaf_hash(
    tree_i: &[u8; 16],
    height: CoreLmsTreeHeight,
    q: u32,
    kc: &[u8; 32],
) -> [u8; 32] {
    let node_num = lms_max_leaves(height) + q;
    let node_be = u32_to_be4(node_num);
    let mut buf = [0u8; 54];
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 0 <= k <= 16, decreases 16 - k))]
    while k < 16 {
        buf[k] = tree_i[k];
        k = k + 1;
    }
    buf[16] = node_be[0];
    buf[17] = node_be[1];
    buf[18] = node_be[2];
    buf[19] = node_be[3];
    buf[20] = D_LEAF[0];
    buf[21] = D_LEAF[1];
    let mut m: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 0 <= m <= 32, decreases 32 - m))]
    while m < 32 {
        buf[22 + m] = kc[m];
        m = m + 1;
    }
    shake256_32(&buf)
}

/// Compute `internal = SHAKE256_32(I || u32be(r) || D_INTR || left || right)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn lms_internal_hash(
    tree_i: &[u8; 16],
    r: u32,
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let r_be = u32_to_be4(r);
    let mut buf = [0u8; 86];
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 0 <= k <= 16, decreases 16 - k))]
    while k < 16 {
        buf[k] = tree_i[k];
        k = k + 1;
    }
    buf[16] = r_be[0];
    buf[17] = r_be[1];
    buf[18] = r_be[2];
    buf[19] = r_be[3];
    buf[20] = D_INTR[0];
    buf[21] = D_INTR[1];
    let mut m: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 0 <= m <= 32, decreases 32 - m))]
    while m < 32 {
        buf[22 + m] = left[m];
        buf[54 + m] = right[m];
        m = m + 1;
    }
    shake256_32(&buf)
}

/// Compute candidate SP 800-208 LMS Merkle root `Tc` directly from wire signature bytes
/// and message (`msg.len() <= LMS_MAX_MSG_BYTES`) with zero heap allocation.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> msg@.len() <= LMS_MAX_MSG_BYTES,
))]
pub fn lms_compute_root_from_wire(
    tree_i: &[u8; 16],
    sig_bytes: &[u8],
    msg: &[u8],
) -> Result<[u8; 32], PqcLmsCoreError> {
    if msg.len() > LMS_MAX_MSG_BYTES {
        return Err(PqcLmsCoreError::MsgTooLong);
    }
    let hdr = match validate_lms_signature_wire(sig_bytes) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    let q = hdr.q;
    let height = hdr.height;
    let q_be = u32_to_be4(q);

    // Exact domain framing: I[16] || u32be(q)[4] || D_MESG[2] || C[32] || msg[msg.len()]
    let q_in_len = 54 + msg.len();
    let mut q_in_buf = [0u8; 54 + LMS_MAX_MSG_BYTES];
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 0 <= k <= 16, decreases 16 - k))]
    while k < 16 {
        q_in_buf[k] = tree_i[k];
        k = k + 1;
    }
    q_in_buf[16] = q_be[0];
    q_in_buf[17] = q_be[1];
    q_in_buf[18] = q_be[2];
    q_in_buf[19] = q_be[3];
    q_in_buf[20] = D_MESG[0];
    q_in_buf[21] = D_MESG[1];
    let mut ci: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sig_bytes@.len() >= LMS_SIG_PREFIX_BYTES,
            0 <= ci <= 32,
        decreases 32 - ci,
    ))]
    while ci < 32 {
        q_in_buf[22 + ci] = sig_bytes[8 + ci];
        ci = ci + 1;
    }
    let mut mi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            msg@.len() <= LMS_MAX_MSG_BYTES,
            0 <= mi <= msg@.len(),
        decreases msg@.len() - mi,
    ))]
    while mi < msg.len() {
        q_in_buf[54 + mi] = msg[mi];
        mi = mi + 1;
    }
    let (q_in_slice, _) = q_in_buf.split_at(q_in_len);
    let q_hash = shake256_32(q_in_slice);
    let q_cksm = lmots_q_with_cksm(&q_hash);

    // Complete all 34 Winternitz hash chains
    let mut zs = [[0u8; 32]; LMOTS_P];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sig_bytes@.len() >= LMS_SIG_PREFIX_BYTES,
            0 <= i <= LMOTS_P,
        decreases LMOTS_P - i,
    ))]
    while i < LMOTS_P {
        let a = q_cksm[i];
        let y_start = 40 + i * 32;
        let mut tmp = [0u8; 32];
        let mut bi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                sig_bytes@.len() >= LMS_SIG_PREFIX_BYTES,
                0 <= i < LMOTS_P,
                y_start == 40 + i * 32,
                0 <= bi <= 32,
            decreases 32 - bi,
        ))]
        while bi < 32 {
            tmp[bi] = sig_bytes[y_start + bi];
            bi = bi + 1;
        }
        let mut j: u8 = a;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= 255u8,
            decreases 255u8 - j,
        ))]
        while j < 255u8 {
            tmp = lmots_chain_step(tree_i, &q_be, i as u16, j, &tmp);
            j = j + 1;
        }
        zs[i] = tmp;
        i = i + 1;
    }

    let kc = lmots_derive_kc(tree_i, &q_be, &zs);
    let mut node_num = lms_max_leaves(height) + q;
    let mut cur = lms_leaf_hash(tree_i, height, q, &kc);

    let levels = lms_tree_height_levels(height);
    let mut lvl: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            levels == spec_lms_height(height),
            sig_bytes@.len() == spec_lms_sig_bytes(height),
            0 <= lvl <= levels,
        decreases levels - lvl,
    ))]
    while lvl < levels {
        let p_start = LMS_SIG_PREFIX_BYTES + lvl * 32;
        let mut sibling = [0u8; 32];
        let mut bi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                levels == spec_lms_height(height),
                sig_bytes@.len() == spec_lms_sig_bytes(height),
                0 <= lvl < levels,
                p_start == LMS_SIG_PREFIX_BYTES + lvl * 32,
                0 <= bi <= 32,
            decreases 32 - bi,
        ))]
        while bi < 32 {
            sibling[bi] = sig_bytes[p_start + bi];
            bi = bi + 1;
        }
        let is_odd = (node_num & 1u32) == 1u32;
        node_num = node_num >> 1u32;
        cur = if is_odd {
            lms_internal_hash(tree_i, node_num, &sibling, &cur)
        } else {
            lms_internal_hash(tree_i, node_num, &cur, &sibling)
        };
        lvl = lvl + 1;
    }
    Ok(cur)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a == b),
))]
#[inline]
fn tree_height_eq(a: CoreLmsTreeHeight, b: CoreLmsTreeHeight) -> bool {
    match (a, b) {
        (CoreLmsTreeHeight::H5, CoreLmsTreeHeight::H5)
        | (CoreLmsTreeHeight::H10, CoreLmsTreeHeight::H10) => true,
        (CoreLmsTreeHeight::H5, CoreLmsTreeHeight::H10)
        | (CoreLmsTreeHeight::H10, CoreLmsTreeHeight::H5) => false,
    }
}

/// Complete single-level SP 800-208 `LMS_SHAKE_M32_H5`/`H10` + `LMOTS_SHAKE_N32_W8`
/// signature verification on wire bytes using constant-time [`ct_root_eq`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(hdr) => {
                msg@.len() <= LMS_MAX_MSG_BYTES
                    && pubkey_bytes@.len() == LMS_PUBKEY_BYTES
                    && sig_bytes@.len() == spec_lms_sig_bytes(hdr.height)
                    && hdr.q < spec_lms_max_leaves(hdr.height)
                    && hdr.lmots_type == LMOTS_SHAKE_N32_W8
            },
            Err(_) => true,
        }
))]
pub fn verify_lms_signature_wire(
    pubkey_bytes: &[u8],
    sig_bytes: &[u8],
    msg: &[u8],
) -> Result<CoreLmsSigHeader, PqcLmsCoreError> {
    if msg.len() > LMS_MAX_MSG_BYTES {
        return Err(PqcLmsCoreError::MsgTooLong);
    }
    let pk = match parse_lms_pubkey_wire(pubkey_bytes) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let sig_hdr = match validate_lms_signature_wire(sig_bytes) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    if !tree_height_eq(sig_hdr.height, pk.height) {
        return Err(PqcLmsCoreError::BadSigType);
    }
    let computed_root = match lms_compute_root_from_wire(&pk.tree_i, sig_bytes, msg) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    if !ct_root_eq(&computed_root, &pk.root) {
        return Err(PqcLmsCoreError::RootMismatch);
    }
    Ok(sig_hdr)
}

/// Complete 2-level SP 800-208 / RFC 8554 §6 HSS (`L = 2`, `nsp = 1`) signature verification
/// on wire bytes (`60`-byte HSS root pubkey, `2644`-byte `H5` or `2964`-byte `H10` HSS sig).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => {
                root_pk_bytes@.len() == HSS_PUBKEY_BYTES
                    && spec_u32_be(root_pk_bytes@, 0) == HSS_L2_LEVELS
                    && sig_bytes@.len() == spec_hss_l2_sig_bytes(v.height)
                    && spec_u32_be(sig_bytes@, 0) == HSS_L2_NSP
                    && msg@.len() <= LMS_MAX_MSG_BYTES
                    && v.level0_q < spec_lms_max_leaves(v.height)
                    && v.level1_q < spec_lms_max_leaves(v.height)
            },
            Err(_) => true,
        }
))]
pub fn verify_hss_l2_signature_wire(
    root_pk_bytes: &[u8],
    sig_bytes: &[u8],
    msg: &[u8],
) -> Result<CoreHssL2Verified, PqcLmsCoreError> {
    if root_pk_bytes.len() != HSS_PUBKEY_BYTES {
        return Err(PqcLmsCoreError::BadHssPubkeyLen);
    }
    let levels = match read_u32_be(root_pk_bytes, 0) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadHssPubkeyLen),
    };
    if levels != HSS_L2_LEVELS {
        return Err(PqcLmsCoreError::BadHssLevels);
    }
    let (_, top_pk_slice) = root_pk_bytes.split_at(4);
    let top_pk = match parse_lms_pubkey_wire(top_pk_slice) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };

    if sig_bytes.len() < 4 + LMS_SIG_PREFIX_BYTES {
        return Err(PqcLmsCoreError::BadHssSigLen);
    }
    let nsp = match read_u32_be(sig_bytes, 0) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadHssSigLen),
    };
    if nsp != HSS_L2_NSP {
        return Err(PqcLmsCoreError::BadHssNsp);
    }
    let sig0_lms_type = match read_u32_be(sig_bytes, 4 + 1128) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadHssSigLen),
    };
    let sig0_height = match tree_height_from_typecode(sig0_lms_type) {
        Some(h) => h,
        None => return Err(PqcLmsCoreError::BadSigType),
    };
    let sig0_len = lms_signature_wire_bytes(sig0_height);
    let expected_total = 4 + sig0_len + LMS_PUBKEY_BYTES + sig0_len;
    if sig_bytes.len() != expected_total {
        return Err(PqcLmsCoreError::BadHssSigLen);
    }

    let (_, after_nsp) = sig_bytes.split_at(4);
    let (sig0_slice, after_sig0) = after_nsp.split_at(sig0_len);
    let (child_pk_slice, sig1_slice) = after_sig0.split_at(LMS_PUBKEY_BYTES);

    let child_pk = match parse_lms_pubkey_wire(child_pk_slice) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let sig1_hdr = match validate_lms_signature_wire(sig1_slice) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };

    if !tree_height_eq(sig0_height, top_pk.height)
        || !tree_height_eq(child_pk.height, top_pk.height)
        || !tree_height_eq(sig1_hdr.height, top_pk.height)
    {
        return Err(PqcLmsCoreError::HssHeightMismatch);
    }

    let lvl0 = match verify_lms_signature_wire(top_pk_slice, sig0_slice, child_pk_slice) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    let lvl1 = match verify_lms_signature_wire(child_pk_slice, sig1_slice, msg) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };

    Ok(CoreHssL2Verified {
        height: top_pk.height,
        level0_q: lvl0.q,
        level1_q: lvl1.q,
    })
}

/// Pinned BLAKE3-256 digest of the forbidden dev/CI LMS public key (`pins/dev-ci-lms-pubkey.json`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
const CORE_DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = [
    0x68, 0xb0, 0x37, 0xbd, 0x70, 0xad, 0xb2, 0xf7,
    0x5b, 0x65, 0x67, 0x68, 0x00, 0xf5, 0xb6, 0xb3,
    0x62, 0x38, 0x52, 0xfc, 0x83, 0x98, 0x41, 0x52,
    0x76, 0x36, 0x8c, 0xce, 0x70, 0xf5, 0x4a, 0xd8,
];

/// Validated SP 800-208 / RFC 8554 2-level HSS signature wire layout (`L = 2`, `nsp = 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreHssL2SigWireLayout {
    pub height: CoreLmsTreeHeight,
    pub sig0_end: usize,
    pub child_pk_end: usize,
    pub level0_q: u32,
    pub level1_q: u32,
}

/// Constant-time 32-byte digest comparison (`res <==> a@ == b@`) via branchless XOR-OR
/// accumulator with zero secret-dependent early exit.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@ == b@),
))]
pub fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let eq = ct_root_eq(a, b);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(eq <==> (a@ =~= b@));
        assert((a@ =~= b@) <==> (a@ == b@));
    }
    eq
}

/// Constant-time dev/CI LMS public-key BLAKE3-256 firewall check
/// (`res <==> digest@ == CORE_DEV_CI_LMS_PUBKEY_BLAKE3@`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (digest@ == [
            0x68u8, 0xb0u8, 0x37u8, 0xbdu8, 0x70u8, 0xadu8, 0xb2u8, 0xf7u8,
            0x5bu8, 0x65u8, 0x67u8, 0x68u8, 0x00u8, 0xf5u8, 0xb6u8, 0xb3u8,
            0x62u8, 0x38u8, 0x52u8, 0xfcu8, 0x83u8, 0x98u8, 0x41u8, 0x52u8,
            0x76u8, 0x36u8, 0x8cu8, 0xceu8, 0x70u8, 0xf5u8, 0x4au8, 0xd8u8,
        ]@),
))]
pub fn is_dev_ci_digest_ct(digest: &[u8; 32]) -> bool {
    ct_eq_32(digest, &CORE_DEV_CI_LMS_PUBKEY_BLAKE3)
}

/// Compute the `LMOTS_SHAKE_N32_W8` Winternitz checksum `sum_{k=0..31} (255 - q_hash[k])`
/// with a Verus-proved strict `<= 8160` (`32 * 255`) non-overflow upper bound.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= 8160u16,
))]
pub fn lmots_checksum_u16_bounded(q_hash: &[u8; 32]) -> u16 {
    let mut sum: u16 = 0;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= 32,
            (sum as int) <= (k as int) * 255,
        decreases 32 - k,
    ))]
    while k < 32 {
        let diff: u16 = 255u16 - (q_hash[k] as u16);
        sum = sum + diff;
        k = k + 1;
    }
    sum
}

/// Parse and validate a 60-byte SP 800-208 / RFC 8554 2-level HSS public key
/// (`u32be(L = 2) || top_pk[56]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(pk) => {
                bytes@.len() == HSS_PUBKEY_BYTES
                    && spec_u32_be(bytes@, 0) == HSS_L2_LEVELS
                    && spec_height_from_typecode(spec_u32_be(bytes@, 4)) == Some(pk.height)
                    && pk.lmots_type == LMOTS_SHAKE_N32_W8
                    && spec_u32_be(bytes@, 8) == LMOTS_SHAKE_N32_W8
                    && (forall|k: int| 0 <= k < 16 ==> #[trigger] pk.tree_i@[k] == bytes@[12 + k])
                    && (forall|k: int| 0 <= k < 32 ==> #[trigger] pk.root@[k] == bytes@[28 + k])
            },
            Err(PqcLmsCoreError::BadHssPubkeyLen) => bytes@.len() != HSS_PUBKEY_BYTES,
            Err(PqcLmsCoreError::BadHssLevels) => {
                bytes@.len() == HSS_PUBKEY_BYTES
                    && spec_u32_be(bytes@, 0) != HSS_L2_LEVELS
            },
            Err(PqcLmsCoreError::BadPubkeyType) => {
                bytes@.len() == HSS_PUBKEY_BYTES
                    && spec_u32_be(bytes@, 0) == HSS_L2_LEVELS
                    && (spec_height_from_typecode(spec_u32_be(bytes@, 4)).is_none()
                        || spec_u32_be(bytes@, 8) != LMOTS_SHAKE_N32_W8)
            },
            Err(_) => false,
        }
))]
pub fn parse_hss_l2_pubkey_wire(bytes: &[u8]) -> Result<CoreLmsPubkey, PqcLmsCoreError> {
    if bytes.len() != HSS_PUBKEY_BYTES {
        return Err(PqcLmsCoreError::BadHssPubkeyLen);
    }
    let levels = match read_u32_be(bytes, 0) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadHssPubkeyLen),
    };
    if levels != HSS_L2_LEVELS {
        return Err(PqcLmsCoreError::BadHssLevels);
    }
    let (_, top_pk_slice) = bytes.split_at(4);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(top_pk_slice@.len() == LMS_PUBKEY_BYTES);
        assert(forall|k: int| 0 <= k < LMS_PUBKEY_BYTES as int ==> top_pk_slice@[k] == bytes@[4 + k]);
        assert(spec_u32_be(top_pk_slice@, 0) == spec_u32_be(bytes@, 4));
        assert(spec_u32_be(top_pk_slice@, 4) == spec_u32_be(bytes@, 8));
    }
    match parse_lms_pubkey_wire(top_pk_slice) {
        Ok(pk) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: int| 0 <= k < 16 implies pk.tree_i@[k] == bytes@[12 + k] by {
                    assert(pk.tree_i@[k] == top_pk_slice@[8 + k]);
                    assert(top_pk_slice@[8 + k] == bytes@[4 + (8 + k)]);
                };
                assert forall|k: int| 0 <= k < 32 implies pk.root@[k] == bytes@[28 + k] by {
                    assert(pk.root@[k] == top_pk_slice@[24 + k]);
                    assert(top_pk_slice@[24 + k] == bytes@[4 + (24 + k)]);
                };
            }
            Ok(pk)
        }
        Err(PqcLmsCoreError::BadPubkeyType) => Err(PqcLmsCoreError::BadPubkeyType),
        Err(_) => Err(PqcLmsCoreError::BadHssPubkeyLen),
    }
}

/// Validate SP 800-208 / RFC 8554 2-level HSS signature wire framing (`nsp == 1`, exact
/// `sig_0 || child_pk || sig_1` bounds, equal tree heights, and leaf indices `q0, q1 < 2^H`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(lay) => {
                bytes@.len() == spec_hss_l2_sig_bytes(lay.height)
                    && spec_u32_be(bytes@, 0) == HSS_L2_NSP
                    && lay.sig0_end == 4 + spec_lms_sig_bytes(lay.height)
                    && lay.child_pk_end == lay.sig0_end + LMS_PUBKEY_BYTES
                    && lay.child_pk_end + spec_lms_sig_bytes(lay.height) == bytes@.len()
                    && lay.level0_q < spec_lms_max_leaves(lay.height)
                    && lay.level1_q < spec_lms_max_leaves(lay.height)
            },
            Err(_) => true,
        }
))]
pub fn validate_hss_l2_signature_wire(bytes: &[u8]) -> Result<CoreHssL2SigWireLayout, PqcLmsCoreError> {
    if bytes.len() < 4 + LMS_SIG_PREFIX_BYTES {
        return Err(PqcLmsCoreError::BadHssSigLen);
    }
    let nsp = match read_u32_be(bytes, 0) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadHssSigLen),
    };
    if nsp != HSS_L2_NSP {
        return Err(PqcLmsCoreError::BadHssNsp);
    }
    let sig0_lms_type = match read_u32_be(bytes, 4 + 1128) {
        Some(v) => v,
        None => return Err(PqcLmsCoreError::BadHssSigLen),
    };
    let sig0_height = match tree_height_from_typecode(sig0_lms_type) {
        Some(h) => h,
        None => return Err(PqcLmsCoreError::BadSigType),
    };
    let sig0_len = lms_signature_wire_bytes(sig0_height);
    let sig0_end = 4 + sig0_len;
    let child_pk_end = sig0_end + LMS_PUBKEY_BYTES;
    let expected_total = child_pk_end + sig0_len;
    if bytes.len() != expected_total {
        return Err(PqcLmsCoreError::BadHssSigLen);
    }
    let (_, after_nsp) = bytes.split_at(4);
    let (sig0_slice, after_sig0) = after_nsp.split_at(sig0_len);
    let (child_pk_slice, sig1_slice) = after_sig0.split_at(LMS_PUBKEY_BYTES);

    let sig0_hdr = match validate_lms_signature_wire(sig0_slice) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    let child_pk = match parse_lms_pubkey_wire(child_pk_slice) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let sig1_hdr = match validate_lms_signature_wire(sig1_slice) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    if !tree_height_eq(sig0_hdr.height, sig0_height)
        || !tree_height_eq(child_pk.height, sig0_height)
        || !tree_height_eq(sig1_hdr.height, sig0_height)
    {
        return Err(PqcLmsCoreError::HssHeightMismatch);
    }
    Ok(CoreHssL2SigWireLayout {
        height: sig0_height,
        sig0_end,
        child_pk_end,
        level0_q: sig0_hdr.q,
        level1_q: sig1_hdr.q,
    })
}
