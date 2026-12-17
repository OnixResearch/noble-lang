//! Verus-verified Pure `#![no_std]` Zero-Dependency BLAKE3-256 Compression,
//! CV Chaining, Merkle Tree Hashing, and Domain-Framed Hashing Core
//! (`noble-pcc-elf-core`).
//!
//! Single-source design verified by Verus (`--no-cheating`) and compiled by
//! `rustc` with ZERO external dependencies, ZERO `std`, ZERO `alloc`,
//! ZERO `unsafe`, ZERO `#[allow(...)]`, ZERO proof bypasses, and ZERO `..`
//! struct wildcards.
//!
//! Bit-exact against the official BLAKE3-256 specification (RFC/BLAKE3 v1)
//! and `verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean`
//! (`blake3G`, `blake3Round`, `blake3PermMsg`, `blake3CompressSpec`,
//! `blake3CompressSpecBytes`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// BLAKE3-256 standard digest byte length (`32` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BLAKE3_OUT_LEN: usize = 32;

/// BLAKE3 block byte length (`64` bytes = `16` little-endian `u32` words).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BLAKE3_BLOCK_LEN: usize = 64;

/// BLAKE3 chunk byte length (`1024` bytes = `16` blocks).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BLAKE3_CHUNK_LEN: usize = 1024;

/// BLAKE3 domain flag `CHUNK_START` (`1 << 0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BLAKE3_CHUNK_START: u32 = 1 << 0;

/// BLAKE3 domain flag `CHUNK_END` (`1 << 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BLAKE3_CHUNK_END: u32 = 1 << 1;

/// BLAKE3 domain flag `PARENT` (`1 << 2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BLAKE3_PARENT: u32 = 1 << 2;

/// BLAKE3 domain flag `ROOT` (`1 << 3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BLAKE3_ROOT: u32 = 1 << 3;

/// Maximum Merkle CV stack depth (`54` chaining values covers `2^54` chunks = `2^64` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BLAKE3_CV_STACK_CAP: usize = 54;

/// Official BLAKE3 initialization vector (`8` `u32` words matching `blake3IV` in Lean).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BLAKE3_IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

#[cfg(verus_keep_ghost)]
verus! {

/// Pure 32-bit right rotation matching `BitVec.rotateRight` in `NobleBlake3FastByteProof.lean`.
pub open spec fn spec_rotr32(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (sub(32u32, n)))
}

/// Pure little-endian decode of 4 bytes into a `u32`.
pub open spec fn spec_u32_from_le4(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)
}

/// Pure little-endian encode of a `u32` into 4 bytes (matching `u32LeBytes` in Lean).
pub open spec fn spec_u32_to_le4(v: u32) -> [u8; 4] {
    [
        (v & 0xffu32) as u8,
        ((v >> 8u32) & 0xffu32) as u8,
        ((v >> 16u32) & 0xffu32) as u8,
        ((v >> 24u32) & 0xffu32) as u8,
    ]
}

/// Pure BLAKE3 quarter-round `G` matching `blake3G` in `NobleBlake3FastByteProof.lean`.
#[verifier::opaque]
pub open spec fn spec_blake3_g(
    va: u32,
    vb: u32,
    vc: u32,
    vd: u32,
    mx: u32,
    my: u32,
) -> (u32, u32, u32, u32) {
    let a1 = va.wrapping_add(vb).wrapping_add(mx);
    let d1 = spec_rotr32(vd ^ a1, 16u32);
    let c1 = vc.wrapping_add(d1);
    let b1 = spec_rotr32(vb ^ c1, 12u32);
    let a2 = a1.wrapping_add(b1).wrapping_add(my);
    let d2 = spec_rotr32(d1 ^ a2, 8u32);
    let c2 = c1.wrapping_add(d2);
    let b2 = spec_rotr32(b1 ^ c2, 7u32);
    (a2, b2, c2, d2)
}

/// Pure BLAKE3 single round matching `blake3Round` in `NobleBlake3FastByteProof.lean`.
#[verifier::opaque]
pub open spec fn spec_blake3_round(state: [u32; 16], m: [u32; 16]) -> [u32; 16] {
    let (s0, s4, s8, s12) = spec_blake3_g(state[0], state[4], state[8], state[12], m[0], m[1]);
    let (s1, s5, s9, s13) = spec_blake3_g(state[1], state[5], state[9], state[13], m[2], m[3]);
    let (s2, s6, s10, s14) = spec_blake3_g(state[2], state[6], state[10], state[14], m[4], m[5]);
    let (s3, s7, s11, s15) = spec_blake3_g(state[3], state[7], state[11], state[15], m[6], m[7]);
    let (e0, f1, g2, h3) = spec_blake3_g(s0, s5, s10, s15, m[8], m[9]);
    let (e1, f2, g3, h0) = spec_blake3_g(s1, s6, s11, s12, m[10], m[11]);
    let (e2, f3, g0, h1) = spec_blake3_g(s2, s7, s8, s13, m[12], m[13]);
    let (e3, f0, g1, h2) = spec_blake3_g(s3, s4, s9, s14, m[14], m[15]);
    [e0, e1, e2, e3, f0, f1, f2, f3, g0, g1, g2, g3, h0, h1, h2, h3]
}

/// Pure BLAKE3 message schedule permutation matching `blake3PermMsg` in Lean.
#[verifier::opaque]
pub open spec fn spec_blake3_permute(m: [u32; 16]) -> [u32; 16] {
    [
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13], m[1], m[11], m[12], m[5], m[9], m[14],
        m[15], m[8],
    ]
}

/// Pure 7-round BLAKE3 compression function matching `blake3CompressSpec` in Lean.
#[verifier::opaque]
pub open spec fn spec_blake3_compress(
    cv: [u32; 8],
    block_words: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let state0 = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        BLAKE3_IV[0],
        BLAKE3_IV[1],
        BLAKE3_IV[2],
        BLAKE3_IV[3],
        counter as u32,
        (counter >> 32u64) as u32,
        block_len,
        flags,
    ];
    let s1 = spec_blake3_round(state0, block_words);
    let b2 = spec_blake3_permute(block_words);
    let s2 = spec_blake3_round(s1, b2);
    let b3 = spec_blake3_permute(b2);
    let s3 = spec_blake3_round(s2, b3);
    let b4 = spec_blake3_permute(b3);
    let s4 = spec_blake3_round(s3, b4);
    let b5 = spec_blake3_permute(b4);
    let s5 = spec_blake3_round(s4, b5);
    let b6 = spec_blake3_permute(b5);
    let s6 = spec_blake3_round(s5, b6);
    let b7 = spec_blake3_permute(b6);
    let s = spec_blake3_round(s6, b7);
    [
        s[0] ^ s[8],
        s[1] ^ s[9],
        s[2] ^ s[10],
        s[3] ^ s[11],
        s[4] ^ s[12],
        s[5] ^ s[13],
        s[6] ^ s[14],
        s[7] ^ s[15],
        s[8] ^ cv[0],
        s[9] ^ cv[1],
        s[10] ^ cv[2],
        s[11] ^ cv[3],
        s[12] ^ cv[4],
        s[13] ^ cv[5],
        s[14] ^ cv[6],
        s[15] ^ cv[7],
    ]
}

/// First 8 chaining-value words of a 16-word compression output.
pub open spec fn spec_first_8_words(out: [u32; 16]) -> [u32; 8] {
    [out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7]]
}

/// Concatenated 16-word parent block `[left_cv || right_cv]`.
pub open spec fn spec_parent_block_words(left_cv: [u32; 8], right_cv: [u32; 8]) -> [u32; 16] {
    [
        left_cv[0], left_cv[1], left_cv[2], left_cv[3], left_cv[4], left_cv[5], left_cv[6],
        left_cv[7], right_cv[0], right_cv[1], right_cv[2], right_cv[3], right_cv[4], right_cv[5],
        right_cv[6], right_cv[7],
    ]
}

/// Pure parent chaining value combining left and right child CVs.
pub open spec fn spec_parent_cv(
    left_cv: [u32; 8],
    right_cv: [u32; 8],
    key_words: [u32; 8],
    flags: u32,
) -> [u32; 8] {
    spec_first_8_words(spec_blake3_compress(
        key_words,
        spec_parent_block_words(left_cv, right_cv),
        0u64,
        BLAKE3_BLOCK_LEN as u32,
        BLAKE3_PARENT | flags,
    ))
}

/// Pure byte-for-byte equality on 32-byte digests.
pub open spec fn spec_digest_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == 32 && b.len() == 32 && forall|i: int| 0 <= i < 32 ==> #[trigger] a[i] == b[i]
}

/// Structural invariant on [`Blake3CoreChunkState`].
pub closed spec fn spec_chunk_state_wf(cs: Blake3CoreChunkState) -> bool {
    cs.block_len <= 64u8
        && cs.blocks_compressed <= 16u8
        && (cs.blocks_compressed as int) * 64 + (cs.block_len as int) <= 1024
}

/// Structural invariant on [`Blake3CoreHasher`].
pub closed spec fn spec_hasher_wf(h: Blake3CoreHasher) -> bool {
    spec_chunk_state_wf(h.chunk_state) && h.cv_stack_len <= BLAKE3_CV_STACK_CAP as u8
}

proof fn lemma_xor_or_zero_iff(diff: u8, x: u8, y: u8)
    ensures
        ((diff | (x ^ y)) == 0u8) <==> (diff == 0u8 && x == y),
{
    assert(((diff | (x ^ y)) == 0u8) <==> (diff == 0u8 && x == y)) by (bit_vector);
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        1u32 <= n && n < 32u32,
    ensures
        res == spec_rotr32(x, n),
))]
#[inline]
fn rotr32(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (32u32 - n))
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_u32_from_le4(b0, b1, b2, b3),
))]
#[inline]
fn u32_from_le4(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_u32_to_le4(v),
))]
#[inline]
fn u32_to_le4(v: u32) -> [u8; 4] {
    [
        (v & 0xffu32) as u8,
        ((v >> 8u32) & 0xffu32) as u8,
        ((v >> 16u32) & 0xffu32) as u8,
        ((v >> 24u32) & 0xffu32) as u8,
    ]
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[inline]
fn u64_to_le8(v: u64) -> [u8; 8] {
    [
        (v & 0xffu64) as u8,
        ((v >> 8u64) & 0xffu64) as u8,
        ((v >> 16u64) & 0xffu64) as u8,
        ((v >> 24u64) & 0xffu64) as u8,
        ((v >> 32u64) & 0xffu64) as u8,
        ((v >> 40u64) & 0xffu64) as u8,
        ((v >> 48u64) & 0xffu64) as u8,
        ((v >> 56u64) & 0xffu64) as u8,
    ]
}

/// Verus-verified BLAKE3 quarter-round `G` matching [`spec_blake3_g`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_blake3_g(va, vb, vc, vd, mx, my),
))]
#[inline]
pub fn blake3_g(va: u32, vb: u32, vc: u32, vd: u32, mx: u32, my: u32) -> (u32, u32, u32, u32) {
    #[cfg(verus_keep_ghost)]
    proof! { reveal(spec_blake3_g); }
    let a1 = va.wrapping_add(vb).wrapping_add(mx);
    let d1 = rotr32(vd ^ a1, 16);
    let c1 = vc.wrapping_add(d1);
    let b1 = rotr32(vb ^ c1, 12);
    let a2 = a1.wrapping_add(b1).wrapping_add(my);
    let d2 = rotr32(d1 ^ a2, 8);
    let c2 = c1.wrapping_add(d2);
    let b2 = rotr32(b1 ^ c2, 7);
    (a2, b2, c2, d2)
}

/// Verus-verified single BLAKE3 round matching [`spec_blake3_round`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_blake3_round(state, *m),
))]
#[inline]
pub fn blake3_round(state: [u32; 16], m: &[u32; 16]) -> [u32; 16] {
    #[cfg(verus_keep_ghost)]
    proof! { reveal(spec_blake3_round); }
    let (s0, s4, s8, s12) = blake3_g(state[0], state[4], state[8], state[12], m[0], m[1]);
    let (s1, s5, s9, s13) = blake3_g(state[1], state[5], state[9], state[13], m[2], m[3]);
    let (s2, s6, s10, s14) = blake3_g(state[2], state[6], state[10], state[14], m[4], m[5]);
    let (s3, s7, s11, s15) = blake3_g(state[3], state[7], state[11], state[15], m[6], m[7]);
    let (e0, f1, g2, h3) = blake3_g(s0, s5, s10, s15, m[8], m[9]);
    let (e1, f2, g3, h0) = blake3_g(s1, s6, s11, s12, m[10], m[11]);
    let (e2, f3, g0, h1) = blake3_g(s2, s7, s8, s13, m[12], m[13]);
    let (e3, f0, g1, h2) = blake3_g(s3, s4, s9, s14, m[14], m[15]);
    [e0, e1, e2, e3, f0, f1, f2, f3, g0, g1, g2, g3, h0, h1, h2, h3]
}

/// Verus-verified BLAKE3 message schedule permutation matching [`spec_blake3_permute`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_blake3_permute(m),
))]
#[inline]
pub fn blake3_permute(m: [u32; 16]) -> [u32; 16] {
    #[cfg(verus_keep_ghost)]
    proof! { reveal(spec_blake3_permute); }
    [
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13], m[1], m[11], m[12], m[5], m[9], m[14],
        m[15], m[8],
    ]
}

/// Verus-verified 7-round BLAKE3 compression function matching [`spec_blake3_compress`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_blake3_compress(*chaining_value, *block_words, counter, block_len, flags),
))]
pub fn blake3_compress(
    chaining_value: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    #[cfg(verus_keep_ghost)]
    proof! { reveal(spec_blake3_compress); }
    let state0 = [
        chaining_value[0],
        chaining_value[1],
        chaining_value[2],
        chaining_value[3],
        chaining_value[4],
        chaining_value[5],
        chaining_value[6],
        chaining_value[7],
        BLAKE3_IV[0],
        BLAKE3_IV[1],
        BLAKE3_IV[2],
        BLAKE3_IV[3],
        counter as u32,
        (counter >> 32u64) as u32,
        block_len,
        flags,
    ];
    let b1 = *block_words;
    let s1 = blake3_round(state0, &b1);
    let b2 = blake3_permute(b1);
    let s2 = blake3_round(s1, &b2);
    let b3 = blake3_permute(b2);
    let s3 = blake3_round(s2, &b3);
    let b4 = blake3_permute(b3);
    let s4 = blake3_round(s3, &b4);
    let b5 = blake3_permute(b4);
    let s5 = blake3_round(s4, &b5);
    let b6 = blake3_permute(b5);
    let s6 = blake3_round(s5, &b6);
    let b7 = blake3_permute(b6);
    let s = blake3_round(s6, &b7);

    [
        s[0] ^ s[8],
        s[1] ^ s[9],
        s[2] ^ s[10],
        s[3] ^ s[11],
        s[4] ^ s[12],
        s[5] ^ s[13],
        s[6] ^ s[14],
        s[7] ^ s[15],
        s[8] ^ chaining_value[0],
        s[9] ^ chaining_value[1],
        s[10] ^ chaining_value[2],
        s[11] ^ chaining_value[3],
        s[12] ^ chaining_value[4],
        s[13] ^ chaining_value[5],
        s[14] ^ chaining_value[6],
        s[15] ^ chaining_value[7],
    ]
}

/// Verus-verified full 64-byte little-endian compression output matching
/// `blake3CompressSpecBytes` in `NobleBlake3FastByteProof.lean`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        forall|i: int| 0 <= i < 16 ==> {
            let w = (#[trigger] spec_blake3_compress(*chaining_value, *block_words, counter, block_len, flags)[i]);
            let le = spec_u32_to_le4(w);
            res@[i * 4] == le[0]
                && res@[i * 4 + 1] == le[1]
                && res@[i * 4 + 2] == le[2]
                && res@[i * 4 + 3] == le[3]
        },
))]
pub fn blake3_compress_bytes(
    chaining_value: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u8; 64] {
    let words = blake3_compress(chaining_value, block_words, counter, block_len, flags);
    let mut out = [0u8; 64];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 16,
            words == spec_blake3_compress(*chaining_value, *block_words, counter, block_len, flags),
            forall|k: int| 0 <= k < i ==> {
                let le = spec_u32_to_le4(#[trigger] words[k]);
                out@[k * 4] == le[0]
                    && out@[k * 4 + 1] == le[1]
                    && out@[k * 4 + 2] == le[2]
                    && out@[k * 4 + 3] == le[3]
            },
        decreases 16 - i,
    ))]
    while i < 16 {
        let le = u32_to_le4(words[i]);
        let off = i * 4;
        out[off] = le[0];
        out[off + 1] = le[1];
        out[off + 2] = le[2];
        out[off + 3] = le[3];
        i = i + 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_first_8_words(compression_output),
))]
#[inline]
fn first_8_words(compression_output: [u32; 16]) -> [u32; 8] {
    [
        compression_output[0],
        compression_output[1],
        compression_output[2],
        compression_output[3],
        compression_output[4],
        compression_output[5],
        compression_output[6],
        compression_output[7],
    ]
}

/// Verus-verified little-endian decode of a 64-byte BLAKE3 block into 16 `u32` words.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        forall|i: int| 0 <= i < 16 ==>
            (#[trigger] res@[i]) == spec_u32_from_le4(
                bytes@[i * 4],
                bytes@[i * 4 + 1],
                bytes@[i * 4 + 2],
                bytes@[i * 4 + 3],
            ),
))]
pub fn blake3_words_from_le_bytes(bytes: &[u8; 64]) -> [u32; 16] {
    let mut words = [0u32; 16];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 16,
            forall|k: int| 0 <= k < i ==>
                (#[trigger] words@[k]) == spec_u32_from_le4(
                    bytes@[k * 4],
                    bytes@[k * 4 + 1],
                    bytes@[k * 4 + 2],
                    bytes@[k * 4 + 3],
                ),
        decreases 16 - i,
    ))]
    while i < 16 {
        let off = i * 4;
        words[i] = u32_from_le4(
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
        );
        i = i + 1;
    }
    words
}

/// Verus-verified BLAKE3 parent node chaining value combining left and right child CVs.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_parent_cv(left_child_cv, right_child_cv, key_words, flags),
))]
pub fn blake3_parent_cv(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: [u32; 8],
    flags: u32,
) -> [u32; 8] {
    let block_words = [
        left_child_cv[0],
        left_child_cv[1],
        left_child_cv[2],
        left_child_cv[3],
        left_child_cv[4],
        left_child_cv[5],
        left_child_cv[6],
        left_child_cv[7],
        right_child_cv[0],
        right_child_cv[1],
        right_child_cv[2],
        right_child_cv[3],
        right_child_cv[4],
        right_child_cv[5],
        right_child_cv[6],
        right_child_cv[7],
    ];
    first_8_words(blake3_compress(
        &key_words,
        &block_words,
        0,
        BLAKE3_BLOCK_LEN as u32,
        BLAKE3_PARENT | flags,
    ))
}

/// Verus-verified BLAKE3 root parent digest bytes combining left and right child CVs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn blake3_parent_root_bytes(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: [u32; 8],
    flags: u32,
) -> [u8; 32] {
    let block_words = [
        left_child_cv[0],
        left_child_cv[1],
        left_child_cv[2],
        left_child_cv[3],
        left_child_cv[4],
        left_child_cv[5],
        left_child_cv[6],
        left_child_cv[7],
        right_child_cv[0],
        right_child_cv[1],
        right_child_cv[2],
        right_child_cv[3],
        right_child_cv[4],
        right_child_cv[5],
        right_child_cv[6],
        right_child_cv[7],
    ];
    output_root_bytes(&key_words, &block_words, BLAKE3_BLOCK_LEN as u32, BLAKE3_PARENT | flags)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn output_root_bytes(
    input_cv: &[u32; 8],
    block_words: &[u32; 16],
    block_len: u32,
    flags: u32,
) -> [u8; 32] {
    let words = blake3_compress(input_cv, block_words, 0, block_len, flags | BLAKE3_ROOT);
    let mut out = [0u8; 32];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 8,
        decreases 8 - i,
    ))]
    while i < 8 {
        let le = u32_to_le4(words[i]);
        let off = i * 4;
        out[off] = le[0];
        out[off + 1] = le[1];
        out[off + 2] = le[2];
        out[off + 3] = le[3];
        i = i + 1;
    }
    out
}

/// Chunk-level state for [`Blake3CoreHasher`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct Blake3CoreChunkState {
    chaining_value: [u32; 8],
    chunk_counter: u64,
    block: [u8; BLAKE3_BLOCK_LEN],
    block_len: u8,
    blocks_compressed: u8,
    flags: u32,
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        spec_chunk_state_wf(res),
        res.block_len == 0u8,
        res.blocks_compressed == 0u8,
))]
const fn chunk_state_new(
    key_words: [u32; 8],
    chunk_counter: u64,
    flags: u32,
) -> Blake3CoreChunkState {
    Blake3CoreChunkState {
        chaining_value: key_words,
        chunk_counter,
        block: [0u8; BLAKE3_BLOCK_LEN],
        block_len: 0,
        blocks_compressed: 0,
        flags,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Blake3CoreChunkState {
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            spec_chunk_state_wf(*self),
        ensures
            res as int == (self.blocks_compressed as int) * 64 + (self.block_len as int),
            res <= BLAKE3_CHUNK_LEN,
    ))]
    const fn len(&self) -> usize {
        BLAKE3_BLOCK_LEN * (self.blocks_compressed as usize) + (self.block_len as usize)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    const fn start_flag(&self) -> u32 {
        if self.blocks_compressed == 0 {
            BLAKE3_CHUNK_START
        } else {
            0
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_chunk_state_wf(*old(self)),
            (old(self).blocks_compressed as int) * 64
                + (old(self).block_len as int)
                + (input@.len() as int) <= 1024,
        ensures
            spec_chunk_state_wf(*final(self)),
    ))]
    fn update(&mut self, input: &[u8]) {
        let mut off: usize = 0;
        let total = input.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                total == input@.len(),
                0 <= off <= total,
                spec_chunk_state_wf(*self),
                (self.blocks_compressed as int) * 64
                    + (self.block_len as int)
                    + ((total - off) as int) <= 1024,
            decreases total - off,
        ))]
        while off < total {
            if self.block_len as usize == BLAKE3_BLOCK_LEN {
                let block_words = blake3_words_from_le_bytes(&self.block);
                self.chaining_value = first_8_words(blake3_compress(
                    &self.chaining_value,
                    &block_words,
                    self.chunk_counter,
                    BLAKE3_BLOCK_LEN as u32,
                    self.flags | self.start_flag(),
                ));
                self.blocks_compressed = self.blocks_compressed + 1;
                self.block = [0u8; BLAKE3_BLOCK_LEN];
                self.block_len = 0;
            }
            let want = BLAKE3_BLOCK_LEN - (self.block_len as usize);
            let rem = total - off;
            let take = if want < rem { want } else { rem };
            let start = self.block_len as usize;
            let mut j: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    total == input@.len(),
                    off + take <= total,
                    start == self.block_len as usize,
                    start + take <= BLAKE3_BLOCK_LEN,
                    spec_chunk_state_wf(*self),
                    (self.blocks_compressed as int) * 64
                        + (self.block_len as int)
                        + ((total - off) as int) <= 1024,
                    0 <= j <= take,
                decreases take - j,
            ))]
            while j < take {
                self.block[start + j] = input[off + j];
                j = j + 1;
            }
            self.block_len = self.block_len + (take as u8);
            off = off + take;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn chaining_value(&self) -> [u32; 8] {
        let block_words = blake3_words_from_le_bytes(&self.block);
        first_8_words(blake3_compress(
            &self.chaining_value,
            &block_words,
            self.chunk_counter,
            self.block_len as u32,
            self.flags | self.start_flag() | BLAKE3_CHUNK_END,
        ))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn root_bytes(&self) -> [u8; 32] {
        let block_words = blake3_words_from_le_bytes(&self.block);
        output_root_bytes(
            &self.chaining_value,
            &block_words,
            self.block_len as u32,
            self.flags | self.start_flag() | BLAKE3_CHUNK_END,
        )
    }
}

/// Pure `#![no_std]` zero-dependency Verus-verified incremental BLAKE3-256 tree hasher.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct Blake3CoreHasher {
    chunk_state: Blake3CoreChunkState,
    key_words: [u32; 8],
    cv_stack: [[u32; 8]; BLAKE3_CV_STACK_CAP],
    cv_stack_len: u8,
    flags: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Blake3CoreHasher {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        spec_hasher_wf(res),
        res.cv_stack_len == 0u8,
))]
const fn core_hasher_new() -> Blake3CoreHasher {
    Blake3CoreHasher {
        chunk_state: chunk_state_new(BLAKE3_IV, 0, 0),
        key_words: BLAKE3_IV,
        cv_stack: [[0u32; 8]; BLAKE3_CV_STACK_CAP],
        cv_stack_len: 0,
        flags: 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Blake3CoreHasher {
    /// Construct a fresh standard BLAKE3-256 hasher.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[must_use]
    pub const fn new() -> Self {
        core_hasher_new()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).cv_stack_len <= BLAKE3_CV_STACK_CAP as u8,
            final(self).chunk_state == old(self).chunk_state,
    ))]
    fn push_stack(&mut self, cv: [u32; 8]) {
        if (self.cv_stack_len as usize) < BLAKE3_CV_STACK_CAP {
            self.cv_stack[self.cv_stack_len as usize] = cv;
            self.cv_stack_len = self.cv_stack_len + 1;
        } else {
            self.cv_stack_len = BLAKE3_CV_STACK_CAP as u8;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(_res =>
        requires
            old(self).cv_stack_len > 0u8,
            old(self).cv_stack_len <= BLAKE3_CV_STACK_CAP as u8,
        ensures
            final(self).cv_stack_len as int == (old(self).cv_stack_len as int) - 1,
            final(self).chunk_state == old(self).chunk_state,
    ))]
    fn pop_stack(&mut self) -> [u32; 8] {
        self.cv_stack_len = self.cv_stack_len - 1;
        self.cv_stack[self.cv_stack_len as usize]
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).cv_stack_len <= BLAKE3_CV_STACK_CAP as u8,
        ensures
            final(self).cv_stack_len <= BLAKE3_CV_STACK_CAP as u8,
            final(self).chunk_state == old(self).chunk_state,
    ))]
    fn add_chunk_chaining_value(&mut self, new_cv: [u32; 8], total_chunks_in: u64) {
        let mut cv = new_cv;
        let mut total_chunks = total_chunks_in;
        let mut steps: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.cv_stack_len <= BLAKE3_CV_STACK_CAP as u8,
                self.chunk_state == old(self).chunk_state,
                steps <= 64u32,
            decreases 64u32 - steps,
        ))]
        while (total_chunks & 1u64) == 0u64 && self.cv_stack_len > 0u8 && steps < 64u32 {
            let left = self.pop_stack();
            cv = blake3_parent_cv(left, cv, self.key_words, self.flags);
            total_chunks = total_chunks >> 1u64;
            steps = steps + 1u32;
        }
        self.push_stack(cv);
    }

    /// Feed arbitrary bytes into the incremental BLAKE3-256 Merkle tree hasher.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_hasher_wf(*old(self)) ==> spec_hasher_wf(*final(self)),
    ))]
    pub fn update(&mut self, input: &[u8]) {
        if (self.cv_stack_len as usize) > BLAKE3_CV_STACK_CAP
            || self.chunk_state.block_len > 64
            || self.chunk_state.blocks_compressed > 16
            || (self.chunk_state.blocks_compressed as usize) * BLAKE3_BLOCK_LEN
                + (self.chunk_state.block_len as usize)
                > BLAKE3_CHUNK_LEN
        {
            return;
        }
        let total = input.len();
        let mut off: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                total == input@.len(),
                0 <= off <= total,
                spec_hasher_wf(*self),
            decreases total - off,
        ))]
        while off < total {
            if self.chunk_state.len() == BLAKE3_CHUNK_LEN {
                let chunk_cv = self.chunk_state.chaining_value();
                let next_total_chunks = self.chunk_state.chunk_counter.wrapping_add(1);
                self.add_chunk_chaining_value(chunk_cv, next_total_chunks);
                self.chunk_state = chunk_state_new(self.key_words, next_total_chunks, self.flags);
            }
            let want = BLAKE3_CHUNK_LEN - self.chunk_state.len();
            let rem = total - off;
            let take = if want < rem { want } else { rem };
            let (_, tail) = input.split_at(off);
            let (piece, _) = tail.split_at(take);
            self.chunk_state.update(piece);
            off = off + take;
        }
    }

    /// Feed a single byte into the hasher.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_hasher_wf(*old(self)) ==> spec_hasher_wf(*final(self)),
    ))]
    pub fn update_byte(&mut self, b: u8) {
        let arr = [b];
        self.update(&arr);
    }

    /// Feed a little-endian `u64` into the hasher.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_hasher_wf(*old(self)) ==> spec_hasher_wf(*final(self)),
    ))]
    pub fn update_u64_le(&mut self, v: u64) {
        let bytes = u64_to_le8(v);
        self.update(&bytes);
    }

    /// Feed a length-prefixed byte slice `u64_le(bytes.len()) || bytes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_hasher_wf(*old(self)) ==> spec_hasher_wf(*final(self)),
    ))]
    pub fn update_len_prefixed(&mut self, bytes: &[u8]) {
        self.update_u64_le(bytes.len() as u64);
        self.update(bytes);
    }

    /// Finalize and return the 32-byte BLAKE3-256 digest without mutating `self`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[must_use]
    pub fn finalize(&self) -> [u8; 32] {
        let mut remaining = self.cv_stack_len as usize;
        if remaining > BLAKE3_CV_STACK_CAP {
            remaining = BLAKE3_CV_STACK_CAP;
        }
        if remaining == 0 {
            return self.chunk_state.root_bytes();
        }
        let mut right_cv = self.chunk_state.chaining_value();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= remaining <= BLAKE3_CV_STACK_CAP,
            decreases remaining,
        ))]
        while remaining > 1 {
            remaining = remaining - 1;
            right_cv = blake3_parent_cv(
                self.cv_stack[remaining],
                right_cv,
                self.key_words,
                self.flags,
            );
        }
        blake3_parent_root_bytes(self.cv_stack[0], right_cv, self.key_words, self.flags)
    }
}

/// One-shot pure `#![no_std]` BLAKE3-256 digest over an arbitrary byte slice.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[must_use]
pub fn blake3_hash_256(data: &[u8]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(data);
    h.finalize()
}

/// Canonical domain-separated BLAKE3-256 digest:
/// `BLAKE3(domain || 0x00 || u64_le(payload.len()) || payload)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[must_use]
pub fn blake3_hash_domain_framed(domain: &[u8], payload: &[u8]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(domain);
    h.update_byte(0u8);
    h.update_len_prefixed(payload);
    h.finalize()
}

/// Canonical NUL-separated domain BLAKE3-256 digest:
/// `BLAKE3(domain || 0x00 || payload)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[must_use]
pub fn blake3_hash_domain_nul_payload(domain: &[u8], payload: &[u8]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(domain);
    h.update_byte(0u8);
    h.update(payload);
    h.finalize()
}

/// Canonical domain-separated 2-payload BLAKE3-256 digest:
/// `BLAKE3(domain || 0x00 || u64_le(first.len()) || first || u64_le(second.len()) || second)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[must_use]
pub fn blake3_hash_domain_pair(domain: &[u8], first: &[u8], second: &[u8]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(domain);
    h.update_byte(0u8);
    h.update_len_prefixed(first);
    h.update_len_prefixed(second);
    h.finalize()
}

/// Full-32-byte XOR-fold digest equality (zero early-exit branches) proved
/// equivalent to [`spec_digest_eq`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_digest_eq(a@, b@),
))]
#[must_use]
pub fn blake3_digest_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0u8;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k]),
        decreases 32 - i,
    ))]
    while i < 32 {
        let next_diff = diff | (a[i] ^ b[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_xor_or_zero_iff(diff, a@[i as int], b@[i as int]);
        }
        diff = next_diff;
        i = i + 1;
    }
    diff == 0u8
}
