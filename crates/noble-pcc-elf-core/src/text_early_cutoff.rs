//! Verus-verified Pure `#![no_std]` Zero-Dependency `.text` +
//! `noble-pinned-spec-manifest/v2` BLAKE3 Early-Cutoff Evaluator for Floating
//! `.npkg` Tips (`noble-pcc-elf-core`).
//!
//! Security & Proof Boundary:
//! - Single-source design verified by Verus (`--no-cheating`) and compiled by
//!   `rustc` with ZERO dependencies, ZERO `std`, ZERO `alloc`, ZERO `unsafe`,
//!   ZERO `#[allow(...)]`, ZERO proof bypasses, and ZERO `..` struct wildcards.
//! - Computes the exact BLAKE3-256 digest (reference specification, RFC/BLAKE3 v1)
//!   over executable `.text` bytes and the `noble-pinned-spec-manifest/v2` digest.
//! - Proof-only refactors (identical `.text` bytes AND identical `manifest_spec`
//!   digest, with a changed proof attestation digest) hit early cutoff and return
//!   [`FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff`] so the existing
//!   LMS/HSS-signed `.npkg` is reused without triggering a signing ceremony.
//! - Any 1-byte mutation to `.text` OR `manifest_spec` forces
//!   [`FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony`].

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Frozen schema identifier for consumer-pinned `.npkg` spec manifests.
pub const PINNED_SPEC_MANIFEST_SCHEMA_V2: &str = "noble-pinned-spec-manifest/v2";

/// Domain separator for the combined `.text` + `noble-pinned-spec-manifest/v2`
/// floating `.npkg` early-cutoff BLAKE3-256 digest.
pub const TEXT_MANIFEST_CUTOFF_DOMAIN_V1: &[u8] = b"noble-floating-npkg-text-manifest-cutoff/v1";

#[cfg_attr(verus_keep_ghost, verus_verify)]
const PINNED_SPEC_MANIFEST_SCHEMA_V2_BYTES: [u8; 29] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 112u8, 105u8, 110u8, 110u8, 101u8, 100u8, 45u8, 115u8,
    112u8, 101u8, 99u8, 45u8, 109u8, 97u8, 110u8, 105u8, 102u8, 101u8, 115u8, 116u8, 47u8, 118u8,
    50u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TEXT_MANIFEST_CUTOFF_DOMAIN_V1_BYTES: [u8; 43] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 102u8, 108u8, 111u8, 97u8, 116u8, 105u8, 110u8, 103u8,
    45u8, 110u8, 112u8, 107u8, 103u8, 45u8, 116u8, 101u8, 120u8, 116u8, 45u8, 109u8, 97u8, 110u8,
    105u8, 102u8, 101u8, 115u8, 116u8, 45u8, 99u8, 117u8, 116u8, 111u8, 102u8, 102u8, 47u8, 118u8,
    49u8,
];

// ---------------------------------------------------------------------------
// Pure #![no_std] Zero-Dependency BLAKE3-256 Reference Implementation
// ---------------------------------------------------------------------------

#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLAKE3_BLOCK_LEN: usize = 64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLAKE3_CHUNK_LEN: usize = 1024;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLAKE3_CHUNK_START: u32 = 1 << 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLAKE3_CHUNK_END: u32 = 1 << 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLAKE3_PARENT: u32 = 1 << 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLAKE3_ROOT: u32 = 1 << 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLAKE3_CV_STACK_CAP: usize = 54;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLAKE3_IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1u32 <= n && n < 32u32,
))]
#[inline]
fn rotr32(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (32u32 - n))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[inline]
fn u32_from_le4(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[inline]
fn blake3_g_quad(va: u32, vb: u32, vc: u32, vd: u32, mx: u32, my: u32) -> (u32, u32, u32, u32) {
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[inline]
fn blake3_round(state: [u32; 16], m: &[u32; 16]) -> [u32; 16] {
    // Mix columns.
    let (s0, s4, s8, s12) = blake3_g_quad(state[0], state[4], state[8], state[12], m[0], m[1]);
    let (s1, s5, s9, s13) = blake3_g_quad(state[1], state[5], state[9], state[13], m[2], m[3]);
    let (s2, s6, s10, s14) = blake3_g_quad(state[2], state[6], state[10], state[14], m[4], m[5]);
    let (s3, s7, s11, s15) = blake3_g_quad(state[3], state[7], state[11], state[15], m[6], m[7]);
    // Mix diagonals.
    let (s0, s5, s10, s15) = blake3_g_quad(s0, s5, s10, s15, m[8], m[9]);
    let (s1, s6, s11, s12) = blake3_g_quad(s1, s6, s11, s12, m[10], m[11]);
    let (s2, s7, s8, s13) = blake3_g_quad(s2, s7, s8, s13, m[12], m[13]);
    let (s3, s4, s9, s14) = blake3_g_quad(s3, s4, s9, s14, m[14], m[15]);
    [
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
    ]
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[inline]
fn blake3_permute(m: [u32; 16]) -> [u32; 16] {
    [
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13], m[1], m[11], m[12], m[5], m[9], m[14],
        m[15], m[8],
    ]
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn blake3_compress(
    chaining_value: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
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
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    let b1 = *block_words;
    let s1 = blake3_round(state0, &b1); // round 1
    let b2 = blake3_permute(b1);
    let s2 = blake3_round(s1, &b2); // round 2
    let b3 = blake3_permute(b2);
    let s3 = blake3_round(s2, &b3); // round 3
    let b4 = blake3_permute(b3);
    let s4 = blake3_round(s3, &b4); // round 4
    let b5 = blake3_permute(b4);
    let s5 = blake3_round(s4, &b5); // round 5
    let b6 = blake3_permute(b5);
    let s6 = blake3_round(s5, &b6); // round 6
    let b7 = blake3_permute(b6);
    let s = blake3_round(s6, &b7); // round 7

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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn words_from_little_endian_bytes(bytes: &[u8; 64]) -> [u32; 16] {
    let mut words = [0u32; 16];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 16,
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Blake3Output {
    input_chaining_value: [u32; 8],
    block_words: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Blake3Output {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn chaining_value(&self) -> [u32; 8] {
        first_8_words(blake3_compress(
            &self.input_chaining_value,
            &self.block_words,
            self.counter,
            self.block_len,
            self.flags,
        ))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn root_output_bytes(&self) -> [u8; 32] {
        let words = blake3_compress(
            &self.input_chaining_value,
            &self.block_words,
            0,
            self.block_len,
            self.flags | BLAKE3_ROOT,
        );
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
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Blake3ChunkState {
    chaining_value: [u32; 8],
    chunk_counter: u64,
    block: [u8; BLAKE3_BLOCK_LEN],
    block_len: u8,
    blocks_compressed: u8,
    flags: u32,
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.block_len == 0u8,
        res.blocks_compressed == 0u8,
        (res.blocks_compressed as int) * 64 + (res.block_len as int) <= 1024,
))]
const fn blake3_chunk_state_new(
    key_words: [u32; 8],
    chunk_counter: u64,
    flags: u32,
) -> Blake3ChunkState {
    Blake3ChunkState {
        chaining_value: key_words,
        chunk_counter,
        block: [0u8; BLAKE3_BLOCK_LEN],
        block_len: 0,
        blocks_compressed: 0,
        flags,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Blake3ChunkState {

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            self.block_len <= 64u8,
            self.blocks_compressed <= 16u8,
            (self.blocks_compressed as int) * 64 + (self.block_len as int) <= 1024,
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
            old(self).block_len <= 64u8,
            old(self).blocks_compressed <= 16u8,
            (old(self).blocks_compressed as int) * 64 + (old(self).block_len as int) <= 1024,
            (old(self).blocks_compressed as int) * 64 + (old(self).block_len as int)
                + (input@.len() as int) <= 1024,
        ensures
            final(self).block_len <= 64u8,
            final(self).blocks_compressed <= 16u8,
            (final(self).blocks_compressed as int) * 64 + (final(self).block_len as int) <= 1024,
    ))]
    fn update(&mut self, input: &[u8]) {
        let mut off: usize = 0;
        let total = input.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                total == input@.len(),
                0 <= off <= total,
                self.block_len <= 64u8,
                self.blocks_compressed <= 16u8,
                (self.blocks_compressed as int) * 64 + (self.block_len as int)
                    + ((total - off) as int) <= 1024,
            decreases total - off,
        ))]
        while off < total {
            if self.block_len as usize == BLAKE3_BLOCK_LEN {
                let block_words = words_from_little_endian_bytes(&self.block);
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
                    self.block_len <= 64u8,
                    self.blocks_compressed <= 16u8,
                    (self.blocks_compressed as int) * 64 + (self.block_len as int)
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
    fn output(&self) -> Blake3Output {
        let block_words = words_from_little_endian_bytes(&self.block);
        Blake3Output {
            input_chaining_value: self.chaining_value,
            block_words,
            counter: self.chunk_counter,
            block_len: self.block_len as u32,
            flags: self.flags | self.start_flag() | BLAKE3_CHUNK_END,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn parent_output(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: [u32; 8],
    flags: u32,
) -> Blake3Output {
    let mut block_words = [0u32; 16];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 8,
        decreases 8 - i,
    ))]
    while i < 8 {
        block_words[i] = left_child_cv[i];
        block_words[i + 8] = right_child_cv[i];
        i = i + 1;
    }
    Blake3Output {
        input_chaining_value: key_words,
        block_words,
        counter: 0,
        block_len: BLAKE3_BLOCK_LEN as u32,
        flags: BLAKE3_PARENT | flags,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn parent_cv(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: [u32; 8],
    flags: u32,
) -> [u32; 8] {
    parent_output(left_child_cv, right_child_cv, key_words, flags).chaining_value()
}

/// Pure `#![no_std]` zero-dependency incremental BLAKE3-256 hasher.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct Blake3HasherNoStd {
    chunk_state: Blake3ChunkState,
    key_words: [u32; 8],
    cv_stack: [[u32; 8]; BLAKE3_CV_STACK_CAP],
    cv_stack_len: u8,
    flags: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Blake3HasherNoStd {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.cv_stack_len <= BLAKE3_CV_STACK_CAP as u8,
        res.chunk_state.block_len <= 64u8,
        res.chunk_state.blocks_compressed <= 16u8,
        (res.chunk_state.blocks_compressed as int) * 64 + (res.chunk_state.block_len as int) <= 1024,
))]
const fn blake3_hasher_new() -> Blake3HasherNoStd {
    Blake3HasherNoStd {
        chunk_state: blake3_chunk_state_new(BLAKE3_IV, 0, 0),
        key_words: BLAKE3_IV,
        cv_stack: [[0u32; 8]; BLAKE3_CV_STACK_CAP],
        cv_stack_len: 0,
        flags: 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Blake3HasherNoStd {
    /// Create a new standard BLAKE3-256 hasher.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[must_use]
    pub const fn new() -> Self {
        blake3_hasher_new()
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
    fn add_chunk_chaining_value(&mut self, mut new_cv: [u32; 8], mut total_chunks: u64) {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.cv_stack_len <= BLAKE3_CV_STACK_CAP as u8,
                self.chunk_state == old(self).chunk_state,
            decreases self.cv_stack_len,
        ))]
        while (total_chunks & 1) == 0 && self.cv_stack_len > 0 {
            let left = self.pop_stack();
            new_cv = parent_cv(left, new_cv, self.key_words, self.flags);
            total_chunks = total_chunks >> 1;
        }
        self.push_stack(new_cv);
    }

    /// Absorb `input` bytes into the BLAKE3-256 hasher.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
        let mut off: usize = 0;
        let total = input.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                total == input@.len(),
                0 <= off <= total,
                self.cv_stack_len <= BLAKE3_CV_STACK_CAP as u8,
                self.chunk_state.block_len <= 64u8,
                self.chunk_state.blocks_compressed <= 16u8,
                (self.chunk_state.blocks_compressed as int) * 64
                    + (self.chunk_state.block_len as int) <= 1024,
            decreases total - off,
        ))]
        while off < total {
            if self.chunk_state.len() == BLAKE3_CHUNK_LEN {
                let chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter.wrapping_add(1);
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_state = blake3_chunk_state_new(self.key_words, total_chunks, self.flags);
            }

            let cur_len = self.chunk_state.len();
            let want = BLAKE3_CHUNK_LEN - cur_len;
            let rem = total - off;
            let take = if want < rem { want } else { rem };
            let (_, tail) = input.split_at(off);
            let (piece, _) = tail.split_at(take);
            self.chunk_state.update(piece);
            off = off + take;
        }
    }

    /// Finalize and return the 32-byte BLAKE3-256 digest.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[must_use]
    pub fn finalize(&self) -> [u8; 32] {
        let mut output = self.chunk_state.output();
        let mut parent_nodes_remaining = self.cv_stack_len as usize;
        if parent_nodes_remaining > BLAKE3_CV_STACK_CAP {
            parent_nodes_remaining = BLAKE3_CV_STACK_CAP;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                parent_nodes_remaining <= BLAKE3_CV_STACK_CAP,
            decreases parent_nodes_remaining,
        ))]
        while parent_nodes_remaining > 0 {
            parent_nodes_remaining = parent_nodes_remaining - 1;
            output = parent_output(
                self.cv_stack[parent_nodes_remaining],
                output.chaining_value(),
                self.key_words,
                self.flags,
            );
        }
        output.root_output_bytes()
    }
}

/// Compute the exact 32-byte BLAKE3-256 digest of `input` in pure `#![no_std]` with zero dependencies.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[must_use]
pub fn blake3_hash_nostd(input: &[u8]) -> [u8; 32] {
    let mut hasher = Blake3HasherNoStd::new();
    hasher.update(input);
    hasher.finalize()
}

// ---------------------------------------------------------------------------
// Constant-Time Digest Helpers & Fail-Closed Early-Cutoff Types
// ---------------------------------------------------------------------------

#[cfg(verus_keep_ghost)]
verus! {

/// True iff every byte in a 32-byte digest is zero (`[0u8; 32]`).
pub open spec fn spec_is_zero32(d: Seq<u8>) -> bool {
    d.len() == 32 && (forall|i: int| 0 <= i < 32 ==> #[trigger] d[i] == 0u8)
}

/// Bitwise constant-time accumulator lemma for equality checking.
proof fn lemma_or_xor_zero_iff(acc: u8, x: u8, y: u8)
    ensures
        ((acc | (x ^ y)) == 0u8) <==> (acc == 0u8 && x == y),
{
    assert((((acc | (x ^ y)) == 0u8) <==> (acc == 0u8 && x == y))) by (bit_vector);
}

/// Bitwise constant-time accumulator lemma for all-zero checking.
proof fn lemma_or_zero_iff(acc: u8, b: u8)
    ensures
        ((acc | b) == 0u8) <==> (acc == 0u8 && b == 0u8),
{
    assert((((acc | b) == 0u8) <==> (acc == 0u8 && b == 0u8))) by (bit_vector);
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@ =~= b@),
))]
#[inline]
fn ct_eq32(a: &[u8; 32], b: &[u8; 32]) -> bool {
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
            lemma_or_xor_zero_iff(diff, a@[i as int], b@[i as int]);
        }
        diff = next_diff;
        i = i + 1;
    }
    diff == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_zero32(digest@),
))]
#[inline]
fn is_all_zero32(digest: &[u8; 32]) -> bool {
    let mut acc: u8 = 0u8;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            (acc == 0u8) <==> (forall|k: int| 0 <= k < i as int ==> #[trigger] digest@[k] == 0u8),
        decreases 32 - i,
    ))]
    while i < 32 {
        let next_acc = acc | digest[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_or_zero_iff(acc, digest@[i as int]);
        }
        acc = next_acc;
        i = i + 1;
    }
    acc == 0
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn compute_combined_cutoff_digest(
    text_blake3: &[u8; 32],
    text_len: u64,
    manifest_spec_blake3: &[u8; 32],
) -> [u8; 32] {
    let mut h = Blake3HasherNoStd::new();
    let domain_len = u64_to_le8(TEXT_MANIFEST_CUTOFF_DOMAIN_V1_BYTES.len() as u64);
    h.update(&domain_len);
    h.update(&TEXT_MANIFEST_CUTOFF_DOMAIN_V1_BYTES);
    let schema_len = u64_to_le8(PINNED_SPEC_MANIFEST_SCHEMA_V2_BYTES.len() as u64);
    h.update(&schema_len);
    h.update(&PINNED_SPEC_MANIFEST_SCHEMA_V2_BYTES);
    let text_len_le = u64_to_le8(text_len);
    h.update(&text_len_le);
    h.update(text_blake3);
    h.update(manifest_spec_blake3);
    h.finalize()
}

/// Fail-closed error codes returned by the floating `.npkg` early-cutoff evaluator.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextEarlyCutoffError {
    /// Executable `.text` section must be non-empty.
    EmptyTextSection,
    /// `noble-pinned-spec-manifest/v2` bytes must be non-empty.
    EmptyManifestSpecBytes,
    /// Executable `.text` BLAKE3 digest must not be all zeroes.
    ZeroTextDigest,
    /// `noble-pinned-spec-manifest/v2` BLAKE3 digest must not be all zeroes.
    ZeroManifestSpecDigest,
    /// Prior LMS/HSS-signed `.npkg` digest must not be all zeroes.
    ZeroSignedNpkgDigest,
    /// Proof attestation digest must not be all zeroes.
    ZeroProofAttestationDigest,
    /// Declared `combined_cutoff_blake3` disagrees with canonical recomputed digest.
    CombinedDigestMismatch,
}

/// Canonical `.text` + `noble-pinned-spec-manifest/v2` BLAKE3 digest used for
/// floating `.npkg` early-cutoff evaluation.
///
/// Strictly covers ONLY the executable `.text` bytes and the pinned spec manifest
/// digest; theorem/tactic/proof-only artifacts are intentionally excluded so proof-only
/// refactors preserve `combined_cutoff_blake3` and skip unnecessary LMS/HSS ceremonies.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TextManifestDigestV1 {
    /// Exact BLAKE3-256 digest of the executable `.text` bytes.
    pub text_blake3: [u8; 32],
    /// Exact byte length of the executable `.text` section (`> 0`).
    pub text_len: u64,
    /// Exact BLAKE3-256 digest of the `noble-pinned-spec-manifest/v2` document.
    pub manifest_spec_blake3: [u8; 32],
    /// Domain-separated BLAKE3-256 digest binding `.text` + `noble-pinned-spec-manifest/v2`.
    pub combined_cutoff_blake3: [u8; 32],
}

/// Compute [`TextManifestDigestV1`] directly from raw `.text` bytes and raw
/// `noble-pinned-spec-manifest/v2` bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(d) =>
                text_bytes@.len() > 0
                && manifest_spec_bytes@.len() > 0
                && d.text_len == text_bytes@.len() as u64
                && d.text_len > 0u64
                && !spec_is_zero32(d.text_blake3@)
                && !spec_is_zero32(d.manifest_spec_blake3@),
            Err(TextEarlyCutoffError::EmptyTextSection) => text_bytes@.len() == 0,
            Err(TextEarlyCutoffError::EmptyManifestSpecBytes) => {
                text_bytes@.len() > 0 && manifest_spec_bytes@.len() == 0
            },
            Err(TextEarlyCutoffError::ZeroTextDigest)
            | Err(TextEarlyCutoffError::ZeroManifestSpecDigest) => {
                text_bytes@.len() > 0 && manifest_spec_bytes@.len() > 0
            },
            Err(_) => false,
        },
))]
pub fn compute_text_manifest_digest(
    text_bytes: &[u8],
    manifest_spec_bytes: &[u8],
) -> Result<TextManifestDigestV1, TextEarlyCutoffError> {
    if text_bytes.len() == 0 {
        return Err(TextEarlyCutoffError::EmptyTextSection);
    }
    if manifest_spec_bytes.len() == 0 {
        return Err(TextEarlyCutoffError::EmptyManifestSpecBytes);
    }
    let text_blake3 = blake3_hash_nostd(text_bytes);
    let manifest_spec_blake3 = blake3_hash_nostd(manifest_spec_bytes);
    let text_len = text_bytes.len() as u64;
    text_manifest_digest_from_digests(text_blake3, text_len, manifest_spec_blake3)
}

/// Compute [`TextManifestDigestV1`] from raw `.text` bytes and a pre-hashed
/// `noble-pinned-spec-manifest/v2` BLAKE3-256 digest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(d) =>
                text_bytes@.len() > 0
                && d.text_len == text_bytes@.len() as u64
                && d.text_len > 0u64
                && !spec_is_zero32(d.text_blake3@)
                && !spec_is_zero32(d.manifest_spec_blake3@)
                && d.manifest_spec_blake3 == manifest_spec_blake3,
            Err(TextEarlyCutoffError::EmptyTextSection) => text_bytes@.len() == 0,
            Err(TextEarlyCutoffError::ZeroManifestSpecDigest) => {
                text_bytes@.len() > 0 && spec_is_zero32(manifest_spec_blake3@)
            },
            Err(TextEarlyCutoffError::ZeroTextDigest) => text_bytes@.len() > 0,
            Err(_) => false,
        },
))]
pub fn text_manifest_digest_from_text_and_manifest_digest(
    text_bytes: &[u8],
    manifest_spec_blake3: [u8; 32],
) -> Result<TextManifestDigestV1, TextEarlyCutoffError> {
    if text_bytes.len() == 0 {
        return Err(TextEarlyCutoffError::EmptyTextSection);
    }
    let text_blake3 = blake3_hash_nostd(text_bytes);
    let text_len = text_bytes.len() as u64;
    text_manifest_digest_from_digests(text_blake3, text_len, manifest_spec_blake3)
}

/// Construct [`TextManifestDigestV1`] from validated pre-hashed digests.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            text_len > 0u64
                && !spec_is_zero32(text_blake3@)
                && !spec_is_zero32(manifest_spec_blake3@)
        ),
        match res {
            Ok(d) =>
                d.text_blake3 == text_blake3
                && d.text_len == text_len
                && d.manifest_spec_blake3 == manifest_spec_blake3
                && d.text_len > 0u64
                && !spec_is_zero32(d.text_blake3@)
                && !spec_is_zero32(d.manifest_spec_blake3@),
            Err(TextEarlyCutoffError::EmptyTextSection) => text_len == 0u64,
            Err(TextEarlyCutoffError::ZeroTextDigest) => {
                text_len > 0u64 && spec_is_zero32(text_blake3@)
            },
            Err(TextEarlyCutoffError::ZeroManifestSpecDigest) => {
                text_len > 0u64
                    && !spec_is_zero32(text_blake3@)
                    && spec_is_zero32(manifest_spec_blake3@)
            },
            Err(_) => false,
        },
))]
pub fn text_manifest_digest_from_digests(
    text_blake3: [u8; 32],
    text_len: u64,
    manifest_spec_blake3: [u8; 32],
) -> Result<TextManifestDigestV1, TextEarlyCutoffError> {
    if text_len == 0 {
        return Err(TextEarlyCutoffError::EmptyTextSection);
    }
    if is_all_zero32(&text_blake3) {
        return Err(TextEarlyCutoffError::ZeroTextDigest);
    }
    if is_all_zero32(&manifest_spec_blake3) {
        return Err(TextEarlyCutoffError::ZeroManifestSpecDigest);
    }
    let combined_cutoff_blake3 =
        compute_combined_cutoff_digest(&text_blake3, text_len, &manifest_spec_blake3);
    Ok(TextManifestDigestV1 {
        text_blake3,
        text_len,
        manifest_spec_blake3,
        combined_cutoff_blake3,
    })
}

/// Re-verify all invariants and canonical `combined_cutoff_blake3` integrity fail-closed.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) =>
                digest.text_len > 0u64
                && !spec_is_zero32(digest.text_blake3@)
                && !spec_is_zero32(digest.manifest_spec_blake3@),
            Err(TextEarlyCutoffError::EmptyTextSection) => digest.text_len == 0u64,
            Err(TextEarlyCutoffError::ZeroTextDigest) => {
                digest.text_len > 0u64 && spec_is_zero32(digest.text_blake3@)
            },
            Err(TextEarlyCutoffError::ZeroManifestSpecDigest) => {
                digest.text_len > 0u64
                    && !spec_is_zero32(digest.text_blake3@)
                    && spec_is_zero32(digest.manifest_spec_blake3@)
            },
            Err(TextEarlyCutoffError::CombinedDigestMismatch) => {
                digest.text_len > 0u64
                    && !spec_is_zero32(digest.text_blake3@)
                    && !spec_is_zero32(digest.manifest_spec_blake3@)
            },
            Err(_) => false,
        },
))]
pub fn verify_text_manifest_digest_integrity(
    digest: &TextManifestDigestV1,
) -> Result<(), TextEarlyCutoffError> {
    let TextManifestDigestV1 {
        text_blake3,
        text_len,
        manifest_spec_blake3,
        combined_cutoff_blake3,
    } = digest;
    if *text_len == 0 {
        return Err(TextEarlyCutoffError::EmptyTextSection);
    }
    if is_all_zero32(text_blake3) {
        return Err(TextEarlyCutoffError::ZeroTextDigest);
    }
    if is_all_zero32(manifest_spec_blake3) {
        return Err(TextEarlyCutoffError::ZeroManifestSpecDigest);
    }
    let expected = compute_combined_cutoff_digest(text_blake3, *text_len, manifest_spec_blake3);
    if !ct_eq32(combined_cutoff_blake3, &expected) {
        return Err(TextEarlyCutoffError::CombinedDigestMismatch);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TextManifestDigestV1 {
    /// Compute [`TextManifestDigestV1`] directly from raw `.text` bytes and raw
    /// `noble-pinned-spec-manifest/v2` bytes.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn compute(
        text_bytes: &[u8],
        manifest_spec_bytes: &[u8],
    ) -> Result<Self, TextEarlyCutoffError> {
        compute_text_manifest_digest(text_bytes, manifest_spec_bytes)
    }

    /// Compute [`TextManifestDigestV1`] from raw `.text` bytes and a pre-hashed
    /// `noble-pinned-spec-manifest/v2` BLAKE3-256 digest.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_text_and_manifest_digest(
        text_bytes: &[u8],
        manifest_spec_blake3: [u8; 32],
    ) -> Result<Self, TextEarlyCutoffError> {
        text_manifest_digest_from_text_and_manifest_digest(text_bytes, manifest_spec_blake3)
    }

    /// Construct [`TextManifestDigestV1`] from validated pre-hashed digests.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_digests(
        text_blake3: [u8; 32],
        text_len: u64,
        manifest_spec_blake3: [u8; 32],
    ) -> Result<Self, TextEarlyCutoffError> {
        text_manifest_digest_from_digests(text_blake3, text_len, manifest_spec_blake3)
    }

    /// Re-verify all invariants and canonical `combined_cutoff_blake3` integrity fail-closed.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    self.text_len > 0u64
                    && !spec_is_zero32(self.text_blake3@)
                    && !spec_is_zero32(self.manifest_spec_blake3@),
                Err(TextEarlyCutoffError::EmptyTextSection) => self.text_len == 0u64,
                Err(TextEarlyCutoffError::ZeroTextDigest) => {
                    self.text_len > 0u64 && spec_is_zero32(self.text_blake3@)
                },
                Err(TextEarlyCutoffError::ZeroManifestSpecDigest) => {
                    self.text_len > 0u64
                        && !spec_is_zero32(self.text_blake3@)
                        && spec_is_zero32(self.manifest_spec_blake3@)
                },
                Err(TextEarlyCutoffError::CombinedDigestMismatch) => {
                    self.text_len > 0u64
                        && !spec_is_zero32(self.text_blake3@)
                        && !spec_is_zero32(self.manifest_spec_blake3@)
                },
                Err(_) => false,
            },
    ))]
    pub fn verify_integrity(&self) -> Result<(), TextEarlyCutoffError> {
        verify_text_manifest_digest_integrity(self)
    }
}

/// Exact reason an LMS/HSS signing ceremony is required on a floating `.npkg` tip update.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CutoffChangeReason {
    /// Executable `.text` bytes or length changed (manifest spec unchanged).
    TextBytesChanged,
    /// `noble-pinned-spec-manifest/v2` digest changed (`.text` unchanged).
    ManifestSpecChanged,
    /// Both executable `.text` bytes and `noble-pinned-spec-manifest/v2` changed.
    TextAndManifestSpecChanged,
}

/// Result of evaluating the floating `.npkg` `.text` + `noble-pinned-spec-manifest/v2`
/// early-cutoff gate between a prior signed tip and a new verified commit candidate.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatingNpkgEarlyCutoff {
    /// Early cutoff hit: `.text` bytes AND `noble-pinned-spec-manifest/v2` digest are
    /// bit-identical to the prior signed `.npkg` tip. Reuse the existing LMS/HSS-signed
    /// `.npkg` without triggering a signing ceremony.
    ReuseSignedNpkgEarlyCutoff {
        /// Digest of the existing LMS/HSS-signed `.npkg` that is reused unchanged.
        reused_npkg_digest: [u8; 32],
        /// Matching combined `.text` + `manifest_spec` early-cutoff digest.
        cutoff_digest: [u8; 32],
        /// `true` when the theorem replay proof attestation changed (proof-only refactor).
        proof_only_refactor: bool,
    },
    /// Early cutoff missed: at least 1 byte of `.text` OR `noble-pinned-spec-manifest/v2`
    /// changed. A new `.npkg` MUST be emitted and signed via an explicit LMS/HSS ceremony.
    EmitNewNpkgRequiresLmsCeremony {
        /// Prior combined `.text` + `manifest_spec` cutoff digest.
        prior_cutoff_digest: [u8; 32],
        /// New candidate combined `.text` + `manifest_spec` cutoff digest.
        candidate_cutoff_digest: [u8; 32],
        /// Exact component(s) whose mutation invalidated early cutoff.
        change_reason: CutoffChangeReason,
    },
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact early-cutoff equivalence predicate: `.text` digest, `.text` length,
/// `manifest_spec` digest, and `combined_cutoff_blake3` are all bit-identical.
pub open spec fn spec_text_manifest_digests_equal(
    a: TextManifestDigestV1,
    b: TextManifestDigestV1,
) -> bool {
    a.text_blake3@ =~= b.text_blake3@
        && a.text_len == b.text_len
        && a.manifest_spec_blake3@ =~= b.manifest_spec_blake3@
        && a.combined_cutoff_blake3@ =~= b.combined_cutoff_blake3@
}

} // verus!

/// Evaluate the floating `.npkg` early-cutoff gate between `prior_digest` (backed by
/// `prior_signed_npkg_digest`) and `candidate_digest`.
///
/// Guarantees:
/// - Fails closed if either [`TextManifestDigestV1`] has been tampered with, or if any
///   digest is all-zero.
/// - Returns [`FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff`] IF AND ONLY IF
///   `.text` digest, `.text` length, `manifest_spec` digest, and `combined_cutoff_blake3`
///   are all identical — even when `candidate_proof_attestation_digest` differs (proof-only
///   refactor).
/// - Returns [`FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony`] on any `.text`
///   or `manifest_spec` change.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff {
                reused_npkg_digest,
                cutoff_digest,
                proof_only_refactor,
            }) =>
                !spec_is_zero32(prior_signed_npkg_digest@)
                && !spec_is_zero32(prior_proof_attestation_digest@)
                && !spec_is_zero32(candidate_proof_attestation_digest@)
                && prior_digest.text_len > 0u64
                && candidate_digest.text_len > 0u64
                && spec_text_manifest_digests_equal(*prior_digest, *candidate_digest)
                && reused_npkg_digest == prior_signed_npkg_digest
                && cutoff_digest == candidate_digest.combined_cutoff_blake3
                && (proof_only_refactor
                    <==> !(prior_proof_attestation_digest@ =~= candidate_proof_attestation_digest@)),
            Ok(FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony {
                prior_cutoff_digest,
                candidate_cutoff_digest,
                change_reason,
            }) =>
                !spec_is_zero32(prior_signed_npkg_digest@)
                && !spec_is_zero32(prior_proof_attestation_digest@)
                && !spec_is_zero32(candidate_proof_attestation_digest@)
                && !spec_text_manifest_digests_equal(*prior_digest, *candidate_digest)
                && prior_cutoff_digest == prior_digest.combined_cutoff_blake3
                && candidate_cutoff_digest == candidate_digest.combined_cutoff_blake3
                && match change_reason {
                    CutoffChangeReason::TextBytesChanged =>
                        !(prior_digest.text_blake3@ =~= candidate_digest.text_blake3@
                            && prior_digest.text_len == candidate_digest.text_len)
                        && (prior_digest.manifest_spec_blake3@ =~= candidate_digest.manifest_spec_blake3@),
                    CutoffChangeReason::ManifestSpecChanged =>
                        (prior_digest.text_blake3@ =~= candidate_digest.text_blake3@
                            && prior_digest.text_len == candidate_digest.text_len)
                        && !(prior_digest.manifest_spec_blake3@ =~= candidate_digest.manifest_spec_blake3@),
                    CutoffChangeReason::TextAndManifestSpecChanged => true,
                },
            Err(_) => true,
        },
))]
pub fn evaluate_floating_npkg_cutoff(
    prior_digest: &TextManifestDigestV1,
    prior_signed_npkg_digest: [u8; 32],
    prior_proof_attestation_digest: [u8; 32],
    candidate_digest: &TextManifestDigestV1,
    candidate_proof_attestation_digest: [u8; 32],
) -> Result<FloatingNpkgEarlyCutoff, TextEarlyCutoffError> {
    prior_digest.verify_integrity()?;
    candidate_digest.verify_integrity()?;

    if is_all_zero32(&prior_signed_npkg_digest) {
        return Err(TextEarlyCutoffError::ZeroSignedNpkgDigest);
    }
    if is_all_zero32(&prior_proof_attestation_digest)
        || is_all_zero32(&candidate_proof_attestation_digest)
    {
        return Err(TextEarlyCutoffError::ZeroProofAttestationDigest);
    }

    let text_same = ct_eq32(&prior_digest.text_blake3, &candidate_digest.text_blake3)
        && prior_digest.text_len == candidate_digest.text_len;
    let manifest_same = ct_eq32(
        &prior_digest.manifest_spec_blake3,
        &candidate_digest.manifest_spec_blake3,
    );
    let combined_same = ct_eq32(
        &prior_digest.combined_cutoff_blake3,
        &candidate_digest.combined_cutoff_blake3,
    );

    if text_same && manifest_same && combined_same {
        let proof_only_refactor = !ct_eq32(
            &prior_proof_attestation_digest,
            &candidate_proof_attestation_digest,
        );
        return Ok(FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff {
            reused_npkg_digest: prior_signed_npkg_digest,
            cutoff_digest: candidate_digest.combined_cutoff_blake3,
            proof_only_refactor,
        });
    }

    let change_reason = match (text_same, manifest_same) {
        (false, true) => CutoffChangeReason::TextBytesChanged,
        (true, false) => CutoffChangeReason::ManifestSpecChanged,
        (false, false) => CutoffChangeReason::TextAndManifestSpecChanged,
        // Unreachable after verify_integrity(), fail closed toward full change.
        (true, true) => CutoffChangeReason::TextAndManifestSpecChanged,
    };

    Ok(FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony {
        prior_cutoff_digest: prior_digest.combined_cutoff_blake3,
        candidate_cutoff_digest: candidate_digest.combined_cutoff_blake3,
        change_reason,
    })
}

/// Convenience wrapper that hashes raw `.text` and `noble-pinned-spec-manifest/v2` bytes
/// for both prior and candidate commits and evaluates [`evaluate_floating_npkg_cutoff`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff {
                reused_npkg_digest,
                cutoff_digest: _,
                proof_only_refactor,
            }) =>
                prior_text@.len() > 0
                && prior_manifest_spec@.len() > 0
                && candidate_text@.len() > 0
                && candidate_manifest_spec@.len() > 0
                && !spec_is_zero32(prior_signed_npkg_digest@)
                && !spec_is_zero32(prior_proof_attestation_digest@)
                && !spec_is_zero32(candidate_proof_attestation_digest@)
                && reused_npkg_digest == prior_signed_npkg_digest
                && (proof_only_refactor
                    <==> !(prior_proof_attestation_digest@ =~= candidate_proof_attestation_digest@)),
            Ok(FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony {
                prior_cutoff_digest: _,
                candidate_cutoff_digest: _,
                change_reason: _,
            }) =>
                prior_text@.len() > 0
                && prior_manifest_spec@.len() > 0
                && candidate_text@.len() > 0
                && candidate_manifest_spec@.len() > 0
                && !spec_is_zero32(prior_signed_npkg_digest@)
                && !spec_is_zero32(prior_proof_attestation_digest@)
                && !spec_is_zero32(candidate_proof_attestation_digest@),
            Err(_) => true,
        },
))]
pub fn evaluate_floating_npkg_cutoff_from_bytes(
    prior_text: &[u8],
    prior_manifest_spec: &[u8],
    prior_signed_npkg_digest: [u8; 32],
    prior_proof_attestation_digest: [u8; 32],
    candidate_text: &[u8],
    candidate_manifest_spec: &[u8],
    candidate_proof_attestation_digest: [u8; 32],
) -> Result<FloatingNpkgEarlyCutoff, TextEarlyCutoffError> {
    let prior_digest = compute_text_manifest_digest(prior_text, prior_manifest_spec)?;
    let candidate_digest = compute_text_manifest_digest(candidate_text, candidate_manifest_spec)?;
    evaluate_floating_npkg_cutoff(
        &prior_digest,
        prior_signed_npkg_digest,
        prior_proof_attestation_digest,
        &candidate_digest,
        candidate_proof_attestation_digest,
    )
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    extern crate std;
    use std::vec::Vec;

    use super::{
        blake3_hash_nostd, evaluate_floating_npkg_cutoff,
        evaluate_floating_npkg_cutoff_from_bytes, Blake3HasherNoStd, CutoffChangeReason,
        FloatingNpkgEarlyCutoff, TextEarlyCutoffError, TextManifestDigestV1,
    };

    #[test]
    fn blake3_nostd_matches_official_test_vectors() {
        assert_eq!(
            &super::PINNED_SPEC_MANIFEST_SCHEMA_V2_BYTES[..],
            super::PINNED_SPEC_MANIFEST_SCHEMA_V2.as_bytes()
        );
        assert_eq!(
            &super::TEXT_MANIFEST_CUTOFF_DOMAIN_V1_BYTES[..],
            super::TEXT_MANIFEST_CUTOFF_DOMAIN_V1
        );
        // Official BLAKE3 test vector: empty input ""
        let empty = blake3_hash_nostd(b"");
        let expected_empty: [u8; 32] = [
            0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc,
            0xc9, 0x49, 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca,
            0xe4, 0x1f, 0x32, 0x62,
        ];
        assert_eq!(empty, expected_empty);

        // Official BLAKE3 test vector: 1 byte [0x00]
        let one = blake3_hash_nostd(&[0u8]);
        let expected_one: [u8; 32] = [
            0x2d, 0x3a, 0xde, 0xdf, 0xf1, 0x1b, 0x61, 0xf1, 0x4c, 0x88, 0x6e, 0x35, 0xaf, 0xa0,
            0x36, 0x73, 0x6d, 0xcd, 0x87, 0xa7, 0x4d, 0x27, 0xb5, 0xc1, 0x51, 0x02, 0x25, 0xd0,
            0xf5, 0x92, 0xe2, 0x13,
        ];
        assert_eq!(one, expected_one);

        // Multi-chunk streaming equivalence: 4097 bytes (0..251 repeating)
        let mut big = Vec::with_capacity(4097);
        for i in 0..4097usize {
            big.push((i % 251) as u8);
        }
        let oneshot = blake3_hash_nostd(&big);
        let mut streamed = Blake3HasherNoStd::new();
        for chunk in big.chunks(73) {
            streamed.update(chunk);
        }
        assert_eq!(oneshot, streamed.finalize());
    }

    #[test]
    fn proof_only_refactor_hits_early_cutoff_and_reuses_signed_npkg() {
        let text = b"\x55\x48\x89\xe5\x48\x89\xf8\x5d\xc3";
        let manifest = br#"{"schema":"noble-pinned-spec-manifest/v2","spec_id":"aa","entries":[]}"#;
        let prior_npkg = [0x11u8; 32];
        let prior_proof = [0x22u8; 32];
        let refactored_proof = [0x33u8; 32];

        let prior = TextManifestDigestV1::compute(text, manifest).expect("prior digest");
        let candidate = TextManifestDigestV1::compute(text, manifest).expect("candidate digest");
        assert_eq!(prior, candidate);

        let decision = evaluate_floating_npkg_cutoff(
            &prior,
            prior_npkg,
            prior_proof,
            &candidate,
            refactored_proof,
        )
        .expect("cutoff decision");

        assert_eq!(
            decision,
            FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff {
                reused_npkg_digest: prior_npkg,
                cutoff_digest: prior.combined_cutoff_blake3,
                proof_only_refactor: true,
            }
        );

        // Identical proof also hits early cutoff with proof_only_refactor = false.
        let same_proof_decision = evaluate_floating_npkg_cutoff(
            &prior,
            prior_npkg,
            prior_proof,
            &candidate,
            prior_proof,
        )
        .expect("identical proof cutoff");
        assert_eq!(
            same_proof_decision,
            FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff {
                reused_npkg_digest: prior_npkg,
                cutoff_digest: prior.combined_cutoff_blake3,
                proof_only_refactor: false,
            }
        );
    }

    #[test]
    fn single_byte_text_or_manifest_mutation_forces_lms_ceremony() {
        let text = b"\x55\x48\x89\xe5\x48\x89\xf8\x5d\xc3";
        let mut mutated_text = *text;
        mutated_text[4] ^= 0x01;

        let manifest = br#"{"schema":"noble-pinned-spec-manifest/v2","spec_id":"aa"}"#;
        let mut mutated_manifest = *manifest;
        mutated_manifest[mutated_manifest.len() - 3] = b'b';

        let prior_npkg = [0x44u8; 32];
        let proof_a = [0x55u8; 32];
        let proof_b = [0x66u8; 32];

        // 1-byte .text mutation forces ceremony.
        let text_mut = evaluate_floating_npkg_cutoff_from_bytes(
            text,
            manifest,
            prior_npkg,
            proof_a,
            &mutated_text,
            manifest,
            proof_b,
        )
        .expect("text mutation cutoff");
        assert!(matches!(
            text_mut,
            FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony {
                change_reason: CutoffChangeReason::TextBytesChanged,
                ..
            }
        ));

        // 1-byte manifest_spec mutation forces ceremony.
        let manifest_mut = evaluate_floating_npkg_cutoff_from_bytes(
            text,
            manifest,
            prior_npkg,
            proof_a,
            text,
            &mutated_manifest,
            proof_b,
        )
        .expect("manifest mutation cutoff");
        assert!(matches!(
            manifest_mut,
            FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony {
                change_reason: CutoffChangeReason::ManifestSpecChanged,
                ..
            }
        ));

        // Both mutated forces ceremony with TextAndManifestSpecChanged.
        let both_mut = evaluate_floating_npkg_cutoff_from_bytes(
            text,
            manifest,
            prior_npkg,
            proof_a,
            &mutated_text,
            &mutated_manifest,
            proof_b,
        )
        .expect("both mutated cutoff");
        assert!(matches!(
            both_mut,
            FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony {
                change_reason: CutoffChangeReason::TextAndManifestSpecChanged,
                ..
            }
        ));
    }

    #[test]
    fn fail_closed_on_tampered_or_zero_digests_and_empty_inputs() {
        let text = b"\x90\xc3";
        let manifest = b"manifest-v2";
        assert_eq!(
            TextManifestDigestV1::compute(b"", manifest),
            Err(TextEarlyCutoffError::EmptyTextSection)
        );
        assert_eq!(
            TextManifestDigestV1::compute(text, b""),
            Err(TextEarlyCutoffError::EmptyManifestSpecBytes)
        );
        assert_eq!(
            TextManifestDigestV1::from_text_and_manifest_digest(text, [0u8; 32]),
            Err(TextEarlyCutoffError::ZeroManifestSpecDigest)
        );

        let valid = TextManifestDigestV1::compute(text, manifest).expect("valid");
        let mut tampered = valid;
        tampered.combined_cutoff_blake3[0] ^= 0xff;
        assert_eq!(
            tampered.verify_integrity(),
            Err(TextEarlyCutoffError::CombinedDigestMismatch)
        );
        assert_eq!(
            evaluate_floating_npkg_cutoff(&valid, [0x01; 32], [0x02; 32], &tampered, [0x03; 32]),
            Err(TextEarlyCutoffError::CombinedDigestMismatch)
        );
        assert_eq!(
            evaluate_floating_npkg_cutoff(&valid, [0u8; 32], [0x02; 32], &valid, [0x03; 32]),
            Err(TextEarlyCutoffError::ZeroSignedNpkgDigest)
        );
        assert_eq!(
            evaluate_floating_npkg_cutoff(&valid, [0x01; 32], [0u8; 32], &valid, [0x03; 32]),
            Err(TextEarlyCutoffError::ZeroProofAttestationDigest)
        );
    }
}
