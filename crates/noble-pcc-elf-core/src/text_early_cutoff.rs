//! Pure `#![no_std]` Zero-Dependency `.text` + `noble-pinned-spec-manifest/v2`
//! BLAKE3 Early-Cutoff Evaluator for Floating `.npkg` Tips (`noble-pcc-elf-core`).
//!
//! Security & Proof Boundary:
//! - Compiles with ZERO dependencies, ZERO `std`, ZERO `alloc`, ZERO `unsafe`,
//!   ZERO `#[allow(...)]`, and ZERO `..` struct wildcards.
//! - Computes the exact BLAKE3-256 digest (reference specification, RFC/BLAKE3 v1)
//!   over executable `.text` bytes and the `noble-pinned-spec-manifest/v2` digest.
//! - Proof-only refactors (identical `.text` bytes AND identical `manifest_spec`
//!   digest, with a changed proof attestation digest) hit early cutoff and return
//!   [`FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff`] so the existing
//!   LMS/HSS-signed `.npkg` is reused without triggering a signing ceremony.
//! - Any 1-byte mutation to `.text` OR `manifest_spec` forces
//!   [`FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony`].

/// Frozen schema identifier for consumer-pinned `.npkg` spec manifests.
pub const PINNED_SPEC_MANIFEST_SCHEMA_V2: &str = "noble-pinned-spec-manifest/v2";

/// Domain separator for the combined `.text` + `noble-pinned-spec-manifest/v2`
/// floating `.npkg` early-cutoff BLAKE3-256 digest.
pub const TEXT_MANIFEST_CUTOFF_DOMAIN_V1: &[u8] = b"noble-floating-npkg-text-manifest-cutoff/v1";

// ---------------------------------------------------------------------------
// Pure #![no_std] Zero-Dependency BLAKE3-256 Reference Implementation
// ---------------------------------------------------------------------------

const BLAKE3_BLOCK_LEN: usize = 64;
const BLAKE3_CHUNK_LEN: usize = 1024;
const BLAKE3_CHUNK_START: u32 = 1 << 0;
const BLAKE3_CHUNK_END: u32 = 1 << 1;
const BLAKE3_PARENT: u32 = 1 << 2;
const BLAKE3_ROOT: u32 = 1 << 3;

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

const BLAKE3_MSG_PERMUTATION: [usize; 16] =
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

#[inline]
fn blake3_g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

#[inline]
fn blake3_round(state: &mut [u32; 16], m: &[u32; 16]) {
    // Mix columns.
    blake3_g(state, 0, 4, 8, 12, m[0], m[1]);
    blake3_g(state, 1, 5, 9, 13, m[2], m[3]);
    blake3_g(state, 2, 6, 10, 14, m[4], m[5]);
    blake3_g(state, 3, 7, 11, 15, m[6], m[7]);
    // Mix diagonals.
    blake3_g(state, 0, 5, 10, 15, m[8], m[9]);
    blake3_g(state, 1, 6, 11, 12, m[10], m[11]);
    blake3_g(state, 2, 7, 8, 13, m[12], m[13]);
    blake3_g(state, 3, 4, 9, 14, m[14], m[15]);
}

#[inline]
fn blake3_permute(m: &mut [u32; 16]) {
    let mut permuted = [0u32; 16];
    let mut i = 0usize;
    while i < 16 {
        permuted[i] = m[BLAKE3_MSG_PERMUTATION[i]];
        i += 1;
    }
    *m = permuted;
}

fn blake3_compress(
    chaining_value: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut state = [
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
    let mut block = *block_words;

    blake3_round(&mut state, &block); // round 1
    blake3_permute(&mut block);
    blake3_round(&mut state, &block); // round 2
    blake3_permute(&mut block);
    blake3_round(&mut state, &block); // round 3
    blake3_permute(&mut block);
    blake3_round(&mut state, &block); // round 4
    blake3_permute(&mut block);
    blake3_round(&mut state, &block); // round 5
    blake3_permute(&mut block);
    blake3_round(&mut state, &block); // round 6
    blake3_permute(&mut block);
    blake3_round(&mut state, &block); // round 7

    let mut i = 0usize;
    while i < 8 {
        state[i] ^= state[i + 8];
        state[i + 8] ^= chaining_value[i];
        i += 1;
    }
    state
}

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

fn words_from_little_endian_bytes(bytes: &[u8; 64]) -> [u32; 16] {
    let mut words = [0u32; 16];
    let mut i = 0usize;
    while i < 16 {
        let off = i * 4;
        words[i] = u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
        i += 1;
    }
    words
}

#[derive(Clone, Copy)]
struct Blake3Output {
    input_chaining_value: [u32; 8],
    block_words: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
}

impl Blake3Output {
    fn chaining_value(&self) -> [u32; 8] {
        first_8_words(blake3_compress(
            &self.input_chaining_value,
            &self.block_words,
            self.counter,
            self.block_len,
            self.flags,
        ))
    }

    fn root_output_bytes(&self) -> [u8; 32] {
        let words = blake3_compress(
            &self.input_chaining_value,
            &self.block_words,
            0,
            self.block_len,
            self.flags | BLAKE3_ROOT,
        );
        let mut out = [0u8; 32];
        let mut i = 0usize;
        while i < 8 {
            let le = words[i].to_le_bytes();
            let off = i * 4;
            out[off] = le[0];
            out[off + 1] = le[1];
            out[off + 2] = le[2];
            out[off + 3] = le[3];
            i += 1;
        }
        out
    }
}

#[derive(Clone, Copy)]
struct Blake3ChunkState {
    chaining_value: [u32; 8],
    chunk_counter: u64,
    block: [u8; BLAKE3_BLOCK_LEN],
    block_len: u8,
    blocks_compressed: u8,
    flags: u32,
}

impl Blake3ChunkState {
    const fn new(key_words: [u32; 8], chunk_counter: u64, flags: u32) -> Self {
        Self {
            chaining_value: key_words,
            chunk_counter,
            block: [0u8; BLAKE3_BLOCK_LEN],
            block_len: 0,
            blocks_compressed: 0,
            flags,
        }
    }

    const fn len(&self) -> usize {
        BLAKE3_BLOCK_LEN * (self.blocks_compressed as usize) + (self.block_len as usize)
    }

    const fn start_flag(&self) -> u32 {
        if self.blocks_compressed == 0 {
            BLAKE3_CHUNK_START
        } else {
            0
        }
    }

    fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            if self.block_len as usize == BLAKE3_BLOCK_LEN {
                let block_words = words_from_little_endian_bytes(&self.block);
                self.chaining_value = first_8_words(blake3_compress(
                    &self.chaining_value,
                    &block_words,
                    self.chunk_counter,
                    BLAKE3_BLOCK_LEN as u32,
                    self.flags | self.start_flag(),
                ));
                self.blocks_compressed += 1;
                self.block = [0u8; BLAKE3_BLOCK_LEN];
                self.block_len = 0;
            }

            let want = BLAKE3_BLOCK_LEN - (self.block_len as usize);
            let take = if want < input.len() {
                want
            } else {
                input.len()
            };
            let start = self.block_len as usize;
            self.block[start..start + take].copy_from_slice(&input[..take]);
            self.block_len += take as u8;
            input = &input[take..];
        }
    }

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

fn parent_output(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: [u32; 8],
    flags: u32,
) -> Blake3Output {
    let mut block_words = [0u32; 16];
    let mut i = 0usize;
    while i < 8 {
        block_words[i] = left_child_cv[i];
        block_words[i + 8] = right_child_cv[i];
        i += 1;
    }
    Blake3Output {
        input_chaining_value: key_words,
        block_words,
        counter: 0,
        block_len: BLAKE3_BLOCK_LEN as u32,
        flags: BLAKE3_PARENT | flags,
    }
}

fn parent_cv(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: [u32; 8],
    flags: u32,
) -> [u32; 8] {
    parent_output(left_child_cv, right_child_cv, key_words, flags).chaining_value()
}

/// Pure `#![no_std]` zero-dependency incremental BLAKE3-256 hasher.
#[derive(Clone, Copy)]
pub struct Blake3HasherNoStd {
    chunk_state: Blake3ChunkState,
    key_words: [u32; 8],
    cv_stack: [[u32; 8]; 54],
    cv_stack_len: u8,
    flags: u32,
}

impl Default for Blake3HasherNoStd {
    fn default() -> Self {
        Self::new()
    }
}

impl Blake3HasherNoStd {
    /// Create a new standard BLAKE3-256 hasher.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            chunk_state: Blake3ChunkState::new(BLAKE3_IV, 0, 0),
            key_words: BLAKE3_IV,
            cv_stack: [[0u32; 8]; 54],
            cv_stack_len: 0,
            flags: 0,
        }
    }

    fn push_stack(&mut self, cv: [u32; 8]) {
        self.cv_stack[self.cv_stack_len as usize] = cv;
        self.cv_stack_len += 1;
    }

    fn pop_stack(&mut self) -> [u32; 8] {
        self.cv_stack_len -= 1;
        self.cv_stack[self.cv_stack_len as usize]
    }

    fn add_chunk_chaining_value(&mut self, mut new_cv: [u32; 8], mut total_chunks: u64) {
        while total_chunks & 1 == 0 {
            let left = self.pop_stack();
            new_cv = parent_cv(left, new_cv, self.key_words, self.flags);
            total_chunks >>= 1;
        }
        self.push_stack(new_cv);
    }

    /// Absorb `input` bytes into the BLAKE3-256 hasher.
    pub fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            if self.chunk_state.len() == BLAKE3_CHUNK_LEN {
                let chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter + 1;
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_state = Blake3ChunkState::new(self.key_words, total_chunks, self.flags);
            }

            let want = BLAKE3_CHUNK_LEN - self.chunk_state.len();
            let take = if want < input.len() {
                want
            } else {
                input.len()
            };
            self.chunk_state.update(&input[..take]);
            input = &input[take..];
        }
    }

    /// Finalize and return the 32-byte BLAKE3-256 digest.
    #[must_use]
    pub fn finalize(&self) -> [u8; 32] {
        let mut output = self.chunk_state.output();
        let mut parent_nodes_remaining = self.cv_stack_len as usize;
        while parent_nodes_remaining > 0 {
            parent_nodes_remaining -= 1;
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
#[must_use]
pub fn blake3_hash_nostd(input: &[u8]) -> [u8; 32] {
    let mut hasher = Blake3HasherNoStd::new();
    hasher.update(input);
    hasher.finalize()
}

// ---------------------------------------------------------------------------
// Constant-Time Digest Helpers & Fail-Closed Early-Cutoff Types
// ---------------------------------------------------------------------------

#[inline]
fn ct_eq32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    let mut i = 0usize;
    while i < 32 {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    diff == 0
}

#[inline]
fn is_all_zero32(digest: &[u8; 32]) -> bool {
    let mut acc = 0u8;
    let mut i = 0usize;
    while i < 32 {
        acc |= digest[i];
        i += 1;
    }
    acc == 0
}

fn compute_combined_cutoff_digest(
    text_blake3: &[u8; 32],
    text_len: u64,
    manifest_spec_blake3: &[u8; 32],
) -> [u8; 32] {
    let mut h = Blake3HasherNoStd::new();
    h.update(&(TEXT_MANIFEST_CUTOFF_DOMAIN_V1.len() as u64).to_le_bytes());
    h.update(TEXT_MANIFEST_CUTOFF_DOMAIN_V1);
    let schema = PINNED_SPEC_MANIFEST_SCHEMA_V2.as_bytes();
    h.update(&(schema.len() as u64).to_le_bytes());
    h.update(schema);
    h.update(&text_len.to_le_bytes());
    h.update(text_blake3);
    h.update(manifest_spec_blake3);
    h.finalize()
}

/// Fail-closed error codes returned by the floating `.npkg` early-cutoff evaluator.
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

impl TextManifestDigestV1 {
    /// Compute [`TextManifestDigestV1`] directly from raw `.text` bytes and raw
    /// `noble-pinned-spec-manifest/v2` bytes.
    pub fn compute(
        text_bytes: &[u8],
        manifest_spec_bytes: &[u8],
    ) -> Result<Self, TextEarlyCutoffError> {
        if text_bytes.is_empty() {
            return Err(TextEarlyCutoffError::EmptyTextSection);
        }
        if manifest_spec_bytes.is_empty() {
            return Err(TextEarlyCutoffError::EmptyManifestSpecBytes);
        }
        let text_blake3 = blake3_hash_nostd(text_bytes);
        let manifest_spec_blake3 = blake3_hash_nostd(manifest_spec_bytes);
        let text_len = text_bytes.len() as u64;
        Self::from_digests(text_blake3, text_len, manifest_spec_blake3)
    }

    /// Compute [`TextManifestDigestV1`] from raw `.text` bytes and a pre-hashed
    /// `noble-pinned-spec-manifest/v2` BLAKE3-256 digest.
    pub fn from_text_and_manifest_digest(
        text_bytes: &[u8],
        manifest_spec_blake3: [u8; 32],
    ) -> Result<Self, TextEarlyCutoffError> {
        if text_bytes.is_empty() {
            return Err(TextEarlyCutoffError::EmptyTextSection);
        }
        let text_blake3 = blake3_hash_nostd(text_bytes);
        let text_len = text_bytes.len() as u64;
        Self::from_digests(text_blake3, text_len, manifest_spec_blake3)
    }

    /// Construct [`TextManifestDigestV1`] from validated pre-hashed digests.
    pub fn from_digests(
        text_blake3: [u8; 32],
        text_len: u64,
        manifest_spec_blake3: [u8; 32],
    ) -> Result<Self, TextEarlyCutoffError> {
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
        Ok(Self {
            text_blake3,
            text_len,
            manifest_spec_blake3,
            combined_cutoff_blake3,
        })
    }

    /// Re-verify all invariants and canonical `combined_cutoff_blake3` integrity fail-closed.
    pub fn verify_integrity(&self) -> Result<(), TextEarlyCutoffError> {
        let Self {
            text_blake3,
            text_len,
            manifest_spec_blake3,
            combined_cutoff_blake3,
        } = self;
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
}

/// Exact reason an LMS/HSS signing ceremony is required on a floating `.npkg` tip update.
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
pub fn evaluate_floating_npkg_cutoff_from_bytes(
    prior_text: &[u8],
    prior_manifest_spec: &[u8],
    prior_signed_npkg_digest: [u8; 32],
    prior_proof_attestation_digest: [u8; 32],
    candidate_text: &[u8],
    candidate_manifest_spec: &[u8],
    candidate_proof_attestation_digest: [u8; 32],
) -> Result<FloatingNpkgEarlyCutoff, TextEarlyCutoffError> {
    let prior_digest = TextManifestDigestV1::compute(prior_text, prior_manifest_spec)?;
    let candidate_digest = TextManifestDigestV1::compute(candidate_text, candidate_manifest_spec)?;
    evaluate_floating_npkg_cutoff(
        &prior_digest,
        prior_signed_npkg_digest,
        prior_proof_attestation_digest,
        &candidate_digest,
        candidate_proof_attestation_digest,
    )
}

#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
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
