//! Verus-verified `#![no_std]` Native `ByteArrayRef` Reflective Code-Binding Core.
//!
//! Replaces O(N) `List UInt8` / `ChunkedListU8` cons-cell decoding in `NLD1` proof terms
//! (`code.len() * ~140` CIC steps, hitting the 8 KiB / 449k-step ceiling) with an O(1)
//! content-addressed `ByteArrayRef` descriptor `(code_len, blake3_256_digest)`:
//! - Closed [`ReflectiveCodeLayout`] enum (`FlatU8`, `ChunkedListU8`, `Blake3ByteArrayRef`)
//!   with exhaustive matching and zero struct wildcards.
//! - Sealed private-field [`ByteArrayRefBindingWitness`] minted ONLY after proving:
//!   1. Declared digest length is strictly 32 bytes (64 lowercase hex chars on the wire),
//!   2. Declared digest is non-zero (prevents uninitialized / placeholder forgery),
//!   3. Declared length is canonical decimal and `<= BYTEARRAY_REF_MAX_CODE_BYTES` (16 MiB),
//!   4. Actual executable slice length equals declared length (rejects truncation/extension),
//!   5. Constant-time XOR-fold BLAKE3-256 equality holds between `blake3_hash_256(code)` and
//!      the declared 32-byte digest (rejects any 1-bit flip).
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]`, verified by Verus (`--no-cheating`) and
//! compiled by `rustc` for bare-metal zero-POSIX targets with zero `alloc`, zero `std`,
//! zero `unsafe`, and zero lint suppressions.

use crate::blake3_core::{blake3_digest_eq, blake3_hash_256};
use crate::tcb_parsers::option_b_dag_core::ByteListLayout;

#[cfg(verus_keep_ghost)]
use crate::blake3_core::spec_digest_eq;
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::option_b_dag_core::spec_digest32_nonzero;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Exact BLAKE3-256 digest length in bytes (`32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BYTEARRAY_REF_DIGEST_LEN: usize = 32usize;

/// Exact lowercase hexadecimal digest length in ASCII bytes (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BYTEARRAY_REF_HEX_LEN: usize = 64usize;

/// Maximum permitted code slice size for `ByteArrayRef` reflective binding (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BYTEARRAY_REF_MAX_CODE_BYTES: u64 = 16u64 * 1024u64 * 1024u64;

/// Canonical Lean 4.35 type name for content-addressed `ByteArrayRef` descriptors.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BYTEARRAY_REF_TYPE_NAME: &'static str = "NobleByteArrayReflect.ByteArrayRef";

/// Exact UTF-8 bytes of [`BYTEARRAY_REF_TYPE_NAME`] (`34` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BYTEARRAY_REF_TYPE_NAME_BYTES: [u8; 34] = [
    78u8, 111u8, 98u8, 108u8, 101u8, 66u8, 121u8, 116u8, 101u8, 65u8, 114u8, 114u8, 97u8, 121u8,
    82u8, 101u8, 102u8, 108u8, 101u8, 99u8, 116u8, 46u8, 66u8, 121u8, 116u8, 101u8, 65u8, 114u8,
    114u8, 97u8, 121u8, 82u8, 101u8, 102u8,
];

/// Canonical Lean 4.35 constructor name for content-addressed `ByteArrayRef` descriptors.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BYTEARRAY_REF_CTOR_NAME: &'static str = "NobleByteArrayReflect.ByteArrayRef.mk";

/// Exact UTF-8 bytes of [`BYTEARRAY_REF_CTOR_NAME`] (`37` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BYTEARRAY_REF_CTOR_NAME_BYTES: [u8; 37] = [
    78u8, 111u8, 98u8, 108u8, 101u8, 66u8, 121u8, 116u8, 101u8, 65u8, 114u8, 114u8, 97u8, 121u8,
    82u8, 101u8, 102u8, 108u8, 101u8, 99u8, 116u8, 46u8, 66u8, 121u8, 116u8, 101u8, 65u8, 114u8,
    114u8, 97u8, 121u8, 82u8, 101u8, 102u8, 46u8, 109u8, 107u8,
];

/// Strict O(1) CIC step budget ceiling for verifying a `ByteArrayRef` code-binding delta.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BYTEARRAY_REF_MAX_CIC_STEPS: u64 = 500u64;

/// Closed enum for reflective and legacy Lean 4 machine-code binding layouts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReflectiveCodeLayout {
    FlatU8,
    ChunkedListU8,
    Blake3ByteArrayRef,
}

/// Lift a [`ByteListLayout`] into [`ReflectiveCodeLayout`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (lay == ByteListLayout::FlatU8) ==> (res == ReflectiveCodeLayout::FlatU8),
            (lay == ByteListLayout::ChunkedListU8)
                ==> (res == ReflectiveCodeLayout::ChunkedListU8),
            (lay == ByteListLayout::Blake3ByteArrayRef)
                ==> (res == ReflectiveCodeLayout::Blake3ByteArrayRef),
    )
)]
pub const fn reflective_layout_from_legacy(lay: ByteListLayout) -> ReflectiveCodeLayout {
    match lay {
        ByteListLayout::FlatU8 => ReflectiveCodeLayout::FlatU8,
        ByteListLayout::ChunkedListU8 => ReflectiveCodeLayout::ChunkedListU8,
        ByteListLayout::Blake3ByteArrayRef => ReflectiveCodeLayout::Blake3ByteArrayRef,
    }
}

/// Decode a canonical wire tag fail-closed (`0`, `1`, `2` only).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (tag == 0u8) ==> (res == Some(ReflectiveCodeLayout::FlatU8)),
            (tag == 1u8) ==> (res == Some(ReflectiveCodeLayout::ChunkedListU8)),
            (tag == 2u8) ==> (res == Some(ReflectiveCodeLayout::Blake3ByteArrayRef)),
            (tag > 2u8) ==> (res is None),
    )
)]
pub const fn reflective_layout_from_wire_tag(tag: u8) -> Option<ReflectiveCodeLayout> {
    match tag {
        0u8 => Some(ReflectiveCodeLayout::FlatU8),
        1u8 => Some(ReflectiveCodeLayout::ChunkedListU8),
        2u8 => Some(ReflectiveCodeLayout::Blake3ByteArrayRef),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReflectiveCodeLayout {
    /// Lift a legacy [`ByteListLayout`] into [`ReflectiveCodeLayout`].
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_legacy_layout(lay: ByteListLayout) -> Self {
        reflective_layout_from_legacy(lay)
    }

    /// Convert to [`ByteListLayout`] bijectively (`FlatU8`, `ChunkedListU8`, `Blake3ByteArrayRef`).
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                (self == ReflectiveCodeLayout::FlatU8) ==> (res == ByteListLayout::FlatU8),
                (self == ReflectiveCodeLayout::ChunkedListU8)
                    ==> (res == ByteListLayout::ChunkedListU8),
                (self == ReflectiveCodeLayout::Blake3ByteArrayRef)
                    ==> (res == ByteListLayout::Blake3ByteArrayRef),
        )
    )]
    pub const fn to_legacy_layout(self) -> ByteListLayout {
        match self {
            ReflectiveCodeLayout::FlatU8 => ByteListLayout::FlatU8,
            ReflectiveCodeLayout::ChunkedListU8 => ByteListLayout::ChunkedListU8,
            ReflectiveCodeLayout::Blake3ByteArrayRef => ByteListLayout::Blake3ByteArrayRef,
        }
    }

    /// Return `true` iff this layout uses O(1) `Blake3ByteArrayRef` reflective replay.
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == (self == ReflectiveCodeLayout::Blake3ByteArrayRef))
    )]
    pub const fn is_bytearray_ref(self) -> bool {
        match self {
            ReflectiveCodeLayout::FlatU8 => false,
            ReflectiveCodeLayout::ChunkedListU8 => false,
            ReflectiveCodeLayout::Blake3ByteArrayRef => true,
        }
    }

    /// Canonical wire tag (`0 = FlatU8`, `1 = ChunkedListU8`, `2 = Blake3ByteArrayRef`).
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                (self == ReflectiveCodeLayout::FlatU8) ==> (res == 0u8),
                (self == ReflectiveCodeLayout::ChunkedListU8) ==> (res == 1u8),
                (self == ReflectiveCodeLayout::Blake3ByteArrayRef) ==> (res == 2u8),
        )
    )]
    pub const fn wire_tag(self) -> u8 {
        match self {
            ReflectiveCodeLayout::FlatU8 => 0u8,
            ReflectiveCodeLayout::ChunkedListU8 => 1u8,
            ReflectiveCodeLayout::Blake3ByteArrayRef => 2u8,
        }
    }

    /// Decode a canonical wire tag fail-closed (`0`, `1`, `2` only).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        reflective_layout_from_wire_tag(tag)
    }
}

/// Closed fail-closed error enum for `ByteArrayRef` reflective code-binding validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreByteArrayReflectError {
    ZeroDigest,
    CodeTooLarge,
    LengthMismatch,
    DigestMismatch,
    InvalidDigestLength,
    InvalidHexDigest,
    InvalidDecimalLength,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreByteArrayReflectError {
    /// Stable diagnostic error code string.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            CoreByteArrayReflectError::ZeroDigest => "E_BYTEARRAY_REF_ZERO_DIGEST",
            CoreByteArrayReflectError::CodeTooLarge => "E_BYTEARRAY_REF_CODE_TOO_LARGE",
            CoreByteArrayReflectError::LengthMismatch => "E_BYTEARRAY_REF_LENGTH_MISMATCH",
            CoreByteArrayReflectError::DigestMismatch => "E_BYTEARRAY_REF_DIGEST_MISMATCH",
            CoreByteArrayReflectError::InvalidDigestLength => "E_BYTEARRAY_REF_INVALID_DIGEST_LEN",
            CoreByteArrayReflectError::InvalidHexDigest => "E_BYTEARRAY_REF_INVALID_HEX_DIGEST",
            CoreByteArrayReflectError::InvalidDecimalLength => {
                "E_BYTEARRAY_REF_INVALID_DECIMAL_LEN"
            }
        }
    }
}

/// Compact O(1) content-addressed `ByteArrayRef` descriptor `(code_len, blake3_digest)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ByteArrayRefDescriptor {
    pub code_len: u64,
    pub blake3_digest: [u8; 32],
}

/// Generic `#![no_std]` reflective delta code-binding specification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreReflectiveCodeBinding<S> {
    pub code_def: S,
    pub code_layout: ReflectiveCodeLayout,
    pub meaning_closure_blake3: [u8; 32],
}

/// Non-forgeable private-field witness minted ONLY by [`verify_bytearray_ref_precomputed`],
/// [`verify_bytearray_ref_binding`], [`verify_bytearray_ref_binding_from_slice`], and
/// [`verify_bytearray_ref_from_literals`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`, and
/// zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::ByteArrayRefBindingWitness;
/// let _forged = ByteArrayRefBindingWitness {
///     code_len: 65536,
///     blake3_digest: [0x11u8; 32],
///     digest_nonzero: true,
///     length_matched: true,
///     digest_matched: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::ByteArrayRefBindingWitness;
/// let _forged_zero = ByteArrayRefBindingWitness {
///     code_len: 0,
///     blake3_digest: [0u8; 32],
///     digest_nonzero: false,
///     length_matched: true,
///     digest_matched: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::ByteArrayRefBindingWitness;
/// let _forged_tamper = ByteArrayRefBindingWitness {
///     code_len: 131072,
///     blake3_digest: [0xABu8; 32],
///     digest_nonzero: true,
///     length_matched: true,
///     digest_matched: false,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::ByteArrayRefBindingWitness;
/// let _forged_trunc = ByteArrayRefBindingWitness {
///     code_len: 16384,
///     blake3_digest: [0x42u8; 32],
///     digest_nonzero: true,
///     length_matched: false,
///     digest_matched: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::ByteArrayRefBindingWitness;
/// fn read_private(w: &ByteArrayRefBindingWitness) -> bool {
///     w.digest_matched
/// }
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::ByteArrayRefBindingWitness;
/// fn read_private_len(w: &ByteArrayRefBindingWitness) -> u64 {
///     w.code_len
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct ByteArrayRefBindingWitness {
    code_len: u64,
    blake3_digest: [u8; 32],
    digest_nonzero: bool,
    length_matched: bool,
    digest_matched: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ByteArrayRefBindingWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_witness_code_len(*self))
    )]
    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_witness_blake3_digest(*self))
    )]
    pub const fn blake3_digest(&self) -> [u8; 32] {
        self.blake3_digest
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_witness_digest_nonzero(*self))
    )]
    pub const fn digest_nonzero(&self) -> bool {
        self.digest_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_witness_length_matched(*self))
    )]
    pub const fn length_matched(&self) -> bool {
        self.length_matched
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_witness_digest_matched(*self))
    )]
    pub const fn digest_matched(&self) -> bool {
        self.digest_matched
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res.code_len == spec_witness_code_len(*self),
                res.blake3_digest == spec_witness_blake3_digest(*self),
        )
    )]
    pub const fn descriptor(&self) -> ByteArrayRefDescriptor {
        ByteArrayRefDescriptor {
            code_len: self.code_len,
            blake3_digest: self.blake3_digest,
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Ghost accessor for `ByteArrayRefBindingWitness::code_len`.
pub closed spec fn spec_witness_code_len(w: ByteArrayRefBindingWitness) -> u64 {
    w.code_len
}

/// Ghost accessor for `ByteArrayRefBindingWitness::blake3_digest`.
pub closed spec fn spec_witness_blake3_digest(w: ByteArrayRefBindingWitness) -> [u8; 32] {
    w.blake3_digest
}

/// Ghost accessor for `ByteArrayRefBindingWitness::digest_nonzero`.
pub closed spec fn spec_witness_digest_nonzero(w: ByteArrayRefBindingWitness) -> bool {
    w.digest_nonzero
}

/// Ghost accessor for `ByteArrayRefBindingWitness::length_matched`.
pub closed spec fn spec_witness_length_matched(w: ByteArrayRefBindingWitness) -> bool {
    w.length_matched
}

/// Ghost accessor for `ByteArrayRefBindingWitness::digest_matched`.
pub closed spec fn spec_witness_digest_matched(w: ByteArrayRefBindingWitness) -> bool {
    w.digest_matched
}

/// Pure specification of a valid lower-case hexadecimal ASCII digit (`'0'..='9' | 'a'..='f'`).
pub open spec fn spec_hex_nibble_valid(b: u8) -> bool {
    (48u8 <= b && b <= 57u8) || (97u8 <= b && b <= 102u8)
}

/// Pure nibble value (`0..16`) for a valid lower-case hex ASCII byte.
pub open spec fn spec_hex_nibble_val(b: u8) -> u8 {
    if 48u8 <= b && b <= 57u8 {
        (b - 48u8) as u8
    } else {
        (b - 87u8) as u8
    }
}

/// Pure specification of a strict 64-char lower-case hex digest string.
pub open spec fn spec_is_valid_hex64(s: Seq<u8>) -> bool {
    s.len() == BYTEARRAY_REF_HEX_LEN as int
        && forall|i: int| 0 <= i < BYTEARRAY_REF_HEX_LEN as int ==> spec_hex_nibble_valid(#[trigger] s[i])
}

/// Pure byte value decoded from two valid lower-case hex ASCII bytes.
pub open spec fn spec_hex_pair_byte(hi: u8, lo: u8) -> u8 {
    ((spec_hex_nibble_val(hi) << 4u8) | spec_hex_nibble_val(lo)) as u8
}

/// Pure specification of a canonical ASCII decimal byte sequence (non-empty, digits only,
/// no leading `'0'` when length > 1).
pub open spec fn spec_is_canonical_decimal(s: Seq<u8>) -> bool {
    s.len() >= 1
        && (s.len() == 1 || s[0] != 48u8)
        && forall|i: int| 0 <= i < s.len() ==> (48u8 <= #[trigger] s[i] && s[i] <= 57u8)
}

/// Pure mathematical base-10 integer value of a decimal ASCII byte sequence.
pub open spec fn spec_decimal_value(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0int
    } else {
        spec_decimal_value(s.drop_last()) * 10int + (s.last() as int - 48int)
    }
}

/// Pure specification of a valid content-addressed `ByteArrayRef` code binding:
/// 1. `declared_digest` is 32 bytes and non-zero,
/// 2. `declared_len <= BYTEARRAY_REF_MAX_CODE_BYTES`,
/// 3. `actual_len == declared_len`,
/// 4. `actual_digest` equals `declared_digest` byte-for-byte.
pub open spec fn spec_bytearray_ref_valid(
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
) -> bool {
    declared_digest.len() == BYTEARRAY_REF_DIGEST_LEN as int
        && actual_digest.len() == BYTEARRAY_REF_DIGEST_LEN as int
        && spec_digest32_nonzero(declared_digest)
        && declared_len <= BYTEARRAY_REF_MAX_CODE_BYTES
        && actual_len == declared_len
        && spec_digest_eq(actual_digest, declared_digest)
}

proof fn lemma_bit_flip_changes_u8(b: u8, bit: u8)
    requires
        bit < 8u8,
    ensures
        (b ^ (1u8 << bit)) != b,
{
    assert((b ^ (1u8 << bit)) != b) by (bit_vector)
        requires
            bit < 8u8;
}

proof fn lemma_or_nonzero_iff(acc: u8, x: u8)
    ensures
        ((acc | x) != 0u8) <==> (acc != 0u8 || x != 0u8),
{
    assert(((acc | x) != 0u8) <==> (acc != 0u8 || x != 0u8)) by (bit_vector);
}

proof fn lemma_xor_eq_iff(x: u8, y: u8)
    ensures
        ((x ^ y) == 0u8) <==> (x == y),
{
    assert(((x ^ y) == 0u8) <==> (x == y)) by (bit_vector);
}

/// Soundness lemma: valid `ByteArrayRef` implies exact length match, bounded size,
/// non-zero 32-byte digest, and byte-for-byte digest equality.
pub proof fn lemma_bytearray_ref_valid_implies_exact_len_and_digest(
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
)
    requires
        spec_bytearray_ref_valid(declared_len, declared_digest, actual_len, actual_digest),
    ensures
        declared_digest.len() == 32,
        actual_digest.len() == 32,
        declared_len <= BYTEARRAY_REF_MAX_CODE_BYTES,
        actual_len == declared_len,
        spec_digest32_nonzero(declared_digest),
        forall|i: int| 0 <= i < 32 ==> #[trigger] actual_digest[i] == declared_digest[i],
{
}

/// Negative control proof: ANY 1-bit flip in any byte of the 32-byte BLAKE3 digest
/// violates `spec_bytearray_ref_valid`.
pub proof fn lemma_bytearray_ref_1bit_tamper_rejected(
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
    flip_idx: int,
    flip_bit: u8,
)
    requires
        declared_digest.len() == 32,
        actual_digest.len() == 32,
        0 <= flip_idx < 32,
        flip_bit < 8u8,
        actual_digest[flip_idx] == (declared_digest[flip_idx] ^ (1u8 << flip_bit)),
    ensures
        !spec_bytearray_ref_valid(declared_len, declared_digest, actual_len, actual_digest),
{
    lemma_bit_flip_changes_u8(declared_digest[flip_idx], flip_bit);
    assert(actual_digest[flip_idx] != declared_digest[flip_idx]);
}

/// Negative control proof: ANY length mismatch (truncation or extension) violates
/// `spec_bytearray_ref_valid`.
pub proof fn lemma_bytearray_ref_len_mismatch_rejected(
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
)
    requires
        actual_len != declared_len,
    ensures
        !spec_bytearray_ref_valid(declared_len, declared_digest, actual_len, actual_digest),
{
}

/// Negative control proof: an all-zero 32-byte digest violates `spec_bytearray_ref_valid`.
pub proof fn lemma_bytearray_ref_zero_digest_rejected(
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
)
    requires
        declared_digest.len() == 32,
        forall|i: int| 0 <= i < 32 ==> #[trigger] declared_digest[i] == 0u8,
    ensures
        !spec_bytearray_ref_valid(declared_len, declared_digest, actual_len, actual_digest),
{
}

/// Negative control proof: a declared length exceeding `BYTEARRAY_REF_MAX_CODE_BYTES`
/// violates `spec_bytearray_ref_valid`.
pub proof fn lemma_bytearray_ref_oversized_rejected(
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
)
    requires
        declared_len > BYTEARRAY_REF_MAX_CODE_BYTES,
    ensures
        !spec_bytearray_ref_valid(declared_len, declared_digest, actual_len, actual_digest),
{
}

} // verus!

/// Check whether a 32-byte digest has at least one non-zero byte (branchless OR-fold).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_digest32_nonzero(digest@),
    )
)]
#[must_use]
pub fn is_digest32_nonzero(digest: &[u8; 32]) -> bool {
    let mut acc: u8 = 0u8;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= 32,
                (acc != 0u8) <==> (exists|k: int| 0 <= k < i && #[trigger] digest@[k] != 0u8),
            decreases 32 - i,
        )
    )]
    while i < 32usize {
        let b = digest[i];
        let next = acc | b;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_or_nonzero_iff(acc, b);
            if next != 0u8 {
                if acc != 0u8 {
                    let k = choose|k: int| 0 <= k < i && digest@[k] != 0u8;
                    assert(0 <= k < i + 1 && digest@[k] != 0u8);
                } else {
                    assert(0 <= i < i + 1 && digest@[i as int] != 0u8);
                }
            } else {
                assert(acc == 0u8 && b == 0u8);
                assert(forall|k: int| 0 <= k < i + 1 ==> #[trigger] digest@[k] == 0u8);
            }
        }
        acc = next;
        i = i + 1usize;
    }
    acc != 0u8
}

/// Decode a single strict lower-case ASCII hex digit (`'0'..='9' | 'a'..='f'`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_some() <==> spec_hex_nibble_valid(b),
            match res {
                Some(v) => spec_hex_nibble_valid(b) && v == spec_hex_nibble_val(b) && v < 16u8,
                None => !spec_hex_nibble_valid(b),
            },
    )
)]
fn decode_lower_hex_nibble(b: u8) -> Option<u8> {
    if b >= 48u8 && b <= 57u8 {
        Some(b - 48u8)
    } else if b >= 97u8 && b <= 102u8 {
        Some(b - 87u8)
    } else {
        None
    }
}

/// Parse a strict 64-byte lower-case hexadecimal BLAKE3-256 digest into `[u8; 32]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_is_valid_hex64(hex@),
            match res {
                Ok(out) => {
                    spec_is_valid_hex64(hex@)
                        && forall|j: int|
                            0 <= j < 32 ==> #[trigger] out@[j]
                                == spec_hex_pair_byte(hex@[2 * j], hex@[2 * j + 1])
                },
                Err(err) => {
                    !spec_is_valid_hex64(hex@)
                        && (err == CoreByteArrayReflectError::InvalidHexDigest)
                },
            },
    )
)]
pub fn parse_bytearray_ref_hex32(hex: &[u8]) -> Result<[u8; 32], CoreByteArrayReflectError> {
    if hex.len() != BYTEARRAY_REF_HEX_LEN {
        return Err(CoreByteArrayReflectError::InvalidHexDigest);
    }
    let mut out: [u8; 32] = [0u8; 32];
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                hex@.len() == BYTEARRAY_REF_HEX_LEN as int,
                0 <= i <= 32,
                forall|k: int| 0 <= k < 2 * i ==> spec_hex_nibble_valid(#[trigger] hex@[k]),
                forall|j: int|
                    0 <= j < i ==> #[trigger] out@[j]
                        == spec_hex_pair_byte(hex@[2 * j], hex@[2 * j + 1]),
            decreases 32 - i,
        )
    )]
    while i < 32usize {
        let hi_b = hex[2usize * i];
        let lo_b = hex[2usize * i + 1usize];
        let hi = match decode_lower_hex_nibble(hi_b) {
            Some(v) => v,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(!spec_hex_nibble_valid(hex@[2 * i]));
                }
                return Err(CoreByteArrayReflectError::InvalidHexDigest);
            }
        };
        let lo = match decode_lower_hex_nibble(lo_b) {
            Some(v) => v,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(!spec_hex_nibble_valid(hex@[2 * i + 1]));
                }
                return Err(CoreByteArrayReflectError::InvalidHexDigest);
            }
        };
        out[i] = (hi << 4u8) | lo;
        i = i + 1usize;
    }
    Ok(out)
}

/// Parse a canonical decimal ASCII byte slice into a bounded `u64 <= BYTEARRAY_REF_MAX_CODE_BYTES`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) => {
                    spec_is_canonical_decimal(digits@)
                        && v <= BYTEARRAY_REF_MAX_CODE_BYTES
                        && v as int == spec_decimal_value(digits@)
                },
                Err(err) => {
                    err == CoreByteArrayReflectError::InvalidDecimalLength
                        || err == CoreByteArrayReflectError::CodeTooLarge
                },
            },
    )
)]
pub fn parse_bytearray_ref_decimal_u64(digits: &[u8]) -> Result<u64, CoreByteArrayReflectError> {
    if digits.is_empty() || digits.len() > 20usize {
        return Err(CoreByteArrayReflectError::InvalidDecimalLength);
    }
    if digits.len() > 1usize && digits[0] == 48u8 {
        return Err(CoreByteArrayReflectError::InvalidDecimalLength);
    }
    let mut acc: u64 = 0u64;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                1 <= digits@.len() <= 20,
                digits@.len() == 1 || digits@[0] != 48u8,
                0 <= i <= digits@.len(),
                acc <= BYTEARRAY_REF_MAX_CODE_BYTES,
                acc as int == spec_decimal_value(digits@.subrange(0, i as int)),
                forall|k: int| 0 <= k < i ==> (48u8 <= #[trigger] digits@[k] && digits@[k] <= 57u8),
            decreases digits@.len() - i,
        )
    )]
    while i < digits.len() {
        let b = digits[i];
        if b < 48u8 || b > 57u8 {
            return Err(CoreByteArrayReflectError::InvalidDecimalLength);
        }
        let d = (b - 48u8) as u64;
        if acc > (BYTEARRAY_REF_MAX_CODE_BYTES - d) / 10u64 {
            return Err(CoreByteArrayReflectError::CodeTooLarge);
        }
        let next_acc = acc * 10u64 + d;
        #[cfg(verus_keep_ghost)]
        proof! {
            let prev_sub = digits@.subrange(0, i as int);
            let next_sub = digits@.subrange(0, (i + 1) as int);
            assert(next_sub.len() == i + 1);
            assert(next_sub.drop_last() =~= prev_sub);
            assert(next_sub.last() == digits@[i as int]);
            assert(spec_decimal_value(next_sub)
                == spec_decimal_value(prev_sub) * 10int + (b as int - 48int));
            assert(next_acc as int == spec_decimal_value(next_sub));
        }
        acc = next_acc;
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(digits@.subrange(0, digits@.len() as int) =~= digits@);
    }
    Ok(acc)
}

/// Core Verus-verified `ByteArrayRef` validator & sealed witness minter over precomputed
/// actual code length and BLAKE3-256 digest.
///
/// Proves bidirectionally that `Ok(ByteArrayRefBindingWitness)` is returned IFF
/// [`spec_bytearray_ref_valid`] holds, failing closed with exact deterministic error codes on
/// zero digest, oversized code, length mismatch, or any 1-bit digest mismatch.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_bytearray_ref_valid(
                declared_len,
                declared_digest@,
                actual_len,
                actual_digest@,
            ),
            match res {
                Ok(w) => {
                    spec_bytearray_ref_valid(
                        declared_len,
                        declared_digest@,
                        actual_len,
                        actual_digest@,
                    )
                        && spec_witness_code_len(w) == declared_len
                        && spec_witness_blake3_digest(w) == *declared_digest
                        && spec_witness_digest_nonzero(w)
                        && spec_witness_length_matched(w)
                        && spec_witness_digest_matched(w)
                },
                Err(err) => {
                    !spec_bytearray_ref_valid(
                        declared_len,
                        declared_digest@,
                        actual_len,
                        actual_digest@,
                    )
                        && (
                            (err == CoreByteArrayReflectError::ZeroDigest
                                && !spec_digest32_nonzero(declared_digest@))
                            || (err == CoreByteArrayReflectError::CodeTooLarge
                                && spec_digest32_nonzero(declared_digest@)
                                && declared_len > BYTEARRAY_REF_MAX_CODE_BYTES)
                            || (err == CoreByteArrayReflectError::LengthMismatch
                                && spec_digest32_nonzero(declared_digest@)
                                && declared_len <= BYTEARRAY_REF_MAX_CODE_BYTES
                                && actual_len != declared_len)
                            || (err == CoreByteArrayReflectError::DigestMismatch
                                && spec_digest32_nonzero(declared_digest@)
                                && declared_len <= BYTEARRAY_REF_MAX_CODE_BYTES
                                && actual_len == declared_len
                                && !spec_digest_eq(actual_digest@, declared_digest@))
                        )
                },
            },
    )
)]
pub fn verify_bytearray_ref_precomputed(
    declared_len: u64,
    declared_digest: &[u8; 32],
    actual_len: u64,
    actual_digest: &[u8; 32],
) -> Result<ByteArrayRefBindingWitness, CoreByteArrayReflectError> {
    if !is_digest32_nonzero(declared_digest) {
        return Err(CoreByteArrayReflectError::ZeroDigest);
    }
    if declared_len > BYTEARRAY_REF_MAX_CODE_BYTES {
        return Err(CoreByteArrayReflectError::CodeTooLarge);
    }
    if actual_len != declared_len {
        return Err(CoreByteArrayReflectError::LengthMismatch);
    }
    if !blake3_digest_eq(actual_digest, declared_digest) {
        return Err(CoreByteArrayReflectError::DigestMismatch);
    }
    Ok(ByteArrayRefBindingWitness {
        code_len: declared_len,
        blake3_digest: *declared_digest,
        digest_nonzero: true,
        length_matched: true,
        digest_matched: true,
    })
}

/// Verify an actual executable byte slice against a `(declared_len, declared_digest)`
/// `ByteArrayRef` descriptor using Verus-verified `#![no_std]` BLAKE3-256 + constant-time
/// digest comparison, minting a sealed [`ByteArrayRefBindingWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => {
                    spec_witness_code_len(w) == declared_len
                        && spec_witness_code_len(w) == actual_code@.len() as u64
                        && spec_witness_code_len(w) <= BYTEARRAY_REF_MAX_CODE_BYTES
                        && spec_witness_blake3_digest(w) == *declared_digest
                        && spec_digest32_nonzero(declared_digest@)
                        && spec_witness_digest_nonzero(w)
                        && spec_witness_length_matched(w)
                        && spec_witness_digest_matched(w)
                },
                Err(_) => true,
            },
    )
)]
pub fn verify_bytearray_ref_binding(
    declared_len: u64,
    declared_digest: &[u8; 32],
    actual_code: &[u8],
) -> Result<ByteArrayRefBindingWitness, CoreByteArrayReflectError> {
    if !is_digest32_nonzero(declared_digest) {
        return Err(CoreByteArrayReflectError::ZeroDigest);
    }
    if declared_len > BYTEARRAY_REF_MAX_CODE_BYTES {
        return Err(CoreByteArrayReflectError::CodeTooLarge);
    }
    let actual_len = actual_code.len() as u64;
    if actual_len != declared_len {
        return Err(CoreByteArrayReflectError::LengthMismatch);
    }
    let actual_digest = blake3_hash_256(actual_code);
    verify_bytearray_ref_precomputed(declared_len, declared_digest, actual_len, &actual_digest)
}

/// Verify an actual executable byte slice against a dynamic digest byte slice (enforcing
/// exact 32-byte digest length before checking length and BLAKE3-256 equality).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            declared_digest_slice@.len() != BYTEARRAY_REF_DIGEST_LEN as int
                ==> res == Err(CoreByteArrayReflectError::InvalidDigestLength),
            match res {
                Ok(w) => {
                    declared_digest_slice@.len() == BYTEARRAY_REF_DIGEST_LEN as int
                        && spec_witness_code_len(w) == declared_len
                        && spec_witness_code_len(w) == actual_code@.len() as u64
                        && spec_witness_code_len(w) <= BYTEARRAY_REF_MAX_CODE_BYTES
                        && spec_digest32_nonzero(spec_witness_blake3_digest(w)@)
                        && (forall|j: int|
                            0 <= j < 32 ==> #[trigger] spec_witness_blake3_digest(w)@[j]
                                == declared_digest_slice@[j])
                        && spec_witness_digest_nonzero(w)
                        && spec_witness_length_matched(w)
                        && spec_witness_digest_matched(w)
                },
                Err(_) => true,
            },
    )
)]
pub fn verify_bytearray_ref_binding_from_slice(
    declared_len: u64,
    declared_digest_slice: &[u8],
    actual_code: &[u8],
) -> Result<ByteArrayRefBindingWitness, CoreByteArrayReflectError> {
    if declared_digest_slice.len() != BYTEARRAY_REF_DIGEST_LEN {
        return Err(CoreByteArrayReflectError::InvalidDigestLength);
    }
    let mut fixed: [u8; 32] = [0u8; 32];
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                declared_digest_slice@.len() == 32,
                0 <= i <= 32,
                forall|k: int| 0 <= k < i ==> #[trigger] fixed@[k] == declared_digest_slice@[k],
            decreases 32 - i,
        )
    )]
    while i < 32usize {
        fixed[i] = declared_digest_slice[i];
        i = i + 1usize;
    }
    verify_bytearray_ref_binding(declared_len, &fixed, actual_code)
}

/// Parse Lean 4 `NatLit` decimal length bytes + `StrLit` 64-char lower-case hex digest bytes
/// from an `NLD1` `ByteArrayRef.mk` term and verify them against `actual_code`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => {
                    spec_is_canonical_decimal(len_digits@)
                        && spec_is_valid_hex64(digest_hex@)
                        && spec_witness_code_len(w) as int == spec_decimal_value(len_digits@)
                        && spec_witness_code_len(w) == actual_code@.len() as u64
                        && spec_witness_code_len(w) <= BYTEARRAY_REF_MAX_CODE_BYTES
                        && spec_digest32_nonzero(spec_witness_blake3_digest(w)@)
                        && (forall|j: int|
                            0 <= j < 32 ==> #[trigger] spec_witness_blake3_digest(w)@[j]
                                == spec_hex_pair_byte(digest_hex@[2 * j], digest_hex@[2 * j + 1]))
                        && spec_witness_digest_nonzero(w)
                        && spec_witness_length_matched(w)
                        && spec_witness_digest_matched(w)
                },
                Err(_) => true,
            },
    )
)]
pub fn verify_bytearray_ref_from_literals(
    len_digits: &[u8],
    digest_hex: &[u8],
    actual_code: &[u8],
) -> Result<ByteArrayRefBindingWitness, CoreByteArrayReflectError> {
    let declared_len = parse_bytearray_ref_decimal_u64(len_digits)?;
    let declared_digest = parse_bytearray_ref_hex32(digest_hex)?;
    verify_bytearray_ref_binding(declared_len, &declared_digest, actual_code)
}

/// Constant-time exact byte-slice equality helper for canonical `ByteArrayRef` symbol names
/// (XOR-fold without short-circuiting over equal-length slices).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (a@ == b@),
    )
)]
fn bytes_eq_exact(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u8 = 0u8;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                a@.len() == b@.len(),
                0 <= i <= a@.len(),
                (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k]),
            decreases a@.len() - i,
        )
    )]
    while i < a.len() {
        let x = a[i] ^ b[i];
        let next = diff | x;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_xor_eq_iff(a@[i as int], b@[i as int]);
            lemma_or_nonzero_iff(diff, x);
        }
        diff = next;
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if diff == 0u8 {
            assert(a@ =~= b@);
        }
    }
    diff == 0u8
}

/// Return `true` iff `name_bytes` equals [`BYTEARRAY_REF_TYPE_NAME_BYTES`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (name_bytes@ == BYTEARRAY_REF_TYPE_NAME_BYTES@),
    )
)]
#[must_use]
pub fn is_bytearray_ref_type_name_bytes(name_bytes: &[u8]) -> bool {
    bytes_eq_exact(name_bytes, &BYTEARRAY_REF_TYPE_NAME_BYTES)
}

/// Return `true` iff `name_bytes` equals [`BYTEARRAY_REF_CTOR_NAME_BYTES`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (name_bytes@ == BYTEARRAY_REF_CTOR_NAME_BYTES@),
    )
)]
#[must_use]
pub fn is_bytearray_ref_ctor_name_bytes(name_bytes: &[u8]) -> bool {
    bytes_eq_exact(name_bytes, &BYTEARRAY_REF_CTOR_NAME_BYTES)
}
