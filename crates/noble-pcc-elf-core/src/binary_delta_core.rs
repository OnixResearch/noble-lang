//! Verus-verified `#![no_std]` `NLD1` Binary Delta Wire Envelope & Bounded
//! Canonical ULEB128 Decoder Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` for bare-metal targets with zero code duplication,
//! zero raw pointers, zero `unsafe`, zero proof bypasses, zero `..` struct
//! wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Exact 4-byte `NLD1` wire magic (`b"NLD1"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_MAGIC: [u8; 4] = [0x4eu8, 0x4cu8, 0x44u8, 0x31u8];

/// Supported `NLD1` wire format version (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_VERSION: u16 = 1u16;

/// Exact fixed byte length of the `NLD1` header (`96` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_HEADER_BYTES: u64 = 96u64;

/// Hard upper bound on total `NLD1` wire buffer length (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NLD1_WIRE_BYTES: u64 = 16u64 * 1024u64 * 1024u64;

/// Minimum required section count in an `NLD1` envelope (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MIN_NLD1_SECTIONS: u32 = 1u32;

/// Hard upper bound on section count in an `NLD1` envelope (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NLD1_SECTIONS: u32 = 64u32;

/// Maximum byte length of a canonical `u32` ULEB128 varint (`5` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ULEB128_MAX_BYTES_U32: usize = 5usize;

/// Maximum byte length of a canonical `u64` ULEB128 varint (`10` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ULEB128_MAX_BYTES_U64: usize = 10usize;

/// Closed fail-closed error enum for `NLD1` header envelope verification and
/// bounded canonical ULEB128 decoding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nld1CoreError {
    BadMagic,
    UnsupportedVersion,
    NonZeroFlags,
    ZeroSections,
    SectionCountExceedsMax,
    HeaderPayloadOverflow,
    TruncatedHeader,
    TruncatedPayload,
    TrailingBytes,
    WireTooLarge,
    InvalidMaxBytes,
    OffsetOutOfBounds,
    Uleb128Truncated,
    Uleb128Overflow,
    Uleb128NonCanonical,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_nld1_header_envelope`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::binary_delta_core::VerifiedNld1Header;
/// let _forged = VerifiedNld1Header {
///     version: 1,
///     flags: 0,
///     section_count: 5,
///     header_len: 96,
///     payload_len: 0,
///     total_bytes: 96,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNld1Header {
    version: u16,
    flags: u16,
    section_count: u32,
    header_len: u64,
    payload_len: u64,
    total_bytes: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNld1Header {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_nld1_version(*self)))]
    pub const fn version(&self) -> u16 {
        self.version
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_nld1_flags(*self)))]
    pub const fn flags(&self) -> u16 {
        self.flags
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_nld1_section_count(*self)))]
    pub const fn section_count(&self) -> u32 {
        self.section_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_nld1_header_len(*self)))]
    pub const fn header_len(&self) -> u64 {
        self.header_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_nld1_payload_len(*self)))]
    pub const fn payload_len(&self) -> u64 {
        self.payload_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_nld1_total_bytes(*self)))]
    pub const fn total_bytes(&self) -> u64 {
        self.total_bytes
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_verified_nld1_version(h: VerifiedNld1Header) -> u16 {
    h.version
}

pub closed spec fn spec_verified_nld1_flags(h: VerifiedNld1Header) -> u16 {
    h.flags
}

pub closed spec fn spec_verified_nld1_section_count(h: VerifiedNld1Header) -> u32 {
    h.section_count
}

pub closed spec fn spec_verified_nld1_header_len(h: VerifiedNld1Header) -> u64 {
    h.header_len
}

pub closed spec fn spec_verified_nld1_payload_len(h: VerifiedNld1Header) -> u64 {
    h.payload_len
}

pub closed spec fn spec_verified_nld1_total_bytes(h: VerifiedNld1Header) -> u64 {
    h.total_bytes
}

/// Exact 4-byte `NLD1` magic predicate (`b"NLD1"`).
pub open spec fn spec_nld1_magic_ok(magic: Seq<u8>) -> bool {
    magic.len() == 4
        && magic[0] == 0x4eu8
        && magic[1] == 0x4cu8
        && magic[2] == 0x44u8
        && magic[3] == 0x31u8
}

/// Exact `NLD1` header envelope validity predicate:
/// 1. Exact 4-byte `b"NLD1"` magic,
/// 2. Supported version (`NLD1_VERSION == 1`),
/// 3. Zero reserved flags (`flags == 0`),
/// 4. Bounded section count (`1 <= section_count <= MAX_NLD1_SECTIONS`),
/// 5. Non-overflowing `NLD1_HEADER_BYTES + payload_len == total_bytes`,
/// 6. Total wire size within `MAX_NLD1_WIRE_BYTES`.
pub open spec fn spec_nld1_header_envelope_valid(
    magic: Seq<u8>,
    version: u16,
    flags: u16,
    section_count: u32,
    payload_len: u64,
    total_bytes: u64,
) -> bool {
    spec_nld1_magic_ok(magic)
        && version == NLD1_VERSION
        && flags == 0u16
        && section_count >= MIN_NLD1_SECTIONS
        && section_count <= MAX_NLD1_SECTIONS
        && (NLD1_HEADER_BYTES as int) + (payload_len as int) <= u64::MAX as int
        && (NLD1_HEADER_BYTES as int) + (payload_len as int) == total_bytes as int
        && total_bytes <= MAX_NLD1_WIRE_BYTES
}

/// Mathematical power of two `2^e` on `nat`.
pub open spec fn spec_pow2(e: nat) -> nat
    decreases e,
{
    if e == 0 {
        1nat
    } else {
        2nat * spec_pow2((e - 1) as nat)
    }
}

/// Mathematical value of the first `count` 7-bit ULEB128 groups starting at `offset`.
pub open spec fn spec_uleb128_prefix_val(bytes: Seq<u8>, offset: int, count: nat) -> nat
    decreases count,
{
    if count == 0 {
        0nat
    } else {
        let prev = (count - 1) as nat;
        let b = bytes[offset + (prev as int)];
        spec_uleb128_prefix_val(bytes, offset, prev)
            + (((b & 0x7fu8) as nat) * spec_pow2(prev * 7nat))
    }
}

/// Whether `bytes[offset..offset + len]` is a valid bounded canonical `u64` ULEB128
/// encoding within `max_bytes` (`1 <= len <= max_bytes <= 10`).
pub open spec fn spec_uleb128_valid_len(
    bytes: Seq<u8>,
    offset: int,
    max_bytes: int,
    len: int,
) -> bool {
    1 <= max_bytes <= ULEB128_MAX_BYTES_U64 as int
        && 1 <= len <= max_bytes
        && 0 <= offset
        && offset + len <= bytes.len()
        && (forall|k: int| 0 <= k < len - 1 ==> (#[trigger] bytes[offset + k] & 0x80u8) != 0u8)
        && (bytes[offset + len - 1] & 0x80u8) == 0u8
        && (len > 1 ==> bytes[offset + len - 1] != 0u8)
        && (len == ULEB128_MAX_BYTES_U64 as int ==> (bytes[offset + len - 1] & 0xfe_u8) == 0u8)
}

/// Whether `bytes` at `offset` begins a valid bounded canonical `u64` ULEB128 encoding
/// within `max_bytes` bytes (`<= 10` bytes, no `u64` shift or value overflow).
pub open spec fn spec_uleb128_valid_at(
    bytes: Seq<u8>,
    offset: int,
    max_bytes: int,
) -> bool {
    exists|len: int| spec_uleb128_valid_len(bytes, offset, max_bytes, len)
}

/// Exact concrete powers of two `2^(step * 7)` for `step < 10`.
proof fn lemma_pow2_shift7_exact(step: nat)
    requires
        step < 10nat,
    ensures
        step == 0 ==> spec_pow2(0nat) == 1nat,
        step == 1 ==> spec_pow2(7nat) == 128nat,
        step == 2 ==> spec_pow2(14nat) == 16_384nat,
        step == 3 ==> spec_pow2(21nat) == 2_097_152nat,
        step == 4 ==> spec_pow2(28nat) == 268_435_456nat,
        step == 5 ==> spec_pow2(35nat) == 34_359_738_368nat,
        step == 6 ==> spec_pow2(42nat) == 4_398_046_511_104nat,
        step == 7 ==> spec_pow2(49nat) == 562_949_953_421_312nat,
        step == 8 ==> spec_pow2(56nat) == 72_057_594_037_927_936nat,
        step == 9 ==> spec_pow2(63nat) == 9_223_372_036_854_775_808nat,
{
    assert(spec_pow2(0nat) == 1nat);
    assert(spec_pow2(7nat) == 128nat) by (compute_only);
    assert(spec_pow2(14nat) == 16_384nat) by (compute_only);
    assert(spec_pow2(21nat) == 2_097_152nat) by (compute_only);
    assert(spec_pow2(28nat) == 268_435_456nat) by (compute_only);
    assert(spec_pow2(35nat) == 34_359_738_368nat) by (compute_only);
    assert(spec_pow2(42nat) == 4_398_046_511_104nat) by (compute_only);
    assert(spec_pow2(49nat) == 562_949_953_421_312nat) by (compute_only);
    assert(spec_pow2(56nat) == 72_057_594_037_927_936nat) by (compute_only);
    assert(spec_pow2(63nat) == 9_223_372_036_854_775_808nat) by (compute_only);
}

/// Bit-vector proof that a 10th ULEB128 byte with `(b & 0xfe) == 0` has no continuation
/// bit (`(b & 0x80) == 0`) and payload `b & 0x7f <= 1`.
proof fn lemma_uleb128_tenth_byte_bits(b: u8)
    requires
        (b & 0xfe_u8) == 0u8,
    ensures
        (b & 0x80_u8) == 0u8,
        (b & 0x7f_u8) <= 1u8,
{
    assert((b & 0xfe_u8) == 0u8 ==> ((b & 0x80_u8) == 0u8 && (b & 0x7f_u8) <= 1u8))
        by (bit_vector);
}

/// Bit-vector proof that `(0u8 & 0x80u8) == 0u8`.
proof fn lemma_zero_byte_not_continuation()
    ensures
        (0u8 & 0x80_u8) == 0u8,
{
    assert((0u8 & 0x80_u8) == 0u8) by (bit_vector);
}

/// Bit-vector proof for `acc | (payload << shift)` on steps `0..9` (`shift <= 56`):
/// no shift overflow, exact arithmetic sum, and result strictly below `2^((step + 1) * 7)`.
proof fn lemma_uleb128_bv_step_lt9(acc: u64, b: u8, shift: u32, factor: u64, next_bound: u64)
    requires
        shift == 0u32 && factor == 1u64 && next_bound == 128u64
            || shift == 7u32 && factor == 128u64 && next_bound == 16_384u64
            || shift == 14u32 && factor == 16_384u64 && next_bound == 2_097_152u64
            || shift == 21u32 && factor == 2_097_152u64 && next_bound == 268_435_456u64
            || shift == 28u32 && factor == 268_435_456u64 && next_bound == 34_359_738_368u64
            || shift == 35u32 && factor == 34_359_738_368u64 && next_bound == 4_398_046_511_104u64
            || shift == 42u32 && factor == 4_398_046_511_104u64 && next_bound == 562_949_953_421_312u64
            || shift == 49u32 && factor == 562_949_953_421_312u64 && next_bound == 72_057_594_037_927_936u64
            || shift == 56u32 && factor == 72_057_594_037_927_936u64 && next_bound == 9_223_372_036_854_775_808u64,
        acc < factor,
    ensures
        (((b & 0x7fu8) as u64) << shift) as nat == ((b & 0x7fu8) as nat) * (factor as nat),
        (acc | (((b & 0x7fu8) as u64) << shift)) as nat
            == (acc as nat) + ((b & 0x7fu8) as nat) * (factor as nat),
        (acc | (((b & 0x7fu8) as u64) << shift)) < next_bound,
{
    let p: u64 = (b & 0x7fu8) as u64;
    assert(p < 128u64) by (bit_vector)
        requires
            p == (b & 0x7fu8) as u64;
    assert((factor as nat) * 128nat == (next_bound as nat));
    assert((p as nat) * (factor as nat) < (next_bound as nat)) by (nonlinear_arith)
        requires
            factor > 0u64,
            p < 128u64,
            (factor as nat) * 128nat == (next_bound as nat);
    assert((acc as nat) + (p as nat) * (factor as nat) < (next_bound as nat)) by (nonlinear_arith)
        requires
            factor > 0u64,
            acc < factor,
            p < 128u64,
            (factor as nat) * 128nat == (next_bound as nat);
    let prod: u64 = ((p as nat) * (factor as nat)) as u64;
    let sum: u64 = ((acc as nat) + (prod as nat)) as u64;
    assert(prod == mul(p, factor)) by (nonlinear_arith)
        requires
            prod as nat == (p as nat) * (factor as nat),
            (p as nat) * (factor as nat) <= u64::MAX as nat;
    assert(sum == add(acc, prod)) by (nonlinear_arith)
        requires
            sum as nat == (acc as nat) + (prod as nat),
            (acc as nat) + (prod as nat) <= u64::MAX as nat;
    assert(
        (shift == 0u32 && factor == 1u64 && next_bound == 128u64
            || shift == 7u32 && factor == 128u64 && next_bound == 16_384u64
            || shift == 14u32 && factor == 16_384u64 && next_bound == 2_097_152u64
            || shift == 21u32 && factor == 2_097_152u64 && next_bound == 268_435_456u64
            || shift == 28u32 && factor == 268_435_456u64 && next_bound == 34_359_738_368u64
            || shift == 35u32 && factor == 34_359_738_368u64 && next_bound == 4_398_046_511_104u64
            || shift == 42u32 && factor == 4_398_046_511_104u64 && next_bound == 562_949_953_421_312u64
            || shift == 49u32 && factor == 562_949_953_421_312u64 && next_bound == 72_057_594_037_927_936u64
            || shift == 56u32 && factor == 72_057_594_037_927_936u64 && next_bound == 9_223_372_036_854_775_808u64)
        && acc < factor
        && p < 128u64
        ==> (
            (p << shift) == mul(p, factor)
            && (acc | (p << shift)) == add(acc, p << shift)
            && (acc | (p << shift)) < next_bound
        )
    ) by (bit_vector);
}

/// Bit-vector proof for `acc | (payload << 63)` on the 10th byte (`step == 9`).
proof fn lemma_uleb128_bv_step_9(acc: u64, b: u8)
    requires
        acc < 9_223_372_036_854_775_808u64,
        (b & 0xfe_u8) == 0u8,
    ensures
        (((b & 0x7fu8) as u64) << 63u32) as nat
            == ((b & 0x7fu8) as nat) * 9_223_372_036_854_775_808nat,
        (acc | (((b & 0x7fu8) as u64) << 63u32)) as nat
            == (acc as nat) + ((b & 0x7fu8) as nat) * 9_223_372_036_854_775_808nat,
{
    let p: u64 = (b & 0x7fu8) as u64;
    assert((b & 0xfe_u8) == 0u8 && p == (b & 0x7fu8) as u64 ==> p <= 1u64) by (bit_vector);
    let factor: u64 = 9_223_372_036_854_775_808u64;
    let prod: u64 = ((p as nat) * (factor as nat)) as u64;
    let sum: u64 = ((acc as nat) + (prod as nat)) as u64;
    assert(prod == mul(p, factor)) by (nonlinear_arith)
        requires
            p <= 1u64,
            factor == 9_223_372_036_854_775_808u64,
            prod as nat == (p as nat) * (factor as nat);
    assert(sum == add(acc, prod)) by (nonlinear_arith)
        requires
            acc < 9_223_372_036_854_775_808u64,
            prod <= 9_223_372_036_854_775_808u64,
            sum as nat == (acc as nat) + (prod as nat);
    assert(
        acc < 9_223_372_036_854_775_808u64 && p <= 1u64
        ==> (
            (p << 63u32) == mul(p, 9_223_372_036_854_775_808u64)
            && (acc | (p << 63u32)) == add(acc, p << 63u32)
        )
    ) by (bit_vector);
}

/// Unified arithmetic bridge proving each ULEB128 step matches `spec_uleb128_prefix_val`.
proof fn lemma_uleb128_step_sound(
    bytes: Seq<u8>,
    offset: int,
    step: usize,
    acc: u64,
    b: u8,
)
    requires
        step < 10usize,
        0 <= offset,
        offset + (step as int) < bytes.len(),
        bytes[offset + (step as int)] == b,
        acc as nat == spec_uleb128_prefix_val(bytes, offset, step as nat),
        (acc as nat) < spec_pow2((step * 7) as nat),
        step == 9usize ==> (b & 0xfe_u8) == 0u8,
    ensures
        (acc | (((b & 0x7fu8) as u64) << ((step * 7) as u32))) as nat
            == spec_uleb128_prefix_val(bytes, offset, (step + 1) as nat),
        step < 9usize ==> ((acc | (((b & 0x7fu8) as u64) << ((step * 7) as u32))) as nat)
            < spec_pow2(((step + 1) * 7) as nat),
{
    lemma_pow2_shift7_exact(step as nat);
    if step < 9usize {
        lemma_pow2_shift7_exact((step + 1) as nat);
    }
    if step == 0usize {
        lemma_uleb128_bv_step_lt9(acc, b, 0u32, 1u64, 128u64);
    } else if step == 1usize {
        lemma_uleb128_bv_step_lt9(acc, b, 7u32, 128u64, 16_384u64);
    } else if step == 2usize {
        lemma_uleb128_bv_step_lt9(acc, b, 14u32, 16_384u64, 2_097_152u64);
    } else if step == 3usize {
        lemma_uleb128_bv_step_lt9(acc, b, 21u32, 2_097_152u64, 268_435_456u64);
    } else if step == 4usize {
        lemma_uleb128_bv_step_lt9(acc, b, 28u32, 268_435_456u64, 34_359_738_368u64);
    } else if step == 5usize {
        lemma_uleb128_bv_step_lt9(acc, b, 35u32, 34_359_738_368u64, 4_398_046_511_104u64);
    } else if step == 6usize {
        lemma_uleb128_bv_step_lt9(acc, b, 42u32, 4_398_046_511_104u64, 562_949_953_421_312u64);
    } else if step == 7usize {
        lemma_uleb128_bv_step_lt9(acc, b, 49u32, 562_949_953_421_312u64, 72_057_594_037_927_936u64);
    } else if step == 8usize {
        lemma_uleb128_bv_step_lt9(
            acc,
            b,
            56u32,
            72_057_594_037_927_936u64,
            9_223_372_036_854_775_808u64,
        );
    } else {
        lemma_uleb128_bv_step_9(acc, b);
    }
}

/// Constructive refutation: any header with magic different from exact `b"NLD1"`
/// NEVER satisfies `spec_nld1_header_envelope_valid` and can NEVER mint `VerifiedNld1Header`.
pub proof fn lemma_nld1_bad_magic_rejected(
    magic: Seq<u8>,
    version: u16,
    flags: u16,
    section_count: u32,
    payload_len: u64,
    total_bytes: u64,
)
    requires
        magic.len() != 4
            || magic[0] != 0x4eu8
            || magic[1] != 0x4cu8
            || magic[2] != 0x44u8
            || magic[3] != 0x31u8,
    ensures
        !spec_nld1_header_envelope_valid(
            magic,
            version,
            flags,
            section_count,
            payload_len,
            total_bytes,
        ),
{
}

/// Constructive refutation: any truncated envelope where `total_bytes < 96 + payload_len`
/// (including `total_bytes < 96` or `u64` overflow of `96 + payload_len`) NEVER satisfies
/// `spec_nld1_header_envelope_valid` and can NEVER mint `VerifiedNld1Header`.
pub proof fn lemma_nld1_truncated_payload_rejected(
    magic: Seq<u8>,
    version: u16,
    flags: u16,
    section_count: u32,
    payload_len: u64,
    total_bytes: u64,
)
    requires
        (total_bytes as int) < (NLD1_HEADER_BYTES as int) + (payload_len as int),
    ensures
        !spec_nld1_header_envelope_valid(
            magic,
            version,
            flags,
            section_count,
            payload_len,
            total_bytes,
        ),
{
}

/// Constructive refutation: any ULEB128 byte stream that exceeds `max_bytes` (all `max_bytes`
/// bytes carry the continuation bit `0x80`), requests `max_bytes > 10`, or overflows `u64`
/// on the 10th byte (`(bytes[offset + 9] & 0xfe) != 0` after 9 continuation bytes) NEVER
/// satisfies `spec_uleb128_valid_at` and can NEVER overflow `u64`.
pub proof fn lemma_uleb128_overflow_rejected(
    bytes: Seq<u8>,
    offset: int,
    max_bytes: int,
)
    requires
        max_bytes > ULEB128_MAX_BYTES_U64 as int
            || (1 <= max_bytes <= ULEB128_MAX_BYTES_U64 as int
                && 0 <= offset
                && offset + max_bytes <= bytes.len()
                && (forall|k: int|
                    0 <= k < max_bytes ==> (#[trigger] bytes[offset + k] & 0x80u8) != 0u8))
            || (max_bytes == ULEB128_MAX_BYTES_U64 as int
                && 0 <= offset
                && offset + 10 <= bytes.len()
                && (forall|k: int| 0 <= k < 9 ==> (#[trigger] bytes[offset + k] & 0x80u8) != 0u8)
                && (bytes[offset + 9] & 0xfe_u8) != 0u8),
    ensures
        !spec_uleb128_valid_at(bytes, offset, max_bytes),
{
    if spec_uleb128_valid_at(bytes, offset, max_bytes) {
        let len = choose|len: int| spec_uleb128_valid_len(bytes, offset, max_bytes, len);
        if max_bytes > ULEB128_MAX_BYTES_U64 as int {
            assert(false);
        } else if 1 <= max_bytes <= ULEB128_MAX_BYTES_U64 as int
            && 0 <= offset
            && offset + max_bytes <= bytes.len()
            && (forall|k: int|
                0 <= k < max_bytes ==> (#[trigger] bytes[offset + k] & 0x80u8) != 0u8)
        {
            assert((bytes[offset + (len - 1)] & 0x80u8) != 0u8);
            assert(false);
        } else {
            if len <= 9 {
                assert((bytes[offset + (len - 1)] & 0x80u8) != 0u8);
                assert(false);
            } else {
                assert(len == 10);
                assert((bytes[offset + 9] & 0xfe_u8) == 0u8);
                assert(false);
            }
        }
    }
}

} // verus!

/// Verus-verified `NLD1` wire header envelope validator.
///
/// Proves bidirectionally that `Ok(VerifiedNld1Header)` is minted IFF:
/// 1. `magic` equals exact `b"NLD1"`,
/// 2. `version == NLD1_VERSION` (`1`),
/// 3. `flags == 0`,
/// 4. `1 <= section_count <= MAX_NLD1_SECTIONS`,
/// 5. `NLD1_HEADER_BYTES + payload_len` does not overflow `u64` and equals `total_bytes`,
/// 6. `total_bytes <= MAX_NLD1_WIRE_BYTES`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nld1_header_envelope_valid(
                magic@,
                version,
                flags,
                section_count,
                payload_len,
                total_bytes,
            ),
            match res {
                Ok(h) =>
                    spec_nld1_header_envelope_valid(
                        magic@,
                        version,
                        flags,
                        section_count,
                        payload_len,
                        total_bytes,
                    )
                    && spec_verified_nld1_version(h) == NLD1_VERSION
                    && spec_verified_nld1_flags(h) == 0u16
                    && spec_verified_nld1_section_count(h) == section_count
                    && spec_verified_nld1_header_len(h) == NLD1_HEADER_BYTES
                    && spec_verified_nld1_payload_len(h) == payload_len
                    && spec_verified_nld1_total_bytes(h) == total_bytes
                    && (spec_verified_nld1_header_len(h) as int)
                        + (spec_verified_nld1_payload_len(h) as int)
                        == spec_verified_nld1_total_bytes(h) as int,
                Err(_) => !spec_nld1_header_envelope_valid(
                    magic@,
                    version,
                    flags,
                    section_count,
                    payload_len,
                    total_bytes,
                ),
            },
    )
)]
pub fn verify_nld1_header_envelope(
    magic: &[u8; 4],
    version: u16,
    flags: u16,
    section_count: u32,
    payload_len: u64,
    total_bytes: u64,
) -> Result<VerifiedNld1Header, Nld1CoreError> {
    if magic[0] != 0x4eu8 || magic[1] != 0x4cu8 || magic[2] != 0x44u8 || magic[3] != 0x31u8 {
        return Err(Nld1CoreError::BadMagic);
    }
    if version != NLD1_VERSION {
        return Err(Nld1CoreError::UnsupportedVersion);
    }
    if flags != 0u16 {
        return Err(Nld1CoreError::NonZeroFlags);
    }
    if section_count < MIN_NLD1_SECTIONS {
        return Err(Nld1CoreError::ZeroSections);
    }
    if section_count > MAX_NLD1_SECTIONS {
        return Err(Nld1CoreError::SectionCountExceedsMax);
    }
    if payload_len > u64::MAX - NLD1_HEADER_BYTES {
        return Err(Nld1CoreError::HeaderPayloadOverflow);
    }
    if total_bytes < NLD1_HEADER_BYTES {
        return Err(Nld1CoreError::TruncatedHeader);
    }
    let expected_total: u64 = NLD1_HEADER_BYTES + payload_len;
    if total_bytes < expected_total {
        return Err(Nld1CoreError::TruncatedPayload);
    }
    if total_bytes > expected_total {
        return Err(Nld1CoreError::TrailingBytes);
    }
    if total_bytes > MAX_NLD1_WIRE_BYTES {
        return Err(Nld1CoreError::WireTooLarge);
    }
    Ok(VerifiedNld1Header {
        version,
        flags: 0u16,
        section_count,
        header_len: NLD1_HEADER_BYTES,
        payload_len,
        total_bytes,
    })
}

/// Verus-verified bounded canonical `u64` ULEB128 decoder.
///
/// Proves bounded loop termination (`<= max_bytes <= 10` bytes), zero `u64` shift or
/// value overflow, canonical minimal encoding, strict forward progress
/// (`next_offset > offset && next_offset <= bytes.len()`), and exact mathematical
/// equivalence with [`spec_uleb128_prefix_val`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_uleb128_valid_at(bytes@, offset as int, max_bytes as int),
            match res {
                Ok((val, next_offset)) =>
                    1usize <= max_bytes
                    && max_bytes <= ULEB128_MAX_BYTES_U64
                    && next_offset > offset
                    && next_offset <= bytes@.len()
                    && next_offset - offset <= max_bytes
                    && next_offset - offset <= ULEB128_MAX_BYTES_U64
                    && spec_uleb128_valid_len(
                        bytes@,
                        offset as int,
                        max_bytes as int,
                        (next_offset - offset) as int,
                    )
                    && val as nat == spec_uleb128_prefix_val(
                        bytes@,
                        offset as int,
                        (next_offset - offset) as nat,
                    ),
                Err(_) => !spec_uleb128_valid_at(bytes@, offset as int, max_bytes as int),
            },
    )
)]
pub fn decode_uleb128_bounded(
    bytes: &[u8],
    offset: usize,
    max_bytes: usize,
) -> Result<(u64, usize), Nld1CoreError> {
    if max_bytes == 0usize || max_bytes > ULEB128_MAX_BYTES_U64 {
        return Err(Nld1CoreError::InvalidMaxBytes);
    }
    let total_len: usize = bytes.len();
    if offset >= total_len {
        return Err(Nld1CoreError::OffsetOutOfBounds);
    }
    let remaining: usize = total_len - offset;
    let mut acc: u64 = 0u64;
    let mut shift: u32 = 0u32;
    let mut step: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1usize <= max_bytes <= ULEB128_MAX_BYTES_U64,
            total_len == bytes@.len(),
            offset < total_len,
            remaining == total_len - offset,
            0usize <= step <= max_bytes,
            shift == (step * 7) as u32,
            acc as nat == spec_uleb128_prefix_val(bytes@, offset as int, step as nat),
            step < 10usize ==> (acc as nat) < spec_pow2((step * 7) as nat),
            forall|k: int| 0 <= k < step as int ==> (
                (offset as int) + k < bytes@.len()
                    && (#[trigger] bytes@[offset as int + k] & 0x80u8) != 0u8
            ),
        decreases max_bytes - step,
    ))]
    while step < max_bytes {
        if step >= remaining {
            #[cfg(verus_keep_ghost)]
            proof! {
                if spec_uleb128_valid_at(bytes@, offset as int, max_bytes as int) {
                    let len = choose|len: int|
                        spec_uleb128_valid_len(bytes@, offset as int, max_bytes as int, len);
                    if len <= step as int {
                        assert((bytes@[offset as int + (len - 1)] & 0x80u8) != 0u8);
                    }
                    assert(false);
                }
            }
            return Err(Nld1CoreError::Uleb128Truncated);
        }
        let idx: usize = offset + step;
        let b: u8 = bytes[idx];
        if step == 9usize && (b & 0xfe_u8) != 0u8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if spec_uleb128_valid_at(bytes@, offset as int, max_bytes as int) {
                    let len = choose|len: int|
                        spec_uleb128_valid_len(bytes@, offset as int, max_bytes as int, len);
                    if len <= 9 {
                        assert((bytes@[offset as int + (len - 1)] & 0x80u8) != 0u8);
                    } else {
                        assert(len == 10);
                        assert((bytes@[offset as int + 9] & 0xfe_u8) == 0u8);
                    }
                    assert(false);
                }
            }
            return Err(Nld1CoreError::Uleb128Overflow);
        }
        if step > 0usize && b == 0u8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_zero_byte_not_continuation();
                if spec_uleb128_valid_at(bytes@, offset as int, max_bytes as int) {
                    let len = choose|len: int|
                        spec_uleb128_valid_len(bytes@, offset as int, max_bytes as int, len);
                    if len <= step as int {
                        assert((bytes@[offset as int + (len - 1)] & 0x80u8) != 0u8);
                    } else if len == (step as int) + 1 {
                        assert(bytes@[offset as int + (step as int)] != 0u8);
                    } else {
                        assert((bytes@[offset as int + (step as int)] & 0x80u8) != 0u8);
                    }
                    assert(false);
                }
            }
            return Err(Nld1CoreError::Uleb128NonCanonical);
        }
        let payload: u64 = (b & 0x7fu8) as u64;
        let shifted: u64 = payload << shift;
        let next_acc: u64 = acc | shifted;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_uleb128_step_sound(bytes@, offset as int, step, acc, b);
            if step == 9usize {
                lemma_uleb128_tenth_byte_bits(b);
            }
        }
        if (b & 0x80u8) == 0u8 {
            let next_offset: usize = offset + step + 1usize;
            #[cfg(verus_keep_ghost)]
            proof! {
                let len = (step as int) + 1;
                assert(spec_uleb128_valid_len(bytes@, offset as int, max_bytes as int, len));
                assert(spec_uleb128_valid_at(bytes@, offset as int, max_bytes as int));
            }
            return Ok((next_acc, next_offset));
        }
        acc = next_acc;
        shift = shift + 7u32;
        step = step + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if spec_uleb128_valid_at(bytes@, offset as int, max_bytes as int) {
            let len = choose|len: int|
                spec_uleb128_valid_len(bytes@, offset as int, max_bytes as int, len);
            assert((bytes@[offset as int + (len - 1)] & 0x80u8) != 0u8);
            assert(false);
        }
    }
    Err(Nld1CoreError::Uleb128Overflow)
}
