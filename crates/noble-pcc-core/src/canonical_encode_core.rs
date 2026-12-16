//! Verus-verified `#![no_std]` Canonical Length-Prefixed Framing Codec &
//! Formal Injectivity Proofs (`[P1-26a]`, `[P2-7]`, `[P2-24]`, `[P3-13]`).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.
//!
//! Wire format for a length-prefixed frame `LP(payload)`:
//! - Bytes `[0..4)`: `u32` little-endian byte length of `payload`
//! - Bytes `[4..4 + payload.len())`: exact `payload` bytes
//!
//! Proves:
//! - `lemma_lp_frame_roundtrip`:
//!   `spec_decode_lp_frame(spec_encode_lp_frame(payload), 0) == Ok((payload, 4 + payload.len()))`
//! - `lemma_lp_frame_injective`:
//!   `spec_encode_lp_frame(a) == spec_encode_lp_frame(b) ==> a == b`
//! - `lemma_lp_pair_injective`:
//!   `spec_encode_lp_pair(a1, b1) == spec_encode_lp_pair(a2, b2) ==> a1 == a2 && b1 == b2`

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::elf64_loader::read_u32_le;
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::spec_u32_le_bits;

/// Exact byte length of a length-prefixed frame's `u32` little-endian length header.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LP_LEN_HEADER_BYTES: usize = 4;

/// Decoded length-prefixed frame bounds within an input byte slice.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecodedLpFrame {
    pub payload_start: usize,
    pub payload_len: usize,
    pub next_off: usize,
}

/// Fail-closed error codes returned by canonical length-prefixed framing codecs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CanonicalEncodeError {
    PayloadTooLarge,
    OffsetOutOfBounds,
    BufferTooSmall,
    TruncatedLengthHeader,
    TruncatedPayload,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Canonical 4-byte little-endian encoding of a `u32`.
pub open spec fn spec_u32_le_bytes(v: u32) -> Seq<u8> {
    seq![
        (v & 0xffu32) as u8,
        ((v >> 8u32) & 0xffu32) as u8,
        ((v >> 16u32) & 0xffu32) as u8,
        (v >> 24u32) as u8,
    ]
}

/// Canonical length-prefixed frame encoding `LE32(payload.len()) || payload`.
pub open spec fn spec_encode_lp_frame(payload: Seq<u8>) -> Seq<u8> {
    spec_u32_le_bytes(payload.len() as u32) + payload
}

/// Canonical domain/field-separated pair encoding `LP(a) || LP(b)`.
pub open spec fn spec_encode_lp_pair(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    spec_encode_lp_frame(a) + spec_encode_lp_frame(b)
}

/// Exact specification of decoding one length-prefixed frame at `off` in `buf`.
pub open spec fn spec_decode_lp_frame(
    buf: Seq<u8>,
    off: int,
) -> Result<(Seq<u8>, int), CanonicalEncodeError> {
    if off < 0 || off > buf.len() {
        Err(CanonicalEncodeError::OffsetOutOfBounds)
    } else if off + (LP_LEN_HEADER_BYTES as int) > buf.len() {
        Err(CanonicalEncodeError::TruncatedLengthHeader)
    } else {
        let len: int = spec_u32_le_bits(buf, off) as int;
        let payload_start: int = off + (LP_LEN_HEADER_BYTES as int);
        if payload_start + len > buf.len() {
            Err(CanonicalEncodeError::TruncatedPayload)
        } else {
            Ok((buf.subrange(payload_start, payload_start + len), payload_start + len))
        }
    }
}

/// Little-endian `u32` split/rejoin identity for `spec_u32_le_bytes`.
proof fn lemma_u32_le_bytes_roundtrip(v: u32, buf: Seq<u8>, off: int)
    requires
        0 <= off && off + 4 <= buf.len(),
        buf[off] == ((v & 0xffu32) as u8),
        buf[off + 1] == (((v >> 8u32) & 0xffu32) as u8),
        buf[off + 2] == (((v >> 16u32) & 0xffu32) as u8),
        buf[off + 3] == ((v >> 24u32) as u8),
    ensures
        spec_u32_le_bits(buf, off) == v,
{
    assert(
        ((((v & 0xffu32) as u8) as u32)
            | (((((v >> 8u32) & 0xffu32) as u8) as u32) << 8u32)
            | (((((v >> 16u32) & 0xffu32) as u8) as u32) << 16u32)
            | ((((v >> 24u32) as u8) as u32) << 24u32)) == v
    ) by (bit_vector);
}

/// Decoding a length-prefixed frame followed by an arbitrary `suffix` recovers
/// the exact `payload` and end offset `4 + payload.len()`.
pub proof fn lemma_lp_frame_roundtrip_with_suffix(payload: Seq<u8>, suffix: Seq<u8>)
    requires
        payload.len() <= u32::MAX as int,
    ensures
        spec_decode_lp_frame(spec_encode_lp_frame(payload) + suffix, 0)
            == Ok::<(Seq<u8>, int), CanonicalEncodeError>(
                (payload, (LP_LEN_HEADER_BYTES as int) + payload.len())
            ),
{
    let frame = spec_encode_lp_frame(payload);
    let combined = frame + suffix;
    let len_u32: u32 = payload.len() as u32;
    let hdr = spec_u32_le_bytes(len_u32);
    assert(hdr.len() == 4);
    assert(frame.len() == 4 + payload.len());
    assert(combined.len() == 4 + payload.len() + suffix.len());
    assert(combined[0] == hdr[0]);
    assert(combined[1] == hdr[1]);
    assert(combined[2] == hdr[2]);
    assert(combined[3] == hdr[3]);
    lemma_u32_le_bytes_roundtrip(len_u32, combined, 0);
    assert(spec_u32_le_bits(combined, 0) == len_u32);
    assert(combined.subrange(4, 4 + payload.len() as int) =~= payload);
}

/// Exact round-trip theorem: `decode_lp_frame(encode_lp_frame(payload)) == Ok((payload, end))`.
pub proof fn lemma_lp_frame_roundtrip(payload: Seq<u8>)
    requires
        payload.len() <= u32::MAX as int,
    ensures
        spec_decode_lp_frame(spec_encode_lp_frame(payload), 0)
            == Ok::<(Seq<u8>, int), CanonicalEncodeError>(
                (payload, (LP_LEN_HEADER_BYTES as int) + payload.len())
            ),
{
    lemma_lp_frame_roundtrip_with_suffix(payload, Seq::<u8>::empty());
    assert(spec_encode_lp_frame(payload) + Seq::<u8>::empty() =~= spec_encode_lp_frame(payload));
}

/// Injectivity of single length-prefixed framing.
pub proof fn lemma_lp_frame_injective(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() <= u32::MAX as int,
        b.len() <= u32::MAX as int,
        spec_encode_lp_frame(a) == spec_encode_lp_frame(b),
    ensures
        a == b,
{
    lemma_lp_frame_roundtrip(a);
    lemma_lp_frame_roundtrip(b);
    let res_a = spec_decode_lp_frame(spec_encode_lp_frame(a), 0);
    let res_b = spec_decode_lp_frame(spec_encode_lp_frame(b), 0);
    assert(res_a == res_b);
    assert(res_a->Ok_0.0 == a);
    assert(res_b->Ok_0.0 == b);
}

/// Formal domain/field-separation theorem: two length-prefixed pairs have equal
/// encodings IF AND ONLY IF both components are identical (`a1 == a2 && b1 == b2`).
pub proof fn lemma_lp_pair_injective(a1: Seq<u8>, b1: Seq<u8>, a2: Seq<u8>, b2: Seq<u8>)
    requires
        a1.len() <= u32::MAX as int,
        b1.len() <= u32::MAX as int,
        a2.len() <= u32::MAX as int,
        b2.len() <= u32::MAX as int,
        spec_encode_lp_pair(a1, b1) == spec_encode_lp_pair(a2, b2),
    ensures
        a1 == a2,
        b1 == b2,
{
    let enc1 = spec_encode_lp_pair(a1, b1);
    let enc2 = spec_encode_lp_pair(a2, b2);
    let f_a1 = spec_encode_lp_frame(a1);
    let f_b1 = spec_encode_lp_frame(b1);
    let f_a2 = spec_encode_lp_frame(a2);
    let f_b2 = spec_encode_lp_frame(b2);
    lemma_lp_frame_roundtrip_with_suffix(a1, f_b1);
    lemma_lp_frame_roundtrip_with_suffix(a2, f_b2);
    let r1 = spec_decode_lp_frame(enc1, 0);
    let r2 = spec_decode_lp_frame(enc2, 0);
    assert(r1 == r2);
    assert(r1->Ok_0.0 == a1);
    assert(r2->Ok_0.0 == a2);
    assert(a1 == a2);

    let split: int = (LP_LEN_HEADER_BYTES as int) + a1.len();
    assert(f_a1.len() == split);
    assert(f_a2.len() == split);
    assert(enc1.len() == split + f_b1.len());
    assert(enc2.len() == split + f_b2.len());
    assert(f_b1.len() == f_b2.len());
    assert forall|k: int| 0 <= k < f_b1.len() implies f_b1[k] == f_b2[k] by {
        assert(enc1[split + k] == f_b1[k]);
        assert(enc2[split + k] == f_b2[k]);
    };
    assert(f_b1 =~= f_b2);
    lemma_lp_frame_injective(b1, b2);
}

} // verus!

/// Writes `v` as 4 little-endian bytes into `out[off..off + 4]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            (off as int) + 4 <= old(out).len(),
        ensures
            final(out).len() == old(out).len(),
            final(out)@.subrange(off as int, (off as int) + 4) == spec_u32_le_bytes(v),
            spec_u32_le_bits(final(out)@, off as int) == v,
            forall|k: int|
                0 <= k < final(out).len() && (k < off as int || k >= (off as int) + 4)
                    ==> #[trigger] final(out)@[k] == old(out)@[k],
    )
)]
fn write_u32_le_exact(out: &mut [u8], off: usize, v: u32) {
    let b0 = v & 0xff;
    let b1 = (v >> 8u32) & 0xff;
    let b2 = (v >> 16u32) & 0xff;
    let b3 = v >> 24u32;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(b0 <= 255u32 && b1 <= 255u32 && b2 <= 255u32 && b3 <= 255u32) by (bit_vector)
            requires
                b0 == (v & 0xffu32),
                b1 == ((v >> 8u32) & 0xffu32),
                b2 == ((v >> 16u32) & 0xffu32),
                b3 == (v >> 24u32);
    }
    out[off] = if b0 <= u8::MAX as u32 { b0 as u8 } else { 0 };
    out[off.saturating_add(1)] = if b1 <= u8::MAX as u32 { b1 as u8 } else { 0 };
    out[off.saturating_add(2)] = if b2 <= u8::MAX as u32 { b2 as u8 } else { 0 };
    out[off.saturating_add(3)] = if b3 <= u8::MAX as u32 { b3 as u8 } else { 0 };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(out@[off as int] == ((v & 0xffu32) as u8));
        assert(out@[(off as int) + 1] == (((v >> 8u32) & 0xffu32) as u8));
        assert(out@[(off as int) + 2] == (((v >> 16u32) & 0xffu32) as u8));
        assert(out@[(off as int) + 3] == ((v >> 24u32) as u8));
        assert(out@.subrange(off as int, (off as int) + 4) =~= spec_u32_le_bytes(v));
        lemma_u32_le_bytes_roundtrip(v, out@, off as int);
    }
}

/// Encodes `payload` as `LE32(payload.len()) || payload` into `out[off..]`,
/// returning `Ok(off + 4 + payload.len())` on success or failing closed without
/// mutating `out` on error.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out).len() == old(out).len(),
            res.is_ok() <==> (
                payload.len() <= u32::MAX as usize
                    && off <= old(out).len()
                    && (off as int) + (LP_LEN_HEADER_BYTES as int) + payload.len() <= old(out).len()
            ),
            match res {
                Ok(end) => {
                    end as int == (off as int) + (LP_LEN_HEADER_BYTES as int) + payload.len()
                        && end <= final(out).len()
                        && final(out)@.subrange(off as int, end as int)
                            == spec_encode_lp_frame(payload@)
                        && (forall|k: int|
                            0 <= k < final(out).len() && (k < off as int || k >= end as int)
                                ==> #[trigger] final(out)@[k] == old(out)@[k])
                },
                Err(_) => final(out)@ == old(out)@,
            },
    )
)]
pub fn encode_lp_frame(
    payload: &[u8],
    out: &mut [u8],
    off: usize,
) -> Result<usize, CanonicalEncodeError> {
    if payload.len() > u32::MAX as usize {
        return Err(CanonicalEncodeError::PayloadTooLarge);
    }
    if off > out.len() {
        return Err(CanonicalEncodeError::OffsetOutOfBounds);
    }
    let avail = out.len().saturating_sub(off);
    if avail < LP_LEN_HEADER_BYTES {
        return Err(CanonicalEncodeError::BufferTooSmall);
    }
    if avail.saturating_sub(LP_LEN_HEADER_BYTES) < payload.len() {
        return Err(CanonicalEncodeError::BufferTooSmall);
    }

    let len_u32 = if payload.len() <= u32::MAX as usize {
        payload.len() as u32
    } else {
        return Err(CanonicalEncodeError::PayloadTooLarge);
    };
    write_u32_le_exact(out, off, len_u32);

    let payload_start = off.saturating_add(LP_LEN_HEADER_BYTES);
    let n = payload.len();
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out.len() == old(out).len(),
            n == payload.len(),
            len_u32 as int == n,
            i <= n,
            payload_start as int == (off as int) + (LP_LEN_HEADER_BYTES as int),
            (payload_start as int) + n <= out.len(),
            out@.subrange(off as int, payload_start as int) == spec_u32_le_bytes(len_u32),
            forall|j: int| 0 <= j < i ==> #[trigger] out@[(payload_start as int) + j] == payload@[j],
            forall|k: int|
                0 <= k < out.len() && (k < off as int || k >= (payload_start as int) + i)
                    ==> #[trigger] out@[k] == old(out)@[k],
        decreases n - i,
    ))]
    while i < n {
        let dst = payload_start.saturating_add(i);
        out[dst] = payload[i];
        i = i.saturating_add(1);
    }

    let end = payload_start.saturating_add(n);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < payload@.len() implies
            out@.subrange(payload_start as int, end as int)[j] == #[trigger] payload@[j] by {
            assert(out@[(payload_start as int) + j] == payload@[j]);
        };
        assert(out@.subrange(payload_start as int, end as int) =~= payload@);
        assert(
            out@.subrange(off as int, end as int)
                =~= out@.subrange(off as int, payload_start as int)
                    + out@.subrange(payload_start as int, end as int)
        );
        assert(out@.subrange(off as int, end as int) =~= spec_encode_lp_frame(payload@));
    }
    Ok(end)
}

/// Decodes one canonical length-prefixed frame starting at `off` in `buf`,
/// returning exact validated bounds (`payload_start`, `payload_len`, `next_off`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_decode_lp_frame(buf@, off as int).is_ok(),
            match res {
                Ok(frame) => {
                    frame.payload_start as int == (off as int) + (LP_LEN_HEADER_BYTES as int)
                        && frame.next_off as int
                            == (frame.payload_start as int) + (frame.payload_len as int)
                        && frame.next_off <= buf.len()
                        && spec_decode_lp_frame(buf@, off as int)
                            == Ok::<(Seq<u8>, int), CanonicalEncodeError>((
                                buf@.subrange(frame.payload_start as int, frame.next_off as int),
                                frame.next_off as int,
                            ))
                },
                Err(e) => spec_decode_lp_frame(buf@, off as int) == Err(e),
            },
    )
)]
pub fn decode_lp_frame(
    buf: &[u8],
    off: usize,
) -> Result<DecodedLpFrame, CanonicalEncodeError> {
    if off > buf.len() {
        return Err(CanonicalEncodeError::OffsetOutOfBounds);
    }
    let avail = buf.len().saturating_sub(off);
    if avail < LP_LEN_HEADER_BYTES {
        return Err(CanonicalEncodeError::TruncatedLengthHeader);
    }
    let payload_len_u32 = match read_u32_le(buf, off) {
        Some(v) => v,
        None => return Err(CanonicalEncodeError::TruncatedLengthHeader),
    };
    let payload_len = payload_len_u32 as usize;
    let rem = avail.saturating_sub(LP_LEN_HEADER_BYTES);
    if payload_len > rem {
        return Err(CanonicalEncodeError::TruncatedPayload);
    }
    let payload_start = off.saturating_add(LP_LEN_HEADER_BYTES);
    let next_off = payload_start.saturating_add(payload_len);
    Ok(DecodedLpFrame {
        payload_start,
        payload_len,
        next_off,
    })
}

/// Encodes an injective domain/field-separated pair `LP(a) || LP(b)` into
/// `out[off..]`, returning `Ok(off + 8 + a.len() + b.len())` on success or
/// failing closed without mutating `out` on error.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out).len() == old(out).len(),
            res.is_ok() <==> (
                a.len() <= u32::MAX as usize
                    && b.len() <= u32::MAX as usize
                    && off <= old(out).len()
                    && (off as int) + (LP_LEN_HEADER_BYTES as int) + a.len()
                        + (LP_LEN_HEADER_BYTES as int) + b.len() <= old(out).len()
            ),
            match res {
                Ok(end) => {
                    end as int
                        == (off as int) + (LP_LEN_HEADER_BYTES as int) + a.len()
                            + (LP_LEN_HEADER_BYTES as int) + b.len()
                        && end <= final(out).len()
                        && final(out)@.subrange(off as int, end as int)
                            == spec_encode_lp_pair(a@, b@)
                        && (forall|k: int|
                            0 <= k < final(out).len() && (k < off as int || k >= end as int)
                                ==> #[trigger] final(out)@[k] == old(out)@[k])
                },
                Err(_) => final(out)@ == old(out)@,
            },
    )
)]
pub fn encode_lp_pair(
    a: &[u8],
    b: &[u8],
    out: &mut [u8],
    off: usize,
) -> Result<usize, CanonicalEncodeError> {
    if a.len() > u32::MAX as usize || b.len() > u32::MAX as usize {
        return Err(CanonicalEncodeError::PayloadTooLarge);
    }
    if off > out.len() {
        return Err(CanonicalEncodeError::OffsetOutOfBounds);
    }
    let avail = out.len().saturating_sub(off);
    if avail < LP_LEN_HEADER_BYTES {
        return Err(CanonicalEncodeError::BufferTooSmall);
    }
    let rem_after_a_hdr = avail.saturating_sub(LP_LEN_HEADER_BYTES);
    if rem_after_a_hdr < a.len() {
        return Err(CanonicalEncodeError::BufferTooSmall);
    }
    let rem_after_a = rem_after_a_hdr.saturating_sub(a.len());
    if rem_after_a < LP_LEN_HEADER_BYTES {
        return Err(CanonicalEncodeError::BufferTooSmall);
    }
    if rem_after_a.saturating_sub(LP_LEN_HEADER_BYTES) < b.len() {
        return Err(CanonicalEncodeError::BufferTooSmall);
    }

    let mid = encode_lp_frame(a, out, off)?;
    let end = encode_lp_frame(b, out, mid)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(out@.subrange(off as int, mid as int) =~= spec_encode_lp_frame(a@));
        assert(out@.subrange(mid as int, end as int) =~= spec_encode_lp_frame(b@));
        assert(
            out@.subrange(off as int, end as int)
                =~= out@.subrange(off as int, mid as int) + out@.subrange(mid as int, end as int)
        );
        assert(out@.subrange(off as int, end as int) =~= spec_encode_lp_pair(a@, b@));
    }
    Ok(end)
}
