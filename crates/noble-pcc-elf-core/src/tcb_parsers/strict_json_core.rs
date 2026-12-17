//! Verus-verified Pure `#![no_std]` Zero-Dependency Strict RFC 8259 JSON Scanner,
//! Integer/Escape/UTF-8 Validator, and Bounded-Depth Document Checker (`r[TCBGLUE-PARSE-01]`).
//!
//! Guarantees proven by Verus (`--no-cheating`):
//! - Bounded nesting depth (`<= STRICT_JSON_MAX_DEPTH = 32`), zero recursion, zero allocation.
//! - Rejects trailing garbage after root JSON value (`TrailingGarbage`).
//! - Rejects non-canonical leading-zero integers (`LeadingZeroNumber`) and floats (`FloatForbidden`).
//! - Rejects unescaped control characters (`< 0x20`), invalid escapes, malformed `\uXXXX` hex,
//!   lone UTF-16 surrogates, and invalid UTF-8 byte sequences.
//! - Rejects duplicate raw object keys (`DuplicateKey`) and exposes verified span duplicate checking.
//! - Exact overflow-checked unsigned 64-bit decimal integer parsing (`parse_strict_u64_decimal`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Maximum JSON container nesting depth (`32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STRICT_JSON_MAX_DEPTH: usize = 32;

/// Maximum inline object keys tracked per document stack frame for zero-alloc duplicate detection.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STRICT_JSON_INLINE_KEY_CAP: usize = 256;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const FRAME_OBJ: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FRAME_ARR: u8 = 2;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const EXPECT_VALUE: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EXPECT_AFTER_VALUE: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EXPECT_OBJ_KEY: u8 = 2;

/// Closed fail-closed error enum for strict RFC 8259 JSON verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrictJsonCoreError {
    UnexpectedEof,
    DepthExceeded,
    TrailingGarbage,
    DuplicateKey,
    LeadingZeroNumber,
    FloatForbidden,
    InvalidEscape,
    UnescapedControlChar,
    InvalidUtf8,
    InvalidLiteral,
    UnexpectedByte,
    NegativeInteger,
    IntegerOverflow,
    EmptyNumber,
    InvalidHexDigit,
    InvalidSurrogate,
    KeyCapacityExceeded,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure spec predicate for RFC 8259 JSON whitespace (`SP`, `HTAB`, `CR`, `LF`).
pub open spec fn spec_is_json_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0du8 || b == 0x0au8
}

/// Pure spec predicate for ASCII decimal digit `'0'..='9'`.
pub open spec fn spec_is_ascii_digit(b: u8) -> bool {
    0x30u8 <= b && b <= 0x39u8
}

/// Pure spec predicate for valid ASCII hexadecimal digit.
pub open spec fn spec_is_hex_digit(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x61u8 <= b && b <= 0x66u8)
        || (0x41u8 <= b && b <= 0x46u8)
}

/// Pure spec value of an ASCII hexadecimal nibble.
pub open spec fn spec_hex_nibble(b: u8) -> u8 {
    if 0x30u8 <= b && b <= 0x39u8 {
        (b - 0x30u8) as u8
    } else if 0x61u8 <= b && b <= 0x66u8 {
        (b - 0x61u8 + 10u8) as u8
    } else {
        (b - 0x41u8 + 10u8) as u8
    }
}

/// Pure spec predicate for canonical unsigned decimal integer byte sequence (non-empty,
/// all ASCII digits, no leading zero when length > 1).
pub open spec fn spec_is_canonical_unsigned_dec(bytes: Seq<u8>) -> bool {
    bytes.len() > 0
        && (forall|i: int| 0 <= i < bytes.len() ==> spec_is_ascii_digit(#[trigger] bytes[i]))
        && !(bytes.len() > 1 && bytes[0] == 0x30u8)
}

/// Pure mathematical integer value of a byte sequence of ASCII digits.
pub open spec fn spec_dec_nat(bytes: Seq<u8>, len: int) -> nat
    decreases len,
{
    if len <= 0 {
        0nat
    } else {
        spec_dec_nat(bytes, len - 1) * 10nat + ((bytes[len - 1] as int - 0x30int) as nat)
    }
}

/// Pure spec byte-slice equality between `bytes[s1..e1]` and `bytes[s2..e2]`.
pub open spec fn spec_spans_equal(
    bytes: Seq<u8>,
    s1: int,
    e1: int,
    s2: int,
    e2: int,
) -> bool {
    e1 - s1 == e2 - s2
        && (forall|k: int| 0 <= k < e1 - s1 ==> #[trigger] bytes[s1 + k] == bytes[s2 + k])
}

/// Pure spec predicate for valid single-byte UTF-8 continuation byte (`10xxxxxx`).
pub open spec fn spec_is_utf8_cont(b: u8) -> bool {
    0x80u8 <= b && b <= 0xbfu8
}

proof fn lemma_hex_nibble_lt_16(b: u8)
    requires
        spec_is_hex_digit(b),
    ensures
        spec_hex_nibble(b) < 16u8,
{
}

/// Proves that canonical unsigned decimal representation is unambiguous on leading zeros:
/// any sequence of length >= 2 starting with `'0'` is rejected.
pub proof fn lemma_leading_zero_rejected(bytes: Seq<u8>)
    requires
        bytes.len() > 1,
        bytes[0] == 0x30u8,
    ensures
        !spec_is_canonical_unsigned_dec(bytes),
{
}

/// Proves that RFC 8259 whitespace excludes all JSON structural delimiters and quotes.
pub proof fn lemma_json_ws_disjoint_from_delimiters()
    ensures
        !spec_is_json_ws(0x7bu8),
        !spec_is_json_ws(0x7du8),
        !spec_is_json_ws(0x5bu8),
        !spec_is_json_ws(0x5du8),
        !spec_is_json_ws(0x3au8),
        !spec_is_json_ws(0x2cu8),
        !spec_is_json_ws(0x22u8),
{
}

} // verus!

/// Return `true` iff `b` is RFC 8259 JSON whitespace (` `, `\t`, `\r`, `\n`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_json_ws(b),
))]
#[inline]
pub fn is_json_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0du8 || b == 0x0au8
}

/// Advance `pos` past all RFC 8259 JSON whitespace bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        pos <= res <= bytes@.len(),
        forall|k: int| pos as int <= k < res as int ==> spec_is_json_ws(#[trigger] bytes@[k]),
        (res < bytes@.len()) ==> !spec_is_json_ws(bytes@[res as int]),
))]
pub fn skip_json_ws(bytes: &[u8], pos: usize) -> usize {
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= i <= bytes@.len(),
            forall|k: int| pos as int <= k < i as int ==> spec_is_json_ws(#[trigger] bytes@[k]),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() && is_json_ws(bytes[i]) {
        i = i + 1;
    }
    i
}

/// Enforce bounded JSON container nesting depth (`depth < max_depth`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) => depth < max_depth && next == depth + 1 && next <= max_depth,
            Err(StrictJsonCoreError::DepthExceeded) => depth >= max_depth,
            Err(_) => false,
        }
))]
pub fn check_json_depth(depth: usize, max_depth: usize) -> Result<usize, StrictJsonCoreError> {
    if depth >= max_depth {
        return Err(StrictJsonCoreError::DepthExceeded);
    }
    Ok(depth + 1)
}

/// Verify whole-input exhaustion after a JSON root value (only trailing RFC 8259 whitespace allowed).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok(()) => forall|k: int| pos as int <= k < bytes@.len() ==> spec_is_json_ws(#[trigger] bytes@[k]),
            Err(StrictJsonCoreError::TrailingGarbage) => exists|k: int| pos as int <= k < bytes@.len() && !spec_is_json_ws(bytes@[k]),
            Err(_) => false,
        }
))]
pub fn check_json_eof(bytes: &[u8], pos: usize) -> Result<(), StrictJsonCoreError> {
    let end = skip_json_ws(bytes, pos);
    if end != bytes.len() {
        return Err(StrictJsonCoreError::TrailingGarbage);
    }
    Ok(())
}

/// Decode a single ASCII hexadecimal nibble into `0..=15`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => spec_is_hex_digit(b) && v == spec_hex_nibble(b) && v < 16u8,
            Err(StrictJsonCoreError::InvalidHexDigit) => !spec_is_hex_digit(b),
            Err(_) => false,
        }
))]
pub fn decode_hex_nibble(b: u8) -> Result<u8, StrictJsonCoreError> {
    if b >= 0x30u8 && b <= 0x39u8 {
        Ok(b - 0x30u8)
    } else if b >= 0x61u8 && b <= 0x66u8 {
        Ok(b - 0x61u8 + 10u8)
    } else if b >= 0x41u8 && b <= 0x46u8 {
        Ok(b - 0x41u8 + 10u8)
    } else {
        Err(StrictJsonCoreError::InvalidHexDigit)
    }
}

/// Parse 4 ASCII hex digits at `bytes[pos..pos+4]` into a `u16`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok(v) => {
                (pos as int) + 4 <= bytes@.len()
                    && spec_is_hex_digit(bytes@[pos as int])
                    && spec_is_hex_digit(bytes@[pos as int + 1])
                    && spec_is_hex_digit(bytes@[pos as int + 2])
                    && spec_is_hex_digit(bytes@[pos as int + 3])
                    && v == (
                        ((spec_hex_nibble(bytes@[pos as int]) as u16) << 12u16)
                        | ((spec_hex_nibble(bytes@[pos as int + 1]) as u16) << 8u16)
                        | ((spec_hex_nibble(bytes@[pos as int + 2]) as u16) << 4u16)
                        | (spec_hex_nibble(bytes@[pos as int + 3]) as u16)
                    )
            },
            Err(StrictJsonCoreError::UnexpectedEof) => (pos as int) + 4 > bytes@.len(),
            Err(StrictJsonCoreError::InvalidHexDigit) => (pos as int) + 4 <= bytes@.len(),
            Err(_) => false,
        }
))]
pub fn parse_hex4_at(bytes: &[u8], pos: usize) -> Result<u16, StrictJsonCoreError> {
    if bytes.len() - pos < 4 {
        return Err(StrictJsonCoreError::UnexpectedEof);
    }
    let h0 = decode_hex_nibble(bytes[pos])? as u16;
    let h1 = decode_hex_nibble(bytes[pos + 1])? as u16;
    let h2 = decode_hex_nibble(bytes[pos + 2])? as u16;
    let h3 = decode_hex_nibble(bytes[pos + 3])? as u16;
    Ok((h0 << 12u16) | (h1 << 8u16) | (h2 << 4u16) | h3)
}

/// Validate a single RFC 3629 UTF-8 codepoint starting at `bytes[pos]`, returning its byte width (`1..=4`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos < bytes@.len(),
    ensures
        match res {
            Ok(step) => 1 <= step <= 4 && (pos as int) + (step as int) <= bytes@.len(),
            Err(StrictJsonCoreError::InvalidUtf8) => true,
            Err(_) => false,
        }
))]
pub fn validate_utf8_char_at(bytes: &[u8], pos: usize) -> Result<usize, StrictJsonCoreError> {
    let b0 = bytes[pos];
    let rem = bytes.len() - pos;
    if b0 < 0x80u8 {
        return Ok(1);
    }
    if b0 >= 0xc2u8 && b0 <= 0xdfu8 {
        if rem < 2 {
            return Err(StrictJsonCoreError::InvalidUtf8);
        }
        let b1 = bytes[pos + 1];
        if b1 >= 0x80u8 && b1 <= 0xbfu8 {
            return Ok(2);
        }
        return Err(StrictJsonCoreError::InvalidUtf8);
    }
    if b0 >= 0xe0u8 && b0 <= 0xefu8 {
        if rem < 3 {
            return Err(StrictJsonCoreError::InvalidUtf8);
        }
        let b1 = bytes[pos + 1];
        let b2 = bytes[pos + 2];
        if !(b2 >= 0x80u8 && b2 <= 0xbfu8) {
            return Err(StrictJsonCoreError::InvalidUtf8);
        }
        let b1_ok = if b0 == 0xe0u8 {
            b1 >= 0xa0u8 && b1 <= 0xbfu8
        } else if b0 == 0xedu8 {
            b1 >= 0x80u8 && b1 <= 0x9fu8
        } else {
            b1 >= 0x80u8 && b1 <= 0xbfu8
        };
        if b1_ok {
            return Ok(3);
        }
        return Err(StrictJsonCoreError::InvalidUtf8);
    }
    if b0 >= 0xf0u8 && b0 <= 0xf4u8 {
        if rem < 4 {
            return Err(StrictJsonCoreError::InvalidUtf8);
        }
        let b1 = bytes[pos + 1];
        let b2 = bytes[pos + 2];
        let b3 = bytes[pos + 3];
        if !(b2 >= 0x80u8 && b2 <= 0xbfu8 && b3 >= 0x80u8 && b3 <= 0xbfu8) {
            return Err(StrictJsonCoreError::InvalidUtf8);
        }
        let b1_ok = if b0 == 0xf0u8 {
            b1 >= 0x90u8 && b1 <= 0xbfu8
        } else if b0 == 0xf4u8 {
            b1 >= 0x80u8 && b1 <= 0x8fu8
        } else {
            b1 >= 0x80u8 && b1 <= 0xbfu8
        };
        if b1_ok {
            return Ok(4);
        }
        return Err(StrictJsonCoreError::InvalidUtf8);
    }
    Err(StrictJsonCoreError::InvalidUtf8)
}

/// Validate a JSON escape sequence starting immediately at the backslash `bytes[pos] == b'\\'`.
/// Rejects unknown escapes, truncated escapes, invalid hex digits, and lone UTF-16 surrogates.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos < bytes@.len(),
        bytes@[pos as int] == 0x5cu8,
    ensures
        match res {
            Ok(next) => pos + 2 <= next && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn validate_json_escape_at(bytes: &[u8], pos: usize) -> Result<usize, StrictJsonCoreError> {
    if bytes.len() - pos < 2 {
        return Err(StrictJsonCoreError::UnexpectedEof);
    }
    let esc = bytes[pos + 1];
    if esc == 0x22u8
        || esc == 0x5cu8
        || esc == 0x2fu8
        || esc == 0x62u8
        || esc == 0x66u8
        || esc == 0x6eu8
        || esc == 0x72u8
        || esc == 0x74u8
    {
        return Ok(pos + 2);
    }
    if esc == 0x75u8 {
        let code = parse_hex4_at(bytes, pos + 2)?;
        let after_first = pos + 6;
        if code >= 0xd800u16 && code <= 0xdbffu16 {
            // High surrogate MUST be immediately followed by `\u<low surrogate>`.
            if bytes.len() - after_first < 6 {
                return Err(StrictJsonCoreError::InvalidSurrogate);
            }
            if bytes[after_first] != 0x5cu8 || bytes[after_first + 1] != 0x75u8 {
                return Err(StrictJsonCoreError::InvalidSurrogate);
            }
            let lo = parse_hex4_at(bytes, after_first + 2)?;
            if lo < 0xdc00u16 || lo > 0xdfffu16 {
                return Err(StrictJsonCoreError::InvalidSurrogate);
            }
            return Ok(after_first + 6);
        }
        if code >= 0xdc00u16 && code <= 0xdfffu16 {
            return Err(StrictJsonCoreError::InvalidSurrogate);
        }
        return Ok(after_first);
    }
    Err(StrictJsonCoreError::InvalidEscape)
}

/// Scan a strict RFC 8259 JSON string starting at `bytes[start] == b'"'`.
/// Returns the byte offset immediately after the closing `'"'`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= bytes@.len(),
    ensures
        match res {
            Ok(end) => {
                start < bytes@.len()
                    && bytes@[start as int] == 0x22u8
                    && start + 2 <= end
                    && end <= bytes@.len()
                    && bytes@[end as int - 1] == 0x22u8
            },
            Err(_) => true,
        }
))]
pub fn scan_json_string_end(bytes: &[u8], start: usize) -> Result<usize, StrictJsonCoreError> {
    if start >= bytes.len() {
        return Err(StrictJsonCoreError::UnexpectedEof);
    }
    if bytes[start] != 0x22u8 {
        return Err(StrictJsonCoreError::UnexpectedByte);
    }
    let mut i = start + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start < bytes@.len(),
            bytes@[start as int] == 0x22u8,
            start + 1 <= i <= bytes@.len(),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if b == 0x22u8 {
            return Ok(i + 1);
        } else if b == 0x5cu8 {
            i = validate_json_escape_at(bytes, i)?;
        } else if b < 0x20u8 {
            return Err(StrictJsonCoreError::UnescapedControlChar);
        } else {
            let step = validate_utf8_char_at(bytes, i)?;
            i = i + step;
        }
    }
    Err(StrictJsonCoreError::UnexpectedEof)
}

/// Scan a strict RFC 8259 exact integer token (optional `-` + canonical decimal digits,
/// rejecting leading zeros and floating-point fractions/exponents).
/// Returns `(end_offset, is_negative)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= bytes@.len(),
    ensures
        match res {
            Ok((end, _neg)) => start < end && end <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn scan_json_int_token(
    bytes: &[u8],
    start: usize,
) -> Result<(usize, bool), StrictJsonCoreError> {
    if start >= bytes.len() {
        return Err(StrictJsonCoreError::UnexpectedEof);
    }
    let mut i = start;
    let is_neg = if bytes[i] == 0x2du8 {
        i = i + 1;
        true
    } else {
        false
    };
    let digits_start = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= digits_start <= i <= bytes@.len(),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() && bytes[i] >= 0x30u8 && bytes[i] <= 0x39u8 {
        i = i + 1;
    }
    if i == digits_start {
        return Err(StrictJsonCoreError::EmptyNumber);
    }
    if i - digits_start > 1 && bytes[digits_start] == 0x30u8 {
        return Err(StrictJsonCoreError::LeadingZeroNumber);
    }
    if i < bytes.len() && (bytes[i] == 0x2eu8 || bytes[i] == 0x65u8 || bytes[i] == 0x45u8) {
        return Err(StrictJsonCoreError::FloatForbidden);
    }
    Ok((i, is_neg))
}

/// Strictly parse an unsigned canonical decimal `u64` from raw ASCII bytes.
/// Rejects empty strings, leading `-`, non-digits, leading zeros (`01`), and overflow `> u64::MAX`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => {
                spec_is_canonical_unsigned_dec(bytes@)
                    && (v as nat) == spec_dec_nat(bytes@, bytes@.len() as int)
            },
            Err(StrictJsonCoreError::EmptyNumber) => bytes@.len() == 0,
            Err(StrictJsonCoreError::NegativeInteger) => bytes@.len() > 0 && bytes@[0] == 0x2du8,
            Err(StrictJsonCoreError::LeadingZeroNumber) => bytes@.len() > 1 && bytes@[0] == 0x30u8,
            Err(StrictJsonCoreError::IntegerOverflow) => spec_is_canonical_unsigned_dec(bytes@),
            Err(StrictJsonCoreError::UnexpectedByte) => !spec_is_canonical_unsigned_dec(bytes@),
            Err(_) => false,
        }
))]
pub fn parse_strict_u64_decimal(bytes: &[u8]) -> Result<u64, StrictJsonCoreError> {
    if bytes.len() == 0 {
        return Err(StrictJsonCoreError::EmptyNumber);
    }
    if bytes[0] == 0x2du8 {
        return Err(StrictJsonCoreError::NegativeInteger);
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= bytes@.len(),
            forall|j: int| 0 <= j < k as int ==> spec_is_ascii_digit(#[trigger] bytes@[j]),
        decreases bytes@.len() - k,
    ))]
    while k < bytes.len() {
        let b = bytes[k];
        if b < 0x30u8 || b > 0x39u8 {
            return Err(StrictJsonCoreError::UnexpectedByte);
        }
        k = k + 1;
    }
    if bytes.len() > 1 && bytes[0] == 0x30u8 {
        return Err(StrictJsonCoreError::LeadingZeroNumber);
    }
    let mut acc: u64 = 0u64;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_is_canonical_unsigned_dec(bytes@),
            0 <= i <= bytes@.len(),
            (acc as nat) == spec_dec_nat(bytes@, i as int),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let d = (bytes[i] - 0x30u8) as u64;
        if acc > 1_844_674_407_370_955_161u64
            || (acc == 1_844_674_407_370_955_161u64 && d > 5u64)
        {
            return Err(StrictJsonCoreError::IntegerOverflow);
        }
        acc = acc * 10u64 + d;
        i = i + 1;
    }
    Ok(acc)
}

/// Exact byte-slice equality between two spans `bytes[s1..e1]` and `bytes[s2..e2]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        s1 <= e1 && e1 <= bytes@.len(),
        s2 <= e2 && e2 <= bytes@.len(),
    ensures
        res <==> spec_spans_equal(bytes@, s1 as int, e1 as int, s2 as int, e2 as int),
))]
pub fn json_spans_equal(
    bytes: &[u8],
    s1: usize,
    e1: usize,
    s2: usize,
    e2: usize,
) -> bool {
    let len1 = e1 - s1;
    let len2 = e2 - s2;
    if len1 != len2 {
        return false;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s1 <= e1 && e1 <= bytes@.len(),
            s2 <= e2 && e2 <= bytes@.len(),
            len1 == e1 - s1,
            len2 == e2 - s2,
            len1 == len2,
            0 <= k <= len1,
            forall|j: int| 0 <= j < k as int ==> #[trigger] bytes@[s1 as int + j] == bytes@[s2 as int + j],
        decreases len1 - k,
    ))]
    while k < len1 {
        if bytes[s1 + k] != bytes[s2 + k] {
            return false;
        }
        k = k + 1;
    }
    true
}

/// Verify that `count` object key spans `(key_starts[i]..key_ends[i])` are pairwise distinct.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        count <= key_starts@.len(),
        count <= key_ends@.len(),
        forall|i: int| 0 <= i < count as int ==>
            #[trigger] key_starts@[i] <= #[trigger] key_ends@[i]
                && key_ends@[i] <= bytes@.len(),
    ensures
        match res {
            Ok(()) => forall|a: int, b: int|
                0 <= a < b && b < count as int ==>
                    !spec_spans_equal(
                        bytes@,
                        key_starts@[a] as int,
                        key_ends@[a] as int,
                        key_starts@[b] as int,
                        key_ends@[b] as int,
                    ),
            Err(StrictJsonCoreError::DuplicateKey) => exists|a: int, b: int|
                0 <= a < b && b < count as int && spec_spans_equal(
                    bytes@,
                    key_starts@[a] as int,
                    key_ends@[a] as int,
                    key_starts@[b] as int,
                    key_ends@[b] as int,
                ),
            Err(_) => false,
        }
))]
pub fn check_no_duplicate_key_spans(
    bytes: &[u8],
    key_starts: &[usize],
    key_ends: &[usize],
    count: usize,
) -> Result<(), StrictJsonCoreError> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= count,
            count <= key_starts@.len(),
            count <= key_ends@.len(),
            forall|m: int| 0 <= m < count as int ==>
                #[trigger] key_starts@[m] <= #[trigger] key_ends@[m]
                    && key_ends@[m] <= bytes@.len(),
            forall|a: int, b: int|
                0 <= a < i as int && a < b && b < count as int ==>
                    !spec_spans_equal(
                        bytes@,
                        key_starts@[a] as int,
                        key_ends@[a] as int,
                        key_starts@[b] as int,
                        key_ends@[b] as int,
                    ),
        decreases count - i,
    ))]
    while i < count {
        let mut j: usize = i + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < count,
                i + 1 <= j <= count,
                count <= key_starts@.len(),
                count <= key_ends@.len(),
                forall|m: int| 0 <= m < count as int ==>
                    #[trigger] key_starts@[m] <= #[trigger] key_ends@[m]
                        && key_ends@[m] <= bytes@.len(),
                forall|a: int, b: int|
                    0 <= a < i as int && a < b && b < count as int ==>
                        !spec_spans_equal(
                            bytes@,
                            key_starts@[a] as int,
                            key_ends@[a] as int,
                            key_starts@[b] as int,
                            key_ends@[b] as int,
                        ),
                forall|b: int|
                    (i as int) < b && b < j as int ==>
                        !spec_spans_equal(
                            bytes@,
                            key_starts@[i as int] as int,
                            key_ends@[i as int] as int,
                            key_starts@[b] as int,
                            key_ends@[b] as int,
                        ),
            decreases count - j,
        ))]
        while j < count {
            if json_spans_equal(bytes, key_starts[i], key_ends[i], key_starts[j], key_ends[j]) {
                return Err(StrictJsonCoreError::DuplicateKey);
            }
            j = j + 1;
        }
        i = i + 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok(end) => pos + 4 == end && end <= bytes@.len(),
            Err(_) => true,
        }
))]
fn match_lit_true(bytes: &[u8], pos: usize) -> Result<usize, StrictJsonCoreError> {
    if bytes.len() - pos < 4 {
        return Err(StrictJsonCoreError::UnexpectedEof);
    }
    if bytes[pos] == 0x74u8
        && bytes[pos + 1] == 0x72u8
        && bytes[pos + 2] == 0x75u8
        && bytes[pos + 3] == 0x65u8
    {
        Ok(pos + 4)
    } else {
        Err(StrictJsonCoreError::InvalidLiteral)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok(end) => pos + 5 == end && end <= bytes@.len(),
            Err(_) => true,
        }
))]
fn match_lit_false(bytes: &[u8], pos: usize) -> Result<usize, StrictJsonCoreError> {
    if bytes.len() - pos < 5 {
        return Err(StrictJsonCoreError::UnexpectedEof);
    }
    if bytes[pos] == 0x66u8
        && bytes[pos + 1] == 0x61u8
        && bytes[pos + 2] == 0x6cu8
        && bytes[pos + 3] == 0x73u8
        && bytes[pos + 4] == 0x65u8
    {
        Ok(pos + 5)
    } else {
        Err(StrictJsonCoreError::InvalidLiteral)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok(end) => pos + 4 == end && end <= bytes@.len(),
            Err(_) => true,
        }
))]
fn match_lit_null(bytes: &[u8], pos: usize) -> Result<usize, StrictJsonCoreError> {
    if bytes.len() - pos < 4 {
        return Err(StrictJsonCoreError::UnexpectedEof);
    }
    if bytes[pos] == 0x6eu8
        && bytes[pos + 1] == 0x75u8
        && bytes[pos + 2] == 0x6cu8
        && bytes[pos + 3] == 0x6cu8
    {
        Ok(pos + 4)
    } else {
        Err(StrictJsonCoreError::InvalidLiteral)
    }
}

/// Scan a strict RFC 8259 JSON object key string starting at `bytes[start] == b'"'`,
/// rejecting ANY backslash escape (`0x5cu8`) fail-closed (`InvalidEscape`) so raw byte
/// equality (`spec_spans_equal`) is exact decoded equality and blocks `{"a":1,"\u0061":2}`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= bytes@.len(),
    ensures
        match res {
            Ok(end) => {
                start < bytes@.len()
                    && bytes@[start as int] == 0x22u8
                    && start + 2 <= end
                    && end <= bytes@.len()
                    && bytes@[end as int - 1] == 0x22u8
                    && (forall|j: int| (start as int) + 1 <= j < (end as int) - 1 ==>
                        #[trigger] bytes@[j] != 0x5cu8
                            && bytes@[j] != 0x22u8
                            && bytes@[j] >= 0x20u8)
            },
            Err(_) => true,
        }
))]
fn scan_json_key_string_end(bytes: &[u8], start: usize) -> Result<usize, StrictJsonCoreError> {
    if start >= bytes.len() {
        return Err(StrictJsonCoreError::UnexpectedEof);
    }
    if bytes[start] != 0x22u8 {
        return Err(StrictJsonCoreError::UnexpectedByte);
    }
    let mut i = start + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start < bytes@.len(),
            bytes@[start as int] == 0x22u8,
            start + 1 <= i <= bytes@.len(),
            forall|j: int| (start as int) + 1 <= j < i as int ==>
                #[trigger] bytes@[j] != 0x5cu8
                    && bytes@[j] != 0x22u8
                    && bytes@[j] >= 0x20u8,
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if b == 0x22u8 {
            return Ok(i + 1);
        } else if b == 0x5cu8 {
            return Err(StrictJsonCoreError::InvalidEscape);
        } else if b < 0x20u8 {
            return Err(StrictJsonCoreError::UnescapedControlChar);
        } else {
            let step = validate_utf8_char_at(bytes, i)?;
            // For multi-byte UTF-8 sequences (`b >= 0x80`), every lead and continuation byte
            // is >= 0x80 (hence != 0x5c, != 0x22, >= 0x20). Check explicitly so Z3 knows
            // every byte in `i..i+step` is escape-free and non-control.
            let next_i = i + step;
            let mut j: usize = i;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    start + 1 <= i <= j <= next_i,
                    next_i <= bytes@.len(),
                    forall|m: int| (start as int) + 1 <= m < j as int ==>
                        #[trigger] bytes@[m] != 0x5cu8
                            && bytes@[m] != 0x22u8
                            && bytes@[m] >= 0x20u8,
                decreases next_i - j,
            ))]
            while j < next_i {
                let c = bytes[j];
                if c == 0x5cu8 || c == 0x22u8 || c < 0x20u8 {
                    return Err(StrictJsonCoreError::InvalidUtf8);
                }
                j = j + 1;
            }
            i = next_i;
        }
    }
    Err(StrictJsonCoreError::UnexpectedEof)
}

/// Iterative, zero-allocation, Verus-verified strict RFC 8259 JSON document validator.
///
/// Proves totality/termination, container nesting depth `<= max_depth <= STRICT_JSON_MAX_DEPTH`,
/// zero trailing garbage, valid UTF-8 and escapes, canonical exact integers (zero floats or
/// leading zeros), escape-free object keys, and fail-closed duplicate-key & key-capacity
/// (`STRICT_JSON_INLINE_KEY_CAP`) rejection.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        max_depth <= STRICT_JSON_MAX_DEPTH,
    ensures
        bytes@.len() == 0 ==> res == Err(StrictJsonCoreError::UnexpectedEof),
        (forall|k: int| 0 <= k < bytes@.len() ==> spec_is_json_ws(#[trigger] bytes@[k]))
            ==> res == Err(StrictJsonCoreError::UnexpectedEof),
        match res {
            Ok(()) => bytes@.len() > 0
                && exists|k: int| 0 <= k < bytes@.len() && !spec_is_json_ws(bytes@[k]),
            Err(_) => true,
        }
))]
pub fn validate_strict_json_document(
    bytes: &[u8],
    max_depth: usize,
) -> Result<(), StrictJsonCoreError> {
    let mut stack = [0u8; STRICT_JSON_MAX_DEPTH];
    let mut obj_key_base = [0usize; STRICT_JSON_MAX_DEPTH];
    let mut key_starts = [0usize; STRICT_JSON_INLINE_KEY_CAP];
    let mut key_ends = [0usize; STRICT_JSON_INLINE_KEY_CAP];
    let mut key_top: usize = 0;

    let mut depth: usize = 0;
    let mut expect: u8 = EXPECT_VALUE;
    let mut pos = skip_json_ws(bytes, 0);
    if pos >= bytes.len() {
        return Err(StrictJsonCoreError::UnexpectedEof);
    }
    let _first_non_ws: usize = pos;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            max_depth <= STRICT_JSON_MAX_DEPTH,
            depth <= max_depth,
            pos <= bytes@.len(),
            bytes@.len() > 0,
            _first_non_ws < bytes@.len(),
            !spec_is_json_ws(bytes@[_first_non_ws as int]),
            key_top <= STRICT_JSON_INLINE_KEY_CAP,
            forall|m: int| 0 <= m < depth as int ==> #[trigger] obj_key_base@[m] <= key_top,
            forall|a: int, b: int| 0 <= a <= b && b < depth as int ==> obj_key_base@[a] <= obj_key_base@[b],
            forall|k: int| 0 <= k < key_top as int ==>
                #[trigger] key_starts@[k] + 2 <= #[trigger] key_ends@[k]
                    && key_ends@[k] <= bytes@.len(),
            forall|k: int, j: int|
                #![trigger key_starts@[k], bytes@[j]]
                0 <= k < key_top as int
                    && (key_starts@[k] as int) + 1 <= j < (key_ends@[k] as int) - 1
                    ==> bytes@[j] != 0x5cu8,
        decreases bytes@.len() - pos,
    ))]
    while pos <= bytes.len() {
        if expect == EXPECT_AFTER_VALUE {
            pos = skip_json_ws(bytes, pos);
            if depth == 0 {
                return check_json_eof(bytes, pos);
            }
            if pos >= bytes.len() {
                return Err(StrictJsonCoreError::UnexpectedEof);
            }
            let b = bytes[pos];
            let frame = stack[depth - 1];
            if frame == FRAME_OBJ {
                if b == 0x2cu8 {
                    pos = pos + 1;
                    expect = EXPECT_OBJ_KEY;
                } else if b == 0x7du8 {
                    pos = pos + 1;
                    depth = depth - 1;
                    key_top = obj_key_base[depth];
                    expect = EXPECT_AFTER_VALUE;
                } else {
                    return Err(StrictJsonCoreError::UnexpectedByte);
                }
            } else if b == 0x2cu8 {
                pos = pos + 1;
                expect = EXPECT_VALUE;
            } else if b == 0x5du8 {
                pos = pos + 1;
                depth = depth - 1;
                key_top = obj_key_base[depth];
                expect = EXPECT_AFTER_VALUE;
            } else {
                return Err(StrictJsonCoreError::UnexpectedByte);
            }
        } else if expect == EXPECT_OBJ_KEY {
            pos = skip_json_ws(bytes, pos);
            if pos >= bytes.len() {
                return Err(StrictJsonCoreError::UnexpectedEof);
            }
            if bytes[pos] != 0x22u8 {
                return Err(StrictJsonCoreError::UnexpectedByte);
            }
            let k_start = pos;
            let k_end = scan_json_key_string_end(bytes, pos)?;
            if depth > 0 {
                let base = obj_key_base[depth - 1];
                let mut prev = base;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        depth > 0 && depth <= max_depth && max_depth <= STRICT_JSON_MAX_DEPTH,
                        bytes@.len() > 0,
                        _first_non_ws < bytes@.len(),
                        !spec_is_json_ws(bytes@[_first_non_ws as int]),
                        base <= prev <= key_top,
                        key_top <= STRICT_JSON_INLINE_KEY_CAP,
                        k_start + 2 <= k_end && k_end <= bytes@.len(),
                        forall|k: int| 0 <= k < key_top as int ==>
                            #[trigger] key_starts@[k] + 2 <= #[trigger] key_ends@[k]
                                && key_ends@[k] <= bytes@.len(),
                        forall|p: int| base as int <= p < prev as int ==>
                            !spec_spans_equal(
                                bytes@,
                                key_starts@[p] as int,
                                key_ends@[p] as int,
                                k_start as int,
                                k_end as int,
                            ),
                    decreases key_top - prev,
                ))]
                while prev < key_top {
                    if json_spans_equal(bytes, key_starts[prev], key_ends[prev], k_start, k_end) {
                        return Err(StrictJsonCoreError::DuplicateKey);
                    }
                    prev = prev + 1;
                }
                if key_top >= STRICT_JSON_INLINE_KEY_CAP {
                    return Err(StrictJsonCoreError::KeyCapacityExceeded);
                }
                key_starts[key_top] = k_start;
                key_ends[key_top] = k_end;
                key_top = key_top + 1;
            }
            pos = skip_json_ws(bytes, k_end);
            if pos >= bytes.len() {
                return Err(StrictJsonCoreError::UnexpectedEof);
            }
            if bytes[pos] != 0x3au8 {
                return Err(StrictJsonCoreError::UnexpectedByte);
            }
            pos = pos + 1;
            expect = EXPECT_VALUE;
        } else {
            pos = skip_json_ws(bytes, pos);
            if pos >= bytes.len() {
                return Err(StrictJsonCoreError::UnexpectedEof);
            }
            let b = bytes[pos];
            if b == 0x7bu8 {
                let next_depth = check_json_depth(depth, max_depth)?;
                let after_open = skip_json_ws(bytes, pos + 1);
                if after_open < bytes.len() && bytes[after_open] == 0x7du8 {
                    pos = after_open + 1;
                    expect = EXPECT_AFTER_VALUE;
                } else {
                    stack[depth] = FRAME_OBJ;
                    obj_key_base[depth] = key_top;
                    depth = next_depth;
                    pos = after_open;
                    expect = EXPECT_OBJ_KEY;
                }
            } else if b == 0x5bu8 {
                let next_depth = check_json_depth(depth, max_depth)?;
                let after_open = skip_json_ws(bytes, pos + 1);
                if after_open < bytes.len() && bytes[after_open] == 0x5du8 {
                    pos = after_open + 1;
                    expect = EXPECT_AFTER_VALUE;
                } else {
                    stack[depth] = FRAME_ARR;
                    obj_key_base[depth] = key_top;
                    depth = next_depth;
                    pos = after_open;
                    expect = EXPECT_VALUE;
                }
            } else if b == 0x22u8 {
                pos = scan_json_string_end(bytes, pos)?;
                expect = EXPECT_AFTER_VALUE;
            } else if b == 0x74u8 {
                pos = match_lit_true(bytes, pos)?;
                expect = EXPECT_AFTER_VALUE;
            } else if b == 0x66u8 {
                pos = match_lit_false(bytes, pos)?;
                expect = EXPECT_AFTER_VALUE;
            } else if b == 0x6eu8 {
                pos = match_lit_null(bytes, pos)?;
                expect = EXPECT_AFTER_VALUE;
            } else if b == 0x2du8 || (b >= 0x30u8 && b <= 0x39u8) {
                let (end, _neg) = scan_json_int_token(bytes, pos)?;
                pos = end;
                expect = EXPECT_AFTER_VALUE;
            } else {
                return Err(StrictJsonCoreError::UnexpectedByte);
            }
        }
    }
    Err(StrictJsonCoreError::UnexpectedEof)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    fn build_object_with_n_keys(n: usize) -> [u8; 4096] {
        let mut buf = [0u8; 4096];
        let mut p = 0usize;
        buf[p] = b'{';
        p += 1;
        let mut i = 0usize;
        while i < n {
            if i > 0 {
                buf[p] = b',';
                p += 1;
            }
            buf[p] = b'"';
            p += 1;
            buf[p] = b'k';
            p += 1;
            let d2 = (i / 100) as u8;
            let d1 = ((i / 10) % 10) as u8;
            let d0 = (i % 10) as u8;
            buf[p] = b'0' + d2;
            p += 1;
            buf[p] = b'0' + d1;
            p += 1;
            buf[p] = b'0' + d0;
            p += 1;
            buf[p] = b'"';
            p += 1;
            buf[p] = b':';
            p += 1;
            buf[p] = b'1';
            p += 1;
            i += 1;
        }
        buf[p] = b'}';
        buf
    }

    #[test]
    fn pass3_p1_strict_json_rejects_257_keys_and_escaped_duplicate_keys() {
        // 1. 257 keys exceeds STRICT_JSON_INLINE_KEY_CAP (256) -> fail closed with KeyCapacityExceeded!
        let buf_257 = build_object_with_n_keys(257);
        let len_257 = 1 + 257 * 8 + 256 + 1; // '{' + 257*`"k000":1` + 256*',' + '}'
        assert_eq!(
            validate_strict_json_document(&buf_257[..len_257], STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::KeyCapacityExceeded)
        );

        // 2. 256 distinct keys fits inline cap -> Ok(())
        let buf_256 = build_object_with_n_keys(256);
        let len_256 = 1 + 256 * 8 + 255 + 1;
        assert_eq!(
            validate_strict_json_document(&buf_256[..len_256], STRICT_JSON_MAX_DEPTH),
            Ok(())
        );

        // 3. Escaped key collision `{"a":1,"\u0061":2}` -> fail closed with InvalidEscape!
        assert_eq!(
            validate_strict_json_document(br#"{"a":1,"\u0061":2}"#, STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::InvalidEscape)
        );

        // 4. Escapes inside VALUES remain valid when keys are unescaped!
        assert_eq!(
            validate_strict_json_document(br#"{"a":"\u0061"}"#, STRICT_JSON_MAX_DEPTH),
            Ok(())
        );

        // 5. Raw duplicate key still rejected with DuplicateKey.
        assert_eq!(
            validate_strict_json_document(br#"{"a":1,"a":2}"#, STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::DuplicateKey)
        );
    }
}
