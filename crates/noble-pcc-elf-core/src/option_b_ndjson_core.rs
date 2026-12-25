//! Verus-verified `#![no_std]` Option-B NDJSON Line Framing, Strict Bounded JSON
//! String-Literal Escape Scanner, and Duplicate-Key Hash Guard Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` for bare-metal targets with zero code duplication,
//! zero raw pointers, zero `unsafe`, zero proof bypasses, zero `..` struct
//! wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Default hard upper bound on a single Option-B NDJSON record line (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NDJSON_LINE_BYTES: usize = 16usize * 1024usize * 1024usize;

/// Fixed byte length of a BLAKE3-256 object key hash (`32` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NDJSON_KEY_HASH_BYTES: usize = 32usize;

/// Closed fail-closed error enum for Option-B NDJSON line framing, bounded JSON
/// string-escape scanning, and duplicate object-key hash rejection.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NdjsonCoreError {
    InvalidMaxBytes,
    EmptyLine,
    LineTooLong,
    ForbiddenLineByte,
    NonObjectStart,
    NonObjectEnd,
    OpenQuoteOutOfBounds,
    MissingOpenQuote,
    StringExceedsMaxBytes,
    UnescapedControlChar,
    InvalidEscapeSequence,
    InvalidUnicodeHexDigit,
    UnterminatedString,
    DuplicateKey,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ndjson_line_frame`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::option_b_ndjson_core::VerifiedNdjsonLineFrame;
/// let _forged = VerifiedNdjsonLineFrame {
///     line_len: 2,
///     max_line_bytes: 64,
///     object_start: 0,
///     object_end: 2,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNdjsonLineFrame {
    line_len: usize,
    max_line_bytes: usize,
    object_start: usize,
    object_end: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNdjsonLineFrame {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_ndjson_line_len(*self)))]
    pub const fn line_len(&self) -> usize {
        self.line_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_ndjson_max_line_bytes(*self)))]
    pub const fn max_line_bytes(&self) -> usize {
        self.max_line_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_ndjson_object_start(*self)))]
    pub const fn object_start(&self) -> usize {
        self.object_start
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_verified_ndjson_object_end(*self)))]
    pub const fn object_end(&self) -> usize {
        self.object_end
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_verified_ndjson_line_len(f: VerifiedNdjsonLineFrame) -> usize {
    f.line_len
}

pub closed spec fn spec_verified_ndjson_max_line_bytes(f: VerifiedNdjsonLineFrame) -> usize {
    f.max_line_bytes
}

pub closed spec fn spec_verified_ndjson_object_start(f: VerifiedNdjsonLineFrame) -> usize {
    f.object_start
}

pub closed spec fn spec_verified_ndjson_object_end(f: VerifiedNdjsonLineFrame) -> usize {
    f.object_end
}

/// Bytes forbidden anywhere inside a framed single-line NDJSON record:
/// NUL (`0x00`), LF (`\n`, `0x0a`), and CR (`\r`, `0x0d`).
pub open spec fn spec_is_ndjson_forbidden_line_byte(b: u8) -> bool {
    b == 0x00u8 || b == 0x0au8 || b == 0x0du8
}

/// Horizontal ASCII whitespace permitted around the object braces of a single NDJSON line:
/// SP (`0x20`) and HTAB (`0x09`).
pub open spec fn spec_is_ndjson_line_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8
}

/// Exact strict NDJSON object-line frame validity with explicit trimmed object bounds
/// `[obj_start, obj_end)`:
/// 1. Positive `max_line_bytes`, non-empty `line`, and `line.len() <= max_line_bytes`,
/// 2. Zero embedded `\0`, `\n`, or `\r` bytes,
/// 3. All leading bytes `< obj_start` are horizontal whitespace and `line[obj_start] == '{'`,
/// 4. All trailing bytes `>= obj_end` are horizontal whitespace and `line[obj_end - 1] == '}'`.
pub open spec fn spec_ndjson_line_frame_valid_bounds(
    line: Seq<u8>,
    max_line_bytes: int,
    obj_start: int,
    obj_end: int,
) -> bool {
    max_line_bytes > 0
        && line.len() > 0
        && line.len() <= max_line_bytes
        && (forall|i: int|
            0 <= i < line.len() ==> !spec_is_ndjson_forbidden_line_byte(#[trigger] line[i]))
        && 0 <= obj_start
        && obj_start < obj_end
        && obj_end <= line.len()
        && (forall|i: int| 0 <= i < obj_start ==> spec_is_ndjson_line_ws(#[trigger] line[i]))
        && line[obj_start] == 0x7bu8
        && line[obj_end - 1] == 0x7du8
        && (forall|i: int| obj_end <= i < line.len() ==> spec_is_ndjson_line_ws(#[trigger] line[i]))
}

/// Whether `line` is a valid object-only Option-B NDJSON line within `max_line_bytes`.
pub open spec fn spec_ndjson_line_frame_valid(line: Seq<u8>, max_line_bytes: int) -> bool {
    exists|obj_start: int, obj_end: int|
        spec_ndjson_line_frame_valid_bounds(line, max_line_bytes, obj_start, obj_end)
}

/// Pure spec predicate for ASCII hexadecimal digits (`0-9`, `a-f`, `A-F`).
pub open spec fn spec_is_ascii_hex_digit(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x61u8 <= b && b <= 0x66u8)
        || (0x41u8 <= b && b <= 0x46u8)
}

/// Pure spec predicate for RFC 8259 single-byte JSON escape specifiers after `\`:
/// `"`, `\`, `/`, `b`, `f`, `n`, `r`, `t`.
pub open spec fn spec_is_simple_json_escape(b: u8) -> bool {
    b == 0x22u8
        || b == 0x5cu8
        || b == 0x2fu8
        || b == 0x62u8
        || b == 0x66u8
        || b == 0x6eu8
        || b == 0x72u8
        || b == 0x74u8
}

/// Effective bounded scan ceiling `min(bytes.len(), open_quote_idx + max_bytes)`.
pub open spec fn spec_json_string_scan_limit(
    bytes: Seq<u8>,
    open_quote_idx: int,
    max_bytes: int,
) -> int {
    if open_quote_idx + max_bytes < bytes.len() {
        open_quote_idx + max_bytes
    } else {
        bytes.len() as int
    }
}

/// Exact deterministic scan specification of a JSON string literal body starting at `pos`
/// (immediately after opening `"`) within `limit`: returns `Some(end_pos)` where
/// `bytes[end_pos - 1] == '"'` and every byte/escape in `bytes[pos..end_pos]` is RFC 8259 legal,
/// or `None` if an unescaped control byte (`< 0x20`), invalid escape, malformed `\uXXXX`,
/// or missing closing quote occurs before `limit`.
pub open spec fn spec_json_string_body_scan(
    bytes: Seq<u8>,
    pos: int,
    limit: int,
) -> Option<int>
    decreases (limit - pos),
{
    if pos < 0 || limit > bytes.len() || pos >= limit {
        None
    } else {
        let b = bytes[pos];
        if b == 0x22u8 {
            Some(pos + 1)
        } else if b == 0x5cu8 {
            if pos + 1 >= limit {
                None
            } else {
                let esc = bytes[pos + 1];
                if spec_is_simple_json_escape(esc) {
                    spec_json_string_body_scan(bytes, pos + 2, limit)
                } else if esc == 0x75u8 {
                    if pos + 5 < limit
                        && spec_is_ascii_hex_digit(bytes[pos + 2])
                        && spec_is_ascii_hex_digit(bytes[pos + 3])
                        && spec_is_ascii_hex_digit(bytes[pos + 4])
                        && spec_is_ascii_hex_digit(bytes[pos + 5])
                    {
                        spec_json_string_body_scan(bytes, pos + 6, limit)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
        } else if b < 0x20u8 {
            None
        } else {
            spec_json_string_body_scan(bytes, pos + 1, limit)
        }
    }
}

/// Whether `bytes[open_quote_idx..next_idx]` is a valid bounded JSON string literal within `max_bytes`.
pub open spec fn spec_json_string_valid_end(
    bytes: Seq<u8>,
    open_quote_idx: int,
    max_bytes: int,
    next_idx: int,
) -> bool {
    max_bytes > 0
        && 0 <= open_quote_idx < bytes.len()
        && bytes[open_quote_idx] == 0x22u8
        && spec_json_string_body_scan(
            bytes,
            open_quote_idx + 1,
            spec_json_string_scan_limit(bytes, open_quote_idx, max_bytes),
        ) == Some(next_idx)
}

/// Whether `bytes` at `open_quote_idx` begins a valid bounded JSON string literal within `max_bytes`.
pub open spec fn spec_json_string_valid_at(
    bytes: Seq<u8>,
    open_quote_idx: int,
    max_bytes: int,
) -> bool {
    max_bytes > 0
        && 0 <= open_quote_idx < bytes.len()
        && bytes[open_quote_idx] == 0x22u8
        && spec_json_string_body_scan(
            bytes,
            open_quote_idx + 1,
            spec_json_string_scan_limit(bytes, open_quote_idx, max_bytes),
        ).is_some()
}

/// Whether `new_key_hash` is already present in `existing_hashes`.
pub open spec fn spec_key_hash_present(
    existing_hashes: Seq<[u8; 32]>,
    new_key_hash: [u8; 32],
) -> bool {
    exists|i: int| 0 <= i < existing_hashes.len() && (#[trigger] existing_hashes[i])@ == new_key_hash@
}

/// Inductive lemma: every byte inside a valid JSON string body `bytes[pos..end_pos]` is
/// `>= 0x20` (no unescaped ASCII control byte anywhere in the scanned span) and `bytes[end_pos - 1] == '"'`.
proof fn lemma_json_string_body_no_ctrl_and_closing_quote(
    bytes: Seq<u8>,
    pos: int,
    limit: int,
    end_pos: int,
)
    requires
        spec_json_string_body_scan(bytes, pos, limit) == Some(end_pos),
    ensures
        pos < end_pos <= limit,
        bytes[end_pos - 1] == 0x22u8,
        forall|k: int| pos <= k < end_pos ==> #[trigger] bytes[k] >= 0x20u8,
    decreases (limit - pos),
{
    let b = bytes[pos];
    if b == 0x22u8 {
        assert(end_pos == pos + 1);
        assert(bytes[pos] >= 0x20u8);
    } else if b == 0x5cu8 {
        let esc = bytes[pos + 1];
        if spec_is_simple_json_escape(esc) {
            lemma_json_string_body_no_ctrl_and_closing_quote(bytes, pos + 2, limit, end_pos);
            assert(bytes[pos] >= 0x20u8);
            assert(bytes[pos + 1] >= 0x20u8);
        } else {
            assert(esc == 0x75u8);
            lemma_json_string_body_no_ctrl_and_closing_quote(bytes, pos + 6, limit, end_pos);
            assert(bytes[pos] >= 0x20u8);
            assert(bytes[pos + 1] >= 0x20u8);
            assert(bytes[pos + 2] >= 0x20u8);
            assert(bytes[pos + 3] >= 0x20u8);
            assert(bytes[pos + 4] >= 0x20u8);
            assert(bytes[pos + 5] >= 0x20u8);
        }
    } else {
        assert(b >= 0x20u8);
        lemma_json_string_body_no_ctrl_and_closing_quote(bytes, pos + 1, limit, end_pos);
    }
}

/// Whether every byte in `line` is horizontal NDJSON whitespace (`SP` or `HTAB`).
pub open spec fn spec_ndjson_all_ws(line: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < line.len() ==> spec_is_ndjson_line_ws(#[trigger] line[i])
}

/// Whether index `s` is the first non-whitespace byte of `line` and is NOT `'{'`.
pub open spec fn spec_ndjson_non_brace_start(line: Seq<u8>, s: int) -> bool {
    0 <= s < line.len()
        && (forall|k: int| 0 <= k < s ==> spec_is_ndjson_line_ws(#[trigger] line[k]))
        && !spec_is_ndjson_line_ws(line[s])
        && line[s] != 0x7bu8
}

/// Whether index `last` is the last non-whitespace byte of `line` and is NOT `'}'`.
pub open spec fn spec_ndjson_non_brace_end(line: Seq<u8>, last: int) -> bool {
    0 <= last < line.len()
        && (forall|k: int| last < k < line.len() ==> spec_is_ndjson_line_ws(#[trigger] line[k]))
        && !spec_is_ndjson_line_ws(line[last])
        && line[last] != 0x7du8
}

/// Constructive refutation: any line whose leading non-whitespace byte is not `'{'`,
/// whose trailing non-whitespace byte is not `'}'`, or that contains only whitespace
/// NEVER satisfies `spec_ndjson_line_frame_valid` and can NEVER mint `VerifiedNdjsonLineFrame`.
pub proof fn lemma_ndjson_non_object_rejected(line: Seq<u8>, max_line_bytes: int)
    requires
        spec_ndjson_all_ws(line)
            || (exists|s: int| #[trigger] spec_ndjson_non_brace_start(line, s))
            || (exists|last: int| #[trigger] spec_ndjson_non_brace_end(line, last)),
    ensures
        !spec_ndjson_line_frame_valid(line, max_line_bytes),
{
    if spec_ndjson_line_frame_valid(line, max_line_bytes) {
        let (obj_start, obj_end) = choose|obj_start: int, obj_end: int|
            spec_ndjson_line_frame_valid_bounds(line, max_line_bytes, obj_start, obj_end);
        if spec_ndjson_all_ws(line) {
            assert(spec_is_ndjson_line_ws(line[obj_start]));
            assert(false);
        } else if exists|s: int| #[trigger] spec_ndjson_non_brace_start(line, s) {
            let s = choose|s: int| #[trigger] spec_ndjson_non_brace_start(line, s);
            if obj_start < s {
                assert(spec_is_ndjson_line_ws(line[obj_start]));
                assert(false);
            } else if obj_start > s {
                assert(spec_is_ndjson_line_ws(line[s]));
                assert(false);
            } else {
                assert(line[s] == 0x7bu8);
                assert(false);
            }
        } else {
            let last = choose|last: int| #[trigger] spec_ndjson_non_brace_end(line, last);
            if obj_end - 1 > last {
                assert(spec_is_ndjson_line_ws(line[obj_end - 1]));
                assert(false);
            } else if obj_end - 1 < last {
                assert(spec_is_ndjson_line_ws(line[last]));
                assert(false);
            } else {
                assert(line[last] == 0x7du8);
                assert(false);
            }
        }
    }
}

/// Constructive refutation: any line exceeding `max_line_bytes`, with `max_line_bytes <= 0`,
/// empty, or containing an embedded NUL (`0x00`), LF (`\n`), or CR (`\r`) byte NEVER
/// satisfies `spec_ndjson_line_frame_valid` and can NEVER mint `VerifiedNdjsonLineFrame`.
pub proof fn lemma_ndjson_oversized_or_nul_rejected(line: Seq<u8>, max_line_bytes: int)
    requires
        max_line_bytes <= 0
            || line.len() == 0
            || line.len() > max_line_bytes
            || (exists|i: int|
                0 <= i < line.len()
                    && spec_is_ndjson_forbidden_line_byte(#[trigger] line[i])),
    ensures
        !spec_ndjson_line_frame_valid(line, max_line_bytes),
{
    if spec_ndjson_line_frame_valid(line, max_line_bytes) {
        let (obj_start, obj_end) = choose|obj_start: int, obj_end: int|
            spec_ndjson_line_frame_valid_bounds(line, max_line_bytes, obj_start, obj_end);
        assert(spec_ndjson_line_frame_valid_bounds(line, max_line_bytes, obj_start, obj_end));
        if exists|i: int|
            0 <= i < line.len() && spec_is_ndjson_forbidden_line_byte(#[trigger] line[i])
        {
            let i = choose|i: int|
                0 <= i < line.len() && spec_is_ndjson_forbidden_line_byte(#[trigger] line[i]);
            assert(!spec_is_ndjson_forbidden_line_byte(line[i]));
            assert(false);
        } else {
            assert(false);
        }
    }
}

/// Constructive refutation: any unescaped ASCII control byte (`< 0x20`) appearing at `ctrl_idx`
/// inside the bounded scan window before any closing quote is ALWAYS rejected by
/// `scan_json_string_literal_bounded` (`!spec_json_string_valid_at`).
pub proof fn lemma_json_unescaped_ctrl_rejected(
    bytes: Seq<u8>,
    open_quote_idx: int,
    max_bytes: int,
    ctrl_idx: int,
)
    requires
        open_quote_idx < ctrl_idx,
        ctrl_idx < spec_json_string_scan_limit(bytes, open_quote_idx, max_bytes),
        0 <= open_quote_idx,
        ctrl_idx < bytes.len(),
        bytes[ctrl_idx] < 0x20u8,
        forall|k: int| open_quote_idx < k < ctrl_idx ==> #[trigger] bytes[k] != 0x22u8,
    ensures
        !spec_json_string_valid_at(bytes, open_quote_idx, max_bytes),
{
    if spec_json_string_valid_at(bytes, open_quote_idx, max_bytes) {
        let limit = spec_json_string_scan_limit(bytes, open_quote_idx, max_bytes);
        match spec_json_string_body_scan(bytes, open_quote_idx + 1, limit) {
            Some(next_idx) => {
                lemma_json_string_body_no_ctrl_and_closing_quote(
                    bytes,
                    open_quote_idx + 1,
                    limit,
                    next_idx,
                );
                let close_idx = next_idx - 1;
                assert(bytes[close_idx] == 0x22u8);
                if close_idx < ctrl_idx {
                    assert(open_quote_idx < close_idx && close_idx < ctrl_idx);
                    assert(bytes[close_idx] != 0x22u8);
                    assert(false);
                } else if close_idx == ctrl_idx {
                    assert(bytes[ctrl_idx] == 0x22u8);
                    assert(false);
                } else {
                    assert(open_quote_idx + 1 <= ctrl_idx && ctrl_idx < next_idx);
                    assert(bytes[ctrl_idx] >= 0x20u8);
                    assert(false);
                }
            }
            None => {
                assert(false);
            }
        }
    }
}

/// Constructive refutation: if `new_key_hash` already appears at any index `idx` in
/// `existing_hashes`, then `spec_key_hash_present(existing_hashes, new_key_hash)` holds,
/// so `check_unique_key_not_present` MUST fail closed with `NdjsonCoreError::DuplicateKey`.
pub proof fn lemma_duplicate_key_hash_rejected(
    existing_hashes: Seq<[u8; 32]>,
    new_key_hash: [u8; 32],
    idx: int,
)
    requires
        0 <= idx < existing_hashes.len(),
        existing_hashes[idx]@ == new_key_hash@,
    ensures
        spec_key_hash_present(existing_hashes, new_key_hash),
{
}

} // verus!

/// Return `true` iff `b` is an ASCII hexadecimal digit (`0-9`, `a-f`, `A-F`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_ascii_hex_digit(b))
)]
pub const fn is_ascii_hex_digit(b: u8) -> bool {
    (b >= 0x30u8 && b <= 0x39u8)
        || (b >= 0x61u8 && b <= 0x66u8)
        || (b >= 0x41u8 && b <= 0x46u8)
}

/// Return `true` iff `b` is a legal single-character RFC 8259 JSON escape specifier
/// (`"`, `\`, `/`, `b`, `f`, `n`, `r`, `t`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_simple_json_escape(b))
)]
pub const fn is_simple_json_escape(b: u8) -> bool {
    b == 0x22u8
        || b == 0x5cu8
        || b == 0x2fu8
        || b == 0x62u8
        || b == 0x66u8
        || b == 0x6eu8
        || b == 0x72u8
        || b == 0x74u8
}

/// Exact 32-byte key hash equality checker (`res <==> a@ == b@`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> (a@ == b@))
)]
pub fn key_hash_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= 32usize,
            forall|k: int| #![trigger a@[k], b@[k]] 0 <= k < i as int ==> a@[k] == b@[k],
        decreases 32usize - i,
    ))]
    while i < 32usize {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Verus-verified Option-B NDJSON object-line frame validator.
///
/// Proves bidirectionally that `Ok(VerifiedNdjsonLineFrame)` is minted IFF:
/// 1. `max_line_bytes > 0`, `line` is non-empty, and `line.len() <= max_line_bytes`,
/// 2. `line` contains zero embedded NUL (`0x00`), LF (`\n`), or CR (`\r`) bytes,
/// 3. The leading non-whitespace byte is `'{'`,
/// 4. The trailing non-whitespace byte is `'}'`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ndjson_line_frame_valid(line@, max_line_bytes as int),
            match res {
                Ok(frame) =>
                    spec_ndjson_line_frame_valid_bounds(
                        line@,
                        max_line_bytes as int,
                        spec_verified_ndjson_object_start(frame) as int,
                        spec_verified_ndjson_object_end(frame) as int,
                    )
                    && spec_verified_ndjson_line_len(frame) == line@.len()
                    && spec_verified_ndjson_max_line_bytes(frame) == max_line_bytes
                    && spec_verified_ndjson_line_len(frame) >= 2usize
                    && spec_verified_ndjson_line_len(frame) <= max_line_bytes
                    && spec_verified_ndjson_object_start(frame)
                        < spec_verified_ndjson_object_end(frame)
                    && spec_verified_ndjson_object_end(frame)
                        <= spec_verified_ndjson_line_len(frame)
                    && line@[spec_verified_ndjson_object_start(frame) as int] == 0x7bu8
                    && line@[(spec_verified_ndjson_object_end(frame) - 1usize) as int] == 0x7du8,
                Err(_) => !spec_ndjson_line_frame_valid(line@, max_line_bytes as int),
            },
    )
)]
pub fn verify_ndjson_line_frame(
    line: &[u8],
    max_line_bytes: usize,
) -> Result<VerifiedNdjsonLineFrame, NdjsonCoreError> {
    if max_line_bytes == 0usize {
        return Err(NdjsonCoreError::InvalidMaxBytes);
    }
    let len: usize = line.len();
    if len == 0usize {
        return Err(NdjsonCoreError::EmptyLine);
    }
    if len > max_line_bytes {
        return Err(NdjsonCoreError::LineTooLong);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == line@.len(),
            0usize < len <= max_line_bytes,
            0usize <= i <= len,
            forall|k: int|
                0 <= k < i as int ==> !spec_is_ndjson_forbidden_line_byte(#[trigger] line@[k]),
        decreases len - i,
    ))]
    while i < len {
        let b: u8 = line[i];
        if b == 0x00u8 || b == 0x0au8 || b == 0x0du8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_is_ndjson_forbidden_line_byte(line@[i as int]));
                lemma_ndjson_oversized_or_nul_rejected(line@, max_line_bytes as int);
            }
            return Err(NdjsonCoreError::ForbiddenLineByte);
        }
        i = i + 1usize;
    }

    let mut start: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == line@.len(),
            0usize < len <= max_line_bytes,
            0usize <= start <= len,
            forall|k: int|
                0 <= k < len as int ==> !spec_is_ndjson_forbidden_line_byte(#[trigger] line@[k]),
            forall|k: int| 0 <= k < start as int ==> spec_is_ndjson_line_ws(#[trigger] line@[k]),
        decreases len - start,
    ))]
    while start < len && (line[start] == 0x20u8 || line[start] == 0x09u8) {
        start = start + 1usize;
    }

    if start == len {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_ndjson_all_ws(line@));
            lemma_ndjson_non_object_rejected(line@, max_line_bytes as int);
        }
        return Err(NdjsonCoreError::EmptyLine);
    }
    if line[start] != 0x7bu8 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_ndjson_non_brace_start(line@, start as int));
            lemma_ndjson_non_object_rejected(line@, max_line_bytes as int);
        }
        return Err(NdjsonCoreError::NonObjectStart);
    }

    let mut end: usize = len;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == line@.len(),
            0usize < len <= max_line_bytes,
            start < end <= len,
            line@[start as int] == 0x7bu8,
            forall|k: int|
                0 <= k < len as int ==> !spec_is_ndjson_forbidden_line_byte(#[trigger] line@[k]),
            forall|k: int| 0 <= k < start as int ==> spec_is_ndjson_line_ws(#[trigger] line@[k]),
            forall|k: int|
                end as int <= k < len as int ==> spec_is_ndjson_line_ws(#[trigger] line@[k]),
        decreases end - start,
    ))]
    while end > start && (line[end - 1usize] == 0x20u8 || line[end - 1usize] == 0x09u8) {
        end = end - 1usize;
    }

    if line[end - 1usize] != 0x7du8 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_ndjson_non_brace_end(line@, (end - 1usize) as int));
            lemma_ndjson_non_object_rejected(line@, max_line_bytes as int);
        }
        return Err(NdjsonCoreError::NonObjectEnd);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(start != end - 1usize);
        assert(spec_ndjson_line_frame_valid_bounds(
            line@,
            max_line_bytes as int,
            start as int,
            end as int,
        ));
        assert(spec_ndjson_line_frame_valid(line@, max_line_bytes as int));
    }

    Ok(VerifiedNdjsonLineFrame {
        line_len: len,
        max_line_bytes,
        object_start: start,
        object_end: end,
    })
}

/// Verus-verified bounded RFC 8259 JSON string-literal scanner.
///
/// Proves bounded termination (`next_idx > open_quote_idx && next_idx <= bytes.len()` and
/// `next_idx - open_quote_idx <= max_bytes`), rejects all unescaped ASCII control bytes
/// (`< 0x20`), validates legal JSON escapes (`\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`,
/// and `\uXXXX` with 4 ASCII hex digits), and rejects unterminated or over-budget strings.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_json_string_valid_at(
                bytes@,
                open_quote_idx as int,
                max_bytes as int,
            ),
            match res {
                Ok(next_idx) =>
                    max_bytes > 0usize
                    && open_quote_idx < bytes@.len()
                    && next_idx > open_quote_idx
                    && (next_idx as int) >= (open_quote_idx as int) + 2
                    && next_idx <= bytes@.len()
                    && next_idx - open_quote_idx <= max_bytes
                    && bytes@[open_quote_idx as int] == 0x22u8
                    && bytes@[(next_idx - 1usize) as int] == 0x22u8
                    && (forall|k: int|
                        open_quote_idx as int <= k < next_idx as int
                            ==> #[trigger] bytes@[k] >= 0x20u8)
                    && spec_json_string_valid_end(
                        bytes@,
                        open_quote_idx as int,
                        max_bytes as int,
                        next_idx as int,
                    ),
                Err(_) => !spec_json_string_valid_at(
                    bytes@,
                    open_quote_idx as int,
                    max_bytes as int,
                ),
            },
    )
)]
pub fn scan_json_string_literal_bounded(
    bytes: &[u8],
    open_quote_idx: usize,
    max_bytes: usize,
) -> Result<usize, NdjsonCoreError> {
    if max_bytes == 0usize {
        return Err(NdjsonCoreError::InvalidMaxBytes);
    }
    let total_len: usize = bytes.len();
    if open_quote_idx >= total_len {
        return Err(NdjsonCoreError::OpenQuoteOutOfBounds);
    }
    if bytes[open_quote_idx] != 0x22u8 {
        return Err(NdjsonCoreError::MissingOpenQuote);
    }
    let remaining: usize = total_len - open_quote_idx;
    let span_cap: usize = if remaining < max_bytes {
        remaining
    } else {
        max_bytes
    };
    let limit: usize = open_quote_idx + span_cap;
    let mut pos: usize = open_quote_idx + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            max_bytes > 0usize,
            total_len == bytes@.len(),
            open_quote_idx < total_len,
            bytes@[open_quote_idx as int] == 0x22u8,
            limit as int == spec_json_string_scan_limit(
                bytes@,
                open_quote_idx as int,
                max_bytes as int,
            ),
            limit <= total_len,
            limit - open_quote_idx <= max_bytes,
            open_quote_idx + 1usize <= pos <= limit,
            spec_json_string_body_scan(
                bytes@,
                (open_quote_idx + 1usize) as int,
                limit as int,
            ) == spec_json_string_body_scan(bytes@, pos as int, limit as int),
        decreases limit - pos,
    ))]
    while pos < limit {
        let b: u8 = bytes[pos];
        if b == 0x22u8 {
            let next_idx: usize = pos + 1usize;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_json_string_body_no_ctrl_and_closing_quote(
                    bytes@,
                    (open_quote_idx + 1usize) as int,
                    limit as int,
                    next_idx as int,
                );
            }
            return Ok(next_idx);
        }
        if b == 0x5cu8 {
            if limit - pos < 2usize {
                if limit < total_len {
                    return Err(NdjsonCoreError::StringExceedsMaxBytes);
                }
                return Err(NdjsonCoreError::UnterminatedString);
            }
            let esc: u8 = bytes[pos + 1usize];
            if is_simple_json_escape(esc) {
                pos = pos + 2usize;
            } else if esc == 0x75u8 {
                if limit - pos < 6usize {
                    if limit < total_len {
                        return Err(NdjsonCoreError::StringExceedsMaxBytes);
                    }
                    return Err(NdjsonCoreError::InvalidEscapeSequence);
                }
                if !is_ascii_hex_digit(bytes[pos + 2usize])
                    || !is_ascii_hex_digit(bytes[pos + 3usize])
                    || !is_ascii_hex_digit(bytes[pos + 4usize])
                    || !is_ascii_hex_digit(bytes[pos + 5usize])
                {
                    return Err(NdjsonCoreError::InvalidUnicodeHexDigit);
                }
                pos = pos + 6usize;
            } else {
                return Err(NdjsonCoreError::InvalidEscapeSequence);
            }
        } else if b < 0x20u8 {
            return Err(NdjsonCoreError::UnescapedControlChar);
        } else {
            pos = pos + 1usize;
        }
    }

    if limit < total_len {
        return Err(NdjsonCoreError::StringExceedsMaxBytes);
    }
    Err(NdjsonCoreError::UnterminatedString)
}

/// Verus-verified duplicate object-key hash guard.
///
/// Proves fail-closed rejection (`Err(NdjsonCoreError::DuplicateKey)`) IFF
/// `∃ i < existing_hashes.len(), existing_hashes[i]@ == new_key_hash@`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_err() <==> spec_key_hash_present(existing_hashes@, *new_key_hash),
            res.is_err() ==> res == Err(NdjsonCoreError::DuplicateKey),
            res.is_ok() <==> (forall|i: int|
                0 <= i < existing_hashes@.len()
                    ==> (#[trigger] existing_hashes@[i])@ != new_key_hash@),
    )
)]
pub fn check_unique_key_not_present(
    existing_hashes: &[[u8; 32]],
    new_key_hash: &[u8; 32],
) -> Result<(), NdjsonCoreError> {
    let len: usize = existing_hashes.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == existing_hashes@.len(),
            0usize <= i <= len,
            forall|k: int|
                0 <= k < i as int ==> (#[trigger] existing_hashes@[k])@ != new_key_hash@,
        decreases len - i,
    ))]
    while i < len {
        if key_hash_eq_32(&existing_hashes[i], new_key_hash) {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_duplicate_key_hash_rejected(existing_hashes@, *new_key_hash, i as int);
            }
            return Err(NdjsonCoreError::DuplicateKey);
        }
        i = i + 1usize;
    }
    Ok(())
}
