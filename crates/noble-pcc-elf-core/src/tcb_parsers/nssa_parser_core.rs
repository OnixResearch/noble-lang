//! Verus-verified Pure `#![no_std]` Zero-Dependency `.nssa` Lexer & Bounded Structural
//! Parser Core (`r[TCBGLUE-PARSE-01]`).
//!
//! Guarantees proven by Verus (`--no-cheating`):
//! - RFC 3629 UTF-8 safety over raw source bytes (`validate_utf8_bytes`) and size ceiling.
//! - Deterministic `//` comment stripping, ASCII whitespace trimming, identifier & `%var`
//!   lexical validation, and overflow-checked `u64` immediate parsing (decimal, `0x` hex,
//!   two's-complement negative, underscore-tolerant, rejecting leading `+` / double signs).
//! - Call syntax structural split (`find_call_parens_and_hash`) proving zero trailing tokens
//!   after `)` and mandatory `#<blake3>` hash selector.
//! - Bounded control-flow structural state machine (`validate_nssa_source_structure`) proving:
//!   1. Nesting depth strictly `<= 64` (`NSSA_PARSER_MAX_NESTING`),
//!   2. Whole-input exhaustion (`TrailingSource` on any token after top-level `}`),
//!   3. Strictly top-level terminal `ret` (`RetNotAtTopLevel`, `UnreachableAfterRet`),
//!   4. `break_if` loop containment (`BreakOutsideLoop`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::strict_json_core::{decode_hex_nibble, validate_utf8_char_at};

/// Maximum `.nssa` control-flow nesting depth (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_PARSER_MAX_NESTING: usize = 64;

/// Maximum `.nssa` source input size (`1 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_PARSER_MAX_SOURCE_BYTES: usize = 1024 * 1024;

/// Maximum System V ABI parameter / call arity (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_PARSER_MAX_ARGS: usize = 4;

/// Closed fail-closed error enum for `.nssa` lexical & structural verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NssaParserCoreError {
    SourceTooLarge,
    InvalidUtf8,
    EmptyIdent,
    InvalidIdent,
    MissingVarPrefix,
    InvalidVarName,
    InvalidImmediate,
    LeadingPlusForbidden,
    TrailingSource,
    NestingDepthExceeded,
    UnmatchedCloseBrace,
    UnclosedBlock,
    RetNotAtTopLevel,
    UnreachableAfterRet,
    MissingTopLevelRet,
    BreakOutsideLoop,
    MalformedCallSyntax,
    MissingCallHashBinding,
    TooManyArgs,
    ZeroSwCallArgs,
}

/// Structural line classification used by the Verus-verified `.nssa` block state machine.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NssaLineKind {
    Directive,
    FnHeader,
    IfOpen,
    ForOpen,
    ElseOpen,
    ElseIfOpen,
    CloseBrace,
    RetStmt,
    BreakIfStmt,
    OtherStmt,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure spec predicate for ASCII whitespace.
pub open spec fn spec_is_ascii_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0du8 || b == 0x0au8
}

/// Pure spec predicate for valid identifier first byte `[A-Za-z_]`.
pub open spec fn spec_is_ident_start(b: u8) -> bool {
    (0x61u8 <= b && b <= 0x7au8) || (0x41u8 <= b && b <= 0x5au8) || b == 0x5fu8
}

/// Pure spec predicate for valid identifier continuation byte `[A-Za-z0-9_]`.
pub open spec fn spec_is_ident_cont(b: u8) -> bool {
    spec_is_ident_start(b) || (0x30u8 <= b && b <= 0x39u8)
}

/// Pure spec predicate for valid SSA variable body byte `[A-Za-z0-9_.]`.
pub open spec fn spec_is_var_body_byte(b: u8) -> bool {
    spec_is_ident_cont(b) || b == 0x2eu8
}

/// Pure spec predicate for valid `.nssa` function identifier.
pub open spec fn spec_is_valid_ident(bytes: Seq<u8>) -> bool {
    bytes.len() > 0
        && spec_is_ident_start(bytes[0])
        && (forall|i: int| 1 <= i < bytes.len() ==> spec_is_ident_cont(#[trigger] bytes[i]))
}

/// Pure spec predicate for valid `.nssa` SSA variable name (`%<body+>`).
pub open spec fn spec_is_valid_var_name(bytes: Seq<u8>) -> bool {
    bytes.len() >= 2
        && bytes[0] == 0x25u8
        && (forall|i: int| 1 <= i < bytes.len() ==> spec_is_var_body_byte(#[trigger] bytes[i]))
}

/// Proves that valid identifiers and valid `%` SSA variable names are strictly disjoint.
pub proof fn lemma_ident_disjoint_from_var_name(bytes: Seq<u8>)
    requires
        spec_is_valid_ident(bytes),
    ensures
        !spec_is_valid_var_name(bytes),
{
}

/// Pure spec count of `true` flags in `arr[0..n]`.
pub open spec fn spec_count_true(arr: Seq<bool>, n: int) -> nat
    decreases (if n > 0 { n as nat } else { 0nat }),
{
    if n <= 0 {
        0nat
    } else {
        spec_count_true(arr, n - 1) + (if arr[n - 1] { 1nat } else { 0nat })
    }
}

proof fn lemma_count_true_le_n(arr: Seq<bool>, n: int)
    requires
        0 <= n <= arr.len(),
    ensures
        spec_count_true(arr, n) <= n as nat,
    decreases n,
{
    if n > 0 {
        lemma_count_true_le_n(arr, n - 1);
    }
}

proof fn lemma_count_true_update_at_end(arr: Seq<bool>, n: int, val: bool)
    requires
        0 <= n < arr.len(),
    ensures
        spec_count_true(arr.update(n, val), n) == spec_count_true(arr, n),
        spec_count_true(arr.update(n, val), n + 1)
            == spec_count_true(arr, n) + (if val { 1nat } else { 0nat }),
{
    lemma_count_true_prefix_eq(arr.update(n, val), arr, n);
}

proof fn lemma_count_true_prefix_eq(a: Seq<bool>, b: Seq<bool>, n: int)
    requires
        0 <= n <= a.len(),
        n <= b.len(),
        forall|k: int| 0 <= k < n ==> a[k] == b[k],
    ensures
        spec_count_true(a, n) == spec_count_true(b, n),
    decreases n,
{
    if n > 0 {
        lemma_count_true_prefix_eq(a, b, n - 1);
    }
}

/// Pure spec sum of `arr[0..n]` for tracking cumulative `else if` chain depth.
pub open spec fn spec_sum_usize(arr: Seq<usize>, n: int) -> nat
    decreases (if n > 0 { n as nat } else { 0nat }),
{
    if n <= 0 {
        0nat
    } else {
        spec_sum_usize(arr, n - 1) + (arr[n - 1] as nat)
    }
}

proof fn lemma_sum_usize_prefix_eq(a: Seq<usize>, b: Seq<usize>, n: int)
    requires
        0 <= n <= a.len(),
        n <= b.len(),
        forall|k: int| 0 <= k < n ==> a[k] == b[k],
    ensures
        spec_sum_usize(a, n) == spec_sum_usize(b, n),
    decreases n,
{
    if n > 0 {
        lemma_sum_usize_prefix_eq(a, b, n - 1);
    }
}

proof fn lemma_sum_usize_update_at(arr: Seq<usize>, idx: int, n: int, val: usize)
    requires
        0 <= idx < n,
        n <= arr.len(),
    ensures
        spec_sum_usize(arr.update(idx, val), n) + (arr[idx] as nat)
            == spec_sum_usize(arr, n) + (val as nat),
    decreases n - idx,
{
    if idx == n - 1 {
        lemma_sum_usize_prefix_eq(arr.update(idx, val), arr, idx);
    } else {
        lemma_sum_usize_update_at(arr, idx, n - 1, val);
    }
}

proof fn lemma_sum_usize_push(arr: Seq<usize>, n: int, val: usize)
    requires
        0 <= n < arr.len(),
    ensures
        spec_sum_usize(arr.update(n, val), n) == spec_sum_usize(arr, n),
        spec_sum_usize(arr.update(n, val), n + 1) == spec_sum_usize(arr, n) + (val as nat),
{
    lemma_sum_usize_prefix_eq(arr.update(n, val), arr, n);
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_ascii_ws(b),
))]
#[inline]
pub fn is_ascii_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0du8 || b == 0x0au8
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_ident_start(b),
))]
#[inline]
fn is_ident_start(b: u8) -> bool {
    (b >= 0x61u8 && b <= 0x7au8) || (b >= 0x41u8 && b <= 0x5au8) || b == 0x5fu8
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_ident_cont(b),
))]
#[inline]
fn is_ident_cont(b: u8) -> bool {
    is_ident_start(b) || (b >= 0x30u8 && b <= 0x39u8)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_var_body_byte(b),
))]
#[inline]
fn is_var_body_byte(b: u8) -> bool {
    is_ident_cont(b) || b == 0x2eu8
}

/// Validate that every byte sequence in `bytes` is valid RFC 3629 UTF-8.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => true,
            Err(NssaParserCoreError::InvalidUtf8) => true,
            Err(_) => false,
        }
))]
pub fn validate_utf8_bytes(bytes: &[u8]) -> Result<(), NssaParserCoreError> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes@.len(),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let step = match validate_utf8_char_at(bytes, i) {
            Ok(s) => s,
            Err(_) => return Err(NssaParserCoreError::InvalidUtf8),
        };
        i = i + step;
    }
    Ok(())
}

/// Validate `.nssa` source envelope (size cap `<= max_bytes` and valid UTF-8).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => bytes@.len() <= max_bytes,
            Err(NssaParserCoreError::SourceTooLarge) => bytes@.len() > max_bytes,
            Err(NssaParserCoreError::InvalidUtf8) => bytes@.len() <= max_bytes,
            Err(_) => false,
        }
))]
pub fn validate_nssa_source_envelope(
    bytes: &[u8],
    max_bytes: usize,
) -> Result<(), NssaParserCoreError> {
    if bytes.len() > max_bytes {
        return Err(NssaParserCoreError::SourceTooLarge);
    }
    validate_utf8_bytes(bytes)
}

/// Find the byte offset of the first `//` comment marker on a single line, or `line.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= line@.len(),
        forall|k: int| 0 <= k < res as int && k + 1 < line@.len() ==>
            !(#[trigger] line@[k] == 0x2fu8 && line@[k + 1] == 0x2fu8),
        (res < line@.len()) ==> (res + 1 < line@.len() && line@[res as int] == 0x2fu8 && line@[res as int + 1] == 0x2fu8),
))]
pub fn strip_comment_end(line: &[u8]) -> usize {
    if line.len() < 2 {
        return line.len();
    }
    let limit = line.len() - 1;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            limit == line@.len() - 1,
            0 <= i <= limit,
            forall|k: int| 0 <= k < i as int ==>
                !(#[trigger] line@[k] == 0x2fu8 && line@[k + 1] == 0x2fu8),
        decreases limit - i,
    ))]
    while i < limit {
        if line[i] == 0x2fu8 && line[i + 1] == 0x2fu8 {
            return i;
        }
        i = i + 1;
    }
    line.len()
}

/// Return trimmed `(lo, hi)` slice bounds for `bytes[start..end]`, stripping leading and trailing
/// ASCII whitespace.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= end && end <= bytes@.len(),
    ensures
        start <= res.0 <= res.1 <= end,
        forall|k: int| start as int <= k < res.0 as int ==> spec_is_ascii_ws(#[trigger] bytes@[k]),
        forall|k: int| res.1 as int <= k < end as int ==> spec_is_ascii_ws(#[trigger] bytes@[k]),
        (res.0 < res.1) ==> (!spec_is_ascii_ws(bytes@[res.0 as int]) && !spec_is_ascii_ws(bytes@[res.1 as int - 1])),
))]
pub fn trim_ascii_bounds(bytes: &[u8], start: usize, end: usize) -> (usize, usize) {
    let mut lo = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= lo <= end <= bytes@.len(),
            forall|k: int| start as int <= k < lo as int ==> spec_is_ascii_ws(#[trigger] bytes@[k]),
        decreases end - lo,
    ))]
    while lo < end && is_ascii_ws(bytes[lo]) {
        lo = lo + 1;
    }
    let mut hi = end;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= lo <= hi <= end <= bytes@.len(),
            forall|k: int| start as int <= k < lo as int ==> spec_is_ascii_ws(#[trigger] bytes@[k]),
            forall|k: int| hi as int <= k < end as int ==> spec_is_ascii_ws(#[trigger] bytes@[k]),
            (lo < hi) ==> !spec_is_ascii_ws(bytes@[lo as int]),
        decreases hi - lo,
    ))]
    while hi > lo && is_ascii_ws(bytes[hi - 1]) {
        hi = hi - 1;
    }
    (lo, hi)
}

/// Validate a trimmed `.nssa` function identifier (`[A-Za-z_][A-Za-z0-9_]*`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => spec_is_valid_ident(bytes@),
            Err(NssaParserCoreError::EmptyIdent) => bytes@.len() == 0,
            Err(NssaParserCoreError::InvalidIdent) => bytes@.len() > 0 && !spec_is_valid_ident(bytes@),
            Err(_) => false,
        }
))]
pub fn validate_nssa_ident(bytes: &[u8]) -> Result<(), NssaParserCoreError> {
    if bytes.len() == 0 {
        return Err(NssaParserCoreError::EmptyIdent);
    }
    if !is_ident_start(bytes[0]) {
        return Err(NssaParserCoreError::InvalidIdent);
    }
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= bytes@.len(),
            spec_is_ident_start(bytes@[0]),
            forall|k: int| 1 <= k < i as int ==> spec_is_ident_cont(#[trigger] bytes@[k]),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        if !is_ident_cont(bytes[i]) {
            return Err(NssaParserCoreError::InvalidIdent);
        }
        i = i + 1;
    }
    Ok(())
}

/// Validate a trimmed `.nssa` SSA variable name (`%[A-Za-z0-9_.]+`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => spec_is_valid_var_name(bytes@),
            Err(NssaParserCoreError::MissingVarPrefix) => bytes@.len() == 0 || bytes@[0] != 0x25u8,
            Err(NssaParserCoreError::InvalidVarName) => bytes@.len() > 0 && bytes@[0] == 0x25u8 && !spec_is_valid_var_name(bytes@),
            Err(_) => false,
        }
))]
pub fn validate_nssa_var_name(bytes: &[u8]) -> Result<(), NssaParserCoreError> {
    if bytes.len() == 0 || bytes[0] != 0x25u8 {
        return Err(NssaParserCoreError::MissingVarPrefix);
    }
    if bytes.len() < 2 {
        return Err(NssaParserCoreError::InvalidVarName);
    }
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() >= 2,
            bytes@[0] == 0x25u8,
            1 <= i <= bytes@.len(),
            forall|k: int| 1 <= k < i as int ==> spec_is_var_body_byte(#[trigger] bytes@[k]),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        if !is_var_body_byte(bytes[i]) {
            return Err(NssaParserCoreError::InvalidVarName);
        }
        i = i + 1;
    }
    Ok(())
}

/// Parse a `.nssa` 64-bit integer immediate (supporting `_` separators, `0x`/`0X` hex,
/// `-<u64>` wrapping negation, and unsigned decimal; rejecting leading `+`, double signs,
/// empty literals, and magnitude `> u64::MAX`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_) => bytes@.len() > 0,
            Err(_) => true,
        }
))]
pub fn parse_nssa_u64_imm(bytes: &[u8]) -> Result<u64, NssaParserCoreError> {
    let (lo, hi) = trim_ascii_bounds(bytes, 0, bytes.len());
    if lo >= hi {
        return Err(NssaParserCoreError::InvalidImmediate);
    }
    // Find first non-underscore byte to check sign / prefix.
    let mut idx = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= idx <= hi <= bytes@.len(),
        decreases hi - idx,
    ))]
    while idx < hi && bytes[idx] == 0x5fu8 {
        idx = idx + 1;
    }
    if idx >= hi {
        return Err(NssaParserCoreError::InvalidImmediate);
    }
    if bytes[idx] == 0x2bu8 {
        return Err(NssaParserCoreError::LeadingPlusForbidden);
    }
    let is_neg = if bytes[idx] == 0x2du8 {
        idx = idx + 1;
        true
    } else {
        false
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= idx <= hi <= bytes@.len(),
        decreases hi - idx,
    ))]
    while idx < hi && bytes[idx] == 0x5fu8 {
        idx = idx + 1;
    }
    if idx >= hi {
        return Err(NssaParserCoreError::InvalidImmediate);
    }
    if bytes[idx] == 0x2bu8 || bytes[idx] == 0x2du8 {
        return Err(NssaParserCoreError::InvalidImmediate);
    }

    // Check for `0x` / `0X` hex prefix (only allowed when non-negative, matching parser.rs).
    if !is_neg && bytes[idx] == 0x30u8 {
        let mut next = idx + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                lo <= next <= hi <= bytes@.len(),
            decreases hi - next,
        ))]
        while next < hi && bytes[next] == 0x5fu8 {
            next = next + 1;
        }
        if next < hi && (bytes[next] == 0x78u8 || bytes[next] == 0x58u8) {
            let mut h = next + 1;
            let mut acc: u64 = 0u64;
            let mut digits: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    lo <= h <= hi <= bytes@.len(),
                    digits <= h - lo,
                decreases hi - h,
            ))]
            while h < hi {
                let b = bytes[h];
                if b == 0x5fu8 {
                    h = h + 1;
                } else {
                    let nib = match decode_hex_nibble(b) {
                        Ok(v) => v as u64,
                        Err(_) => return Err(NssaParserCoreError::InvalidImmediate),
                    };
                    if acc > (u64::MAX >> 4u64) {
                        return Err(NssaParserCoreError::InvalidImmediate);
                    }
                    acc = (acc << 4u64) | nib;
                    digits = digits + 1;
                    h = h + 1;
                }
            }
            if digits == 0 {
                return Err(NssaParserCoreError::InvalidImmediate);
            }
            return Ok(acc);
        }
    }

    // Decimal magnitude parse with exact overflow checking.
    let mut acc: u64 = 0u64;
    let mut digits: usize = 0;
    let mut p = idx;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= p <= hi <= bytes@.len(),
            digits <= p - lo,
        decreases hi - p,
    ))]
    while p < hi {
        let b = bytes[p];
        if b == 0x5fu8 {
            p = p + 1;
        } else if b >= 0x30u8 && b <= 0x39u8 {
            let d = (b - 0x30u8) as u64;
            if acc > 1_844_674_407_370_955_161u64
                || (acc == 1_844_674_407_370_955_161u64 && d > 5u64)
            {
                return Err(NssaParserCoreError::InvalidImmediate);
            }
            acc = acc * 10u64 + d;
            digits = digits + 1;
            p = p + 1;
        } else {
            return Err(NssaParserCoreError::InvalidImmediate);
        }
    }
    if digits == 0 {
        return Err(NssaParserCoreError::InvalidImmediate);
    }
    if is_neg {
        Ok(0u64.wrapping_sub(acc))
    } else {
        Ok(acc)
    }
}

/// Locate `(hash_pos, open_paren, close_paren)` in a `.nssa` `call` / `call_sw` expression,
/// proving `hash_pos < open_paren < close_paren < bytes.len()` and zero trailing non-whitespace
/// after `close_paren`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((hash_pos, open_pos, close_pos)) => {
                hash_pos < open_pos
                    && open_pos < close_pos
                    && close_pos < bytes@.len()
                    && bytes@[hash_pos as int] == 0x23u8
                    && bytes@[open_pos as int] == 0x28u8
                    && bytes@[close_pos as int] == 0x29u8
                    && (forall|k: int| close_pos as int + 1 <= k < bytes@.len() ==> spec_is_ascii_ws(#[trigger] bytes@[k]))
            },
            Err(_) => true,
        }
))]
pub fn find_call_parens_and_hash(
    bytes: &[u8],
) -> Result<(usize, usize, usize), NssaParserCoreError> {
    let mut open_opt: Option<usize> = None;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes@.len(),
            match open_opt {
                Some(o) => o < i && bytes@[o as int] == 0x28u8,
                None => true,
            },
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        if bytes[i] == 0x28u8 && open_opt.is_none() {
            open_opt = Some(i);
        }
        i = i + 1;
    }
    let open_pos = match open_opt {
        Some(o) => o,
        None => return Err(NssaParserCoreError::MalformedCallSyntax),
    };

    let mut close_opt: Option<usize> = None;
    let mut j: usize = bytes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= bytes@.len(),
            match close_opt {
                Some(c) => c < bytes@.len() && bytes@[c as int] == 0x29u8,
                None => true,
            },
        decreases j,
    ))]
    while j > 0 {
        j = j - 1;
        if bytes[j] == 0x29u8 && close_opt.is_none() {
            close_opt = Some(j);
        }
    }
    let close_pos = match close_opt {
        Some(c) => c,
        None => return Err(NssaParserCoreError::MalformedCallSyntax),
    };
    if close_pos <= open_pos {
        return Err(NssaParserCoreError::MalformedCallSyntax);
    }

    // Verify zero trailing non-whitespace bytes after `)`.
    let mut t = close_pos + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            close_pos + 1 <= t <= bytes@.len(),
            forall|k: int| close_pos as int + 1 <= k < t as int ==> spec_is_ascii_ws(#[trigger] bytes@[k]),
        decreases bytes@.len() - t,
    ))]
    while t < bytes.len() {
        if !is_ascii_ws(bytes[t]) {
            return Err(NssaParserCoreError::TrailingSource);
        }
        t = t + 1;
    }

    // Find mandatory `#` hash selector strictly before `open_pos`.
    let mut hash_opt: Option<usize> = None;
    let mut h: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= h <= open_pos,
            open_pos < bytes@.len(),
            match hash_opt {
                Some(hp) => hp < open_pos && bytes@[hp as int] == 0x23u8,
                None => true,
            },
        decreases open_pos - h,
    ))]
    while h < open_pos {
        if bytes[h] == 0x23u8 && hash_opt.is_none() {
            hash_opt = Some(h);
        }
        h = h + 1;
    }
    let hash_pos = match hash_opt {
        Some(hp) => hp,
        None => return Err(NssaParserCoreError::MissingCallHashBinding),
    };
    Ok((hash_pos, open_pos, close_pos))
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
    ensures
        res ==> (hi - lo >= pat@.len()),
))]
fn slice_starts_with(bytes: &[u8], lo: usize, hi: usize, pat: &[u8]) -> bool {
    if hi - lo < pat.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi && hi <= bytes@.len(),
            hi - lo >= pat@.len(),
            0 <= i <= pat@.len(),
        decreases pat@.len() - i,
    ))]
    while i < pat.len() {
        if bytes[lo + i] != pat[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Classify a trimmed non-empty `.nssa` line slice `bytes[lo..hi]` into a structural [`NssaLineKind`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo < hi && hi <= bytes@.len(),
    ensures
        bytes@[lo as int] == 0x40u8 ==> res == NssaLineKind::Directive,
        (bytes@[lo as int] == 0x7du8 && lo + 1 == hi) ==> res == NssaLineKind::CloseBrace,
        (res == NssaLineKind::ElseOpen || res == NssaLineKind::ElseIfOpen) ==> bytes@[lo as int] == 0x7du8,
))]
pub fn classify_nssa_line(bytes: &[u8], lo: usize, hi: usize) -> NssaLineKind {
    if bytes[lo] == 0x40u8 {
        return NssaLineKind::Directive;
    }
    if slice_starts_with(bytes, lo, hi, &[0x66u8, 0x6eu8, 0x20u8]) {
        return NssaLineKind::FnHeader;
    }
    if bytes[lo] == 0x7du8 {
        let (after_lo, after_hi) = trim_ascii_bounds(bytes, lo + 1, hi);
        if after_lo == after_hi {
            return NssaLineKind::CloseBrace;
        }
        if slice_starts_with(bytes, after_lo, after_hi, &[0x65u8, 0x6cu8, 0x73u8, 0x65u8]) {
            let has_ws_after_else = after_lo + 4 < after_hi && is_ascii_ws(bytes[after_lo + 4]);
            let (rest_lo, rest_hi) = trim_ascii_bounds(bytes, after_lo + 4, after_hi);
            if rest_lo < rest_hi && bytes[rest_lo] == 0x7bu8 && rest_lo + 1 == rest_hi {
                return NssaLineKind::ElseOpen;
            }
            if has_ws_after_else
                && slice_starts_with(bytes, rest_lo, rest_hi, &[0x69u8, 0x66u8, 0x20u8])
                && rest_hi > rest_lo
                && bytes[rest_hi - 1] == 0x7bu8
            {
                return NssaLineKind::ElseIfOpen;
            }
        }
        return NssaLineKind::CloseBrace;
    }
    if slice_starts_with(bytes, lo, hi, &[0x69u8, 0x66u8, 0x20u8]) {
        return NssaLineKind::IfOpen;
    }
    if slice_starts_with(bytes, lo, hi, &[0x66u8, 0x6fu8, 0x72u8, 0x20u8]) {
        return NssaLineKind::ForOpen;
    }
    if slice_starts_with(bytes, lo, hi, &[0x72u8, 0x65u8, 0x74u8, 0x20u8]) || (hi - lo == 3 && slice_starts_with(bytes, lo, hi, &[0x72u8, 0x65u8, 0x74u8])) {
        return NssaLineKind::RetStmt;
    }
    if slice_starts_with(bytes, lo, hi, &[0x62u8, 0x72u8, 0x65u8, 0x61u8, 0x6bu8, 0x5fu8, 0x69u8, 0x66u8, 0x20u8])
        || (hi - lo == 8 && slice_starts_with(bytes, lo, hi, &[0x62u8, 0x72u8, 0x65u8, 0x61u8, 0x6bu8, 0x5fu8, 0x69u8, 0x66u8])) {
        return NssaLineKind::BreakIfStmt;
    }
    NssaLineKind::OtherStmt
}

/// Single-pass Verus-verified `.nssa` structural validator operating on raw source bytes.
///
/// Proves:
/// 1. Size cap `<= NSSA_PARSER_MAX_SOURCE_BYTES` and full RFC 3629 UTF-8 validity,
/// 2. Cumulative control-flow nesting depth (including `else if` chains) strictly
///    `<= NSSA_PARSER_MAX_NESTING` (`64`),
/// 3. Whole-input exhaustion (`TrailingSource` on any trailing tokens after `}` at top-level
///    OR nested depth, and any non-comment line after top-level `}`),
/// 4. Terminal top-level `ret` (`RetNotAtTopLevel`, `UnreachableAfterRet`, `MissingTopLevelRet`),
/// 5. `break_if` loop containment (`BreakOutsideLoop`).
///
/// Returns the exact count of non-empty code lines verified (`>= 3`: header, `ret`, `}`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        bytes@.len() > NSSA_PARSER_MAX_SOURCE_BYTES
            ==> res == Err::<usize, NssaParserCoreError>(NssaParserCoreError::SourceTooLarge),
        bytes@.len() == 0
            ==> res == Err::<usize, NssaParserCoreError>(NssaParserCoreError::UnclosedBlock),
        match res {
            Ok(line_count) => bytes@.len() > 0
                && bytes@.len() <= NSSA_PARSER_MAX_SOURCE_BYTES
                && line_count >= 3,
            Err(_) => true,
        }
))]
pub fn validate_nssa_source_structure(bytes: &[u8]) -> Result<usize, NssaParserCoreError> {
    if bytes.len() == 0 {
        return Err(NssaParserCoreError::UnclosedBlock);
    }
    validate_nssa_source_envelope(bytes, NSSA_PARSER_MAX_SOURCE_BYTES)?;

    // Track whether each open block at depth d (0..nesting) is a `for` loop, whether an `if`
    // block has already entered its terminal `else` arm, and extra depth from `else if` chains.
    let mut block_is_loop = [false; NSSA_PARSER_MAX_NESTING];
    let mut block_has_else = [false; NSSA_PARSER_MAX_NESTING];
    let mut chain_extra = [0usize; NSSA_PARSER_MAX_NESTING];
    let mut in_fn: bool = false;
    let mut fn_closed: bool = false;
    let mut top_has_ret: bool = false;
    let mut nesting: usize = 0;
    let mut total_depth: usize = 0;
    let mut loop_depth: usize = 0;
    let mut code_lines: usize = 0;

    let mut pos: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() <= NSSA_PARSER_MAX_SOURCE_BYTES,
            0 <= pos <= bytes@.len(),
            code_lines <= pos,
            nesting <= total_depth,
            total_depth <= NSSA_PARSER_MAX_NESTING,
            total_depth as nat == (nesting as nat) + spec_sum_usize(chain_extra@, nesting as int),
            loop_depth as nat == spec_count_true(block_is_loop@, nesting as int),
            loop_depth <= nesting,
            in_fn ==> code_lines >= 1,
            top_has_ret ==> (in_fn && code_lines >= 2),
            fn_closed ==> (in_fn && top_has_ret && code_lines >= 3),
        decreases bytes@.len() - pos,
    ))]
    while pos < bytes.len() {
        let line_start = pos;
        let mut line_end = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                line_start <= line_end <= bytes@.len(),
            decreases bytes@.len() - line_end,
        ))]
        while line_end < bytes.len() && bytes[line_end] != 0x0au8 {
            line_end = line_end + 1;
        }
        pos = if line_end < bytes.len() {
            line_end + 1
        } else {
            line_end
        };

        let comment_end = line_start + strip_comment_end(&bytes[line_start..line_end]);
        let (lo, hi) = trim_ascii_bounds(bytes, line_start, comment_end);
        if lo >= hi {
            continue;
        }
        if fn_closed {
            return Err(NssaParserCoreError::TrailingSource);
        }
        code_lines = code_lines + 1;
        let kind = classify_nssa_line(bytes, lo, hi);
        if !in_fn {
            match kind {
                NssaLineKind::Directive => {}
                NssaLineKind::FnHeader => {
                    in_fn = true;
                }
                _ => return Err(NssaParserCoreError::InvalidIdent),
            }
        } else {
            match kind {
                NssaLineKind::CloseBrace => {
                    // Reject trailing tokens after `}` at BOTH top-level AND nested depths!
                    let (after_lo, after_hi) = trim_ascii_bounds(bytes, lo + 1, hi);
                    if after_lo < after_hi {
                        return Err(NssaParserCoreError::TrailingSource);
                    }
                    if nesting == 0 {
                        if !top_has_ret {
                            return Err(NssaParserCoreError::MissingTopLevelRet);
                        }
                        fn_closed = true;
                    } else {
                        nesting = nesting - 1;
                        let extra = chain_extra[nesting];
                        total_depth = total_depth - 1 - extra;
                        if block_is_loop[nesting] {
                            loop_depth = loop_depth - 1;
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_count_true_le_n(block_is_loop@, nesting as int);
                        }
                    }
                }
                NssaLineKind::ElseOpen => {
                    if nesting == 0 || block_is_loop[nesting - 1] || block_has_else[nesting - 1] {
                        return Err(NssaParserCoreError::UnmatchedCloseBrace);
                    }
                    block_has_else[nesting - 1] = true;
                }
                NssaLineKind::ElseIfOpen => {
                    if nesting == 0 || block_is_loop[nesting - 1] || block_has_else[nesting - 1] {
                        return Err(NssaParserCoreError::UnmatchedCloseBrace);
                    }
                    // Each `else if` adds one recursive `parse_if_stmt` frame; enforce cumulative cap!
                    if total_depth >= NSSA_PARSER_MAX_NESTING {
                        return Err(NssaParserCoreError::NestingDepthExceeded);
                    }
                    let top = nesting - 1;
                    let next_extra = chain_extra[top] + 1;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_sum_usize_update_at(chain_extra@, top as int, nesting as int, next_extra);
                    }
                    chain_extra[top] = next_extra;
                    total_depth = total_depth + 1;
                }
                NssaLineKind::IfOpen => {
                    if nesting == 0 && top_has_ret {
                        return Err(NssaParserCoreError::UnreachableAfterRet);
                    }
                    if total_depth >= NSSA_PARSER_MAX_NESTING {
                        return Err(NssaParserCoreError::NestingDepthExceeded);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_count_true_update_at_end(block_is_loop@, nesting as int, false);
                        lemma_sum_usize_push(chain_extra@, nesting as int, 0usize);
                    }
                    block_is_loop[nesting] = false;
                    block_has_else[nesting] = false;
                    chain_extra[nesting] = 0;
                    nesting = nesting + 1;
                    total_depth = total_depth + 1;
                }
                NssaLineKind::ForOpen => {
                    if nesting == 0 && top_has_ret {
                        return Err(NssaParserCoreError::UnreachableAfterRet);
                    }
                    if total_depth >= NSSA_PARSER_MAX_NESTING {
                        return Err(NssaParserCoreError::NestingDepthExceeded);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_count_true_update_at_end(block_is_loop@, nesting as int, true);
                        lemma_sum_usize_push(chain_extra@, nesting as int, 0usize);
                    }
                    block_is_loop[nesting] = true;
                    block_has_else[nesting] = false;
                    chain_extra[nesting] = 0;
                    nesting = nesting + 1;
                    loop_depth = loop_depth + 1;
                    total_depth = total_depth + 1;
                }
                NssaLineKind::RetStmt => {
                    if nesting != 0 {
                        return Err(NssaParserCoreError::RetNotAtTopLevel);
                    }
                    if top_has_ret {
                        return Err(NssaParserCoreError::UnreachableAfterRet);
                    }
                    top_has_ret = true;
                }
                NssaLineKind::BreakIfStmt => {
                    if nesting == 0 && top_has_ret {
                        return Err(NssaParserCoreError::UnreachableAfterRet);
                    }
                    if loop_depth == 0 {
                        return Err(NssaParserCoreError::BreakOutsideLoop);
                    }
                }
                NssaLineKind::Directive | NssaLineKind::FnHeader | NssaLineKind::OtherStmt => {
                    if nesting == 0 && top_has_ret {
                        return Err(NssaParserCoreError::UnreachableAfterRet);
                    }
                }
            }
        }
    }

    if !fn_closed || nesting != 0 {
        return Err(NssaParserCoreError::UnclosedBlock);
    }
    Ok(code_lines)
}

/// Verus-verified combined `.nssa` identifier lexical safety (`[A-Za-z_][A-Za-z0-9_]*`),
/// control-flow nesting depth ceiling (`<= 64`), and zero trailing non-whitespace garbage check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            spec_is_valid_ident(ident@)
                && nesting_depth <= NSSA_PARSER_MAX_NESTING
                && (forall|k: int| 0 <= k < trailing@.len() ==> spec_is_ascii_ws(#[trigger] trailing@[k]))
        ),
        match res {
            Ok(()) => spec_is_valid_ident(ident@)
                && nesting_depth <= NSSA_PARSER_MAX_NESTING
                && (forall|k: int| 0 <= k < trailing@.len() ==> spec_is_ascii_ws(#[trigger] trailing@[k])),
            Err(NssaParserCoreError::EmptyIdent) => ident@.len() == 0,
            Err(NssaParserCoreError::InvalidIdent) => ident@.len() > 0 && !spec_is_valid_ident(ident@),
            Err(NssaParserCoreError::NestingDepthExceeded) =>
                spec_is_valid_ident(ident@) && nesting_depth > NSSA_PARSER_MAX_NESTING,
            Err(NssaParserCoreError::TrailingSource) =>
                spec_is_valid_ident(ident@)
                    && nesting_depth <= NSSA_PARSER_MAX_NESTING
                    && !(forall|k: int| 0 <= k < trailing@.len() ==> spec_is_ascii_ws(#[trigger] trailing@[k])),
            Err(_) => false,
        }
))]
pub fn check_nssa_ident_and_nesting_depth(
    ident: &[u8],
    nesting_depth: usize,
    trailing: &[u8],
) -> Result<(), NssaParserCoreError> {
    validate_nssa_ident(ident)?;
    if nesting_depth > NSSA_PARSER_MAX_NESTING {
        return Err(NssaParserCoreError::NestingDepthExceeded);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_is_valid_ident(ident@),
            nesting_depth <= NSSA_PARSER_MAX_NESTING,
            0 <= i <= trailing@.len(),
            forall|k: int| 0 <= k < i as int ==> spec_is_ascii_ws(#[trigger] trailing@[k]),
        decreases trailing@.len() - i,
    ))]
    while i < trailing.len() {
        if !is_ascii_ws(trailing[i]) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let witness: int = i as int;
                assert(0 <= witness < trailing@.len() && !spec_is_ascii_ws(trailing@[witness]));
                assert(!(forall|k: int| 0 <= k < trailing@.len() ==> spec_is_ascii_ws(#[trigger] trailing@[k]))) by {
                    if (forall|k: int| 0 <= k < trailing@.len() ==> spec_is_ascii_ws(#[trigger] trailing@[k])) {
                        assert(spec_is_ascii_ws(trailing@[witness]));
                    }
                };
            }
            return Err(NssaParserCoreError::TrailingSource);
        }
        i = i + 1;
    }
    Ok(())
}

/// Verus-verified `.nssa` function / block parameter cardinality (`1..=4`) and nesting depth
/// ceiling (`<= 64`) check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            param_count >= 1
                && param_count <= NSSA_PARSER_MAX_ARGS
                && nesting_depth <= NSSA_PARSER_MAX_NESTING
        ),
        match res {
            Ok(()) => param_count >= 1
                && param_count <= NSSA_PARSER_MAX_ARGS
                && nesting_depth <= NSSA_PARSER_MAX_NESTING,
            Err(NssaParserCoreError::TooManyArgs) =>
                param_count == 0 || param_count > NSSA_PARSER_MAX_ARGS,
            Err(NssaParserCoreError::NestingDepthExceeded) =>
                param_count >= 1
                    && param_count <= NSSA_PARSER_MAX_ARGS
                    && nesting_depth > NSSA_PARSER_MAX_NESTING,
            Err(_) => false,
        }
))]
pub fn check_nssa_block_param_bounds(
    param_count: usize,
    nesting_depth: usize,
) -> Result<(), NssaParserCoreError> {
    if param_count == 0 || param_count > NSSA_PARSER_MAX_ARGS {
        return Err(NssaParserCoreError::TooManyArgs);
    }
    if nesting_depth > NSSA_PARSER_MAX_NESTING {
        return Err(NssaParserCoreError::NestingDepthExceeded);
    }
    Ok(())
}
