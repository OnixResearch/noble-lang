#![forbid(unsafe_code)]
//! Shared Rust and Lean comment/non-code strippers and byte-preserving maskers.
//!
//! Consolidates comment and string/literal masking across `lap_constructor_audit`,
//! `lean_dup_check`, `route_coverage`, `proof_attachment_gate`, and `full_parser_refinement`.

/// Language comment and literal syntax handled by [`strip_comments`] and [`mask_noncode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommentSyntax {
    /// Rust `//` line comments, nested `/* ... */` block comments, char/byte-char literals,
    /// and raw/byte-raw/C-raw string literals.
    Rust,
    /// Lean `--` line comments, nested `/- ... -/` block comments, char literals, `r#"..."#`
    /// raw strings, guillemet identifiers `«...»`, and interpolated strings (`s!"..."`, `m!"..."`).
    Lean,
}

/// How string, raw-string, and character literals are handled by [`strip_comments`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringMaskMode {
    /// Leave literal contents untouched (while stripping comments outside literals and inside
    /// Lean `{...}` interpolation expressions, and skipping comment tokens inside literals).
    Preserve,
    /// Replace literal contents with spaces (preserving `\n`) while keeping outer delimiters
    /// and keeping live Lean `{...}` interpolation expressions unmasked.
    MaskKeepQuotes,
    /// Replace entire string/raw-string/char literals (and Lean guillemet identifiers) with
    /// spaces (preserving `\n`), while keeping live Lean `{...}` interpolation expressions
    /// unmasked and recursively processed.
    MaskAll,
}

struct RawStringSpan {
    open_quote: usize,
    close_quote: Option<usize>,
    end: usize,
}

fn syntax_delims(syntax: CommentSyntax) -> ([u8; 2], [u8; 2], [u8; 2]) {
    match syntax {
        CommentSyntax::Rust => (*b"//", *b"/*", *b"*/"),
        CommentSyntax::Lean => (*b"--", *b"/-", *b"-/"),
    }
}

fn mask_range(out: &mut Vec<u8>, bytes: &[u8]) {
    for &b in bytes {
        out.push(if b == b'\n' { b'\n' } else { b' ' });
    }
}

fn is_ascii_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn has_preceding_ident_char(src: &str, start: usize) -> bool {
    if start == 0 || !src.is_char_boundary(start) {
        return false;
    }
    let prev = src.as_bytes()[start - 1];
    if prev.is_ascii() {
        is_ascii_ident_byte(prev)
    } else {
        src[..start]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_alphanumeric() || c == '_')
    }
}

fn is_rust_byte_prefix(src: &str, start: usize) -> bool {
    let b = src.as_bytes();
    start >= 1 && b[start - 1] == b'b' && !has_preceding_ident_char(src, start - 1)
}

fn skip_line_comment(b: &[u8], mut i: usize) -> usize {
    let n = b.len();
    while i < n && b[i] != b'\n' {
        i += 1;
    }
    i
}

fn skip_nested_block_comment(b: &[u8], mut i: usize, open: [u8; 2], close: [u8; 2]) -> usize {
    let n = b.len();
    i += 2;
    let mut depth = 1usize;
    while i < n && depth > 0 {
        if b[i] == open[0] && i + 1 < n && b[i + 1] == open[1] {
            depth += 1;
            i += 2;
        } else if b[i] == close[0] && i + 1 < n && b[i + 1] == close[1] {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}

fn scan_raw_string(src: &str, start: usize, allow_byte_prefix: bool) -> Option<RawStringSpan> {
    let b = src.as_bytes();
    let n = b.len();
    let mut k = if b[start] == b'r' {
        start + 1
    } else if allow_byte_prefix
        && (b[start] == b'b' || b[start] == b'c')
        && start + 1 < n
        && b[start + 1] == b'r'
    {
        start + 2
    } else {
        return None;
    };
    if has_preceding_ident_char(src, start) {
        return None;
    }
    let mut hashes = 0usize;
    while k < n && b[k] == b'#' {
        hashes += 1;
        k += 1;
    }
    // Lean 4 raw string literals always require at least one `#` (`r#"..."#`).
    if !allow_byte_prefix && hashes == 0 {
        return None;
    }
    if k >= n || b[k] != b'"' {
        return None;
    }
    let open_quote = k;
    k += 1;
    while k < n {
        if b[k] == b'"' {
            let mut matched = 0usize;
            while matched < hashes && k + 1 + matched < n && b[k + 1 + matched] == b'#' {
                matched += 1;
            }
            if matched == hashes {
                return Some(RawStringSpan {
                    open_quote,
                    close_quote: Some(k),
                    end: k + 1 + matched,
                });
            }
        }
        k += 1;
    }
    Some(RawStringSpan {
        open_quote,
        close_quote: None,
        end: n,
    })
}

fn scan_char_literal_end(src: &str, start: usize, allow_byte_prefix: bool) -> Option<usize> {
    let b = src.as_bytes();
    let n = b.len();
    if b[start] != b'\'' {
        return None;
    }
    if has_preceding_ident_char(src, start)
        && !(allow_byte_prefix && is_rust_byte_prefix(src, start))
    {
        return None;
    }
    let mut k = start + 1;
    if k < n && b[k] == b'\\' {
        k += 1;
        if k >= n || b[k] == b'\n' {
            return None;
        }
        // Consume the first escaped byte unconditionally so `'\''` and `'\\'`
        // do not terminate early on the escaped delimiter itself.
        k += 1;
        let mut steps = 1usize;
        while k < n && b[k] != b'\n' && b[k] != b'\'' && steps < 12 {
            k += 1;
            steps += 1;
        }
        if k < n && b[k] == b'\'' {
            return Some(k + 1);
        }
    } else if k < n && b[k] != b'\n' && b[k] != b'\'' {
        let len = src[k..].chars().next().map_or(0, char::len_utf8);
        if len > 0 && k + len < n && b[k + len] == b'\'' {
            return Some(k + len + 1);
        }
    }
    None
}

fn skip_regular_string(b: &[u8], start: usize) -> (bool, usize) {
    let n = b.len();
    let mut i = start + 1;
    while i < n {
        if b[i] == b'\\' {
            i = (i + 2).min(n);
            continue;
        }
        if b[i] == b'"' {
            return (true, i + 1);
        }
        i += 1;
    }
    (false, n)
}

fn skip_lean_guillemet(b: &[u8], start: usize) -> usize {
    let n = b.len();
    let mut i = start + 2;
    let mut closed = false;
    while i + 1 < n {
        if b[i] == 0xC2 && b[i + 1] == 0xBB {
            i += 2;
            closed = true;
            break;
        }
        i += 1;
    }
    if !closed {
        i = n;
    }
    i
}

fn emit_raw_string(
    out: &mut Vec<u8>,
    b: &[u8],
    start: usize,
    span: RawStringSpan,
    mode: StringMaskMode,
) {
    match mode {
        StringMaskMode::Preserve => out.extend_from_slice(&b[start..span.end]),
        StringMaskMode::MaskKeepQuotes => {
            out.extend_from_slice(&b[start..=span.open_quote]);
            let interior_end = span.close_quote.unwrap_or(span.end);
            mask_range(out, &b[span.open_quote + 1..interior_end]);
            if let Some(close_quote) = span.close_quote {
                out.extend_from_slice(&b[close_quote..span.end]);
            }
        }
        StringMaskMode::MaskAll => mask_range(out, &b[start..span.end]),
    }
}

fn emit_regular_string(
    out: &mut Vec<u8>,
    b: &[u8],
    start: usize,
    closed: bool,
    end: usize,
    mode: StringMaskMode,
) {
    match mode {
        StringMaskMode::Preserve => out.extend_from_slice(&b[start..end]),
        StringMaskMode::MaskKeepQuotes => {
            out.push(b'"');
            let interior_end = if closed { end - 1 } else { end };
            mask_range(out, &b[start + 1..interior_end]);
            if closed {
                out.push(b'"');
            }
        }
        StringMaskMode::MaskAll => mask_range(out, &b[start..end]),
    }
}

fn emit_char_literal(out: &mut Vec<u8>, b: &[u8], start: usize, end: usize, mode: StringMaskMode) {
    match mode {
        StringMaskMode::Preserve => out.extend_from_slice(&b[start..end]),
        StringMaskMode::MaskKeepQuotes => {
            out.push(b'\'');
            mask_range(out, &b[start + 1..end - 1]);
            out.push(b'\'');
        }
        StringMaskMode::MaskAll => mask_range(out, &b[start..end]),
    }
}

/// Strip line and nested block comments for `syntax` while handling strings, raw strings,
/// character literals, Lean guillemets, and Lean interpolated strings, preserving exact byte
/// offsets and newline positions.
pub fn strip_comments(src: &str, syntax: CommentSyntax, strings: StringMaskMode) -> String {
    let (line_delim, block_open, block_close) = syntax_delims(syntax);
    let is_lean = syntax == CommentSyntax::Lean;
    let b = src.as_bytes();
    let n = b.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    let mut in_interp = false;
    let mut interp_depths: Vec<usize> = Vec::new();

    while i < n {
        if in_interp {
            if b[i] == b'\\' {
                let next = (i + 2).min(n);
                match strings {
                    StringMaskMode::Preserve => out.extend_from_slice(&b[i..next]),
                    StringMaskMode::MaskKeepQuotes | StringMaskMode::MaskAll => {
                        mask_range(&mut out, &b[i..next]);
                    }
                }
                i = next;
            } else if b[i] == b'"' {
                out.push(if strings == StringMaskMode::MaskAll {
                    b' '
                } else {
                    b'"'
                });
                i += 1;
                in_interp = false;
            } else if b[i] == b'{' {
                out.push(b'{');
                i += 1;
                interp_depths.push(0);
                in_interp = false;
            } else {
                match strings {
                    StringMaskMode::Preserve => out.push(b[i]),
                    StringMaskMode::MaskKeepQuotes | StringMaskMode::MaskAll => {
                        out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                    }
                }
                i += 1;
            }
            continue;
        }

        if b[i] == block_open[0] && i + 1 < n && b[i + 1] == block_open[1] {
            let end = skip_nested_block_comment(b, i, block_open, block_close);
            mask_range(&mut out, &b[i..end]);
            i = end;
            continue;
        }
        if b[i] == line_delim[0] && i + 1 < n && b[i + 1] == line_delim[1] {
            let end = skip_line_comment(b, i);
            mask_range(&mut out, &b[i..end]);
            i = end;
            continue;
        }
        if let Some(span) = scan_raw_string(src, i, !is_lean) {
            let end = span.end;
            emit_raw_string(&mut out, b, i, span, strings);
            i = end;
            continue;
        }
        if is_lean && b[i] == 0xC2 && i + 1 < n && b[i + 1] == 0xAB {
            let end = skip_lean_guillemet(b, i);
            match strings {
                StringMaskMode::Preserve | StringMaskMode::MaskKeepQuotes => {
                    out.extend_from_slice(&b[i..end]);
                }
                StringMaskMode::MaskAll => mask_range(&mut out, &b[i..end]),
            }
            i = end;
            continue;
        }
        if b[i] == b'"' {
            if is_lean && i >= 1 && b[i - 1] == b'!' {
                out.push(if strings == StringMaskMode::MaskAll {
                    b' '
                } else {
                    b'"'
                });
                i += 1;
                in_interp = true;
            } else {
                let (closed, end) = skip_regular_string(b, i);
                emit_regular_string(&mut out, b, i, closed, end, strings);
                i = end;
            }
            continue;
        }
        if let Some(end) = scan_char_literal_end(src, i, !is_lean) {
            emit_char_literal(&mut out, b, i, end, strings);
            i = end;
            continue;
        }
        if !interp_depths.is_empty() {
            if b[i] == b'{' {
                if let Some(depth) = interp_depths.last_mut() {
                    *depth += 1;
                }
                out.push(b'{');
                i += 1;
                continue;
            }
            if b[i] == b'}' {
                if let Some(depth) = interp_depths.last_mut() {
                    if *depth > 0 {
                        *depth -= 1;
                    } else {
                        interp_depths.pop();
                        in_interp = true;
                    }
                }
                out.push(b'}');
                i += 1;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }

    String::from_utf8(out)
        .unwrap_or_else(|err| String::from_utf8_lossy(err.as_bytes()).into_owned())
}

/// Replace comments, string/raw-string/char literals (and Lean guillemet identifiers)
/// with spaces while preserving byte length and newlines so byte offsets remain aligned.
/// For Lean interpolated strings (`s!"..."`, `m!"..."`), `{...}` interpolation expressions
/// remain live Lean code and are recursively scanned.
pub fn mask_noncode(src: &str, syntax: CommentSyntax) -> String {
    strip_comments(src, syntax, StringMaskMode::MaskAll)
}

/// Replace Rust comments and string/char/raw-string literal bytes with spaces,
/// preserving byte length and newlines.
pub fn mask_rust_noncode(src: &str) -> String {
    mask_noncode(src, CommentSyntax::Rust)
}

/// Replace Lean comments, string/raw-string literals, character literals, and
/// guillemet identifiers with spaces while preserving byte length and keeping
/// live `{...}` interpolation expressions unmasked.
pub fn mask_lean_noncode(src: &str) -> String {
    mask_noncode(src, CommentSyntax::Lean)
}
