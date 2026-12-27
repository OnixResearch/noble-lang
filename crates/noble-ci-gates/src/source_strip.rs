#![forbid(unsafe_code)]
//! Shared Rust and Lean comment/non-code strippers and byte-preserving maskers.
//!
//! Consolidates comment and string/literal masking across `lap_constructor_audit`,
//! `lean_dup_check`, `route_coverage`, `proof_attachment_gate`, and `full_parser_refinement`.

/// Language comment syntax handled by [`strip_comments`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommentSyntax {
    /// Rust `//` line comments and nested `/* ... */` block comments.
    Rust,
    /// Lean `--` line comments and nested `/- ... -/` block comments.
    Lean,
}

/// How double-quoted string literals are handled by [`strip_comments`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringMaskMode {
    /// Leave string literal contents untouched (while still ignoring comment tokens inside them).
    Preserve,
    /// Replace string literal contents with spaces (preserving `\n`) and keep the `"` delimiters.
    MaskKeepQuotes,
    /// Replace the entire string literal including `"` delimiters with spaces (preserving `\n`).
    MaskAll,
}

fn syntax_delims(syntax: CommentSyntax) -> ([u8; 2], [u8; 2], [u8; 2]) {
    match syntax {
        CommentSyntax::Rust => (*b"//", *b"/*", *b"*/"),
        CommentSyntax::Lean => (*b"--", *b"/-", *b"-/"),
    }
}

fn push_utf8_char(src: &str, i: usize, out: &mut String) -> usize {
    let ch = src[i..].chars().next().unwrap_or(' ');
    out.push(ch);
    i + ch.len_utf8()
}

/// Strip line and nested block comments for `syntax`, preserving newline positions so line numbers
/// remain exact.
pub fn strip_comments(src: &str, syntax: CommentSyntax, strings: StringMaskMode) -> String {
    let (line_delim, block_open, block_close) = syntax_delims(syntax);
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;

    while i < len {
        let b = bytes[i];
        let next = if i + 1 < len {
            Some(bytes[i + 1])
        } else {
            None
        };
        if block_depth > 0 {
            if b == block_open[0] && next == Some(block_open[1]) {
                block_depth += 1;
                out.push_str("  ");
                i += 2;
            } else if b == block_close[0] && next == Some(block_close[1]) {
                block_depth -= 1;
                out.push_str("  ");
                i += 2;
            } else {
                out.push(if b == b'\n' { '\n' } else { ' ' });
                i += 1;
            }
            continue;
        }
        if in_string {
            if b == b'\\' && next.is_some() {
                let nb = bytes[i + 1];
                match strings {
                    StringMaskMode::Preserve => {
                        out.push('\\');
                        if nb.is_ascii() {
                            out.push(char::from(nb));
                            i += 2;
                        } else {
                            i = push_utf8_char(src, i + 1, &mut out);
                        }
                    }
                    StringMaskMode::MaskKeepQuotes | StringMaskMode::MaskAll => {
                        out.push(' ');
                        out.push(if nb == b'\n' { '\n' } else { ' ' });
                        i += 2;
                    }
                }
            } else if b == b'"' {
                in_string = false;
                out.push(if strings == StringMaskMode::MaskAll {
                    ' '
                } else {
                    '"'
                });
                i += 1;
            } else if strings == StringMaskMode::Preserve {
                if b.is_ascii() {
                    out.push(char::from(b));
                    i += 1;
                } else {
                    i = push_utf8_char(src, i, &mut out);
                }
            } else {
                out.push(if b == b'\n' { '\n' } else { ' ' });
                i += 1;
            }
            continue;
        }
        if b == block_open[0] && next == Some(block_open[1]) {
            block_depth = 1;
            out.push_str("  ");
            i += 2;
        } else if b == line_delim[0] && next == Some(line_delim[1]) {
            while i < len && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
        } else if b == b'"' {
            in_string = true;
            out.push(if strings == StringMaskMode::MaskAll {
                ' '
            } else {
                '"'
            });
            i += 1;
        } else if b.is_ascii() {
            out.push(char::from(b));
            i += 1;
        } else {
            i = push_utf8_char(src, i, &mut out);
        }
    }
    out
}

fn mask_range(out: &mut Vec<u8>, bytes: &[u8]) {
    for &b in bytes {
        out.push(if b == b'\n' { b'\n' } else { b' ' });
    }
}

fn is_ascii_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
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

fn scan_raw_string_end(b: &[u8], start: usize, allow_byte_prefix: bool) -> Option<usize> {
    let n = b.len();
    if start > 0 && is_ascii_ident_byte(b[start - 1]) {
        return None;
    }
    let mut k = if b[start] == b'r' {
        start + 1
    } else if allow_byte_prefix && b[start] == b'b' && start + 1 < n && b[start + 1] == b'r' {
        start + 2
    } else {
        return None;
    };
    let mut hashes = 0usize;
    while k < n && b[k] == b'#' {
        hashes += 1;
        k += 1;
    }
    if k >= n || b[k] != b'"' {
        return None;
    }
    k += 1;
    while k < n {
        if b[k] == b'"' {
            let mut matched = 0usize;
            while matched < hashes && k + 1 + matched < n && b[k + 1 + matched] == b'#' {
                matched += 1;
            }
            if matched == hashes {
                return Some(k + 1 + matched);
            }
        }
        k += 1;
    }
    Some(n)
}

fn scan_char_literal_end(src: &str, start: usize) -> Option<usize> {
    let b = src.as_bytes();
    let n = b.len();
    if b[start] != b'\'' || (start > 0 && is_ascii_ident_byte(b[start - 1])) {
        return None;
    }
    let mut k = start + 1;
    if k < n && b[k] == b'\\' {
        k += 1;
        let mut steps = 0usize;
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

fn skip_lean_string(b: &[u8], mut i: usize, interpolated: bool) -> usize {
    let n = b.len();
    i += 1;
    while i < n {
        if b[i] == b'\\' {
            i = (i + 2).min(n);
            continue;
        }
        if b[i] == b'"' {
            return i + 1;
        }
        if interpolated && b[i] == b'{' {
            i = skip_lean_expr(b, i + 1);
            continue;
        }
        i += 1;
    }
    n
}

fn skip_lean_expr(b: &[u8], mut i: usize) -> usize {
    let n = b.len();
    let mut depth = 1usize;
    while i < n && depth > 0 {
        match b[i] {
            b'{' => {
                depth += 1;
                i += 1;
            }
            b'}' => {
                depth -= 1;
                i += 1;
            }
            b'/' if i + 1 < n && b[i + 1] == b'-' => {
                i = skip_nested_block_comment(b, i, *b"/-", *b"-/");
            }
            b'-' if i + 1 < n && b[i + 1] == b'-' => {
                i = skip_line_comment(b, i);
            }
            b'"' => {
                let interpolated = i >= 2 && b[i - 1] == b'!' && is_ascii_ident_byte(b[i - 2]);
                i = skip_lean_string(b, i, interpolated);
            }
            _ => i += 1,
        }
    }
    i
}

/// Replace comments, string/raw-string/char literals (and Lean guillemet identifiers)
/// with spaces while preserving byte length and newlines so byte offsets remain aligned.
pub fn mask_noncode(src: &str, syntax: CommentSyntax) -> String {
    let (line_delim, block_open, block_close) = syntax_delims(syntax);
    let is_lean = syntax == CommentSyntax::Lean;
    let b = src.as_bytes();
    let n = b.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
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
        if let Some(end) = scan_raw_string_end(b, i, !is_lean) {
            mask_range(&mut out, &b[i..end]);
            i = end;
            continue;
        }
        if is_lean && b[i] == 0xC2 && i + 1 < n && b[i + 1] == 0xAB {
            let start = i;
            i += 2;
            while i + 1 < n {
                if b[i] == 0xC2 && b[i + 1] == 0xBB {
                    i += 2;
                    break;
                }
                i += 1;
            }
            mask_range(&mut out, &b[start..i]);
            continue;
        }
        if b[i] == b'"' {
            let interpolated =
                is_lean && i >= 2 && b[i - 1] == b'!' && is_ascii_ident_byte(b[i - 2]);
            let end = skip_lean_string(b, i, interpolated);
            mask_range(&mut out, &b[i..end]);
            i = end;
            continue;
        }
        if let Some(end) = scan_char_literal_end(src, i) {
            mask_range(&mut out, &b[i..end]);
            i = end;
            continue;
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_default()
}

/// Replace Rust comments and string/char/raw-string literal bytes with spaces,
/// preserving byte length and newlines.
pub fn mask_rust_noncode(src: &str) -> String {
    mask_noncode(src, CommentSyntax::Rust)
}

/// Replace Lean comments, string/raw-string literals, character literals, and
/// guillemet identifiers with spaces while preserving byte length.
pub fn mask_lean_noncode(src: &str) -> String {
    mask_noncode(src, CommentSyntax::Lean)
}
