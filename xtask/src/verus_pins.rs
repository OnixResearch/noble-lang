#![forbid(unsafe_code)]
//! Pin and check the reviewed Verus properties of `noble-pcc-core` and `noble-pcc-elf-core`.
//!
//! Pure-Rust port of `scripts/verus-reviewed-properties.py` with bit-for-bit parity on
//! `scripts/verus-reviewed-properties.json` (`SCHEMA = "noble-verus-reviewed-properties/v1"`).
//!
//! Independently pins:
//!   1. Every named production obligation's contract surface (signature, attributes,
//!      and inline `requires`/`ensures`/`decreases`/`invariant`/`recommends` clauses),
//!   2. Every production `spec fn` definition (attributes + signature + full body), and
//!   3. Every production `pub const` declaration (attributes + type + value).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use serde_json::{json, Map, Value};

use crate::util;
use crate::verify_verus::REQUIRED_FUNCS;

pub const SCHEMA: &str = "noble-verus-reviewed-properties/v1";
pub const DEFAULT_PINS_REL_PATH: &str = "scripts/verus-reviewed-properties.json";
pub const CLAUSE_KEYWORDS: &[&str] = &[
    "requires",
    "ensures",
    "decreases",
    "invariant",
    "recommends",
];
pub const POLICY_TEXT: &str =
    "Reviewed Verus contract surface, spec-function bodies, and security constants for \
     noble-pcc-core and noble-pcc-elf-core. Any drift in a function contract, spec fn body, \
     or pub const value is a review event and fails closed until deliberately re-reviewed \
     and re-pinned.";

pub const EXIT_ROSTER_INCOMPLETE: i32 = 10;
pub const EXIT_ROSTER_UNEXPECTED: i32 = 11;
pub const EXIT_PROPERTY_DRIFT: i32 = 12;
pub const EXIT_UNEXTRACTABLE: i32 = 13;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PinCheckMatch {
    pub reviewed_functions: usize,
    pub reviewed_spec_fns: usize,
    pub reviewed_consts: usize,
    pub pins_sha256: String,
}

#[derive(Debug, Clone)]
pub enum PinCheckOutcome {
    Match(PinCheckMatch),
    RosterIncomplete(Value),
    RosterUnexpected(Value),
    PropertyDrift(Value),
    Unextractable(Value),
}

impl PinCheckOutcome {
    pub fn exit_code(&self) -> i32 {
        match self {
            Self::Match(_) => 0,
            Self::RosterIncomplete(_) => EXIT_ROSTER_INCOMPLETE,
            Self::RosterUnexpected(_) => EXIT_ROSTER_UNEXPECTED,
            Self::PropertyDrift(_) => EXIT_PROPERTY_DRIFT,
            Self::Unextractable(_) => EXIT_UNEXTRACTABLE,
        }
    }

    pub fn to_json_value(&self) -> Value {
        match self {
            Self::Match(m) => json!({
                "status": "match",
                "reviewed_functions": m.reviewed_functions,
                "reviewed_spec_fns": m.reviewed_spec_fns,
                "reviewed_consts": m.reviewed_consts,
                "pins_sha256": m.pins_sha256,
            }),
            Self::RosterIncomplete(v)
            | Self::RosterUnexpected(v)
            | Self::PropertyDrift(v)
            | Self::Unextractable(v) => v.clone(),
        }
    }
}

pub(crate) fn is_ident_cont(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

pub(crate) fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn match_raw_string(chars: &[char], i: usize) -> Option<(usize, usize)> {
    let n = chars.len();
    if i > 0 && is_ident_cont(chars[i - 1]) {
        return None;
    }
    let prefix_len = if chars[i] == 'r' {
        1
    } else if (chars[i] == 'b' || chars[i] == 'c') && i + 1 < n && chars[i + 1] == 'r' {
        2
    } else {
        return None;
    };
    let mut j = i + prefix_len;
    let mut hashes = 0usize;
    while j < n && chars[j] == '#' {
        hashes += 1;
        j += 1;
    }
    if j >= n || chars[j] != '"' {
        return None;
    }
    j += 1;
    // Search for `"` followed by `hashes` `#` characters.
    let mut k = j;
    while k < n {
        if chars[k] == '"' {
            if k + 1 + hashes <= n && chars[k + 1..k + 1 + hashes].iter().all(|&c| c == '#') {
                return Some((prefix_len, k + 1 + hashes));
            }
        }
        k += 1;
    }
    Some((prefix_len, n))
}

fn match_char_literal(chars: &[char], i: usize) -> Option<usize> {
    let n = chars.len();
    if i >= n || chars[i] != '\'' || i + 1 >= n {
        return None;
    }
    let c1 = chars[i + 1];
    if c1 != '\\' {
        if c1 == '\'' || c1 == '\r' || c1 == '\n' {
            return None;
        }
        if i + 2 < n && chars[i + 2] == '\'' {
            return Some(i + 3);
        }
        return None;
    }
    if i + 2 >= n {
        return None;
    }
    match chars[i + 2] {
        '\'' | '"' | '\\' | 'n' | 'r' | 't' | '0' => {
            if i + 3 < n && chars[i + 3] == '\'' {
                Some(i + 4)
            } else {
                None
            }
        }
        'x' => {
            if i + 5 < n
                && chars[i + 3].is_ascii_hexdigit()
                && chars[i + 4].is_ascii_hexdigit()
                && chars[i + 5] == '\''
            {
                Some(i + 6)
            } else {
                None
            }
        }
        'u' => {
            if i + 3 >= n || chars[i + 3] != '{' {
                return None;
            }
            let mut j = i + 4;
            let mut count = 0usize;
            while j < n && count < 6 && (chars[j].is_ascii_hexdigit() || chars[j] == '_') {
                j += 1;
                count += 1;
            }
            if count >= 1 && j + 1 < n && chars[j] == '}' && chars[j + 1] == '\'' {
                Some(j + 2)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn push_blank_preserving_newlines(out: &mut Vec<char>, slice: &[char]) {
    for &ch in slice {
        out.push(if ch == '\n' { '\n' } else { ' ' });
    }
}

/// Rust-aware comment (nested `/* ... */` and `//`) and string/char lexer.
///
/// Always preserves exact character count (`out.len() == chars.len()`) and newline
/// positions so char offsets map 1-for-1 back to `text`.
/// Never treats Rust lifetimes (`'a`, `'static`, `'_`, `'label:`) as quoted strings.
fn lex_rust_chars(chars: &[char], blank_strings: bool) -> Vec<char> {
    let n = chars.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        let ch = chars[i];
        let nxt = if i + 1 < n { Some(chars[i + 1]) } else { None };

        // Line comment `// ...`
        if ch == '/' && nxt == Some('/') {
            let start = i;
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            for _ in start..i {
                out.push(' ');
            }
            continue;
        }

        // Nested block comment `/* ... /* ... */ ... */`
        if ch == '/' && nxt == Some('*') {
            let start = i;
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if chars[i] == '/' && i + 1 < n && chars[i + 1] == '*' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '*' && i + 1 < n && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            push_blank_preserving_newlines(&mut out, &chars[start..i]);
            continue;
        }

        // Raw string literal `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`
        if let Some((_, end)) = match_raw_string(chars, i) {
            if blank_strings {
                push_blank_preserving_newlines(&mut out, &chars[i..end]);
            } else {
                out.extend_from_slice(&chars[i..end]);
            }
            i = end;
            continue;
        }

        // Normal / byte / C string literal `"..."`
        if ch == '"' {
            let start = i;
            i += 1;
            while i < n {
                if chars[i] == '\\' && i + 1 < n {
                    i += 2;
                    continue;
                }
                if chars[i] == '"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            if blank_strings {
                push_blank_preserving_newlines(&mut out, &chars[start..i]);
            } else {
                out.extend_from_slice(&chars[start..i]);
            }
            continue;
        }

        // Char literal `'x'`, `'\n'`, `'\x7f'`, `'\u{1234}'` (never lifetimes)
        if ch == '\'' {
            if let Some(end) = match_char_literal(chars, i) {
                if blank_strings {
                    for _ in i..end {
                        out.push(' ');
                    }
                } else {
                    out.extend_from_slice(&chars[i..end]);
                }
                i = end;
                continue;
            }
        }

        out.push(ch);
        i += 1;
    }
    debug_assert_eq!(out.len(), chars.len());
    out
}

/// Blank comments and string/char bodies so bracket counting sees code only.
pub fn strip_comments_and_strings(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    lex_rust_chars(&chars, true).into_iter().collect()
}

/// Blank comments (including nested `/* ... */`) while preserving strings/chars.
pub fn strip_comments(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    lex_rust_chars(&chars, false).into_iter().collect()
}

pub fn canon(text: &str) -> String {
    let stripped = strip_comments(text);
    stripped.split_whitespace().collect::<Vec<_>>().join(" ")
}

pub fn find_matching_delim(
    stripped: &[char],
    open_pos: usize,
    open_ch: char,
    close_ch: char,
) -> Result<usize, String> {
    let mut depth = 0usize;
    let mut i = open_pos;
    let n = stripped.len();
    while i < n {
        let ch = stripped[i];
        if ch == open_ch {
            depth += 1;
        } else if ch == close_ch {
            if depth == 0 {
                return Err(format!(
                    "unbalanced `{open_ch}`..`{close_ch}` starting at offset {open_pos}"
                ));
            }
            depth -= 1;
            if depth == 0 {
                return Ok(i);
            }
        }
        i += 1;
    }
    Err(format!(
        "unbalanced `{open_ch}`..`{close_ch}` starting at offset {open_pos}"
    ))
}

fn match_literal_at(chars: &[char], pos: usize, lit: &str) -> Option<usize> {
    let mut i = pos;
    for expected in lit.chars() {
        if i >= chars.len() || chars[i] != expected {
            return None;
        }
        i += 1;
    }
    Some(i)
}

fn match_word_at(chars: &[char], pos: usize, word: &str) -> Option<usize> {
    if pos > 0 && is_ident_cont(chars[pos - 1]) {
        return None;
    }
    let end = match_literal_at(chars, pos, word)?;
    if end < chars.len() && is_ident_cont(chars[end]) {
        return None;
    }
    Some(end)
}

fn skip_ws(chars: &[char], mut pos: usize) -> usize {
    while pos < chars.len() && chars[pos].is_whitespace() {
        pos += 1;
    }
    pos
}

fn skip_hws(chars: &[char], mut pos: usize) -> usize {
    while pos < chars.len() && (chars[pos] == ' ' || chars[pos] == '\t') {
        pos += 1;
    }
    pos
}

/// Match `^[ \t]*#\[cfg\((?:test|all\(\s*test\b(?:\([^)]*\)|[^)])*\))\)\]` at line start `line_start`.
/// Returns `Some(end_exclusive)` on match.
fn match_cfg_test_attr_at_line(chars: &[char], line_start: usize) -> Option<usize> {
    let n = chars.len();
    let mut i = skip_hws(chars, line_start);
    i = match_literal_at(chars, i, "#[cfg(")?;
    if let Some(after_test) = match_literal_at(chars, i, "test)]") {
        return Some(after_test);
    }
    i = match_literal_at(chars, i, "all(")?;
    i = skip_ws(chars, i);
    i = match_word_at(chars, i, "test")?;
    // Match `(?:\([^)]*\)|[^)])*` up to `))]`
    while i < n {
        if chars[i] == '(' {
            i += 1;
            while i < n && chars[i] != ')' {
                i += 1;
            }
            if i >= n {
                return None;
            }
            i += 1;
        } else if chars[i] == ')' {
            break;
        } else {
            i += 1;
        }
    }
    match_literal_at(chars, i, "))]")
}

/// Match `(?:\s*#\[[^\]]*\])*\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+\w+\s*\{` at `pos`.
/// Returns `Some(brace_open_index)`.
fn match_mod_after_cfg_test(chars: &[char], mut pos: usize) -> Option<usize> {
    let n = chars.len();
    // Optional additional attributes `(?:\s*#\[[^\]]*\])*`
    loop {
        let save = pos;
        let p = skip_ws(chars, pos);
        if let Some(mut after) = match_literal_at(chars, p, "#[") {
            while after < n && chars[after] != ']' {
                after += 1;
            }
            if after < n && chars[after] == ']' {
                pos = after + 1;
                continue;
            }
        }
        pos = save;
        break;
    }
    pos = skip_ws(chars, pos);
    // Optional `pub(?:\([^)]*\))?\s+`
    if let Some(mut after_pub) = match_word_at(chars, pos, "pub") {
        if after_pub < n && chars[after_pub] == '(' {
            after_pub += 1;
            while after_pub < n && chars[after_pub] != ')' {
                after_pub += 1;
            }
            if after_pub >= n {
                return None;
            }
            after_pub += 1;
        }
        let after_ws = skip_ws(chars, after_pub);
        if after_ws > after_pub {
            pos = after_ws;
        }
    }
    let after_mod = match_word_at(chars, pos, "mod")?;
    let name_start = skip_ws(chars, after_mod);
    if name_start == after_mod {
        return None;
    }
    let mut name_end = name_start;
    while name_end < n && is_ident_cont(chars[name_end]) {
        name_end += 1;
    }
    if name_end == name_start {
        return None;
    }
    let brace_pos = skip_ws(chars, name_end);
    if brace_pos < n && chars[brace_pos] == '{' {
        Some(brace_pos)
    } else {
        None
    }
}

/// Blank out `#[cfg(test)]` / `#[cfg(all(test, ...))]` `mod ... { ... }` items
/// preserving exact character offsets and newlines.
pub fn strip_test_modules(
    source: &str,
    stripped_opt: Option<&str>,
) -> Result<(String, String), String> {
    let mut chars_src: Vec<char> = source.chars().collect();
    let mut chars_str: Vec<char> = match stripped_opt {
        Some(s) => s.chars().collect(),
        None => lex_rust_chars(&chars_src, true),
    };
    let n = chars_src.len();
    let mut line_start = 0usize;
    while line_start < n {
        if let Some(attr_end) = match_cfg_test_attr_at_line(&chars_str, line_start) {
            if let Some(brace_open) = match_mod_after_cfg_test(&chars_str, attr_end) {
                let brace_close = find_matching_delim(&chars_str, brace_open, '{', '}')?;
                let hi = (brace_close + 1).min(n);
                for idx in line_start..hi {
                    if chars_src[idx] != '\n' {
                        chars_src[idx] = ' ';
                        chars_str[idx] = ' ';
                    }
                }
                line_start = brace_close + 1;
                // Advance to next line start if not already at one
                while line_start < n && chars_str[line_start - 1] != '\n' {
                    line_start += 1;
                }
                continue;
            }
        }
        // Advance to next line
        while line_start < n && chars_str[line_start] != '\n' {
            line_start += 1;
        }
        if line_start < n {
            line_start += 1;
        }
    }
    Ok((
        chars_src.into_iter().collect(),
        chars_str.into_iter().collect(),
    ))
}

fn line_starts_attr(line: &str) -> bool {
    let trimmed = line.trim_start();
    trimmed.starts_with("#[") || trimmed.starts_with("#![")
}

/// Contiguous outer attributes immediately preceding an item line.
fn collect_preceding_attributes(lines: &[&str], fn_index: usize) -> Result<Vec<String>, String> {
    let mut attributes = Vec::new();
    let mut i_opt = fn_index.checked_sub(1);
    while let Some(i) = i_opt {
        let stripped = lines[i].trim();
        if stripped.is_empty() || stripped.starts_with("//") {
            i_opt = i.checked_sub(1);
            continue;
        }
        if !line_starts_attr(lines[i]) && !stripped.ends_with(']') {
            break;
        }
        let mut balance: isize = 0;
        let mut j_opt = Some(i);
        let mut start = None;
        while let Some(j) = j_opt {
            let code = strip_comments_and_strings(lines[j]);
            let close_count = code.chars().filter(|&c| c == ']').count() as isize;
            let open_count = code.chars().filter(|&c| c == '[').count() as isize;
            balance += close_count - open_count;
            if balance == 0 && line_starts_attr(lines[j]) {
                start = Some(j);
                break;
            }
            j_opt = j.checked_sub(1);
        }
        let Some(s) = start else {
            return Err("unbalanced attribute block preceding item".to_string());
        };
        attributes.push(lines[s..=i].join("\n"));
        i_opt = s.checked_sub(1);
    }
    attributes.reverse();
    Ok(attributes)
}

fn find_param_close(stripped: &[char], fn_start: usize) -> Result<usize, String> {
    let Some(rel) = stripped[fn_start..].iter().position(|&c| c == '(') else {
        return Err("fn without parameter list".to_string());
    };
    find_matching_delim(stripped, fn_start + rel, '(', ')')
}

fn match_clause_keyword(trimmed: &str) -> Option<&'static str> {
    for &candidate in CLAUSE_KEYWORDS {
        if let Some(rest) = trimmed.strip_prefix(candidate) {
            let next_ok = rest.chars().next().is_none_or(|c| !is_ident_cont(c));
            if next_ok {
                return Some(candidate);
            }
        }
    }
    None
}

fn collect_inline_contract(
    lines: &[&str],
    param_line: usize,
    param_col_after_close: usize,
) -> Result<(String, BTreeMap<String, Vec<String>>, usize), String> {
    let mut clauses: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut current_keyword: Option<&'static str> = None;
    let mut current_lines: Vec<String> = Vec::new();
    let mut signature_tail: Vec<String> = Vec::new();

    let flush = |current_keyword: &mut Option<&'static str>,
                 current_lines: &mut Vec<String>,
                 clauses: &mut BTreeMap<String, Vec<String>>| {
        if let Some(kw) = current_keyword.take() {
            let rendered = canon(&current_lines.join("\n"));
            if !rendered.is_empty() {
                clauses.entry(kw.to_string()).or_default().push(rendered);
            }
            current_lines.clear();
        }
    };

    let param_line_str = lines
        .get(param_line)
        .ok_or_else(|| "param_line out of bounds".to_string())?;
    let remainder: String = param_line_str.chars().skip(param_col_after_close).collect();
    let stripped_rem: Vec<char> = strip_comments_and_strings(&remainder).chars().collect();
    if let Some(brace_idx) = stripped_rem.iter().position(|&c| c == '{') {
        let rem_prefix: String = remainder.chars().take(brace_idx).collect();
        signature_tail.push(canon(&rem_prefix));
        return Ok((canon(&signature_tail.join("\n")), clauses, param_line));
    }

    let mut line_index = param_line + 1;
    while line_index < lines.len() {
        let stripped = lines[line_index].trim();
        if stripped.starts_with("//") || stripped.is_empty() {
            line_index += 1;
            continue;
        }
        if stripped == "{" || stripped.starts_with("{ //") {
            flush(&mut current_keyword, &mut current_lines, &mut clauses);
            return Ok((canon(&signature_tail.join("\n")), clauses, line_index));
        }
        if let Some(keyword) = match_clause_keyword(stripped) {
            flush(&mut current_keyword, &mut current_lines, &mut clauses);
            current_keyword = Some(keyword);
            current_lines.push(stripped[keyword.len()..].to_string());
        } else if current_keyword.is_some() {
            current_lines.push(lines[line_index].to_string());
        } else {
            signature_tail.push(lines[line_index].to_string());
        }
        line_index += 1;
    }
    Err("no function body opener found".to_string())
}

/// Match `^[ \t]*(?:unsafe\s+)?impl\b` at `line_start`. Returns `Some(end_of_impl_kw)`.
fn match_impl_line(chars: &[char], line_start: usize) -> Option<usize> {
    let mut i = skip_hws(chars, line_start);
    if let Some(after_unsafe) = match_word_at(chars, i, "unsafe") {
        let after_ws = skip_ws(chars, after_unsafe);
        if after_ws > after_unsafe {
            i = after_ws;
        }
    }
    match_word_at(chars, i, "impl")
}

fn find_impl_open_brace(stripped: &[char], start: usize) -> Option<usize> {
    let n = stripped.len();
    let mut i = start;
    let mut paren = 0isize;
    let mut bracket = 0isize;
    let mut angle = 0isize;
    while i < n {
        let ch = stripped[i];
        match ch {
            '(' => paren += 1,
            ')' => paren -= 1,
            '[' => bracket += 1,
            ']' => bracket -= 1,
            '<' => angle += 1,
            '>' => {
                if i > 0 && stripped[i - 1] == '-' {
                    i += 1;
                    continue;
                }
                if angle > 0 {
                    angle -= 1;
                }
            }
            '{' if paren == 0 && bracket == 0 && angle == 0 => return Some(i),
            ';' if paren == 0 && bracket == 0 && angle == 0 => return None,
            _ => {}
        }
        i += 1;
    }
    None
}

fn blank_impl_bodies(stripped: &[char]) -> Result<Vec<char>, String> {
    let n = stripped.len();
    let mut out = stripped.to_vec();
    let mut line_start = 0usize;
    while line_start < n {
        if let Some(impl_end) = match_impl_line(stripped, line_start) {
            if let Some(brace_open) = find_impl_open_brace(stripped, impl_end) {
                let brace_close = find_matching_delim(stripped, brace_open, '{', '}')?;
                let hi = (brace_close + 1).min(n);
                for idx in brace_open..hi {
                    if out[idx] != '\n' {
                        out[idx] = ' ';
                    }
                }
                line_start = brace_close + 1;
                while line_start < n && stripped[line_start - 1] != '\n' {
                    line_start += 1;
                }
                continue;
            }
        }
        while line_start < n && stripped[line_start] != '\n' {
            line_start += 1;
        }
        if line_start < n {
            line_start += 1;
        }
    }
    Ok(out)
}

fn find_word_pos(chars: &[char], word: &str) -> Option<usize> {
    let n = chars.len();
    let mut i = 0;
    while i < n {
        if match_word_at(chars, i, word).is_some() {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn strip_simple_angle_generics(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;
    let n = chars.len();
    while i < n {
        if chars[i] == '<' {
            if let Some(rel) = chars[i + 1..].iter().position(|&c| c == '>') {
                out.push(' ');
                i = i + 1 + rel + 1;
                continue;
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

fn extract_ident_words(s: &str) -> Vec<String> {
    let mut res = Vec::new();
    let mut cur = String::new();
    for ch in s.chars() {
        if is_ident_cont(ch) {
            cur.push(ch);
        } else if !cur.is_empty() {
            res.push(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        res.push(cur);
    }
    res
}

fn find_impl_block_spans_for_type(
    stripped: &[char],
    type_name: &str,
) -> Result<Vec<(usize, usize)>, String> {
    let n = stripped.len();
    let mut spans = Vec::new();
    let mut line_start = 0usize;
    while line_start < n {
        if let Some(impl_end) = match_impl_line(stripped, line_start) {
            if let Some(brace_open) = find_impl_open_brace(stripped, impl_end) {
                let brace_close = find_matching_delim(stripped, brace_open, '{', '}')?;
                let header_slice = &stripped[impl_end..brace_open];
                let header_no_where = match find_word_pos(header_slice, "where") {
                    Some(w) => &header_slice[..w],
                    None => header_slice,
                };
                let self_ty_slice = match find_word_pos(header_no_where, "for") {
                    Some(f) => &header_no_where[f + 3..],
                    None => header_no_where,
                };
                let self_ty_str: String = self_ty_slice.iter().collect();
                let self_ty_clean = strip_simple_angle_generics(&self_ty_str);
                let idents = extract_ident_words(&self_ty_clean);
                if idents.last().map(String::as_str) == Some(type_name) {
                    spans.push((brace_open, brace_close));
                }
                line_start = brace_close + 1;
                while line_start < n && stripped[line_start - 1] != '\n' {
                    line_start += 1;
                }
                continue;
            }
        }
        while line_start < n && stripped[line_start] != '\n' {
            line_start += 1;
        }
        if line_start < n {
            line_start += 1;
        }
    }
    Ok(spans)
}

struct FnDeclMatch {
    match_start: usize,
    fn_kw_pos: usize,
    name: String,
}

/// Match `^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:open\s+|closed\s+)?(?:broadcast\s+)?(?:proof\s+|spec\s+|const\s+)?fn\s+<ident>\b`
/// at `line_start` (with optional `required_name` filter, or `spec_only` filter).
fn match_fn_decl_at_line(
    chars: &[char],
    line_start: usize,
    spec_only: bool,
    required_name: Option<&str>,
) -> Option<FnDeclMatch> {
    let n = chars.len();
    let mut i = skip_hws(chars, line_start);

    // Optional `pub(?:\([^)]*\))?\s+`
    if let Some(mut after_pub) = match_word_at(chars, i, "pub") {
        if after_pub < n && chars[after_pub] == '(' {
            after_pub += 1;
            while after_pub < n && chars[after_pub] != ')' {
                after_pub += 1;
            }
            if after_pub >= n {
                return None;
            }
            after_pub += 1;
        }
        let after_ws = skip_ws(chars, after_pub);
        if after_ws > after_pub {
            i = after_ws;
        } else {
            return None;
        }
    }

    // Optional `open\s+|closed\s+`
    if let Some(after) = match_word_at(chars, i, "open").or_else(|| match_word_at(chars, i, "closed"))
    {
        let after_ws = skip_ws(chars, after);
        if after_ws > after {
            i = after_ws;
        }
    }

    if !spec_only {
        // Optional `broadcast\s+`
        if let Some(after) = match_word_at(chars, i, "broadcast") {
            let after_ws = skip_ws(chars, after);
            if after_ws > after {
                i = after_ws;
            }
        }
        // Optional `proof\s+|spec\s+|const\s+`
        if let Some(after) = match_word_at(chars, i, "proof")
            .or_else(|| match_word_at(chars, i, "spec"))
            .or_else(|| match_word_at(chars, i, "const"))
        {
            let after_ws = skip_ws(chars, after);
            if after_ws > after {
                i = after_ws;
            }
        }
    } else {
        // Mandatory `spec\s+`
        let after = match_word_at(chars, i, "spec")?;
        let after_ws = skip_ws(chars, after);
        if after_ws == after {
            return None;
        }
        i = after_ws;
    }

    let fn_kw_pos = i;
    let after_fn = match_word_at(chars, i, "fn")?;
    let name_start = skip_ws(chars, after_fn);
    if name_start == after_fn {
        return None;
    }
    let mut name_end = name_start;
    while name_end < n && is_ident_cont(chars[name_end]) {
        name_end += 1;
    }
    if name_end == name_start {
        return None;
    }
    let name: String = chars[name_start..name_end].iter().collect();
    if let Some(req) = required_name {
        if name != req {
            return None;
        }
    }
    Some(FnDeclMatch {
        match_start: line_start,
        fn_kw_pos,
        name,
    })
}

fn find_fn_decls_in_range(
    chars: &[char],
    range_start: usize,
    range_end: usize,
    spec_only: bool,
    required_name: Option<&str>,
) -> Vec<FnDeclMatch> {
    let mut out = Vec::new();
    let end = range_end.min(chars.len());
    // In regex MULTILINE, `^` matches at `range_start` only if `range_start == 0 || chars[range_start - 1] == '\n'`.
    let mut line_start = if range_start == 0 || chars[range_start - 1] == '\n' {
        range_start
    } else {
        let mut p = range_start;
        while p < end && chars[p] != '\n' {
            p += 1;
        }
        if p < end {
            p + 1
        } else {
            return out;
        }
    };
    while line_start < end {
        if let Some(m) = match_fn_decl_at_line(chars, line_start, spec_only, required_name) {
            if m.fn_kw_pos < end {
                out.push(m);
            }
        }
        while line_start < end && chars[line_start] != '\n' {
            line_start += 1;
        }
        if line_start < end {
            line_start += 1;
        }
    }
    out
}

/// Normalize a path lexically (resolving `.` and `..` without filesystem canonicalization),
/// matching Python's `os.path.normpath`.
pub(crate) fn normalize_path(path: &Path) -> PathBuf {
    let mut stack: Vec<Component<'_>> = Vec::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => match stack.last() {
                Some(Component::Normal(_)) => {
                    stack.pop();
                }
                Some(Component::RootDir) | Some(Component::Prefix(_)) => {}
                _ => stack.push(comp),
            },
            other => stack.push(other),
        }
    }
    let mut out = PathBuf::new();
    for comp in stack {
        out.push(comp.as_os_str());
    }
    out
}

pub(crate) fn relative_unix_path(path: &Path, base: &Path) -> String {
    let norm_path = normalize_path(path);
    let norm_base = normalize_path(base);
    let rel = norm_path
        .strip_prefix(&norm_base)
        .unwrap_or(&norm_path)
        .to_string_lossy()
        .replace('\\', "/");
    rel
}

/// Canonical compact sorted-key JSON SHA-256 matching Python's
/// `hashlib.sha256(json.dumps(record, sort_keys=True, separators=(",", ":")).encode()).hexdigest()`.
pub fn sha256_record(record: &Map<String, Value>) -> Result<String, String> {
    let mut sorted = BTreeMap::new();
    for (k, v) in record {
        sorted.insert(k.as_str(), v);
    }
    let payload =
        serde_json::to_vec(&sorted).map_err(|e| format!("failed to serialize pin record: {e}"))?;
    Ok(util::sha256_hex(&payload))
}

fn split_lines_python(text: &str) -> Vec<&str> {
    if text.is_empty() {
        return Vec::new();
    }
    text.lines().collect()
}

fn count_newlines_before(chars: &[char], idx: usize) -> usize {
    chars[..idx.min(chars.len())]
        .iter()
        .filter(|&&c| c == '\n')
        .count()
}

fn col_on_line(chars: &[char], idx: usize) -> usize {
    let mut p = idx.min(chars.len());
    let mut col = 0usize;
    while p > 0 && chars[p - 1] != '\n' {
        p -= 1;
        col += 1;
    }
    col
}

fn find_inline_mod_block_spans(chars: &[char], mod_name: &str) -> Result<Vec<(usize, usize)>, String> {
    let mut spans = Vec::new();
    let n = chars.len();
    let mut i = 0usize;
    while i < n {
        if let Some(after_mod) = match_word_at(chars, i, "mod") {
            let name_s = skip_ws(chars, after_mod);
            if name_s > after_mod {
                if let Some(after_name) = match_word_at(chars, name_s, mod_name) {
                    let brace = skip_ws(chars, after_name);
                    if brace < n && chars[brace] == '{' {
                        let close = find_matching_delim(chars, brace, '{', '}')?;
                        spans.push((brace, close));
                        i = close + 1;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    Ok(spans)
}

pub fn extract_function(
    repo_root: &Path,
    module_files: &BTreeMap<String, PathBuf>,
    qualified: &str,
) -> Result<Map<String, Value>, String> {
    let parts: Vec<&str> = qualified.split("::").collect();
    if parts.len() < 3 || parts[0] != "lib" {
        return Err(format!("unsupported obligation key `{qualified}`"));
    }
    // Resolve longest matching module path: either free fn `lib::<mod...>::<fn>`
    // or inherent impl method `lib::<mod...>::<Type>::<fn>`.
    let free_mod = parts[1..parts.len() - 1].join("::");
    let (path, impl_type, fn_name) = if let Some(p) = module_files.get(&free_mod) {
        (p, None, parts[parts.len() - 1])
    } else if parts.len() >= 4 {
        let impl_mod = parts[1..parts.len() - 2].join("::");
        if let Some(p) = module_files.get(&impl_mod) {
            (p, Some(parts[parts.len() - 2]), parts[parts.len() - 1])
        } else {
            return Err(format!(
                "module `{free_mod}` is not a resolvable noble-pcc-core module"
            ));
        }
    } else {
        return Err(format!(
            "module `{free_mod}` is not a resolvable noble-pcc-core module"
        ));
    };
    let rel = relative_unix_path(path, repo_root);
    let raw_source =
        fs::read_to_string(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let (source, stripped) = strip_test_modules(&raw_source, None)?;
    let source_chars: Vec<char> = source.chars().collect();
    let stripped_chars: Vec<char> = stripped.chars().collect();
    let lines = split_lines_python(&source);

    let matches = if let Some(type_name) = impl_type {
        let mut block_spans = find_impl_block_spans_for_type(&stripped_chars, type_name)?;
        if block_spans.is_empty() {
            block_spans = find_inline_mod_block_spans(&stripped_chars, type_name)?;
        }
        if block_spans.is_empty() {
            return Err(format!("impl or inline mod `{type_name}` not found in {rel}"));
        }
        let mut collected = Vec::new();
        for (lo, hi) in block_spans {
            collected.extend(find_fn_decls_in_range(
                &stripped_chars,
                lo + 1,
                hi,
                false,
                Some(fn_name),
            ));
        }
        collected
    } else {
        let search_chars = blank_impl_bodies(&stripped_chars)?;
        find_fn_decls_in_range(&search_chars, 0, search_chars.len(), false, Some(fn_name))
    };

    if matches.is_empty() {
        return Err(format!("fn `{qualified}` not found in {rel}"));
    }
    if matches.len() != 1 {
        return Err(format!("fn `{qualified}` is not unique in {rel}"));
    }

    let m = &matches[0];
    let fn_line = count_newlines_before(&source_chars, m.match_start);
    let param_close = find_param_close(&stripped_chars, m.fn_kw_pos)?;
    let param_line = count_newlines_before(&source_chars, param_close);
    let param_col = col_on_line(&source_chars, param_close);

    let attributes = collect_preceding_attributes(&lines, fn_line)?;
    let (signature_tail, clauses, _) =
        collect_inline_contract(&lines, param_line, param_col + 1)?;
    let fn_head: String = source_chars[m.match_start..=param_close].iter().collect();
    let combined_sig = if signature_tail.is_empty() {
        fn_head
    } else {
        format!("{fn_head} {signature_tail}")
    };
    let signature = canon(&combined_sig);

    let mut record = Map::new();
    record.insert("source".to_string(), json!(rel));
    record.insert("signature".to_string(), json!(signature));
    record.insert(
        "attributes".to_string(),
        json!(attributes.iter().map(|a| canon(a)).collect::<Vec<_>>()),
    );
    for &kw in CLAUSE_KEYWORDS {
        let vals = clauses.get(kw).cloned().unwrap_or_default();
        record.insert(kw.to_string(), json!(vals));
    }
    let digest = sha256_record(&record)?;
    record.insert("sha256".to_string(), json!(digest));
    Ok(record)
}

pub fn extract_spec_fns(
    repo_root: &Path,
    module_files: &BTreeMap<String, PathBuf>,
) -> Result<BTreeMap<String, Map<String, Value>>, String> {
    let mut records: BTreeMap<String, Map<String, Value>> = BTreeMap::new();
    for (module, path) in module_files {
        let rel = relative_unix_path(path, repo_root);
        let raw_source = fs::read_to_string(path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        let (source, stripped) = strip_test_modules(&raw_source, None)?;
        let source_chars: Vec<char> = source.chars().collect();
        let stripped_chars: Vec<char> = stripped.chars().collect();
        let lines = split_lines_python(&source);

        let matches = find_fn_decls_in_range(&stripped_chars, 0, stripped_chars.len(), true, None);
        for m in matches {
            let key = format!("lib::{module}::{}", m.name);
            if records.contains_key(&key) {
                return Err(format!("spec fn `{}` is not unique in {rel}", m.name));
            }
            let fn_line = count_newlines_before(&source_chars, m.match_start);
            let param_close = find_param_close(&stripped_chars, m.fn_kw_pos)?;

            // Track `()` and `[]` nesting depth so `{ ... }` inside `decreases (...)` /
            // `recommends (...)` clauses (like `spec_parse_pt_note_stream`) never truncates the body.
            let mut i = param_close + 1;
            let n = stripped_chars.len();
            let mut paren_depth: isize = 0;
            let mut bracket_depth: isize = 0;
            let mut end_pos: Option<usize> = None;
            while i < n {
                let ch = stripped_chars[i];
                if ch == '(' {
                    paren_depth += 1;
                } else if ch == ')' {
                    paren_depth -= 1;
                } else if ch == '[' {
                    bracket_depth += 1;
                } else if ch == ']' {
                    bracket_depth -= 1;
                } else if paren_depth == 0 && bracket_depth == 0 {
                    if ch == '{' {
                        let candidate_end = find_matching_delim(&stripped_chars, i, '{', '}')?;
                        // Also skip unparenthesized `if ... { ... } else { ... }` in `decreases`/`recommends`
                        let tail_start = skip_ws(&stripped_chars, candidate_end + 1);
                        let is_else = match_word_at(&stripped_chars, tail_start, "else").is_some();
                        let is_comma = tail_start < n && stripped_chars[tail_start] == ',';
                        if is_else || is_comma {
                            i = candidate_end + 1;
                            continue;
                        }
                        end_pos = Some(candidate_end);
                        break;
                    }
                    if ch == ';' {
                        end_pos = Some(i);
                        break;
                    }
                }
                i += 1;
            }
            let Some(end_idx) = end_pos else {
                return Err(format!(
                    "spec fn `{}` in {rel} has no body or terminator",
                    m.name
                ));
            };
            let attributes = collect_preceding_attributes(&lines, fn_line)?;
            let def_raw: String = source_chars[m.match_start..=end_idx].iter().collect();
            let definition = canon(&def_raw);

            let mut record = Map::new();
            record.insert("source".to_string(), json!(rel));
            record.insert(
                "attributes".to_string(),
                json!(attributes.iter().map(|a| canon(a)).collect::<Vec<_>>()),
            );
            record.insert("definition".to_string(), json!(definition));
            let digest = sha256_record(&record)?;
            record.insert("sha256".to_string(), json!(digest));
            records.insert(key, record);
        }
    }
    Ok(records)
}

/// Match `^[ \t]*pub(?:\([^)]*\))?\s+const\s+([A-Z0-9_]+)\s*:` at `line_start`.
/// Returns `Some((name, colon_pos + 1))`.
fn match_pub_const_at_line(chars: &[char], line_start: usize) -> Option<(String, usize)> {
    let n = chars.len();
    let i = skip_hws(chars, line_start);
    let mut after_pub = match_word_at(chars, i, "pub")?;
    if after_pub < n && chars[after_pub] == '(' {
        after_pub += 1;
        while after_pub < n && chars[after_pub] != ')' {
            after_pub += 1;
        }
        if after_pub >= n {
            return None;
        }
        after_pub += 1;
    }
    let const_pos = skip_ws(chars, after_pub);
    if const_pos == after_pub {
        return None;
    }
    let after_const = match_word_at(chars, const_pos, "const")?;
    let name_start = skip_ws(chars, after_const);
    if name_start == after_const {
        return None;
    }
    let mut name_end = name_start;
    while name_end < n
        && (chars[name_end].is_ascii_uppercase()
            || chars[name_end].is_ascii_digit()
            || chars[name_end] == '_')
    {
        name_end += 1;
    }
    if name_end == name_start {
        return None;
    }
    let colon_pos = skip_ws(chars, name_end);
    if colon_pos < n && chars[colon_pos] == ':' {
        let name: String = chars[name_start..name_end].iter().collect();
        Some((name, colon_pos + 1))
    } else {
        None
    }
}

pub fn extract_pub_consts(
    repo_root: &Path,
    module_files: &BTreeMap<String, PathBuf>,
) -> Result<BTreeMap<String, Map<String, Value>>, String> {
    let mut records: BTreeMap<String, Map<String, Value>> = BTreeMap::new();
    for (module, path) in module_files {
        let rel = relative_unix_path(path, repo_root);
        let raw_source = fs::read_to_string(path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        let (source, stripped) = strip_test_modules(&raw_source, None)?;
        let source_chars: Vec<char> = source.chars().collect();
        let stripped_chars: Vec<char> = stripped.chars().collect();
        let lines = split_lines_python(&source);

        let n = stripped_chars.len();
        let mut line_start = 0usize;
        while line_start < n {
            if let Some((name, after_colon)) = match_pub_const_at_line(&stripped_chars, line_start)
            {
                let key = format!("lib::{module}::{name}");
                if records.contains_key(&key) {
                    return Err(format!("pub const `{name}` is not unique in {rel}"));
                }
                let const_line = count_newlines_before(&source_chars, line_start);
                let mut depth: isize = 0;
                let mut i = after_colon;
                let mut semi_pos = None;
                while i < n {
                    match stripped_chars[i] {
                        '(' | '[' | '{' => depth += 1,
                        ')' | ']' | '}' => depth -= 1,
                        ';' if depth == 0 => {
                            semi_pos = Some(i);
                            break;
                        }
                        _ => {}
                    }
                    i += 1;
                }
                let Some(semi) = semi_pos else {
                    return Err(format!("pub const `{name}` in {rel} missing `;` terminator"));
                };
                let attributes = collect_preceding_attributes(&lines, const_line)?;
                let decl_raw: String = source_chars[line_start..=semi].iter().collect();
                let declaration = canon(&decl_raw);

                let mut record = Map::new();
                record.insert("source".to_string(), json!(rel));
                record.insert(
                    "attributes".to_string(),
                    json!(attributes.iter().map(|a| canon(a)).collect::<Vec<_>>()),
                );
                record.insert("declaration".to_string(), json!(declaration));
                let digest = sha256_record(&record)?;
                record.insert("sha256".to_string(), json!(digest));
                records.insert(key, record);
            }
            while line_start < n && stripped_chars[line_start] != '\n' {
                line_start += 1;
            }
            if line_start < n {
                line_start += 1;
            }
        }
    }
    Ok(records)
}

/// Discover all verified module source paths from `crates/noble-pcc-core/src/lib.rs`.
pub fn discover_modules(repo_root: &Path) -> Result<BTreeMap<String, PathBuf>, String> {
    let src_dir = repo_root.join("crates").join("noble-pcc-core").join("src");
    let lib = src_dir.join("lib.rs");
    if !lib.is_file() {
        return Err(format!("missing crate root {}", lib.display()));
    }
    let text =
        fs::read_to_string(&lib).map_err(|e| format!("failed to read {}: {e}", lib.display()))?;
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut modules: BTreeMap<String, PathBuf> = BTreeMap::new();

    // 1. Find `#\[path\s*=\s*"([^"]+)"\][^{]*?\bpub\s+mod\s+(\w+)\s*;`
    let mut i = 0usize;
    while i < n {
        if let Some(after_open) = match_literal_at(&chars, i, "#[") {
            let p = skip_ws(&chars, after_open);
            if let Some(after_path) = match_word_at(&chars, p, "path") {
                let eq = skip_ws(&chars, after_path);
                if eq < n && chars[eq] == '=' {
                    let q = skip_ws(&chars, eq + 1);
                    if q < n && chars[q] == '"' {
                        let start_str = q + 1;
                        let mut end_str = start_str;
                        while end_str < n && chars[end_str] != '"' {
                            end_str += 1;
                        }
                        if end_str < n {
                            let close_b = skip_ws(&chars, end_str + 1);
                            if close_b < n && chars[close_b] == ']' {
                                let path_str: String = chars[start_str..end_str].iter().collect();
                                // Scan forward without crossing `{` to find `\bpub\s+mod\s+(\w+)\s*;`
                                let mut j = close_b + 1;
                                while j < n && chars[j] != '{' {
                                    if let Some(after_pub) = match_word_at(&chars, j, "pub") {
                                        let m_pos = skip_ws(&chars, after_pub);
                                        if m_pos > after_pub {
                                            if let Some(after_mod) =
                                                match_word_at(&chars, m_pos, "mod")
                                            {
                                                let name_s = skip_ws(&chars, after_mod);
                                                if name_s > after_mod {
                                                    let mut name_e = name_s;
                                                    while name_e < n && is_ident_cont(chars[name_e])
                                                    {
                                                        name_e += 1;
                                                    }
                                                    let semi = skip_ws(&chars, name_e);
                                                    if name_e > name_s
                                                        && semi < n
                                                        && chars[semi] == ';'
                                                    {
                                                        let name: String =
                                                            chars[name_s..name_e].iter().collect();
                                                        let resolved =
                                                            normalize_path(&src_dir.join(&path_str));
                                                        modules.insert(name, resolved);
                                                        i = semi + 1;
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    j += 1;
                                }
                                if i > close_b {
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }

    // 2. Find `^\s*(?:#\[cfg\(verus_keep_ghost\)\]\s*)?pub\s+mod\s+(\w+)\s*;`
    for line in text.lines() {
        let mut trimmed = line.trim();
        if let Some(after_cfg) = trimmed.strip_prefix("#[cfg(verus_keep_ghost)]") {
            trimmed = after_cfg.trim_start();
        }
        if let Some(rest) = trimmed.strip_prefix("pub") {
            let after_ws = rest.trim_start();
            if after_ws.len() < rest.len() {
                if let Some(rest2) = after_ws.strip_prefix("mod") {
                    let after_ws2 = rest2.trim_start();
                    if after_ws2.len() < rest2.len() {
                        if let Some(name_part) = after_ws2.strip_suffix(';') {
                            let name = name_part.trim();
                            if !name.is_empty() && name.chars().all(is_ident_cont) {
                                let candidate = src_dir.join(format!("{name}.rs"));
                                if candidate.is_file() && !modules.contains_key(name) {
                                    modules.insert(name.to_string(), candidate);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. Recursively discover nested `pub mod` and `#[path = "..."] pub mod` children
    //    (e.g., `tcb_parsers::*`, `lean_kernel_ind_core::driver`, `elf64_loader::riscv64`, `npkg_header_core::v3`).
    let mut queue: Vec<(String, PathBuf)> = modules
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let mut visited = 0usize;
    while visited < queue.len() && visited < 256 {
        let (parent_mod, parent_path) = queue[visited].clone();
        visited += 1;
        let Ok(raw_child) = fs::read_to_string(&parent_path) else {
            continue;
        };
        let Ok((source_child, stripped_child)) = strip_test_modules(&raw_child, None) else {
            continue;
        };
        let parent_dir = parent_path.parent().unwrap_or(&src_dir);
        let is_mod_rs = parent_path
            .file_name()
            .and_then(|s| s.to_str())
            == Some("mod.rs");
        let parent_stem = parent_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        let child_no_comments = strip_comments(&source_child);
        let child_chars: Vec<char> = child_no_comments.chars().collect();
        let cn = child_chars.len();

        // 3a. `#[path = "..."] ... pub mod <child>;`
        let mut ci = 0usize;
        while ci < cn {
            if let Some(after_open) = match_literal_at(&child_chars, ci, "#[") {
                let p = skip_ws(&child_chars, after_open);
                if let Some(after_path) = match_word_at(&child_chars, p, "path") {
                    let eq = skip_ws(&child_chars, after_path);
                    if eq < cn && child_chars[eq] == '=' {
                        let q = skip_ws(&child_chars, eq + 1);
                        if q < cn && child_chars[q] == '"' {
                            let start_str = q + 1;
                            let mut end_str = start_str;
                            while end_str < cn && child_chars[end_str] != '"' {
                                end_str += 1;
                            }
                            if end_str < cn {
                                let close_b = skip_ws(&child_chars, end_str + 1);
                                if close_b < cn && child_chars[close_b] == ']' {
                                    let path_str: String =
                                        child_chars[start_str..end_str].iter().collect();
                                    let mut cj = close_b + 1;
                                    while cj < cn && child_chars[cj] != '{' {
                                        if let Some(after_pub) =
                                            match_word_at(&child_chars, cj, "pub")
                                        {
                                            let m_pos = skip_ws(&child_chars, after_pub);
                                            if m_pos > after_pub {
                                                if let Some(after_mod) =
                                                    match_word_at(&child_chars, m_pos, "mod")
                                                {
                                                    let name_s = skip_ws(&child_chars, after_mod);
                                                    if name_s > after_mod {
                                                        let mut name_e = name_s;
                                                        while name_e < cn
                                                            && is_ident_cont(child_chars[name_e])
                                                        {
                                                            name_e += 1;
                                                        }
                                                        let semi = skip_ws(&child_chars, name_e);
                                                        if name_e > name_s
                                                            && semi < cn
                                                            && child_chars[semi] == ';'
                                                        {
                                                            let child_name: String = child_chars
                                                                [name_s..name_e]
                                                                .iter()
                                                                .collect();
                                                            let full_key = format!(
                                                                "{parent_mod}::{child_name}"
                                                            );
                                                            let resolved = normalize_path(
                                                                &parent_dir.join(&path_str),
                                                            );
                                                            if resolved.is_file()
                                                                && !modules.contains_key(&full_key)
                                                            {
                                                                modules.insert(
                                                                    full_key.clone(),
                                                                    resolved.clone(),
                                                                );
                                                                queue.push((full_key, resolved));
                                                            }
                                                            ci = semi + 1;
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        cj += 1;
                                    }
                                    if ci > close_b {
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            ci += 1;
        }

        // 3b. Plain `pub mod <child>;`
        for line in stripped_child.lines() {
            let trimmed = line.trim();
            if let Some(rest) = trimmed.strip_prefix("pub") {
                let after_ws = rest.trim_start();
                if after_ws.len() < rest.len() {
                    if let Some(rest2) = after_ws.strip_prefix("mod") {
                        let after_ws2 = rest2.trim_start();
                        if after_ws2.len() < rest2.len() {
                            if let Some(name_part) = after_ws2.strip_suffix(';') {
                                let child_name = name_part.trim();
                                if !child_name.is_empty()
                                    && child_name.chars().all(is_ident_cont)
                                {
                                    let full_key = format!("{parent_mod}::{child_name}");
                                    if !modules.contains_key(&full_key) {
                                        let candidate = if is_mod_rs {
                                            parent_dir.join(format!("{child_name}.rs"))
                                        } else {
                                            parent_dir
                                                .join(parent_stem)
                                                .join(format!("{child_name}.rs"))
                                        };
                                        let candidate_mod = if is_mod_rs {
                                            parent_dir.join(child_name).join("mod.rs")
                                        } else {
                                            parent_dir
                                                .join(parent_stem)
                                                .join(child_name)
                                                .join("mod.rs")
                                        };
                                        let found = if candidate.is_file() {
                                            Some(normalize_path(&candidate))
                                        } else if candidate_mod.is_file() {
                                            Some(normalize_path(&candidate_mod))
                                        } else {
                                            None
                                        };
                                        if let Some(resolved) = found {
                                            modules.insert(full_key.clone(), resolved.clone());
                                            queue.push((full_key, resolved));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    Ok(modules)
}

fn diff_record(pinned: &Value, observed: &Map<String, Value>, fields: &[&str]) -> Vec<Value> {
    let mut changed = Vec::new();
    for &field in fields {
        let p_val = pinned.get(field).cloned().unwrap_or(Value::Null);
        let o_val = observed.get(field).cloned().unwrap_or(Value::Null);
        if p_val != o_val {
            changed.push(json!({
                "field": field,
                "pinned": p_val,
                "observed": o_val,
            }));
        }
    }
    changed
}

pub fn load_pins(path: &Path) -> Result<Map<String, Value>, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("cannot read reviewed-property pins `{}`: {e}", path.display()))?;
    let val: Value = serde_json::from_str(&raw)
        .map_err(|e| format!("cannot read reviewed-property pins `{}`: {e}", path.display()))?;
    let obj = val
        .as_object()
        .ok_or_else(|| format!("reviewed-property pins `{}` is not a JSON object", path.display()))?;
    let schema = obj.get("schema").and_then(Value::as_str);
    if schema != Some(SCHEMA) {
        return Err(format!(
            "reviewed-property pins schema {:?} != {:?}",
            schema, SCHEMA
        ));
    }
    for section in ["functions", "spec_fns", "consts"] {
        if !obj.get(section).is_some_and(Value::is_object) {
            return Err(format!(
                "reviewed-property pins missing object `{section}`"
            ));
        }
    }
    Ok(obj.clone())
}

pub fn build_pins_value(repo_root: &Path, required: &[String]) -> Result<Value, String> {
    let modules = discover_modules(repo_root)?;
    let spec_fns_map = extract_spec_fns(repo_root, &modules)?;
    let consts_map = extract_pub_consts(repo_root, &modules)?;

    let mut functions_obj = Map::new();
    let mut sorted_req: Vec<&String> = required.iter().collect();
    sorted_req.sort();
    for qualified in sorted_req {
        let rec = extract_function(repo_root, &modules, qualified)?;
        functions_obj.insert(qualified.clone(), Value::Object(rec));
    }

    let mut spec_fns_obj = Map::new();
    for (k, v) in spec_fns_map {
        spec_fns_obj.insert(k, Value::Object(v));
    }

    let mut consts_obj = Map::new();
    for (k, v) in consts_map {
        consts_obj.insert(k, Value::Object(v));
    }

    let mut root = Map::new();
    root.insert("consts".to_string(), Value::Object(consts_obj));
    root.insert("functions".to_string(), Value::Object(functions_obj));
    root.insert("policy".to_string(), json!(POLICY_TEXT));
    root.insert("schema".to_string(), json!(SCHEMA));
    root.insert("spec_fns".to_string(), Value::Object(spec_fns_obj));
    Ok(Value::Object(root))
}

pub fn check_pins_detailed(
    repo_root: &Path,
    pins_path: &Path,
    required: &[String],
) -> Result<PinCheckOutcome, String> {
    let pins = load_pins(pins_path)?;
    let pins_functions = pins
        .get("functions")
        .and_then(Value::as_object)
        .ok_or_else(|| "pins missing `functions` object".to_string())?;
    let pins_spec_fns = pins
        .get("spec_fns")
        .and_then(Value::as_object)
        .ok_or_else(|| "pins missing `spec_fns` object".to_string())?;
    let pins_consts = pins
        .get("consts")
        .and_then(Value::as_object)
        .ok_or_else(|| "pins missing `consts` object".to_string())?;

    let pinned_set: BTreeSet<String> = pins_functions.keys().cloned().collect();
    let required_set: BTreeSet<String> = required.iter().cloned().collect();
    let missing: Vec<String> = required_set.difference(&pinned_set).cloned().collect();
    let unexpected: Vec<String> = pinned_set.difference(&required_set).cloned().collect();

    let mut errors = Vec::new();
    if !missing.is_empty() {
        errors.push(json!({
            "code": "E_VERUS_REVIEWED_ROSTER_INCOMPLETE",
            "missing": missing,
            "detail": "required production obligations have no reviewed-property pin",
        }));
    }
    if !unexpected.is_empty() {
        errors.push(json!({
            "code": "E_VERUS_REVIEWED_ROSTER_UNEXPECTED",
            "unexpected": unexpected,
            "detail": "pins contain functions outside the required reviewed roster",
        }));
    }
    if !missing.is_empty() || !unexpected.is_empty() {
        let report = json!({ "status": "roster_error", "errors": errors });
        return Ok(if !missing.is_empty() {
            PinCheckOutcome::RosterIncomplete(report)
        } else {
            PinCheckOutcome::RosterUnexpected(report)
        });
    }

    let modules = match discover_modules(repo_root) {
        Ok(m) => m,
        Err(err) => {
            return Ok(PinCheckOutcome::Unextractable(json!({
                "status": "unextractable",
                "errors": [{
                    "code": "E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE",
                    "detail": err,
                }],
            })));
        }
    };
    let observed_specs = match extract_spec_fns(repo_root, &modules) {
        Ok(s) => s,
        Err(err) => {
            return Ok(PinCheckOutcome::Unextractable(json!({
                "status": "unextractable",
                "errors": [{
                    "code": "E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE",
                    "detail": err,
                }],
            })));
        }
    };
    let observed_consts = match extract_pub_consts(repo_root, &modules) {
        Ok(c) => c,
        Err(err) => {
            return Ok(PinCheckOutcome::Unextractable(json!({
                "status": "unextractable",
                "errors": [{
                    "code": "E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE",
                    "detail": err,
                }],
            })));
        }
    };

    for (section, pinned_map, observed_keys) in [
        (
            "spec_fns",
            pins_spec_fns,
            observed_specs.keys().cloned().collect::<BTreeSet<_>>(),
        ),
        (
            "consts",
            pins_consts,
            observed_consts.keys().cloned().collect::<BTreeSet<_>>(),
        ),
    ] {
        let pinned_keys: BTreeSet<String> = pinned_map.keys().cloned().collect();
        let sec_missing: Vec<String> = observed_keys.difference(&pinned_keys).cloned().collect();
        let sec_unexpected: Vec<String> = pinned_keys.difference(&observed_keys).cloned().collect();
        if !sec_missing.is_empty() {
            errors.push(json!({
                "code": "E_VERUS_REVIEWED_ROSTER_INCOMPLETE",
                "section": section,
                "missing": sec_missing,
                "detail": format!("production `{section}` have no reviewed-property pin"),
            }));
        }
        if !sec_unexpected.is_empty() {
            errors.push(json!({
                "code": "E_VERUS_REVIEWED_ROSTER_UNEXPECTED",
                "section": section,
                "unexpected": sec_unexpected,
                "detail": format!("pins contain stale `{section}` not present in source"),
            }));
        }
    }
    if !errors.is_empty() {
        let has_missing = errors.iter().any(|e| {
            e.get("code").and_then(Value::as_str) == Some("E_VERUS_REVIEWED_ROSTER_INCOMPLETE")
        });
        let report = json!({ "status": "roster_error", "errors": errors });
        return Ok(if has_missing {
            PinCheckOutcome::RosterIncomplete(report)
        } else {
            PinCheckOutcome::RosterUnexpected(report)
        });
    }

    let mut drifted = Vec::new();
    let mut unextractable = Vec::new();
    let fn_fields = [
        "source",
        "signature",
        "attributes",
        "requires",
        "ensures",
        "decreases",
        "invariant",
        "recommends",
    ];
    for qualified in required {
        let observed = match extract_function(repo_root, &modules, qualified) {
            Ok(o) => o,
            Err(err) => {
                unextractable.push(json!({
                    "code": "E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE",
                    "function": qualified,
                    "detail": err,
                }));
                continue;
            }
        };
        let pinned = pins_functions
            .get(qualified)
            .ok_or_else(|| format!("internal error: missing pinned function `{qualified}`"))?;
        let changes = diff_record(pinned, &observed, &fn_fields);
        if !changes.is_empty() {
            drifted.push(json!({
                "function": qualified,
                "pinned_sha256": pinned.get("sha256").cloned().unwrap_or(Value::Null),
                "observed_sha256": observed.get("sha256").cloned().unwrap_or(Value::Null),
                "changes": changes,
            }));
        }
    }

    for (key, observed) in &observed_specs {
        let pinned = pins_spec_fns
            .get(key)
            .ok_or_else(|| format!("internal error: missing pinned spec_fn `{key}`"))?;
        let changes = diff_record(pinned, observed, &["source", "attributes", "definition"]);
        if !changes.is_empty() {
            drifted.push(json!({
                "spec_fn": key,
                "pinned_sha256": pinned.get("sha256").cloned().unwrap_or(Value::Null),
                "observed_sha256": observed.get("sha256").cloned().unwrap_or(Value::Null),
                "changes": changes,
            }));
        }
    }

    for (key, observed) in &observed_consts {
        let pinned = pins_consts
            .get(key)
            .ok_or_else(|| format!("internal error: missing pinned const `{key}`"))?;
        let changes = diff_record(pinned, observed, &["source", "attributes", "declaration"]);
        if !changes.is_empty() {
            drifted.push(json!({
                "const": key,
                "pinned_sha256": pinned.get("sha256").cloned().unwrap_or(Value::Null),
                "observed_sha256": observed.get("sha256").cloned().unwrap_or(Value::Null),
                "changes": changes,
            }));
        }
    }

    if !unextractable.is_empty() {
        return Ok(PinCheckOutcome::Unextractable(json!({
            "status": "unextractable",
            "errors": unextractable,
        })));
    }
    if !drifted.is_empty() {
        return Ok(PinCheckOutcome::PropertyDrift(json!({
            "status": "drift",
            "errors": [{
                "code": "E_VERUS_REVIEWED_PROPERTY_DRIFT",
                "detail": "reviewed contract surface, spec fn body, or security constant changed; a passing aggregate proof does not preserve the previously reviewed properties. Re-review the clauses, then update scripts/verus-reviewed-properties.json deliberately.",
                "drifted": drifted,
            }],
        })));
    }

    let pins_sha256 = util::sha256_file_hex(pins_path)?;
    Ok(PinCheckOutcome::Match(PinCheckMatch {
        reviewed_functions: required.len(),
        reviewed_spec_fns: observed_specs.len(),
        reviewed_consts: observed_consts.len(),
        pins_sha256,
    }))
}

/// Public in-process API used by `verify_verus.rs` (zero Python subprocesses).
pub fn verify_pins_match(repo_root: &Path) -> Result<PinCheckMatch, String> {
    let pins_path = repo_root.join(DEFAULT_PINS_REL_PATH);
    let required: Vec<String> = REQUIRED_FUNCS.iter().map(|s| (*s).to_string()).collect();
    verify_pins_match_with(repo_root, &pins_path, &required)
}

pub fn verify_pins_match_with(
    repo_root: &Path,
    pins_path: &Path,
    required: &[String],
) -> Result<PinCheckMatch, String> {
    if !pins_path.is_file() {
        return Err(format!(
            "[E_VERUS_REVIEWED_PROPERTY_PINS_MISSING]: missing {}",
            pins_path.display()
        ));
    }
    match check_pins_detailed(repo_root, pins_path, required)? {
        PinCheckOutcome::Match(m) => Ok(m),
        PinCheckOutcome::RosterIncomplete(v) => Err(format!(
            "{}\n[E_VERUS_REVIEWED_ROSTER_INCOMPLETE]: add reviewed-property pins for every required production obligation / spec fn / const",
            serde_json::to_string_pretty(&v).unwrap_or_default()
        )),
        PinCheckOutcome::RosterUnexpected(v) => Err(format!(
            "{}\n[E_VERUS_REVIEWED_ROSTER_UNEXPECTED]: remove stale reviewed-property pins or restore the reviewed roster",
            serde_json::to_string_pretty(&v).unwrap_or_default()
        )),
        PinCheckOutcome::PropertyDrift(v) => Err(format!(
            "{}\n[E_VERUS_REVIEWED_PROPERTY_DRIFT]: reviewed Verus contract surface / spec fn / const changed; re-review and deliberately update {}",
            serde_json::to_string_pretty(&v).unwrap_or_default(),
            pins_path.display()
        )),
        PinCheckOutcome::Unextractable(v) => Err(format!(
            "{}\n[E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE]: cannot extract a reviewed contract for a required obligation",
            serde_json::to_string_pretty(&v).unwrap_or_default()
        )),
    }
}

fn usage() -> &'static str {
    "\
Usage: cargo xtask verus-reviewed-properties <subcommand|flag> [options]

Subcommands / Modes:
  check | --check                Verify scripts/verus-reviewed-properties.json against source
  print-pins | --print-json | extract
                                 Print extracted pins JSON to stdout
  --write                        Write extracted pins JSON to --pins path
  strip-comments <path> [--blank-strings]
                                 Strip comments (and optionally strings/chars) preserving offsets

Options:
  --repo-root <dir>              Repository root (default: auto-detected)
  --pins <path>                  Pins JSON path (default: <repo-root>/scripts/verus-reviewed-properties.json)
  --require <lib::mod::fn>       Required obligation key (repeatable; default: 288 production obligations)
  -h, --help                     Show this help message
"
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    Check,
    PrintPins,
    WritePins,
    StripComments,
}

pub fn run(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        eprint!("{}", usage());
        return Err("missing subcommand or mode flag (try --check or --help)".to_string());
    }
    if args.iter().any(|a| a == "-h" || a == "--help") {
        print!("{}", usage());
        return Ok(());
    }

    let mut mode: Option<Mode> = None;
    let mut repo_root_arg: Option<PathBuf> = None;
    let mut pins_arg: Option<PathBuf> = None;
    let mut required: Vec<String> = Vec::new();
    let mut strip_path: Option<PathBuf> = None;
    let mut blank_strings = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "check" | "--check" => {
                mode = Some(Mode::Check);
                i += 1;
            }
            "print-pins" | "--print-json" | "extract" => {
                mode = Some(Mode::PrintPins);
                i += 1;
            }
            "--write" | "write-pins" => {
                mode = Some(Mode::WritePins);
                i += 1;
            }
            "strip-comments" => {
                mode = Some(Mode::StripComments);
                i += 1;
            }
            "--blank-strings" => {
                blank_strings = true;
                i += 1;
            }
            "--repo-root" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--repo-root requires a path argument".to_string())?;
                repo_root_arg = Some(PathBuf::from(val));
                i += 2;
            }
            "--pins" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--pins requires a path argument".to_string())?;
                pins_arg = Some(PathBuf::from(val));
                i += 2;
            }
            "--require" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--require requires an obligation key".to_string())?;
                required.push(val.clone());
                i += 2;
            }
            other if mode == Some(Mode::StripComments) && strip_path.is_none() && !other.starts_with('-') => {
                strip_path = Some(PathBuf::from(other));
                i += 1;
            }
            other => {
                return Err(format!(
                    "unknown argument `{other}`\n\n{}",
                    usage()
                ));
            }
        }
    }

    let mode = mode.ok_or_else(|| {
        format!(
            "missing mode (`check`, `--check`, `print-pins`, `--print-json`, `extract`, `--write`, or `strip-comments`)\n\n{}",
            usage()
        )
    })?;

    if mode == Mode::StripComments {
        let path = strip_path.ok_or_else(|| "strip-comments requires a file path".to_string())?;
        let src = fs::read_to_string(&path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        let out = if blank_strings {
            strip_comments_and_strings(&src)
        } else {
            strip_comments(&src)
        };
        print!("{out}");
        return Ok(());
    }

    let repo_root = match repo_root_arg {
        Some(p) => p,
        None => util::repo_root()?,
    };
    let pins_path = match pins_arg {
        Some(p) if p.is_absolute() => p,
        Some(p) => {
            if p.is_file() || mode == Mode::WritePins {
                p
            } else {
                repo_root.join(p)
            }
        }
        None => repo_root.join(DEFAULT_PINS_REL_PATH),
    };
    if required.is_empty() {
        required = REQUIRED_FUNCS.iter().map(|s| (*s).to_string()).collect();
    }

    match mode {
        Mode::PrintPins => {
            let pins_val = build_pins_value(&repo_root, &required)?;
            let rendered = serde_json::to_string_pretty(&pins_val)
                .map_err(|e| format!("failed to format pins JSON: {e}"))?;
            println!("{rendered}");
            Ok(())
        }
        Mode::WritePins => {
            let pins_val = build_pins_value(&repo_root, &required)?;
            let rendered = serde_json::to_string_pretty(&pins_val)
                .map_err(|e| format!("failed to format pins JSON: {e}"))?;
            fs::write(&pins_path, format!("{rendered}\n"))
                .map_err(|e| format!("failed to write {}: {e}", pins_path.display()))?;
            let sha = util::sha256_file_hex(&pins_path)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "status": "written",
                    "pins_path": pins_path.display().to_string(),
                    "pins_sha256": sha,
                }))
                .map_err(|e| format!("failed to format write summary: {e}"))?
            );
            Ok(())
        }
        Mode::Check => {
            let outcome = check_pins_detailed(&repo_root, &pins_path, &required)?;
            let json_out = serde_json::to_string_pretty(&outcome.to_json_value())
                .map_err(|e| format!("failed to serialize check report: {e}"))?;
            println!("{json_out}");
            match outcome {
                PinCheckOutcome::Match(_) => Ok(()),
                PinCheckOutcome::RosterIncomplete(_) => {
                    Err("E_VERUS_REVIEWED_ROSTER_INCOMPLETE (exit 10)".to_string())
                }
                PinCheckOutcome::RosterUnexpected(_) => {
                    Err("E_VERUS_REVIEWED_ROSTER_UNEXPECTED (exit 11)".to_string())
                }
                PinCheckOutcome::PropertyDrift(_) => {
                    Err("E_VERUS_REVIEWED_PROPERTY_DRIFT (exit 12)".to_string())
                }
                PinCheckOutcome::Unextractable(_) => {
                    Err("E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE (exit 13)".to_string())
                }
            }
        }
        Mode::StripComments => unreachable!(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify_verus::{run_verify_verus_for_test, VerifyVerusTestConfig};

    const LIB_RS: &str = "pub mod core;\n";
    const CORE_RS: &str = "\
pub fn checked(x: u64) -> u64
    requires
        x <= 100,
    ensures
        result <= 100,
{
    x
}
";

    const FAKE_VERUS_SH: &str = r#"#!/bin/sh
cat <<'EOF'
{
  "verification-results": {
    "is-verifying-entire-crate": true,
    "success": true,
    "verified": 515,
    "errors": 0,
    "encountered-error": false,
    "encountered-vir-error": false
  },
  "func-details": {
    "lib::core::checked": {
      "failed_proof_notes": [],
      "obligation_proof_notes": []
    }
  }
}
EOF
"#;

    struct Fixture {
        _guard: util::TempDirGuard,
        root: PathBuf,
        core_rs: PathBuf,
        pins: PathBuf,
        fake_verus: PathBuf,
    }

    impl Fixture {
        fn new() -> Self {
            let guard = util::TempDirGuard::new("verus-pins-fixture").expect("create temp fixture");
            let root = guard.path().to_path_buf();
            let scripts = root.join("scripts");
            let src = root.join("crates").join("noble-pcc-core").join("src");
            fs::create_dir_all(&scripts).expect("mkdir scripts");
            fs::create_dir_all(&src).expect("mkdir src");
            fs::write(src.join("lib.rs"), LIB_RS).expect("write lib.rs");
            let core_rs = src.join("core.rs");
            fs::write(&core_rs, CORE_RS).expect("write core.rs");

            let fake_verus = root.join("fake-verus");
            fs::write(&fake_verus, FAKE_VERUS_SH).expect("write fake-verus");
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&fake_verus, fs::Permissions::from_mode(0o700))
                    .expect("chmod fake-verus");
            }

            let pins = scripts.join("verus-reviewed-properties.json");
            let f = Self {
                _guard: guard,
                root,
                core_rs,
                pins,
                fake_verus,
            };
            f.write_initial_pins();
            f
        }

        fn write_initial_pins(&self) {
            let req = vec!["lib::core::checked".to_string()];
            let val = build_pins_value(&self.root, &req).expect("build initial pins");
            let s = serde_json::to_string_pretty(&val).expect("serialize pins");
            fs::write(&self.pins, format!("{s}\n")).expect("write pins");
        }

        fn check(&self) -> PinCheckOutcome {
            let req = vec!["lib::core::checked".to_string()];
            check_pins_detailed(&self.root, &self.pins, &req).expect("check_pins_detailed")
        }

        fn run_gate(&self) -> Result<String, String> {
            run_verify_verus_for_test(VerifyVerusTestConfig {
                repo_root: self.root.clone(),
                verus_bin: self.fake_verus.clone(),
                required_funcs: vec!["lib::core::checked".to_string()],
                min_verified: 515,
                run_ast_audit: false,
            })
        }
    }

    #[test]
    fn test_matching_properties_pass() {
        let fixture = Fixture::new();
        let outcome = fixture.check();
        assert_eq!(outcome.exit_code(), 0, "{:?}", outcome);
        assert_eq!(outcome.to_json_value()["status"], "match");
        let gate = fixture.run_gate();
        assert!(gate.is_ok(), "gate failed: {:?}", gate);
    }

    #[test]
    fn test_weakened_postcondition_fails_even_when_aggregate_passes() {
        let fixture = Fixture::new();
        let weakened = CORE_RS.replace("result <= 100", "result <= 1000");
        assert_ne!(weakened, CORE_RS);
        fs::write(&fixture.core_rs, &weakened).expect("write weakened");

        let outcome = fixture.check();
        assert_eq!(outcome.exit_code(), EXIT_PROPERTY_DRIFT);
        let report = outcome.to_json_value();
        assert_eq!(report["status"], "drift");
        let drifted = &report["errors"][0]["drifted"][0];
        assert_eq!(drifted["function"], "lib::core::checked");
        let fields: Vec<&str> = drifted["changes"]
            .as_array()
            .expect("changes array")
            .iter()
            .filter_map(|c| c["field"].as_str())
            .collect();
        assert!(fields.contains(&"ensures"), "fields={fields:?}");

        // The real gate still runs the fake Verus to success; the independent
        // pin check must reject the drift anyway.
        let gate = fixture.run_gate();
        let err = gate.expect_err("gate must reject postcondition drift");
        assert!(
            err.contains("E_VERUS_REVIEWED_PROPERTY_DRIFT"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn test_strengthened_precondition_also_requires_review() {
        let fixture = Fixture::new();
        let strengthened = CORE_RS.replace("x <= 100,", "x <= 50,");
        fs::write(&fixture.core_rs, &strengthened).expect("write strengthened");
        let outcome = fixture.check();
        assert_eq!(outcome.exit_code(), EXIT_PROPERTY_DRIFT);
    }

    #[test]
    fn test_incomplete_reviewed_roster_fails() {
        let fixture = Fixture::new();
        let mut pins: Value =
            serde_json::from_str(&fs::read_to_string(&fixture.pins).expect("read pins"))
                .expect("parse pins");
        pins["functions"] = json!({});
        fs::write(&fixture.pins, serde_json::to_string(&pins).expect("ser")).expect("write");

        let outcome = fixture.check();
        assert_eq!(outcome.exit_code(), EXIT_ROSTER_INCOMPLETE);
        let gate = fixture.run_gate();
        let err = gate.expect_err("gate must reject incomplete roster");
        assert!(
            err.contains("E_VERUS_REVIEWED_ROSTER_INCOMPLETE"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn test_unexpected_pin_fails_closed() {
        let fixture = Fixture::new();
        let mut pins: Value =
            serde_json::from_str(&fs::read_to_string(&fixture.pins).expect("read pins"))
                .expect("parse pins");
        let existing = pins["functions"]["lib::core::checked"].clone();
        pins["functions"]["lib::core::ghost"] = existing;
        fs::write(&fixture.pins, serde_json::to_string(&pins).expect("ser")).expect("write");

        let outcome = fixture.check();
        assert_eq!(outcome.exit_code(), EXIT_ROSTER_UNEXPECTED);
    }

    #[test]
    fn test_missing_source_function_is_unextractable() {
        let fixture = Fixture::new();
        fs::write(&fixture.core_rs, "pub fn other() -> u64 { 0 }\n").expect("write other");
        let outcome = fixture.check();
        assert_eq!(outcome.exit_code(), EXIT_UNEXTRACTABLE);
    }

    #[test]
    fn test_lexer_nested_comments_raw_strings_and_lifetimes() {
        let src = "fn f<'a>(s: &'a str) { /* outer /* inner */ still comment */ let x = r#\"/* not comment */\"#; let c = 'x'; }";
        let no_comments = strip_comments(src);
        assert_eq!(no_comments.chars().count(), src.chars().count());
        assert!(no_comments.contains("&'a str"));
        assert!(no_comments.contains("r#\"/* not comment */\"#"));
        assert!(!no_comments.contains("still comment"));

        let no_strings = strip_comments_and_strings(src);
        assert_eq!(no_strings.chars().count(), src.chars().count());
        assert!(no_strings.contains("&'a str"));
        assert!(!no_strings.contains("not comment"));
        assert!(!no_strings.contains("'x'"));
    }

    #[test]
    fn test_live_repo_pins_bit_for_bit_identical() {
        let root = util::repo_root().expect("repo_root");
        let pins_path = root.join(DEFAULT_PINS_REL_PATH);
        let req: Vec<String> = REQUIRED_FUNCS.iter().map(|s| (*s).to_string()).collect();

        // 1. Check matches committed pins with exact counts.
        let m = verify_pins_match(&root).expect("live pins must match");
        assert_eq!(m.reviewed_functions, REQUIRED_FUNCS.len());
        assert_eq!(m.reviewed_spec_fns, 654);
        assert_eq!(m.reviewed_consts, 394);

        // 2. Regenerated JSON must have bit-for-bit identical SHA-256 to committed file.
        let generated = build_pins_value(&root, &req).expect("build_pins_value");
        let rendered = format!(
            "{}\n",
            serde_json::to_string_pretty(&generated).expect("pretty")
        );
        let expected_sha = util::sha256_file_hex(&pins_path).expect("hash committed pins");
        assert_eq!(util::sha256_hex(rendered.as_bytes()), expected_sha);
        assert_eq!(m.pins_sha256, expected_sha);

        // 3. `spec_parse_pt_note_stream` must remain 100% un-truncated.
        let spec_def = generated["spec_fns"]["lib::pvh_pt_audit::spec_parse_pt_note_stream"]
            ["definition"]
            .as_str()
            .expect("spec_parse_pt_note_stream definition");
        assert!(
            spec_def.contains("decreases") && spec_def.ends_with('}'),
            "spec_parse_pt_note_stream truncated: {spec_def}"
        );
        assert!(
            spec_def.len() > 200,
            "spec_parse_pt_note_stream unexpectedly short: {spec_def}"
        );
    }
}
