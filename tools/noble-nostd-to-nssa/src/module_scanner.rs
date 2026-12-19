#![forbid(unsafe_code)]
//! Mechanical `#![no_std]` Rust Module Lexer, Attribute Filter & Constant/Type/Function Scanner.
//!
//! Safely ingests real `#![no_std]` Rust source files (including Verus
//! `#[cfg(verus_keep_ghost)]` / `#[cfg_attr(verus_keep_ghost, ...)]` / `verus! { ... }`
//! annotations, `#[cfg(test)]`, `pub const`, `pub enum`, `pub struct`, `use`, and doc comments),
//! resolving scalar `const` expressions, unit `enum` discriminants, POD `struct` definitions,
//! and extracting every executable top-level function with exact source spans.

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};

/// Byte + 1-based line/column span in the original UTF-8 Rust source.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceSpan {
    pub line: usize,
    pub col: usize,
    pub start: usize,
    pub end: usize,
}

/// Scalar integer literal suffix captured during lexing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntSuffix {
    None,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

/// Token kind produced by the UTF-8-safe `#![no_std]` Rust lexer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Ident(String),
    IntLit {
        value: u128,
        suffix: IntSuffix,
    },
    FloatLit(String),
    ByteLit(u8),
    CharLit(char),
    StrLit(String),
    ByteStrLit(Vec<u8>),
    Lifetime(String),
    // Multi-char punctuation
    ColonColon, // ::
    Arrow,      // ->
    FatArrow,   // =>
    DotDotEq,   // ..=
    DotDot,     // ..
    EqEq,       // ==
    NotEq,      // !=
    LtEq,       // <=
    GtEq,       // >=
    AndAnd,     // &&
    OrOr,       // ||
    Shl,        // <<
    Shr,        // >>
    PlusEq,     // +=
    MinusEq,    // -=
    StarEq,     // *=
    SlashEq,    // /=
    PercentEq,  // %=
    AndEq,      // &=
    OrEq,       // |=
    CaretEq,    // ^=
    ShlEq,      // <<=
    ShrEq,      // >>=
    // Single-char punctuation
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Semi,
    Colon,
    Comma,
    Dot,
    Hash,
    Bang,
    Question,
    Eq,
    Lt,
    Gt,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Tilde,
    At,
    Dollar,
}

/// A single lexed token with its exact [`SourceSpan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: SourceSpan,
}

/// Structured error emitted when lexing or scanning a `#![no_std]` Rust module fails.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScanError {
    pub code: String,
    pub line: usize,
    pub col: usize,
    pub message: String,
}

impl ScanError {
    pub fn new(code: &str, line: usize, col: usize, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            line,
            col,
            message: message.into(),
        }
    }
}

impl fmt::Display for ScanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (line {}, col {}): {}", self.code, self.line, self.col, self.message)
    }
}

impl std::error::Error for ScanError {}

/// Resolved integer `const` declaration extracted from a `#![no_std]` module.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScannedConst {
    pub name: String,
    pub ty_name: String,
    pub value: i128,
    pub span: SourceSpan,
}

/// Extracted `enum` declaration with unit-variant discriminants (if unit-only).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScannedEnum {
    pub name: String,
    pub is_unit_only: bool,
    pub variants: BTreeMap<String, u64>,
    pub variant_order: Vec<String>,
    pub span: SourceSpan,
}

/// Extracted POD `struct` declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScannedStruct {
    pub name: String,
    pub fields: Vec<(String, String)>,
    pub span: SourceSpan,
}

/// Extracted parameter of a top-level function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScannedParam {
    pub is_mut: bool,
    pub name: String,
    pub ty_tokens: Vec<Token>,
    pub ty_text: String,
    pub span: SourceSpan,
}

/// Extracted top-level executable function from a `#![no_std]` Rust module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScannedFunction {
    pub name: String,
    pub is_pub: bool,
    pub is_const: bool,
    pub is_unsafe: bool,
    pub has_generics: bool,
    pub params: Vec<ScannedParam>,
    pub ret_tokens: Vec<Token>,
    pub ret_text: String,
    pub body_tokens: Vec<Token>,
    pub span: SourceSpan,
    pub raw_source: String,
}

/// Complete scanned representation of a `#![no_std]` Rust source file.
#[derive(Clone, Debug)]
pub struct ScannedModule {
    pub source_blake3: String,
    pub inner_attributes: Vec<String>,
    pub consts: BTreeMap<String, ScannedConst>,
    pub enums: BTreeMap<String, ScannedEnum>,
    pub structs: BTreeMap<String, ScannedStruct>,
    pub functions: Vec<ScannedFunction>,
    pub stripped_verus_items: usize,
    pub stripped_test_items: usize,
}

/// Classification of an outer `#[...]` attribute for Verus/test stripping.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OuterAttrDisposition {
    /// `#[cfg(verus_keep_ghost)]` — skip the entire attached item or statement.
    StripVerusGhostItem,
    /// `#[cfg(test)]` — skip the entire attached item.
    StripTestItem,
    /// `#[cfg_attr(verus_keep_ghost, ...)]` — strip attribute only, keep real Rust item.
    StripVerusAttrOnly,
    /// Standard Rust attribute (`#[inline]`, `#[derive(...)]`, `#[must_use]`, etc.) — keep item.
    KeepItem,
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
        }
    }

    fn peek_char(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn peek_char_at(&self, byte_offset: usize) -> Option<char> {
        self.src.get(byte_offset..)?.chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek_char()?;
        self.pos = self.pos.saturating_add(ch.len_utf8());
        if ch == '\n' {
            self.line = self.line.saturating_add(1);
            self.col = 1;
        } else {
            self.col = self.col.saturating_add(1);
        }
        Some(ch)
    }

    fn starts_with(&self, pat: &str) -> bool {
        self.src[self.pos..].starts_with(pat)
    }

    fn skip_ws_and_comments(&mut self) -> Result<(), ScanError> {
        loop {
            while let Some(ch) = self.peek_char() {
                if ch.is_whitespace() {
                    let _ = self.bump();
                } else {
                    break;
                }
            }
            if self.starts_with("//") {
                while let Some(ch) = self.bump() {
                    if ch == '\n' {
                        break;
                    }
                }
                continue;
            }
            if self.starts_with("/*") {
                let start_line = self.line;
                let start_col = self.col;
                let _ = self.bump();
                let _ = self.bump();
                let mut depth: usize = 1;
                while depth > 0 {
                    if self.starts_with("/*") {
                        let _ = self.bump();
                        let _ = self.bump();
                        depth = depth.saturating_add(1);
                    } else if self.starts_with("*/") {
                        let _ = self.bump();
                        let _ = self.bump();
                        depth = depth.saturating_sub(1);
                    } else if self.bump().is_none() {
                        return Err(ScanError::new(
                            "E_NOSTD_LEX_UNTERMINATED_COMMENT",
                            start_line,
                            start_col,
                            "unterminated nested block comment `/*`",
                        ));
                    }
                }
                continue;
            }
            break;
        }
        Ok(())
    }

    fn lex_escape(&mut self, start_line: usize, start_col: usize) -> Result<char, ScanError> {
        let esc = self.bump().ok_or_else(|| {
            ScanError::new(
                "E_NOSTD_LEX_UNTERMINATED_ESCAPE",
                start_line,
                start_col,
                "unexpected EOF in escape sequence",
            )
        })?;
        match esc {
            'n' => Ok('\n'),
            'r' => Ok('\r'),
            't' => Ok('\t'),
            '0' => Ok('\0'),
            '\\' => Ok('\\'),
            '\'' => Ok('\''),
            '"' => Ok('"'),
            'x' => {
                let h1 = self.bump().and_then(|c| c.to_digit(16)).ok_or_else(|| {
                    ScanError::new(
                        "E_NOSTD_LEX_BAD_ESCAPE",
                        self.line,
                        self.col,
                        "invalid hex escape",
                    )
                })?;
                let h2 = self.bump().and_then(|c| c.to_digit(16)).ok_or_else(|| {
                    ScanError::new(
                        "E_NOSTD_LEX_BAD_ESCAPE",
                        self.line,
                        self.col,
                        "invalid hex escape",
                    )
                })?;
                let byte = (h1 << 4) | h2;
                Ok(char::from(byte as u8))
            }
            'u' => {
                if self.bump() != Some('{') {
                    return Err(ScanError::new(
                        "E_NOSTD_LEX_BAD_ESCAPE",
                        self.line,
                        self.col,
                        "expected `{` after `\\u`",
                    ));
                }
                let mut val: u32 = 0;
                let mut digits: usize = 0;
                while let Some(c) = self.bump() {
                    if c == '}' {
                        break;
                    }
                    if c == '_' {
                        continue;
                    }
                    let d = c.to_digit(16).ok_or_else(|| {
                        ScanError::new(
                            "E_NOSTD_LEX_BAD_ESCAPE",
                            self.line,
                            self.col,
                            "invalid unicode escape digit",
                        )
                    })?;
                    val = val.wrapping_mul(16).wrapping_add(d);
                    digits = digits.saturating_add(1);
                }
                if digits == 0 {
                    return Err(ScanError::new(
                        "E_NOSTD_LEX_BAD_ESCAPE",
                        self.line,
                        self.col,
                        "empty unicode escape",
                    ));
                }
                char::from_u32(val).ok_or_else(|| {
                    ScanError::new(
                        "E_NOSTD_LEX_BAD_ESCAPE",
                        self.line,
                        self.col,
                        "invalid unicode scalar value",
                    )
                })
            }
            other => Ok(other),
        }
    }

    fn lex_raw_string(&mut self, is_byte: bool, start: usize, line: usize, col: usize) -> Result<Token, ScanError> {
        let mut hashes: usize = 0;
        while self.peek_char() == Some('#') {
            let _ = self.bump();
            hashes = hashes.saturating_add(1);
        }
        if self.bump() != Some('"') {
            return Err(ScanError::new(
                "E_NOSTD_LEX_BAD_RAW_STR",
                line,
                col,
                "expected `\"` in raw string literal",
            ));
        }
        let content_start = self.pos;
        loop {
            let ch = self.bump().ok_or_else(|| {
                ScanError::new(
                    "E_NOSTD_LEX_UNTERMINATED_STR",
                    line,
                    col,
                    "unterminated raw string literal",
                )
            })?;
            if ch == '"' {
                let content_end = self.pos.saturating_sub(1);
                let mut matched = 0usize;
                let saved_pos = self.pos;
                let saved_line = self.line;
                let saved_col = self.col;
                while matched < hashes && self.peek_char() == Some('#') {
                    let _ = self.bump();
                    matched = matched.saturating_add(1);
                }
                if matched == hashes {
                    let text = self.src[content_start..content_end].to_string();
                    let kind = if is_byte {
                        TokenKind::ByteStrLit(text.into_bytes())
                    } else {
                        TokenKind::StrLit(text)
                    };
                    return Ok(Token {
                        kind,
                        span: SourceSpan {
                            line,
                            col,
                            start,
                            end: self.pos,
                        },
                    });
                }
                self.pos = saved_pos;
                self.line = saved_line;
                self.col = saved_col;
            }
        }
    }

    fn lex_quoted_string(&mut self, is_byte: bool, start: usize, line: usize, col: usize) -> Result<Token, ScanError> {
        let _ = self.bump(); // opening "
        let mut out = String::new();
        loop {
            let ch = self.bump().ok_or_else(|| {
                ScanError::new(
                    "E_NOSTD_LEX_UNTERMINATED_STR",
                    line,
                    col,
                    "unterminated string literal",
                )
            })?;
            match ch {
                '"' => {
                    let kind = if is_byte {
                        TokenKind::ByteStrLit(out.into_bytes())
                    } else {
                        TokenKind::StrLit(out)
                    };
                    return Ok(Token {
                        kind,
                        span: SourceSpan {
                            line,
                            col,
                            start,
                            end: self.pos,
                        },
                    });
                }
                '\\' => {
                    if self.peek_char() == Some('\n') {
                        let _ = self.bump();
                        while matches!(self.peek_char(), Some(' ' | '\t' | '\r' | '\n')) {
                            let _ = self.bump();
                        }
                    } else {
                        let c = self.lex_escape(line, col)?;
                        out.push(c);
                    }
                }
                other => out.push(other),
            }
        }
    }

    fn lex_number(&mut self, start: usize, line: usize, col: usize) -> Result<Token, ScanError> {
        let mut radix: u32 = 10;
        let mut is_float = false;
        let mut digits = String::new();

        if self.starts_with("0x") || self.starts_with("0X") {
            let _ = self.bump();
            let _ = self.bump();
            radix = 16;
            while let Some(c) = self.peek_char() {
                if c.is_ascii_hexdigit() || c == '_' {
                    let _ = self.bump();
                    if c != '_' {
                        digits.push(c);
                    }
                } else {
                    break;
                }
            }
        } else if self.starts_with("0b") || self.starts_with("0B") {
            let _ = self.bump();
            let _ = self.bump();
            radix = 2;
            while let Some(c) = self.peek_char() {
                if c == '0' || c == '1' || c == '_' {
                    let _ = self.bump();
                    if c != '_' {
                        digits.push(c);
                    }
                } else {
                    break;
                }
            }
        } else if self.starts_with("0o") || self.starts_with("0O") {
            let _ = self.bump();
            let _ = self.bump();
            radix = 8;
            while let Some(c) = self.peek_char() {
                if ('0'..='7').contains(&c) || c == '_' {
                    let _ = self.bump();
                    if c != '_' {
                        digits.push(c);
                    }
                } else {
                    break;
                }
            }
        } else {
            while let Some(c) = self.peek_char() {
                if c.is_ascii_digit() || c == '_' {
                    let _ = self.bump();
                    if c != '_' {
                        digits.push(c);
                    }
                } else {
                    break;
                }
            }
            // Check decimal float: '.' followed by ASCII digit (NOT '..' and NOT '.method()')
            if self.peek_char() == Some('.') {
                if let Some(next_ch) = self.peek_char_at(self.pos.saturating_add(1)) {
                    if next_ch.is_ascii_digit() {
                        is_float = true;
                        let _ = self.bump();
                        while let Some(c) = self.peek_char() {
                            if c.is_ascii_digit() || c == '_' {
                                let _ = self.bump();
                            } else {
                                break;
                            }
                        }
                    }
                }
            }
            // Check exponent (e.g. 1e5, 1.0e-3)
            if matches!(self.peek_char(), Some('e' | 'E')) {
                is_float = true;
                let _ = self.bump();
                if matches!(self.peek_char(), Some('+' | '-')) {
                    let _ = self.bump();
                }
                while let Some(c) = self.peek_char() {
                    if c.is_ascii_digit() || c == '_' {
                        let _ = self.bump();
                    } else {
                        break;
                    }
                }
            }
        }

        // Read optional type suffix (u8..usize, i8..isize, f32, f64, int, nat)
        let suffix_start = self.pos;
        while let Some(c) = self.peek_char() {
            if c.is_ascii_alphanumeric() || c == '_' {
                let _ = self.bump();
            } else {
                break;
            }
        }
        let suffix_str = &self.src[suffix_start..self.pos];
        if is_float || suffix_str == "f32" || suffix_str == "f64" {
            return Ok(Token {
                kind: TokenKind::FloatLit(self.src[start..self.pos].to_string()),
                span: SourceSpan {
                    line,
                    col,
                    start,
                    end: self.pos,
                },
            });
        }

        let suffix = match suffix_str {
            "" => IntSuffix::None,
            "u8" => IntSuffix::U8,
            "u16" => IntSuffix::U16,
            "u32" => IntSuffix::U32,
            "u64" => IntSuffix::U64,
            "u128" => IntSuffix::U128,
            "usize" => IntSuffix::Usize,
            "i8" => IntSuffix::I8,
            "i16" => IntSuffix::I16,
            "i32" => IntSuffix::I32,
            "i64" => IntSuffix::I64,
            "i128" => IntSuffix::I128,
            "isize" => IntSuffix::Isize,
            // Verus ghost integer literals (`int` / `nat`) can appear inside `#[cfg_attr(verus_keep_ghost, ...)]`
            "int" | "nat" => IntSuffix::None,
            other => {
                return Err(ScanError::new(
                    "E_NOSTD_LEX_BAD_INT_SUFFIX",
                    line,
                    col,
                    format!("unsupported integer literal suffix `{other}`"),
                ));
            }
        };

        if digits.is_empty() {
            return Err(ScanError::new(
                "E_NOSTD_LEX_BAD_INT",
                line,
                col,
                "integer literal has no digits",
            ));
        }

        let value = u128::from_str_radix(&digits, radix).map_err(|_| {
            ScanError::new(
                "E_NOSTD_LEX_INT_OVERFLOW",
                line,
                col,
                format!("integer literal `{digits}` overflows u128"),
            )
        })?;

        Ok(Token {
            kind: TokenKind::IntLit { value, suffix },
            span: SourceSpan {
                line,
                col,
                start,
                end: self.pos,
            },
        })
    }

    fn lex_all(mut self) -> Result<Vec<Token>, ScanError> {
        let mut tokens = Vec::new();
        loop {
            self.skip_ws_and_comments()?;
            let Some(ch) = self.peek_char() else {
                break;
            };
            let start = self.pos;
            let line = self.line;
            let col = self.col;

            // Byte / raw string / byte char prefixes: b'...', b"...", br#"..."#, r#"..."#
            if ch == 'b' {
                let next1 = self.peek_char_at(self.pos.saturating_add(1));
                if next1 == Some('\'') {
                    let _ = self.bump(); // b
                    let _ = self.bump(); // '
                    let byte_ch = if self.peek_char() == Some('\\') {
                        let _ = self.bump();
                        self.lex_escape(line, col)?
                    } else {
                        self.bump().ok_or_else(|| {
                            ScanError::new(
                                "E_NOSTD_LEX_UNTERMINATED_CHAR",
                                line,
                                col,
                                "unterminated byte literal",
                            )
                        })?
                    };
                    if self.bump() != Some('\'') {
                        return Err(ScanError::new(
                            "E_NOSTD_LEX_UNTERMINATED_CHAR",
                            line,
                            col,
                            "expected closing `'` in byte literal",
                        ));
                    }
                    let b = u8::try_from(u32::from(byte_ch)).map_err(|_| {
                        ScanError::new(
                            "E_NOSTD_LEX_NON_ASCII_BYTE",
                            line,
                            col,
                            "byte literal must be ASCII",
                        )
                    })?;
                    tokens.push(Token {
                        kind: TokenKind::ByteLit(b),
                        span: SourceSpan {
                            line,
                            col,
                            start,
                            end: self.pos,
                        },
                    });
                    continue;
                } else if next1 == Some('"') {
                    let _ = self.bump(); // b
                    tokens.push(self.lex_quoted_string(true, start, line, col)?);
                    continue;
                } else if next1 == Some('r') {
                    let next2 = self.peek_char_at(self.pos.saturating_add(2));
                    if matches!(next2, Some('#' | '"')) {
                        let _ = self.bump(); // b
                        let _ = self.bump(); // r
                        tokens.push(self.lex_raw_string(true, start, line, col)?);
                        continue;
                    }
                }
            }
            if ch == 'r' {
                let next1 = self.peek_char_at(self.pos.saturating_add(1));
                if matches!(next1, Some('#' | '"')) {
                    // Check `r#ident` raw identifier vs `r#"..."#` raw string
                    if next1 == Some('"') {
                        let _ = self.bump();
                        tokens.push(self.lex_raw_string(false, start, line, col)?);
                        continue;
                    }
                    // Peek past all '#'
                    let mut p = self.pos.saturating_add(1);
                    while self.bytes.get(p) == Some(&b'#') {
                        p = p.saturating_add(1);
                    }
                    if self.bytes.get(p) == Some(&b'"') {
                        let _ = self.bump();
                        tokens.push(self.lex_raw_string(false, start, line, col)?);
                        continue;
                    }
                }
            }

            if ch == '"' {
                tokens.push(self.lex_quoted_string(false, start, line, col)?);
                continue;
            }

            // Char literal vs lifetime
            if ch == '\'' {
                let after_quote = self.pos.saturating_add(1);
                let next1 = self.peek_char_at(after_quote);
                let is_char_lit = match next1 {
                    Some('\\') => true,
                    Some(c) => {
                        let after_c = after_quote.saturating_add(c.len_utf8());
                        self.peek_char_at(after_c) == Some('\'')
                    }
                    None => false,
                };
                if is_char_lit {
                    let _ = self.bump(); // '
                    let c = if self.peek_char() == Some('\\') {
                        let _ = self.bump();
                        self.lex_escape(line, col)?
                    } else {
                        self.bump().ok_or_else(|| {
                            ScanError::new(
                                "E_NOSTD_LEX_UNTERMINATED_CHAR",
                                line,
                                col,
                                "unterminated char literal",
                            )
                        })?
                    };
                    if self.bump() != Some('\'') {
                        return Err(ScanError::new(
                            "E_NOSTD_LEX_UNTERMINATED_CHAR",
                            line,
                            col,
                            "expected closing `'` in char literal",
                        ));
                    }
                    tokens.push(Token {
                        kind: TokenKind::CharLit(c),
                        span: SourceSpan {
                            line,
                            col,
                            start,
                            end: self.pos,
                        },
                    });
                } else {
                    let _ = self.bump(); // '
                    let id_start = self.pos;
                    while let Some(c) = self.peek_char() {
                        if c.is_ascii_alphanumeric() || c == '_' {
                            let _ = self.bump();
                        } else {
                            break;
                        }
                    }
                    let lt = self.src[id_start..self.pos].to_string();
                    tokens.push(Token {
                        kind: TokenKind::Lifetime(lt),
                        span: SourceSpan {
                            line,
                            col,
                            start,
                            end: self.pos,
                        },
                    });
                }
                continue;
            }

            // Numbers
            if ch.is_ascii_digit() {
                tokens.push(self.lex_number(start, line, col)?);
                continue;
            }

            // Identifiers / keywords (UTF-8 safe)
            if ch == '_' || ch.is_alphabetic() {
                let _ = self.bump();
                while let Some(c) = self.peek_char() {
                    if c == '_' || c.is_alphanumeric() {
                        let _ = self.bump();
                    } else {
                        break;
                    }
                }
                let ident = self.src[start..self.pos].to_string();
                tokens.push(Token {
                    kind: TokenKind::Ident(ident),
                    span: SourceSpan {
                        line,
                        col,
                        start,
                        end: self.pos,
                    },
                });
                continue;
            }

            // Multi-char punctuation (3-char first, then 2-char, then 1-char)
            let kind = if self.starts_with("..=") {
                let _ = self.bump();
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::DotDotEq
            } else if self.starts_with("<<=") {
                let _ = self.bump();
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::ShlEq
            } else if self.starts_with(">>=") {
                let _ = self.bump();
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::ShrEq
            } else if self.starts_with("::") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::ColonColon
            } else if self.starts_with("->") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::Arrow
            } else if self.starts_with("=>") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::FatArrow
            } else if self.starts_with("..") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::DotDot
            } else if self.starts_with("==") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::EqEq
            } else if self.starts_with("!=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::NotEq
            } else if self.starts_with("<=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::LtEq
            } else if self.starts_with(">=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::GtEq
            } else if self.starts_with("&&") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::AndAnd
            } else if self.starts_with("||") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::OrOr
            } else if self.starts_with("<<") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::Shl
            } else if self.starts_with(">>") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::Shr
            } else if self.starts_with("+=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::PlusEq
            } else if self.starts_with("-=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::MinusEq
            } else if self.starts_with("*=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::StarEq
            } else if self.starts_with("/=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::SlashEq
            } else if self.starts_with("%=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::PercentEq
            } else if self.starts_with("&=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::AndEq
            } else if self.starts_with("|=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::OrEq
            } else if self.starts_with("^=") {
                let _ = self.bump();
                let _ = self.bump();
                TokenKind::CaretEq
            } else {
                let c = self.bump().ok_or_else(|| {
                    ScanError::new("E_NOSTD_LEX_EOF", line, col, "unexpected EOF")
                })?;
                match c {
                    '(' => TokenKind::LParen,
                    ')' => TokenKind::RParen,
                    '{' => TokenKind::LBrace,
                    '}' => TokenKind::RBrace,
                    '[' => TokenKind::LBracket,
                    ']' => TokenKind::RBracket,
                    ';' => TokenKind::Semi,
                    ':' => TokenKind::Colon,
                    ',' => TokenKind::Comma,
                    '.' => TokenKind::Dot,
                    '#' => TokenKind::Hash,
                    '!' => TokenKind::Bang,
                    '?' => TokenKind::Question,
                    '=' => TokenKind::Eq,
                    '<' => TokenKind::Lt,
                    '>' => TokenKind::Gt,
                    '+' => TokenKind::Plus,
                    '-' => TokenKind::Minus,
                    '*' => TokenKind::Star,
                    '/' => TokenKind::Slash,
                    '%' => TokenKind::Percent,
                    '&' => TokenKind::Amp,
                    '|' => TokenKind::Pipe,
                    '^' => TokenKind::Caret,
                    '~' => TokenKind::Tilde,
                    '@' => TokenKind::At,
                    '$' => TokenKind::Dollar,
                    other => {
                        return Err(ScanError::new(
                            "E_NOSTD_LEX_UNEXPECTED_CHAR",
                            line,
                            col,
                            format!("unexpected character `{other}`"),
                        ));
                    }
                }
            };

            tokens.push(Token {
                kind,
                span: SourceSpan {
                    line,
                    col,
                    start,
                    end: self.pos,
                },
            });
        }
        Ok(tokens)
    }
}

/// Tokenize a UTF-8 `#![no_std]` Rust source string.
pub fn lex_rust_tokens(src: &str) -> Result<Vec<Token>, ScanError> {
    Lexer::new(src).lex_all()
}

/// Advance past a balanced delimiter group starting at `tokens[*pos]` (`{...}`, `(...)`, `[...]`).
/// Returns the slice indices `(open_idx, close_idx)` inclusive.
pub fn skip_balanced_group(tokens: &[Token], pos: &mut usize) -> Result<(usize, usize), ScanError> {
    let open_idx = *pos;
    let tok = tokens.get(open_idx).ok_or_else(|| {
        ScanError::new("E_NOSTD_SCAN_EOF", 1, 1, "expected opening delimiter")
    })?;
    let (open_k, close_k) = match tok.kind {
        TokenKind::LBrace => (TokenKind::LBrace, TokenKind::RBrace),
        TokenKind::LParen => (TokenKind::LParen, TokenKind::RParen),
        TokenKind::LBracket => (TokenKind::LBracket, TokenKind::RBracket),
        _ => {
            return Err(ScanError::new(
                "E_NOSTD_SCAN_DELIM",
                tok.span.line,
                tok.span.col,
                "expected opening `{`, `(`, or `[`",
            ));
        }
    };
    let mut depth: usize = 0;
    let mut idx = open_idx;
    while idx < tokens.len() {
        if tokens[idx].kind == open_k {
            depth = depth.saturating_add(1);
        } else if tokens[idx].kind == close_k {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                *pos = idx.saturating_add(1);
                return Ok((open_idx, idx));
            }
        }
        idx = idx.saturating_add(1);
    }
    Err(ScanError::new(
        "E_NOSTD_SCAN_UNBALANCED",
        tok.span.line,
        tok.span.col,
        "unterminated balanced delimiter group",
    ))
}

/// Classify an outer attribute's interior tokens (the tokens inside `#[ ... ]`).
pub fn classify_outer_attr_tokens(inner: &[Token]) -> OuterAttrDisposition {
    let Some(first) = inner.first() else {
        return OuterAttrDisposition::KeepItem;
    };
    if let TokenKind::Ident(name) = &first.kind {
        if name == "cfg" {
            // Check inside `cfg(...)`
            if inner.len() >= 3 && inner[1].kind == TokenKind::LParen {
                let mut has_verus_ghost = false;
                let mut has_test = false;
                let mut has_not = false;
                for t in &inner[2..inner.len().saturating_sub(1)] {
                    if let TokenKind::Ident(id) = &t.kind {
                        if id == "verus_keep_ghost" {
                            has_verus_ghost = true;
                        } else if id == "test" {
                            has_test = true;
                        } else if id == "not" {
                            has_not = true;
                        }
                    }
                }
                if has_verus_ghost && !has_not {
                    return OuterAttrDisposition::StripVerusGhostItem;
                }
                if has_test && !has_not {
                    return OuterAttrDisposition::StripTestItem;
                }
            }
        } else if name == "cfg_attr"
            && inner.len() >= 3
            && inner[1].kind == TokenKind::LParen
        {
            if let Some(Token {
                kind: TokenKind::Ident(pred),
                span: _,
            }) = inner.get(2)
            {
                if pred == "verus_keep_ghost" {
                    return OuterAttrDisposition::StripVerusAttrOnly;
                }
            }
        }
    }
    OuterAttrDisposition::KeepItem
}

/// Parse consecutive outer `#[...]` attributes starting at `*pos`, returning their combined
/// disposition (whether the attached item/statement should be stripped as Verus ghost or test).
pub fn parse_outer_attributes(
    tokens: &[Token],
    pos: &mut usize,
) -> Result<OuterAttrDisposition, ScanError> {
    let mut disposition = OuterAttrDisposition::KeepItem;
    while *pos + 1 < tokens.len()
        && tokens[*pos].kind == TokenKind::Hash
        && tokens[*pos + 1].kind == TokenKind::LBracket
    {
        *pos = pos.saturating_add(1); // skip '#'
        let (open_idx, close_idx) = skip_balanced_group(tokens, pos)?;
        let inner = &tokens[open_idx.saturating_add(1)..close_idx];
        match classify_outer_attr_tokens(inner) {
            OuterAttrDisposition::StripVerusGhostItem => {
                disposition = OuterAttrDisposition::StripVerusGhostItem;
            }
            OuterAttrDisposition::StripTestItem => {
                if disposition != OuterAttrDisposition::StripVerusGhostItem {
                    disposition = OuterAttrDisposition::StripTestItem;
                }
            }
            OuterAttrDisposition::StripVerusAttrOnly | OuterAttrDisposition::KeepItem => {}
        }
    }
    Ok(disposition)
}

/// Evaluate a pure integer constant expression from a token slice (supporting earlier `const`s,
/// primitive `T::MAX`/`T::MIN`, arithmetic, shifts, bitwise ops, casts, and parentheses).
pub fn eval_const_expr(
    tokens: &[Token],
    consts: &BTreeMap<String, ScannedConst>,
) -> Option<i128> {
    let mut p = ConstExprParser {
        tokens,
        pos: 0,
        consts,
    };
    let val = p.parse_bitor()?;
    if p.pos != p.tokens.len() {
        return None;
    }
    Some(val)
}

struct ConstExprParser<'a> {
    tokens: &'a [Token],
    pos: usize,
    consts: &'a BTreeMap<String, ScannedConst>,
}

impl<'a> ConstExprParser<'a> {
    fn peek(&self) -> Option<&TokenKind> {
        self.tokens.get(self.pos).map(|t| &t.kind)
    }

    fn parse_bitor(&mut self) -> Option<i128> {
        let mut lhs = self.parse_bitxor()?;
        while self.peek() == Some(&TokenKind::Pipe) {
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_bitxor()?;
            lhs |= rhs;
        }
        Some(lhs)
    }

    fn parse_bitxor(&mut self) -> Option<i128> {
        let mut lhs = self.parse_bitand()?;
        while self.peek() == Some(&TokenKind::Caret) {
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_bitand()?;
            lhs ^= rhs;
        }
        Some(lhs)
    }

    fn parse_bitand(&mut self) -> Option<i128> {
        let mut lhs = self.parse_shift()?;
        while self.peek() == Some(&TokenKind::Amp) {
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_shift()?;
            lhs &= rhs;
        }
        Some(lhs)
    }

    fn parse_shift(&mut self) -> Option<i128> {
        let mut lhs = self.parse_add_sub()?;
        loop {
            match self.peek() {
                Some(TokenKind::Shl) => {
                    self.pos = self.pos.saturating_add(1);
                    let rhs = self.parse_add_sub()?;
                    let sh = u32::try_from(rhs).ok()?;
                    if sh >= 128 {
                        return None;
                    }
                    lhs = lhs.wrapping_shl(sh);
                }
                Some(TokenKind::Shr) => {
                    self.pos = self.pos.saturating_add(1);
                    let rhs = self.parse_add_sub()?;
                    let sh = u32::try_from(rhs).ok()?;
                    if sh >= 128 {
                        return None;
                    }
                    lhs = lhs.wrapping_shr(sh);
                }
                _ => break,
            }
        }
        Some(lhs)
    }

    fn parse_add_sub(&mut self) -> Option<i128> {
        let mut lhs = self.parse_mul_div()?;
        loop {
            match self.peek() {
                Some(TokenKind::Plus) => {
                    self.pos = self.pos.saturating_add(1);
                    let rhs = self.parse_mul_div()?;
                    lhs = lhs.checked_add(rhs)?;
                }
                Some(TokenKind::Minus) => {
                    self.pos = self.pos.saturating_add(1);
                    let rhs = self.parse_mul_div()?;
                    lhs = lhs.checked_sub(rhs)?;
                }
                _ => break,
            }
        }
        Some(lhs)
    }

    fn parse_mul_div(&mut self) -> Option<i128> {
        let mut lhs = self.parse_cast()?;
        loop {
            match self.peek() {
                Some(TokenKind::Star) => {
                    self.pos = self.pos.saturating_add(1);
                    let rhs = self.parse_cast()?;
                    lhs = lhs.checked_mul(rhs)?;
                }
                Some(TokenKind::Slash) => {
                    self.pos = self.pos.saturating_add(1);
                    let rhs = self.parse_cast()?;
                    if rhs == 0 {
                        return None;
                    }
                    lhs = lhs.checked_div(rhs)?;
                }
                Some(TokenKind::Percent) => {
                    self.pos = self.pos.saturating_add(1);
                    let rhs = self.parse_cast()?;
                    if rhs == 0 {
                        return None;
                    }
                    lhs = lhs.checked_rem(rhs)?;
                }
                _ => break,
            }
        }
        Some(lhs)
    }

    fn parse_cast(&mut self) -> Option<i128> {
        let mut val = self.parse_unary()?;
        while matches!(self.peek(), Some(TokenKind::Ident(s)) if s == "as") {
            self.pos = self.pos.saturating_add(1);
            let Some(TokenKind::Ident(ty)) = self.peek() else {
                return None;
            };
            let ty_s = ty.clone();
            self.pos = self.pos.saturating_add(1);
            val = match ty_s.as_str() {
                "u8" => i128::from(val as u8),
                "u16" => i128::from(val as u16),
                "u32" => i128::from(val as u32),
                "u64" | "usize" => i128::from(val as u64),
                "i8" => i128::from(val as i8),
                "i16" => i128::from(val as i16),
                "i32" => i128::from(val as i32),
                "i64" | "isize" => i128::from(val as i64),
                "u128" | "i128" => val,
                _ => return None,
            };
        }
        Some(val)
    }

    fn parse_unary(&mut self) -> Option<i128> {
        match self.peek() {
            Some(TokenKind::Minus) => {
                self.pos = self.pos.saturating_add(1);
                let v = self.parse_unary()?;
                v.checked_neg()
            }
            Some(TokenKind::Bang) => {
                self.pos = self.pos.saturating_add(1);
                let v = self.parse_unary()?;
                Some(!v)
            }
            _ => self.parse_primary(),
        }
    }

    fn parse_primary(&mut self) -> Option<i128> {
        let tok = self.tokens.get(self.pos)?;
        match &tok.kind {
            TokenKind::IntLit { value, suffix: _ } => {
                self.pos = self.pos.saturating_add(1);
                i128::try_from(*value).ok()
            }
            TokenKind::ByteLit(b) => {
                self.pos = self.pos.saturating_add(1);
                Some(i128::from(*b))
            }
            TokenKind::LParen => {
                self.pos = self.pos.saturating_add(1);
                let v = self.parse_bitor()?;
                if self.peek() != Some(&TokenKind::RParen) {
                    return None;
                }
                self.pos = self.pos.saturating_add(1);
                Some(v)
            }
            TokenKind::Ident(id) => {
                let first = id.clone();
                self.pos = self.pos.saturating_add(1);
                if self.peek() == Some(&TokenKind::ColonColon) {
                    self.pos = self.pos.saturating_add(1);
                    let Some(TokenKind::Ident(member)) = self.peek() else {
                        return None;
                    };
                    let member_s = member.clone();
                    self.pos = self.pos.saturating_add(1);
                    return resolve_primitive_assoc_const(&first, &member_s);
                }
                if first == "true" {
                    return Some(1);
                }
                if first == "false" {
                    return Some(0);
                }
                self.consts.get(&first).map(|c| c.value)
            }
            _ => None,
        }
    }
}

/// Resolve built-in Rust integer associated constants (`u64::MAX`, `i64::MIN`, etc.).
pub fn resolve_primitive_assoc_const(ty_name: &str, member: &str) -> Option<i128> {
    match (ty_name, member) {
        ("u8", "MIN") | ("u16", "MIN") | ("u32", "MIN") | ("u64", "MIN") | ("usize", "MIN") => {
            Some(0)
        }
        ("u8", "MAX") => Some(i128::from(u8::MAX)),
        ("u16", "MAX") => Some(i128::from(u16::MAX)),
        ("u32", "MAX") => Some(i128::from(u32::MAX)),
        ("u64", "MAX") | ("usize", "MAX") => Some(i128::from(u64::MAX)),
        ("i8", "MIN") => Some(i128::from(i8::MIN)),
        ("i8", "MAX") => Some(i128::from(i8::MAX)),
        ("i16", "MIN") => Some(i128::from(i16::MIN)),
        ("i16", "MAX") => Some(i128::from(i16::MAX)),
        ("i32", "MIN") => Some(i128::from(i32::MIN)),
        ("i32", "MAX") => Some(i128::from(i32::MAX)),
        ("i64", "MIN") | ("isize", "MIN") => Some(i128::from(i64::MIN)),
        ("i64", "MAX") | ("isize", "MAX") => Some(i128::from(i64::MAX)),
        ("u8", "BITS") | ("i8", "BITS") => Some(8),
        ("u16", "BITS") | ("i16", "BITS") => Some(16),
        ("u32", "BITS") | ("i32", "BITS") => Some(32),
        ("u64", "BITS") | ("i64", "BITS") | ("usize", "BITS") | ("isize", "BITS") => Some(64),
        _ => None,
    }
}

fn slice_source_text(src: &str, tokens: &[Token]) -> String {
    match (tokens.first(), tokens.last()) {
        (Some(first), Some(last)) if first.span.start <= last.span.end && last.span.end <= src.len() => {
            src[first.span.start..last.span.end].trim().to_string()
        }
        _ => String::new(),
    }
}

fn is_ident(tok: &Token, kw: &str) -> bool {
    matches!(&tok.kind, TokenKind::Ident(s) if s == kw)
}

fn skip_visibility(tokens: &[Token], pos: &mut usize) -> Result<bool, ScanError> {
    if let Some(tok) = tokens.get(*pos) {
        if is_ident(tok, "pub") {
            *pos = pos.saturating_add(1);
            if tokens.get(*pos).map(|t| &t.kind) == Some(&TokenKind::LParen) {
                let _ = skip_balanced_group(tokens, pos)?;
            }
            return Ok(true);
        }
    }
    Ok(false)
}

/// Skip an entire top-level item (declaration ending with `;` or `{ ... }`).
fn skip_top_level_item(tokens: &[Token], pos: &mut usize) -> Result<(), ScanError> {
    while *pos < tokens.len() {
        match tokens[*pos].kind {
            TokenKind::Semi => {
                *pos = pos.saturating_add(1);
                return Ok(());
            }
            TokenKind::LBrace => {
                let _ = skip_balanced_group(tokens, pos)?;
                // Macro invocations like `foo! { ... };` may have trailing `;`
                if tokens.get(*pos).map(|t| &t.kind) == Some(&TokenKind::Semi) {
                    *pos = pos.saturating_add(1);
                }
                return Ok(());
            }
            TokenKind::LParen | TokenKind::LBracket => {
                let _ = skip_balanced_group(tokens, pos)?;
            }
            _ => {
                *pos = pos.saturating_add(1);
            }
        }
    }
    Ok(())
}

fn skip_angle_generics(tokens: &[Token], pos: &mut usize) -> Result<bool, ScanError> {
    if tokens.get(*pos).map(|t| &t.kind) != Some(&TokenKind::Lt) {
        return Ok(false);
    }
    let start_tok = &tokens[*pos];
    let mut depth: usize = 0;
    while *pos < tokens.len() {
        match tokens[*pos].kind {
            TokenKind::Lt => {
                depth = depth.saturating_add(1);
                *pos = pos.saturating_add(1);
            }
            TokenKind::Gt => {
                depth = depth.saturating_sub(1);
                *pos = pos.saturating_add(1);
                if depth == 0 {
                    return Ok(true);
                }
            }
            TokenKind::Shr => {
                depth = depth.saturating_sub(2);
                *pos = pos.saturating_add(1);
                if depth == 0 {
                    return Ok(true);
                }
            }
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                let _ = skip_balanced_group(tokens, pos)?;
            }
            _ => {
                *pos = pos.saturating_add(1);
            }
        }
    }
    Err(ScanError::new(
        "E_NOSTD_SCAN_UNBALANCED_GENERICS",
        start_tok.span.line,
        start_tok.span.col,
        "unterminated generic parameter list `<...>`",
    ))
}

fn parse_const_item(
    src: &str,
    tokens: &[Token],
    pos: &mut usize,
    consts: &mut BTreeMap<String, ScannedConst>,
) -> Result<(), ScanError> {
    let kw_span = tokens[*pos].span;
    *pos = pos.saturating_add(1); // skip `const`
    let name = match tokens.get(*pos) {
        Some(Token {
            kind: TokenKind::Ident(s),
            span: _,
        }) => {
            let n = s.clone();
            *pos = pos.saturating_add(1);
            n
        }
        _ => {
            skip_top_level_item(tokens, pos)?;
            return Ok(());
        }
    };
    if tokens.get(*pos).map(|t| &t.kind) != Some(&TokenKind::Colon) {
        skip_top_level_item(tokens, pos)?;
        return Ok(());
    }
    *pos = pos.saturating_add(1); // skip `:`

    let ty_start = *pos;
    while *pos < tokens.len() && tokens[*pos].kind != TokenKind::Eq && tokens[*pos].kind != TokenKind::Semi {
        if matches!(
            tokens[*pos].kind,
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace
        ) {
            let _ = skip_balanced_group(tokens, pos)?;
        } else {
            *pos = pos.saturating_add(1);
        }
    }
    let ty_tokens = &tokens[ty_start..*pos];
    let ty_name = slice_source_text(src, ty_tokens);
    if tokens.get(*pos).map(|t| &t.kind) != Some(&TokenKind::Eq) {
        skip_top_level_item(tokens, pos)?;
        return Ok(());
    }
    *pos = pos.saturating_add(1); // skip `=`

    let expr_start = *pos;
    while *pos < tokens.len() && tokens[*pos].kind != TokenKind::Semi {
        if matches!(
            tokens[*pos].kind,
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace
        ) {
            let _ = skip_balanced_group(tokens, pos)?;
        } else {
            *pos = pos.saturating_add(1);
        }
    }
    let expr_tokens = &tokens[expr_start..*pos];
    if tokens.get(*pos).map(|t| &t.kind) == Some(&TokenKind::Semi) {
        *pos = pos.saturating_add(1);
    }

    if let Some(value) = eval_const_expr(expr_tokens, consts) {
        consts.insert(
            name.clone(),
            ScannedConst {
                name,
                ty_name,
                value,
                span: kw_span,
            },
        );
    }
    Ok(())
}

fn parse_enum_item(
    tokens: &[Token],
    pos: &mut usize,
    consts: &BTreeMap<String, ScannedConst>,
    enums: &mut BTreeMap<String, ScannedEnum>,
) -> Result<(), ScanError> {
    let kw_span = tokens[*pos].span;
    *pos = pos.saturating_add(1); // skip `enum`
    let Some(Token {
        kind: TokenKind::Ident(name),
        span: _,
    }) = tokens.get(*pos)
    else {
        skip_top_level_item(tokens, pos)?;
        return Ok(());
    };
    let enum_name = name.clone();
    *pos = pos.saturating_add(1);

    // Skip optional generics / where clause before `{`
    while *pos < tokens.len() && tokens[*pos].kind != TokenKind::LBrace && tokens[*pos].kind != TokenKind::Semi {
        if matches!(tokens[*pos].kind, TokenKind::LParen | TokenKind::LBracket) {
            let _ = skip_balanced_group(tokens, pos)?;
        } else {
            *pos = pos.saturating_add(1);
        }
    }
    if tokens.get(*pos).map(|t| &t.kind) != Some(&TokenKind::LBrace) {
        skip_top_level_item(tokens, pos)?;
        return Ok(());
    }
    let (open_idx, close_idx) = skip_balanced_group(tokens, pos)?;
    let body = &tokens[open_idx.saturating_add(1)..close_idx];

    let mut variants = BTreeMap::new();
    let mut variant_order = Vec::new();
    let mut is_unit_only = true;
    let mut next_disc: u64 = 0;

    let mut bpos = 0usize;
    while bpos < body.len() {
        let _ = parse_outer_attributes(body, &mut bpos)?;
        if bpos >= body.len() {
            break;
        }
        let TokenKind::Ident(vname) = &body[bpos].kind else {
            bpos = bpos.saturating_add(1);
            continue;
        };
        let vname = vname.clone();
        bpos = bpos.saturating_add(1);

        // Check for tuple/struct payload
        if matches!(
            body.get(bpos).map(|t| &t.kind),
            Some(TokenKind::LParen | TokenKind::LBrace)
        ) {
            is_unit_only = false;
            let _ = skip_balanced_group(body, &mut bpos)?;
        }

        // Check for explicit discriminant `= <expr>`
        if body.get(bpos).map(|t| &t.kind) == Some(&TokenKind::Eq) {
            bpos = bpos.saturating_add(1);
            let dstart = bpos;
            while bpos < body.len() && body[bpos].kind != TokenKind::Comma {
                if matches!(
                    body[bpos].kind,
                    TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace
                ) {
                    let _ = skip_balanced_group(body, &mut bpos)?;
                } else {
                    bpos = bpos.saturating_add(1);
                }
            }
            if let Some(v) = eval_const_expr(&body[dstart..bpos], consts) {
                if let Ok(u) = u64::try_from(v) {
                    next_disc = u;
                } else {
                    is_unit_only = false;
                }
            } else {
                is_unit_only = false;
            }
        }

        variants.insert(vname.clone(), next_disc);
        variant_order.push(vname);
        next_disc = next_disc.saturating_add(1);

        if body.get(bpos).map(|t| &t.kind) == Some(&TokenKind::Comma) {
            bpos = bpos.saturating_add(1);
        }
    }

    enums.insert(
        enum_name.clone(),
        ScannedEnum {
            name: enum_name,
            is_unit_only,
            variants,
            variant_order,
            span: kw_span,
        },
    );
    Ok(())
}

fn parse_struct_item(
    src: &str,
    tokens: &[Token],
    pos: &mut usize,
    structs: &mut BTreeMap<String, ScannedStruct>,
) -> Result<(), ScanError> {
    let kw_span = tokens[*pos].span;
    *pos = pos.saturating_add(1); // skip `struct`
    let Some(Token {
        kind: TokenKind::Ident(name),
        span: _,
    }) = tokens.get(*pos)
    else {
        skip_top_level_item(tokens, pos)?;
        return Ok(());
    };
    let struct_name = name.clone();
    *pos = pos.saturating_add(1);

    let _ = skip_angle_generics(tokens, pos)?;
    // Skip optional `where ...` until `{`, `(`, or `;`
    while *pos < tokens.len()
        && !matches!(
            tokens[*pos].kind,
            TokenKind::LBrace | TokenKind::LParen | TokenKind::Semi
        )
    {
        *pos = pos.saturating_add(1);
    }

    let mut fields = Vec::new();
    match tokens.get(*pos).map(|t| &t.kind) {
        Some(TokenKind::LBrace) => {
            let (open_idx, close_idx) = skip_balanced_group(tokens, pos)?;
            let body = &tokens[open_idx.saturating_add(1)..close_idx];
            let mut bpos = 0usize;
            while bpos < body.len() {
                let _ = parse_outer_attributes(body, &mut bpos)?;
                let _ = skip_visibility(body, &mut bpos)?;
                if bpos >= body.len() {
                    break;
                }
                let TokenKind::Ident(fname) = &body[bpos].kind else {
                    bpos = bpos.saturating_add(1);
                    continue;
                };
                let fname = fname.clone();
                bpos = bpos.saturating_add(1);
                if body.get(bpos).map(|t| &t.kind) != Some(&TokenKind::Colon) {
                    continue;
                }
                bpos = bpos.saturating_add(1);
                let tstart = bpos;
                while bpos < body.len() && body[bpos].kind != TokenKind::Comma {
                    if matches!(
                        body[bpos].kind,
                        TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace
                    ) {
                        let _ = skip_balanced_group(body, &mut bpos)?;
                    } else if body[bpos].kind == TokenKind::Lt {
                        let _ = skip_angle_generics(body, &mut bpos)?;
                    } else {
                        bpos = bpos.saturating_add(1);
                    }
                }
                let fty = slice_source_text(src, &body[tstart..bpos]);
                fields.push((fname, fty));
                if body.get(bpos).map(|t| &t.kind) == Some(&TokenKind::Comma) {
                    bpos = bpos.saturating_add(1);
                }
            }
        }
        Some(TokenKind::LParen) => {
            let _ = skip_balanced_group(tokens, pos)?;
            if tokens.get(*pos).map(|t| &t.kind) == Some(&TokenKind::Semi) {
                *pos = pos.saturating_add(1);
            }
        }
        Some(TokenKind::Semi) => {
            *pos = pos.saturating_add(1);
        }
        _ => {}
    }

    structs.insert(
        struct_name.clone(),
        ScannedStruct {
            name: struct_name,
            fields,
            span: kw_span,
        },
    );
    Ok(())
}

fn parse_fn_item(
    src: &str,
    tokens: &[Token],
    pos: &mut usize,
    item_start_span: SourceSpan,
    is_pub: bool,
    is_const: bool,
    is_unsafe: bool,
) -> Result<Option<ScannedFunction>, ScanError> {
    *pos = pos.saturating_add(1); // skip `fn`
    let Some(Token {
        kind: TokenKind::Ident(fn_name),
        span: _,
    }) = tokens.get(*pos)
    else {
        skip_top_level_item(tokens, pos)?;
        return Ok(None);
    };
    let name = fn_name.clone();
    *pos = pos.saturating_add(1);

    let has_generics = skip_angle_generics(tokens, pos)?;

    if tokens.get(*pos).map(|t| &t.kind) != Some(&TokenKind::LParen) {
        skip_top_level_item(tokens, pos)?;
        return Ok(None);
    }
    let (p_open, p_close) = skip_balanced_group(tokens, pos)?;
    let param_slice = &tokens[p_open.saturating_add(1)..p_close];
    let params = parse_fn_params(src, param_slice)?;

    let mut ret_tokens = Vec::new();
    if tokens.get(*pos).map(|t| &t.kind) == Some(&TokenKind::Arrow) {
        *pos = pos.saturating_add(1);
        let rstart = *pos;
        while *pos < tokens.len()
            && tokens[*pos].kind != TokenKind::LBrace
            && tokens[*pos].kind != TokenKind::Semi
            && !is_ident(&tokens[*pos], "where")
        {
            if matches!(tokens[*pos].kind, TokenKind::LParen | TokenKind::LBracket) {
                let _ = skip_balanced_group(tokens, pos)?;
            } else if tokens[*pos].kind == TokenKind::Lt {
                let _ = skip_angle_generics(tokens, pos)?;
            } else {
                *pos = pos.saturating_add(1);
            }
        }
        ret_tokens = tokens[rstart..*pos].to_vec();
    }
    let ret_text = slice_source_text(src, &ret_tokens);

    // Skip optional `where ...` clause before `{`
    while *pos < tokens.len()
        && tokens[*pos].kind != TokenKind::LBrace
        && tokens[*pos].kind != TokenKind::Semi
    {
        if matches!(tokens[*pos].kind, TokenKind::LParen | TokenKind::LBracket) {
            let _ = skip_balanced_group(tokens, pos)?;
        } else {
            *pos = pos.saturating_add(1);
        }
    }

    if tokens.get(*pos).map(|t| &t.kind) != Some(&TokenKind::LBrace) {
        if tokens.get(*pos).map(|t| &t.kind) == Some(&TokenKind::Semi) {
            *pos = pos.saturating_add(1);
        }
        return Ok(None);
    }

    let (b_open, b_close) = skip_balanced_group(tokens, pos)?;
    let body_tokens = tokens[b_open..=b_close].to_vec();
    let end_byte = tokens[b_close].span.end;
    let raw_source = if item_start_span.start <= end_byte && end_byte <= src.len() {
        src[item_start_span.start..end_byte].to_string()
    } else {
        String::new()
    };

    Ok(Some(ScannedFunction {
        name,
        is_pub,
        is_const,
        is_unsafe,
        has_generics,
        params,
        ret_tokens,
        ret_text,
        body_tokens,
        span: SourceSpan {
            line: item_start_span.line,
            col: item_start_span.col,
            start: item_start_span.start,
            end: end_byte,
        },
        raw_source,
    }))
}

fn parse_fn_params(src: &str, slice: &[Token]) -> Result<Vec<ScannedParam>, ScanError> {
    let mut params = Vec::new();
    let mut pos = 0usize;
    while pos < slice.len() {
        let _ = parse_outer_attributes(slice, &mut pos)?;
        if pos >= slice.len() {
            break;
        }
        let param_span = slice[pos].span;
        let is_mut = if is_ident(&slice[pos], "mut") {
            pos = pos.saturating_add(1);
            true
        } else {
            false
        };
        let Some(Token {
            kind: TokenKind::Ident(pname),
            span: _,
        }) = slice.get(pos)
        else {
            // Skip to next comma for unusual patterns (e.g., `&self`)
            while pos < slice.len() && slice[pos].kind != TokenKind::Comma {
                if matches!(
                    slice[pos].kind,
                    TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace
                ) {
                    let _ = skip_balanced_group(slice, &mut pos)?;
                } else {
                    pos = pos.saturating_add(1);
                }
            }
            if pos < slice.len() && slice[pos].kind == TokenKind::Comma {
                pos = pos.saturating_add(1);
            }
            continue;
        };
        let name = pname.clone();
        pos = pos.saturating_add(1);

        if slice.get(pos).map(|t| &t.kind) != Some(&TokenKind::Colon) {
            while pos < slice.len() && slice[pos].kind != TokenKind::Comma {
                pos = pos.saturating_add(1);
            }
            if pos < slice.len() && slice[pos].kind == TokenKind::Comma {
                pos = pos.saturating_add(1);
            }
            continue;
        }
        pos = pos.saturating_add(1); // skip `:`

        let tstart = pos;
        while pos < slice.len() && slice[pos].kind != TokenKind::Comma {
            if matches!(
                slice[pos].kind,
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace
            ) {
                let _ = skip_balanced_group(slice, &mut pos)?;
            } else if slice[pos].kind == TokenKind::Lt {
                let _ = skip_angle_generics(slice, &mut pos)?;
            } else {
                pos = pos.saturating_add(1);
            }
        }
        let ty_tokens = slice[tstart..pos].to_vec();
        let ty_text = slice_source_text(src, &ty_tokens);
        params.push(ScannedParam {
            is_mut,
            name,
            ty_tokens,
            ty_text,
            span: param_span,
        });

        if slice.get(pos).map(|t| &t.kind) == Some(&TokenKind::Comma) {
            pos = pos.saturating_add(1);
        }
    }
    Ok(params)
}

/// Scan a real `#![no_std]` Rust source string into a [`ScannedModule`].
pub fn scan_nostd_module(src: &str) -> Result<ScannedModule, ScanError> {
    let source_blake3 = blake3::hash(src.as_bytes()).to_hex().to_string();
    let tokens = lex_rust_tokens(src)?;

    let mut inner_attributes = Vec::new();
    let mut consts = BTreeMap::new();
    let mut enums = BTreeMap::new();
    let mut structs = BTreeMap::new();
    let mut functions = Vec::new();
    let mut stripped_verus_items = 0usize;
    let mut stripped_test_items = 0usize;

    let mut pos = 0usize;
    while pos < tokens.len() {
        // Inner attributes: `#![...]`
        if pos + 2 < tokens.len()
            && tokens[pos].kind == TokenKind::Hash
            && tokens[pos + 1].kind == TokenKind::Bang
            && tokens[pos + 2].kind == TokenKind::LBracket
        {
            let attr_start = tokens[pos].span.start;
            pos = pos.saturating_add(2);
            let (_open, close) = skip_balanced_group(&tokens, &mut pos)?;
            let attr_end = tokens[close].span.end;
            if attr_start <= attr_end && attr_end <= src.len() {
                inner_attributes.push(src[attr_start..attr_end].to_string());
            }
            continue;
        }

        // Outer attributes: `#[...]`
        let disposition = parse_outer_attributes(&tokens, &mut pos)?;
        if pos >= tokens.len() {
            break;
        }

        match disposition {
            OuterAttrDisposition::StripVerusGhostItem => {
                stripped_verus_items = stripped_verus_items.saturating_add(1);
                skip_top_level_item(&tokens, &mut pos)?;
                continue;
            }
            OuterAttrDisposition::StripTestItem => {
                stripped_test_items = stripped_test_items.saturating_add(1);
                skip_top_level_item(&tokens, &mut pos)?;
                continue;
            }
            OuterAttrDisposition::StripVerusAttrOnly | OuterAttrDisposition::KeepItem => {}
        }

        // Unannotated `verus! { ... }` macro block at top level
        if pos + 1 < tokens.len()
            && is_ident(&tokens[pos], "verus")
            && tokens[pos + 1].kind == TokenKind::Bang
        {
            stripped_verus_items = stripped_verus_items.saturating_add(1);
            skip_top_level_item(&tokens, &mut pos)?;
            continue;
        }

        let item_start_span = tokens[pos].span;
        let is_pub = skip_visibility(&tokens, &mut pos)?;
        if pos >= tokens.len() {
            break;
        }

        // Parse modifiers: `const`, `unsafe`, `async`, `extern "..."`
        let mut is_const = false;
        let mut is_unsafe = false;
        while let Some(tok) = tokens.get(pos) {
            if is_ident(tok, "const") {
                // Distinguish `const NAME: T = ...;` from `const fn ...` or `const unsafe fn ...`
                let next_is_fn_mod = tokens
                    .get(pos.saturating_add(1))
                    .is_some_and(|nt| is_ident(nt, "fn") || is_ident(nt, "unsafe"));
                if next_is_fn_mod {
                    is_const = true;
                    pos = pos.saturating_add(1);
                    continue;
                }
                break;
            } else if is_ident(tok, "unsafe") {
                let next_is_fn = tokens
                    .get(pos.saturating_add(1))
                    .is_some_and(|nt| is_ident(nt, "fn") || is_ident(nt, "extern"));
                if next_is_fn {
                    is_unsafe = true;
                    pos = pos.saturating_add(1);
                    continue;
                }
                break;
            } else if is_ident(tok, "extern") {
                pos = pos.saturating_add(1);
                if matches!(tokens.get(pos).map(|t| &t.kind), Some(TokenKind::StrLit(_))) {
                    pos = pos.saturating_add(1);
                }
                continue;
            }
            break;
        }

        let Some(head) = tokens.get(pos) else {
            break;
        };

        if is_ident(head, "fn") {
            if let Some(f) = parse_fn_item(
                src,
                &tokens,
                &mut pos,
                item_start_span,
                is_pub,
                is_const,
                is_unsafe,
            )? {
                functions.push(f);
            }
        } else if is_ident(head, "const") {
            parse_const_item(src, &tokens, &mut pos, &mut consts)?;
        } else if is_ident(head, "enum") {
            parse_enum_item(&tokens, &mut pos, &consts, &mut enums)?;
        } else if is_ident(head, "struct") {
            parse_struct_item(src, &tokens, &mut pos, &mut structs)?;
        } else {
            skip_top_level_item(&tokens, &mut pos)?;
        }
    }

    Ok(ScannedModule {
        source_blake3,
        inner_attributes,
        consts,
        enums,
        structs,
        functions,
        stripped_verus_items,
        stripped_test_items,
    })
}
