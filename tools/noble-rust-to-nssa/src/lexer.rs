#![forbid(unsafe_code)]
//! Deterministic lexer for the pure Rust subset (`tools/noble-rust-to-nssa`).

use crate::ast::{RustPreDirective, TranspileError, MAX_SOURCE_BYTES};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Fn,
    Let,
    Mut,
    If,
    Else,
    For,
    In,
    Return,
    Break,
    As,
    True,
    False,
    Pub,
    Ident(String),
    IntLit { val: u64, signed: bool },
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Semi,
    Dot,
    DotDot,
    Arrow,
    Plus,
    Minus,
    Star,
    Amp,
    Pipe,
    Caret,
    Bang,
    Shl,
    Shr,
    Eq,
    EqEq,
    BangEq,
    Lt,
    Le,
    Gt,
    Ge,
    AmpAmp,
    PipePipe,
    PlusEq,
    MinusEq,
    PipeEq,
    AmpEq,
    CaretEq,
    Eof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub line: usize,
}

#[derive(Clone, Debug)]
pub struct LexOutput {
    pub pre_directives: Vec<RustPreDirective>,
    pub tokens: Vec<Token>,
}

fn parse_int_literal(raw: &str, line: usize) -> Result<(u64, bool), TranspileError> {
    let (digits_part, signed) = if let Some(s) = raw.strip_suffix("i64") {
        (s, true)
    } else if let Some(s) = raw.strip_suffix("u64") {
        (s, false)
    } else if let Some(s) = raw.strip_suffix("u32") {
        (s, false)
    } else if let Some(s) = raw.strip_suffix("u8") {
        (s, false)
    } else if let Some(s) = raw.strip_suffix("usize") {
        (s, false)
    } else {
        (raw, false)
    };
    let clean = digits_part.replace('_', "");
    let val = if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .map_err(|e| TranspileError::new("E_R2N_LEX", line, format!("invalid hex literal `{raw}`: {e}")))?
    } else if let Some(bin) = clean.strip_prefix("0b").or_else(|| clean.strip_prefix("0B")) {
        u64::from_str_radix(bin, 2)
            .map_err(|e| TranspileError::new("E_R2N_LEX", line, format!("invalid binary literal `{raw}`: {e}")))?
    } else {
        clean
            .parse::<u64>()
            .map_err(|e| TranspileError::new("E_R2N_LEX", line, format!("invalid integer literal `{raw}`: {e}")))?
    };
    Ok((val, signed))
}

pub fn lex_rust_subset(src: &str) -> Result<LexOutput, TranspileError> {
    if src.len() > MAX_SOURCE_BYTES {
        return Err(TranspileError::new(
            "E_R2N_LEX",
            0,
            format!("source length {} exceeds maximum {MAX_SOURCE_BYTES}", src.len()),
        ));
    }

    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut pre_directives = Vec::new();
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line = line.saturating_add(1);
            i = i.saturating_add(1);
            continue;
        }
        if b.is_ascii_whitespace() {
            i = i.saturating_add(1);
            continue;
        }

        // Line comments (`//` or `/// @pre ...`)
        if b == b'/' && i.saturating_add(1) < bytes.len() && bytes[i.saturating_add(1)] == b'/' {
            let start = i;
            while i < bytes.len() && bytes[i] != b'\n' {
                i = i.saturating_add(1);
            }
            let comment = &src[start..i];
            if let Some(after_doc) = comment.strip_prefix("///") {
                let trimmed = after_doc.trim();
                if let Some(pre) = trimmed.strip_prefix("@pre ") {
                    pre_directives.push(RustPreDirective {
                        line,
                        raw_directive: pre.trim().to_string(),
                    });
                }
            }
            continue;
        }

        // Block comments `/* ... */`
        if b == b'/' && i.saturating_add(1) < bytes.len() && bytes[i.saturating_add(1)] == b'*' {
            let start_line = line;
            i = i.saturating_add(2);
            let mut closed = false;
            while i.saturating_add(1) < bytes.len() {
                if bytes[i] == b'\n' {
                    line = line.saturating_add(1);
                }
                if bytes[i] == b'*' && bytes[i.saturating_add(1)] == b'/' {
                    i = i.saturating_add(2);
                    closed = true;
                    break;
                }
                i = i.saturating_add(1);
            }
            if !closed {
                return Err(TranspileError::new("E_R2N_LEX", start_line, "unterminated block comment"));
            }
            continue;
        }

        // Identifiers & keywords
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i = i.saturating_add(1);
            }
            let ident = &src[start..i];
            let kind = match ident {
                "fn" => TokenKind::Fn,
                "let" => TokenKind::Let,
                "mut" => TokenKind::Mut,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "for" => TokenKind::For,
                "in" => TokenKind::In,
                "return" => TokenKind::Return,
                "break" => TokenKind::Break,
                "as" => TokenKind::As,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                "pub" => TokenKind::Pub,
                _ => TokenKind::Ident(ident.to_string()),
            };
            tokens.push(Token { kind, line });
            continue;
        }

        // Integer literals
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i = i.saturating_add(1);
            }
            let raw = &src[start..i];
            let (val, signed) = parse_int_literal(raw, line)?;
            tokens.push(Token {
                kind: TokenKind::IntLit { val, signed },
                line,
            });
            continue;
        }

        // Multi-char operators
        let next = bytes.get(i.saturating_add(1)).copied();
        let two_char = match (b, next) {
            (b'-', Some(b'>')) => Some(TokenKind::Arrow),
            (b'.', Some(b'.')) => Some(TokenKind::DotDot),
            (b'<', Some(b'<')) => Some(TokenKind::Shl),
            (b'>', Some(b'>')) => Some(TokenKind::Shr),
            (b'=', Some(b'=')) => Some(TokenKind::EqEq),
            (b'!', Some(b'=')) => Some(TokenKind::BangEq),
            (b'<', Some(b'=')) => Some(TokenKind::Le),
            (b'>', Some(b'=')) => Some(TokenKind::Ge),
            (b'&', Some(b'&')) => Some(TokenKind::AmpAmp),
            (b'|', Some(b'|')) => Some(TokenKind::PipePipe),
            (b'+', Some(b'=')) => Some(TokenKind::PlusEq),
            (b'-', Some(b'=')) => Some(TokenKind::MinusEq),
            (b'|', Some(b'=')) => Some(TokenKind::PipeEq),
            (b'&', Some(b'=')) => Some(TokenKind::AmpEq),
            (b'^', Some(b'=')) => Some(TokenKind::CaretEq),
            _ => None,
        };
        if let Some(kind) = two_char {
            tokens.push(Token { kind, line });
            i = i.saturating_add(2);
            continue;
        }

        let single = match b {
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b'{' => TokenKind::LBrace,
            b'}' => TokenKind::RBrace,
            b'[' => TokenKind::LBracket,
            b']' => TokenKind::RBracket,
            b',' => TokenKind::Comma,
            b':' => TokenKind::Colon,
            b';' => TokenKind::Semi,
            b'.' => TokenKind::Dot,
            b'+' => TokenKind::Plus,
            b'-' => TokenKind::Minus,
            b'*' => TokenKind::Star,
            b'&' => TokenKind::Amp,
            b'|' => TokenKind::Pipe,
            b'^' => TokenKind::Caret,
            b'!' => TokenKind::Bang,
            b'=' => TokenKind::Eq,
            b'<' => TokenKind::Lt,
            b'>' => TokenKind::Gt,
            other => {
                return Err(TranspileError::new(
                    "E_R2N_LEX",
                    line,
                    format!("unexpected character `{}`", char::from(other)),
                ));
            }
        };
        tokens.push(Token { kind: single, line });
        i = i.saturating_add(1);
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        line,
    });
    Ok(LexOutput {
        pre_directives,
        tokens,
    })
}
