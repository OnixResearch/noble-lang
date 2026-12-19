#![forbid(unsafe_code)]
//! Deterministic lexer for the pure Rust subset (`tools/noble-rust-to-nssa`),
//! tracking exact 1-based line/column spans and structured inline contract doc comments
//! (`/// @pre ...`, `/// @post ...`, `/// @inv ...`, `/// @ct public(...) secret(...)`).

use crate::ast::{
    ContractAnnotations, ContractClause, CtPolicyAnnotation, ProofHintKind, RustPreDirective,
    RustType, SourceSpan, TranspileError, UntrustedProofHint, MAX_HINT_EXPR_BYTES,
    MAX_SOURCE_BYTES,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Fn,
    Struct,
    Match,
    Let,
    Mut,
    If,
    Else,
    For,
    In,
    While,
    Loop,
    Unsafe,
    Const,
    Goto,
    Return,
    Break,
    As,
    True,
    False,
    Pub,
    Ident(String),
    IntLit {
        val: u64,
        signed: bool,
        ty: Option<RustType>,
    },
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
    FatArrow,
    Hash,
    Plus,
    Minus,
    Star,
    Amp,
    Pipe,
    Caret,
    Bang,
    Tilde,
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
    PlusPlus,
    MinusMinus,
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
    pub span: SourceSpan,
    pub start_byte: usize,
    pub end_byte: usize,
}

#[derive(Clone, Debug)]
pub struct LexOutput {
    pub pre_directives: Vec<RustPreDirective>,
    pub contracts: ContractAnnotations,
    /// Strictly erased untrusted proof hints (`// @cut`, `// @model`); never emitted to `.nssa`.
    pub proof_hints: Vec<UntrustedProofHint>,
    pub tokens: Vec<Token>,
}

fn contains_forbidden_hint_char(s: &str) -> bool {
    s.chars().any(|c| {
        c.is_control()
            || matches!(
                c,
                '\u{200B}'..='\u{200F}'
                    | '\u{202A}'..='\u{202E}'
                    | '\u{2060}'..='\u{206F}'
                    | '\u{FEFF}'
                    | '\u{1D173}'..='\u{1D17A}'
            )
    })
}

fn parse_erased_proof_hint(
    kind: ProofHintKind,
    tag: &str,
    trimmed: &str,
    span: SourceSpan,
    proof_hints: &mut Vec<UntrustedProofHint>,
) -> Result<bool, TranspileError> {
    let Some(after_tag) = trimmed.strip_prefix(tag) else {
        return Ok(false);
    };
    if !after_tag.is_empty() && !after_tag.bytes().next().is_some_and(|b| b.is_ascii_whitespace()) {
        return Ok(false);
    }
    let expr = after_tag.trim();
    if expr.is_empty() {
        let example = match kind {
            ProofHintKind::Cut => "`// @cut i <= len`",
            ProofHintKind::Model => "`// @model acc == sum_prefix(buf, i)`",
        };
        return Err(TranspileError::with_span(
            "E_R2N_HINT_SYNTAX",
            span,
            format!("empty `{tag}` untrusted solver hint"),
        )
        .with_hint(format!("provide a non-empty predicate/expression, e.g. {example}")));
    }
    if expr.len() > MAX_HINT_EXPR_BYTES {
        return Err(TranspileError::with_span(
            "E_R2N_HINT_SYNTAX",
            span,
            format!(
                "`{tag}` hint length {} exceeds maximum {MAX_HINT_EXPR_BYTES} bytes",
                expr.len()
            ),
        ));
    }
    if contains_forbidden_hint_char(expr) {
        return Err(TranspileError::with_span(
            "E_R2N_HINT_SYNTAX",
            span,
            format!("`{tag}` hint contains forbidden control or invisible Unicode character"),
        )
        .with_hint("use printable ASCII/Unicode expressions without control or bidi characters"));
    }
    proof_hints.push(UntrustedProofHint::new(kind, span, expr.to_string()));
    Ok(true)
}

fn is_ident_str(raw: &str) -> bool {
    let mut chars = raw.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn parse_ct_directive(raw: &str, span: SourceSpan) -> Result<CtPolicyAnnotation, TranspileError> {
    let mut rest = raw.trim();
    if rest.is_empty() {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            "empty `@ct` directive; expected `@ct public(...) secret(...)`",
        )
        .with_hint("specify at least one clause, e.g. `/// @ct public(len) secret(key)`"));
    }

    let mut public_params: Vec<String> = Vec::new();
    let mut secret_params: Vec<String> = Vec::new();
    let mut seen_public = false;
    let mut seen_secret = false;

    while !rest.is_empty() {
        let (is_public, after_kw) = if let Some(after) = rest.strip_prefix("public") {
            if seen_public {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_SYNTAX",
                    span,
                    "duplicate `public(...)` clause in `@ct` directive",
                ));
            }
            seen_public = true;
            (true, after.trim_start())
        } else if let Some(after) = rest.strip_prefix("secret") {
            if seen_secret {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_SYNTAX",
                    span,
                    "duplicate `secret(...)` clause in `@ct` directive",
                ));
            }
            seen_secret = true;
            (false, after.trim_start())
        } else {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                format!("unexpected `@ct` clause `{rest}`; expected `public(...)` or `secret(...)`"),
            )
            .with_hint("use `/// @ct public(a, b) secret(k)`"));
        };

        let Some(after_open) = after_kw.strip_prefix('(') else {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "expected `(` after `public`/`secret` in `@ct` directive",
            ));
        };
        let Some(close_idx) = after_open.find(')') else {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "unterminated `(` in `@ct` directive",
            ));
        };
        let list_body = after_open[..close_idx].trim();
        let target = if is_public {
            &mut public_params
        } else {
            &mut secret_params
        };
        if !list_body.is_empty() {
            for item in list_body.split(',') {
                let name = item.trim();
                if !is_ident_str(name) {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_SYNTAX",
                        span,
                        format!("invalid parameter identifier `{name}` in `@ct` directive"),
                    ));
                }
                if target.iter().any(|existing| existing == name) {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_CT_DUPLICATE",
                        span,
                        format!("duplicate parameter `{name}` in `@ct` clause"),
                    ));
                }
                target.push(name.to_string());
            }
        }
        rest = after_open[close_idx.saturating_add(1)..].trim_start();
    }

    if public_params.is_empty() && secret_params.is_empty() {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            "`@ct` directive declares neither public nor secret parameters",
        ));
    }

    Ok(CtPolicyAnnotation {
        span,
        public_params,
        secret_params,
    })
}

fn parse_doc_contract_comment(
    comment: &str,
    line: usize,
    comment_start_col: usize,
    contracts: &mut ContractAnnotations,
    proof_hints: &mut Vec<UntrustedProofHint>,
) -> Result<(), TranspileError> {
    let (prefix_len, after_doc) = if let Some(rest) = comment.strip_prefix("///") {
        (3usize, rest)
    } else if let Some(rest) = comment.strip_prefix("//") {
        let trimmed_rest = rest.trim_start();
        if trimmed_rest.starts_with("@requires")
            || trimmed_rest.starts_with("@ensures")
            || trimmed_rest.starts_with("@invariant")
            || trimmed_rest.starts_with("@pre")
            || trimmed_rest.starts_with("@post")
            || trimmed_rest.starts_with("@inv")
            || trimmed_rest.starts_with("@ct")
            || trimmed_rest.starts_with("@cut")
            || trimmed_rest.starts_with("@model")
        {
            (2usize, rest)
        } else {
            return Ok(());
        }
    } else {
        return Ok(());
    };
    let leading_ws = after_doc
        .bytes()
        .take_while(|b| b.is_ascii_whitespace())
        .count();
    let trimmed = after_doc.trim();
    let col = comment_start_col
        .saturating_add(prefix_len)
        .saturating_add(leading_ws);
    let span = SourceSpan::new(line, col);

    if parse_erased_proof_hint(ProofHintKind::Cut, "@cut", trimmed, span, proof_hints)? {
        return Ok(());
    }
    if parse_erased_proof_hint(ProofHintKind::Model, "@model", trimmed, span, proof_hints)? {
        return Ok(());
    }

    if trimmed == "@requires" {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            "empty `@requires` annotation",
        )
        .with_hint("e.g. `/// @requires len <= 64`"));
    }
    if let Some(req_body) = trimmed.strip_prefix("@requires ") {
        let expr = req_body.trim();
        if expr.is_empty() {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "empty `@requires` annotation",
            ));
        }
        contracts.requires.push(ContractClause {
            span,
            expr: expr.to_string(),
        });
        return Ok(());
    }

    if trimmed == "@ensures" {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            "empty `@ensures` annotation",
        )
        .with_hint("e.g. `/// @ensures ret >= 0`"));
    }
    if let Some(ens_body) = trimmed.strip_prefix("@ensures ") {
        let expr = ens_body.trim();
        if expr.is_empty() {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "empty `@ensures` annotation",
            ));
        }
        contracts.post.push(ContractClause {
            span,
            expr: expr.to_string(),
        });
        return Ok(());
    }

    if trimmed == "@invariant" {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            "empty `@invariant` annotation",
        )
        .with_hint("e.g. `/// @invariant i <= len`"));
    }
    if let Some(inv_body) = trimmed.strip_prefix("@invariant ") {
        let expr = inv_body.trim();
        if expr.is_empty() {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "empty `@invariant` annotation",
            ));
        }
        contracts.inv.push(ContractClause {
            span,
            expr: expr.to_string(),
        });
        return Ok(());
    }

    if trimmed == "@pre" {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            "empty `@pre` annotation",
        )
        .with_hint("e.g. `/// @pre readable_const 0 64` or `/// @pre arg_bounds 2 0 1024`"));
    }
    if let Some(pre_body) = trimmed.strip_prefix("@pre ") {
        let body = pre_body.trim();
        if body.is_empty() {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "empty `@pre` annotation",
            ));
        }
        contracts.pre.push(RustPreDirective {
            line,
            column: col,
            raw_directive: body.to_string(),
        });
        return Ok(());
    }

    if trimmed == "@post" {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            "empty `@post` annotation",
        )
        .with_hint("e.g. `/// @post ret >= 0`"));
    }
    if let Some(post_body) = trimmed.strip_prefix("@post ") {
        let expr = post_body.trim();
        if expr.is_empty() {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "empty `@post` annotation",
            ));
        }
        contracts.post.push(ContractClause {
            span,
            expr: expr.to_string(),
        });
        return Ok(());
    }

    if trimmed == "@inv" {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            "empty `@inv` annotation",
        )
        .with_hint("e.g. `/// @inv acc <= len`"));
    }
    if let Some(inv_body) = trimmed.strip_prefix("@inv ") {
        let expr = inv_body.trim();
        if expr.is_empty() {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "empty `@inv` annotation",
            ));
        }
        contracts.inv.push(ContractClause {
            span,
            expr: expr.to_string(),
        });
        return Ok(());
    }

    if trimmed == "@ct" {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            "empty `@ct` annotation",
        )
        .with_hint("e.g. `/// @ct public(len) secret(key)`"));
    }
    if let Some(ct_body) = trimmed.strip_prefix("@ct ") {
        let parsed_ct = parse_ct_directive(ct_body, span)?;
        if contracts.ct.is_some() {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "multiple `@ct` annotations on the same function are forbidden",
            )
            .with_hint("combine public(...) and secret(...) into a single `/// @ct` line"));
        }
        contracts.ct = Some(parsed_ct);
        return Ok(());
    }

    Ok(())
}

fn parse_int_literal(
    raw: &str,
    span: SourceSpan,
) -> Result<(u64, bool, Option<RustType>), TranspileError> {
    let (digits_part, signed, ty) = if let Some(s) = raw.strip_suffix("i64") {
        (s, true, Some(RustType::I64))
    } else if let Some(s) = raw.strip_suffix("u64") {
        (s, false, Some(RustType::U64))
    } else if let Some(s) = raw.strip_suffix("u32") {
        (s, false, Some(RustType::U32))
    } else if let Some(s) = raw.strip_suffix("u8") {
        (s, false, Some(RustType::U8))
    } else if let Some(s) = raw.strip_suffix("usize") {
        (s, false, Some(RustType::U64))
    } else if let Some(s) = raw.strip_suffix("ULL").or_else(|| raw.strip_suffix("ull")) {
        (s, false, Some(RustType::U64))
    } else if let Some(s) = raw.strip_suffix("UL").or_else(|| raw.strip_suffix("ul")) {
        (s, false, Some(RustType::U64))
    } else if let Some(s) = raw.strip_suffix("LL").or_else(|| raw.strip_suffix("ll")) {
        (s, true, Some(RustType::I64))
    } else if let Some(s) = raw.strip_suffix('U').or_else(|| raw.strip_suffix('u')) {
        (s, false, Some(RustType::U64))
    } else {
        (raw, false, None)
    };
    let clean = digits_part.replace('_', "");
    let val = if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| {
            TranspileError::with_span("E_R2N_LEX", span, format!("invalid hex literal `{raw}`: {e}"))
        })?
    } else if let Some(bin) = clean.strip_prefix("0b").or_else(|| clean.strip_prefix("0B")) {
        u64::from_str_radix(bin, 2).map_err(|e| {
            TranspileError::with_span(
                "E_R2N_LEX",
                span,
                format!("invalid binary literal `{raw}`: {e}"),
            )
        })?
    } else {
        clean.parse::<u64>().map_err(|e| {
            TranspileError::with_span(
                "E_R2N_LEX",
                span,
                format!("invalid integer literal `{raw}`: {e}"),
            )
        })?
    };
    if matches!(ty, Some(RustType::U8)) && val > u64::from(u8::MAX) {
        return Err(TranspileError::with_span(
            "E_R2N_LEX",
            span,
            format!("u8 literal `{raw}` overflows 0..=255"),
        ));
    }
    if matches!(ty, Some(RustType::U32)) && val > u64::from(u32::MAX) {
        return Err(TranspileError::with_span(
            "E_R2N_LEX",
            span,
            format!("u32 literal `{raw}` overflows 0..=4294967295"),
        ));
    }
    Ok((val, signed, ty))
}

pub fn lex_rust_subset(src: &str) -> Result<LexOutput, TranspileError> {
    lex_rust_subset_with_line_offset(src, 1)
}

pub fn lex_rust_subset_with_line_offset(
    src: &str,
    start_line: usize,
) -> Result<LexOutput, TranspileError> {
    if src.len() > MAX_SOURCE_BYTES {
        return Err(TranspileError::new(
            "E_R2N_LEX",
            0,
            format!(
                "source length {} exceeds maximum {MAX_SOURCE_BYTES}",
                src.len()
            ),
        ));
    }

    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = start_line.max(1);
    let mut col = 1usize;
    let mut contracts = ContractAnnotations::default();
    let mut proof_hints = Vec::new();
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line = line.saturating_add(1);
            col = 1;
            i = i.saturating_add(1);
            continue;
        }
        if b.is_ascii_whitespace() {
            col = col.saturating_add(1);
            i = i.saturating_add(1);
            continue;
        }

        // Line comments (`//` or `/// @pre|@post|@inv|@ct ...`)
        if b == b'/' && i.saturating_add(1) < bytes.len() && bytes[i.saturating_add(1)] == b'/' {
            let start = i;
            let start_col = col;
            while i < bytes.len() && bytes[i] != b'\n' {
                i = i.saturating_add(1);
                col = col.saturating_add(1);
            }
            let comment = &src[start..i];
            parse_doc_contract_comment(comment, line, start_col, &mut contracts, &mut proof_hints)?;
            continue;
        }

        // Block comments `/* ... */`
        if b == b'/' && i.saturating_add(1) < bytes.len() && bytes[i.saturating_add(1)] == b'*' {
            let start_span = SourceSpan::new(line, col);
            i = i.saturating_add(2);
            col = col.saturating_add(2);
            let mut closed = false;
            while i.saturating_add(1) < bytes.len() {
                if bytes[i] == b'\n' {
                    line = line.saturating_add(1);
                    col = 1;
                    i = i.saturating_add(1);
                    continue;
                }
                if bytes[i] == b'*' && bytes[i.saturating_add(1)] == b'/' {
                    i = i.saturating_add(2);
                    col = col.saturating_add(2);
                    closed = true;
                    break;
                }
                i = i.saturating_add(1);
                col = col.saturating_add(1);
            }
            if !closed {
                return Err(TranspileError::with_span(
                    "E_R2N_LEX",
                    start_span,
                    "unterminated block comment",
                ));
            }
            continue;
        }

        let tok_span = SourceSpan::new(line, col);

        // Identifiers & keywords
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i = i.saturating_add(1);
                col = col.saturating_add(1);
            }
            let ident = &src[start..i];
            let kind = match ident {
                "fn" => TokenKind::Fn,
                "struct" => TokenKind::Struct,
                "match" => TokenKind::Match,
                "let" => TokenKind::Let,
                "mut" => TokenKind::Mut,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "for" => TokenKind::For,
                "in" => TokenKind::In,
                "while" => TokenKind::While,
                "loop" => TokenKind::Loop,
                "unsafe" => TokenKind::Unsafe,
                "const" => TokenKind::Const,
                "goto" => TokenKind::Goto,
                "return" => TokenKind::Return,
                "break" => TokenKind::Break,
                "as" => TokenKind::As,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                "pub" => TokenKind::Pub,
                _ => TokenKind::Ident(ident.to_string()),
            };
            tokens.push(Token {
                kind,
                span: tok_span,
                start_byte: start,
                end_byte: i,
            });
            continue;
        }

        // Integer literals
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i = i.saturating_add(1);
                col = col.saturating_add(1);
            }
            let raw = &src[start..i];
            let (val, signed, ty) = parse_int_literal(raw, tok_span)?;
            tokens.push(Token {
                kind: TokenKind::IntLit { val, signed, ty },
                span: tok_span,
                start_byte: start,
                end_byte: i,
            });
            continue;
        }

        // Multi-char operators
        let next = bytes.get(i.saturating_add(1)).copied();
        let two_char = match (b, next) {
            (b'-', Some(b'>')) => Some(TokenKind::Arrow),
            (b'=', Some(b'>')) => Some(TokenKind::FatArrow),
            (b'.', Some(b'.')) => Some(TokenKind::DotDot),
            (b'<', Some(b'<')) => Some(TokenKind::Shl),
            (b'>', Some(b'>')) => Some(TokenKind::Shr),
            (b'=', Some(b'=')) => Some(TokenKind::EqEq),
            (b'!', Some(b'=')) => Some(TokenKind::BangEq),
            (b'<', Some(b'=')) => Some(TokenKind::Le),
            (b'>', Some(b'=')) => Some(TokenKind::Ge),
            (b'&', Some(b'&')) => Some(TokenKind::AmpAmp),
            (b'|', Some(b'|')) => Some(TokenKind::PipePipe),
            (b'+', Some(b'+')) => Some(TokenKind::PlusPlus),
            (b'-', Some(b'-')) => Some(TokenKind::MinusMinus),
            (b'+', Some(b'=')) => Some(TokenKind::PlusEq),
            (b'-', Some(b'=')) => Some(TokenKind::MinusEq),
            (b'|', Some(b'=')) => Some(TokenKind::PipeEq),
            (b'&', Some(b'=')) => Some(TokenKind::AmpEq),
            (b'^', Some(b'=')) => Some(TokenKind::CaretEq),
            _ => None,
        };
        if let Some(kind) = two_char {
            let start = i;
            let end = i.saturating_add(2);
            tokens.push(Token {
                kind,
                span: tok_span,
                start_byte: start,
                end_byte: end,
            });
            i = end;
            col = col.saturating_add(2);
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
            b'#' => TokenKind::Hash,
            b'+' => TokenKind::Plus,
            b'-' => TokenKind::Minus,
            b'*' => TokenKind::Star,
            b'&' => TokenKind::Amp,
            b'|' => TokenKind::Pipe,
            b'^' => TokenKind::Caret,
            b'!' => TokenKind::Bang,
            b'~' => TokenKind::Tilde,
            b'=' => TokenKind::Eq,
            b'<' => TokenKind::Lt,
            b'>' => TokenKind::Gt,
            other => {
                return Err(TranspileError::with_span(
                    "E_R2N_LEX",
                    tok_span,
                    format!("unexpected character `{}`", char::from(other)),
                ));
            }
        };
        let start = i;
        let end = i.saturating_add(1);
        tokens.push(Token {
            kind: single,
            span: tok_span,
            start_byte: start,
            end_byte: end,
        });
        i = end;
        col = col.saturating_add(1);
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: SourceSpan::new(line, col),
        start_byte: src.len(),
        end_byte: src.len(),
    });
    let pre_directives = contracts.pre.clone();
    Ok(LexOutput {
        pre_directives,
        contracts,
        proof_hints,
        tokens,
    })
}
