#![forbid(unsafe_code)]
//! Mechanical `#![no_std]` Rust -> Canonical StoreWorld `.nssa` Lowering Engine.
//!
//! Strictly UNTRUSTED frontend (`execution_admitted: false`, `source_verified: false`):
//! - Fail-closed waist rejection BEFORE lowering (`E_NOSTD_UNSAFE_FORBIDDEN`,
//!   `E_NOSTD_RAW_PTR_FORBIDDEN`, `E_NOSTD_ALLOC_FORBIDDEN`, `E_NOSTD_RECURSION_FORBIDDEN`,
//!   `E_NOSTD_HIGHER_ORDER_FORBIDDEN`, `E_NOSTD_FLOAT_FORBIDDEN`, `E_NOSTD_UNSUPPORTED_CONSTRUCT`).
//! - 100% general-purpose AST lowering (ZERO function-name dispatch / ZERO hardcoded templates).
//! - Every emitted `.nssa` program is verified to parse cleanly under BOTH
//!   `noble_ssa_ast::parse_store_world_ssa` (authoritative alpha-normalized `ssa_blake3`) AND
//!   `noble_ssa::nssa_store_world_ir::parse_store_world_ssa`.

use std::collections::{BTreeMap, BTreeSet};

use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa as parse_sw_full;

use crate::module_scanner::{
    parse_outer_attributes, resolve_primitive_assoc_const, skip_balanced_group, IntSuffix,
    OuterAttrDisposition, ScannedFunction, ScannedModule, SourceSpan, Token, TokenKind,
};
use crate::parity_report::{
    AbiParamSlot, FunctionConversionStatus, LowerError, NostdErrorCode, ReturnEncoding,
};

const MAX_INLINE_DEPTH: usize = 8;
const MAX_READABLE_SLICE_BOUND: u64 = 1_073_741_824; // 1 GiB (< 2^62)

// ============================================================================
// Types
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum RustType {
    Bool,
    U8,
    U16,
    U32,
    U64,
    Usize,
    I32,
    I64,
    Unit,
    UnitEnum(String),
    SliceU8 { is_mut: bool },
    ArrayU8 { len: u64, is_mut: bool },
    Option(Box<RustType>),
    Result { ok: Box<RustType>, err_enum: String },
}

impl RustType {
    fn is_signed(&self) -> bool {
        matches!(self, Self::I32 | Self::I64)
    }

    fn unsigned_max(&self) -> Option<u64> {
        match self {
            Self::Bool => Some(1),
            Self::U8 => Some(u64::from(u8::MAX)),
            Self::U16 => Some(u64::from(u16::MAX)),
            Self::U32 => Some(u64::from(u32::MAX)),
            Self::U64 | Self::Usize => Some(u64::MAX),
            Self::I32
            | Self::I64
            | Self::Unit
            | Self::UnitEnum(_)
            | Self::SliceU8 { is_mut: _ }
            | Self::ArrayU8 { len: _, is_mut: _ }
            | Self::Option(_)
            | Self::Result {
                ok: _,
                err_enum: _,
            } => None,
        }
    }

    fn display_name(&self) -> String {
        match self {
            Self::Bool => "bool".to_string(),
            Self::U8 => "u8".to_string(),
            Self::U16 => "u16".to_string(),
            Self::U32 => "u32".to_string(),
            Self::U64 => "u64".to_string(),
            Self::Usize => "usize".to_string(),
            Self::I32 => "i32".to_string(),
            Self::I64 => "i64".to_string(),
            Self::Unit => "()".to_string(),
            Self::UnitEnum(e) => e.clone(),
            Self::SliceU8 { is_mut: false } => "&[u8]".to_string(),
            Self::SliceU8 { is_mut: true } => "&mut [u8]".to_string(),
            Self::ArrayU8 { len, is_mut: false } => format!("&[u8; {len}]"),
            Self::ArrayU8 { len, is_mut: true } => format!("&mut [u8; {len}]"),
            Self::Option(inner) => format!("Option<{}>", inner.display_name()),
            Self::Result { ok, err_enum } => format!("Result<{}, {err_enum}>", ok.display_name()),
        }
    }

    fn is_scalar_value(&self) -> bool {
        matches!(
            self,
            Self::Bool
                | Self::U8
                | Self::U16
                | Self::U32
                | Self::U64
                | Self::Usize
                | Self::I32
                | Self::I64
                | Self::UnitEnum(_)
        )
    }
}

fn is_ident(tok: &Token, s: &str) -> bool {
    matches!(&tok.kind, TokenKind::Ident(id) if id == s)
}

fn parse_rust_type(
    tokens: &[Token],
    module: &ScannedModule,
    fn_name: &str,
    fallback_span: SourceSpan,
) -> Result<RustType, LowerError> {
    if tokens.is_empty() {
        return Ok(RustType::Unit);
    }
    let span = tokens[0].span;

    // Unit `()`
    if tokens.len() == 2 && tokens[0].kind == TokenKind::LParen && tokens[1].kind == TokenKind::RParen {
        return Ok(RustType::Unit);
    }

    // Raw pointers fail closed immediately
    if tokens.len() >= 2
        && tokens[0].kind == TokenKind::Star
        && (is_ident(&tokens[1], "const") || is_ident(&tokens[1], "mut"))
    {
        return Err(LowerError::new(
            NostdErrorCode::RawPtrForbidden,
            fn_name,
            span.line,
            span.col,
            "raw pointer type (`*const`/`*mut`) is forbidden by Noble SSA waist",
        ));
    }

    // Reference types: `&[u8]`, `&mut [u8]`, `&[u8; N]`, `&mut [u8; N]`, `&dyn ...`
    if tokens[0].kind == TokenKind::Amp {
        let mut idx = 1usize;
        if matches!(tokens.get(idx).map(|t| &t.kind), Some(TokenKind::Lifetime(_))) {
            idx = idx.saturating_add(1);
        }
        let is_mut = if tokens.get(idx).is_some_and(|t| is_ident(t, "mut")) {
            idx = idx.saturating_add(1);
            true
        } else {
            false
        };
        if tokens.get(idx).is_some_and(|t| is_ident(t, "dyn")) {
            return Err(LowerError::new(
                NostdErrorCode::HigherOrderForbidden,
                fn_name,
                tokens[idx].span.line,
                tokens[idx].span.col,
                "trait object (`dyn`) is forbidden by Noble SSA waist",
            ));
        }
        if tokens.get(idx).map(|t| &t.kind) == Some(&TokenKind::LBracket)
            && tokens.last().map(|t| &t.kind) == Some(&TokenKind::RBracket)
        {
            let inner = &tokens[idx.saturating_add(1)..tokens.len().saturating_sub(1)];
            if inner.len() == 1 && is_ident(&inner[0], "u8") {
                return Ok(RustType::SliceU8 { is_mut });
            }
            if inner.len() >= 3 && is_ident(&inner[0], "u8") && inner[1].kind == TokenKind::Semi {
                if let Some(len_i128) = crate::module_scanner::eval_const_expr(&inner[2..], &module.consts) {
                    if let Ok(len) = u64::try_from(len_i128) {
                        if len > 0 && len < (1u64 << 30) {
                            return Ok(RustType::ArrayU8 { len, is_mut });
                        }
                    }
                }
            }
        }
        return Err(LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            fn_name,
            span.line,
            span.col,
            "only `&[u8]`, `&mut [u8]`, and `&[u8; N]` reference types are supported",
        ));
    }

    // Single identifier types
    if tokens.len() == 1 {
        if let TokenKind::Ident(name) = &tokens[0].kind {
            return match name.as_str() {
                "bool" => Ok(RustType::Bool),
                "u8" => Ok(RustType::U8),
                "u16" => Ok(RustType::U16),
                "u32" => Ok(RustType::U32),
                "u64" => Ok(RustType::U64),
                "usize" => Ok(RustType::Usize),
                "i32" => Ok(RustType::I32),
                "i64" => Ok(RustType::I64),
                "f32" | "f64" => Err(LowerError::new(
                    NostdErrorCode::FloatForbidden,
                    fn_name,
                    span.line,
                    span.col,
                    format!("floating-point type `{name}` is forbidden by Noble SSA waist"),
                )),
                "Vec" | "Box" | "String" | "BTreeMap" | "BTreeSet" | "HashMap" | "HashSet"
                | "Arc" | "Rc" => Err(LowerError::new(
                    NostdErrorCode::AllocForbidden,
                    fn_name,
                    span.line,
                    span.col,
                    format!("heap/alloc type `{name}` is forbidden by Noble SSA waist"),
                )),
                other => {
                    if let Some(en) = module.enums.get(other) {
                        if en.is_unit_only {
                            return Ok(RustType::UnitEnum(other.to_string()));
                        }
                    }
                    Err(LowerError::new(
                        NostdErrorCode::UnsupportedConstruct,
                        fn_name,
                        span.line,
                        span.col,
                        format!("unsupported type `{other}`"),
                    ))
                }
            };
        }
    }

    // Generic `Option<T>` or `Result<T, E>`
    if tokens.len() >= 4
        && tokens[1].kind == TokenKind::Lt
        && tokens.last().map(|t| &t.kind) == Some(&TokenKind::Gt)
    {
        if let TokenKind::Ident(outer) = &tokens[0].kind {
            let inner = &tokens[2..tokens.len().saturating_sub(1)];
            if outer == "Option" {
                let inner_ty = parse_rust_type(inner, module, fn_name, span)?;
                if inner_ty.is_scalar_value() || inner_ty == RustType::Unit {
                    return Ok(RustType::Option(Box::new(inner_ty)));
                }
            } else if outer == "Result" {
                if let Some(comma_pos) = find_top_level_comma(inner) {
                    let ok_ty = parse_rust_type(&inner[..comma_pos], module, fn_name, span)?;
                    let err_slice = &inner[comma_pos.saturating_add(1)..];
                    if err_slice.len() == 1 {
                        if let TokenKind::Ident(err_name) = &err_slice[0].kind {
                            if let Some(en) = module.enums.get(err_name) {
                                if en.is_unit_only
                                    && (ok_ty.is_scalar_value() || ok_ty == RustType::Unit)
                                {
                                    return Ok(RustType::Result {
                                        ok: Box::new(ok_ty),
                                        err_enum: err_name.clone(),
                                    });
                                }
                            }
                        }
                    }
                }
            } else if matches!(
                outer.as_str(),
                "Vec" | "Box" | "BTreeMap" | "BTreeSet" | "HashMap" | "HashSet" | "Arc" | "Rc"
            ) {
                return Err(LowerError::new(
                    NostdErrorCode::AllocForbidden,
                    fn_name,
                    span.line,
                    span.col,
                    format!("heap/alloc type `{outer}<...>` is forbidden by Noble SSA waist"),
                ));
            }
        }
    }

    Err(LowerError::new(
        NostdErrorCode::UnsupportedConstruct,
        fn_name,
        fallback_span.line,
        fallback_span.col,
        "unsupported Rust type in function signature",
    ))
}

fn find_top_level_comma(tokens: &[Token]) -> Option<usize> {
    let mut depth: usize = 0;
    for (i, t) in tokens.iter().enumerate() {
        match t.kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace | TokenKind::Lt => {
                depth = depth.saturating_add(1);
            }
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace | TokenKind::Gt => {
                depth = depth.saturating_sub(1);
            }
            TokenKind::Comma if depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

// ============================================================================
// Verus Ghost Stripping Inside Executable Function Bodies + Waist Pre-Scan
// ============================================================================

/// Strip `#[cfg(verus_keep_ghost)] <ghost stmt/macro>` and `#[cfg_attr(verus_keep_ghost, ...)]`
/// attributes recursively from a function body token stream, leaving 100% of executable Rust code intact.
fn strip_verus_ghost_tokens(
    tokens: &[Token],
    fn_name: &str,
) -> Result<Vec<Token>, LowerError> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut pos = 0usize;
    while pos < tokens.len() {
        // Outer attribute `#[...]`
        if pos + 1 < tokens.len()
            && tokens[pos].kind == TokenKind::Hash
            && tokens[pos + 1].kind == TokenKind::LBracket
        {
            let disposition = parse_outer_attributes(tokens, &mut pos).map_err(|e| {
                LowerError::new(
                    NostdErrorCode::UnsupportedConstruct,
                    fn_name,
                    e.line,
                    e.col,
                    e.message,
                )
            })?;
            match disposition {
                OuterAttrDisposition::StripVerusGhostItem
                | OuterAttrDisposition::StripTestItem => {
                    skip_ghost_stmt_in_body(tokens, &mut pos, fn_name)?;
                }
                OuterAttrDisposition::StripVerusAttrOnly | OuterAttrDisposition::KeepItem => {}
            }
            continue;
        }
        // Unannotated `proof! { ... }` or `proof_decl! { ... }`
        if pos + 1 < tokens.len()
            && (is_ident(&tokens[pos], "proof") || is_ident(&tokens[pos], "proof_decl"))
            && tokens[pos + 1].kind == TokenKind::Bang
        {
            skip_ghost_stmt_in_body(tokens, &mut pos, fn_name)?;
            continue;
        }
        out.push(tokens[pos].clone());
        pos = pos.saturating_add(1);
    }
    Ok(out)
}

fn skip_ghost_stmt_in_body(
    tokens: &[Token],
    pos: &mut usize,
    fn_name: &str,
) -> Result<(), LowerError> {
    while *pos < tokens.len() {
        match tokens[*pos].kind {
            TokenKind::LBrace => {
                let _ = skip_balanced_group(tokens, pos).map_err(|e| {
                    LowerError::new(
                        NostdErrorCode::UnsupportedConstruct,
                        fn_name,
                        e.line,
                        e.col,
                        e.message,
                    )
                })?;
                if tokens.get(*pos).map(|t| &t.kind) == Some(&TokenKind::Semi) {
                    *pos = pos.saturating_add(1);
                }
                return Ok(());
            }
            TokenKind::Semi => {
                *pos = pos.saturating_add(1);
                return Ok(());
            }
            TokenKind::LParen | TokenKind::LBracket => {
                let _ = skip_balanced_group(tokens, pos).map_err(|e| {
                    LowerError::new(
                        NostdErrorCode::UnsupportedConstruct,
                        fn_name,
                        e.line,
                        e.col,
                        e.message,
                    )
                })?;
            }
            _ => {
                *pos = pos.saturating_add(1);
            }
        }
    }
    Ok(())
}

fn is_alloc_ident(id: &str) -> bool {
    matches!(
        id,
        "Vec"
            | "Box"
            | "String"
            | "BTreeMap"
            | "BTreeSet"
            | "HashMap"
            | "HashSet"
            | "Arc"
            | "Rc"
            | "VecDeque"
            | "BinaryHeap"
            | "LinkedList"
            | "alloc"
    )
}

/// Check if a `|` or `||` token at `idx` in `tokens` starts a Rust closure (`|x| ...` or `|| ...`).
fn looks_like_closure_pipe(tokens: &[Token], idx: usize) -> bool {
    if idx == 0 {
        return true;
    }
    let prev = &tokens[idx.saturating_sub(1)].kind;
    if matches!(prev, TokenKind::Ident(s) if s == "move" || s == "return" || s == "else") {
        return true;
    }
    matches!(
        prev,
        TokenKind::LParen
            | TokenKind::Comma
            | TokenKind::Eq
            | TokenKind::LBrace
            | TokenKind::LBracket
            | TokenKind::Semi
            | TokenKind::FatArrow
    )
}

/// Fail-closed Noble SSA waist pre-scan over a function's signature + cleaned executable body.
fn check_function_waist(
    func: &ScannedFunction,
    cleaned_body: &[Token],
) -> Result<(), LowerError> {
    if func.is_unsafe {
        return Err(LowerError::new(
            NostdErrorCode::UnsafeForbidden,
            &func.name,
            func.span.line,
            func.span.col,
            "`unsafe fn` is forbidden by Noble SSA waist",
        ));
    }

    // Check parameter and return type tokens for forbidden waist constructs
    let mut sig_tokens: Vec<&Token> = Vec::new();
    for p in &func.params {
        for t in &p.ty_tokens {
            sig_tokens.push(t);
        }
    }
    for t in &func.ret_tokens {
        sig_tokens.push(t);
    }

    for i in 0..sig_tokens.len() {
        let t = sig_tokens[i];
        if is_ident(t, "unsafe") {
            return Err(LowerError::new(
                NostdErrorCode::UnsafeForbidden,
                &func.name,
                t.span.line,
                t.span.col,
                "`unsafe` in signature is forbidden by Noble SSA waist",
            ));
        }
        if t.kind == TokenKind::Star {
            if let Some(next) = sig_tokens.get(i.saturating_add(1)) {
                if is_ident(next, "const") || is_ident(next, "mut") {
                    return Err(LowerError::new(
                        NostdErrorCode::RawPtrForbidden,
                        &func.name,
                        t.span.line,
                        t.span.col,
                        "raw pointer (`*const`/`*mut`) in signature is forbidden",
                    ));
                }
            }
        }
        if let TokenKind::Ident(id) = &t.kind {
            if is_alloc_ident(id) {
                return Err(LowerError::new(
                    NostdErrorCode::AllocForbidden,
                    &func.name,
                    t.span.line,
                    t.span.col,
                    format!("heap/alloc type `{id}` in signature is forbidden"),
                ));
            }
            if id == "f32" || id == "f64" {
                return Err(LowerError::new(
                    NostdErrorCode::FloatForbidden,
                    &func.name,
                    t.span.line,
                    t.span.col,
                    format!("floating-point type `{id}` in signature is forbidden"),
                ));
            }
            if id == "dyn" || id == "Fn" || id == "FnMut" || id == "FnOnce" || id == "fn" {
                return Err(LowerError::new(
                    NostdErrorCode::HigherOrderForbidden,
                    &func.name,
                    t.span.line,
                    t.span.col,
                    format!("higher-order / trait-object `{id}` in signature is forbidden"),
                ));
            }
        }
    }

    // Check cleaned executable body tokens
    for (i, t) in cleaned_body.iter().enumerate() {
        match &t.kind {
            TokenKind::FloatLit(raw) => {
                return Err(LowerError::new(
                    NostdErrorCode::FloatForbidden,
                    &func.name,
                    t.span.line,
                    t.span.col,
                    format!("floating-point literal `{raw}` is forbidden by Noble SSA waist"),
                ));
            }
            TokenKind::Star => {
                if let Some(next) = cleaned_body.get(i.saturating_add(1)) {
                    if is_ident(next, "const") || is_ident(next, "mut") {
                        return Err(LowerError::new(
                            NostdErrorCode::RawPtrForbidden,
                            &func.name,
                            t.span.line,
                            t.span.col,
                            "raw pointer cast/type (`*const`/`*mut`) is forbidden",
                        ));
                    }
                }
            }
            TokenKind::Pipe | TokenKind::OrOr => {
                if looks_like_closure_pipe(cleaned_body, i) {
                    return Err(LowerError::new(
                        NostdErrorCode::HigherOrderForbidden,
                        &func.name,
                        t.span.line,
                        t.span.col,
                        "closures (`|...|`) are forbidden by Noble SSA waist",
                    ));
                }
            }
            TokenKind::Ident(id) => {
                if id == "unsafe" {
                    return Err(LowerError::new(
                        NostdErrorCode::UnsafeForbidden,
                        &func.name,
                        t.span.line,
                        t.span.col,
                        "`unsafe` block is forbidden by Noble SSA waist",
                    ));
                }
                if is_alloc_ident(id) {
                    return Err(LowerError::new(
                        NostdErrorCode::AllocForbidden,
                        &func.name,
                        t.span.line,
                        t.span.col,
                        format!("heap/alloc construct `{id}` is forbidden by Noble SSA waist"),
                    ));
                }
                if (id == "vec" || id == "format")
                    && cleaned_body.get(i.saturating_add(1)).map(|nt| &nt.kind)
                        == Some(&TokenKind::Bang)
                {
                    return Err(LowerError::new(
                        NostdErrorCode::AllocForbidden,
                        &func.name,
                        t.span.line,
                        t.span.col,
                        format!("allocating macro `{id}!` is forbidden by Noble SSA waist"),
                    ));
                }
                if id == "f32" || id == "f64" {
                    return Err(LowerError::new(
                        NostdErrorCode::FloatForbidden,
                        &func.name,
                        t.span.line,
                        t.span.col,
                        format!("floating-point type `{id}` is forbidden by Noble SSA waist"),
                    ));
                }
                if id == "dyn" || id == "Fn" || id == "FnMut" || id == "FnOnce" {
                    return Err(LowerError::new(
                        NostdErrorCode::HigherOrderForbidden,
                        &func.name,
                        t.span.line,
                        t.span.col,
                        format!("higher-order / trait-object `{id}` is forbidden by Noble SSA waist"),
                    ));
                }
                if id == &func.name
                    && cleaned_body.get(i.saturating_add(1)).map(|nt| &nt.kind)
                        == Some(&TokenKind::LParen)
                {
                    let prev_is_dot_or_cc = i > 0
                        && matches!(
                            cleaned_body[i.saturating_sub(1)].kind,
                            TokenKind::Dot | TokenKind::ColonColon
                        );
                    if !prev_is_dot_or_cc {
                        return Err(LowerError::new(
                            NostdErrorCode::RecursionForbidden,
                            &func.name,
                            t.span.line,
                            t.span.col,
                            format!("direct recursion calling `{}` is forbidden by Noble SSA waist", func.name),
                        ));
                    }
                }
            }
            _ => {}
        }
    }

    Ok(())
}

// ============================================================================
// Recursive-Descent AST for the Pure `#![no_std]` Rust Subset
// ============================================================================

#[derive(Clone, Debug)]
struct Block {
    stmts: Vec<Stmt>,
    tail: Option<Box<Expr>>,
    span: SourceSpan,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    RemAssign,
    BitAndAssign,
    BitOrAssign,
    BitXorAssign,
    ShlAssign,
    ShrAssign,
}

#[derive(Clone, Debug)]
enum AssignTarget {
    Var(String),
    Index { base: String, idx: Expr },
}

#[derive(Clone, Debug)]
enum Stmt {
    Let {
        name: String,
        ty_hint: Option<Vec<Token>>,
        init: Expr,
        span: SourceSpan,
    },
    Assign {
        target: AssignTarget,
        op: AssignOp,
        value: Expr,
        span: SourceSpan,
    },
    Return {
        value: Option<Expr>,
        span: SourceSpan,
    },
    Break {
        span: SourceSpan,
    },
    While {
        cond: Expr,
        body: Block,
        span: SourceSpan,
    },
    For {
        var: String,
        start: Expr,
        end: Expr,
        inclusive: bool,
        body: Block,
        span: SourceSpan,
    },
    Expr {
        expr: Expr,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    LogAnd,
    LogOr,
}

#[derive(Clone, Debug)]
enum MatchPattern {
    Wildcard,
    IntLit(i128),
    BoolLit(bool),
    Path(Vec<String>),
    SomeBind(String),
    SomeWild,
    NonePat,
    OkBind(String),
    OkUnit,
    ErrBind(String),
    ErrWild,
    ErrPath(Vec<String>),
    Or(Vec<MatchPattern>),
}

#[derive(Clone, Debug)]
struct MatchArm {
    pattern: MatchPattern,
    body: Expr,
    span: SourceSpan,
}

#[derive(Clone, Debug)]
enum Expr {
    IntLit {
        value: u128,
        suffix: IntSuffix,
        span: SourceSpan,
    },
    BoolLit(bool, SourceSpan),
    Unit(SourceSpan),
    Var(String, SourceSpan),
    Path {
        segs: Vec<String>,
        span: SourceSpan,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
        span: SourceSpan,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: SourceSpan,
    },
    Cast {
        expr: Box<Expr>,
        ty_name: String,
        span: SourceSpan,
    },
    Call {
        path: Vec<String>,
        args: Vec<Expr>,
        span: SourceSpan,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<Expr>,
        span: SourceSpan,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
        span: SourceSpan,
    },
    ArrayLit {
        elems: Vec<Expr>,
        span: SourceSpan,
    },
    If {
        cond: Box<Expr>,
        then_block: Block,
        else_block: Option<Block>,
        span: SourceSpan,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
        span: SourceSpan,
    },
    Block(Block),
    Return {
        value: Option<Box<Expr>>,
        span: SourceSpan,
    },
}

impl Expr {
    fn span(&self) -> SourceSpan {
        match self {
            Self::IntLit {
                value: _,
                suffix: _,
                span,
            }
            | Self::BoolLit(_, span)
            | Self::Unit(span)
            | Self::Var(_, span)
            | Self::Path { segs: _, span }
            | Self::Unary {
                op: _,
                expr: _,
                span,
            }
            | Self::Binary {
                op: _,
                lhs: _,
                rhs: _,
                span,
            }
            | Self::Cast {
                expr: _,
                ty_name: _,
                span,
            }
            | Self::Call {
                path: _,
                args: _,
                span,
            }
            | Self::MethodCall {
                receiver: _,
                method: _,
                args: _,
                span,
            }
            | Self::Index {
                base: _,
                index: _,
                span,
            }
            | Self::ArrayLit { elems: _, span }
            | Self::If {
                cond: _,
                then_block: _,
                else_block: _,
                span,
            }
            | Self::Match {
                scrutinee: _,
                arms: _,
                span,
            }
            | Self::Return { value: _, span } => *span,
            Self::Block(b) => b.span,
        }
    }
}

struct BodyParser<'a> {
    tokens: &'a [Token],
    pos: usize,
    fn_name: &'a str,
}

impl<'a> BodyParser<'a> {
    fn new(tokens: &'a [Token], fn_name: &'a str) -> Self {
        Self {
            tokens,
            pos: 0,
            fn_name,
        }
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn peek_kind(&self) -> Option<&TokenKind> {
        self.tokens.get(self.pos).map(|t| &t.kind)
    }

    fn peek_is_ident(&self, kw: &str) -> bool {
        self.peek().is_some_and(|t| is_ident(t, kw))
    }

    fn current_span(&self) -> SourceSpan {
        self.peek()
            .or_else(|| self.tokens.last())
            .map(|t| t.span)
            .unwrap_or(SourceSpan {
                line: 1,
                col: 1,
                start: 0,
                end: 0,
            })
    }

    fn err(&self, span: SourceSpan, msg: impl Into<String>) -> LowerError {
        LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            self.fn_name,
            span.line,
            span.col,
            msg,
        )
    }

    fn expect_kind(&mut self, expected: TokenKind, label: &str) -> Result<SourceSpan, LowerError> {
        let span = self.current_span();
        if self.peek_kind() == Some(&expected) {
            self.pos = self.pos.saturating_add(1);
            Ok(span)
        } else {
            Err(self.err(span, format!("expected `{label}`")))
        }
    }

    fn expect_ident(&mut self, label: &str) -> Result<(String, SourceSpan), LowerError> {
        let span = self.current_span();
        match self.peek() {
            Some(Token {
                kind: TokenKind::Ident(s),
                span: sp,
            }) => {
                let res = (s.clone(), *sp);
                self.pos = self.pos.saturating_add(1);
                Ok(res)
            }
            _ => Err(self.err(span, format!("expected identifier for {label}"))),
        }
    }

    fn parse_block(&mut self) -> Result<Block, LowerError> {
        let open_span = self.expect_kind(TokenKind::LBrace, "{")?;
        let mut stmts = Vec::new();
        let mut tail: Option<Box<Expr>> = None;

        while self.pos < self.tokens.len() && self.peek_kind() != Some(&TokenKind::RBrace) {
            if self.peek_kind() == Some(&TokenKind::Semi) {
                self.pos = self.pos.saturating_add(1);
                continue;
            }
            if self.peek_is_ident("let") {
                stmts.push(self.parse_let_stmt()?);
                continue;
            }
            if self.peek_is_ident("return") {
                let span = self.current_span();
                self.pos = self.pos.saturating_add(1);
                let val = if matches!(
                    self.peek_kind(),
                    Some(TokenKind::Semi | TokenKind::RBrace)
                ) {
                    None
                } else {
                    Some(self.parse_expr()?)
                };
                if self.peek_kind() == Some(&TokenKind::Semi) {
                    self.pos = self.pos.saturating_add(1);
                }
                stmts.push(Stmt::Return { value: val, span });
                continue;
            }
            if self.peek_is_ident("break") {
                let span = self.current_span();
                self.pos = self.pos.saturating_add(1);
                if self.peek_kind() == Some(&TokenKind::Semi) {
                    self.pos = self.pos.saturating_add(1);
                }
                stmts.push(Stmt::Break { span });
                continue;
            }
            if self.peek_is_ident("while") {
                stmts.push(self.parse_while_stmt()?);
                continue;
            }
            if self.peek_is_ident("for") {
                stmts.push(self.parse_for_stmt()?);
                continue;
            }

            // Try assignment statement (`x = ...;`, `x += ...;`, `buf[i] = ...;`)
            if let Some(assign_stmt) = self.try_parse_assign_stmt()? {
                stmts.push(assign_stmt);
                continue;
            }

            let expr = self.parse_expr()?;
            let is_block_like = matches!(
                expr,
                Expr::If {
                    cond: _,
                    then_block: _,
                    else_block: _,
                    span: _,
                } | Expr::Match {
                    scrutinee: _,
                    arms: _,
                    span: _,
                } | Expr::Block(_)
            );
            if self.peek_kind() == Some(&TokenKind::Semi) {
                self.pos = self.pos.saturating_add(1);
                stmts.push(Stmt::Expr { expr });
            } else if self.peek_kind() == Some(&TokenKind::RBrace) {
                tail = Some(Box::new(expr));
                break;
            } else if is_block_like {
                stmts.push(Stmt::Expr { expr });
            } else {
                return Err(self.err(self.current_span(), "expected `;` or `}` after expression"));
            }
        }

        let _ = self.expect_kind(TokenKind::RBrace, "}")?;
        Ok(Block {
            stmts,
            tail,
            span: open_span,
        })
    }

    fn parse_let_stmt(&mut self) -> Result<Stmt, LowerError> {
        let span = self.current_span();
        self.pos = self.pos.saturating_add(1); // skip `let`
        if self.peek_is_ident("mut") {
            self.pos = self.pos.saturating_add(1);
        }
        let (name, _) = self.expect_ident("local variable name")?;
        let mut ty_hint = None;
        if self.peek_kind() == Some(&TokenKind::Colon) {
            self.pos = self.pos.saturating_add(1);
            let tstart = self.pos;
            while self.pos < self.tokens.len()
                && self.peek_kind() != Some(&TokenKind::Eq)
                && self.peek_kind() != Some(&TokenKind::Semi)
            {
                if matches!(
                    self.peek_kind(),
                    Some(TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace)
                ) {
                    let _ = skip_balanced_group(self.tokens, &mut self.pos).map_err(|e| {
                        LowerError::new(
                            NostdErrorCode::UnsupportedConstruct,
                            self.fn_name,
                            e.line,
                            e.col,
                            e.message,
                        )
                    })?;
                } else {
                    self.pos = self.pos.saturating_add(1);
                }
            }
            ty_hint = Some(self.tokens[tstart..self.pos].to_vec());
        }
        let _ = self.expect_kind(TokenKind::Eq, "=")?;
        let init = self.parse_expr()?;
        let _ = self.expect_kind(TokenKind::Semi, ";")?;
        Ok(Stmt::Let {
            name,
            ty_hint,
            init,
            span,
        })
    }

    fn try_parse_assign_stmt(&mut self) -> Result<Option<Stmt>, LowerError> {
        let saved = self.pos;
        let Some(Token {
            kind: TokenKind::Ident(var_name),
            span,
        }) = self.peek().cloned()
        else {
            return Ok(None);
        };
        if matches!(
            var_name.as_str(),
            "if" | "match" | "while" | "for" | "return" | "break" | "let" | "loop"
        ) {
            return Ok(None);
        }
        self.pos = self.pos.saturating_add(1);

        let target = if self.peek_kind() == Some(&TokenKind::LBracket) {
            self.pos = self.pos.saturating_add(1);
            let idx = match self.parse_expr() {
                Ok(e) => e,
                Err(_) => {
                    self.pos = saved;
                    return Ok(None);
                }
            };
            if self.peek_kind() != Some(&TokenKind::RBracket) {
                self.pos = saved;
                return Ok(None);
            }
            self.pos = self.pos.saturating_add(1);
            AssignTarget::Index {
                base: var_name,
                idx,
            }
        } else {
            AssignTarget::Var(var_name)
        };

        let op = match self.peek_kind() {
            Some(TokenKind::Eq) => AssignOp::Assign,
            Some(TokenKind::PlusEq) => AssignOp::AddAssign,
            Some(TokenKind::MinusEq) => AssignOp::SubAssign,
            Some(TokenKind::StarEq) => AssignOp::MulAssign,
            Some(TokenKind::SlashEq) => AssignOp::DivAssign,
            Some(TokenKind::PercentEq) => AssignOp::RemAssign,
            Some(TokenKind::AndEq) => AssignOp::BitAndAssign,
            Some(TokenKind::OrEq) => AssignOp::BitOrAssign,
            Some(TokenKind::CaretEq) => AssignOp::BitXorAssign,
            Some(TokenKind::ShlEq) => AssignOp::ShlAssign,
            Some(TokenKind::ShrEq) => AssignOp::ShrAssign,
            _ => {
                self.pos = saved;
                return Ok(None);
            }
        };
        self.pos = self.pos.saturating_add(1);
        let value = self.parse_expr()?;
        let _ = self.expect_kind(TokenKind::Semi, ";")?;
        Ok(Some(Stmt::Assign {
            target,
            op,
            value,
            span,
        }))
    }

    fn parse_while_stmt(&mut self) -> Result<Stmt, LowerError> {
        let span = self.current_span();
        self.pos = self.pos.saturating_add(1); // skip `while`
        let cond = self.parse_expr()?;
        let body = self.parse_block()?;
        Ok(Stmt::While { cond, body, span })
    }

    fn parse_for_stmt(&mut self) -> Result<Stmt, LowerError> {
        let span = self.current_span();
        self.pos = self.pos.saturating_add(1); // skip `for`
        let (var, _) = self.expect_ident("for loop variable")?;
        if !self.peek_is_ident("in") {
            return Err(self.err(self.current_span(), "expected `in` in `for` loop"));
        }
        self.pos = self.pos.saturating_add(1);
        let start = self.parse_expr()?;
        let inclusive = match self.peek_kind() {
            Some(TokenKind::DotDot) => {
                self.pos = self.pos.saturating_add(1);
                false
            }
            Some(TokenKind::DotDotEq) => {
                self.pos = self.pos.saturating_add(1);
                true
            }
            _ => {
                return Err(self.err(
                    self.current_span(),
                    "expected `..` or `..=` range in `for` loop",
                ));
            }
        };
        let end = self.parse_expr()?;
        let body = self.parse_block()?;
        Ok(Stmt::For {
            var,
            start,
            end,
            inclusive,
            body,
            span,
        })
    }

    fn parse_expr(&mut self) -> Result<Expr, LowerError> {
        if self.peek_is_ident("return") {
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let val = if matches!(
                self.peek_kind(),
                Some(TokenKind::Comma | TokenKind::Semi | TokenKind::RBrace)
            ) {
                None
            } else {
                Some(Box::new(self.parse_expr()?))
            };
            return Ok(Expr::Return { value: val, span });
        }
        self.parse_log_or()
    }

    fn parse_log_or(&mut self) -> Result<Expr, LowerError> {
        let mut lhs = self.parse_log_and()?;
        while self.peek_kind() == Some(&TokenKind::OrOr) {
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_log_and()?;
            lhs = Expr::Binary {
                op: BinOp::LogOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_log_and(&mut self) -> Result<Expr, LowerError> {
        let mut lhs = self.parse_cmp()?;
        while self.peek_kind() == Some(&TokenKind::AndAnd) {
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_cmp()?;
            lhs = Expr::Binary {
                op: BinOp::LogAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, LowerError> {
        let mut lhs = self.parse_bitor()?;
        loop {
            let op = match self.peek_kind() {
                Some(TokenKind::EqEq) => BinOp::Eq,
                Some(TokenKind::NotEq) => BinOp::Ne,
                Some(TokenKind::Lt) => BinOp::Lt,
                Some(TokenKind::LtEq) => BinOp::Le,
                Some(TokenKind::Gt) => BinOp::Gt,
                Some(TokenKind::GtEq) => BinOp::Ge,
                _ => break,
            };
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_bitor()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<Expr, LowerError> {
        let mut lhs = self.parse_bitxor()?;
        while self.peek_kind() == Some(&TokenKind::Pipe) {
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_bitxor()?;
            lhs = Expr::Binary {
                op: BinOp::BitOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, LowerError> {
        let mut lhs = self.parse_bitand()?;
        while self.peek_kind() == Some(&TokenKind::Caret) {
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_bitand()?;
            lhs = Expr::Binary {
                op: BinOp::BitXor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, LowerError> {
        let mut lhs = self.parse_shift()?;
        while self.peek_kind() == Some(&TokenKind::Amp) {
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_shift()?;
            lhs = Expr::Binary {
                op: BinOp::BitAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, LowerError> {
        let mut lhs = self.parse_add_sub()?;
        loop {
            let op = match self.peek_kind() {
                Some(TokenKind::Shl) => BinOp::Shl,
                Some(TokenKind::Shr) => BinOp::Shr,
                _ => break,
            };
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_add_sub()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_add_sub(&mut self) -> Result<Expr, LowerError> {
        let mut lhs = self.parse_mul_div()?;
        loop {
            let op = match self.peek_kind() {
                Some(TokenKind::Plus) => BinOp::Add,
                Some(TokenKind::Minus) => BinOp::Sub,
                _ => break,
            };
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_mul_div()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_mul_div(&mut self) -> Result<Expr, LowerError> {
        let mut lhs = self.parse_cast()?;
        loop {
            let op = match self.peek_kind() {
                Some(TokenKind::Star) => BinOp::Mul,
                Some(TokenKind::Slash) => BinOp::Div,
                Some(TokenKind::Percent) => BinOp::Rem,
                _ => break,
            };
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let rhs = self.parse_cast()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<Expr, LowerError> {
        let mut expr = self.parse_unary()?;
        while self.peek_is_ident("as") {
            let span = self.current_span();
            self.pos = self.pos.saturating_add(1);
            let (ty_name, _) = self.expect_ident("cast target type")?;
            expr = Expr::Cast {
                expr: Box::new(expr),
                ty_name,
                span,
            };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, LowerError> {
        match self.peek_kind() {
            Some(TokenKind::Bang) => {
                let span = self.current_span();
                self.pos = self.pos.saturating_add(1);
                let inner = self.parse_unary()?;
                Ok(Expr::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(inner),
                    span,
                })
            }
            Some(TokenKind::Minus) => {
                let span = self.current_span();
                self.pos = self.pos.saturating_add(1);
                let inner = self.parse_unary()?;
                Ok(Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(inner),
                    span,
                })
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<Expr, LowerError> {
        let mut expr = self.parse_primary()?;
        loop {
            match self.peek_kind() {
                Some(TokenKind::Dot) => {
                    let span = self.current_span();
                    self.pos = self.pos.saturating_add(1);
                    let (method, _) = self.expect_ident("method name")?;
                    if self.peek_kind() == Some(&TokenKind::LParen) {
                        let args = self.parse_arg_list()?;
                        expr = Expr::MethodCall {
                            receiver: Box::new(expr),
                            method,
                            args,
                            span,
                        };
                    } else {
                        return Err(self.err(
                            span,
                            format!("unsupported field access `.{method}`"),
                        ));
                    }
                }
                Some(TokenKind::LBracket) => {
                    let span = self.current_span();
                    self.pos = self.pos.saturating_add(1);
                    let idx = self.parse_expr()?;
                    let _ = self.expect_kind(TokenKind::RBracket, "]")?;
                    expr = Expr::Index {
                        base: Box::new(expr),
                        index: Box::new(idx),
                        span,
                    };
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_arg_list(&mut self) -> Result<Vec<Expr>, LowerError> {
        let _ = self.expect_kind(TokenKind::LParen, "(")?;
        let mut args = Vec::new();
        while self.pos < self.tokens.len() && self.peek_kind() != Some(&TokenKind::RParen) {
            args.push(self.parse_expr()?);
            if self.peek_kind() == Some(&TokenKind::Comma) {
                self.pos = self.pos.saturating_add(1);
            } else {
                break;
            }
        }
        let _ = self.expect_kind(TokenKind::RParen, ")")?;
        Ok(args)
    }

    fn parse_if_expr(&mut self) -> Result<Expr, LowerError> {
        let span = self.current_span();
        self.pos = self.pos.saturating_add(1); // skip `if`
        let cond = self.parse_expr()?;
        let then_block = self.parse_block()?;
        let else_block = if self.peek_is_ident("else") {
            self.pos = self.pos.saturating_add(1);
            if self.peek_is_ident("if") {
                let nested = self.parse_if_expr()?;
                let nspan = nested.span();
                Some(Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(nested)),
                    span: nspan,
                })
            } else {
                Some(self.parse_block()?)
            }
        } else {
            None
        };
        Ok(Expr::If {
            cond: Box::new(cond),
            then_block,
            else_block,
            span,
        })
    }

    fn parse_match_expr(&mut self) -> Result<Expr, LowerError> {
        let span = self.current_span();
        self.pos = self.pos.saturating_add(1); // skip `match`
        let scrutinee = self.parse_expr()?;
        let _ = self.expect_kind(TokenKind::LBrace, "{")?;
        let mut arms = Vec::new();
        while self.pos < self.tokens.len() && self.peek_kind() != Some(&TokenKind::RBrace) {
            let arm_span = self.current_span();
            let pattern = self.parse_match_pattern()?;
            let _ = self.expect_kind(TokenKind::FatArrow, "=>")?;
            let body = self.parse_expr()?;
            arms.push(MatchArm {
                pattern,
                body,
                span: arm_span,
            });
            if self.peek_kind() == Some(&TokenKind::Comma) {
                self.pos = self.pos.saturating_add(1);
            }
        }
        let _ = self.expect_kind(TokenKind::RBrace, "}")?;
        Ok(Expr::Match {
            scrutinee: Box::new(scrutinee),
            arms,
            span,
        })
    }

    fn parse_match_pattern(&mut self) -> Result<MatchPattern, LowerError> {
        let first = self.parse_single_pattern()?;
        if self.peek_kind() != Some(&TokenKind::Pipe) {
            return Ok(first);
        }
        let mut pats = vec![first];
        while self.peek_kind() == Some(&TokenKind::Pipe) {
            self.pos = self.pos.saturating_add(1);
            pats.push(self.parse_single_pattern()?);
        }
        Ok(MatchPattern::Or(pats))
    }

    fn parse_single_pattern(&mut self) -> Result<MatchPattern, LowerError> {
        let span = self.current_span();
        match self.peek_kind().cloned() {
            Some(TokenKind::Minus) => {
                self.pos = self.pos.saturating_add(1);
                if let Some(TokenKind::IntLit { value, suffix: _ }) = self.peek_kind().cloned() {
                    self.pos = self.pos.saturating_add(1);
                    let v = i128::try_from(value)
                        .ok()
                        .and_then(|x| x.checked_neg())
                        .ok_or_else(|| self.err(span, "pattern integer overflow"))?;
                    Ok(MatchPattern::IntLit(v))
                } else {
                    Err(self.err(span, "expected integer literal after `-` in match pattern"))
                }
            }
            Some(TokenKind::IntLit { value, suffix: _ }) => {
                self.pos = self.pos.saturating_add(1);
                let v = i128::try_from(value)
                    .map_err(|_| self.err(span, "pattern integer overflow"))?;
                Ok(MatchPattern::IntLit(v))
            }
            Some(TokenKind::ByteLit(b)) => {
                self.pos = self.pos.saturating_add(1);
                Ok(MatchPattern::IntLit(i128::from(b)))
            }
            Some(TokenKind::Ident(id)) => {
                self.pos = self.pos.saturating_add(1);
                if id == "_" {
                    return Ok(MatchPattern::Wildcard);
                }
                if id == "true" {
                    return Ok(MatchPattern::BoolLit(true));
                }
                if id == "false" {
                    return Ok(MatchPattern::BoolLit(false));
                }
                if id == "None" {
                    return Ok(MatchPattern::NonePat);
                }
                if id == "Some" && self.peek_kind() == Some(&TokenKind::LParen) {
                    self.pos = self.pos.saturating_add(1);
                    let (b, _) = self.expect_ident("Some binding")?;
                    let _ = self.expect_kind(TokenKind::RParen, ")")?;
                    return Ok(if b == "_" {
                        MatchPattern::SomeWild
                    } else {
                        MatchPattern::SomeBind(b)
                    });
                }
                if id == "Ok" && self.peek_kind() == Some(&TokenKind::LParen) {
                    self.pos = self.pos.saturating_add(1);
                    if self.peek_kind() == Some(&TokenKind::LParen) {
                        self.pos = self.pos.saturating_add(1);
                        let _ = self.expect_kind(TokenKind::RParen, ")")?;
                        let _ = self.expect_kind(TokenKind::RParen, ")")?;
                        return Ok(MatchPattern::OkUnit);
                    }
                    let (b, _) = self.expect_ident("Ok binding")?;
                    let _ = self.expect_kind(TokenKind::RParen, ")")?;
                    return Ok(MatchPattern::OkBind(b));
                }
                if id == "Err" && self.peek_kind() == Some(&TokenKind::LParen) {
                    self.pos = self.pos.saturating_add(1);
                    let (first_id, _) = self.expect_ident("Err inner pattern")?;
                    if self.peek_kind() == Some(&TokenKind::ColonColon) {
                        let mut segs = vec![first_id];
                        while self.peek_kind() == Some(&TokenKind::ColonColon) {
                            self.pos = self.pos.saturating_add(1);
                            let (seg, _) = self.expect_ident("Err path segment")?;
                            segs.push(seg);
                        }
                        let _ = self.expect_kind(TokenKind::RParen, ")")?;
                        return Ok(MatchPattern::ErrPath(segs));
                    }
                    let _ = self.expect_kind(TokenKind::RParen, ")")?;
                    return Ok(if first_id == "_" {
                        MatchPattern::ErrWild
                    } else {
                        MatchPattern::ErrBind(first_id)
                    });
                }
                // Path pattern like `Enum::Variant`
                let mut segs = vec![id];
                while self.peek_kind() == Some(&TokenKind::ColonColon) {
                    self.pos = self.pos.saturating_add(1);
                    let (seg, _) = self.expect_ident("path segment")?;
                    segs.push(seg);
                }
                Ok(MatchPattern::Path(segs))
            }
            _ => Err(self.err(span, "unsupported match pattern")),
        }
    }

    fn parse_primary(&mut self) -> Result<Expr, LowerError> {
        let span = self.current_span();
        match self.peek_kind().cloned() {
            Some(TokenKind::IntLit { value, suffix }) => {
                self.pos = self.pos.saturating_add(1);
                Ok(Expr::IntLit {
                    value,
                    suffix,
                    span,
                })
            }
            Some(TokenKind::ByteLit(b)) => {
                self.pos = self.pos.saturating_add(1);
                Ok(Expr::IntLit {
                    value: u128::from(b),
                    suffix: IntSuffix::U8,
                    span,
                })
            }
            Some(TokenKind::LParen) => {
                self.pos = self.pos.saturating_add(1);
                if self.peek_kind() == Some(&TokenKind::RParen) {
                    self.pos = self.pos.saturating_add(1);
                    return Ok(Expr::Unit(span));
                }
                let inner = self.parse_expr()?;
                let _ = self.expect_kind(TokenKind::RParen, ")")?;
                Ok(inner)
            }
            Some(TokenKind::LBracket) => {
                self.pos = self.pos.saturating_add(1);
                let mut elems = Vec::new();
                while self.pos < self.tokens.len() && self.peek_kind() != Some(&TokenKind::RBracket)
                {
                    elems.push(self.parse_expr()?);
                    if self.peek_kind() == Some(&TokenKind::Comma) {
                        self.pos = self.pos.saturating_add(1);
                    } else {
                        break;
                    }
                }
                let _ = self.expect_kind(TokenKind::RBracket, "]")?;
                Ok(Expr::ArrayLit { elems, span })
            }
            Some(TokenKind::LBrace) => {
                let blk = self.parse_block()?;
                Ok(Expr::Block(blk))
            }
            Some(TokenKind::Ident(id)) => {
                if id == "if" {
                    return self.parse_if_expr();
                }
                if id == "match" {
                    return self.parse_match_expr();
                }
                if id == "true" {
                    self.pos = self.pos.saturating_add(1);
                    return Ok(Expr::BoolLit(true, span));
                }
                if id == "false" {
                    self.pos = self.pos.saturating_add(1);
                    return Ok(Expr::BoolLit(false, span));
                }
                self.pos = self.pos.saturating_add(1);
                let mut segs = vec![id];
                while self.peek_kind() == Some(&TokenKind::ColonColon) {
                    self.pos = self.pos.saturating_add(1);
                    let (seg, _) = self.expect_ident("path segment")?;
                    segs.push(seg);
                }
                if self.peek_kind() == Some(&TokenKind::LParen) {
                    let args = self.parse_arg_list()?;
                    return Ok(Expr::Call {
                        path: segs,
                        args,
                        span,
                    });
                }
                if segs.len() == 1 {
                    let only = segs.into_iter().next().unwrap_or_default();
                    Ok(Expr::Var(only, span))
                } else {
                    Ok(Expr::Path { segs, span })
                }
            }
            _ => Err(self.err(span, "unsupported expression in `#![no_std]` body")),
        }
    }
}

// ============================================================================
// Return-Presence Static Analysis & Bounded-While Counter Analysis
// ============================================================================

fn block_may_return(block: &Block) -> bool {
    block.stmts.iter().any(stmt_may_return)
        || block.tail.as_deref().is_some_and(expr_may_return)
}

fn stmt_may_return(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Return { value: _, span: _ } => true,
        Stmt::Break { span: _ } => false,
        Stmt::Let {
            name: _,
            ty_hint: _,
            init,
            span: _,
        } => expr_may_return(init),
        Stmt::Assign {
            target,
            op: _,
            value,
            span: _,
        } => {
            let idx_ret = match target {
                AssignTarget::Var(_) => false,
                AssignTarget::Index { base: _, idx } => expr_may_return(idx),
            };
            idx_ret || expr_may_return(value)
        }
        Stmt::While {
            cond,
            body,
            span: _,
        } => expr_may_return(cond) || block_may_return(body),
        Stmt::For {
            var: _,
            start,
            end,
            inclusive: _,
            body,
            span: _,
        } => expr_may_return(start) || expr_may_return(end) || block_may_return(body),
        Stmt::Expr { expr } => expr_may_return(expr),
    }
}

fn expr_may_return(expr: &Expr) -> bool {
    match expr {
        Expr::Return { value: _, span: _ } => true,
        Expr::IntLit {
            value: _,
            suffix: _,
            span: _,
        }
        | Expr::BoolLit(_, _)
        | Expr::Unit(_)
        | Expr::Var(_, _)
        | Expr::Path { segs: _, span: _ } => false,
        Expr::Unary {
            op: _,
            expr: e,
            span: _,
        }
        | Expr::Cast {
            expr: e,
            ty_name: _,
            span: _,
        } => expr_may_return(e),
        Expr::Binary {
            op: _,
            lhs,
            rhs,
            span: _,
        } => expr_may_return(lhs) || expr_may_return(rhs),
        Expr::Call {
            path: _,
            args,
            span: _,
        } => args.iter().any(expr_may_return),
        Expr::MethodCall {
            receiver,
            method: _,
            args,
            span: _,
        } => expr_may_return(receiver) || args.iter().any(expr_may_return),
        Expr::Index {
            base,
            index,
            span: _,
        } => expr_may_return(base) || expr_may_return(index),
        Expr::ArrayLit { elems, span: _ } => elems.iter().any(expr_may_return),
        Expr::If {
            cond,
            then_block,
            else_block,
            span: _,
        } => {
            expr_may_return(cond)
                || block_may_return(then_block)
                || else_block.as_ref().is_some_and(block_may_return)
        }
        Expr::Match {
            scrutinee,
            arms,
            span: _,
        } => expr_may_return(scrutinee) || arms.iter().any(|a| expr_may_return(&a.body)),
        Expr::Block(b) => block_may_return(b),
    }
}

/// Collect top-level `&&` conjuncts from a `while` condition.
fn collect_and_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::LogAnd,
        lhs,
        rhs,
        span: _,
    } = expr
    {
        collect_and_conjuncts(lhs, out);
        collect_and_conjuncts(rhs, out);
    } else {
        out.push(expr);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MonotoneDir {
    Up,
    Down,
}

/// Check that `var` is strictly advanced in `dir` at the top level of `body` (no non-monotone writes).
fn body_monotonically_advances(body: &Block, var: &str, dir: MonotoneDir) -> bool {
    let mut saw_step = false;
    for s in &body.stmts {
        if stmt_modifies_var_non_monotone(s, var, dir, &mut saw_step) {
            return false;
        }
    }
    saw_step
}

fn stmt_modifies_var_non_monotone(
    stmt: &Stmt,
    var: &str,
    dir: MonotoneDir,
    saw_top_step: &mut bool,
) -> bool {
    match stmt {
        Stmt::Assign {
            target: AssignTarget::Var(name),
            op,
            value,
            span: _,
        } if name == var => {
            if is_monotone_update(var, *op, value, dir) {
                *saw_top_step = true;
                false
            } else {
                true
            }
        }
        Stmt::While {
            cond: _,
            body,
            span: _,
        }
        | Stmt::For {
            var: _,
            start: _,
            end: _,
            inclusive: _,
            body,
            span: _,
        } => block_assigns_var(body, var),
        Stmt::Expr { expr } => expr_assigns_var(expr, var),
        Stmt::Let {
            name: _,
            ty_hint: _,
            init: _,
            span: _,
        }
        | Stmt::Assign {
            target: _,
            op: _,
            value: _,
            span: _,
        }
        | Stmt::Return { value: _, span: _ }
        | Stmt::Break { span: _ } => false,
    }
}

fn block_assigns_var(block: &Block, var: &str) -> bool {
    for s in &block.stmts {
        match s {
            Stmt::Assign {
                target: AssignTarget::Var(n),
                op: _,
                value: _,
                span: _,
            } if n == var => return true,
            Stmt::While {
                cond: _,
                body,
                span: _,
            }
            | Stmt::For {
                var: _,
                start: _,
                end: _,
                inclusive: _,
                body,
                span: _,
            } => {
                if block_assigns_var(body, var) {
                    return true;
                }
            }
            Stmt::Expr { expr } if expr_assigns_var(expr, var) => {
                return true;
            }
            _ => {}
        }
    }
    block
        .tail
        .as_deref()
        .is_some_and(|e| expr_assigns_var(e, var))
}

fn expr_assigns_var(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::If {
            cond: _,
            then_block,
            else_block,
            span: _,
        } => {
            block_assigns_var(then_block, var)
                || else_block
                    .as_ref()
                    .is_some_and(|b| block_assigns_var(b, var))
        }
        Expr::Match {
            scrutinee: _,
            arms,
            span: _,
        } => arms.iter().any(|a| expr_assigns_var(&a.body, var)),
        Expr::Block(b) => block_assigns_var(b, var),
        _ => false,
    }
}

fn is_positive_const(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::IntLit {
            value,
            suffix: _,
            span: _
        } if *value >= 1
    )
}

fn is_monotone_update(var: &str, op: AssignOp, value: &Expr, dir: MonotoneDir) -> bool {
    match (dir, op) {
        (MonotoneDir::Up, AssignOp::AddAssign) => is_positive_const(value),
        (MonotoneDir::Down, AssignOp::SubAssign) => is_positive_const(value),
        (MonotoneDir::Up, AssignOp::Assign) => match value {
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
                span: _,
            } => matches!(lhs.as_ref(), Expr::Var(v, _) if v == var) && is_positive_const(rhs),
            Expr::MethodCall {
                receiver,
                method,
                args,
                span: _,
            } => {
                matches!(receiver.as_ref(), Expr::Var(v, _) if v == var)
                    && matches!(method.as_str(), "saturating_add" | "wrapping_add")
                    && args.len() == 1
                    && is_positive_const(&args[0])
            }
            _ => false,
        },
        (MonotoneDir::Down, AssignOp::Assign) => match value {
            Expr::Binary {
                op: BinOp::Sub,
                lhs,
                rhs,
                span: _,
            } => matches!(lhs.as_ref(), Expr::Var(v, _) if v == var) && is_positive_const(rhs),
            Expr::MethodCall {
                receiver,
                method,
                args,
                span: _,
            } => {
                matches!(receiver.as_ref(), Expr::Var(v, _) if v == var)
                    && matches!(method.as_str(), "saturating_sub" | "wrapping_sub")
                    && args.len() == 1
                    && is_positive_const(&args[0])
            }
            _ => false,
        },
        _ => false,
    }
}

struct WhileBoundPlan<'a> {
    var: String,
    bound_expr: &'a Expr,
    inclusive: bool,
    dir: MonotoneDir,
}

fn plan_bounded_while<'a>(cond: &'a Expr, body: &Block) -> Option<WhileBoundPlan<'a>> {
    let mut conjuncts = Vec::new();
    collect_and_conjuncts(cond, &mut conjuncts);
    for c in conjuncts {
        if let Expr::Binary {
            op,
            lhs,
            rhs,
            span: _,
        } = c
        {
            match (op, lhs.as_ref(), rhs.as_ref()) {
                (BinOp::Lt, Expr::Var(v, _), b) => {
                    if body_monotonically_advances(body, v, MonotoneDir::Up) {
                        return Some(WhileBoundPlan {
                            var: v.clone(),
                            bound_expr: b,
                            inclusive: false,
                            dir: MonotoneDir::Up,
                        });
                    }
                }
                (BinOp::Le, Expr::Var(v, _), b) => {
                    if body_monotonically_advances(body, v, MonotoneDir::Up) {
                        return Some(WhileBoundPlan {
                            var: v.clone(),
                            bound_expr: b,
                            inclusive: true,
                            dir: MonotoneDir::Up,
                        });
                    }
                }
                (BinOp::Gt, b, Expr::Var(v, _)) => {
                    if body_monotonically_advances(body, v, MonotoneDir::Up) {
                        return Some(WhileBoundPlan {
                            var: v.clone(),
                            bound_expr: b,
                            inclusive: false,
                            dir: MonotoneDir::Up,
                        });
                    }
                }
                (BinOp::Ge, b, Expr::Var(v, _)) => {
                    if body_monotonically_advances(body, v, MonotoneDir::Up) {
                        return Some(WhileBoundPlan {
                            var: v.clone(),
                            bound_expr: b,
                            inclusive: true,
                            dir: MonotoneDir::Up,
                        });
                    }
                }
                (BinOp::Gt, Expr::Var(v, _), b)
                    if body_monotonically_advances(body, v, MonotoneDir::Down) =>
                {
                    return Some(WhileBoundPlan {
                        var: v.clone(),
                        bound_expr: b,
                        inclusive: false,
                        dir: MonotoneDir::Down,
                    });
                }
                _ => {}
            }
        }
    }
    None
}

// ============================================================================
// StoreWorld `.nssa` Code Emitter & Lowering Context
// ============================================================================

#[derive(Clone, Debug)]
enum VarBinding {
    Scalar {
        slot: String,
        ty: RustType,
    },
    Buffer {
        ptr_slot: String,
        len_slot: Option<String>,
        const_len: Option<u64>,
        is_mut: bool,
    },
    TaggedOption {
        is_some_slot: String,
        val_slot: String,
        inner_ty: RustType,
    },
    TaggedResult {
        is_ok_slot: String,
        val_slot: String,
        err_code_slot: String,
        ok_ty: RustType,
        err_enum: String,
    },
    /// Already-encoded negative `-(disc + 1)` error code bound by `match ... { Err(e) => ... }`.
    ErrCode {
        slot: String,
        err_enum: String,
    },
}

#[derive(Clone, Debug)]
enum EvalVal {
    Scalar {
        slot: String,
        ty: RustType,
    },
    Unit,
    TaggedOption {
        is_some_slot: String,
        val_slot: String,
        inner_ty: RustType,
    },
    TaggedResult {
        is_ok_slot: String,
        val_slot: String,
        err_code_slot: String,
        ok_ty: RustType,
        err_enum: String,
    },
    Diverged,
}

#[derive(Clone, Debug)]
struct ReturnFrame {
    ret_ty: RustType,
    ret_done_slot: String,
    ret_val_slot: String,
    ret_tag_slot: Option<String>,
    ret_err_slot: Option<String>,
    loop_depth_at_entry: usize,
    is_top_level: bool,
}

struct LowerCtx<'a> {
    module: &'a ScannedModule,
    fn_map: BTreeMap<String, &'a ScannedFunction>,
    root_fn_name: String,
    lines: Vec<String>,
    indent: usize,
    tmp_counter: usize,
    scopes: Vec<BTreeMap<String, VarBinding>>,
    frames: Vec<ReturnFrame>,
    inlining_stack: Vec<String>,
    loop_depth: usize,
}

impl<'a> LowerCtx<'a> {
    fn new(module: &'a ScannedModule, root_fn_name: String) -> Self {
        let mut fn_map = BTreeMap::new();
        for f in &module.functions {
            fn_map.insert(f.name.clone(), f);
        }
        Self {
            module,
            fn_map,
            root_fn_name: root_fn_name.clone(),
            lines: Vec::new(),
            indent: 1,
            tmp_counter: 0,
            scopes: vec![BTreeMap::new()],
            frames: Vec::new(),
            inlining_stack: vec![root_fn_name],
            loop_depth: 0,
        }
    }

    fn err(&self, span: SourceSpan, msg: impl Into<String>) -> LowerError {
        LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            &self.root_fn_name,
            span.line,
            span.col,
            msg,
        )
    }

    fn fresh_slot(&mut self, prefix: &str) -> String {
        let id = self.tmp_counter;
        self.tmp_counter = self.tmp_counter.saturating_add(1);
        format!("%_{prefix}_{id}")
    }

    fn emit(&mut self, line: impl Into<String>) {
        let pad = "  ".repeat(self.indent);
        self.lines.push(format!("{pad}{}", line.into()));
    }

    fn emit_const(&mut self, slot: &str, val: u64) {
        self.emit(format!("{slot} = const {val}"));
    }

    fn emit_new_const(&mut self, prefix: &str, val: u64) -> String {
        let s = self.fresh_slot(prefix);
        self.emit_const(&s, val);
        s
    }

    fn lookup_var(&self, name: &str) -> Option<VarBinding> {
        for scope in self.scopes.iter().rev() {
            if let Some(b) = scope.get(name) {
                return Some(b.clone());
            }
        }
        None
    }

    fn bind_var(&mut self, name: String, binding: VarBinding) {
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, binding);
        }
    }

    fn current_frame(&self) -> Result<ReturnFrame, LowerError> {
        self.frames.last().cloned().ok_or_else(|| {
            LowerError::new(
                NostdErrorCode::UnsupportedConstruct,
                &self.root_fn_name,
                1,
                1,
                "internal error: empty return frame stack",
            )
        })
    }

    fn enum_variant_code(
        &self,
        enum_name: &str,
        variant: &str,
        span: SourceSpan,
    ) -> Result<u64, LowerError> {
        let en = self.module.enums.get(enum_name).ok_or_else(|| {
            self.err(span, format!("unknown enum `{enum_name}`"))
        })?;
        if !en.is_unit_only {
            return Err(self.err(
                span,
                format!("non-unit enum `{enum_name}` is unsupported"),
            ));
        }
        en.variants.get(variant).copied().ok_or_else(|| {
            self.err(span, format!("unknown variant `{enum_name}::{variant}`"))
        })
    }

    fn err_variant_neg_i64(
        &self,
        enum_name: &str,
        variant: &str,
        span: SourceSpan,
    ) -> Result<i64, LowerError> {
        let disc = self.enum_variant_code(enum_name, variant, span)?;
        let code = -((disc as i64).saturating_add(1));
        Ok(code)
    }

    fn emit_mask_for_type(&mut self, src_slot: &str, ty: &RustType) -> String {
        match ty {
            RustType::Bool => {
                let dst = self.fresh_slot("b");
                self.emit(format!("{dst} = i64.ne {src_slot}, 0"));
                dst
            }
            RustType::U8 => {
                let dst = self.fresh_slot("u8");
                self.emit(format!("{dst} = i64.and {src_slot}, 255"));
                dst
            }
            RustType::U16 => {
                let dst = self.fresh_slot("u16");
                self.emit(format!("{dst} = i64.and {src_slot}, 65535"));
                dst
            }
            RustType::U32 => {
                let dst = self.fresh_slot("u32");
                self.emit(format!("{dst} = i64.and {src_slot}, 4294967295"));
                dst
            }
            RustType::I32 => {
                // Sign-extend low 32 bits to 64 bits: ((x & 0xffffffff) ^ 0x80000000) - 0x80000000
                let low = self.fresh_slot("i32l");
                self.emit(format!("{low} = i64.and {src_slot}, 4294967295"));
                let sign = self.emit_new_const("i32s", 0x8000_0000);
                let xored = self.fresh_slot("i32x");
                self.emit(format!("{xored} = i64.xor {low}, {sign}"));
                let dst = self.fresh_slot("i32");
                self.emit(format!("{dst} = i64.sub {xored}, {sign}"));
                dst
            }
            RustType::U64
            | RustType::Usize
            | RustType::I64
            | RustType::Unit
            | RustType::UnitEnum(_)
            | RustType::SliceU8 { is_mut: _ }
            | RustType::ArrayU8 { len: _, is_mut: _ }
            | RustType::Option(_)
            | RustType::Result {
                ok: _,
                err_enum: _,
            } => src_slot.to_string(),
        }
    }

    fn emit_store_return_value(
        &mut self,
        val: EvalVal,
        frame: &ReturnFrame,
        span: SourceSpan,
    ) -> Result<(), LowerError> {
        match (&frame.ret_ty, val) {
            (_, EvalVal::Diverged) => return Ok(()),
            (RustType::Unit, EvalVal::Unit) => {
                self.emit(format!("{} = const 0", frame.ret_val_slot));
            }
            (target_ty, EvalVal::Scalar { slot, ty: _ }) if target_ty.is_scalar_value() => {
                let masked = self.emit_mask_for_type(&slot, target_ty);
                self.emit(format!("{} = copy {masked}", frame.ret_val_slot));
            }
            (
                RustType::Option(inner_ty),
                EvalVal::TaggedOption {
                    is_some_slot,
                    val_slot,
                    inner_ty: _,
                },
            ) => {
                let masked = self.emit_mask_for_type(&val_slot, inner_ty);
                if frame.is_top_level {
                    // Encode Some(v) -> v, None -> -1 (u64::MAX)
                    self.emit(format!("{} = const {}", frame.ret_val_slot, u64::MAX));
                    self.emit(format!("if {is_some_slot} {{"));
                    self.indent = self.indent.saturating_add(1);
                    self.emit(format!("{} = copy {masked}", frame.ret_val_slot));
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                } else if let Some(tag_slot) = &frame.ret_tag_slot {
                    self.emit(format!("{tag_slot} = copy {is_some_slot}"));
                    self.emit(format!("{} = copy {masked}", frame.ret_val_slot));
                }
            }
            (
                RustType::Result { ok, err_enum: _ },
                EvalVal::TaggedResult {
                    is_ok_slot,
                    val_slot,
                    err_code_slot,
                    ok_ty: _,
                    err_enum: _,
                },
            ) => {
                let masked = if **ok == RustType::Unit {
                    self.emit_new_const("ok_unit", 0)
                } else {
                    self.emit_mask_for_type(&val_slot, ok)
                };
                if frame.is_top_level {
                    // Encode Ok(v) -> v, Err(code) -> err_code_slot (negative i64 as u64)
                    self.emit(format!("{} = copy {err_code_slot}", frame.ret_val_slot));
                    self.emit(format!("if {is_ok_slot} {{"));
                    self.indent = self.indent.saturating_add(1);
                    self.emit(format!("{} = copy {masked}", frame.ret_val_slot));
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                } else if let (Some(tag_slot), Some(err_slot)) =
                    (&frame.ret_tag_slot, &frame.ret_err_slot)
                {
                    self.emit(format!("{tag_slot} = copy {is_ok_slot}"));
                    self.emit(format!("{} = copy {masked}", frame.ret_val_slot));
                    self.emit(format!("{err_slot} = copy {err_code_slot}"));
                }
            }
            _ => {
                return Err(self.err(
                    span,
                    format!(
                        "return expression type mismatch for expected return type `{}`",
                        frame.ret_ty.display_name()
                    ),
                ));
            }
        }
        Ok(())
    }

    fn lower_block(&mut self, block: &Block, need_value: bool) -> Result<EvalVal, LowerError> {
        self.scopes.push(BTreeMap::new());
        let res = self.lower_stmts_and_tail(&block.stmts, block.tail.as_deref(), need_value);
        let _ = self.scopes.pop();
        res
    }

    fn lower_stmts_and_tail(
        &mut self,
        stmts: &[Stmt],
        tail: Option<&Expr>,
        need_value: bool,
    ) -> Result<EvalVal, LowerError> {
        if stmts.is_empty() {
            return match tail {
                Some(t) => self.lower_expr(t),
                None => Ok(EvalVal::Unit),
            };
        }

        let first = &stmts[0];
        let rest = &stmts[1..];
        let has_more = !rest.is_empty() || tail.is_some();
        let may_ret = stmt_may_return(first);

        let first_diverged = self.lower_stmt(first)?;

        if !has_more {
            return Ok(if first_diverged {
                EvalVal::Diverged
            } else {
                EvalVal::Unit
            });
        }

        if first_diverged {
            return Ok(EvalVal::Diverged);
        }

        if may_ret {
            let frame = self.current_frame()?;
            let not_done = self.fresh_slot("cont");
            self.emit(format!("{not_done} = i64.eq {}, 0", frame.ret_done_slot));

            if !need_value {
                self.emit(format!("if {not_done} {{"));
                self.indent = self.indent.saturating_add(1);
                let _ = self.lower_stmts_and_tail(rest, tail, false)?;
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");
                return Ok(EvalVal::Unit);
            }

            // Tail expression produces a value; pre-allocate output slots before `if` so definite assignment holds.
            // Determine result shape by lowering into a sub-buffer, then pre-declaring slots.
            let saved_lines_len = self.lines.len();
            self.emit(format!("if {not_done} {{"));
            self.indent = self.indent.saturating_add(1);
            let inner_val = self.lower_stmts_and_tail(rest, tail, true)?;
            match &inner_val {
                EvalVal::Scalar { slot, ty } => {
                    let out_slot = self.fresh_slot("blk");
                    self.emit(format!("{out_slot} = copy {slot}"));
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    let pad = "  ".repeat(self.indent);
                    self.lines
                        .insert(saved_lines_len, format!("{pad}{out_slot} = const 0"));
                    return Ok(EvalVal::Scalar {
                        slot: out_slot,
                        ty: ty.clone(),
                    });
                }
                EvalVal::TaggedOption {
                    is_some_slot,
                    val_slot,
                    inner_ty,
                } => {
                    let out_tag = self.fresh_slot("blk_tag");
                    let out_val = self.fresh_slot("blk_val");
                    self.emit(format!("{out_tag} = copy {is_some_slot}"));
                    self.emit(format!("{out_val} = copy {val_slot}"));
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    let pad = "  ".repeat(self.indent);
                    self.lines
                        .insert(saved_lines_len, format!("{pad}{out_val} = const 0"));
                    self.lines
                        .insert(saved_lines_len, format!("{pad}{out_tag} = const 0"));
                    return Ok(EvalVal::TaggedOption {
                        is_some_slot: out_tag,
                        val_slot: out_val,
                        inner_ty: inner_ty.clone(),
                    });
                }
                EvalVal::TaggedResult {
                    is_ok_slot,
                    val_slot,
                    err_code_slot,
                    ok_ty,
                    err_enum,
                } => {
                    let out_tag = self.fresh_slot("blk_ok");
                    let out_val = self.fresh_slot("blk_val");
                    let out_err = self.fresh_slot("blk_err");
                    self.emit(format!("{out_tag} = copy {is_ok_slot}"));
                    self.emit(format!("{out_val} = copy {val_slot}"));
                    self.emit(format!("{out_err} = copy {err_code_slot}"));
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    let pad = "  ".repeat(self.indent);
                    self.lines
                        .insert(saved_lines_len, format!("{pad}{out_err} = const 0"));
                    self.lines
                        .insert(saved_lines_len, format!("{pad}{out_val} = const 0"));
                    self.lines
                        .insert(saved_lines_len, format!("{pad}{out_tag} = const 0"));
                    return Ok(EvalVal::TaggedResult {
                        is_ok_slot: out_tag,
                        val_slot: out_val,
                        err_code_slot: out_err,
                        ok_ty: ok_ty.clone(),
                        err_enum: err_enum.clone(),
                    });
                }
                EvalVal::Unit | EvalVal::Diverged => {
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    return Ok(inner_val);
                }
            }
        }

        self.lower_stmts_and_tail(rest, tail, need_value)
    }

    /// Lower a single statement. Returns `true` if this statement unconditionally diverged via `return`.
    fn lower_stmt(&mut self, stmt: &Stmt) -> Result<bool, LowerError> {
        match stmt {
            Stmt::Let {
                name,
                ty_hint,
                init,
                span,
            } => {
                let hinted_ty = match ty_hint {
                    Some(toks) => Some(parse_rust_type(toks, self.module, &self.root_fn_name, *span)?),
                    None => None,
                };
                let val = self.lower_expr(init)?;
                match val {
                    EvalVal::Scalar { slot, ty } => {
                        let final_ty = hinted_ty.unwrap_or(ty);
                        let masked = self.emit_mask_for_type(&slot, &final_ty);
                        let dst = self.fresh_slot(name);
                        self.emit(format!("{dst} = copy {masked}"));
                        self.bind_var(
                            name.clone(),
                            VarBinding::Scalar {
                                slot: dst,
                                ty: final_ty,
                            },
                        );
                        Ok(false)
                    }
                    EvalVal::TaggedOption {
                        is_some_slot,
                        val_slot,
                        inner_ty,
                    } => {
                        let dst_tag = self.fresh_slot(&format!("{name}_tag"));
                        let dst_val = self.fresh_slot(&format!("{name}_val"));
                        self.emit(format!("{dst_tag} = copy {is_some_slot}"));
                        self.emit(format!("{dst_val} = copy {val_slot}"));
                        self.bind_var(
                            name.clone(),
                            VarBinding::TaggedOption {
                                is_some_slot: dst_tag,
                                val_slot: dst_val,
                                inner_ty,
                            },
                        );
                        Ok(false)
                    }
                    EvalVal::TaggedResult {
                        is_ok_slot,
                        val_slot,
                        err_code_slot,
                        ok_ty,
                        err_enum,
                    } => {
                        let dst_ok = self.fresh_slot(&format!("{name}_ok"));
                        let dst_val = self.fresh_slot(&format!("{name}_val"));
                        let dst_err = self.fresh_slot(&format!("{name}_err"));
                        self.emit(format!("{dst_ok} = copy {is_ok_slot}"));
                        self.emit(format!("{dst_val} = copy {val_slot}"));
                        self.emit(format!("{dst_err} = copy {err_code_slot}"));
                        self.bind_var(
                            name.clone(),
                            VarBinding::TaggedResult {
                                is_ok_slot: dst_ok,
                                val_slot: dst_val,
                                err_code_slot: dst_err,
                                ok_ty,
                                err_enum,
                            },
                        );
                        Ok(false)
                    }
                    EvalVal::Diverged => Ok(true),
                    EvalVal::Unit => Err(self.err(*span, "cannot bind unit value to local variable")),
                }
            }
            Stmt::Assign {
                target,
                op,
                value,
                span,
            } => {
                let rhs = self.lower_scalar_expr(value)?;
                match target {
                    AssignTarget::Var(name) => {
                        let Some(VarBinding::Scalar { slot, ty }) = self.lookup_var(name) else {
                            return Err(self.err(
                                *span,
                                format!("cannot assign to unknown or non-scalar variable `{name}`"),
                            ));
                        };
                        let next_slot = match op {
                            AssignOp::Assign => rhs.0,
                            AssignOp::AddAssign => {
                                self.emit_binop(BinOp::Add, &slot, &rhs.0, &ty, *span)?
                            }
                            AssignOp::SubAssign => {
                                self.emit_binop(BinOp::Sub, &slot, &rhs.0, &ty, *span)?
                            }
                            AssignOp::MulAssign => {
                                self.emit_binop(BinOp::Mul, &slot, &rhs.0, &ty, *span)?
                            }
                            AssignOp::DivAssign => {
                                self.emit_binop(BinOp::Div, &slot, &rhs.0, &ty, *span)?
                            }
                            AssignOp::RemAssign => {
                                self.emit_binop(BinOp::Rem, &slot, &rhs.0, &ty, *span)?
                            }
                            AssignOp::BitAndAssign => {
                                self.emit_binop(BinOp::BitAnd, &slot, &rhs.0, &ty, *span)?
                            }
                            AssignOp::BitOrAssign => {
                                self.emit_binop(BinOp::BitOr, &slot, &rhs.0, &ty, *span)?
                            }
                            AssignOp::BitXorAssign => {
                                self.emit_binop(BinOp::BitXor, &slot, &rhs.0, &ty, *span)?
                            }
                            AssignOp::ShlAssign => {
                                self.emit_binop(BinOp::Shl, &slot, &rhs.0, &ty, *span)?
                            }
                            AssignOp::ShrAssign => {
                                self.emit_binop(BinOp::Shr, &slot, &rhs.0, &ty, *span)?
                            }
                        };
                        let masked = self.emit_mask_for_type(&next_slot, &ty);
                        self.emit(format!("{slot} = copy {masked}"));
                        Ok(false)
                    }
                    AssignTarget::Index { base, idx } => {
                        if *op != AssignOp::Assign {
                            return Err(self.err(
                                *span,
                                "compound assignment on buffer element is unsupported",
                            ));
                        }
                        let Some(VarBinding::Buffer {
                            ptr_slot,
                            len_slot,
                            const_len,
                            is_mut,
                        }) = self.lookup_var(base)
                        else {
                            return Err(self.err(
                                *span,
                                format!("`{base}` is not a byte slice/array buffer"),
                            ));
                        };
                        if !is_mut {
                            return Err(self.err(
                                *span,
                                format!("cannot write to immutable buffer `{base}`"),
                            ));
                        }
                        let (idx_slot, _) = self.lower_scalar_expr(idx)?;
                        let byte_val = self.emit_mask_for_type(&rhs.0, &RustType::U8);
                        let in_bounds = self.fresh_slot("inb");
                        if let Some(ls) = len_slot {
                            self.emit(format!("{in_bounds} = i64.ult {idx_slot}, {ls}"));
                        } else if let Some(cl) = const_len {
                            self.emit(format!("{in_bounds} = i64.ult {idx_slot}, {cl}"));
                        } else {
                            return Err(self.err(*span, "buffer missing length bound"));
                        }
                        self.emit(format!("if {in_bounds} {{"));
                        self.indent = self.indent.saturating_add(1);
                        self.emit(format!("buf.store.u8 {ptr_slot}, {idx_slot}, {byte_val}"));
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                        Ok(false)
                    }
                }
            }
            Stmt::Return { value, span } => {
                self.lower_return(value.as_ref(), *span)?;
                Ok(true)
            }
            Stmt::Break { span } => {
                if self.loop_depth == 0 {
                    return Err(self.err(*span, "`break` outside loop"));
                }
                self.emit("break_if 1");
                Ok(false)
            }
            Stmt::For {
                var,
                start,
                end,
                inclusive,
                body,
                span,
            } => {
                let (start_slot, start_ty) = self.lower_scalar_expr(start)?;
                let (end_slot, _) = self.lower_scalar_expr(end)?;
                let trip = self.fresh_slot("trip");
                self.emit_const(&trip, 0);
                let has_trips = self.fresh_slot("has_trips");
                if *inclusive {
                    self.emit(format!("{has_trips} = i64.ule {start_slot}, {end_slot}"));
                } else {
                    self.emit(format!("{has_trips} = i64.ult {start_slot}, {end_slot}"));
                }
                self.emit(format!("if {has_trips} {{"));
                self.indent = self.indent.saturating_add(1);
                let diff = self.fresh_slot("diff");
                self.emit(format!("{diff} = i64.sub {end_slot}, {start_slot}"));
                if *inclusive {
                    let plus1 = self.fresh_slot("diff1");
                    self.emit(format!("{plus1} = i64.add {diff}, 1"));
                    self.emit(format!("{trip} = copy {plus1}"));
                } else {
                    self.emit(format!("{trip} = copy {diff}"));
                }
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");

                let raw_iter = self.fresh_slot("iter");
                let user_var = self.fresh_slot(var);
                self.emit_const(&user_var, 0);
                self.emit(format!("for {raw_iter} in 0..{trip} {{"));
                self.indent = self.indent.saturating_add(1);
                self.emit(format!("{user_var} = i64.add {start_slot}, {raw_iter}"));
                self.scopes.push(BTreeMap::new());
                self.bind_var(
                    var.clone(),
                    VarBinding::Scalar {
                        slot: user_var,
                        ty: start_ty,
                    },
                );
                self.loop_depth = self.loop_depth.saturating_add(1);
                let _ = self.lower_stmts_and_tail(&body.stmts, body.tail.as_deref(), false)?;
                self.loop_depth = self.loop_depth.saturating_sub(1);
                let _ = self.scopes.pop();
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");

                let frame = self.current_frame()?;
                if block_may_return(body) && self.loop_depth > frame.loop_depth_at_entry {
                    self.emit(format!("break_if {}", frame.ret_done_slot));
                }
                let _ = span;
                Ok(false)
            }
            Stmt::While { cond, body, span } => {
                let Some(plan) = plan_bounded_while(cond, body) else {
                    return Err(self.err(
                        *span,
                        "unbounded `while` loop cannot be lowered to bounded StoreWorld `for` loop",
                    ));
                };
                let Some(VarBinding::Scalar {
                    slot: var_slot,
                    ty: _,
                }) = self.lookup_var(&plan.var)
                else {
                    return Err(self.err(
                        *span,
                        format!("`while` counter `{}` not found in scope", plan.var),
                    ));
                };
                let (bound_slot, _) = self.lower_scalar_expr(plan.bound_expr)?;

                // Compute conservative exact trip count before entering loop
                let trip = self.fresh_slot("wtrip");
                self.emit_const(&trip, 0);
                let ok_cmp = self.fresh_slot("wok");
                match plan.dir {
                    MonotoneDir::Up => {
                        if plan.inclusive {
                            self.emit(format!("{ok_cmp} = i64.ule {var_slot}, {bound_slot}"));
                        } else {
                            self.emit(format!("{ok_cmp} = i64.ult {var_slot}, {bound_slot}"));
                        }
                        self.emit(format!("if {ok_cmp} {{"));
                        self.indent = self.indent.saturating_add(1);
                        let diff = self.fresh_slot("wdiff");
                        self.emit(format!("{diff} = i64.sub {bound_slot}, {var_slot}"));
                        if plan.inclusive {
                            let one = self.fresh_slot("wdiff1");
                            self.emit(format!("{one} = i64.add {diff}, 1"));
                            self.emit(format!("{trip} = copy {one}"));
                        } else {
                            self.emit(format!("{trip} = copy {diff}"));
                        }
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                    MonotoneDir::Down => {
                        self.emit(format!("{ok_cmp} = i64.ugt {var_slot}, {bound_slot}"));
                        self.emit(format!("if {ok_cmp} {{"));
                        self.indent = self.indent.saturating_add(1);
                        self.emit(format!("{trip} = i64.sub {var_slot}, {bound_slot}"));
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                }

                let witer = self.fresh_slot("witer");
                self.emit(format!("for {witer} in 0..{trip} {{"));
                self.indent = self.indent.saturating_add(1);
                let (c_slot, _) = self.lower_scalar_expr(cond)?;
                let stop = self.fresh_slot("wstop");
                self.emit(format!("{stop} = i64.eq {c_slot}, 0"));
                self.emit(format!("break_if {stop}"));
                self.loop_depth = self.loop_depth.saturating_add(1);
                let _ = self.lower_block(body, false)?;
                self.loop_depth = self.loop_depth.saturating_sub(1);
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");

                let frame = self.current_frame()?;
                if block_may_return(body) && self.loop_depth > frame.loop_depth_at_entry {
                    self.emit(format!("break_if {}", frame.ret_done_slot));
                }
                Ok(false)
            }
            Stmt::Expr { expr } => {
                let v = self.lower_expr(expr)?;
                Ok(matches!(v, EvalVal::Diverged))
            }
        }
    }

    fn lower_return(&mut self, value: Option<&Expr>, span: SourceSpan) -> Result<(), LowerError> {
        let frame = self.current_frame()?;
        let ev = match value {
            Some(e) => self.lower_expr(e)?,
            None => EvalVal::Unit,
        };
        if matches!(ev, EvalVal::Diverged) {
            return Ok(());
        }
        self.emit_store_return_value(ev, &frame, span)?;
        self.emit(format!("{} = const 1", frame.ret_done_slot));
        if self.loop_depth > frame.loop_depth_at_entry {
            self.emit("break_if 1");
        }
        Ok(())
    }

    fn lower_scalar_expr(&mut self, expr: &Expr) -> Result<(String, RustType), LowerError> {
        let span = expr.span();
        match self.lower_expr(expr)? {
            EvalVal::Scalar { slot, ty } => Ok((slot, ty)),
            _ => Err(self.err(span, "expected scalar expression")),
        }
    }

    fn lower_expr(&mut self, expr: &Expr) -> Result<EvalVal, LowerError> {
        match expr {
            Expr::IntLit {
                value,
                suffix,
                span,
            } => {
                let ty = match suffix {
                    IntSuffix::U8 => RustType::U8,
                    IntSuffix::U16 => RustType::U16,
                    IntSuffix::U32 => RustType::U32,
                    IntSuffix::U64 | IntSuffix::None => RustType::U64,
                    IntSuffix::Usize => RustType::Usize,
                    IntSuffix::I32 => RustType::I32,
                    IntSuffix::I64 => RustType::I64,
                    IntSuffix::U128
                    | IntSuffix::I8
                    | IntSuffix::I16
                    | IntSuffix::I128
                    | IntSuffix::Isize => {
                        return Err(self.err(
                            *span,
                            "unsupported integer width (`i8`/`i16`/`u128`/`i128`/`isize`)",
                        ));
                    }
                };
                let val_u64 = u64::try_from(*value)
                    .map_err(|_| self.err(*span, "integer literal exceeds u64 range"))?;
                let slot = self.emit_new_const("imm", val_u64);
                Ok(EvalVal::Scalar { slot, ty })
            }
            Expr::BoolLit(b, _span) => {
                let slot = self.emit_new_const("bool", u64::from(*b));
                Ok(EvalVal::Scalar {
                    slot,
                    ty: RustType::Bool,
                })
            }
            Expr::Unit(_span) => Ok(EvalVal::Unit),
            Expr::Var(name, span) => {
                if name == "None" {
                    let frame = self.current_frame()?;
                    let inner_ty = match &frame.ret_ty {
                        RustType::Option(inner) => (**inner).clone(),
                        _ => RustType::U64,
                    };
                    let is_some_slot = self.emit_new_const("none_tag", 0);
                    let val_slot = self.emit_new_const("none_val", 0);
                    return Ok(EvalVal::TaggedOption {
                        is_some_slot,
                        val_slot,
                        inner_ty,
                    });
                }
                if let Some(binding) = self.lookup_var(name) {
                    return match binding {
                        VarBinding::Scalar { slot, ty } => Ok(EvalVal::Scalar { slot, ty }),
                        VarBinding::TaggedOption {
                            is_some_slot,
                            val_slot,
                            inner_ty,
                        } => Ok(EvalVal::TaggedOption {
                            is_some_slot,
                            val_slot,
                            inner_ty,
                        }),
                        VarBinding::TaggedResult {
                            is_ok_slot,
                            val_slot,
                            err_code_slot,
                            ok_ty,
                            err_enum,
                        } => Ok(EvalVal::TaggedResult {
                            is_ok_slot,
                            val_slot,
                            err_code_slot,
                            ok_ty,
                            err_enum,
                        }),
                        VarBinding::Buffer {
                            ptr_slot: _,
                            len_slot: _,
                            const_len: _,
                            is_mut: _,
                        }
                        | VarBinding::ErrCode {
                            slot: _,
                            err_enum: _,
                        } => Err(self.err(
                            *span,
                            format!("`{name}` cannot be used directly as a scalar value"),
                        )),
                    };
                }
                if let Some(c) = self.module.consts.get(name) {
                    let (val_u64, ty) = const_to_u64_and_type(c, &self.root_fn_name, *span)?;
                    let slot = self.emit_new_const("const", val_u64);
                    return Ok(EvalVal::Scalar { slot, ty });
                }
                Err(self.err(*span, format!("unresolved identifier `{name}`")))
            }
            Expr::Path { segs, span } => {
                if segs.len() == 2 {
                    let a = &segs[0];
                    let b = &segs[1];
                    if let Some(val_i128) = resolve_primitive_assoc_const(a, b) {
                        let ty = match a.as_str() {
                            "u8" => RustType::U8,
                            "u16" => RustType::U16,
                            "u32" => RustType::U32,
                            "u64" => RustType::U64,
                            "usize" => RustType::Usize,
                            "i32" => RustType::I32,
                            "i64" => RustType::I64,
                            _ => {
                                return Err(self.err(
                                    *span,
                                    format!("unsupported associated constant `{a}::{b}`"),
                                ));
                            }
                        };
                        let val_u64 = if val_i128 < 0 {
                            (val_i128 as i64) as u64
                        } else {
                            u64::try_from(val_i128)
                                .map_err(|_| self.err(*span, "constant overflows u64"))?
                        };
                        let slot = self.emit_new_const("aconst", val_u64);
                        return Ok(EvalVal::Scalar { slot, ty });
                    }
                    if let Some(en) = self.module.enums.get(a) {
                        if en.is_unit_only {
                            if let Some(&disc) = en.variants.get(b) {
                                let slot = self.emit_new_const("enum", disc);
                                return Ok(EvalVal::Scalar {
                                    slot,
                                    ty: RustType::UnitEnum(a.clone()),
                                });
                            }
                        }
                    }
                }
                Err(self.err(*span, format!("unsupported path `{}`", segs.join("::"))))
            }
            Expr::Unary { op, expr, span } => {
                // Handle `-<int_lit>` directly for negative i64/i32 literals (including i64::MIN!)
                if *op == UnaryOp::Neg {
                    if let Expr::IntLit {
                        value,
                        suffix,
                        span: _,
                    } = expr.as_ref()
                    {
                        let neg_i128 = i128::try_from(*value)
                            .ok()
                            .and_then(|v| v.checked_neg())
                            .ok_or_else(|| self.err(*span, "negated integer overflow"))?;
                        let ty = match suffix {
                            IntSuffix::I32 => RustType::I32,
                            IntSuffix::I64 | IntSuffix::None => RustType::I64,
                            _ => {
                                return Err(self.err(
                                    *span,
                                    "cannot negate unsigned integer literal",
                                ));
                            }
                        };
                        let bits = (neg_i128 as i64) as u64;
                        let slot = self.emit_new_const("negimm", bits);
                        return Ok(EvalVal::Scalar { slot, ty });
                    }
                }
                let (s, ty) = self.lower_scalar_expr(expr)?;
                match op {
                    UnaryOp::Not => {
                        if ty == RustType::Bool {
                            let dst = self.fresh_slot("lnot");
                            self.emit(format!("{dst} = i64.eq {s}, 0"));
                            Ok(EvalVal::Scalar {
                                slot: dst,
                                ty: RustType::Bool,
                            })
                        } else {
                            let mask = ty.unsigned_max().unwrap_or(u64::MAX);
                            let mslot = self.emit_new_const("bnotm", mask);
                            let dst = self.fresh_slot("bnot");
                            self.emit(format!("{dst} = i64.xor {s}, {mslot}"));
                            let masked = self.emit_mask_for_type(&dst, &ty);
                            Ok(EvalVal::Scalar { slot: masked, ty })
                        }
                    }
                    UnaryOp::Neg => {
                        let dst = self.fresh_slot("neg");
                        self.emit(format!("{dst} = i64.sub 0, {s}"));
                        let masked = self.emit_mask_for_type(&dst, &ty);
                        Ok(EvalVal::Scalar { slot: masked, ty })
                    }
                }
            }
            Expr::Binary { op, lhs, rhs, span } => self.lower_binary(*op, lhs, rhs, *span),
            Expr::Cast {
                expr,
                ty_name,
                span,
            } => {
                let (src, _) = self.lower_scalar_expr(expr)?;
                let target = match ty_name.as_str() {
                    "bool" => RustType::Bool,
                    "u8" => RustType::U8,
                    "u16" => RustType::U16,
                    "u32" => RustType::U32,
                    "u64" => RustType::U64,
                    "usize" => RustType::Usize,
                    "i32" => RustType::I32,
                    "i64" => RustType::I64,
                    "f32" | "f64" => {
                        return Err(LowerError::new(
                            NostdErrorCode::FloatForbidden,
                            &self.root_fn_name,
                            span.line,
                            span.col,
                            format!("cast to floating-point `{ty_name}` is forbidden"),
                        ));
                    }
                    other => {
                        return Err(self.err(*span, format!("unsupported cast `as {other}`")));
                    }
                };
                let dst = self.emit_mask_for_type(&src, &target);
                Ok(EvalVal::Scalar {
                    slot: dst,
                    ty: target,
                })
            }
            Expr::Index { base, index, span } => {
                let Expr::Var(buf_name, _) = base.as_ref() else {
                    return Err(self.err(*span, "indexing requires a named buffer parameter"));
                };
                let Some(VarBinding::Buffer {
                    ptr_slot,
                    len_slot,
                    const_len,
                    is_mut: _,
                }) = self.lookup_var(buf_name)
                else {
                    return Err(self.err(*span, format!("`{buf_name}` is not an indexable buffer")));
                };
                let (idx_slot, _) = self.lower_scalar_expr(index)?;
                let out = self.fresh_slot("ld");
                self.emit_const(&out, 0);
                let inb = self.fresh_slot("inb");
                if let Some(ls) = len_slot {
                    self.emit(format!("{inb} = i64.ult {idx_slot}, {ls}"));
                } else if let Some(cl) = const_len {
                    self.emit(format!("{inb} = i64.ult {idx_slot}, {cl}"));
                } else {
                    return Err(self.err(*span, "buffer missing length"));
                }
                self.emit(format!("if {inb} {{"));
                self.indent = self.indent.saturating_add(1);
                self.emit(format!("{out} = buf.load.u8 {ptr_slot}, {idx_slot}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");
                Ok(EvalVal::Scalar {
                    slot: out,
                    ty: RustType::U8,
                })
            }
            Expr::Call { path, args, span } => self.lower_call(path, args, *span),
            Expr::MethodCall {
                receiver,
                method,
                args,
                span,
            } => self.lower_method_call(receiver, method, args, *span),
            Expr::If {
                cond,
                then_block,
                else_block,
                span,
            } => self.lower_if_expr(cond, then_block, else_block.as_ref(), *span),
            Expr::Match {
                scrutinee,
                arms,
                span,
            } => self.lower_match_expr(scrutinee, arms, *span),
            Expr::Block(b) => self.lower_block(b, true),
            Expr::Return { value, span } => {
                self.lower_return(value.as_deref(), *span)?;
                Ok(EvalVal::Diverged)
            }
            Expr::ArrayLit { elems: _, span } => {
                Err(self.err(*span, "standalone array literal is only supported in `from_le_bytes`/`from_be_bytes`"))
            }
        }
    }

    fn lower_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        span: SourceSpan,
    ) -> Result<EvalVal, LowerError> {
        // Short-circuiting `&&` and `||`
        if op == BinOp::LogAnd {
            let out = self.fresh_slot("and");
            self.emit_const(&out, 0);
            let (ls, _) = self.lower_scalar_expr(lhs)?;
            self.emit(format!("if {ls} {{"));
            self.indent = self.indent.saturating_add(1);
            let (rs, _) = self.lower_scalar_expr(rhs)?;
            self.emit(format!("{out} = i64.ne {rs}, 0"));
            self.indent = self.indent.saturating_sub(1);
            self.emit("}");
            return Ok(EvalVal::Scalar {
                slot: out,
                ty: RustType::Bool,
            });
        }
        if op == BinOp::LogOr {
            let out = self.fresh_slot("or");
            self.emit_const(&out, 1);
            let (ls, _) = self.lower_scalar_expr(lhs)?;
            let not_l = self.fresh_slot("notl");
            self.emit(format!("{not_l} = i64.eq {ls}, 0"));
            self.emit(format!("if {not_l} {{"));
            self.indent = self.indent.saturating_add(1);
            let (rs, _) = self.lower_scalar_expr(rhs)?;
            self.emit(format!("{out} = i64.ne {rs}, 0"));
            self.indent = self.indent.saturating_sub(1);
            self.emit("}");
            return Ok(EvalVal::Scalar {
                slot: out,
                ty: RustType::Bool,
            });
        }

        let (ls, lty) = self.lower_scalar_expr(lhs)?;
        let (rs, rty) = self.lower_scalar_expr(rhs)?;
        // Choose common operand type (preserve signedness if either side is explicitly signed)
        let op_ty = if lty.is_signed() {
            lty.clone()
        } else if rty.is_signed() {
            rty.clone()
        } else {
            lty.clone()
        };

        // Optimize constant power-of-2 unsigned div/rem
        if matches!(op, BinOp::Div | BinOp::Rem) && !op_ty.is_signed() {
            if let Expr::IntLit {
                value,
                suffix: _,
                span: _,
            } = rhs
            {
                if let Ok(v) = u64::try_from(*value) {
                    if v > 0 && v.is_power_of_two() {
                        let dst = self.fresh_slot("p2");
                        if op == BinOp::Div {
                            self.emit(format!("{dst} = i64.shr {ls}, {}", v.trailing_zeros()));
                        } else {
                            self.emit(format!("{dst} = i64.and {ls}, {}", v.saturating_sub(1)));
                        }
                        let masked = self.emit_mask_for_type(&dst, &op_ty);
                        return Ok(EvalVal::Scalar {
                            slot: masked,
                            ty: op_ty,
                        });
                    }
                }
            }
        }

        let dst = self.emit_binop(op, &ls, &rs, &op_ty, span)?;
        let out_ty = match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => RustType::Bool,
            _ => op_ty,
        };
        let masked = self.emit_mask_for_type(&dst, &out_ty);
        Ok(EvalVal::Scalar {
            slot: masked,
            ty: out_ty,
        })
    }

    fn emit_binop(
        &mut self,
        op: BinOp,
        ls: &str,
        rs: &str,
        ty: &RustType,
        _span: SourceSpan,
    ) -> Result<String, LowerError> {
        let signed = ty.is_signed();
        match op {
            BinOp::Div | BinOp::Rem => {
                let want_rem = op == BinOp::Rem;
                if !signed {
                    Ok(self.emit_unsigned_div_rem(ls, rs, want_rem))
                } else {
                    Ok(self.emit_signed_div_rem(ls, rs, want_rem))
                }
            }
            BinOp::Shr if signed => {
                let raw = self.fresh_slot("ashr");
                self.emit(format!("{raw} = i64.shr {ls}, {rs}"));
                let is_neg = self.fresh_slot("ashr_neg");
                self.emit(format!("{is_neg} = i64.slt {ls}, 0"));
                let sh = self.fresh_slot("ashr_sh");
                self.emit(format!("{sh} = i64.and {rs}, 63"));
                let sh_nz = self.fresh_slot("ashr_nz");
                self.emit(format!("{sh_nz} = i64.ne {sh}, 0"));
                let need_fill = self.fresh_slot("ashr_nf");
                self.emit(format!("{need_fill} = i64.and {is_neg}, {sh_nz}"));
                self.emit(format!("if {need_fill} {{"));
                self.indent = self.indent.saturating_add(1);
                let inv = self.fresh_slot("ashr_inv");
                self.emit(format!("{inv} = i64.sub 64, {sh}"));
                let all1 = self.emit_new_const("ashr_ones", u64::MAX);
                let fill = self.fresh_slot("ashr_fill");
                self.emit(format!("{fill} = i64.shl {all1}, {inv}"));
                self.emit(format!("{raw} = i64.or {raw}, {fill}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");
                Ok(raw)
            }
            _ => {
                let dst = self.fresh_slot("bin");
                let op_str = match op {
                    BinOp::Add => "i64.add",
                    BinOp::Sub => "i64.sub",
                    BinOp::Mul => "i64.mul",
                    BinOp::BitAnd => "i64.and",
                    BinOp::BitOr => "i64.or",
                    BinOp::BitXor => "i64.xor",
                    BinOp::Shl => "i64.shl",
                    BinOp::Shr => "i64.shr",
                    BinOp::Eq => "i64.eq",
                    BinOp::Ne => "i64.ne",
                    BinOp::Lt => {
                        if signed {
                            "i64.slt"
                        } else {
                            "i64.ult"
                        }
                    }
                    BinOp::Le => {
                        if signed {
                            "i64.sle"
                        } else {
                            "i64.ule"
                        }
                    }
                    BinOp::Gt => {
                        if signed {
                            "i64.sgt"
                        } else {
                            "i64.ugt"
                        }
                    }
                    BinOp::Ge => {
                        if signed {
                            "i64.sge"
                        } else {
                            "i64.uge"
                        }
                    }
                    BinOp::Div | BinOp::Rem | BinOp::LogAnd | BinOp::LogOr => "i64.add",
                };
                self.emit(format!("{dst} = {op_str} {ls}, {rs}"));
                Ok(dst)
            }
        }
    }

    /// Exact 64-bit unsigned restoring division/remainder in StoreWorld `.nssa` (handles all `rhs > 0`
    /// including `rhs >= 2^63` without overflow).
    fn emit_unsigned_div_rem(&mut self, lhs: &str, rhs: &str, want_rem: bool) -> String {
        let q = self.fresh_slot("udiv_q");
        let r = self.fresh_slot("udiv_r");
        self.emit_const(&q, 0);
        self.emit_const(&r, 0);
        let nz = self.fresh_slot("udiv_nz");
        self.emit(format!("{nz} = i64.ne {rhs}, 0"));
        self.emit(format!("if {nz} {{"));
        self.indent = self.indent.saturating_add(1);
        let hi_bit = self.fresh_slot("udiv_hi");
        self.emit(format!("{hi_bit} = i64.shr {rhs}, 63"));
        self.emit(format!("if {hi_bit} {{"));
        self.indent = self.indent.saturating_add(1);
        let ge = self.fresh_slot("udiv_ge1");
        self.emit(format!("{ge} = i64.uge {lhs}, {rhs}"));
        self.emit(format!("if {ge} {{"));
        self.indent = self.indent.saturating_add(1);
        self.emit_const(&q, 1);
        self.emit(format!("{r} = i64.sub {lhs}, {rhs}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("} else {");
        self.indent = self.indent.saturating_add(1);
        self.emit_const(&q, 0);
        self.emit(format!("{r} = copy {lhs}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        self.indent = self.indent.saturating_sub(1);
        self.emit("} else {");
        self.indent = self.indent.saturating_add(1);
        let step = self.fresh_slot("dstep");
        self.emit(format!("for {step} in 0..64 {{"));
        self.indent = self.indent.saturating_add(1);
        let sh = self.fresh_slot("dsh");
        self.emit(format!("{sh} = i64.sub 63, {step}"));
        let bit = self.fresh_slot("dbit");
        self.emit(format!("{bit} = i64.shr {lhs}, {sh}"));
        let bit1 = self.fresh_slot("dbit1");
        self.emit(format!("{bit1} = i64.and {bit}, 1"));
        let r2 = self.fresh_slot("dr2");
        self.emit(format!("{r2} = i64.shl {r}, 1"));
        self.emit(format!("{r} = i64.or {r2}, {bit1}"));
        let ge2 = self.fresh_slot("dge");
        self.emit(format!("{ge2} = i64.uge {r}, {rhs}"));
        self.emit(format!("if {ge2} {{"));
        self.indent = self.indent.saturating_add(1);
        self.emit(format!("{r} = i64.sub {r}, {rhs}"));
        let qbit = self.fresh_slot("dqbit");
        self.emit(format!("{qbit} = i64.shl 1, {sh}"));
        self.emit(format!("{q} = i64.or {q}, {qbit}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        if want_rem {
            r
        } else {
            q
        }
    }

    fn emit_signed_div_rem(&mut self, lhs: &str, rhs: &str, want_rem: bool) -> String {
        let neg_l = self.fresh_slot("sdiv_nl");
        let neg_r = self.fresh_slot("sdiv_nr");
        self.emit(format!("{neg_l} = i64.slt {lhs}, 0"));
        self.emit(format!("{neg_r} = i64.slt {rhs}, 0"));
        let abs_l = self.fresh_slot("sdiv_al");
        let abs_r = self.fresh_slot("sdiv_ar");
        self.emit(format!("{abs_l} = copy {lhs}"));
        self.emit(format!("if {neg_l} {{"));
        self.indent = self.indent.saturating_add(1);
        self.emit(format!("{abs_l} = i64.sub 0, {lhs}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        self.emit(format!("{abs_r} = copy {rhs}"));
        self.emit(format!("if {neg_r} {{"));
        self.indent = self.indent.saturating_add(1);
        self.emit(format!("{abs_r} = i64.sub 0, {rhs}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        let raw = self.emit_unsigned_div_rem(&abs_l, &abs_r, want_rem);
        let res = self.fresh_slot("sdiv_res");
        self.emit(format!("{res} = copy {raw}"));
        let flip = if want_rem {
            neg_l
        } else {
            let f = self.fresh_slot("sdiv_flip");
            self.emit(format!("{f} = i64.xor {neg_l}, {neg_r}"));
            f
        };
        self.emit(format!("if {flip} {{"));
        self.indent = self.indent.saturating_add(1);
        self.emit(format!("{res} = i64.sub 0, {raw}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        res
    }

    fn lower_call(
        &mut self,
        path: &[String],
        args: &[Expr],
        span: SourceSpan,
    ) -> Result<EvalVal, LowerError> {
        // `Some(v)`
        if path.len() == 1 && path[0] == "Some" {
            if args.len() != 1 {
                return Err(self.err(span, "`Some` expects 1 argument"));
            }
            let (vslot, vty) = self.lower_scalar_expr(&args[0])?;
            let is_some_slot = self.emit_new_const("some_tag", 1);
            return Ok(EvalVal::TaggedOption {
                is_some_slot,
                val_slot: vslot,
                inner_ty: vty,
            });
        }
        // `Ok(v)` or `Ok(())`
        if path.len() == 1 && path[0] == "Ok" {
            if args.len() != 1 {
                return Err(self.err(span, "`Ok` expects 1 argument"));
            }
            let frame = self.current_frame()?;
            let err_enum = match &frame.ret_ty {
                RustType::Result { ok: _, err_enum } => err_enum.clone(),
                _ => String::new(),
            };
            let ev = self.lower_expr(&args[0])?;
            let (vslot, ok_ty) = match ev {
                EvalVal::Unit => (self.emit_new_const("ok_u", 0), RustType::Unit),
                EvalVal::Scalar { slot, ty } => (slot, ty),
                EvalVal::Diverged => return Ok(EvalVal::Diverged),
                _ => return Err(self.err(span, "unsupported `Ok(...)` payload")),
            };
            let is_ok_slot = self.emit_new_const("ok_tag", 1);
            let err_code_slot = self.emit_new_const("ok_err", 0);
            return Ok(EvalVal::TaggedResult {
                is_ok_slot,
                val_slot: vslot,
                err_code_slot,
                ok_ty,
                err_enum,
            });
        }
        // `Err(E::Variant)` or `Err(e_var)`
        if path.len() == 1 && path[0] == "Err" {
            if args.len() != 1 {
                return Err(self.err(span, "`Err` expects 1 argument"));
            }
            let frame = self.current_frame()?;
            let (ok_ty, expected_err_enum) = match &frame.ret_ty {
                RustType::Result { ok, err_enum } => ((**ok).clone(), err_enum.clone()),
                _ => (RustType::U64, String::new()),
            };
            let (err_code_slot, err_enum) = match &args[0] {
                Expr::Path { segs, span: pspan } if segs.len() == 2 => {
                    let neg_code = self.err_variant_neg_i64(&segs[0], &segs[1], *pspan)?;
                    let s = self.emit_new_const("err_code", neg_code as u64);
                    (s, segs[0].clone())
                }
                Expr::Var(vname, vspan) => match self.lookup_var(vname) {
                    Some(VarBinding::ErrCode { slot, err_enum }) => (slot, err_enum),
                    Some(VarBinding::Scalar { slot, ty }) => {
                        let en = match ty {
                            RustType::UnitEnum(e) => e,
                            _ => expected_err_enum,
                        };
                        let plus1 = self.fresh_slot("err_p1");
                        let neg = self.fresh_slot("err_neg");
                        self.emit(format!("{plus1} = i64.add {slot}, 1"));
                        self.emit(format!("{neg} = i64.sub 0, {plus1}"));
                        (neg, en)
                    }
                    _ => {
                        return Err(self.err(*vspan, format!("unknown error variable `{vname}`")));
                    }
                },
                _ => {
                    return Err(self.err(
                        span,
                        "`Err(...)` requires a unit enum variant path or bound error variable",
                    ));
                }
            };
            let is_ok_slot = self.emit_new_const("err_tag", 0);
            let val_slot = self.emit_new_const("err_val", 0);
            return Ok(EvalVal::TaggedResult {
                is_ok_slot,
                val_slot,
                err_code_slot,
                ok_ty,
                err_enum,
            });
        }

        // Endian byte decoders: `u16::from_le_bytes`, `u32::from_be_bytes`, `u64::from_le_bytes`, etc.
        if path.len() == 2
            && matches!(path[0].as_str(), "u16" | "u32" | "u64")
            && matches!(path[1].as_str(), "from_le_bytes" | "from_be_bytes")
        {
            return self.lower_from_bytes(&path[0], path[1] == "from_be_bytes", args, span);
        }

        // `u64::from(x)` / `u32::from(x)` / `usize::from(x)`
        if path.len() == 2
            && matches!(
                path[0].as_str(),
                "u8" | "u16" | "u32" | "u64" | "usize" | "i32" | "i64"
            )
            && path[1] == "from"
            && args.len() == 1
        {
            let (s, _) = self.lower_scalar_expr(&args[0])?;
            let ty = match path[0].as_str() {
                "u8" => RustType::U8,
                "u16" => RustType::U16,
                "u32" => RustType::U32,
                "u64" => RustType::U64,
                "usize" => RustType::Usize,
                "i32" => RustType::I32,
                _ => RustType::I64,
            };
            let masked = self.emit_mask_for_type(&s, &ty);
            return Ok(EvalVal::Scalar { slot: masked, ty });
        }

        // Same-file pure helper function inlining (with cycle -> E_NOSTD_RECURSION_FORBIDDEN!)
        if path.len() == 1 {
            let callee_name = &path[0];
            if let Some(&callee_fn) = self.fn_map.get(callee_name) {
                return self.inline_same_file_call(callee_fn, args, span);
            }
        }

        Err(self.err(
            span,
            format!("unsupported function call `{}`", path.join("::")),
        ))
    }

    fn lower_from_bytes(
        &mut self,
        ty_name: &str,
        is_be: bool,
        args: &[Expr],
        span: SourceSpan,
    ) -> Result<EvalVal, LowerError> {
        let (width, ty) = match ty_name {
            "u16" => (2usize, RustType::U16),
            "u32" => (4usize, RustType::U32),
            "u64" => (8usize, RustType::U64),
            _ => return Err(self.err(span, "unsupported from_bytes type")),
        };
        if args.len() != 1 {
            return Err(self.err(span, "from_le_bytes/from_be_bytes expects 1 array argument"));
        }
        let Expr::ArrayLit { elems, span: _ } = &args[0] else {
            return Err(self.err(
                span,
                "from_le_bytes/from_be_bytes requires an explicit byte array literal `[b0, ...]`",
            ));
        };
        if elems.len() != width {
            return Err(self.err(
                span,
                format!("{ty_name}::from_*_bytes expects {width} bytes, got {}", elems.len()),
            ));
        }
        let acc = self.emit_new_const("fb", 0);
        for (i, el) in elems.iter().enumerate() {
            let (bs, _) = self.lower_scalar_expr(el)?;
            let b = self.emit_mask_for_type(&bs, &RustType::U8);
            let shift = if is_be {
                (width.saturating_sub(1).saturating_sub(i)).saturating_mul(8)
            } else {
                i.saturating_mul(8)
            };
            let shifted = if shift == 0 {
                b
            } else {
                let sh = self.fresh_slot("fbsh");
                self.emit(format!("{sh} = i64.shl {b}, {shift}"));
                sh
            };
            self.emit(format!("{acc} = i64.or {acc}, {shifted}"));
        }
        Ok(EvalVal::Scalar { slot: acc, ty })
    }

    fn inline_same_file_call(
        &mut self,
        callee: &'a ScannedFunction,
        args: &[Expr],
        span: SourceSpan,
    ) -> Result<EvalVal, LowerError> {
        if self.inlining_stack.iter().any(|n| n == &callee.name) {
            return Err(LowerError::new(
                NostdErrorCode::RecursionForbidden,
                &self.root_fn_name,
                span.line,
                span.col,
                format!("recursive call cycle involving `{}` is forbidden", callee.name),
            ));
        }
        if self.inlining_stack.len() >= MAX_INLINE_DEPTH {
            return Err(self.err(
                span,
                format!("helper inlining depth exceeded maximum {MAX_INLINE_DEPTH}"),
            ));
        }
        if callee.params.len() != args.len() {
            return Err(self.err(
                span,
                format!(
                    "arity mismatch calling `{}` (expected {}, got {})",
                    callee.name,
                    callee.params.len(),
                    args.len()
                ),
            ));
        }

        let cleaned_body = strip_verus_ghost_tokens(&callee.body_tokens, &self.root_fn_name)?;
        check_function_waist(callee, &cleaned_body)?;
        let ret_ty = parse_rust_type(&callee.ret_tokens, self.module, &self.root_fn_name, span)?;

        // Evaluate arguments in caller scope
        let mut bound_args = Vec::with_capacity(args.len());
        for (param, arg_expr) in callee.params.iter().zip(args.iter()) {
            let pty = parse_rust_type(&param.ty_tokens, self.module, &self.root_fn_name, param.span)?;
            match pty {
                RustType::SliceU8 { is_mut: _ } | RustType::ArrayU8 { len: _, is_mut: _ } => {
                    if let Expr::Var(vname, vspan) = arg_expr {
                        if let Some(
                            b @ VarBinding::Buffer {
                                ptr_slot: _,
                                len_slot: _,
                                const_len: _,
                                is_mut: _,
                            },
                        ) = self.lookup_var(vname)
                        {
                            bound_args.push((param.name.clone(), b));
                            continue;
                        }
                        return Err(self.err(*vspan, format!("expected buffer arg `{vname}`")));
                    }
                    return Err(self.err(arg_expr.span(), "buffer argument must be a variable"));
                }
                scalar_ty if scalar_ty.is_scalar_value() => {
                    let (s, _) = self.lower_scalar_expr(arg_expr)?;
                    let masked = self.emit_mask_for_type(&s, &scalar_ty);
                    let copy = self.fresh_slot(&format!("arg_{}", param.name));
                    self.emit(format!("{copy} = copy {masked}"));
                    bound_args.push((
                        param.name.clone(),
                        VarBinding::Scalar {
                            slot: copy,
                            ty: scalar_ty,
                        },
                    ));
                }
                _ => {
                    return Err(self.err(
                        param.span,
                        format!("unsupported parameter type in helper `{}`", callee.name),
                    ));
                }
            }
        }

        let mut parser = BodyParser::new(&cleaned_body, &self.root_fn_name);
        let body_block = parser.parse_block()?;
        if parser.pos != cleaned_body.len() {
            return Err(self.err(
                callee.span,
                format!("trailing tokens in helper `{}` body", callee.name),
            ));
        }

        let ret_done_slot = self.fresh_slot("in_done");
        let ret_val_slot = self.fresh_slot("in_val");
        self.emit_const(&ret_done_slot, 0);
        self.emit_const(&ret_val_slot, 0);
        let (ret_tag_slot, ret_err_slot) = match &ret_ty {
            RustType::Option(_) => {
                let t = self.fresh_slot("in_tag");
                self.emit_const(&t, 0);
                (Some(t), None)
            }
            RustType::Result {
                ok: _,
                err_enum: _,
            } => {
                let t = self.fresh_slot("in_ok");
                let e = self.fresh_slot("in_err");
                self.emit_const(&t, 0);
                self.emit_const(&e, 0);
                (Some(t), Some(e))
            }
            _ => (None, None),
        };

        let inline_frame = ReturnFrame {
            ret_ty: ret_ty.clone(),
            ret_done_slot: ret_done_slot.clone(),
            ret_val_slot: ret_val_slot.clone(),
            ret_tag_slot: ret_tag_slot.clone(),
            ret_err_slot: ret_err_slot.clone(),
            loop_depth_at_entry: self.loop_depth,
            is_top_level: false,
        };

        // Isolate scope for inlined helper
        let saved_scopes = std::mem::take(&mut self.scopes);
        let mut helper_scope = BTreeMap::new();
        for (k, v) in bound_args {
            helper_scope.insert(k, v);
        }
        self.scopes.push(helper_scope);
        self.frames.push(inline_frame.clone());
        self.inlining_stack.push(callee.name.clone());

        let tail_res = self.lower_stmts_and_tail(
            &body_block.stmts,
            body_block.tail.as_deref(),
            true,
        );

        let _ = self.inlining_stack.pop();
        let _ = self.frames.pop();
        self.scopes = saved_scopes;

        let tail_val = tail_res?;
        if !matches!(tail_val, EvalVal::Diverged) {
            let not_done = self.fresh_slot("in_nd");
            self.emit(format!("{not_done} = i64.eq {ret_done_slot}, 0"));
            self.emit(format!("if {not_done} {{"));
            self.indent = self.indent.saturating_add(1);
            self.emit_store_return_value(tail_val, &inline_frame, span)?;
            self.indent = self.indent.saturating_sub(1);
            self.emit("}");
        }

        match ret_ty {
            RustType::Unit => Ok(EvalVal::Unit),
            RustType::Option(inner) => Ok(EvalVal::TaggedOption {
                is_some_slot: ret_tag_slot.unwrap_or(ret_done_slot),
                val_slot: ret_val_slot,
                inner_ty: *inner,
            }),
            RustType::Result { ok, err_enum } => Ok(EvalVal::TaggedResult {
                is_ok_slot: ret_tag_slot.unwrap_or_else(|| ret_done_slot.clone()),
                val_slot: ret_val_slot,
                err_code_slot: ret_err_slot.unwrap_or(ret_done_slot),
                ok_ty: *ok,
                err_enum,
            }),
            scalar => Ok(EvalVal::Scalar {
                slot: ret_val_slot,
                ty: scalar,
            }),
        }
    }

    fn lower_method_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
        span: SourceSpan,
    ) -> Result<EvalVal, LowerError> {
        // Buffer `.len()`
        if method == "len" && args.is_empty() {
            if let Expr::Var(vname, _) = receiver {
                if let Some(VarBinding::Buffer {
                    ptr_slot: _,
                    len_slot,
                    const_len,
                    is_mut: _,
                }) = self.lookup_var(vname)
                {
                    let slot = if let Some(ls) = len_slot {
                        ls
                    } else if let Some(cl) = const_len {
                        self.emit_new_const("blen", cl)
                    } else {
                        return Err(self.err(span, "buffer missing length"));
                    };
                    return Ok(EvalVal::Scalar {
                        slot,
                        ty: RustType::Usize,
                    });
                }
            }
        }

        // Option / Result predicate & unwrap methods
        if matches!(method, "is_some" | "is_none" | "is_ok" | "is_err" | "unwrap_or") {
            let recv_val = self.lower_expr(receiver)?;
            match (recv_val, method) {
                (
                    EvalVal::TaggedOption {
                        is_some_slot,
                        val_slot: _,
                        inner_ty: _,
                    },
                    "is_some",
                ) => {
                    return Ok(EvalVal::Scalar {
                        slot: is_some_slot,
                        ty: RustType::Bool,
                    });
                }
                (
                    EvalVal::TaggedOption {
                        is_some_slot,
                        val_slot: _,
                        inner_ty: _,
                    },
                    "is_none",
                ) => {
                    let dst = self.fresh_slot("is_none");
                    self.emit(format!("{dst} = i64.eq {is_some_slot}, 0"));
                    return Ok(EvalVal::Scalar {
                        slot: dst,
                        ty: RustType::Bool,
                    });
                }
                (
                    EvalVal::TaggedOption {
                        is_some_slot,
                        val_slot,
                        inner_ty,
                    },
                    "unwrap_or",
                ) if args.len() == 1 => {
                    let (def_slot, _) = self.lower_scalar_expr(&args[0])?;
                    let out = self.fresh_slot("uw");
                    self.emit(format!("{out} = copy {def_slot}"));
                    self.emit(format!("if {is_some_slot} {{"));
                    self.indent = self.indent.saturating_add(1);
                    self.emit(format!("{out} = copy {val_slot}"));
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    return Ok(EvalVal::Scalar {
                        slot: out,
                        ty: inner_ty,
                    });
                }
                (
                    EvalVal::TaggedResult {
                        is_ok_slot,
                        val_slot: _,
                        err_code_slot: _,
                        ok_ty: _,
                        err_enum: _,
                    },
                    "is_ok",
                ) => {
                    return Ok(EvalVal::Scalar {
                        slot: is_ok_slot,
                        ty: RustType::Bool,
                    });
                }
                (
                    EvalVal::TaggedResult {
                        is_ok_slot,
                        val_slot: _,
                        err_code_slot: _,
                        ok_ty: _,
                        err_enum: _,
                    },
                    "is_err",
                ) => {
                    let dst = self.fresh_slot("is_err");
                    self.emit(format!("{dst} = i64.eq {is_ok_slot}, 0"));
                    return Ok(EvalVal::Scalar {
                        slot: dst,
                        ty: RustType::Bool,
                    });
                }
                (
                    EvalVal::TaggedResult {
                        is_ok_slot,
                        val_slot,
                        err_code_slot: _,
                        ok_ty,
                        err_enum: _,
                    },
                    "unwrap_or",
                ) if args.len() == 1 => {
                    let (def_slot, _) = self.lower_scalar_expr(&args[0])?;
                    let out = self.fresh_slot("uw");
                    self.emit(format!("{out} = copy {def_slot}"));
                    self.emit(format!("if {is_ok_slot} {{"));
                    self.indent = self.indent.saturating_add(1);
                    self.emit(format!("{out} = copy {val_slot}"));
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    return Ok(EvalVal::Scalar {
                        slot: out,
                        ty: ok_ty,
                    });
                }
                _ => {
                    return Err(self.err(span, format!("unsupported method `.{method}()`")));
                }
            }
        }

        // Scalar arithmetic methods
        if args.len() != 1 {
            return Err(self.err(
                span,
                format!("unsupported method `.{method}()` with {} args", args.len()),
            ));
        }
        let (ls, ty) = self.lower_scalar_expr(receiver)?;
        let (rs, _) = self.lower_scalar_expr(&args[0])?;

        match method {
            "wrapping_add" => {
                let dst = self.fresh_slot("wadd");
                self.emit(format!("{dst} = i64.add {ls}, {rs}"));
                let masked = self.emit_mask_for_type(&dst, &ty);
                Ok(EvalVal::Scalar { slot: masked, ty })
            }
            "wrapping_sub" => {
                let dst = self.fresh_slot("wsub");
                self.emit(format!("{dst} = i64.sub {ls}, {rs}"));
                let masked = self.emit_mask_for_type(&dst, &ty);
                Ok(EvalVal::Scalar { slot: masked, ty })
            }
            "wrapping_mul" => {
                let dst = self.fresh_slot("wmul");
                self.emit(format!("{dst} = i64.mul {ls}, {rs}"));
                let masked = self.emit_mask_for_type(&dst, &ty);
                Ok(EvalVal::Scalar { slot: masked, ty })
            }
            "saturating_add" => {
                if ty.is_signed() {
                    return Err(self.err(span, "signed `saturating_add` is unsupported"));
                }
                let max_v = ty.unsigned_max().unwrap_or(u64::MAX);
                let sum = self.fresh_slot("sadd");
                self.emit(format!("{sum} = i64.add {ls}, {rs}"));
                let ovf = self.fresh_slot("sadd_ovf");
                if max_v == u64::MAX {
                    self.emit(format!("{ovf} = i64.ult {sum}, {ls}"));
                } else {
                    self.emit(format!("{ovf} = i64.ugt {sum}, {max_v}"));
                }
                self.emit(format!("if {ovf} {{"));
                self.indent = self.indent.saturating_add(1);
                self.emit_const(&sum, max_v);
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");
                Ok(EvalVal::Scalar { slot: sum, ty })
            }
            "saturating_sub" => {
                if ty.is_signed() {
                    return Err(self.err(span, "signed `saturating_sub` is unsupported"));
                }
                let out = self.fresh_slot("ssub");
                self.emit_const(&out, 0);
                let ok = self.fresh_slot("ssub_ok");
                self.emit(format!("{ok} = i64.uge {ls}, {rs}"));
                self.emit(format!("if {ok} {{"));
                self.indent = self.indent.saturating_add(1);
                self.emit(format!("{out} = i64.sub {ls}, {rs}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");
                Ok(EvalVal::Scalar { slot: out, ty })
            }
            "min" => {
                let out = self.fresh_slot("min");
                self.emit(format!("{out} = copy {rs}"));
                let cmp = self.fresh_slot("min_c");
                let op = if ty.is_signed() { "i64.slt" } else { "i64.ult" };
                self.emit(format!("{cmp} = {op} {ls}, {rs}"));
                self.emit(format!("if {cmp} {{"));
                self.indent = self.indent.saturating_add(1);
                self.emit(format!("{out} = copy {ls}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");
                Ok(EvalVal::Scalar { slot: out, ty })
            }
            "max" => {
                let out = self.fresh_slot("max");
                self.emit(format!("{out} = copy {rs}"));
                let cmp = self.fresh_slot("max_c");
                let op = if ty.is_signed() { "i64.sgt" } else { "i64.ugt" };
                self.emit(format!("{cmp} = {op} {ls}, {rs}"));
                self.emit(format!("if {cmp} {{"));
                self.indent = self.indent.saturating_add(1);
                self.emit(format!("{out} = copy {ls}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");
                Ok(EvalVal::Scalar { slot: out, ty })
            }
            "checked_add" => {
                if ty.is_signed() {
                    return Err(self.err(span, "signed `checked_add` is unsupported"));
                }
                let max_v = ty.unsigned_max().unwrap_or(u64::MAX);
                let sum = self.fresh_slot("cadd");
                self.emit(format!("{sum} = i64.add {ls}, {rs}"));
                let ok = self.fresh_slot("cadd_ok");
                if max_v == u64::MAX {
                    self.emit(format!("{ok} = i64.uge {sum}, {ls}"));
                } else {
                    self.emit(format!("{ok} = i64.ule {sum}, {max_v}"));
                }
                Ok(EvalVal::TaggedOption {
                    is_some_slot: ok,
                    val_slot: sum,
                    inner_ty: ty,
                })
            }
            "checked_sub" => {
                if ty.is_signed() {
                    return Err(self.err(span, "signed `checked_sub` is unsupported"));
                }
                let ok = self.fresh_slot("csub_ok");
                self.emit(format!("{ok} = i64.uge {ls}, {rs}"));
                let diff = self.fresh_slot("csub");
                self.emit(format!("{diff} = i64.sub {ls}, {rs}"));
                Ok(EvalVal::TaggedOption {
                    is_some_slot: ok,
                    val_slot: diff,
                    inner_ty: ty,
                })
            }
            "checked_mul" => {
                if ty.is_signed() {
                    return Err(self.err(span, "signed `checked_mul` is unsupported"));
                }
                let max_v = ty.unsigned_max().unwrap_or(u64::MAX);
                if max_v < u64::MAX {
                    // Fits in 64-bit product directly for u8/u16/u32!
                    let prod = self.fresh_slot("cmul");
                    self.emit(format!("{prod} = i64.mul {ls}, {rs}"));
                    let ok = self.fresh_slot("cmul_ok");
                    self.emit(format!("{ok} = i64.ule {prod}, {max_v}"));
                    return Ok(EvalVal::TaggedOption {
                        is_some_slot: ok,
                        val_slot: prod,
                        inner_ty: ty,
                    });
                }
                // Exact 64-bit unsigned overflow check via 32-bit half-product decomposition:
                // a = (a_hi << 32) | a_lo, b = (b_hi << 32) | b_lo.
                let mask32 = self.emit_new_const("m32", 0xffff_ffff);
                let a_hi = self.fresh_slot("ahi");
                let a_lo = self.fresh_slot("alo");
                let b_hi = self.fresh_slot("bhi");
                let b_lo = self.fresh_slot("blo");
                self.emit(format!("{a_hi} = i64.shr {ls}, 32"));
                self.emit(format!("{a_lo} = i64.and {ls}, {mask32}"));
                self.emit(format!("{b_hi} = i64.shr {rs}, 32"));
                self.emit(format!("{b_lo} = i64.and {rs}, {mask32}"));

                let a_hi_nz = self.fresh_slot("ahinz");
                let b_hi_nz = self.fresh_slot("bhinz");
                let both_hi = self.fresh_slot("bothhi");
                self.emit(format!("{a_hi_nz} = i64.ne {a_hi}, 0"));
                self.emit(format!("{b_hi_nz} = i64.ne {b_hi}, 0"));
                self.emit(format!("{both_hi} = i64.and {a_hi_nz}, {b_hi_nz}"));

                let p0 = self.fresh_slot("p0");
                let p1 = self.fresh_slot("p1");
                let p2 = self.fresh_slot("p2");
                self.emit(format!("{p0} = i64.mul {a_lo}, {b_lo}"));
                self.emit(format!("{p1} = i64.mul {a_hi}, {b_lo}"));
                self.emit(format!("{p2} = i64.mul {a_lo}, {b_hi}"));
                // When both_hi == 0, at most one of p1, p2 is nonzero, so cross = p1 | p2.
                let cross = self.fresh_slot("cross");
                self.emit(format!("{cross} = i64.or {p1}, {p2}"));
                let cross_hi = self.fresh_slot("crosshi");
                self.emit(format!("{cross_hi} = i64.shr {cross}, 32"));
                let cross_ovf = self.fresh_slot("crossovf");
                self.emit(format!("{cross_ovf} = i64.ne {cross_hi}, 0"));

                let cross_sh = self.fresh_slot("crosssh");
                self.emit(format!("{cross_sh} = i64.shl {cross}, 32"));
                let prod = self.fresh_slot("cmul");
                self.emit(format!("{prod} = i64.add {p0}, {cross_sh}"));
                let add_ovf = self.fresh_slot("addovf");
                self.emit(format!("{add_ovf} = i64.ult {prod}, {p0}"));

                let ovf1 = self.fresh_slot("ovf1");
                let ovf_all = self.fresh_slot("ovfall");
                self.emit(format!("{ovf1} = i64.or {both_hi}, {cross_ovf}"));
                self.emit(format!("{ovf_all} = i64.or {ovf1}, {add_ovf}"));
                let ok = self.fresh_slot("cmul_ok");
                self.emit(format!("{ok} = i64.eq {ovf_all}, 0"));
                Ok(EvalVal::TaggedOption {
                    is_some_slot: ok,
                    val_slot: prod,
                    inner_ty: ty,
                })
            }
            other => Err(self.err(span, format!("unsupported method `.{other}()`"))),
        }
    }

    fn lower_if_expr(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_block: Option<&Block>,
        span: SourceSpan,
    ) -> Result<EvalVal, LowerError> {
        let (c_slot, _) = self.lower_scalar_expr(cond)?;
        let insert_idx = self.lines.len();

        self.emit(format!("if {c_slot} {{"));
        self.indent = self.indent.saturating_add(1);
        let then_val = self.lower_block(then_block, else_block.is_some())?;
        let then_end_idx = self.lines.len();
        self.indent = self.indent.saturating_sub(1);

        let Some(eb) = else_block else {
            self.emit("}");
            return Ok(EvalVal::Unit);
        };

        self.emit("} else {");
        self.indent = self.indent.saturating_add(1);
        let else_val = self.lower_block(eb, true)?;
        let else_end_idx = self.lines.len();
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");

        let pad_outer = "  ".repeat(self.indent);
        let pad_inner = "  ".repeat(self.indent.saturating_add(1));

        match (then_val, else_val) {
            (EvalVal::Diverged, EvalVal::Diverged) => Ok(EvalVal::Diverged),
            (EvalVal::Unit, EvalVal::Unit)
            | (EvalVal::Unit, EvalVal::Diverged)
            | (EvalVal::Diverged, EvalVal::Unit) => Ok(EvalVal::Unit),
            (EvalVal::Scalar { slot: ts, ty: tty }, EvalVal::Scalar { slot: es, ty: _ }) => {
                let out = self.fresh_slot("ifv");
                self.lines
                    .insert(else_end_idx, format!("{pad_inner}{out} = copy {es}"));
                self.lines
                    .insert(then_end_idx, format!("{pad_inner}{out} = copy {ts}"));
                self.lines
                    .insert(insert_idx, format!("{pad_outer}{out} = const 0"));
                Ok(EvalVal::Scalar { slot: out, ty: tty })
            }
            (EvalVal::Scalar { slot: ts, ty: tty }, EvalVal::Diverged) => {
                let out = self.fresh_slot("ifv");
                self.lines
                    .insert(then_end_idx, format!("{pad_inner}{out} = copy {ts}"));
                self.lines
                    .insert(insert_idx, format!("{pad_outer}{out} = const 0"));
                Ok(EvalVal::Scalar { slot: out, ty: tty })
            }
            (EvalVal::Diverged, EvalVal::Scalar { slot: es, ty: ety }) => {
                let out = self.fresh_slot("ifv");
                self.lines
                    .insert(else_end_idx, format!("{pad_inner}{out} = copy {es}"));
                self.lines
                    .insert(insert_idx, format!("{pad_outer}{out} = const 0"));
                Ok(EvalVal::Scalar { slot: out, ty: ety })
            }
            (
                EvalVal::TaggedOption {
                    is_some_slot: t1,
                    val_slot: v1,
                    inner_ty,
                },
                EvalVal::TaggedOption {
                    is_some_slot: t2,
                    val_slot: v2,
                    inner_ty: _,
                },
            ) => {
                let out_t = self.fresh_slot("ifo_t");
                let out_v = self.fresh_slot("ifo_v");
                self.lines
                    .insert(else_end_idx, format!("{pad_inner}{out_v} = copy {v2}"));
                self.lines
                    .insert(else_end_idx, format!("{pad_inner}{out_t} = copy {t2}"));
                self.lines
                    .insert(then_end_idx, format!("{pad_inner}{out_v} = copy {v1}"));
                self.lines
                    .insert(then_end_idx, format!("{pad_inner}{out_t} = copy {t1}"));
                self.lines
                    .insert(insert_idx, format!("{pad_outer}{out_v} = const 0"));
                self.lines
                    .insert(insert_idx, format!("{pad_outer}{out_t} = const 0"));
                Ok(EvalVal::TaggedOption {
                    is_some_slot: out_t,
                    val_slot: out_v,
                    inner_ty,
                })
            }
            (
                EvalVal::TaggedResult {
                    is_ok_slot: t1,
                    val_slot: v1,
                    err_code_slot: e1,
                    ok_ty,
                    err_enum,
                },
                EvalVal::TaggedResult {
                    is_ok_slot: t2,
                    val_slot: v2,
                    err_code_slot: e2,
                    ok_ty: _,
                    err_enum: _,
                },
            ) => {
                let out_t = self.fresh_slot("ifr_ok");
                let out_v = self.fresh_slot("ifr_v");
                let out_e = self.fresh_slot("ifr_e");
                self.lines
                    .insert(else_end_idx, format!("{pad_inner}{out_e} = copy {e2}"));
                self.lines
                    .insert(else_end_idx, format!("{pad_inner}{out_v} = copy {v2}"));
                self.lines
                    .insert(else_end_idx, format!("{pad_inner}{out_t} = copy {t2}"));
                self.lines
                    .insert(then_end_idx, format!("{pad_inner}{out_e} = copy {e1}"));
                self.lines
                    .insert(then_end_idx, format!("{pad_inner}{out_v} = copy {v1}"));
                self.lines
                    .insert(then_end_idx, format!("{pad_inner}{out_t} = copy {t1}"));
                self.lines
                    .insert(insert_idx, format!("{pad_outer}{out_e} = const 0"));
                self.lines
                    .insert(insert_idx, format!("{pad_outer}{out_v} = const 0"));
                self.lines
                    .insert(insert_idx, format!("{pad_outer}{out_t} = const 0"));
                Ok(EvalVal::TaggedResult {
                    is_ok_slot: out_t,
                    val_slot: out_v,
                    err_code_slot: out_e,
                    ok_ty,
                    err_enum,
                })
            }
            _ => Err(self.err(span, "incompatible `if`/`else` branch value types")),
        }
    }

    fn lower_match_expr(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        span: SourceSpan,
    ) -> Result<EvalVal, LowerError> {
        if arms.is_empty() {
            return Err(self.err(span, "empty `match` expression"));
        }
        let scrut = self.lower_expr(scrutinee)?;
        if matches!(scrut, EvalVal::Diverged) {
            return Ok(EvalVal::Diverged);
        }

        // Pre-allocate unified match result slots before emitting arm chain
        let matched_flag = self.fresh_slot("mhit");
        self.emit_const(&matched_flag, 0);

        let out_kind_insert = self.lines.len();
        let out_slot_a = self.fresh_slot("mv");
        let out_slot_b = self.fresh_slot("mt");
        let out_slot_c = self.fresh_slot("me");
        self.emit_const(&out_slot_a, 0);
        self.emit_const(&out_slot_b, 0);
        self.emit_const(&out_slot_c, 0);
        let _ = out_kind_insert;

        let mut inferred_out: Option<EvalVal> = None;

        for arm in arms {
            let not_hit = self.fresh_slot("mnh");
            self.emit(format!("{not_hit} = i64.eq {matched_flag}, 0"));
            self.emit(format!("if {not_hit} {{"));
            self.indent = self.indent.saturating_add(1);

            let (cond_slot, arm_binding) =
                self.emit_pattern_match(&scrut, &arm.pattern, arm.span)?;
            self.emit(format!("if {cond_slot} {{"));
            self.indent = self.indent.saturating_add(1);
            self.emit_const(&matched_flag, 1);

            self.scopes.push(BTreeMap::new());
            if let Some((bname, bval)) = arm_binding {
                self.bind_var(bname, bval);
            }
            let arm_res = self.lower_expr(&arm.body)?;
            let _ = self.scopes.pop();

            match &arm_res {
                EvalVal::Diverged => {}
                EvalVal::Unit => {
                    if inferred_out.is_none() {
                        inferred_out = Some(EvalVal::Unit);
                    }
                }
                EvalVal::Scalar { slot, ty } => {
                    self.emit(format!("{out_slot_a} = copy {slot}"));
                    if inferred_out.is_none() {
                        inferred_out = Some(EvalVal::Scalar {
                            slot: out_slot_a.clone(),
                            ty: ty.clone(),
                        });
                    }
                }
                EvalVal::TaggedOption {
                    is_some_slot,
                    val_slot,
                    inner_ty,
                } => {
                    self.emit(format!("{out_slot_b} = copy {is_some_slot}"));
                    self.emit(format!("{out_slot_a} = copy {val_slot}"));
                    if inferred_out.is_none() {
                        inferred_out = Some(EvalVal::TaggedOption {
                            is_some_slot: out_slot_b.clone(),
                            val_slot: out_slot_a.clone(),
                            inner_ty: inner_ty.clone(),
                        });
                    }
                }
                EvalVal::TaggedResult {
                    is_ok_slot,
                    val_slot,
                    err_code_slot,
                    ok_ty,
                    err_enum,
                } => {
                    self.emit(format!("{out_slot_b} = copy {is_ok_slot}"));
                    self.emit(format!("{out_slot_a} = copy {val_slot}"));
                    self.emit(format!("{out_slot_c} = copy {err_code_slot}"));
                    if inferred_out.is_none() {
                        inferred_out = Some(EvalVal::TaggedResult {
                            is_ok_slot: out_slot_b.clone(),
                            val_slot: out_slot_a.clone(),
                            err_code_slot: out_slot_c.clone(),
                            ok_ty: ok_ty.clone(),
                            err_enum: err_enum.clone(),
                        });
                    }
                }
            }

            self.indent = self.indent.saturating_sub(1);
            self.emit("}");
            self.indent = self.indent.saturating_sub(1);
            self.emit("}");
        }

        Ok(inferred_out.unwrap_or(EvalVal::Diverged))
    }

    fn emit_pattern_match(
        &mut self,
        scrut: &EvalVal,
        pat: &MatchPattern,
        span: SourceSpan,
    ) -> Result<(String, Option<(String, VarBinding)>), LowerError> {
        match pat {
            MatchPattern::Wildcard => Ok((self.emit_new_const("pat_w", 1), None)),
            MatchPattern::Or(pats) => {
                let acc = self.emit_new_const("pator", 0);
                for p in pats {
                    let (c, bind) = self.emit_pattern_match(scrut, p, span)?;
                    if bind.is_some() {
                        return Err(self.err(span, "bindings inside `|` match patterns unsupported"));
                    }
                    self.emit(format!("{acc} = i64.or {acc}, {c}"));
                }
                Ok((acc, None))
            }
            MatchPattern::IntLit(v) => {
                let EvalVal::Scalar { slot, ty: _ } = scrut else {
                    return Err(self.err(span, "integer pattern on non-scalar scrutinee"));
                };
                let imm = if *v < 0 {
                    (*v as i64) as u64
                } else {
                    u64::try_from(*v).map_err(|_| self.err(span, "pattern int overflow"))?
                };
                let c = self.emit_new_const("pat_i", imm);
                let eq = self.fresh_slot("peq");
                self.emit(format!("{eq} = i64.eq {slot}, {c}"));
                Ok((eq, None))
            }
            MatchPattern::BoolLit(b) => {
                let EvalVal::Scalar { slot, ty: _ } = scrut else {
                    return Err(self.err(span, "bool pattern on non-scalar scrutinee"));
                };
                let eq = self.fresh_slot("pbeq");
                self.emit(format!("{eq} = i64.eq {slot}, {}", u64::from(*b)));
                Ok((eq, None))
            }
            MatchPattern::Path(segs) => {
                let EvalVal::Scalar { slot, ty: _ } = scrut else {
                    return Err(self.err(span, "enum/const pattern on non-scalar scrutinee"));
                };
                let target_val = if segs.len() == 2 {
                    self.enum_variant_code(&segs[0], &segs[1], span)?
                } else if segs.len() == 1 {
                    if let Some(c) = self.module.consts.get(&segs[0]) {
                        let (u, _) = const_to_u64_and_type(c, &self.root_fn_name, span)?;
                        u
                    } else {
                        // Variable catch-all binding
                        let copy = self.fresh_slot(&segs[0]);
                        self.emit(format!("{copy} = copy {slot}"));
                        let ty = match scrut {
                            EvalVal::Scalar { slot: _, ty } => ty.clone(),
                            _ => RustType::U64,
                        };
                        return Ok((
                            self.emit_new_const("pat_bind", 1),
                            Some((segs[0].clone(), VarBinding::Scalar { slot: copy, ty })),
                        ));
                    }
                } else {
                    return Err(self.err(span, "unsupported path pattern"));
                };
                let c = self.emit_new_const("pat_e", target_val);
                let eq = self.fresh_slot("peeq");
                self.emit(format!("{eq} = i64.eq {slot}, {c}"));
                Ok((eq, None))
            }
            MatchPattern::SomeBind(name) => {
                let EvalVal::TaggedOption {
                    is_some_slot,
                    val_slot,
                    inner_ty,
                } = scrut
                else {
                    return Err(self.err(span, "`Some(...)` pattern on non-Option scrutinee"));
                };
                Ok((
                    is_some_slot.clone(),
                    Some((
                        name.clone(),
                        VarBinding::Scalar {
                            slot: val_slot.clone(),
                            ty: inner_ty.clone(),
                        },
                    )),
                ))
            }
            MatchPattern::SomeWild => {
                let EvalVal::TaggedOption {
                    is_some_slot,
                    val_slot: _,
                    inner_ty: _,
                } = scrut
                else {
                    return Err(self.err(span, "`Some(_)` pattern on non-Option scrutinee"));
                };
                Ok((is_some_slot.clone(), None))
            }
            MatchPattern::NonePat => {
                let EvalVal::TaggedOption {
                    is_some_slot,
                    val_slot: _,
                    inner_ty: _,
                } = scrut
                else {
                    return Err(self.err(span, "`None` pattern on non-Option scrutinee"));
                };
                let is_none = self.fresh_slot("pnone");
                self.emit(format!("{is_none} = i64.eq {is_some_slot}, 0"));
                Ok((is_none, None))
            }
            MatchPattern::OkBind(name) => {
                let EvalVal::TaggedResult {
                    is_ok_slot,
                    val_slot,
                    err_code_slot: _,
                    ok_ty,
                    err_enum: _,
                } = scrut
                else {
                    return Err(self.err(span, "`Ok(...)` pattern on non-Result scrutinee"));
                };
                Ok((
                    is_ok_slot.clone(),
                    Some((
                        name.clone(),
                        VarBinding::Scalar {
                            slot: val_slot.clone(),
                            ty: ok_ty.clone(),
                        },
                    )),
                ))
            }
            MatchPattern::OkUnit => {
                let EvalVal::TaggedResult {
                    is_ok_slot,
                    val_slot: _,
                    err_code_slot: _,
                    ok_ty: _,
                    err_enum: _,
                } = scrut
                else {
                    return Err(self.err(span, "`Ok(())` pattern on non-Result scrutinee"));
                };
                Ok((is_ok_slot.clone(), None))
            }
            MatchPattern::ErrBind(name) => {
                let EvalVal::TaggedResult {
                    is_ok_slot,
                    val_slot: _,
                    err_code_slot,
                    ok_ty: _,
                    err_enum,
                } = scrut
                else {
                    return Err(self.err(span, "`Err(...)` pattern on non-Result scrutinee"));
                };
                let is_err = self.fresh_slot("perr");
                self.emit(format!("{is_err} = i64.eq {is_ok_slot}, 0"));
                Ok((
                    is_err,
                    Some((
                        name.clone(),
                        VarBinding::ErrCode {
                            slot: err_code_slot.clone(),
                            err_enum: err_enum.clone(),
                        },
                    )),
                ))
            }
            MatchPattern::ErrWild => {
                let EvalVal::TaggedResult {
                    is_ok_slot,
                    val_slot: _,
                    err_code_slot: _,
                    ok_ty: _,
                    err_enum: _,
                } = scrut
                else {
                    return Err(self.err(span, "`Err(_)` pattern on non-Result scrutinee"));
                };
                let is_err = self.fresh_slot("perrw");
                self.emit(format!("{is_err} = i64.eq {is_ok_slot}, 0"));
                Ok((is_err, None))
            }
            MatchPattern::ErrPath(segs) => {
                let EvalVal::TaggedResult {
                    is_ok_slot,
                    val_slot: _,
                    err_code_slot,
                    ok_ty: _,
                    err_enum: _,
                } = scrut
                else {
                    return Err(self.err(span, "`Err(E::V)` pattern on non-Result scrutinee"));
                };
                if segs.len() != 2 {
                    return Err(self.err(span, "expected `Err(Enum::Variant)`"));
                }
                let neg = self.err_variant_neg_i64(&segs[0], &segs[1], span)?;
                let c = self.emit_new_const("perrv", neg as u64);
                let is_err = self.fresh_slot("perr0");
                let eq_v = self.fresh_slot("perr1");
                let both = self.fresh_slot("perr2");
                self.emit(format!("{is_err} = i64.eq {is_ok_slot}, 0"));
                self.emit(format!("{eq_v} = i64.eq {err_code_slot}, {c}"));
                self.emit(format!("{both} = i64.and {is_err}, {eq_v}"));
                Ok((both, None))
            }
        }
    }
}

fn const_to_u64_and_type(
    c: &crate::module_scanner::ScannedConst,
    fn_name: &str,
    span: SourceSpan,
) -> Result<(u64, RustType), LowerError> {
    let ty = match c.ty_name.as_str() {
        "u8" => RustType::U8,
        "u16" => RustType::U16,
        "u32" => RustType::U32,
        "u64" => RustType::U64,
        "usize" => RustType::Usize,
        "i32" => RustType::I32,
        "i64" => RustType::I64,
        "bool" => RustType::Bool,
        _ => RustType::U64,
    };
    let bits = if c.value < 0 {
        (c.value as i64) as u64
    } else {
        u64::try_from(c.value).map_err(|_| {
            LowerError::new(
                NostdErrorCode::UnsupportedConstruct,
                fn_name,
                span.line,
                span.col,
                format!("const `{}` exceeds u64 range", c.name),
            )
        })?
    };
    Ok((bits, ty))
}

fn build_return_encoding(
    ret_ty: &RustType,
    module: &ScannedModule,
    fn_name: &str,
    span: SourceSpan,
) -> Result<ReturnEncoding, LowerError> {
    match ret_ty {
        RustType::Unit => Ok(ReturnEncoding::Unit),
        t if t.is_scalar_value() => Ok(ReturnEncoding::Scalar {
            rust_type: t.display_name(),
        }),
        RustType::Option(inner) => Ok(ReturnEncoding::OptionScalar {
            inner_type: inner.display_name(),
            none_code: -1,
        }),
        RustType::Result { ok, err_enum } => {
            let en = module.enums.get(err_enum).ok_or_else(|| {
                LowerError::new(
                    NostdErrorCode::UnsupportedConstruct,
                    fn_name,
                    span.line,
                    span.col,
                    format!("unknown Result error enum `{err_enum}`"),
                )
            })?;
            let mut err_codes = BTreeMap::new();
            for (vname, &disc) in &en.variants {
                err_codes.insert(vname.clone(), -((disc as i64).saturating_add(1)));
            }
            Ok(ReturnEncoding::ResultScalar {
                ok_type: ok.display_name(),
                err_enum: err_enum.clone(),
                err_codes,
            })
        }
        other => Err(LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            fn_name,
            span.line,
            span.col,
            format!("unsupported return type `{}`", other.display_name()),
        )),
    }
}

/// Output of mechanically lowering a single `#![no_std]` Rust function to canonical StoreWorld `.nssa`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoweredFunction {
    pub fn_name: String,
    pub line: usize,
    pub col: usize,
    pub arity: usize,
    pub ssa_blake3: String,
    pub nssa_source: String,
    pub abi_params: Vec<AbiParamSlot>,
    pub return_encoding: ReturnEncoding,
}

/// Mechanically lower one [`ScannedFunction`] from a [`ScannedModule`] into canonical StoreWorld `.nssa`.
///
/// Enforces fail-closed waist rejection FIRST, lowers the full AST structurally, and verifies
/// the emitted `.nssa` parses cleanly under BOTH `noble_ssa_ast::parse_store_world_ssa` and
/// `noble_ssa::nssa_store_world_ir::parse_store_world_ssa` with identical `ssa_blake3`.
pub fn lower_scanned_function(
    module: &ScannedModule,
    func: &ScannedFunction,
) -> Result<LoweredFunction, LowerError> {
    // 1. Strip Verus ghost proof blocks/attributes inside body, then run fail-closed waist check FIRST.
    let cleaned_body = strip_verus_ghost_tokens(&func.body_tokens, &func.name)?;
    check_function_waist(func, &cleaned_body)?;

    if func.has_generics {
        return Err(LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            &func.name,
            func.span.line,
            func.span.col,
            "generic functions are forbidden by Noble SSA monomorphic waist",
        ));
    }

    // 2. Parse parameter types & return type and build StoreWorld ABI header + `@pre` directives.
    let ret_ty = parse_rust_type(&func.ret_tokens, module, &func.name, func.span)?;
    let return_encoding = build_return_encoding(&ret_ty, module, &func.name, func.span)?;

    let mut ctx = LowerCtx::new(module, func.name.clone());
    let mut pre_lines: Vec<String> = Vec::new();
    let mut header_params: Vec<String> = Vec::new();
    let mut abi_params: Vec<AbiParamSlot> = Vec::new();
    let mut next_slot: usize = 0;

    for p in &func.params {
        let pty = parse_rust_type(&p.ty_tokens, module, &func.name, p.span)?;
        match pty {
            RustType::SliceU8 { is_mut } => {
                if next_slot.saturating_add(2) > 4 {
                    return Err(LowerError::new(
                        NostdErrorCode::UnsupportedConstruct,
                        &func.name,
                        p.span.line,
                        p.span.col,
                        "parameter list exceeds StoreWorld System V 4-slot ABI limit",
                    ));
                }
                let ptr_idx = next_slot;
                let len_idx = next_slot.saturating_add(1);
                next_slot = next_slot.saturating_add(2);

                let ptr_name = format!("%{}", p.name);
                let len_name = format!("%{}_len", p.name);
                header_params.push(format!("buf.u8 {ptr_name}"));
                header_params.push(format!("{len_name}: i64"));
                if is_mut {
                    pre_lines.push(format!(
                        "@pre writable_table {ptr_idx} {len_idx} 1 {MAX_READABLE_SLICE_BOUND}"
                    ));
                } else {
                    pre_lines.push(format!(
                        "@pre readable_slice {ptr_idx} {len_idx} {MAX_READABLE_SLICE_BOUND}"
                    ));
                }
                abi_params.push(AbiParamSlot {
                    slot_index: ptr_idx,
                    nssa_name: ptr_name.clone(),
                    is_buffer: true,
                    is_mutable: is_mut,
                    rust_param: p.name.clone(),
                    rust_type: p.ty_text.clone(),
                });
                abi_params.push(AbiParamSlot {
                    slot_index: len_idx,
                    nssa_name: len_name.clone(),
                    is_buffer: false,
                    is_mutable: false,
                    rust_param: format!("{}.len()", p.name),
                    rust_type: "usize".to_string(),
                });
                ctx.bind_var(
                    p.name.clone(),
                    VarBinding::Buffer {
                        ptr_slot: ptr_name,
                        len_slot: Some(len_name),
                        const_len: None,
                        is_mut,
                    },
                );
            }
            RustType::ArrayU8 { len, is_mut } => {
                if next_slot.saturating_add(1) > 4 {
                    return Err(LowerError::new(
                        NostdErrorCode::UnsupportedConstruct,
                        &func.name,
                        p.span.line,
                        p.span.col,
                        "parameter list exceeds StoreWorld System V 4-slot ABI limit",
                    ));
                }
                let ptr_idx = next_slot;
                next_slot = next_slot.saturating_add(1);
                let ptr_name = format!("%{}", p.name);
                header_params.push(format!("buf.u8 {ptr_name}"));
                if is_mut {
                    pre_lines.push(format!("@pre writable_const {ptr_idx} {len}"));
                } else {
                    pre_lines.push(format!("@pre readable_const {ptr_idx} {len}"));
                }
                abi_params.push(AbiParamSlot {
                    slot_index: ptr_idx,
                    nssa_name: ptr_name.clone(),
                    is_buffer: true,
                    is_mutable: is_mut,
                    rust_param: p.name.clone(),
                    rust_type: p.ty_text.clone(),
                });
                ctx.bind_var(
                    p.name.clone(),
                    VarBinding::Buffer {
                        ptr_slot: ptr_name,
                        len_slot: None,
                        const_len: Some(len),
                        is_mut,
                    },
                );
            }
            scalar_ty if scalar_ty.is_scalar_value() => {
                if next_slot.saturating_add(1) > 4 {
                    return Err(LowerError::new(
                        NostdErrorCode::UnsupportedConstruct,
                        &func.name,
                        p.span.line,
                        p.span.col,
                        "parameter list exceeds StoreWorld System V 4-slot ABI limit",
                    ));
                }
                let idx = next_slot;
                next_slot = next_slot.saturating_add(1);
                let pname = format!("%{}", p.name);
                header_params.push(format!("{pname}: i64"));
                abi_params.push(AbiParamSlot {
                    slot_index: idx,
                    nssa_name: pname.clone(),
                    is_buffer: false,
                    is_mutable: false,
                    rust_param: p.name.clone(),
                    rust_type: p.ty_text.clone(),
                });
                // Mask sub-64-bit unsigned / signed params on entry for exact Rust width semantics
                let effective_slot = if matches!(
                    scalar_ty,
                    RustType::Bool | RustType::U8 | RustType::U16 | RustType::U32 | RustType::I32
                ) {
                    ctx.emit_mask_for_type(&pname, &scalar_ty)
                } else {
                    pname
                };
                ctx.bind_var(
                    p.name.clone(),
                    VarBinding::Scalar {
                        slot: effective_slot,
                        ty: scalar_ty,
                    },
                );
            }
            other => {
                return Err(LowerError::new(
                    NostdErrorCode::UnsupportedConstruct,
                    &func.name,
                    p.span.line,
                    p.span.col,
                    format!("unsupported parameter type `{}`", other.display_name()),
                ));
            }
        }
    }

    if next_slot == 0 {
        return Err(LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            &func.name,
            func.span.line,
            func.span.col,
            "StoreWorld .nssa requires 1..=4 parameters (0-parameter functions unsupported)",
        ));
    }

    // 3. Parse the cleaned body tokens into the full AST (whole-body exhaustion enforced!).
    let mut parser = BodyParser::new(&cleaned_body, &func.name);
    let body_block = parser.parse_block()?;
    if parser.pos != cleaned_body.len() {
        return Err(LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            &func.name,
            cleaned_body[parser.pos].span.line,
            cleaned_body[parser.pos].span.col,
            "unexpected trailing tokens after function body `}`",
        ));
    }

    // 4. Lower body into canonical StoreWorld `.nssa` with single terminal `ret`.
    let ret_done_slot = "%_ret_done".to_string();
    let ret_val_slot = "%_ret_val".to_string();
    ctx.emit_const(&ret_done_slot, 0);
    ctx.emit_const(&ret_val_slot, 0);

    let top_frame = ReturnFrame {
        ret_ty,
        ret_done_slot: ret_done_slot.clone(),
        ret_val_slot: ret_val_slot.clone(),
        ret_tag_slot: None,
        ret_err_slot: None,
        loop_depth_at_entry: 0,
        is_top_level: true,
    };
    ctx.frames.push(top_frame.clone());

    let tail_val = ctx.lower_stmts_and_tail(
        &body_block.stmts,
        body_block.tail.as_deref(),
        true,
    )?;
    if !matches!(tail_val, EvalVal::Diverged) {
        if block_may_return(&body_block) {
            let not_done = ctx.fresh_slot("fin");
            ctx.emit(format!("{not_done} = i64.eq {ret_done_slot}, 0"));
            ctx.emit(format!("if {not_done} {{"));
            ctx.indent = ctx.indent.saturating_add(1);
            ctx.emit_store_return_value(tail_val, &top_frame, func.span)?;
            ctx.indent = ctx.indent.saturating_sub(1);
            ctx.emit("}");
        } else {
            ctx.emit_store_return_value(tail_val, &top_frame, func.span)?;
        }
    }
    ctx.emit(format!("ret {ret_val_slot}"));

    // 5. Assemble final `.nssa` text
    let mut nssa = String::new();
    for pre in &pre_lines {
        nssa.push_str(pre);
        nssa.push('\n');
    }
    nssa.push_str(&format!(
        "fn {}({}) -> i64 {{\n",
        func.name,
        header_params.join(", ")
    ));
    for line in &ctx.lines {
        nssa.push_str(line);
        nssa.push('\n');
    }
    nssa.push_str("}\n");

    // 6. Verify emitted `.nssa` parses cleanly under BOTH `noble-ssa-ast` AND `noble-ssa`
    //    and their canonical alpha-normalized `ssa_blake3` hashes match bit-for-bit!
    let ast_prog = noble_ssa_ast::parse_store_world_ssa(&nssa).map_err(|e| {
        LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            &func.name,
            func.span.line,
            func.span.col,
            format!("emitted .nssa failed noble-ssa-ast parse: {e}"),
        )
    })?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let full_prog = parse_sw_full(&nssa, &reg).map_err(|e| {
        LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            &func.name,
            func.span.line,
            func.span.col,
            format!("emitted .nssa failed noble-ssa StoreWorld parse: {e}"),
        )
    })?;
    let ast_hash = ast_prog.ssa_blake3().to_string();
    let full_hash = full_prog.ssa_blake3().to_string();
    if ast_hash != full_hash {
        return Err(LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            &func.name,
            func.span.line,
            func.span.col,
            format!("ssa_blake3 mismatch between noble-ssa-ast ({ast_hash}) and noble-ssa ({full_hash})"),
        ));
    }

    Ok(LoweredFunction {
        fn_name: func.name.clone(),
        line: func.span.line,
        col: func.span.col,
        arity: next_slot,
        ssa_blake3: ast_hash,
        nssa_source: nssa,
        abi_params,
        return_encoding,
    })
}

/// Convert every function (or one selected function) in a [`ScannedModule`], returning per-function
/// [`FunctionConversionStatus`] records without aborting on rejected functions.
pub fn lower_module_functions(
    module: &ScannedModule,
    only_fn: Option<&str>,
) -> Vec<FunctionConversionStatus> {
    let mut results = Vec::new();
    let mut seen = BTreeSet::new();
    for f in &module.functions {
        if let Some(target) = only_fn {
            if f.name != target {
                continue;
            }
        }
        if !seen.insert(f.name.clone()) {
            continue;
        }
        match lower_scanned_function(module, f) {
            Ok(lf) => results.push(FunctionConversionStatus::Converted {
                fn_name: lf.fn_name,
                line: lf.line,
                col: lf.col,
                arity: lf.arity,
                ssa_blake3: lf.ssa_blake3,
                nssa_source: lf.nssa_source,
                abi_params: lf.abi_params,
                return_encoding: Box::new(lf.return_encoding),
                compiled: None,
            }),
            Err(err) => results.push(FunctionConversionStatus::Rejected {
                fn_name: err.fn_name,
                line: err.line,
                col: err.col,
                code: err.code,
                reason: err.reason,
            }),
        }
    }
    results
}
