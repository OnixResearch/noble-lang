#![forbid(unsafe_code)]
//! Deterministic recursive-descent parser for the pure Rust subset,
//! propagating exact 1-based line/column spans and validating inline contract annotations.

use std::collections::BTreeSet;

use crate::ast::{
    AssignOp, BinOp, ContractAnnotations, RustExpr, RustFn, RustParam, RustPreDirective, RustStmt,
    RustType, SourceLang, SourceSpan, TranspileError, UnaryOp, UntrustedProofHint,
    MAX_NESTING_DEPTH,
};
use crate::lexer::{lex_rust_subset, lex_rust_subset_with_line_offset, Token, TokenKind};

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    nesting: usize,
    eof_fallback: Token,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        let eof_fallback = tokens.last().cloned().unwrap_or(Token {
            kind: TokenKind::Eof,
            span: SourceSpan::new(1, 1),
        });
        Self {
            tokens,
            pos: 0,
            nesting: 0,
            eof_fallback,
        }
    }

    fn peek(&self) -> &Token {
        self.tokens.get(self.pos).unwrap_or(&self.eof_fallback)
    }

    fn peek_offset(&self, offset: usize) -> &Token {
        let idx = self.pos.saturating_add(offset);
        self.tokens.get(idx).unwrap_or(&self.eof_fallback)
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos.saturating_add(1) < self.tokens.len() {
            self.pos = self.pos.saturating_add(1);
        }
        tok
    }

    fn expect(&mut self, expected: &TokenKind, label: &str) -> Result<Token, TranspileError> {
        let tok = self.peek().clone();
        if &tok.kind == expected {
            Ok(self.bump())
        } else {
            Err(TranspileError::with_span(
                "E_R2N_PARSE",
                tok.span,
                format!("expected {label}, got `{:?}`", tok.kind),
            ))
        }
    }

    fn expect_ident(&mut self, label: &str) -> Result<(String, SourceSpan), TranspileError> {
        let tok = self.bump();
        match tok.kind {
            TokenKind::Ident(name) => Ok((name, tok.span)),
            other => Err(TranspileError::with_span(
                "E_R2N_PARSE",
                tok.span,
                format!("expected {label} identifier, got `{other:?}`"),
            )),
        }
    }

    fn parse_type(&mut self) -> Result<RustType, TranspileError> {
        let tok = self.bump();
        match tok.kind {
            TokenKind::Star => {
                return Err(TranspileError::with_span(
                    "E_R2N_RAW_POINTER_FORBIDDEN",
                    tok.span,
                    "raw pointer types (`*const T` / `*mut T`) are forbidden in Noble SSA",
                )
                .with_hint("use safe bounded slices (`&[u8]` / `&mut [u8]`) with `@pre readable_const`"));
            }
            TokenKind::Amp => {
                let is_mut = if self.peek().kind == TokenKind::Mut {
                    self.bump();
                    true
                } else {
                    false
                };
                self.expect(&TokenKind::LBracket, "`[` in slice type")?;
                let (elem, espan) = self.expect_ident("slice element type")?;
                if elem != "u8" {
                    return Err(TranspileError::with_span(
                        "E_R2N_UNSUPPORTED",
                        espan,
                        format!(
                            "only `&[u8]` and `&mut [u8]` slices are supported, got `&[{elem}]`"
                        ),
                    ));
                }
                self.expect(&TokenKind::RBracket, "`]` in slice type")?;
                Ok(if is_mut {
                    RustType::MutSliceU8
                } else {
                    RustType::SliceU8
                })
            }
            TokenKind::Ident(name) => match name.as_str() {
                "u8" => Ok(RustType::U8),
                "u32" => Ok(RustType::U32),
                "u64" | "usize" => Ok(RustType::U64),
                "i64" => Ok(RustType::I64),
                "bool" => Ok(RustType::Bool),
                other => Err(TranspileError::with_span(
                    "E_R2N_UNSUPPORTED",
                    tok.span,
                    format!("unsupported Rust-subset type `{other}`"),
                )),
            },
            other => Err(TranspileError::with_span(
                "E_R2N_PARSE",
                tok.span,
                format!("expected type, got `{other:?}`"),
            )),
        }
    }

    fn parse_fn(
        &mut self,
        pre_directives: Vec<RustPreDirective>,
        contracts: ContractAnnotations,
        proof_hints: Vec<UntrustedProofHint>,
    ) -> Result<RustFn, TranspileError> {
        if self.peek().kind == TokenKind::Pub {
            self.bump();
        }
        let fn_tok = self.expect(&TokenKind::Fn, "`fn`")?;
        let (name, _) = self.expect_ident("function name")?;
        self.expect(&TokenKind::LParen, "`(`")?;

        let mut params = Vec::new();
        while self.peek().kind != TokenKind::RParen {
            if params.len() >= 4 {
                return Err(TranspileError::with_span(
                    "E_R2N_UNSUPPORTED",
                    self.peek().span,
                    "System V Noble SSA ABI supports at most 4 parameters",
                ));
            }
            let (pname, pspan) = self.expect_ident("parameter name")?;
            self.expect(&TokenKind::Colon, "`:` in parameter")?;
            let ty = self.parse_type()?;
            params.push(RustParam {
                name: pname,
                ty,
                line: pspan.line,
                column: pspan.column,
            });
            if self.peek().kind == TokenKind::Comma {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "`)`")?;
        self.expect(&TokenKind::Arrow, "`->`")?;
        let ret_ty = self.parse_type()?;
        if ret_ty != RustType::I64 && ret_ty != RustType::U64 {
            return Err(TranspileError::with_span(
                "E_R2N_UNSUPPORTED",
                fn_tok.span,
                format!("function return type must be `i64` or `u64`, got `{ret_ty:?}`"),
            ));
        }
        let body = self.parse_block()?;
        if self.peek().kind != TokenKind::Eof {
            let extra = self.peek();
            return Err(TranspileError::with_span(
                "E_R2N_TRAILING_SOURCE",
                extra.span,
                format!("unexpected trailing token `{:?}` after function", extra.kind),
            ));
        }

        let func = RustFn {
            source_lang: SourceLang::Rust,
            pre_directives,
            contracts,
            proof_hints,
            name,
            params,
            ret_ty,
            body,
            line: fn_tok.span.line,
            column: fn_tok.span.column,
        };
        validate_contracts(&func)?;
        Ok(func)
    }

    fn parse_block(&mut self) -> Result<Vec<RustStmt>, TranspileError> {
        if self.nesting >= MAX_NESTING_DEPTH {
            return Err(TranspileError::with_span(
                "E_R2N_NESTING_TOO_DEEP",
                self.peek().span,
                format!("nesting depth exceeds maximum {MAX_NESTING_DEPTH}"),
            ));
        }
        self.expect(&TokenKind::LBrace, "`{`")?;
        self.nesting = self.nesting.saturating_add(1);
        let mut stmts = Vec::new();
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            let stmt = self.parse_stmt()?;
            stmts.push(stmt);
        }
        self.nesting = self.nesting.saturating_sub(1);
        self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Result<RustStmt, TranspileError> {
        match self.peek().kind.clone() {
            TokenKind::Let => self.parse_let(),
            TokenKind::If => self.parse_if(),
            TokenKind::For => self.parse_for(),
            TokenKind::While | TokenKind::Loop => {
                let tok = self.bump();
                Err(TranspileError::with_span(
                    "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                    tok.span,
                    "unbounded `while` / `loop` constructs are forbidden in Noble SSA; use bounded `for i in 0..N`",
                ))
            }
            TokenKind::Unsafe => {
                let tok = self.bump();
                Err(TranspileError::with_span(
                    "E_R2N_UNSAFE_FORBIDDEN",
                    tok.span,
                    "`unsafe` blocks are forbidden in the safe Rust-to-NSSA lifter",
                ))
            }
            TokenKind::Goto => {
                let tok = self.bump();
                Err(TranspileError::with_span(
                    "E_R2N_UNSUPPORTED",
                    tok.span,
                    "`goto` is forbidden in structured Noble SSA",
                ))
            }
            TokenKind::Break => {
                let tok = self.bump();
                self.expect(&TokenKind::Semi, "`;` after `break`")?;
                Ok(RustStmt::Break { span: tok.span })
            }
            TokenKind::Return => {
                let tok = self.bump();
                let value = self.parse_expr()?;
                self.expect(&TokenKind::Semi, "`;` after `return`")?;
                Ok(RustStmt::Return {
                    value,
                    span: tok.span,
                })
            }
            TokenKind::Ident(name) => {
                let span = self.peek().span;
                match self.peek_offset(1).kind {
                    TokenKind::LBracket => {
                        self.bump(); // ident
                        self.bump(); // [
                        let idx = self.parse_expr()?;
                        self.expect(&TokenKind::RBracket, "`]`")?;
                        self.expect(&TokenKind::Eq, "`=`")?;
                        let value = self.parse_expr()?;
                        self.expect(&TokenKind::Semi, "`;`")?;
                        Ok(RustStmt::IndexAssign {
                            buf: name,
                            idx,
                            value,
                            span,
                        })
                    }
                    TokenKind::LParen => {
                        self.bump(); // ident
                        self.bump(); // (
                        let args = self.parse_arg_list()?;
                        self.expect(&TokenKind::Semi, "`;`")?;
                        Ok(RustStmt::HelperStmt { name, args, span })
                    }
                    TokenKind::Eq
                    | TokenKind::PlusEq
                    | TokenKind::MinusEq
                    | TokenKind::PipeEq
                    | TokenKind::AmpEq
                    | TokenKind::CaretEq => {
                        self.bump(); // ident
                        let op_tok = self.bump();
                        let op = match op_tok.kind {
                            TokenKind::Eq => AssignOp::Assign,
                            TokenKind::PlusEq => AssignOp::AddAssign,
                            TokenKind::MinusEq => AssignOp::SubAssign,
                            TokenKind::PipeEq => AssignOp::BitOrAssign,
                            TokenKind::AmpEq => AssignOp::BitAndAssign,
                            TokenKind::CaretEq => AssignOp::BitXorAssign,
                            other => {
                                return Err(TranspileError::with_span(
                                    "E_R2N_PARSE",
                                    op_tok.span,
                                    format!("unexpected assignment operator `{other:?}`"),
                                ));
                            }
                        };
                        let value = self.parse_expr()?;
                        self.expect(&TokenKind::Semi, "`;`")?;
                        Ok(RustStmt::Assign {
                            name,
                            op,
                            value,
                            span,
                        })
                    }
                    _ => {
                        let expr = self.parse_expr()?;
                        if self.peek().kind == TokenKind::RBrace {
                            Ok(RustStmt::Return { value: expr, span })
                        } else {
                            Err(TranspileError::with_span(
                                "E_R2N_PARSE",
                                self.peek().span,
                                format!("unexpected statement starting with `{name}`"),
                            ))
                        }
                    }
                }
            }
            _ => {
                let span = self.peek().span;
                let expr = self.parse_expr()?;
                if self.peek().kind == TokenKind::RBrace {
                    Ok(RustStmt::Return { value: expr, span })
                } else {
                    Err(TranspileError::with_span(
                        "E_R2N_PARSE",
                        self.peek().span,
                        "expected statement or terminal return expression",
                    ))
                }
            }
        }
    }

    fn parse_let(&mut self) -> Result<RustStmt, TranspileError> {
        let tok = self.expect(&TokenKind::Let, "`let`")?;
        let mutable = if self.peek().kind == TokenKind::Mut {
            self.bump();
            true
        } else {
            false
        };
        let (name, _) = self.expect_ident("variable name")?;
        let ty = if self.peek().kind == TokenKind::Colon {
            self.bump();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(&TokenKind::Eq, "`=` in `let`")?;
        let init = self.parse_expr()?;
        self.expect(&TokenKind::Semi, "`;` after `let`")?;
        Ok(RustStmt::Let {
            name,
            mutable,
            ty,
            init,
            span: tok.span,
        })
    }

    fn parse_if(&mut self) -> Result<RustStmt, TranspileError> {
        let tok = self.expect(&TokenKind::If, "`if`")?;
        let cond = self.parse_expr()?;
        // Recognize `if cond { break; }` directly as `BreakIf`
        if self.peek().kind == TokenKind::LBrace
            && self.peek_offset(1).kind == TokenKind::Break
            && self.peek_offset(2).kind == TokenKind::Semi
            && self.peek_offset(3).kind == TokenKind::RBrace
            && self.peek_offset(4).kind != TokenKind::Else
        {
            self.bump(); // {
            self.bump(); // break
            self.bump(); // ;
            self.bump(); // }
            return Ok(RustStmt::BreakIf {
                cond,
                span: tok.span,
            });
        }
        let then_body = self.parse_block()?;
        let else_body = if self.peek().kind == TokenKind::Else {
            self.bump();
            if self.peek().kind == TokenKind::If {
                vec![self.parse_if()?]
            } else {
                self.parse_block()?
            }
        } else {
            Vec::new()
        };
        Ok(RustStmt::If {
            cond,
            then_body,
            else_body,
            span: tok.span,
        })
    }

    fn parse_for(&mut self) -> Result<RustStmt, TranspileError> {
        let tok = self.expect(&TokenKind::For, "`for`")?;
        let (iter, _) = self.expect_ident("loop variable")?;
        self.expect(&TokenKind::In, "`in`")?;
        let start_tok = self.bump();
        match start_tok.kind {
            TokenKind::IntLit {
                val: 0,
                signed: _,
                ty: _,
            } => {}
            other => {
                return Err(TranspileError::with_span(
                    "E_R2N_UNSUPPORTED",
                    start_tok.span,
                    format!("`for` loop range must start at `0..N`, got `{other:?}`"),
                ));
            }
        }
        self.expect(&TokenKind::DotDot, "`..` in `for` range")?;
        let end = self.parse_expr()?;
        let body = self.parse_block()?;
        Ok(RustStmt::ForRange {
            iter,
            iter_ty: None,
            end,
            body,
            span: tok.span,
        })
    }

    fn parse_arg_list(&mut self) -> Result<Vec<RustExpr>, TranspileError> {
        let mut args = Vec::new();
        while self.peek().kind != TokenKind::RParen {
            args.push(self.parse_expr()?);
            if self.peek().kind == TokenKind::Comma {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "`)`")?;
        Ok(args)
    }

    fn parse_expr(&mut self) -> Result<RustExpr, TranspileError> {
        self.parse_log_or()
    }

    fn parse_log_or(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_log_and()?;
        while self.peek().kind == TokenKind::PipePipe {
            let span = self.bump().span;
            let rhs = self.parse_log_and()?;
            lhs = RustExpr::Binary {
                op: BinOp::LogOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_log_and(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_cmp()?;
        while self.peek().kind == TokenKind::AmpAmp {
            let span = self.bump().span;
            let rhs = self.parse_cmp()?;
            lhs = RustExpr::Binary {
                op: BinOp::LogAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_bitor()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::EqEq => BinOp::Eq,
                TokenKind::BangEq => BinOp::Ne,
                TokenKind::Lt => BinOp::Lt,
                TokenKind::Le => BinOp::Le,
                TokenKind::Gt => BinOp::Gt,
                TokenKind::Ge => BinOp::Ge,
                _ => break,
            };
            let span = self.bump().span;
            let rhs = self.parse_bitor()?;
            lhs = RustExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_bitxor()?;
        while self.peek().kind == TokenKind::Pipe {
            let span = self.bump().span;
            let rhs = self.parse_bitxor()?;
            lhs = RustExpr::Binary {
                op: BinOp::BitOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_bitand()?;
        while self.peek().kind == TokenKind::Caret {
            let span = self.bump().span;
            let rhs = self.parse_bitand()?;
            lhs = RustExpr::Binary {
                op: BinOp::BitXor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_shift()?;
        while self.peek().kind == TokenKind::Amp {
            let span = self.bump().span;
            let rhs = self.parse_shift()?;
            lhs = RustExpr::Binary {
                op: BinOp::BitAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Shl => BinOp::Shl,
                TokenKind::Shr => BinOp::Shr,
                _ => break,
            };
            let span = self.bump().span;
            let rhs = self.parse_add()?;
            lhs = RustExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            let span = self.bump().span;
            let rhs = self.parse_mul()?;
            lhs = RustExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_cast()?;
        while self.peek().kind == TokenKind::Star {
            let span = self.bump().span;
            let rhs = self.parse_cast()?;
            lhs = RustExpr::Binary {
                op: BinOp::Mul,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<RustExpr, TranspileError> {
        let mut expr = self.parse_unary()?;
        while self.peek().kind == TokenKind::As {
            let span = self.bump().span;
            let ty = self.parse_type()?;
            expr = RustExpr::Cast {
                expr: Box::new(expr),
                ty,
                span,
            };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<RustExpr, TranspileError> {
        match self.peek().kind {
            TokenKind::Minus => {
                let span = self.bump().span;
                let expr = self.parse_unary()?;
                Ok(RustExpr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(expr),
                    span,
                })
            }
            TokenKind::Bang => {
                let span = self.bump().span;
                let expr = self.parse_unary()?;
                Ok(RustExpr::Unary {
                    op: UnaryOp::RustNot,
                    expr: Box::new(expr),
                    span,
                })
            }
            TokenKind::Tilde => {
                let span = self.bump().span;
                let expr = self.parse_unary()?;
                Ok(RustExpr::Unary {
                    op: UnaryOp::BitNot,
                    expr: Box::new(expr),
                    span,
                })
            }
            TokenKind::Star | TokenKind::Amp => {
                let tok = self.bump();
                Err(TranspileError::with_span(
                    "E_R2N_RAW_POINTER_FORBIDDEN",
                    tok.span,
                    "raw pointer dereference (`*`) and address-of (`&`) expressions are forbidden in Noble SSA",
                ))
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<RustExpr, TranspileError> {
        let mut expr = self.parse_primary()?;
        while self.peek().kind == TokenKind::Dot {
            let span = self.bump().span;
            let (method, mspan) = self.expect_ident("method name")?;
            self.expect(&TokenKind::LParen, "`(` after method name")?;
            let mut args = self.parse_arg_list()?;
            if method == "wrapping_neg" {
                if !args.is_empty() {
                    return Err(TranspileError::with_span(
                        "E_R2N_PARSE",
                        mspan,
                        format!("method `.wrapping_neg` expects 0 arguments, got {}", args.len()),
                    ));
                }
                expr = RustExpr::Binary {
                    op: BinOp::WrappingSub,
                    lhs: Box::new(RustExpr::IntLit {
                        val: 0,
                        signed: false,
                        ty: None,
                        span: mspan,
                    }),
                    rhs: Box::new(expr),
                    span,
                };
                continue;
            }
            let op = match method.as_str() {
                "wrapping_add" => BinOp::WrappingAdd,
                "wrapping_sub" => BinOp::WrappingSub,
                "wrapping_mul" => BinOp::WrappingMul,
                "rotate_left" => BinOp::RotateLeft,
                "rotate_right" => BinOp::RotateRight,
                "rotate_left_u32" => BinOp::Rotl32,
                "rotate_right_u32" => BinOp::Rotr32,
                other => {
                    return Err(TranspileError::with_span(
                        "E_R2N_UNSUPPORTED",
                        mspan,
                        format!(
                            "unsupported method `.{other}(...)` (supported: wrapping_add, wrapping_sub, wrapping_mul, wrapping_neg, rotate_left, rotate_right, rotate_left_u32, rotate_right_u32)"
                        ),
                    ));
                }
            };
            if args.len() != 1 {
                return Err(TranspileError::with_span(
                    "E_R2N_PARSE",
                    mspan,
                    format!("method `.{method}` expects 1 argument, got {}", args.len()),
                ));
            }
            let rhs = args.remove(0);
            expr = RustExpr::Binary {
                op,
                lhs: Box::new(expr),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<RustExpr, TranspileError> {
        let tok = self.bump();
        match tok.kind {
            TokenKind::IntLit { val, signed, ty } => Ok(RustExpr::IntLit {
                val,
                signed,
                ty,
                span: tok.span,
            }),
            TokenKind::True => Ok(RustExpr::BoolLit {
                val: true,
                span: tok.span,
            }),
            TokenKind::False => Ok(RustExpr::BoolLit {
                val: false,
                span: tok.span,
            }),
            TokenKind::LParen => {
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                Ok(inner)
            }
            TokenKind::Ident(name) => {
                if self.peek().kind == TokenKind::LBracket {
                    self.bump();
                    let idx = self.parse_expr()?;
                    self.expect(&TokenKind::RBracket, "`]`")?;
                    Ok(RustExpr::Index {
                        buf: name,
                        idx: Box::new(idx),
                        span: tok.span,
                    })
                } else if self.peek().kind == TokenKind::LParen {
                    self.bump();
                    let mut args = self.parse_arg_list()?;
                    match name.as_str() {
                        "rotl32" | "rotr32" | "rotl64" | "rotr64" => {
                            if args.len() != 2 {
                                return Err(TranspileError::with_span(
                                    "E_R2N_PARSE",
                                    tok.span,
                                    format!("`{name}` expects 2 arguments (val, shift), got {}", args.len()),
                                ));
                            }
                            let rhs = args.remove(1);
                            let lhs = args.remove(0);
                            let op = match name.as_str() {
                                "rotl32" => BinOp::Rotl32,
                                "rotr32" => BinOp::Rotr32,
                                "rotl64" => BinOp::Rotl64,
                                _ => BinOp::Rotr64,
                            };
                            Ok(RustExpr::Binary {
                                op,
                                lhs: Box::new(lhs),
                                rhs: Box::new(rhs),
                                span: tok.span,
                            })
                        }
                        "bitnot" => {
                            if args.len() != 1 {
                                return Err(TranspileError::with_span(
                                    "E_R2N_PARSE",
                                    tok.span,
                                    format!("`bitnot` expects 1 argument, got {}", args.len()),
                                ));
                            }
                            Ok(RustExpr::Unary {
                                op: UnaryOp::BitNot,
                                expr: Box::new(args.remove(0)),
                                span: tok.span,
                            })
                        }
                        _ => Ok(RustExpr::HelperCall {
                            name,
                            args,
                            span: tok.span,
                        }),
                    }
                } else {
                    Ok(RustExpr::Var {
                        name,
                        span: tok.span,
                    })
                }
            }
            TokenKind::If => {
                if self.nesting >= MAX_NESTING_DEPTH {
                    return Err(TranspileError::with_span(
                        "E_R2N_NESTING_LIMIT",
                        tok.span,
                        format!("expression nesting depth exceeds limit {MAX_NESTING_DEPTH}"),
                    ));
                }
                self.nesting = self.nesting.saturating_add(1);
                let res = (|| -> Result<RustExpr, TranspileError> {
                    let cond = self.parse_expr()?;
                    self.expect(&TokenKind::LBrace, "`{` after `if` expression condition")?;
                    let then_expr = self.parse_expr()?;
                    self.expect(&TokenKind::RBrace, "`}` closing `if` expression branch")?;
                    self.expect(&TokenKind::Else, "`else` in `if` expression")?;
                    let else_expr = if self.peek().kind == TokenKind::If {
                        self.parse_primary()?
                    } else {
                        self.expect(&TokenKind::LBrace, "`{` after `else` in `if` expression")?;
                        let e = self.parse_expr()?;
                        self.expect(&TokenKind::RBrace, "`}` closing `else` expression branch")?;
                        e
                    };
                    Ok(RustExpr::IfExpr {
                        cond: Box::new(cond),
                        then_expr: Box::new(then_expr),
                        else_expr: Box::new(else_expr),
                        span: tok.span,
                    })
                })();
                self.nesting = self.nesting.saturating_sub(1);
                res
            }
            other => Err(TranspileError::with_span(
                "E_R2N_PARSE",
                tok.span,
                format!("unexpected token `{other:?}` in expression"),
            )),
        }
    }
}

fn parse_contract_u64(raw: &str, span: SourceSpan, label: &str) -> Result<u64, TranspileError> {
    let clean = raw.trim().replace('_', "");
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| {
            TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                format!("invalid hex {label} `{raw}`: {e}"),
            )
        })
    } else {
        clean.parse::<u64>().map_err(|e| {
            TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                format!("invalid integer {label} `{raw}`: {e}"),
            )
        })
    }
}

fn validate_clause_expr(expr: &str, span: SourceSpan, kind: &str) -> Result<(), TranspileError> {
    // Parse the clause with our own expression parser so malformed `@post`/`@inv` fails
    // immediately with precise source-span diagnostics.
    let lexed = lex_rust_subset(expr).map_err(|err| {
        TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            format!("invalid `{kind}` expression `{expr}`: {}", err.message),
        )
    })?;
    let mut parser = Parser::new(lexed.tokens);
    let _parsed = parser.parse_expr().map_err(|err| {
        TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            format!("invalid `{kind}` expression `{expr}`: {}", err.message),
        )
    })?;
    if parser.peek().kind != TokenKind::Eof {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            format!(
                "trailing tokens in `{kind}` expression `{expr}` near `{:?}`",
                parser.peek().kind
            ),
        ));
    }
    Ok(())
}

pub fn parse_contract_expr(expr: &str, span: SourceSpan) -> Result<RustExpr, TranspileError> {
    let lexed = lex_rust_subset(expr).map_err(|err| {
        TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            format!("invalid contract expression `{expr}`: {}", err.message),
        )
    })?;
    let mut parser = Parser::new(lexed.tokens);
    let parsed = parser.parse_expr().map_err(|err| {
        TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            format!("invalid contract expression `{expr}`: {}", err.message),
        )
    })?;
    if parser.peek().kind != TokenKind::Eof {
        return Err(TranspileError::with_span(
            "E_R2N_CONTRACT_SYNTAX",
            span,
            format!("trailing tokens in contract expression `{expr}`"),
        ));
    }
    Ok(parsed)
}

fn check_no_recursion_expr(fn_name: &str, expr: &RustExpr) -> Result<(), TranspileError> {
    match expr {
        RustExpr::HelperCall { name, args, span } => {
            if name == fn_name {
                return Err(TranspileError::with_span(
                    "E_R2N_RECURSION_FORBIDDEN",
                    *span,
                    format!("recursive call to `{fn_name}` is forbidden in Noble SSA (use bounded loops)"),
                ));
            }
            for a in args {
                check_no_recursion_expr(fn_name, a)?;
            }
            Ok(())
        }
        RustExpr::Unary { op: _, expr, span: _ } | RustExpr::Cast { expr, ty: _, span: _ } => {
            check_no_recursion_expr(fn_name, expr)
        }
        RustExpr::Binary { op: _, lhs, rhs, span: _ } => {
            check_no_recursion_expr(fn_name, lhs)?;
            check_no_recursion_expr(fn_name, rhs)
        }
        RustExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
            span: _,
        } => {
            check_no_recursion_expr(fn_name, cond)?;
            check_no_recursion_expr(fn_name, then_expr)?;
            check_no_recursion_expr(fn_name, else_expr)
        }
        RustExpr::Index { buf: _, idx, span: _ } => check_no_recursion_expr(fn_name, idx),
        RustExpr::IntLit { .. } | RustExpr::BoolLit { .. } | RustExpr::Var { .. } => Ok(()),
    }
}

fn check_no_recursion_stmts(fn_name: &str, stmts: &[RustStmt]) -> Result<(), TranspileError> {
    for stmt in stmts {
        match stmt {
            RustStmt::Let { name: _, mutable: _, ty: _, init, span: _ } => {
                check_no_recursion_expr(fn_name, init)?;
            }
            RustStmt::Assign { name: _, op: _, value, span: _ } => {
                check_no_recursion_expr(fn_name, value)?;
            }
            RustStmt::IndexAssign { buf: _, idx, value, span: _ } => {
                check_no_recursion_expr(fn_name, idx)?;
                check_no_recursion_expr(fn_name, value)?;
            }
            RustStmt::HelperStmt { name, args, span } => {
                if name == fn_name {
                    return Err(TranspileError::with_span(
                        "E_R2N_RECURSION_FORBIDDEN",
                        *span,
                        format!("recursive call to `{fn_name}` is forbidden in Noble SSA"),
                    ));
                }
                for a in args {
                    check_no_recursion_expr(fn_name, a)?;
                }
            }
            RustStmt::If { cond, then_body, else_body, span: _ } => {
                check_no_recursion_expr(fn_name, cond)?;
                check_no_recursion_stmts(fn_name, then_body)?;
                check_no_recursion_stmts(fn_name, else_body)?;
            }
            RustStmt::ForRange {
                iter: _,
                iter_ty: _,
                end,
                body,
                span: _,
            } => {
                check_no_recursion_expr(fn_name, end)?;
                check_no_recursion_stmts(fn_name, body)?;
            }
            RustStmt::BreakIf { cond, span: _ } => check_no_recursion_expr(fn_name, cond)?,
            RustStmt::Return { value, span: _ } => check_no_recursion_expr(fn_name, value)?,
            RustStmt::Break { span: _ } => {}
        }
    }
    Ok(())
}

pub(crate) fn validate_contracts(func: &RustFn) -> Result<(), TranspileError> {
    check_no_recursion_stmts(&func.name, &func.body)?;
    for req in &func.contracts.requires {
        validate_clause_expr(&req.expr, req.span, "@requires")?;
    }
    let param_names: BTreeSet<&str> = func.params.iter().map(|p| p.name.as_str()).collect();
    let param_count = func.params.len();

    for pre in &func.contracts.pre {
        let span = pre.span();
        let toks: Vec<&str> = pre.raw_directive.split_whitespace().collect();
        let Some(&kind) = toks.first() else {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_SYNTAX",
                span,
                "empty `@pre` directive",
            ));
        };
        match kind {
            "readable_const" | "writable_const" => {
                if toks.len() != 3 {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_SYNTAX",
                        span,
                        format!("expected `@pre {kind} <arg_idx> <bytes>`"),
                    ));
                }
                let arg_idx = parse_contract_u64(toks[1], span, "arg index")?;
                let bytes = parse_contract_u64(toks[2], span, "byte extent")?;
                if arg_idx as usize >= param_count {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_ARG_OOB",
                        span,
                        format!(
                            "`@pre {kind}` references arg index {arg_idx}, but `{}` has only {param_count} parameter(s)",
                            func.name
                        ),
                    ));
                }
                if !func.params[arg_idx as usize].ty.is_buf() {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_TYPE",
                        span,
                        format!(
                            "`@pre {kind}` arg {arg_idx} (`{}`) must be a slice parameter",
                            func.params[arg_idx as usize].name
                        ),
                    ));
                }
                if kind == "writable_const" && func.params[arg_idx as usize].ty != RustType::MutSliceU8 {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_TYPE",
                        span,
                        format!(
                            "`@pre writable_const` arg {arg_idx} (`{}`) must be `&mut [u8]`",
                            func.params[arg_idx as usize].name
                        ),
                    ));
                }
                if bytes >= (1u64 << 62) {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_SYNTAX",
                        span,
                        format!("`@pre {kind}` byte extent {bytes} must be < 2^62"),
                    ));
                }
            }
            "readable_slice" => {
                if toks.len() != 4 {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_SYNTAX",
                        span,
                        "expected `@pre readable_slice <ptr_arg> <len_arg> <max_len>`",
                    ));
                }
                let ptr_arg = parse_contract_u64(toks[1], span, "ptr_arg")? as usize;
                let len_arg = parse_contract_u64(toks[2], span, "len_arg")? as usize;
                let max_len = parse_contract_u64(toks[3], span, "max_len")?;
                if ptr_arg >= param_count || len_arg >= param_count {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_ARG_OOB",
                        span,
                        format!(
                            "`@pre readable_slice` references out-of-range parameter index (arity={param_count})"
                        ),
                    ));
                }
                if !func.params[ptr_arg].ty.is_buf() || func.params[len_arg].ty.is_buf() {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_TYPE",
                        span,
                        "`@pre readable_slice` requires a slice ptr_arg and scalar len_arg",
                    ));
                }
                if max_len >= (1u64 << 62) {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_SYNTAX",
                        span,
                        format!("readable_slice max_len {max_len} must be < 2^62"),
                    ));
                }
            }
            "arg_bounds" | "arg_bound" => {
                if toks.len() != 4 {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_SYNTAX",
                        span,
                        "expected `@pre arg_bounds <arg_idx> <lo> <hi>`",
                    ));
                }
                let arg_idx = parse_contract_u64(toks[1], span, "arg_idx")? as usize;
                let lo = parse_contract_u64(toks[2], span, "lo")?;
                let hi = parse_contract_u64(toks[3], span, "hi")?;
                if arg_idx >= param_count {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_ARG_OOB",
                        span,
                        format!(
                            "`@pre arg_bounds` references arg index {arg_idx} (arity={param_count})"
                        ),
                    ));
                }
                if lo > hi {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_SYNTAX",
                        span,
                        format!("`@pre arg_bounds` lower bound {lo} exceeds upper bound {hi}"),
                    ));
                }
            }
            "writable_table" => {
                if toks.len() != 5 {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_SYNTAX",
                        span,
                        "expected `@pre writable_table <ptr_arg> <cap_arg> <stride> <max_cap>`",
                    ));
                }
                let ptr_arg = parse_contract_u64(toks[1], span, "ptr_arg")? as usize;
                let cap_arg = parse_contract_u64(toks[2], span, "cap_arg")? as usize;
                if ptr_arg >= param_count || cap_arg >= param_count {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_ARG_OOB",
                        span,
                        format!(
                            "`@pre writable_table` references out-of-range parameter index (arity={param_count})"
                        ),
                    ));
                }
            }
            "has_world_token" => {
                if toks.len() != 2 || (toks[1] != "true" && toks[1] != "false") {
                    return Err(TranspileError::with_span(
                        "E_R2N_CONTRACT_SYNTAX",
                        span,
                        "expected `@pre has_world_token <true|false>`",
                    ));
                }
            }
            other => {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_SYNTAX",
                    span,
                    format!("unsupported `@pre` directive `{other}`"),
                ));
            }
        }
    }

    for post in &func.contracts.post {
        validate_clause_expr(&post.expr, post.span, "@post")?;
    }
    for inv in &func.contracts.inv {
        validate_clause_expr(&inv.expr, inv.span, "@inv")?;
    }

    if let Some(ct) = &func.contracts.ct {
        let mut pub_set = BTreeSet::new();
        for p in &ct.public_params {
            if !param_names.contains(p.as_str()) {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_UNKNOWN_PARAM",
                    ct.span,
                    format!(
                        "`@ct public(...)` references undeclared parameter `{p}` of `{}`",
                        func.name
                    ),
                ));
            }
            pub_set.insert(p.as_str());
        }
        for s in &ct.secret_params {
            if !param_names.contains(s.as_str()) {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_UNKNOWN_PARAM",
                    ct.span,
                    format!(
                        "`@ct secret(...)` references undeclared parameter `{s}` of `{}`",
                        func.name
                    ),
                ));
            }
            if pub_set.contains(s.as_str()) {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_CT_OVERLAP",
                    ct.span,
                    format!(
                        "parameter `{s}` cannot appear in both `@ct public(...)` and `secret(...)`"
                    ),
                ));
            }
        }
    }

    Ok(())
}

pub fn parse_rust_subset(src: &str) -> Result<RustFn, TranspileError> {
    parse_rust_subset_with_line_offset(src, 1)
}

pub fn parse_rust_subset_with_line_offset(
    src: &str,
    start_line: usize,
) -> Result<RustFn, TranspileError> {
    let lexed = lex_rust_subset_with_line_offset(src, start_line)?;
    let mut parser = Parser::new(lexed.tokens);
    parser.parse_fn(lexed.pre_directives, lexed.contracts, lexed.proof_hints)
}
