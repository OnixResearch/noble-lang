#![forbid(unsafe_code)]
//! Safe Bounded C-Subset -> [`RustFn`] -> Canonical Noble SSA (`.nssa`) Lifter.
//!
//! Lifts deterministic bounded C functions (`int64_t` / `uint64_t` / `const uint8_t *` / `uint8_t *`,
//! bounded `for (uint64_t i = 0; i < N; i++)` loops, `if`/`else`, slice indexing `buf[i]`,
//! bitwise crypto/parser helpers `~`, `rotl32`/`rotr32`/`rotl64`/`rotr64`, `read_u*_le/be`,
//! and `@requires`/`@ensures`/`@invariant`/`@pre`/`@ct` comments) into the exact same typed
//! [`RustFn`] IR, pre-checker, and TCB `noble-ssa-ast` verifier.
//!
//! Fails closed on unsafe/unverified constructs:
//! - Raw pointer arithmetic / dereference (`*p`, `&x`, `p + 1`, `void *`, `uint8_t **`) -> `E_R2N_RAW_POINTER_FORBIDDEN`
//! - Unbounded loops (`while`, `for (;;)`, missing upper bound, non-unit step) -> `E_R2N_UNBOUNDED_LOOP_FORBIDDEN`
//! - Recursion -> `E_R2N_RECURSION_FORBIDDEN`
//! - `goto` / dynamic allocation (`malloc`/`free`/`alloca`) -> `E_R2N_UNSUPPORTED`

use crate::ast::{
    AssignOp, BinOp, ContractAnnotations, LoweringDialect, RustExpr, RustFn, RustParam,
    RustPreDirective, RustStmt, RustType, SourceLang, SourceSpan, TranspileError, TranspileOutput,
    UnaryOp, UntrustedProofHint, VarType, MAX_NESTING_DEPTH,
};
use crate::lexer::{lex_rust_subset, lex_rust_subset_with_line_offset, Token, TokenKind};
use crate::lower::{
    lower_parsed_fn_to_nssa_with_dialect, transpile_rust_to_nssa_with_dialect,
};
use crate::parser::validate_contracts;

struct CParser {
    tokens: Vec<Token>,
    pos: usize,
    nesting: usize,
    eof_fallback: Token,
    buf_params: Vec<String>,
}

impl CParser {
    fn new(tokens: Vec<Token>) -> Self {
        let eof_fallback = tokens.last().cloned().unwrap_or(Token {
            kind: TokenKind::Eof,
            span: SourceSpan::new(1, 1),
            start_byte: 0,
            end_byte: 0,
        });
        Self {
            tokens,
            pos: 0,
            nesting: 0,
            eof_fallback,
            buf_params: Vec::new(),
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

    fn is_c_type_start(&self, offset: usize) -> bool {
        match &self.peek_offset(offset).kind {
            TokenKind::Const => true,
            TokenKind::Ident(s) => matches!(
                s.as_str(),
                "uint8_t" | "uint32_t" | "uint64_t" | "int64_t" | "size_t" | "bool" | "void" | "char"
            ),
            _ => false,
        }
    }

    fn parse_c_type(&mut self, allow_slice_ptr: bool) -> Result<(RustType, bool), TranspileError> {
        let is_const = if self.peek().kind == TokenKind::Const {
            self.bump();
            true
        } else {
            false
        };
        let tok = self.bump();
        let base_name = match tok.kind {
            TokenKind::Ident(name) => name,
            other => {
                return Err(TranspileError::with_span(
                    "E_R2N_PARSE",
                    tok.span,
                    format!("expected C type name, got `{other:?}`"),
                ));
            }
        };

        if self.peek().kind == TokenKind::Star {
            let star_span = self.bump().span;
            if self.peek().kind == TokenKind::Star {
                return Err(TranspileError::with_span(
                    "E_R2N_RAW_POINTER_FORBIDDEN",
                    star_span,
                    "multi-level raw pointers (`**`) are forbidden in Noble SSA",
                ));
            }
            if !allow_slice_ptr || base_name != "uint8_t" {
                return Err(TranspileError::with_span(
                    "E_R2N_RAW_POINTER_FORBIDDEN",
                    star_span,
                    format!(
                        "raw pointer type `{base_name} *` is forbidden; only bounded parameter slices `const uint8_t *` / `uint8_t *` are permitted"
                    ),
                ));
            }
            let ty = if is_const {
                RustType::SliceU8
            } else {
                RustType::MutSliceU8
            };
            return Ok((ty, is_const));
        }

        let ty = match base_name.as_str() {
            "uint8_t" => RustType::U8,
            "uint32_t" => RustType::U32,
            "uint64_t" | "size_t" => RustType::U64,
            "int64_t" => RustType::I64,
            "bool" => RustType::Bool,
            other => {
                return Err(TranspileError::with_span(
                    "E_R2N_UNSUPPORTED",
                    tok.span,
                    format!("unsupported C-subset type `{other}`"),
                ));
            }
        };
        Ok((ty, is_const))
    }

    fn parse_fn(
        &mut self,
        pre_directives: Vec<RustPreDirective>,
        contracts: ContractAnnotations,
        proof_hints: Vec<UntrustedProofHint>,
    ) -> Result<RustFn, TranspileError> {
        // Skip optional `static` / `inline` storage qualifiers
        while let TokenKind::Ident(ref q) = self.peek().kind {
            if q == "static" || q == "inline" {
                self.bump();
            } else {
                break;
            }
        }
        let fn_span = self.peek().span;
        let (ret_ty, _) = self.parse_c_type(false)?;
        if ret_ty != RustType::I64 && ret_ty != RustType::U64 {
            return Err(TranspileError::with_span(
                "E_R2N_UNSUPPORTED",
                fn_span,
                format!("C-subset return type must be `int64_t` or `uint64_t`, got `{ret_ty:?}`"),
            ));
        }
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
            let (ty, _) = self.parse_c_type(true)?;
            let (pname, pspan) = self.expect_ident("parameter name")?;
            if ty.is_buf() {
                self.buf_params.push(pname.clone());
            }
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
        let body = self.parse_block()?;
        if self.peek().kind != TokenKind::Eof {
            let extra = self.peek();
            return Err(TranspileError::with_span(
                "E_R2N_TRAILING_SOURCE",
                extra.span,
                format!("unexpected trailing token `{:?}` after C function", extra.kind),
            ));
        }

        let func = RustFn {
            source_lang: SourceLang::C,
            structs: Vec::new(),
            pre_directives,
            contracts,
            proof_hints,
            name,
            params,
            ret_ty,
            body,
            line: fn_span.line,
            column: fn_span.column,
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
            stmts.push(self.parse_stmt()?);
        }
        self.nesting = self.nesting.saturating_sub(1);
        self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Result<RustStmt, TranspileError> {
        match self.peek().kind.clone() {
            TokenKind::While | TokenKind::Loop => {
                let tok = self.bump();
                Err(TranspileError::with_span(
                    "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                    tok.span,
                    "unbounded `while` loops are forbidden in Noble SSA; use bounded `for (uint64_t i = 0; i < N; i++)`",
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
            TokenKind::If => self.parse_if(),
            TokenKind::For => self.parse_c_for(),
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
            _ if self.is_c_type_start(0) => self.parse_c_var_decl(),
            TokenKind::Ident(name) => {
                let span = self.peek().span;
                match self.peek_offset(1).kind {
                    TokenKind::LBracket => {
                        self.bump();
                        self.bump();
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
                        self.bump();
                        self.bump();
                        let args = self.parse_arg_list()?;
                        self.expect(&TokenKind::Semi, "`;`")?;
                        if matches!(name.as_str(), "malloc" | "calloc" | "realloc" | "free" | "alloca") {
                            return Err(TranspileError::with_span(
                                "E_R2N_UNSUPPORTED",
                                span,
                                format!("dynamic heap allocation `{name}` is forbidden in Noble SSA"),
                            ));
                        }
                        Ok(RustStmt::HelperStmt { name, args, span })
                    }
                    TokenKind::Eq
                    | TokenKind::PlusEq
                    | TokenKind::MinusEq
                    | TokenKind::PipeEq
                    | TokenKind::AmpEq
                    | TokenKind::CaretEq => {
                        self.bump();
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
                                    format!("unexpected assignment op `{other:?}`"),
                                ));
                            }
                        };
                        let value = self.parse_expr()?;
                        self.expect(&TokenKind::Semi, "`;`")?;
                        // Preserve AddAssign / SubAssign so signed C overflow is checked fail-closed
                        // (UB in C) while unsigned C arithmetic wraps modulo bit-width.
                        Ok(RustStmt::Assign {
                            name,
                            op,
                            value,
                            span,
                        })
                    }
                    TokenKind::PlusPlus => {
                        self.bump();
                        self.bump();
                        self.expect(&TokenKind::Semi, "`;`")?;
                        Ok(RustStmt::Assign {
                            name,
                            op: AssignOp::AddAssign,
                            value: RustExpr::IntLit {
                                val: 1,
                                signed: false,
                                ty: None,
                                span,
                            },
                            span,
                        })
                    }
                    _ => Err(TranspileError::with_span(
                        "E_R2N_PARSE",
                        span,
                        format!("unexpected C statement starting with `{name}`"),
                    )),
                }
            }
            TokenKind::Star => {
                let tok = self.bump();
                Err(TranspileError::with_span(
                    "E_R2N_RAW_POINTER_FORBIDDEN",
                    tok.span,
                    "raw pointer dereference write `*ptr = ...` is forbidden; use indexed `buf[i] = ...`",
                ))
            }
            other => Err(TranspileError::with_span(
                "E_R2N_PARSE",
                self.peek().span,
                format!("unexpected token `{other:?}` in C statement"),
            )),
        }
    }

    fn parse_c_var_decl(&mut self) -> Result<RustStmt, TranspileError> {
        let span = self.peek().span;
        let (ty, is_const) = self.parse_c_type(false)?;
        let (name, _) = self.expect_ident("variable name")?;
        self.expect(&TokenKind::Eq, "`=` in C variable declaration")?;
        let init = self.parse_expr()?;
        self.expect(&TokenKind::Semi, "`;` after variable declaration")?;
        Ok(RustStmt::Let {
            name,
            mutable: !is_const,
            ty: Some(VarType::Prim(ty)),
            init,
            span,
        })
    }

    fn parse_if(&mut self) -> Result<RustStmt, TranspileError> {
        let tok = self.expect(&TokenKind::If, "`if`")?;
        self.expect(&TokenKind::LParen, "`(` after `if`")?;
        let cond = self.parse_expr()?;
        self.expect(&TokenKind::RParen, "`)` after `if` condition")?;
        if self.peek().kind == TokenKind::LBrace
            && self.peek_offset(1).kind == TokenKind::Break
            && self.peek_offset(2).kind == TokenKind::Semi
            && self.peek_offset(3).kind == TokenKind::RBrace
            && self.peek_offset(4).kind != TokenKind::Else
        {
            self.bump();
            self.bump();
            self.bump();
            self.bump();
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

    /// Parses strictly bounded C loops: `for (uint64_t i = 0; i < END; i++)` or `++i` or `i += 1`.
    fn parse_c_for(&mut self) -> Result<RustStmt, TranspileError> {
        let tok = self.expect(&TokenKind::For, "`for`")?;
        self.expect(&TokenKind::LParen, "`(` after `for`")?;

        // Reject `for (;;)` immediately as unbounded loop!
        if self.peek().kind == TokenKind::Semi {
            return Err(TranspileError::with_span(
                "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                self.peek().span,
                "unbounded `for (;;)` loop is forbidden; require `for (uint64_t i = 0; i < N; i++)`",
            ));
        }

        let (iter_ty, _) = self.parse_c_type(false)?;
        let (iter, iter_span) = self.expect_ident("loop index variable")?;
        self.expect(&TokenKind::Eq, "`=` in `for` init")?;
        let init_tok = self.bump();
        match init_tok.kind {
            TokenKind::IntLit {
                val: 0,
                signed: _,
                ty: _,
            } => {}
            other => {
                return Err(TranspileError::with_span(
                    "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                    init_tok.span,
                    format!("bounded `for` loop must start at 0, got `{other:?}`"),
                ));
            }
        }
        self.expect(&TokenKind::Semi, "`;` after `for` init")?;

        if self.peek().kind == TokenKind::Semi {
            return Err(TranspileError::with_span(
                "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                self.peek().span,
                "missing upper bound in `for` condition is forbidden",
            ));
        }
        let (cond_var, cspan) = self.expect_ident("loop condition variable")?;
        if cond_var != iter {
            return Err(TranspileError::with_span(
                "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                cspan,
                format!("`for` condition variable `{cond_var}` must match loop index `{iter}`"),
            ));
        }
        if self.peek().kind != TokenKind::Lt {
            return Err(TranspileError::with_span(
                "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                self.peek().span,
                "bounded `for` loop condition must use strict `<` upper bound (`i < N`)",
            ));
        }
        self.bump();
        let end = self.parse_expr()?;
        self.expect(&TokenKind::Semi, "`;` after `for` bound")?;

        // Step MUST be strictly monotonic unit increment: `i++`, `++i`, or `i += 1`.
        let step_span = self.peek().span;
        if self.peek().kind == TokenKind::PlusPlus {
            self.bump();
            let (svar, _) = self.expect_ident("loop step variable")?;
            if svar != iter {
                return Err(TranspileError::with_span(
                    "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                    step_span,
                    format!("`for` step variable `{svar}` must match `{iter}`"),
                ));
            }
        } else {
            let (svar, _) = self.expect_ident("loop step variable")?;
            if svar != iter {
                return Err(TranspileError::with_span(
                    "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                    step_span,
                    format!("`for` step variable `{svar}` must match `{iter}`"),
                ));
            }
            match self.peek().kind {
                TokenKind::PlusPlus => {
                    self.bump();
                }
                TokenKind::PlusEq => {
                    self.bump();
                    let inc = self.bump();
                    if !matches!(
                        inc.kind,
                        TokenKind::IntLit {
                            val: 1,
                            signed: _,
                            ty: _,
                        }
                    ) {
                        return Err(TranspileError::with_span(
                            "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                            inc.span,
                            "bounded `for` loop step must be `i++`, `++i`, or `i += 1`",
                        ));
                    }
                }
                _ => {
                    return Err(TranspileError::with_span(
                        "E_R2N_UNBOUNDED_LOOP_FORBIDDEN",
                        iter_span,
                        "bounded `for` loop step must be strictly monotonic `i++`, `++i`, or `i += 1`",
                    ));
                }
            }
        }

        self.expect(&TokenKind::RParen, "`)` after `for` header")?;
        let body = self.parse_block()?;
        let end_line = self
            .tokens
            .get(self.pos.saturating_sub(1))
            .map(|t| t.span.line)
            .unwrap_or(tok.span.line);
        Ok(RustStmt::ForRange {
            iter,
            iter_ty: Some(iter_ty),
            end,
            end_source: String::new(),
            invariants: Vec::new(),
            body,
            span: tok.span,
            end_line,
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

    fn reject_ptr_arith(&self, expr: &RustExpr, span: SourceSpan) -> Result<(), TranspileError> {
        if let RustExpr::Var { name, span: _ } = expr {
            if self.buf_params.iter().any(|b| b == name) {
                return Err(TranspileError::with_span(
                    "E_R2N_RAW_POINTER_FORBIDDEN",
                    span,
                    format!("pointer arithmetic on slice parameter `{name}` is forbidden; use `{name}[idx]`"),
                ));
            }
        }
        Ok(())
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
            self.reject_ptr_arith(&lhs, span)?;
            self.reject_ptr_arith(&rhs, span)?;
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
        let mut lhs = self.parse_unary()?;
        while self.peek().kind == TokenKind::Star {
            let span = self.bump().span;
            let rhs = self.parse_unary()?;
            lhs = RustExpr::Binary {
                op: BinOp::Mul,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<RustExpr, TranspileError> {
        // Recognize C-style cast `(uint64_t)expr`, `(int64_t)expr`, `(uint32_t)expr`, `(uint8_t)expr`
        if self.peek().kind == TokenKind::LParen
            && self.is_c_type_start(1)
            && self.peek_offset(2).kind == TokenKind::RParen
        {
            let span = self.bump().span; // (
            let (ty, _) = self.parse_c_type(false)?;
            self.expect(&TokenKind::RParen, "`)` in C cast")?;
            let inner = self.parse_unary()?;
            return Ok(RustExpr::Cast {
                expr: Box::new(inner),
                ty,
                span,
            });
        }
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
                    op: UnaryOp::Not,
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
                    "raw pointer dereference (`*`) and address-of (`&`) are forbidden in Noble SSA",
                ))
            }
            _ => self.parse_primary(),
        }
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
                                    format!("`{name}` expects 2 args, got {}", args.len()),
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
                        "malloc" | "calloc" | "realloc" | "free" | "alloca" => {
                            Err(TranspileError::with_span(
                                "E_R2N_UNSUPPORTED",
                                tok.span,
                                format!("dynamic heap allocation `{name}` is forbidden in Noble SSA"),
                            ))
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
            other => Err(TranspileError::with_span(
                "E_R2N_PARSE",
                tok.span,
                format!("unexpected token `{other:?}` in C expression"),
            )),
        }
    }
}

/// Parses a safe bounded C-subset function into [`RustFn`].
pub fn parse_c_subset(c_src: &str) -> Result<RustFn, TranspileError> {
    parse_c_subset_with_line_offset(c_src, 1)
}

/// Parses a safe bounded C-subset function into [`RustFn`] preserving a custom 1-based start line.
pub fn parse_c_subset_with_line_offset(
    c_src: &str,
    start_line: usize,
) -> Result<RustFn, TranspileError> {
    let lexed = lex_rust_subset_with_line_offset(c_src, start_line)?;
    let mut parser = CParser::new(lexed.tokens);
    parser.parse_fn(lexed.pre_directives, lexed.contracts, lexed.proof_hints)
}

/// Lifts a safe bounded C-subset function directly into canonical `.nssa` using [`LoweringDialect::Strict`].
pub fn transpile_c_to_nssa(c_src: &str) -> Result<TranspileOutput, TranspileError> {
    transpile_c_to_nssa_with_dialect(c_src, LoweringDialect::Strict)
}

/// Lifts a safe bounded C-subset function into canonical `.nssa` under an explicit [`LoweringDialect`].
pub fn transpile_c_to_nssa_with_dialect(
    c_src: &str,
    dialect: LoweringDialect,
) -> Result<TranspileOutput, TranspileError> {
    let func = parse_c_subset(c_src)?;
    lower_parsed_fn_to_nssa_with_dialect(func, dialect)
}

/// Auto-detects Rust-subset vs C-subset source and lifts it into canonical `.nssa` using [`LoweringDialect::Strict`].
pub fn lift_source_to_nssa(src: &str) -> Result<(TranspileOutput, &'static str), TranspileError> {
    lift_source_to_nssa_with_dialect(src, LoweringDialect::Strict)
}

/// Auto-detects Rust-subset vs C-subset source and lifts it into canonical `.nssa` under an explicit [`LoweringDialect`].
pub fn lift_source_to_nssa_with_dialect(
    src: &str,
    dialect: LoweringDialect,
) -> Result<(TranspileOutput, &'static str), TranspileError> {
    let lexed = lex_rust_subset(src)?;
    let is_rust = lexed
        .tokens
        .first()
        .is_some_and(|t| matches!(t.kind, TokenKind::Pub | TokenKind::Fn));
    if is_rust {
        Ok((transpile_rust_to_nssa_with_dialect(src, dialect)?, "rust-subset"))
    } else {
        Ok((transpile_c_to_nssa_with_dialect(src, dialect)?, "c-subset"))
    }
}
