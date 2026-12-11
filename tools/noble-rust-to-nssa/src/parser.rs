#![forbid(unsafe_code)]
//! Deterministic recursive-descent parser for the pure Rust subset.

use crate::ast::{
    AssignOp, BinOp, RustExpr, RustFn, RustParam, RustPreDirective, RustStmt, RustType,
    TranspileError, UnaryOp, MAX_NESTING_DEPTH,
};
use crate::lexer::{lex_rust_subset, Token, TokenKind};

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    nesting: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self {
            tokens,
            pos: 0,
            nesting: 0,
        }
    }

    fn peek(&self) -> &Token {
        self.tokens.get(self.pos).unwrap_or_else(|| {
            self.tokens
                .last()
                .expect("lexer always appends TokenKind::Eof")
        })
    }

    fn peek_offset(&self, offset: usize) -> &Token {
        let idx = self.pos.saturating_add(offset);
        self.tokens.get(idx).unwrap_or_else(|| {
            self.tokens
                .last()
                .expect("lexer always appends TokenKind::Eof")
        })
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
            Err(TranspileError::new(
                "E_R2N_PARSE",
                tok.line,
                format!("expected {label}, got `{:?}`", tok.kind),
            ))
        }
    }

    fn expect_ident(&mut self, label: &str) -> Result<(String, usize), TranspileError> {
        let tok = self.bump();
        match tok.kind {
            TokenKind::Ident(name) => Ok((name, tok.line)),
            other => Err(TranspileError::new(
                "E_R2N_PARSE",
                tok.line,
                format!("expected {label} identifier, got `{other:?}`"),
            )),
        }
    }

    fn parse_type(&mut self) -> Result<RustType, TranspileError> {
        let tok = self.bump();
        match tok.kind {
            TokenKind::Amp => {
                let is_mut = if self.peek().kind == TokenKind::Mut {
                    self.bump();
                    true
                } else {
                    false
                };
                self.expect(&TokenKind::LBracket, "`[` in slice type")?;
                let (elem, eline) = self.expect_ident("slice element type")?;
                if elem != "u8" {
                    return Err(TranspileError::new(
                        "E_R2N_UNSUPPORTED",
                        eline,
                        format!("only `&[u8]` and `&mut [u8]` slices are supported, got `&[{elem}]`"),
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
                other => Err(TranspileError::new(
                    "E_R2N_UNSUPPORTED",
                    tok.line,
                    format!("unsupported Rust-subset type `{other}`"),
                )),
            },
            other => Err(TranspileError::new(
                "E_R2N_PARSE",
                tok.line,
                format!("expected type, got `{other:?}`"),
            )),
        }
    }

    fn parse_fn(&mut self, pre_directives: Vec<RustPreDirective>) -> Result<RustFn, TranspileError> {
        if self.peek().kind == TokenKind::Pub {
            self.bump();
        }
        let fn_tok = self.expect(&TokenKind::Fn, "`fn`")?;
        let (name, _) = self.expect_ident("function name")?;
        self.expect(&TokenKind::LParen, "`(`")?;

        let mut params = Vec::new();
        while self.peek().kind != TokenKind::RParen {
            if params.len() >= 4 {
                return Err(TranspileError::new(
                    "E_R2N_UNSUPPORTED",
                    self.peek().line,
                    "System V Noble SSA ABI supports at most 4 parameters",
                ));
            }
            let (pname, pline) = self.expect_ident("parameter name")?;
            self.expect(&TokenKind::Colon, "`:` in parameter")?;
            let ty = self.parse_type()?;
            params.push(RustParam {
                name: pname,
                ty,
                line: pline,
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
            return Err(TranspileError::new(
                "E_R2N_UNSUPPORTED",
                fn_tok.line,
                format!("function return type must be `i64` or `u64`, got `{ret_ty:?}`"),
            ));
        }
        let body = self.parse_block()?;
        if self.peek().kind != TokenKind::Eof {
            let extra = self.peek();
            return Err(TranspileError::new(
                "E_R2N_TRAILING_SOURCE",
                extra.line,
                format!("unexpected trailing token `{:?}` after function", extra.kind),
            ));
        }
        Ok(RustFn {
            pre_directives,
            name,
            params,
            ret_ty,
            body,
            line: fn_tok.line,
        })
    }

    fn parse_block(&mut self) -> Result<Vec<RustStmt>, TranspileError> {
        if self.nesting >= MAX_NESTING_DEPTH {
            return Err(TranspileError::new(
                "E_R2N_NESTING_TOO_DEEP",
                self.peek().line,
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
            TokenKind::Break => {
                let tok = self.bump();
                self.expect(&TokenKind::Semi, "`;` after `break`")?;
                Ok(RustStmt::Break { line: tok.line })
            }
            TokenKind::Return => {
                let tok = self.bump();
                let value = self.parse_expr()?;
                self.expect(&TokenKind::Semi, "`;` after `return`")?;
                Ok(RustStmt::Return {
                    value,
                    line: tok.line,
                })
            }
            TokenKind::Ident(name) => {
                let line = self.peek().line;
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
                            line,
                        })
                    }
                    TokenKind::LParen => {
                        self.bump(); // ident
                        self.bump(); // (
                        let args = self.parse_arg_list()?;
                        self.expect(&TokenKind::Semi, "`;`")?;
                        Ok(RustStmt::HelperStmt { name, args, line })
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
                            _ => unreachable!(),
                        };
                        let value = self.parse_expr()?;
                        self.expect(&TokenKind::Semi, "`;`")?;
                        Ok(RustStmt::Assign {
                            name,
                            op,
                            value,
                            line,
                        })
                    }
                    _ => {
                        // Trailing tail-return expression (no semicolon before `}`)
                        let expr = self.parse_expr()?;
                        if self.peek().kind == TokenKind::RBrace {
                            Ok(RustStmt::Return { value: expr, line })
                        } else {
                            Err(TranspileError::new(
                                "E_R2N_PARSE",
                                self.peek().line,
                                format!("unexpected statement starting with `{name}`"),
                            ))
                        }
                    }
                }
            }
            _ => {
                let line = self.peek().line;
                let expr = self.parse_expr()?;
                if self.peek().kind == TokenKind::RBrace {
                    Ok(RustStmt::Return { value: expr, line })
                } else {
                    Err(TranspileError::new(
                        "E_R2N_PARSE",
                        self.peek().line,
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
            line: tok.line,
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
                line: tok.line,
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
            line: tok.line,
        })
    }

    fn parse_for(&mut self) -> Result<RustStmt, TranspileError> {
        let tok = self.expect(&TokenKind::For, "`for`")?;
        let (iter, _) = self.expect_ident("loop variable")?;
        self.expect(&TokenKind::In, "`in`")?;
        let start_tok = self.bump();
        match start_tok.kind {
            TokenKind::IntLit { val: 0, .. } => {}
            other => {
                return Err(TranspileError::new(
                    "E_R2N_UNSUPPORTED",
                    start_tok.line,
                    format!("`for` loop range must start at `0..N`, got `{other:?}`"),
                ));
            }
        }
        self.expect(&TokenKind::DotDot, "`..` in `for` range")?;
        let end = self.parse_expr()?;
        let body = self.parse_block()?;
        Ok(RustStmt::ForRange {
            iter,
            end,
            body,
            line: tok.line,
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
            let line = self.bump().line;
            let rhs = self.parse_log_and()?;
            lhs = RustExpr::Binary {
                op: BinOp::LogOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line,
            };
        }
        Ok(lhs)
    }

    fn parse_log_and(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_cmp()?;
        while self.peek().kind == TokenKind::AmpAmp {
            let line = self.bump().line;
            let rhs = self.parse_cmp()?;
            lhs = RustExpr::Binary {
                op: BinOp::LogAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line,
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
            let line = self.bump().line;
            let rhs = self.parse_bitor()?;
            lhs = RustExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line,
            };
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_bitxor()?;
        while self.peek().kind == TokenKind::Pipe {
            let line = self.bump().line;
            let rhs = self.parse_bitxor()?;
            lhs = RustExpr::Binary {
                op: BinOp::BitOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line,
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_bitand()?;
        while self.peek().kind == TokenKind::Caret {
            let line = self.bump().line;
            let rhs = self.parse_bitand()?;
            lhs = RustExpr::Binary {
                op: BinOp::BitXor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line,
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_shift()?;
        while self.peek().kind == TokenKind::Amp {
            let line = self.bump().line;
            let rhs = self.parse_shift()?;
            lhs = RustExpr::Binary {
                op: BinOp::BitAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line,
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
            let line = self.bump().line;
            let rhs = self.parse_add()?;
            lhs = RustExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line,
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
            let line = self.bump().line;
            let rhs = self.parse_mul()?;
            lhs = RustExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<RustExpr, TranspileError> {
        let mut lhs = self.parse_cast()?;
        while self.peek().kind == TokenKind::Star {
            let line = self.bump().line;
            let rhs = self.parse_cast()?;
            lhs = RustExpr::Binary {
                op: BinOp::Mul,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line,
            };
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<RustExpr, TranspileError> {
        let mut expr = self.parse_unary()?;
        while self.peek().kind == TokenKind::As {
            let line = self.bump().line;
            let ty = self.parse_type()?;
            expr = RustExpr::Cast {
                expr: Box::new(expr),
                ty,
                line,
            };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<RustExpr, TranspileError> {
        match self.peek().kind {
            TokenKind::Minus => {
                let line = self.bump().line;
                let expr = self.parse_unary()?;
                Ok(RustExpr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(expr),
                    line,
                })
            }
            TokenKind::Bang => {
                let line = self.bump().line;
                let expr = self.parse_unary()?;
                Ok(RustExpr::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(expr),
                    line,
                })
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<RustExpr, TranspileError> {
        let mut expr = self.parse_primary()?;
        while self.peek().kind == TokenKind::Dot {
            let line = self.bump().line;
            let (method, mline) = self.expect_ident("method name")?;
            self.expect(&TokenKind::LParen, "`(` after method name")?;
            let args = self.parse_arg_list()?;
            let op = match method.as_str() {
                "wrapping_add" => BinOp::Add,
                "wrapping_sub" => BinOp::Sub,
                "wrapping_mul" => BinOp::Mul,
                other => {
                    return Err(TranspileError::new(
                        "E_R2N_UNSUPPORTED",
                        mline,
                        format!("unsupported method `.{other}(...)` (supported: wrapping_add, wrapping_sub, wrapping_mul)"),
                    ));
                }
            };
            if args.len() != 1 {
                return Err(TranspileError::new(
                    "E_R2N_PARSE",
                    mline,
                    format!("method `.{method}` expects 1 argument, got {}", args.len()),
                ));
            }
            let rhs = args
                .into_iter()
                .next()
                .expect("length checked to be 1");
            expr = RustExpr::Binary {
                op,
                lhs: Box::new(expr),
                rhs: Box::new(rhs),
                line,
            };
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<RustExpr, TranspileError> {
        let tok = self.bump();
        match tok.kind {
            TokenKind::IntLit { val, signed } => Ok(RustExpr::IntLit {
                val,
                signed,
                line: tok.line,
            }),
            TokenKind::True => Ok(RustExpr::BoolLit {
                val: true,
                line: tok.line,
            }),
            TokenKind::False => Ok(RustExpr::BoolLit {
                val: false,
                line: tok.line,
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
                        line: tok.line,
                    })
                } else if self.peek().kind == TokenKind::LParen {
                    self.bump();
                    let args = self.parse_arg_list()?;
                    Ok(RustExpr::HelperCall {
                        name,
                        args,
                        line: tok.line,
                    })
                } else {
                    Ok(RustExpr::Var {
                        name,
                        line: tok.line,
                    })
                }
            }
            other => Err(TranspileError::new(
                "E_R2N_PARSE",
                tok.line,
                format!("unexpected token `{other:?}` in expression"),
            )),
        }
    }
}

pub fn parse_rust_subset(src: &str) -> Result<RustFn, TranspileError> {
    let lexed = lex_rust_subset(src)?;
    let mut parser = Parser::new(lexed.tokens);
    parser.parse_fn(lexed.pre_directives)
}
