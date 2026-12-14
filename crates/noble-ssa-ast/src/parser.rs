#![forbid(unsafe_code)]
//! Deterministic `.nssa` `StoreWorld` parser (`parse_store_world_ssa`).
//!
//! Enforces whole-input exhaustion (`E_SW_TRAILING_SOURCE`), strictly terminal top-level `ret`
//! (`E_SW_UNREACHABLE_AFTER_RET`), definite assignment (`E_SW_UNINIT_VAR`), nesting cap
//! (`MAX_SW_NESTING_DEPTH = 64`), `break_if` loop containment (`E_SW_BREAK_OUTSIDE_LOOP`),
//! writable-extent escape guard (`E_SW_WRITABLE_EXTENT_ESCAPE`), and balanced `O(log N)` `Pair` trees.

use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec::Vec};
use core::fmt;

use crate::ast::{
    AstError, Blake3Hex, ByteOrder, CalleeLookup, CheckedDefInit, EmptyCalleeResolver, LoadWidth,
    LoopInvariant, MemRegionClass, PostAnnotation, ResolvedBuiltinCallee, ResolvedSwCallee,
    ResolvedSwImport, ResolvedSwTarget, ScalarBinOp, SpecArithOp, SpecCmpOp, SpecExpr,
    SpecMemSnapshot, SpecPred, SpecScopeMode, StoreWidth, StoreWorldEntryPre,
    StoreWorldSsaProgram, StoreWorldStmt, WritableTableExtent, MAX_SPEC_ANNOTATIONS,
    MAX_SPEC_DEPTH, MAX_STORE_WORLD_SSA_BYTES, MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS,
};
use crate::merkle::{compute_store_world_ssa_blake3, StoreWorldHashInputs};

fn parse_err(line_no: usize, msg: impl fmt::Display) -> AstError {
    AstError::new("E_SW_PARSE", format!("line {line_no}: {msg}"))
}

fn coded_err(code: &str, line_no: usize, msg: impl fmt::Display) -> AstError {
    AstError::new(code, format!("line {line_no}: {msg}"))
}

fn seq_sw_stmts_fuel(fuel: usize, stmts: &[StoreWorldStmt]) -> StoreWorldStmt {
    match stmts {
        [] => StoreWorldStmt::Nop,
        [single] => single.clone(),
        _ if fuel == 0 => {
            let mut acc = stmts[0].clone();
            for s in &stmts[1..] {
                acc = StoreWorldStmt::Pair(Box::new(acc), Box::new(s.clone()));
            }
            acc
        }
        _ => {
            let mid = stmts.len() / 2;
            let left = seq_sw_stmts_fuel(fuel.saturating_sub(1), &stmts[..mid]);
            let right = seq_sw_stmts_fuel(fuel.saturating_sub(1), &stmts[mid..]);
            StoreWorldStmt::Pair(Box::new(left), Box::new(right))
        }
    }
}

/// Build a balanced binary `Pair` tree from a statement list (`O(log N)` AST depth).
pub fn seq_sw_stmts(stmts: Vec<StoreWorldStmt>) -> StoreWorldStmt {
    seq_sw_stmts_fuel(16, &stmts)
}

fn strip_comment(line: &str) -> &str {
    match line.find("//") {
        Some(idx) => &line[..idx],
        None => line,
    }
}

fn validate_ident(name: &str, line_no: usize) -> Result<String, AstError> {
    let trimmed = name.trim();
    let mut chars = trimmed.chars();
    let Some(first) = chars.next() else {
        return Err(parse_err(line_no, "empty function identifier"));
    };
    if !(first.is_ascii_alphabetic() || first == '_') || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return Err(parse_err(line_no, format!("invalid function identifier `{trimmed}`")));
    }
    Ok(trimmed.to_string())
}

fn validate_var_name(name: &str, line_no: usize) -> Result<String, AstError> {
    let trimmed = name.trim();
    let Some(rest) = trimmed.strip_prefix('%') else {
        return Err(parse_err(line_no, format!("expected SSA variable starting with `%`, got `{trimmed}`")));
    };
    if rest.is_empty() || !rest.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.') {
        return Err(parse_err(line_no, format!("invalid SSA variable name `{trimmed}`")));
    }
    Ok(trimmed.to_string())
}

fn parse_u64_imm(tok: &str, line_no: usize) -> Result<u64, AstError> {
    let s = tok.trim().replace('_', "");
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .map_err(|e| parse_err(line_no, format!("invalid hex immediate `{tok}`: {e}")))
    } else if let Some(neg) = s.strip_prefix('-') {
        let mag = neg.parse::<u64>()
            .map_err(|e| parse_err(line_no, format!("invalid negative immediate `{tok}`: {e}")))?;
        Ok(0u64.wrapping_sub(mag))
    } else {
        s.parse::<u64>()
            .map_err(|e| parse_err(line_no, format!("invalid integer immediate `{tok}`: {e}")))
    }
}

fn parse_arg_idx(tok: &str, line_no: usize) -> Result<usize, AstError> {
    let raw = parse_u64_imm(tok, line_no)?;
    let v = usize::try_from(raw)
        .map_err(|_| parse_err(line_no, format!("@pre arg index {raw} out of range (0..4)")))?;
    if v >= 4 {
        return Err(parse_err(line_no, format!("@pre arg index {v} out of range (0..4)")));
    }
    Ok(v)
}

fn split_call_syntax<'a>(call_expr: &'a str, line_no: usize, kind: &str, missing_code: &str) -> Result<(&'a str, &'a str), AstError> {
    let open = call_expr.find('(').ok_or_else(|| parse_err(line_no, format!("expected `(` in {kind} `{call_expr}`")))?;
    let close = call_expr.rfind(')').ok_or_else(|| parse_err(line_no, format!("expected `)` in {kind} `{call_expr}`")))?;
    if close < open || !call_expr[close.saturating_add(1)..].trim().is_empty() {
        return Err(parse_err(line_no, format!("malformed {kind} expression `{call_expr}`")));
    }
    let target = call_expr[..open].trim();
    let (_, hash_selector) = target.split_once('#').ok_or_else(|| {
        coded_err(missing_code, line_no, format!("{kind} target `{target}` missing mandatory `#<blake3>` hash binding"))
    })?;
    Ok((hash_selector.trim(), call_expr[open.saturating_add(1)..close].trim()))
}

fn strip_region_class(rest: &str) -> (MemRegionClass, &str) {
    match rest.strip_prefix("volatile.") {
        Some(after) => (MemRegionClass::MmioVolatile, after),
        None => (MemRegionClass::Ram, rest),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SpecTok {
    Forall,
    In,
    Ret,
    WritesOnly,
    Preserved,
    MemLoad(SpecMemSnapshot, LoadWidth),
    Var(String),
    Int(u64),
    LParen,
    RParen,
    LBracket,
    RBracket,
    Colon,
    Comma,
    DotDot,
    Implies,
    AndAnd,
    EqEq,
    BangEq,
    Le,
    Lt,
    Ge,
    Gt,
    Plus,
    Minus,
    Star,
    Amp,
    Pipe,
    Caret,
    Shl,
    Shr,
}

fn spec_err(line_no: usize, msg: impl fmt::Display) -> AstError {
    coded_err("E_SW_SPEC_PARSE", line_no, msg)
}

fn lex_spec_tokens(src: &str, line_no: usize) -> Result<Vec<SpecTok>, AstError> {
    let mut out = Vec::with_capacity(16);
    let mut iter = src.char_indices().peekable();
    while let Some(&(start, ch)) = iter.peek() {
        if ch.is_whitespace() {
            iter.next();
            continue;
        }
        let rest = &src[start..];
        if rest.starts_with("=>") {
            iter.next();
            iter.next();
            out.push(SpecTok::Implies);
            continue;
        }
        if rest.starts_with("&&") {
            iter.next();
            iter.next();
            out.push(SpecTok::AndAnd);
            continue;
        }
        if rest.starts_with("==") {
            iter.next();
            iter.next();
            out.push(SpecTok::EqEq);
            continue;
        }
        if rest.starts_with("!=") {
            iter.next();
            iter.next();
            out.push(SpecTok::BangEq);
            continue;
        }
        if rest.starts_with("<=") {
            iter.next();
            iter.next();
            out.push(SpecTok::Le);
            continue;
        }
        if rest.starts_with(">=") {
            iter.next();
            iter.next();
            out.push(SpecTok::Ge);
            continue;
        }
        if rest.starts_with("<<") {
            iter.next();
            iter.next();
            out.push(SpecTok::Shl);
            continue;
        }
        if rest.starts_with(">>") {
            iter.next();
            iter.next();
            out.push(SpecTok::Shr);
            continue;
        }
        if rest.starts_with("..") {
            iter.next();
            iter.next();
            out.push(SpecTok::DotDot);
            continue;
        }
        let single = match ch {
            '(' => Some(SpecTok::LParen),
            ')' => Some(SpecTok::RParen),
            '[' => Some(SpecTok::LBracket),
            ']' => Some(SpecTok::RBracket),
            ':' => Some(SpecTok::Colon),
            ',' => Some(SpecTok::Comma),
            '<' => Some(SpecTok::Lt),
            '>' => Some(SpecTok::Gt),
            '+' => Some(SpecTok::Plus),
            '-' => Some(SpecTok::Minus),
            '*' => Some(SpecTok::Star),
            '&' => Some(SpecTok::Amp),
            '|' => Some(SpecTok::Pipe),
            '^' => Some(SpecTok::Caret),
            _ => None,
        };
        if let Some(tok) = single {
            iter.next();
            out.push(tok);
            continue;
        }
        if ch == '%' {
            iter.next();
            let mut end = start.saturating_add(ch.len_utf8());
            while let Some(&(idx, c)) = iter.peek() {
                if c.is_ascii_alphanumeric() || c == '_' || c == '.' {
                    end = idx.saturating_add(c.len_utf8());
                    iter.next();
                } else {
                    break;
                }
            }
            let raw = &src[start..end];
            let valid = validate_var_name(raw, line_no)
                .map_err(|e| spec_err(line_no, e.message))?;
            out.push(SpecTok::Var(valid));
            continue;
        }
        if ch.is_ascii_digit() {
            let mut end = start;
            while let Some(&(idx, c)) = iter.peek() {
                if c.is_ascii_alphanumeric() || c == '_' {
                    end = idx.saturating_add(c.len_utf8());
                    iter.next();
                } else {
                    break;
                }
            }
            let raw = &src[start..end];
            let val = parse_u64_imm(raw, line_no)
                .map_err(|e| spec_err(line_no, e.message))?;
            out.push(SpecTok::Int(val));
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' {
            let mut end = start;
            while let Some(&(idx, c)) = iter.peek() {
                if c.is_ascii_alphanumeric() || c == '_' || c == '.' {
                    end = idx.saturating_add(c.len_utf8());
                    iter.next();
                } else {
                    break;
                }
            }
            let word = &src[start..end];
            let tok = match word {
                "forall" => SpecTok::Forall,
                "in" => SpecTok::In,
                "ret" => SpecTok::Ret,
                "writes_only" => SpecTok::WritesOnly,
                "preserved" => SpecTok::Preserved,
                "mem.u8" => SpecTok::MemLoad(SpecMemSnapshot::Current, LoadWidth::U8),
                "mem.u16" => SpecTok::MemLoad(SpecMemSnapshot::Current, LoadWidth::U16),
                "mem.u32" => SpecTok::MemLoad(SpecMemSnapshot::Current, LoadWidth::U32),
                "mem.u64" => SpecTok::MemLoad(SpecMemSnapshot::Current, LoadWidth::U64),
                "old.mem.u8" => SpecTok::MemLoad(SpecMemSnapshot::EntryOld, LoadWidth::U8),
                "old.mem.u16" => SpecTok::MemLoad(SpecMemSnapshot::EntryOld, LoadWidth::U16),
                "old.mem.u32" => SpecTok::MemLoad(SpecMemSnapshot::EntryOld, LoadWidth::U32),
                "old.mem.u64" => SpecTok::MemLoad(SpecMemSnapshot::EntryOld, LoadWidth::U64),
                other => {
                    return Err(spec_err(
                        line_no,
                        format!("unexpected identifier `{other}` in spec annotation"),
                    ));
                }
            };
            out.push(tok);
            continue;
        }
        return Err(spec_err(
            line_no,
            format!("unexpected character `{ch}` in spec annotation"),
        ));
    }
    Ok(out)
}

struct SpecParser<'a> {
    tokens: Vec<SpecTok>,
    pos: usize,
    line_no: usize,
    mode: SpecScopeMode,
    slots: &'a BTreeMap<String, usize>,
    defined: &'a BTreeSet<String>,
    bound_vars: Vec<String>,
    depth: usize,
}

impl<'a> SpecParser<'a> {
    fn peek(&self) -> Option<&SpecTok> {
        self.tokens.get(self.pos)
    }

    fn next_tok(&mut self) -> Option<SpecTok> {
        let tok = self.tokens.get(self.pos).cloned();
        if tok.is_some() {
            self.pos = self.pos.saturating_add(1);
        }
        tok
    }

    fn expect(&mut self, expected: &SpecTok, desc: &str) -> Result<(), AstError> {
        match self.next_tok() {
            Some(ref tok) if tok == expected => Ok(()),
            Some(other) => Err(spec_err(
                self.line_no,
                format!("expected {desc} in spec annotation, got `{other:?}`"),
            )),
            None => Err(spec_err(
                self.line_no,
                format!("unexpected end of spec annotation; expected {desc}"),
            )),
        }
    }

    fn enter_depth(&mut self) -> Result<(), AstError> {
        if self.depth >= MAX_SPEC_DEPTH {
            return Err(coded_err(
                "E_SW_SPEC_TOO_DEEP",
                self.line_no,
                format!("spec annotation nesting exceeds maximum {MAX_SPEC_DEPTH}"),
            ));
        }
        self.depth = self.depth.saturating_add(1);
        Ok(())
    }

    fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn parse_pred(&mut self) -> Result<SpecPred, AstError> {
        self.enter_depth()?;
        let res = if matches!(self.peek(), Some(SpecTok::Forall)) {
            self.next_tok();
            let var = match self.next_tok() {
                Some(SpecTok::Var(v)) => v,
                other => {
                    self.leave_depth();
                    return Err(spec_err(
                        self.line_no,
                        format!("expected `%var` after `forall`, got `{other:?}`"),
                    ));
                }
            };
            if self.defined.contains(&var) || self.bound_vars.contains(&var) {
                self.leave_depth();
                return Err(coded_err(
                    "E_SW_SPEC_SHADOW_VAR",
                    self.line_no,
                    format!("`forall` bound variable `{var}` shadows an in-scope variable"),
                ));
            }
            if let Err(e) = self.expect(&SpecTok::In, "`in`") {
                self.leave_depth();
                return Err(e);
            }
            let lo = match self.parse_expr() {
                Ok(v) => v,
                Err(e) => { self.leave_depth(); return Err(e); }
            };
            if let Err(e) = self.expect(&SpecTok::DotDot, "`..`") {
                self.leave_depth();
                return Err(e);
            }
            let hi = match self.parse_expr() {
                Ok(v) => v,
                Err(e) => { self.leave_depth(); return Err(e); }
            };
            if let Err(e) = self.expect(&SpecTok::Colon, "`:`") {
                self.leave_depth();
                return Err(e);
            }
            self.bound_vars.push(var);
            let body_res = self.parse_pred();
            self.bound_vars.pop();
            let body = match body_res {
                Ok(b) => b,
                Err(e) => { self.leave_depth(); return Err(e); }
            };
            Ok(SpecPred::ForallRange { lo, hi, body: Box::new(body) })
        } else {
            self.parse_implies()
        };
        self.leave_depth();
        res
    }

    fn parse_implies(&mut self) -> Result<SpecPred, AstError> {
        let lhs = self.parse_and()?;
        if matches!(self.peek(), Some(SpecTok::Implies)) {
            self.next_tok();
            let rhs = self.parse_pred()?;
            Ok(SpecPred::Implies(Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_and(&mut self) -> Result<SpecPred, AstError> {
        let mut lhs = self.parse_atom_pred()?;
        while matches!(self.peek(), Some(SpecTok::AndAnd)) {
            self.next_tok();
            let rhs = self.parse_atom_pred()?;
            lhs = SpecPred::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn next_is_expr_continuation(&self) -> bool {
        matches!(
            self.peek(),
            Some(
                SpecTok::EqEq
                    | SpecTok::BangEq
                    | SpecTok::Le
                    | SpecTok::Lt
                    | SpecTok::Ge
                    | SpecTok::Gt
                    | SpecTok::Plus
                    | SpecTok::Minus
                    | SpecTok::Star
                    | SpecTok::Amp
                    | SpecTok::Pipe
                    | SpecTok::Caret
                    | SpecTok::Shl
                    | SpecTok::Shr
            )
        )
    }

    fn parse_range_pred(&mut self, kw: &str) -> Result<(SpecExpr, SpecExpr, SpecExpr), AstError> {
        let base = self.parse_expr()?;
        self.expect(&SpecTok::LBracket, &format!("`[` after `{kw}` base"))?;
        let lo = self.parse_expr()?;
        self.expect(&SpecTok::DotDot, "`..` in half-open interval")?;
        let hi = self.parse_expr()?;
        self.expect(&SpecTok::RParen, "`)` closing half-open interval `[lo..hi)`")?;
        Ok((base, lo, hi))
    }

    fn parse_atom_pred(&mut self) -> Result<SpecPred, AstError> {
        match self.peek() {
            Some(SpecTok::WritesOnly) => {
                self.next_tok();
                let (base, lo, hi) = self.parse_range_pred("writes_only")?;
                return Ok(SpecPred::WritesOnly { base, lo, hi });
            }
            Some(SpecTok::Preserved) => {
                self.next_tok();
                let (base, lo, hi) = self.parse_range_pred("preserved")?;
                return Ok(SpecPred::Preserved { base, lo, hi });
            }
            Some(SpecTok::LParen) => {
                let saved = self.pos;
                self.next_tok();
                if let Ok(inner) = self.parse_pred() {
                    if matches!(self.peek(), Some(SpecTok::RParen)) {
                        self.next_tok();
                        if !self.next_is_expr_continuation() {
                            return Ok(inner);
                        }
                    }
                }
                self.pos = saved;
            }
            _ => {}
        }
        let lhs = self.parse_expr()?;
        let op = match self.next_tok() {
            Some(SpecTok::EqEq) => SpecCmpOp::Eq,
            Some(SpecTok::BangEq) => SpecCmpOp::Ne,
            Some(SpecTok::Le) => SpecCmpOp::Ule,
            Some(SpecTok::Lt) => SpecCmpOp::Ult,
            Some(SpecTok::Ge) => SpecCmpOp::Uge,
            Some(SpecTok::Gt) => SpecCmpOp::Ugt,
            other => {
                return Err(spec_err(
                    self.line_no,
                    format!("expected comparison operator (`==`, `!=`, `<=`, `<`, `>=`, `>`), got `{other:?}`"),
                ));
            }
        };
        let rhs = self.parse_expr()?;
        Ok(SpecPred::Cmp { op, lhs, rhs })
    }

    fn parse_expr(&mut self) -> Result<SpecExpr, AstError> {
        self.enter_depth()?;
        let res = self.parse_bitor();
        self.leave_depth();
        res
    }

    fn parse_bitor(&mut self) -> Result<SpecExpr, AstError> {
        let mut lhs = self.parse_bitxor()?;
        while matches!(self.peek(), Some(SpecTok::Pipe)) {
            self.next_tok();
            let rhs = self.parse_bitxor()?;
            lhs = SpecExpr::BinOp { op: SpecArithOp::Bor, lhs: Box::new(lhs), rhs: Box::new(rhs) };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<SpecExpr, AstError> {
        let mut lhs = self.parse_bitand()?;
        while matches!(self.peek(), Some(SpecTok::Caret)) {
            self.next_tok();
            let rhs = self.parse_bitand()?;
            lhs = SpecExpr::BinOp { op: SpecArithOp::Bxor, lhs: Box::new(lhs), rhs: Box::new(rhs) };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<SpecExpr, AstError> {
        let mut lhs = self.parse_shift()?;
        while matches!(self.peek(), Some(SpecTok::Amp)) {
            self.next_tok();
            let rhs = self.parse_shift()?;
            lhs = SpecExpr::BinOp { op: SpecArithOp::Band, lhs: Box::new(lhs), rhs: Box::new(rhs) };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<SpecExpr, AstError> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek() {
                Some(SpecTok::Shl) => SpecArithOp::Shl,
                Some(SpecTok::Shr) => SpecArithOp::Shr,
                _ => break,
            };
            self.next_tok();
            let rhs = self.parse_add()?;
            lhs = SpecExpr::BinOp { op, lhs: Box::new(lhs), rhs: Box::new(rhs) };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<SpecExpr, AstError> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Some(SpecTok::Plus) => SpecArithOp::Add,
                Some(SpecTok::Minus) => SpecArithOp::Sub,
                _ => break,
            };
            self.next_tok();
            let rhs = self.parse_mul()?;
            lhs = SpecExpr::BinOp { op, lhs: Box::new(lhs), rhs: Box::new(rhs) };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<SpecExpr, AstError> {
        let mut lhs = self.parse_primary()?;
        while matches!(self.peek(), Some(SpecTok::Star)) {
            self.next_tok();
            let rhs = self.parse_primary()?;
            lhs = SpecExpr::BinOp { op: SpecArithOp::Mul, lhs: Box::new(lhs), rhs: Box::new(rhs) };
        }
        Ok(lhs)
    }

    fn parse_primary(&mut self) -> Result<SpecExpr, AstError> {
        match self.next_tok() {
            Some(SpecTok::LParen) => {
                let inner = self.parse_expr()?;
                self.expect(&SpecTok::RParen, "`)`")?;
                Ok(inner)
            }
            Some(SpecTok::Ret) => match self.mode {
                SpecScopeMode::Postcondition => Ok(SpecExpr::Ret),
                SpecScopeMode::LoopInvariant => Err(coded_err(
                    "E_SW_SPEC_INVALID_RET",
                    self.line_no,
                    "`ret` is only permitted inside `@post`, not inside `@inv`",
                )),
            },
            Some(SpecTok::Int(v)) => Ok(SpecExpr::Imm(v)),
            Some(SpecTok::Var(name)) => {
                if let Some(pos_from_top) = self.bound_vars.iter().rev().position(|b| b == &name) {
                    return Ok(SpecExpr::BoundVar(pos_from_top));
                }
                if !self.defined.contains(&name) {
                    return Err(coded_err(
                        "E_SW_SPEC_UNKNOWN_VAR",
                        self.line_no,
                        format!("spec annotation references out-of-scope variable `{name}`"),
                    ));
                }
                let slot = self.slots.get(&name).copied().ok_or_else(|| {
                    coded_err(
                        "E_SW_SPEC_UNKNOWN_VAR",
                        self.line_no,
                        format!("spec annotation references undefined variable `{name}`"),
                    )
                })?;
                Ok(SpecExpr::Slot(slot))
            }
            Some(SpecTok::MemLoad(snapshot, width)) => {
                self.expect(&SpecTok::LBracket, "`[` after `mem.*`")?;
                let first = self.parse_expr()?;
                let (base, offset) = if matches!(self.peek(), Some(SpecTok::Comma)) {
                    self.next_tok();
                    let off = self.parse_expr()?;
                    (first, off)
                } else {
                    match first {
                        SpecExpr::BinOp { op: SpecArithOp::Add, lhs, rhs } => (*lhs, *rhs),
                        other => (other, SpecExpr::Imm(0)),
                    }
                };
                self.expect(&SpecTok::RBracket, "`]` closing memory read")?;
                Ok(SpecExpr::MemLoad {
                    snapshot,
                    width,
                    base: Box::new(base),
                    offset: Box::new(offset),
                })
            }
            other => Err(spec_err(
                self.line_no,
                format!("expected spec expression, got `{other:?}`"),
            )),
        }
    }
}

/// Parse a first-order `@post` or `@inv` predicate expression against an explicit variable scope.
pub fn parse_spec_pred(
    raw: &str,
    line_no: usize,
    mode: SpecScopeMode,
    slots: &BTreeMap<String, usize>,
    defined: &BTreeSet<String>,
) -> Result<SpecPred, AstError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(spec_err(line_no, "empty spec predicate"));
    }
    let tokens = lex_spec_tokens(trimmed, line_no)?;
    if tokens.is_empty() {
        return Err(spec_err(line_no, "empty spec predicate"));
    }
    let mut parser = SpecParser {
        tokens,
        pos: 0,
        line_no,
        mode,
        slots,
        defined,
        bound_vars: Vec::new(),
        depth: 0,
    };
    let pred = parser.parse_pred()?;
    if let Some(trailing) = parser.peek() {
        return Err(spec_err(
            line_no,
            format!("unexpected trailing token `{trailing:?}` in spec annotation"),
        ));
    }
    Ok(pred)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockMode { TopLevel, IfThen, ClosedOnly }

#[derive(Debug, PartialEq, Eq)]
enum BlockClose {
    Brace,
    ElseBrace,
    ElseIf { rest: String, line_no: usize },
}

struct SwParser<'a, R: CalleeLookup> {
    lines: Vec<(usize, String)>,
    pos: usize,
    resolver: &'a R,
    entry_pre: StoreWorldEntryPre,
    postconditions: Vec<PostAnnotation>,
    loop_invariants: Vec<LoopInvariant>,
    next_loop_idx: usize,
    slots: BTreeMap<String, usize>,
    defined: BTreeSet<String>,
    nesting_depth: usize,
    loop_depth: usize,
    next_slot: usize,
    callees: Vec<ResolvedBuiltinCallee>,
    sw_callees: Vec<ResolvedSwCallee>,
    sw_imports: Vec<ResolvedSwImport>,
    callee_by_hash: BTreeMap<String, usize>,
    sw_callee_by_hash: BTreeMap<(String, String), usize>,
    sw_import_by_id: BTreeMap<[u8; 32], usize>,
}

impl<'a, R: CalleeLookup> SwParser<'a, R> {
    fn new(src: &str, resolver: &'a R) -> Self {
        let cap = src.len().saturating_div(16).clamp(16, 4096);
        let mut lines = Vec::with_capacity(cap);
        for (idx, raw) in src.lines().enumerate() {
            let clean = strip_comment(raw).trim();
            if !clean.is_empty() {
                lines.push((idx.saturating_add(1), clean.to_string()));
            }
        }
        Self {
            lines,
            pos: 0,
            resolver,
            entry_pre: StoreWorldEntryPre::default(),
            postconditions: Vec::new(),
            loop_invariants: Vec::new(),
            next_loop_idx: 0,
            slots: BTreeMap::new(),
            defined: BTreeSet::new(),
            nesting_depth: 0,
            loop_depth: 0,
            next_slot: 4,
            callees: Vec::new(),
            sw_callees: Vec::new(),
            sw_imports: Vec::new(),
            callee_by_hash: BTreeMap::new(),
            sw_callee_by_hash: BTreeMap::new(),
            sw_import_by_id: BTreeMap::new(),
        }
    }

    fn next_unified_callee_idx(&self) -> usize {
        self.callees.len().saturating_add(self.sw_callees.len()).saturating_add(self.sw_imports.len())
    }

    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        s
    }

    fn define_var(&mut self, name: &str, line_no: usize) -> Result<usize, AstError> {
        let key = validate_var_name(name, line_no)?;
        let slot = if let Some(&s) = self.slots.get(&key) {
            s
        } else {
            let s = self.alloc_temp_slot();
            self.slots.insert(key.clone(), s);
            s
        };
        self.defined.insert(key);
        Ok(slot)
    }

    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, AstError> {
        let key = validate_var_name(name, line_no)?;
        if !self.defined.contains(&key) {
            return Err(coded_err("E_SW_UNINIT_VAR", line_no, format!("read of unassigned SSA variable `{name}`")));
        }
        self.slots.get(&key).copied()
            .ok_or_else(|| coded_err("E_SW_UNINIT_VAR", line_no, format!("undefined SSA variable `{name}`")))
    }

    fn resolve_operand(&mut self, tok: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<usize, AstError> {
        let t = tok.trim();
        if t.starts_with('%') {
            self.lookup_var(t, line_no)
        } else {
            let imm = parse_u64_imm(t, line_no)?;
            let tmp = self.alloc_temp_slot();
            stmts.push(StoreWorldStmt::SetConst { dst: tmp, imm });
            Ok(tmp)
        }
    }

    fn check_mutating_callee(&self, callee_pre: &StoreWorldEntryPre, label: &str, line_no: usize) -> Result<(), AstError> {
        let is_mutating = !callee_pre.writable_const.is_empty() || !callee_pre.writable_tables.is_empty();
        if is_mutating {
            let has_writable = !self.entry_pre.writable_const.is_empty() || !self.entry_pre.writable_tables.is_empty();
            if !self.entry_pre.has_world_token || !has_writable {
                return Err(coded_err(
                    "E_SW_WRITABLE_EXTENT_ESCAPE",
                    line_no,
                    format!("`call_sw` to mutating callee `{label}` requires caller world token and writable extent/table"),
                ));
            }
        }
        Ok(())
    }

    fn resolve_builtin_callee(&mut self, hash_selector: &str, arity: usize) -> Result<(usize, Blake3Hex), AstError> {
        let idx = self.next_unified_callee_idx();
        let resolved = self.resolver.resolve_builtin(hash_selector, arity, idx)?;
        let raw_hex = resolved.raw_text_blake3.clone();
        if let Some(&existing_idx) = self.callee_by_hash.get(raw_hex.as_str()) {
            return Ok((existing_idx, raw_hex));
        }
        self.callee_by_hash.insert(raw_hex.as_str().to_string(), idx);
        self.callees.push(resolved);
        Ok((idx, raw_hex))
    }

    fn resolve_sw_callee(&mut self, hash_selector: &str, arity: usize, line_no: usize) -> Result<(usize, Blake3Hex), AstError> {
        let idx = self.next_unified_callee_idx();
        match self.resolver.resolve_sw(hash_selector, arity, idx)? {
            ResolvedSwTarget::V2Import(imp) => {
                if imp.arity != arity {
                    return Err(coded_err(
                        "E_SW_CALLEE_ARITY_MISMATCH", line_no,
                        format!("`call_sw` to `{}` passes {arity} args, contract expects {}", imp.diagnostic_label, imp.arity),
                    ));
                }
                self.check_mutating_callee(&imp.entry_pre, &imp.diagnostic_label, line_no)?;
                let import_bytes = imp.import_id_hex.to_bytes_32()?;
                let import_hex = imp.import_id_hex.clone();
                if let Some(&existing_idx) = self.sw_import_by_id.get(&import_bytes) {
                    return Ok((existing_idx, import_hex));
                }
                self.sw_import_by_id.insert(import_bytes, idx);
                self.sw_imports.push(imp);
                Ok((idx, import_hex))
            }
            ResolvedSwTarget::V1Callee(swc) => {
                if swc.arity != arity {
                    return Err(coded_err(
                        "E_SW_CALLEE_ARITY_MISMATCH", line_no,
                        format!("`call_sw` to `{}` passes {arity} args, callee expects {}", swc.canonical_name, swc.arity),
                    ));
                }
                self.check_mutating_callee(&swc.entry_pre, &swc.canonical_name, line_no)?;
                let key = (swc.ssa_blake3.as_str().to_string(), swc.raw_text_blake3.as_str().to_string());
                let raw_hex = swc.raw_text_blake3.clone();
                if let Some(&existing_idx) = self.sw_callee_by_hash.get(&key) {
                    return Ok((existing_idx, raw_hex));
                }
                self.sw_callee_by_hash.insert(key, idx);
                self.sw_callees.push(swc);
                Ok((idx, raw_hex))
            }
        }
    }

    fn parse_pre_directive(entry_pre: &mut StoreWorldEntryPre, rest: &str, line_no: usize) -> Result<(), AstError> {
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        let Some(&kind) = tokens.first() else {
            return Err(parse_err(line_no, "empty `@pre` directive"));
        };
        match kind {
            "readable_const" | "writable_const" => {
                if tokens.len() != 3 {
                    return Err(parse_err(line_no, format!("expected `@pre {kind} <arg_idx> <bytes>`")));
                }
                let a = parse_arg_idx(tokens[1], line_no)?;
                let n = parse_u64_imm(tokens[2], line_no)?;
                if n >= (1u64 << 62) {
                    return Err(parse_err(line_no, format!("{kind} size {n} must be < 2^62")));
                }
                if kind == "readable_const" { entry_pre.readable_const.push((a, n)); }
                else { entry_pre.writable_const.push((a, n)); }
            }
            "readable_slice" => {
                if tokens.len() != 4 {
                    return Err(parse_err(line_no, "expected `@pre readable_slice <ptr_arg> <len_arg> <max_len>`"));
                }
                let (p, l, m) = (parse_arg_idx(tokens[1], line_no)?, parse_arg_idx(tokens[2], line_no)?, parse_u64_imm(tokens[3], line_no)?);
                if m >= (1u64 << 62) {
                    return Err(parse_err(line_no, format!("readable_slice max_len {m} must be < 2^62")));
                }
                entry_pre.readable_slices.push((p, l, m));
            }
            "writable_table" => {
                if tokens.len() != 5 {
                    return Err(parse_err(line_no, "expected `@pre writable_table <ptr_arg> <cap_arg> <stride> <max_cap>`"));
                }
                let ext = WritableTableExtent {
                    ptr_arg: parse_arg_idx(tokens[1], line_no)?,
                    cap_arg: parse_arg_idx(tokens[2], line_no)?,
                    elem_stride: parse_u64_imm(tokens[3], line_no)?,
                    max_cap: parse_u64_imm(tokens[4], line_no)?,
                };
                let _shift = ext.stride_shift()?;
                entry_pre.writable_tables.push(ext);
            }
            "arg_bounds" | "arg_bound" => {
                if tokens.len() != 4 {
                    return Err(parse_err(line_no, "expected `@pre arg_bounds <arg_idx> <lo> <hi>`"));
                }
                let (a, lo, hi) = (parse_arg_idx(tokens[1], line_no)?, parse_u64_imm(tokens[2], line_no)?, parse_u64_imm(tokens[3], line_no)?);
                if lo > hi {
                    return Err(parse_err(line_no, format!("arg_bounds lo ({lo}) > hi ({hi})")));
                }
                entry_pre.arg_bounds.push((a, lo, hi));
            }
            "has_world_token" => {
                if tokens.len() != 2 {
                    return Err(parse_err(line_no, "expected `@pre has_world_token <true|false>`"));
                }
                entry_pre.has_world_token = match tokens[1] {
                    "true" => true,
                    "false" => false,
                    other => return Err(parse_err(line_no, format!("expected true|false, got `{other}`"))),
                };
            }
            other => return Err(parse_err(line_no, format!("unsupported `@pre` directive `{other}`"))),
        }
        Ok(())
    }

    fn parse_fn_header(&mut self) -> Result<(String, usize), AstError> {
        let (line_no, header) = self.lines.get(self.pos).cloned()
            .ok_or_else(|| AstError::new("E_SW_PARSE", "empty StoreWorld .nssa source"))?;
        self.pos = self.pos.saturating_add(1);

        let rest = header.strip_prefix("fn ")
            .ok_or_else(|| parse_err(line_no, "expected `fn <name>(...) -> i64 {`"))?;
        let open_paren = rest.find('(').ok_or_else(|| parse_err(line_no, "missing `(` in fn header"))?;
        let close_paren = rest.find(')').ok_or_else(|| parse_err(line_no, "missing `)` in fn header"))?;
        if close_paren < open_paren {
            return Err(parse_err(line_no, "malformed parameter list in fn header"));
        }
        let fn_name = validate_ident(&rest[..open_paren], line_no)?;
        let ret_part = rest[close_paren.saturating_add(1)..].trim().strip_suffix('{')
            .ok_or_else(|| parse_err(line_no, "function header must end with `{`"))?;
        let ret_ty = ret_part.trim().strip_prefix("->").map(str::trim)
            .ok_or_else(|| parse_err(line_no, "function header must specify `-> i64 {`"))?;
        if ret_ty != "i64" {
            return Err(parse_err(line_no, format!("StoreWorld functions must return `i64`, got `{ret_ty}`")));
        }

        let params_str = rest[open_paren.saturating_add(1)..close_paren].trim();
        if params_str.is_empty() {
            return Err(parse_err(line_no, "function must declare 1..4 parameters"));
        }
        let mut arity = 0usize;
        for (slot_idx, raw_param) in params_str.split(',').enumerate() {
            if slot_idx >= 4 {
                return Err(parse_err(line_no, "System V ABI supports at most 4 parameters"));
            }
            arity = slot_idx.saturating_add(1);
            let p = raw_param.trim();
            let name = if let Some(v) = p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf ")) {
                v.trim()
            } else if let Some((v, ty)) = p.split_once(':') {
                if ty.trim() != "i64" {
                    return Err(parse_err(line_no, format!("unsupported parameter type `{}`", ty.trim())));
                }
                v.trim()
            } else {
                return Err(parse_err(line_no, format!("invalid parameter syntax `{p}`")));
            };
            let vname = validate_var_name(name, line_no)?;
            if self.slots.insert(vname.clone(), slot_idx).is_some() {
                return Err(parse_err(line_no, format!("duplicate parameter `{vname}`")));
            }
            self.defined.insert(vname);
        }
        Ok((fn_name, arity))
    }

    fn parse_program(&mut self) -> Result<StoreWorldSsaProgram, AstError> {
        let mut entry_pre = StoreWorldEntryPre::default();
        let mut pending_posts: Vec<(usize, String)> = Vec::new();
        while let Some((line_no, line)) = self.lines.get(self.pos).cloned() {
            if let Some(rest) = line.strip_prefix("@pre ") {
                Self::parse_pre_directive(&mut entry_pre, rest.trim(), line_no)?;
                self.pos = self.pos.saturating_add(1);
            } else if line == "@pre" {
                return Err(parse_err(line_no, "empty `@pre` directive"));
            } else if let Some(rest) = line.strip_prefix("@post ") {
                if pending_posts.len() >= MAX_SPEC_ANNOTATIONS {
                    return Err(spec_err(line_no, format!("too many `@post` annotations (cap {MAX_SPEC_ANNOTATIONS})")));
                }
                pending_posts.push((line_no, rest.trim().to_string()));
                self.pos = self.pos.saturating_add(1);
            } else if line == "@post" {
                return Err(spec_err(line_no, "empty `@post` directive"));
            } else if line == "@inv" || line.starts_with("@inv ") {
                return Err(coded_err("E_SW_ORPHAN_INV", line_no, "`@inv` is only permitted immediately before a `for` loop"));
            } else {
                break;
            }
        }
        self.entry_pre = entry_pre.clone();

        let (fn_name, arity) = self.parse_fn_header()?;
        for (post_line, raw_post) in pending_posts {
            let pred = parse_spec_pred(
                &raw_post,
                post_line,
                SpecScopeMode::Postcondition,
                &self.slots,
                &self.defined,
            )?;
            self.postconditions.push(PostAnnotation { pred });
        }
        let (stmts, ret_opt, _close) = self.parse_block(BlockMode::TopLevel)?;
        if let Some((trail_line, trailing)) = self.lines.get(self.pos) {
            return Err(coded_err(
                "E_SW_TRAILING_SOURCE", *trail_line,
                format!("unexpected trailing source after top-level `}}`: `{trailing}`"),
            ));
        }
        let ret_slot = ret_opt
            .ok_or_else(|| AstError::new("E_SW_PARSE", "function body missing terminal `ret <operand>`"))?;
        let num_slots = self.next_slot.max(4);
        if num_slots > MAX_SW_SLOTS {
            return Err(AstError::new("E_SW_PARSE", format!("function uses {num_slots} slots (exceeds cap {MAX_SW_SLOTS})")));
        }
        let frame_bytes = num_slots
            .checked_mul(8)
            .map(|b| b.div_ceil(16).saturating_mul(16))
            .ok_or_else(|| AstError::new("E_SW_PARSE", "frame_bytes overflow"))?;
        let body = seq_sw_stmts(stmts);
        let ssa_blake3 = compute_store_world_ssa_blake3(StoreWorldHashInputs {
            arity, num_slots, frame_bytes, ret_slot, body: &body, entry_pre: &entry_pre,
            callees: &self.callees, sw_callees: &self.sw_callees, sw_imports: &self.sw_imports,
        })?;

        Ok(StoreWorldSsaProgram {
            fn_name, arity, num_slots, frame_bytes, body, ret_slot, entry_pre,
            postconditions: self.postconditions.clone(),
            loop_invariants: self.loop_invariants.clone(),
            callees: self.callees.clone(),
            sw_callees: self.sw_callees.clone(),
            sw_imports: self.sw_imports.clone(),
            ssa_blake3,
            _def_init_checked: CheckedDefInit,
        })
    }

    fn parse_close_brace(mode: BlockMode, line: &str, after_brace: &str, line_no: usize) -> Result<BlockClose, AstError> {
        match mode {
            BlockMode::TopLevel => Err(coded_err(
                "E_SW_TRAILING_SOURCE", line_no,
                format!("unexpected trailing source after top-level `}}`: `{line}`"),
            )),
            BlockMode::ClosedOnly => Err(parse_err(line_no, format!("unexpected tokens after `}}`: `{line}`"))),
            BlockMode::IfThen => {
                if let Some(after_else) = after_brace.strip_prefix("else") {
                    if after_else.trim() == "{" {
                        return Ok(BlockClose::ElseBrace);
                    }
                    if let Some(else_if_rest) = after_else
                        .strip_prefix(char::is_whitespace)
                        .map(str::trim_start)
                        .and_then(|s| s.strip_prefix("if"))
                        .and_then(|s| s.strip_prefix(char::is_whitespace))
                    {
                        return Ok(BlockClose::ElseIf { rest: else_if_rest.trim_start().to_string(), line_no });
                    }
                }
                Err(parse_err(line_no, format!("unexpected tokens after `}}`: `{line}`")))
            }
        }
    }

    fn parse_block(&mut self, mode: BlockMode) -> Result<(Vec<StoreWorldStmt>, Option<usize>, BlockClose), AstError> {
        let is_top_level = mode == BlockMode::TopLevel;
        let mut stmts = Vec::with_capacity(self.lines.len().saturating_sub(self.pos).min(64));
        let mut ret_slot: Option<usize> = None;
        let mut pending_invs: Vec<(usize, String)> = Vec::new();

        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone();
            self.pos = self.pos.saturating_add(1);

            if line == "}" {
                if let Some((inv_line, _)) = pending_invs.first() {
                    return Err(coded_err("E_SW_ORPHAN_INV", *inv_line, "`@inv` must be immediately followed by a `for` loop"));
                }
                return Ok((stmts, ret_slot, BlockClose::Brace));
            }
            if let Some(after_brace) = line.strip_prefix('}') {
                if let Some((inv_line, _)) = pending_invs.first() {
                    return Err(coded_err("E_SW_ORPHAN_INV", *inv_line, "`@inv` must be immediately followed by a `for` loop"));
                }
                let close = Self::parse_close_brace(mode, &line, after_brace.trim(), line_no)?;
                return Ok((stmts, ret_slot, close));
            }
            if is_top_level && ret_slot.is_some() {
                return Err(coded_err("E_SW_UNREACHABLE_AFTER_RET", line_no, format!("statement `{line}` after terminal `ret` is unreachable")));
            }
            if line == "@post" || line.starts_with("@post ") {
                return Err(coded_err("E_SW_SPEC_MISPLACED", line_no, "`@post` is only permitted before the `fn` header"));
            }
            if line == "@inv" {
                return Err(spec_err(line_no, "empty `@inv` directive"));
            }
            if let Some(rest) = line.strip_prefix("@inv ") {
                let total = self.loop_invariants.len().saturating_add(pending_invs.len());
                if total >= MAX_SPEC_ANNOTATIONS {
                    return Err(spec_err(line_no, format!("too many `@inv` annotations (cap {MAX_SPEC_ANNOTATIONS})")));
                }
                pending_invs.push((line_no, rest.trim().to_string()));
                continue;
            }
            if let Some(rest) = line.strip_prefix("for ") {
                let invs = core::mem::take(&mut pending_invs);
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts, invs)?;
                stmts.push(stmt);
                continue;
            }
            if let Some((inv_line, _)) = pending_invs.first() {
                return Err(coded_err("E_SW_ORPHAN_INV", *inv_line, "`@inv` must be immediately followed by a `for` loop"));
            }
            if let Some(arg) = line.strip_prefix("ret ") {
                if !is_top_level {
                    return Err(parse_err(line_no, "`ret` is only permitted at function top level"));
                }
                ret_slot = Some(self.resolve_operand(arg, line_no, &mut stmts)?);
            } else if line == "ret" {
                return Err(parse_err(line_no, "`ret` requires a return operand"));
            } else if let Some(rest) = line.strip_prefix("if ") {
                let stmt = self.parse_if_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
            } else if line == "break_if" {
                return Err(parse_err(line_no, "`break_if` requires a condition operand"));
            } else if let Some(arg) = line.strip_prefix("break_if ") {
                if self.loop_depth == 0 {
                    return Err(coded_err("E_SW_BREAK_OUTSIDE_LOOP", line_no, "`break_if` is only permitted inside a `for` loop"));
                }
                let cond_slot = self.resolve_operand(arg, line_no, &mut stmts)?;
                stmts.push(StoreWorldStmt::BreakIf { cond_slot });
            } else if let Some(rest) = line.strip_prefix("buf.store_be.") {
                self.parse_buf_store(ByteOrder::BigEndian, rest, line_no, &mut stmts)?;
            } else if let Some(rest) = line.strip_prefix("buf.store.") {
                self.parse_buf_store(ByteOrder::LittleEndian, rest, line_no, &mut stmts)?;
            } else {
                let assign_line = line.strip_prefix("let mut ").or_else(|| line.strip_prefix("set ")).unwrap_or(&line);
                let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') else {
                    return Err(parse_err(line_no, format!("unrecognized statement `{line}`")));
                };
                self.parse_assignment(lhs_raw.trim(), rhs_raw.trim(), line_no, &mut stmts)?;
            }
        }
        Err(AstError::new("E_SW_PARSE", "unexpected EOF before closing `}`"))
    }

    fn parse_assignment(&mut self, lhs: &str, rhs: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        if let Some(rest) = rhs.strip_prefix("call_sw ") {
            let stmt = self.parse_call_sw_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
        } else if let Some(rest) = rhs.strip_prefix("call ") {
            let stmt = self.parse_call_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
        } else if let Some(rest) = rhs.strip_prefix("buf.load_be.") {
            self.parse_buf_load(ByteOrder::BigEndian, lhs, rest, line_no, stmts)?;
        } else if let Some(rest) = rhs.strip_prefix("buf.load.") {
            self.parse_buf_load(ByteOrder::LittleEndian, lhs, rest, line_no, stmts)?;
        } else if let Some(rest) = rhs.strip_prefix("i64.") {
            self.parse_i64_binop(lhs, rest, line_no, stmts)?;
        } else if let Some(imm_str) = rhs.strip_prefix("const ") {
            let imm = parse_u64_imm(imm_str.trim(), line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::SetConst { dst, imm });
        } else if let Some(src_str) = rhs.strip_prefix("copy ") {
            let src = self.lookup_var(src_str.trim(), line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::Copy { dst, src });
        } else if rhs.starts_with('%') {
            let src = self.lookup_var(rhs, line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::Copy { dst, src });
        } else {
            let imm = parse_u64_imm(rhs, line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::SetConst { dst, imm });
        }
        Ok(())
    }

    fn parse_call_args(&mut self, args_str: &str, line_no: usize, err_code: &str, stmts: &mut Vec<StoreWorldStmt>) -> Result<Vec<usize>, AstError> {
        let mut arg_slots = Vec::with_capacity(4);
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                if arg_slots.len() >= 4 {
                    return Err(coded_err(err_code, line_no, "call passes >4 args (System V ABI max is 4)"));
                }
                arg_slots.push(self.resolve_operand(raw_arg.trim(), line_no, stmts)?);
            }
        }
        Ok(arg_slots)
    }

    fn parse_call_rhs(&mut self, lhs: &str, call_expr: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        let (hash_selector, args_str) = split_call_syntax(call_expr, line_no, "call", "E_CALL_UNKNOWN_HASH")?;
        let args = self.parse_call_args(args_str, line_no, "E_CALL_ARITY_MISMATCH", stmts)?;
        let (callee_idx, callee_hash) = self.resolve_builtin_callee(hash_selector, args.len())?;
        let dst = self.define_var(lhs, line_no)?;
        Ok(StoreWorldStmt::Call { dst, callee_idx, callee_hash, args })
    }

    fn parse_call_sw_rhs(&mut self, lhs: &str, call_expr: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        let (hash_selector, args_str) = split_call_syntax(call_expr, line_no, "call_sw", "E_SW_CALLEE_UNKNOWN_HASH")?;
        let args = self.parse_call_args(args_str, line_no, "E_SW_CALLEE_ARITY_MISMATCH", stmts)?;
        if args.is_empty() {
            return Err(coded_err("E_SW_CALLEE_ARITY_MISMATCH", line_no, "call_sw passes 0 args (System V ABI requires 1..=4)"));
        }
        let (callee_idx, callee_hash) = self.resolve_sw_callee(hash_selector, args.len(), line_no)?;
        let dst = self.define_var(lhs, line_no)?;
        Ok(StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args })
    }

    fn parse_buf_load(&mut self, order: ByteOrder, lhs: &str, rest: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        let (rc, rest) = strip_region_class(rest);
        let (width_tok, ops) = rest.split_once(char::is_whitespace)
            .ok_or_else(|| parse_err(line_no, format!("invalid load syntax `{rest}`")))?;
        let width = match width_tok.trim() {
            "u8" => LoadWidth::U8, "u16" => LoadWidth::U16, "u32" => LoadWidth::U32, "u64" => LoadWidth::U64,
            other => return Err(parse_err(line_no, format!("unsupported load width `{other}`"))),
        };
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 2 {
            return Err(parse_err(line_no, "buf.load expects `<base>, <idx>`"));
        }
        let base = self.resolve_operand(parts[0], line_no, stmts)?;
        let idx = self.resolve_operand(parts[1], line_no, stmts)?;
        let dst = self.define_var(lhs, line_no)?;
        match order {
            ByteOrder::BigEndian => stmts.push(StoreWorldStmt::LoadBE { rc, width, dst, base, idx }),
            ByteOrder::LittleEndian => stmts.push(StoreWorldStmt::Load { rc, width, dst, base, idx }),
        }
        Ok(())
    }

    fn parse_buf_store(&mut self, order: ByteOrder, rest: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        let (rc, rest) = strip_region_class(rest);
        let (width_tok, ops) = rest.split_once(char::is_whitespace)
            .ok_or_else(|| parse_err(line_no, format!("invalid store syntax `{rest}`")))?;
        let width = match width_tok.trim() {
            "u8" => StoreWidth::U8, "u16" => StoreWidth::U16, "u32" => StoreWidth::U32, "u64" => StoreWidth::U64,
            other => return Err(parse_err(line_no, format!("unsupported store width `{other}`"))),
        };
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 3 {
            return Err(parse_err(line_no, "buf.store expects `<base>, <idx>, <val>`"));
        }
        let base = self.resolve_operand(parts[0], line_no, stmts)?;
        let idx = self.resolve_operand(parts[1], line_no, stmts)?;
        let val = self.resolve_operand(parts[2], line_no, stmts)?;
        match order {
            ByteOrder::BigEndian => stmts.push(StoreWorldStmt::StoreBE { rc, width, base, idx, val }),
            ByteOrder::LittleEndian => stmts.push(StoreWorldStmt::Store { rc, width, base, idx, val }),
        }
        Ok(())
    }

    fn parse_i64_binop(&mut self, lhs_var: &str, rest: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        let (op_name, ops) = rest.split_once(char::is_whitespace)
            .ok_or_else(|| parse_err(line_no, format!("invalid `i64.{rest}`")))?;
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 2 {
            return Err(parse_err(line_no, format!("`i64.{op_name}` expects two comma-separated operands")));
        }
        let lhs = self.resolve_operand(parts[0], line_no, stmts)?;
        let rhs = self.resolve_operand(parts[1], line_no, stmts)?;
        let (op, a, b) = match op_name.trim() {
            "add" => (ScalarBinOp::Add, lhs, rhs), "sub" => (ScalarBinOp::Sub, lhs, rhs),
            "mul" => (ScalarBinOp::Mul, lhs, rhs), "and" => (ScalarBinOp::Band, lhs, rhs),
            "or" => (ScalarBinOp::Bor, lhs, rhs), "xor" => (ScalarBinOp::Bxor, lhs, rhs),
            "shl" => (ScalarBinOp::Shl, lhs, rhs), "shr" => (ScalarBinOp::Shr, lhs, rhs),
            "eq" => (ScalarBinOp::Eq, lhs, rhs), "ne" => (ScalarBinOp::Ne, lhs, rhs),
            "ult" => (ScalarBinOp::Ult, lhs, rhs), "ule" => (ScalarBinOp::Ule, lhs, rhs),
            "ugt" => (ScalarBinOp::Ult, rhs, lhs), "uge" => (ScalarBinOp::Ule, rhs, lhs),
            "lt" | "slt" => (ScalarBinOp::Slt, lhs, rhs), "le" | "sle" => (ScalarBinOp::Sle, lhs, rhs),
            "gt" | "sgt" => (ScalarBinOp::Slt, rhs, lhs), "ge" | "sge" => (ScalarBinOp::Sle, rhs, lhs),
            other => return Err(parse_err(line_no, format!("unsupported binary op `i64.{other}`"))),
        };
        let dst = self.define_var(lhs_var, line_no)?;
        stmts.push(StoreWorldStmt::BinOp { op, dst, lhs: a, rhs: b });
        Ok(())
    }

    fn parse_if_stmt(&mut self, rest: &str, line_no: usize, outer_stmts: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        if self.nesting_depth >= MAX_SW_NESTING_DEPTH {
            return Err(coded_err("E_SW_NESTING_TOO_DEEP", line_no, format!("control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}")));
        }
        let cond_str = rest.strip_suffix('{')
            .ok_or_else(|| parse_err(line_no, "`if` header must end with `{`"))?
            .trim();
        let cond = self.resolve_operand(cond_str, line_no, outer_stmts)?;

        let pre_defined = self.defined.clone();
        self.nesting_depth = self.nesting_depth.saturating_add(1);
        let (then_stmts, _, close) = match self.parse_block(BlockMode::IfThen) {
            Ok(v) => v,
            Err(e) => { self.nesting_depth = self.nesting_depth.saturating_sub(1); return Err(e); }
        };
        let then_defined = self.defined.clone();

        let else_body = match close {
            BlockClose::Brace => { self.defined = pre_defined; StoreWorldStmt::Nop }
            BlockClose::ElseBrace => {
                self.defined = pre_defined;
                let (else_stmts, _, _) = match self.parse_block(BlockMode::ClosedOnly) {
                    Ok(v) => v,
                    Err(e) => { self.nesting_depth = self.nesting_depth.saturating_sub(1); return Err(e); }
                };
                self.defined = then_defined.intersection(&self.defined).cloned().collect();
                seq_sw_stmts(else_stmts)
            }
            BlockClose::ElseIf { rest: else_if_rest, line_no: else_if_line } => {
                self.defined = pre_defined;
                let mut else_stmts = Vec::new();
                let nested = match self.parse_if_stmt(&else_if_rest, else_if_line, &mut else_stmts) {
                    Ok(stmt) => stmt,
                    Err(e) => { self.nesting_depth = self.nesting_depth.saturating_sub(1); return Err(e); }
                };
                else_stmts.push(nested);
                self.defined = then_defined.intersection(&self.defined).cloned().collect();
                seq_sw_stmts(else_stmts)
            }
        };
        self.nesting_depth = self.nesting_depth.saturating_sub(1);
        Ok(StoreWorldStmt::IfNz { cond, then_body: Box::new(seq_sw_stmts(then_stmts)), else_body: Box::new(else_body) })
    }

    fn parse_for_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        outer_stmts: &mut Vec<StoreWorldStmt>,
        pending_invs: Vec<(usize, String)>,
    ) -> Result<StoreWorldStmt, AstError> {
        if self.nesting_depth >= MAX_SW_NESTING_DEPTH {
            return Err(coded_err("E_SW_NESTING_TOO_DEEP", line_no, format!("control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}")));
        }
        let header = rest.strip_suffix('{')
            .ok_or_else(|| parse_err(line_no, "`for` header must end with `{`"))?
            .trim();
        let (iter_raw, range_raw) = header.split_once(" in ")
            .ok_or_else(|| parse_err(line_no, "expected `for %i in 0..<count> {`"))?;
        let count_tok = range_raw.trim().strip_prefix("0..")
            .ok_or_else(|| parse_err(line_no, format!("`for` range must start with `0..`, got `{range_raw}`")))?;
        let count_slot = self.resolve_operand(count_tok.trim(), line_no, outer_stmts)?;
        let pre_defined = self.defined.clone();
        let iter_slot = self.define_var(iter_raw.trim(), line_no)?;
        if iter_slot == count_slot {
            self.defined = pre_defined;
            return Err(parse_err(line_no, "`for` iterator slot must differ from count slot"));
        }
        let loop_idx = self.next_loop_idx;
        self.next_loop_idx = self.next_loop_idx.saturating_add(1);
        for (inv_line, raw_inv) in pending_invs {
            let pred = parse_spec_pred(
                &raw_inv,
                inv_line,
                SpecScopeMode::LoopInvariant,
                &self.slots,
                &self.defined,
            )?;
            self.loop_invariants.push(LoopInvariant {
                loop_idx,
                iter_slot,
                count_slot,
                pred,
            });
        }
        self.nesting_depth = self.nesting_depth.saturating_add(1);
        self.loop_depth = self.loop_depth.saturating_add(1);
        let body_res = self.parse_block(BlockMode::ClosedOnly);
        self.loop_depth = self.loop_depth.saturating_sub(1);
        self.nesting_depth = self.nesting_depth.saturating_sub(1);
        let (body_stmts, _, _) = body_res?;
        self.defined = pre_defined;
        Ok(StoreWorldStmt::ForLoop { count_slot, iter_slot, body: Box::new(seq_sw_stmts(body_stmts)) })
    }
}

/// Parse a `StoreWorld` `.nssa` source string using a caller-supplied [`CalleeLookup`] resolver.
pub fn parse_store_world_ssa_with_resolver<R: CalleeLookup>(
    src: &str,
    resolver: &R,
) -> Result<StoreWorldSsaProgram, AstError> {
    if src.len() > MAX_STORE_WORLD_SSA_BYTES {
        return Err(AstError::new(
            "E_SW_PARSE",
            format!("StoreWorld .nssa source size {} exceeds limit {}", src.len(), MAX_STORE_WORLD_SSA_BYTES),
        ));
    }
    let mut parser = SwParser::new(src, resolver);
    parser.parse_program()
}

/// Parse a leaf `StoreWorld` `.nssa` source string (zero external `call`/`call_sw` edges).
pub fn parse_store_world_ssa(src: &str) -> Result<StoreWorldSsaProgram, AstError> {
    parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::merkle::compute_spec_annotations_blake3;

    #[test]
    fn mem_fill_annotated_matches_unannotated_hash_and_parses_structured_spec() {
        let plain = include_str!("../../../fixtures/pilot/mem_fill.nssa");
        let annotated = include_str!("../../../fixtures/pilot/mem_fill_annotated.nssa");
        let p_plain = parse_store_world_ssa(plain).expect("parse mem_fill.nssa");
        let p_ann = parse_store_world_ssa(annotated).expect("parse mem_fill_annotated.nssa");

        assert_eq!(p_plain.ssa_blake3(), p_ann.ssa_blake3(), "annotations must not alter executable ssa_blake3");
        assert_eq!(p_plain.body(), p_ann.body(), "annotations must not alter executable body AST");
        assert!(p_plain.postconditions().is_empty());
        assert!(p_plain.loop_invariants().is_empty());
        assert_eq!(p_ann.postconditions().len(), 3);
        assert_eq!(p_ann.loop_invariants().len(), 3);

        assert_eq!(
            p_ann.postconditions()[0].pred,
            SpecPred::Cmp {
                op: SpecCmpOp::Eq,
                lhs: SpecExpr::Ret,
                rhs: SpecExpr::Slot(2),
            }
        );
        assert_eq!(
            p_ann.postconditions()[1].pred,
            SpecPred::ForallRange {
                lo: SpecExpr::Imm(0),
                hi: SpecExpr::Slot(2),
                body: Box::new(SpecPred::Cmp {
                    op: SpecCmpOp::Eq,
                    lhs: SpecExpr::MemLoad {
                        snapshot: SpecMemSnapshot::Current,
                        width: LoadWidth::U8,
                        base: Box::new(SpecExpr::Slot(1)),
                        offset: Box::new(SpecExpr::BoundVar(0)),
                    },
                    rhs: SpecExpr::BinOp {
                        op: SpecArithOp::Band,
                        lhs: Box::new(SpecExpr::Slot(3)),
                        rhs: Box::new(SpecExpr::Imm(255)),
                    },
                }),
            }
        );
        assert_eq!(
            p_ann.postconditions()[2].pred,
            SpecPred::WritesOnly {
                base: SpecExpr::Slot(1),
                lo: SpecExpr::Imm(0),
                hi: SpecExpr::Slot(2),
            }
        );
        for inv in p_ann.loop_invariants() {
            assert_eq!(inv.loop_idx, 0);
            assert_eq!(inv.count_slot, 2);
            assert_eq!(inv.iter_slot, 6);
        }
        assert_eq!(
            p_ann.loop_invariants()[0].pred,
            SpecPred::Cmp {
                op: SpecCmpOp::Ule,
                lhs: SpecExpr::Slot(6),
                rhs: SpecExpr::Slot(2),
            }
        );
    }

    #[test]
    fn spec_annotations_digest_is_alpha_invariant_and_tamper_sensitive() {
        let src_a = r#"
@pre readable_const 0 8
@post ret == %len && (forall %j in 0..%len: mem.u8[%out + %j] == (%val & 0xff))
@post preserved %ro[0..8)
fn f_a(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %m = const 255
  %b = i64.and %val, %m
  @inv %i <= %len
  @inv forall %k in 0..%i: mem.u8[%out + %k] == %b
  for %i in 0..%len {
    buf.store.u8 %out, %i, %b
  }
  ret %len
}
"#;
        let src_b = r#"
@pre readable_const 0 8
@post ret == %n && (forall %idx in 0..%n: mem.u8[%dst + %idx] == (%v & 255))
@post preserved %hdr[0..8)
fn f_renamed(buf.u8 %hdr, buf.u8 %dst, %n: i64, %v: i64) -> i64 {
  %mask = const 0xff
  %fill = i64.and %v, %mask
  @inv %t <= %n
  @inv forall %q in 0..%t: mem.u8[%dst + %q] == %fill
  for %t in 0..%n {
    buf.store.u8 %dst, %t, %fill
  }
  ret %n
}
"#;
        let src_tampered = src_a.replace("0xff", "0xfe");
        let pa = parse_store_world_ssa(src_a).expect("parse a");
        let pb = parse_store_world_ssa(src_b).expect("parse b");
        let pt = parse_store_world_ssa(&src_tampered).expect("parse tampered");

        let da = compute_spec_annotations_blake3(pa.postconditions(), pa.loop_invariants()).expect("da");
        let db = compute_spec_annotations_blake3(pb.postconditions(), pb.loop_invariants()).expect("db");
        let dt = compute_spec_annotations_blake3(pt.postconditions(), pt.loop_invariants()).expect("dt");

        assert_eq!(da, db, "alpha-renamed variables and quantifier binders must keep identical spec digest");
        assert_ne!(da, dt, "mutating @post constant must change spec digest");
    }

    #[test]
    fn spec_annotations_fail_closed_on_malformed_and_misplaced_syntax() {
        let cases: &[(&str, &str)] = &[
            (
                "@post\nfn f(%x: i64) -> i64 {\n  ret %x\n}\n",
                "E_SW_SPEC_PARSE",
            ),
            (
                "@post ret == %x extra_tok\nfn f(%x: i64) -> i64 {\n  ret %x\n}\n",
                "E_SW_SPEC_PARSE",
            ),
            (
                "@post ret == %missing\nfn f(%x: i64) -> i64 {\n  ret %x\n}\n",
                "E_SW_SPEC_UNKNOWN_VAR",
            ),
            (
                "@post forall %x in 0..10: %x < 10\nfn f(%x: i64) -> i64 {\n  ret %x\n}\n",
                "E_SW_SPEC_SHADOW_VAR",
            ),
            (
                "@inv %x == 0\nfn f(%x: i64) -> i64 {\n  ret %x\n}\n",
                "E_SW_ORPHAN_INV",
            ),
            (
                "fn f(%x: i64) -> i64 {\n  @post ret == %x\n  ret %x\n}\n",
                "E_SW_SPEC_MISPLACED",
            ),
            (
                "fn f(%x: i64) -> i64 {\n  @inv\n  for %i in 0..%x {\n  }\n  ret %x\n}\n",
                "E_SW_SPEC_PARSE",
            ),
            (
                "fn f(%x: i64) -> i64 {\n  @inv ret == %x\n  for %i in 0..%x {\n  }\n  ret %x\n}\n",
                "E_SW_SPEC_INVALID_RET",
            ),
            (
                "fn f(%x: i64) -> i64 {\n  @inv %x <= 10\n  %y = const 1\n  ret %y\n}\n",
                "E_SW_ORPHAN_INV",
            ),
            (
                "fn f(%x: i64) -> i64 {\n  @inv %i <= %x\n  ret %x\n}\n",
                "E_SW_ORPHAN_INV",
            ),
            (
                "fn f(%x: i64) -> i64 {\n  @inv %not_yet_defined == 0\n  for %i in 0..%x {\n    %not_yet_defined = const 0\n  }\n  ret %x\n}\n",
                "E_SW_SPEC_UNKNOWN_VAR",
            ),
            (
                "@post writes_only %p[0..%n]\nfn f(buf.u8 %p, %n: i64) -> i64 {\n  ret %n\n}\n",
                "E_SW_SPEC_PARSE",
            ),
            (
                "@post old.mem.u128[%p + 0] == 0\nfn f(buf.u8 %p) -> i64 {\n  ret 0\n}\n",
                "E_SW_SPEC_PARSE",
            ),
        ];
        for &(src, expected_code) in cases {
            let err = parse_store_world_ssa(src)
                .expect_err(&format!("expected failure `{expected_code}` for:\n{src}"));
            assert_eq!(
                err.code, expected_code,
                "wrong error code for:\n{src}\ngot: {err}"
            );
        }

        // Deep nesting > MAX_SPEC_DEPTH must fail closed with E_SW_SPEC_TOO_DEEP.
        let mut deep = String::from("@post ");
        for _ in 0..40 {
            deep.push('(');
        }
        deep.push_str("ret == %x");
        for _ in 0..40 {
            deep.push(')');
        }
        deep.push_str("\nfn f(%x: i64) -> i64 {\n  ret %x\n}\n");
        assert_eq!(
            parse_store_world_ssa(&deep).expect_err("deep spec must fail").code,
            "E_SW_SPEC_TOO_DEEP"
        );
    }
}
