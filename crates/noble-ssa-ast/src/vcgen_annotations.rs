#![forbid(unsafe_code)]
//! Experimental optional `@post` / `@inv` first-order annotation AST, parser, and Merkle digest
//! (`experimental-vcgen-annotations` feature — strictly excluded from the default Option B PCC TCB).

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use crate::ast::{AstError, Blake3Hex, LoadWidth};
use crate::merkle::blake3_domain;
use crate::parser::{coded_err, parse_u64_imm, validate_var_name};

pub const MAX_SPEC_DEPTH: usize = 32;
pub const MAX_SPEC_ANNOTATIONS: usize = 256;
pub const SPEC_ANNOTATIONS_DOMAIN: &str = "noble-spec-annotations/v1";

/// Closed scope selector distinguishing function `@post` annotations from loop `@inv` annotations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecScopeMode {
    /// Function-level `@post` annotation (`ret` permitted; parameters in scope).
    Postcondition,
    /// Loop-header `@inv` annotation (`ret` forbidden; pre-loop vars + loop iterator in scope).
    LoopInvariant,
}

/// Binary arithmetic / bitwise operator permitted inside first-order `@post` and `@inv` terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecArithOp {
    Add,
    Sub,
    Mul,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
}

impl SpecArithOp {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Mul => 3,
            Self::Band => 4,
            Self::Bor => 5,
            Self::Bxor => 6,
            Self::Shl => 7,
            Self::Shr => 8,
        }
    }
}

/// Comparison operator permitted inside first-order `@post` and `@inv` predicates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecCmpOp {
    Eq,
    Ne,
    Ule,
    Ult,
    Uge,
    Ugt,
}

impl SpecCmpOp {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Eq => 1,
            Self::Ne => 2,
            Self::Ule => 3,
            Self::Ult => 4,
            Self::Uge => 5,
            Self::Ugt => 6,
        }
    }
}

/// Memory snapshot selector inside `@post`/`@inv` memory reads (`mem.*` vs `old.mem.*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecMemSnapshot {
    Current,
    EntryOld,
}

impl SpecMemSnapshot {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Current => 1,
            Self::EntryOld => 2,
        }
    }
}

/// First-order 64-bit scalar / memory term inside `@post` and `@inv` annotations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecExpr {
    /// Resolved SSA variable slot (`%x` -> slot index).
    Slot(usize),
    /// Alpha-normalized De Bruijn index for a `forall`-bound quantifier variable (0 = innermost).
    BoundVar(usize),
    /// Function return value (`ret`, valid only in `@post`).
    Ret,
    /// 64-bit unsigned integer immediate.
    Imm(u64),
    /// Binary arithmetic or bitwise operation.
    BinOp {
        op: SpecArithOp,
        lhs: Box<SpecExpr>,
        rhs: Box<SpecExpr>,
    },
    /// Typed memory read `mem.uN[base + offset]` or `old.mem.uN[base + offset]`.
    MemLoad {
        snapshot: SpecMemSnapshot,
        width: LoadWidth,
        base: Box<SpecExpr>,
        offset: Box<SpecExpr>,
    },
}

/// First-order predicate AST for optional `@post` and `@inv` annotations on NSSA.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecPred {
    /// Scalar comparison (`lhs <op> rhs`).
    Cmp {
        op: SpecCmpOp,
        lhs: SpecExpr,
        rhs: SpecExpr,
    },
    /// Logical conjunction (`lhs && rhs`).
    And(Box<SpecPred>, Box<SpecPred>),
    /// Logical implication (`lhs => rhs`).
    Implies(Box<SpecPred>, Box<SpecPred>),
    /// Bounded universal quantification (`forall %j in lo..hi: body`).
    ForallRange {
        lo: SpecExpr,
        hi: SpecExpr,
        body: Box<SpecPred>,
    },
    /// Write-footprint frame predicate (`writes_only base[lo..hi)`).
    WritesOnly {
        base: SpecExpr,
        lo: SpecExpr,
        hi: SpecExpr,
    },
    /// Unmodified-region preservation predicate (`preserved base[lo..hi)`).
    Preserved {
        base: SpecExpr,
        lo: SpecExpr,
        hi: SpecExpr,
    },
}

/// Structured optional function postcondition (`@post <pred>`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PostAnnotation {
    pub pred: SpecPred,
}

/// Structured optional loop invariant (`@inv <pred>`) bound to a `for` loop in pre-order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopInvariant {
    pub loop_idx: usize,
    pub iter_slot: usize,
    pub count_slot: usize,
    pub pred: SpecPred,
}

/// Closed outcome for parser directive interception hooks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DirectiveStep {
    Handled,
    NotDirective,
}

/// Feature-gated parser accumulator for `@post` and `@inv` annotations.
#[derive(Clone, Debug, Default)]
pub(crate) struct VcGenParserState {
    pending_posts: Vec<(usize, String)>,
    pub(crate) postconditions: Vec<PostAnnotation>,
    pub(crate) loop_invariants: Vec<LoopInvariant>,
    next_loop_idx: usize,
}

impl VcGenParserState {
    pub(crate) fn try_parse_top_directive(
        &mut self,
        line: &str,
        line_no: usize,
    ) -> Result<DirectiveStep, AstError> {
        if let Some(rest) = line.strip_prefix("@post ") {
            if self.pending_posts.len() >= MAX_SPEC_ANNOTATIONS {
                return Err(spec_err(
                    line_no,
                    format!("too many `@post` annotations (cap {MAX_SPEC_ANNOTATIONS})"),
                ));
            }
            self.pending_posts.push((line_no, rest.trim().to_string()));
            Ok(DirectiveStep::Handled)
        } else if line == "@post" {
            Err(spec_err(line_no, "empty `@post` directive"))
        } else if line == "@inv" || line.starts_with("@inv ") {
            Err(coded_err(
                "E_SW_ORPHAN_INV",
                line_no,
                "`@inv` is only permitted immediately before a `for` loop",
            ))
        } else {
            Ok(DirectiveStep::NotDirective)
        }
    }

    pub(crate) fn finish_posts(
        &mut self,
        slots: &BTreeMap<String, usize>,
        defined: &BTreeSet<String>,
    ) -> Result<(), AstError> {
        let pending = core::mem::take(&mut self.pending_posts);
        for (post_line, raw_post) in pending {
            let pred = parse_spec_pred(
                &raw_post,
                post_line,
                SpecScopeMode::Postcondition,
                slots,
                defined,
            )?;
            self.postconditions.push(PostAnnotation { pred });
        }
        Ok(())
    }

    pub(crate) fn check_no_orphan_invs(pending_invs: &[(usize, String)]) -> Result<(), AstError> {
        if let Some((inv_line, _)) = pending_invs.first() {
            return Err(coded_err(
                "E_SW_ORPHAN_INV",
                *inv_line,
                "`@inv` must be immediately followed by a `for` loop",
            ));
        }
        Ok(())
    }

    pub(crate) fn try_parse_block_directive(
        &self,
        line: &str,
        line_no: usize,
        pending_invs: &mut Vec<(usize, String)>,
    ) -> Result<DirectiveStep, AstError> {
        if line == "@post" || line.starts_with("@post ") {
            return Err(coded_err(
                "E_SW_SPEC_MISPLACED",
                line_no,
                "`@post` is only permitted before the `fn` header",
            ));
        }
        if line == "@inv" {
            return Err(spec_err(line_no, "empty `@inv` directive"));
        }
        if let Some(rest) = line.strip_prefix("@inv ") {
            let total = self.loop_invariants.len().saturating_add(pending_invs.len());
            if total >= MAX_SPEC_ANNOTATIONS {
                return Err(spec_err(
                    line_no,
                    format!("too many `@inv` annotations (cap {MAX_SPEC_ANNOTATIONS})"),
                ));
            }
            pending_invs.push((line_no, rest.trim().to_string()));
            return Ok(DirectiveStep::Handled);
        }
        Ok(DirectiveStep::NotDirective)
    }

    pub(crate) fn finish_loop_invs(
        &mut self,
        pending_invs: Vec<(usize, String)>,
        iter_slot: usize,
        count_slot: usize,
        slots: &BTreeMap<String, usize>,
        defined: &BTreeSet<String>,
    ) -> Result<(), AstError> {
        let loop_idx = self.next_loop_idx;
        self.next_loop_idx = self.next_loop_idx.saturating_add(1);
        for (inv_line, raw_inv) in pending_invs {
            let pred = parse_spec_pred(
                &raw_inv,
                inv_line,
                SpecScopeMode::LoopInvariant,
                slots,
                defined,
            )?;
            self.loop_invariants.push(LoopInvariant {
                loop_idx,
                iter_slot,
                count_slot,
                pred,
            });
        }
        Ok(())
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
                Err(e) => {
                    self.leave_depth();
                    return Err(e);
                }
            };
            if let Err(e) = self.expect(&SpecTok::DotDot, "`..`") {
                self.leave_depth();
                return Err(e);
            }
            let hi = match self.parse_expr() {
                Ok(v) => v,
                Err(e) => {
                    self.leave_depth();
                    return Err(e);
                }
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
                Err(e) => {
                    self.leave_depth();
                    return Err(e);
                }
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

fn push_checked_u32(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), AstError> {
    let v = u32::try_from(val).map_err(|_| {
        AstError::new(
            "E_SW_MERKLE_OVERFLOW",
            format!("{label} value {val} exceeds u32::MAX"),
        )
    })?;
    out.extend_from_slice(&v.to_le_bytes());
    Ok(())
}

fn encode_spec_expr(expr: &SpecExpr, out: &mut Vec<u8>) -> Result<(), AstError> {
    match expr {
        SpecExpr::Slot(slot) => {
            out.push(0x01);
            push_checked_u32(*slot, "spec.slot", out)?;
        }
        SpecExpr::BoundVar(idx) => {
            out.push(0x02);
            push_checked_u32(*idx, "spec.bound_var", out)?;
        }
        SpecExpr::Ret => {
            out.push(0x03);
        }
        SpecExpr::Imm(imm) => {
            out.push(0x04);
            out.extend_from_slice(&imm.to_le_bytes());
        }
        SpecExpr::BinOp { op, lhs, rhs } => {
            out.push(0x05);
            out.push(op.canonical_tag());
            encode_spec_expr(lhs, out)?;
            encode_spec_expr(rhs, out)?;
        }
        SpecExpr::MemLoad { snapshot, width, base, offset } => {
            out.push(0x06);
            out.push(snapshot.canonical_tag());
            out.push(width.canonical_tag());
            encode_spec_expr(base, out)?;
            encode_spec_expr(offset, out)?;
        }
    }
    Ok(())
}

fn encode_spec_pred(pred: &SpecPred, out: &mut Vec<u8>) -> Result<(), AstError> {
    match pred {
        SpecPred::Cmp { op, lhs, rhs } => {
            out.push(0x11);
            out.push(op.canonical_tag());
            encode_spec_expr(lhs, out)?;
            encode_spec_expr(rhs, out)?;
        }
        SpecPred::And(lhs, rhs) => {
            out.push(0x12);
            encode_spec_pred(lhs, out)?;
            encode_spec_pred(rhs, out)?;
        }
        SpecPred::Implies(lhs, rhs) => {
            out.push(0x13);
            encode_spec_pred(lhs, out)?;
            encode_spec_pred(rhs, out)?;
        }
        SpecPred::ForallRange { lo, hi, body } => {
            out.push(0x14);
            encode_spec_expr(lo, out)?;
            encode_spec_expr(hi, out)?;
            encode_spec_pred(body, out)?;
        }
        SpecPred::WritesOnly { base, lo, hi } => {
            out.push(0x15);
            encode_spec_expr(base, out)?;
            encode_spec_expr(lo, out)?;
            encode_spec_expr(hi, out)?;
        }
        SpecPred::Preserved { base, lo, hi } => {
            out.push(0x16);
            encode_spec_expr(base, out)?;
            encode_spec_expr(lo, out)?;
            encode_spec_expr(hi, out)?;
        }
    }
    Ok(())
}

/// Compute an alpha-normalized BLAKE3 digest over optional `@post` and `@inv` annotations
/// (`noble-spec-annotations/v1`). Independent of executable `ssa_blake3`.
pub fn compute_spec_annotations_blake3(
    postconditions: &[PostAnnotation],
    loop_invariants: &[LoopInvariant],
) -> Result<Blake3Hex, AstError> {
    let mut buf = Vec::with_capacity(256);
    push_checked_u32(postconditions.len(), "postconditions.len", &mut buf)?;
    for post in postconditions {
        let PostAnnotation { pred } = post;
        encode_spec_pred(pred, &mut buf)?;
    }
    push_checked_u32(loop_invariants.len(), "loop_invariants.len", &mut buf)?;
    for inv in loop_invariants {
        let LoopInvariant { loop_idx, iter_slot, count_slot, pred } = inv;
        push_checked_u32(*loop_idx, "loop_inv.loop_idx", &mut buf)?;
        push_checked_u32(*iter_slot, "loop_inv.iter_slot", &mut buf)?;
        push_checked_u32(*count_slot, "loop_inv.count_slot", &mut buf)?;
        encode_spec_pred(pred, &mut buf)?;
    }
    Blake3Hex::parse(&blake3_domain(SPEC_ANNOTATIONS_DOMAIN, &buf))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_store_world_ssa;

    #[test]
    fn mem_fill_annotated_matches_unannotated_hash_and_parses_structured_spec() {
        let plain = include_str!("../../../fixtures/pilot/mem_fill.nssa");
        let annotated = include_str!("../../../fixtures/pilot/mem_fill_annotated.nssa");
        let p_plain = parse_store_world_ssa(plain).expect("parse mem_fill.nssa");
        let p_ann = parse_store_world_ssa(annotated).expect("parse mem_fill_annotated.nssa");

        assert_eq!(
            p_plain.ssa_blake3(),
            p_ann.ssa_blake3(),
            "annotations must not alter executable ssa_blake3"
        );
        assert_eq!(
            p_plain.body(),
            p_ann.body(),
            "annotations must not alter executable body AST"
        );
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

        let da = compute_spec_annotations_blake3(pa.postconditions(), pa.loop_invariants())
            .expect("da");
        let db = compute_spec_annotations_blake3(pb.postconditions(), pb.loop_invariants())
            .expect("db");
        let dt = compute_spec_annotations_blake3(pt.postconditions(), pt.loop_invariants())
            .expect("dt");

        assert_eq!(
            da, db,
            "alpha-renamed variables and quantifier binders must keep identical spec digest"
        );
        assert_ne!(da, dt, "mutating @post constant must change spec digest");
    }

    #[test]
    fn spec_annotations_fail_closed_on_malformed_and_misplaced_syntax() {
        let cases: &[(&str, &str)] = &[
            ("@post\nfn f(%x: i64) -> i64 {\n  ret %x\n}\n", "E_SW_SPEC_PARSE"),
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
            ("@inv %x == 0\nfn f(%x: i64) -> i64 {\n  ret %x\n}\n", "E_SW_ORPHAN_INV"),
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
