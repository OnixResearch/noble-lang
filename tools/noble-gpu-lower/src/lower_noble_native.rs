use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::affine_check::{
    audit_lowered_llvm_provenance, check_noble_buffer_linearity, AffineProofCertificate,
    LlvmProvenanceAudit,
};
use crate::ir::blake3_domain;
use crate::lower_llvm_gpu::{X86_64_DATALAYOUT, X86_64_TRIPLE};

pub const AARCH64_DARWIN_TRIPLE: &str = "arm64-apple-darwin";
pub const AARCH64_DARWIN_DATALAYOUT: &str =
    "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ScalarTy {
    I64,
    F64,
}

impl ScalarTy {
    fn llvm_name(self) -> &'static str {
        match self {
            ScalarTy::I64 => "i64",
            ScalarTy::F64 => "double",
        }
    }

    fn parse(s: &str) -> Result<Self, String> {
        match s.to_ascii_lowercase().as_str() {
            "i64" | "int" => Ok(ScalarTy::I64),
            "f64" | "double" => Ok(ScalarTy::F64),
            other => Err(format!("unsupported scalar type `{other}`")),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FnSig {
    pub name: String,
    pub num_buffers: usize,
    pub inputs: Vec<ScalarTy>,
    pub output: ScalarTy,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    LBracket,
    RBracket,
    Word(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Expr {
    Word(String),
    Quote(Vec<Expr>),
}

fn tokenize(src: &str) -> Vec<Token> {
    let mut out = Vec::new();
    for line in src.lines() {
        let stripped = line.split('#').next().unwrap_or(line);
        let stripped = stripped.split("//").next().unwrap_or(stripped);
        let mut cur = String::new();
        for ch in stripped.chars() {
            match ch {
                '[' => {
                    if !cur.is_empty() {
                        out.push(Token::Word(std::mem::take(&mut cur)));
                    }
                    out.push(Token::LBracket);
                }
                ']' => {
                    if !cur.is_empty() {
                        out.push(Token::Word(std::mem::take(&mut cur)));
                    }
                    out.push(Token::RBracket);
                }
                c if c.is_whitespace() => {
                    if !cur.is_empty() {
                        out.push(Token::Word(std::mem::take(&mut cur)));
                    }
                }
                c => cur.push(c),
            }
        }
        if !cur.is_empty() {
            out.push(Token::Word(cur));
        }
    }
    out
}

fn parse_seq(
    tokens: &[Token],
    pos: &mut usize,
    stop_at_rbracket: bool,
) -> Result<Vec<Expr>, String> {
    let mut seq = Vec::new();
    while *pos < tokens.len() {
        match &tokens[*pos] {
            Token::RBracket => {
                if stop_at_rbracket {
                    *pos += 1;
                    return Ok(seq);
                }
                return Err("unexpected `]` in Noble source".to_string());
            }
            Token::LBracket => {
                *pos += 1;
                let inner = parse_seq(tokens, pos, true)?;
                seq.push(Expr::Quote(inner));
            }
            Token::Word(w) => {
                *pos += 1;
                seq.push(Expr::Word(w.clone()));
            }
        }
    }
    if stop_at_rbracket {
        return Err("unclosed `[` quotation in Noble source".to_string());
    }
    Ok(seq)
}

/// Compile-time scalarized SSA stack values — ZERO heap/stack allocation for tuples (`pair`)
/// and tagged sum ADTs (`inl` / `inr` / `case`), matching Rust's register-level enum/struct ABI!
#[derive(Clone, Debug)]
enum StackVal {
    I64(String),
    F64(String),
    Pair(Box<StackVal>, Box<StackVal>),
    Sum {
        /// `i1` discriminant: `0` = `inl` (Left), `1` = `inr` (Right).
        tag: String,
        /// `i64` payload register.
        payload: String,
    },
    Quote(Vec<Expr>),
}

impl StackVal {
    fn flatten_ssa(&self, out: &mut Vec<(String, &'static str)>) -> Result<(), String> {
        match self {
            StackVal::I64(v) => {
                out.push((v.clone(), "i64"));
                Ok(())
            }
            StackVal::F64(v) => {
                out.push((v.clone(), "double"));
                Ok(())
            }
            StackVal::Pair(a, b) => {
                a.flatten_ssa(out)?;
                b.flatten_ssa(out)
            }
            StackVal::Sum { tag, payload } => {
                out.push((tag.clone(), "i1"));
                out.push((payload.clone(), "i64"));
                Ok(())
            }
            StackVal::Quote(_) => {
                Err("quotations cannot be carried across runtime loop state".into())
            }
        }
    }

    fn rebuild_from_ssa(&self, names: &[String], cursor: &mut usize) -> StackVal {
        match self {
            StackVal::I64(_) => {
                let v = names[*cursor].clone();
                *cursor += 1;
                StackVal::I64(v)
            }
            StackVal::F64(_) => {
                let v = names[*cursor].clone();
                *cursor += 1;
                StackVal::F64(v)
            }
            StackVal::Pair(a, b) => {
                let na = a.rebuild_from_ssa(names, cursor);
                let nb = b.rebuild_from_ssa(names, cursor);
                StackVal::Pair(Box::new(na), Box::new(nb))
            }
            StackVal::Sum { .. } => {
                let tag = names[*cursor].clone();
                let payload = names[*cursor + 1].clone();
                *cursor += 2;
                StackVal::Sum { tag, payload }
            }
            StackVal::Quote(q) => StackVal::Quote(q.clone()),
        }
    }

    fn shape_matches(&self, other: &StackVal) -> bool {
        match (self, other) {
            (StackVal::I64(_), StackVal::I64(_)) => true,
            (StackVal::F64(_), StackVal::F64(_)) => true,
            (StackVal::Pair(a1, a2), StackVal::Pair(b1, b2)) => {
                a1.shape_matches(b1) && a2.shape_matches(b2)
            }
            (StackVal::Sum { .. }, StackVal::Sum { .. }) => true,
            _ => false,
        }
    }
}

struct LlvmSsaBuilder<'a> {
    body: String,
    next_tmp: usize,
    next_lbl: usize,
    cur_block: String,
    num_buffers: usize,
    iter_idx_stack: Vec<String>,
    known_fns: &'a BTreeMap<String, FnSig>,
    uses_fabs: bool,
    uses_loop_vec: bool,
}

impl<'a> LlvmSsaBuilder<'a> {
    fn new(num_buffers: usize, known_fns: &'a BTreeMap<String, FnSig>) -> Self {
        Self {
            body: String::new(),
            next_tmp: 0,
            next_lbl: 0,
            cur_block: "entry".to_string(),
            num_buffers,
            iter_idx_stack: Vec::new(),
            known_fns,
            uses_fabs: false,
            uses_loop_vec: false,
        }
    }

    fn fresh_val(&mut self, prefix: &str) -> String {
        let id = self.next_tmp;
        self.next_tmp += 1;
        format!("%{prefix}{id}")
    }

    fn fresh_lbl(&mut self, prefix: &str) -> String {
        let id = self.next_lbl;
        self.next_lbl += 1;
        format!("{prefix}_{id}")
    }

    fn emit_line(&mut self, line: &str) {
        self.body.push_str("  ");
        self.body.push_str(line);
        self.body.push('\n');
    }

    fn emit_label(&mut self, lbl: &str) {
        self.body.push_str(lbl);
        self.body.push_str(":\n");
        self.cur_block = lbl.to_string();
    }

    fn pop_i64(stack: &mut Vec<StackVal>, op: &str) -> Result<String, String> {
        match stack.pop() {
            Some(StackVal::I64(v)) => Ok(v),
            Some(other) => Err(format!("`{op}` expected i64, got {other:?}")),
            None => Err(format!("stack underflow at `{op}`")),
        }
    }

    fn pop_f64(stack: &mut Vec<StackVal>, op: &str) -> Result<String, String> {
        match stack.pop() {
            Some(StackVal::F64(v)) => Ok(v),
            Some(other) => Err(format!("`{op}` expected f64, got {other:?}")),
            None => Err(format!("stack underflow at `{op}`")),
        }
    }

    fn pop_quote(stack: &mut Vec<StackVal>, op: &str) -> Result<Vec<Expr>, String> {
        match stack.pop() {
            Some(StackVal::Quote(q)) => Ok(q),
            Some(other) => Err(format!("`{op}` expected quotation, got {other:?}")),
            None => Err(format!("stack underflow at `{op}`")),
        }
    }

    fn merge_stack_val(
        &mut self,
        a: StackVal,
        b: StackVal,
        blk_a: &str,
        blk_b: &str,
    ) -> Result<StackVal, String> {
        match (a, b) {
            (StackVal::I64(x), StackVal::I64(y)) => {
                if x == y {
                    Ok(StackVal::I64(x))
                } else {
                    let phi = self.fresh_val("phi_");
                    self.emit_line(&format!(
                        "{phi} = phi i64 [ {x}, %{blk_a} ], [ {y}, %{blk_b} ]"
                    ));
                    Ok(StackVal::I64(phi))
                }
            }
            (StackVal::F64(x), StackVal::F64(y)) => {
                if x == y {
                    Ok(StackVal::F64(x))
                } else {
                    let phi = self.fresh_val("fphi_");
                    self.emit_line(&format!(
                        "{phi} = phi double [ {x}, %{blk_a} ], [ {y}, %{blk_b} ]"
                    ));
                    Ok(StackVal::F64(phi))
                }
            }
            (StackVal::Pair(a1, a2), StackVal::Pair(b1, b2)) => {
                let m1 = self.merge_stack_val(*a1, *b1, blk_a, blk_b)?;
                let m2 = self.merge_stack_val(*a2, *b2, blk_a, blk_b)?;
                Ok(StackVal::Pair(Box::new(m1), Box::new(m2)))
            }
            (
                StackVal::Sum {
                    tag: t1,
                    payload: p1,
                },
                StackVal::Sum {
                    tag: t2,
                    payload: p2,
                },
            ) => {
                let tag = if t1 == t2 {
                    t1
                } else {
                    let tp = self.fresh_val("tag_phi_");
                    self.emit_line(&format!(
                        "{tp} = phi i1 [ {t1}, %{blk_a} ], [ {t2}, %{blk_b} ]"
                    ));
                    tp
                };
                let payload = if p1 == p2 {
                    p1
                } else {
                    let pp = self.fresh_val("pay_phi_");
                    self.emit_line(&format!(
                        "{pp} = phi i64 [ {p1}, %{blk_a} ], [ {p2}, %{blk_b} ]"
                    ));
                    pp
                };
                Ok(StackVal::Sum { tag, payload })
            }
            (x, y) => Err(format!("branch stack type mismatch: {x:?} vs {y:?}")),
        }
    }

    fn compile_exprs(&mut self, exprs: &[Expr], stack: &mut Vec<StackVal>) -> Result<(), String> {
        for expr in exprs {
            match expr {
                Expr::Quote(q) => stack.push(StackVal::Quote(q.clone())),
                Expr::Word(w) => self.compile_word(w, stack)?,
            }
        }
        Ok(())
    }

    fn compile_word(&mut self, word: &str, stack: &mut Vec<StackVal>) -> Result<(), String> {
        // Integer literal (decimal or 0x hex)
        if let Some(hex) = word.strip_prefix("0x").or_else(|| word.strip_prefix("0X")) {
            let u = u64::from_str_radix(hex, 16)
                .map_err(|_| format!("invalid hex i64 literal `{word}`"))?;
            stack.push(StackVal::I64((u as i64).to_string()));
            return Ok(());
        }
        if let Ok(lit) = word.parse::<i64>() {
            stack.push(StackVal::I64(lit.to_string()));
            return Ok(());
        }
        // Floating-point f64 literal (must contain `.` or `e`/`E` so integers stay i64)
        if (word.contains('.') || word.contains('e') || word.contains('E'))
            && word.parse::<f64>().is_ok()
        {
            let v: f64 = word.parse().unwrap();
            let bits = v.to_bits();
            stack.push(StackVal::F64(format!("0x{bits:016X}")));
            return Ok(());
        }

        // Typed f64 buffer load/store: `fbuf0.load`, `fbuf0.store`, ...
        if let Some(rest) = word.strip_prefix("fbuf") {
            if let Some((idx_s, op)) = rest.split_once('.') {
                if let Ok(buf_idx) = idx_s.parse::<usize>() {
                    if buf_idx >= self.num_buffers {
                        return Err(format!(
                            "float buffer index `fbuf{buf_idx}` out of bounds (num_buffers={})",
                            self.num_buffers
                        ));
                    }
                    match op {
                        "load" => {
                            let idx = Self::pop_i64(stack, word)?;
                            let ptr = self.fresh_val("fgep_");
                            let val = self.fresh_val("fld_");
                            self.emit_line(&format!(
                                "{ptr} = getelementptr inbounds double, ptr %buf_{buf_idx}, i64 {idx}"
                            ));
                            self.emit_line(&format!("{val} = load double, ptr {ptr}, align 8"));
                            stack.push(StackVal::F64(val));
                            return Ok(());
                        }
                        "store" => {
                            // Stack: `<idx> <f64_val> fbufN.store`
                            let val = Self::pop_f64(stack, word)?;
                            let idx = Self::pop_i64(stack, word)?;
                            let ptr = self.fresh_val("fgep_");
                            self.emit_line(&format!(
                                "{ptr} = getelementptr inbounds double, ptr %buf_{buf_idx}, i64 {idx}"
                            ));
                            self.emit_line(&format!("store double {val}, ptr {ptr}, align 8"));
                            return Ok(());
                        }
                        _ => {}
                    }
                }
            }
        }

        // Typed buffer load/store: `buf0.load`, `buf0.store`, `buf1.load`, ...
        if let Some(rest) = word.strip_prefix("buf") {
            if let Some((idx_s, op)) = rest.split_once('.') {
                if let Ok(buf_idx) = idx_s.parse::<usize>() {
                    if buf_idx >= self.num_buffers {
                        return Err(format!(
                            "buffer index `buf{buf_idx}` out of bounds (num_buffers={})",
                            self.num_buffers
                        ));
                    }
                    match op {
                        "load" => {
                            let idx = Self::pop_i64(stack, word)?;
                            let ptr = self.fresh_val("gep_");
                            let val = self.fresh_val("ld_");
                            self.emit_line(&format!(
                                "{ptr} = getelementptr inbounds i64, ptr %buf_{buf_idx}, i64 {idx}"
                            ));
                            self.emit_line(&format!("{val} = load i64, ptr {ptr}, align 8"));
                            stack.push(StackVal::I64(val));
                            return Ok(());
                        }
                        "store" => {
                            // Stack: `<idx> <val> bufN.store`
                            let val = Self::pop_i64(stack, word)?;
                            let idx = Self::pop_i64(stack, word)?;
                            let ptr = self.fresh_val("gep_");
                            self.emit_line(&format!(
                                "{ptr} = getelementptr inbounds i64, ptr %buf_{buf_idx}, i64 {idx}"
                            ));
                            self.emit_line(&format!("store i64 {val}, ptr {ptr}, align 8"));
                            return Ok(());
                        }
                        _ => {}
                    }
                }
            }
        }

        match word {
            // Pure compile-time stack combinators -> ZERO runtime instructions!
            "dup" => {
                let top = stack.last().ok_or("stack underflow at `dup`")?.clone();
                stack.push(top);
            }
            "drop" => {
                stack.pop().ok_or("stack underflow at `drop`")?;
            }
            "swap" => {
                let b = stack.pop().ok_or("stack underflow at `swap`")?;
                let a = stack.pop().ok_or("stack underflow at `swap`")?;
                stack.push(b);
                stack.push(a);
            }
            "over" => {
                if stack.len() < 2 {
                    return Err("stack underflow at `over`".to_string());
                }
                let v = stack[stack.len() - 2].clone();
                stack.push(v);
            }
            "rot" => {
                if stack.len() < 3 {
                    return Err("stack underflow at `rot`".to_string());
                }
                let c = stack.pop().unwrap();
                let b = stack.pop().unwrap();
                let a = stack.pop().unwrap();
                stack.push(b);
                stack.push(c);
                stack.push(a);
            }
            "dip" => {
                let q = Self::pop_quote(stack, "dip")?;
                let saved = stack.pop().ok_or("stack underflow at `dip`")?;
                self.compile_exprs(&q, stack)?;
                stack.push(saved);
            }

            // Zero-allocation Tuples (`pair` / `unpair`) -> pure compile-time scalarization!
            "pair" => {
                let b = stack.pop().ok_or("stack underflow at `pair`")?;
                let a = stack.pop().ok_or("stack underflow at `pair`")?;
                stack.push(StackVal::Pair(Box::new(a), Box::new(b)));
            }
            "unpair" => match stack.pop() {
                Some(StackVal::Pair(a, b)) => {
                    stack.push(*a);
                    stack.push(*b);
                }
                Some(other) => return Err(format!("`unpair` expected pair, got {other:?}")),
                None => return Err("stack underflow at `unpair`".to_string()),
            },

            // Zero-allocation Sum Types / ADTs (`inl` / `inr` / `[ left ] [ right ] case`)
            "inl" => {
                let payload = Self::pop_i64(stack, "inl")?;
                stack.push(StackVal::Sum {
                    tag: "0".to_string(),
                    payload,
                });
            }
            "inr" => {
                let payload = Self::pop_i64(stack, "inr")?;
                stack.push(StackVal::Sum {
                    tag: "1".to_string(),
                    payload,
                });
            }
            "case" => {
                let right_q = Self::pop_quote(stack, "case(right)")?;
                let left_q = Self::pop_quote(stack, "case(left)")?;
                let (tag, payload) = match stack.pop() {
                    Some(StackVal::Sum { tag, payload }) => (tag, payload),
                    Some(other) => return Err(format!("`case` expected sum ADT, got {other:?}")),
                    None => return Err("stack underflow at `case`".to_string()),
                };

                let lbl_left = self.fresh_lbl("case_inl");
                let lbl_right = self.fresh_lbl("case_inr");
                let lbl_join = self.fresh_lbl("case_join");
                // tag == 1 -> inr (right), tag == 0 -> inl (left)
                self.emit_line(&format!(
                    "br i1 {tag}, label %{lbl_right}, label %{lbl_left}"
                ));

                let mut left_stack = stack.clone();
                left_stack.push(StackVal::I64(payload.clone()));
                self.emit_label(&lbl_left);
                self.compile_exprs(&left_q, &mut left_stack)?;
                let left_end_blk = self.cur_block.clone();
                self.emit_line(&format!("br label %{lbl_join}"));

                let mut right_stack = stack.clone();
                right_stack.push(StackVal::I64(payload));
                self.emit_label(&lbl_right);
                self.compile_exprs(&right_q, &mut right_stack)?;
                let right_end_blk = self.cur_block.clone();
                self.emit_line(&format!("br label %{lbl_join}"));

                if left_stack.len() != right_stack.len() {
                    return Err(format!(
                        "`case` arm stack-effect mismatch: inl={}, inr={}",
                        left_stack.len(),
                        right_stack.len()
                    ));
                }

                self.emit_label(&lbl_join);
                let mut merged = Vec::with_capacity(left_stack.len());
                for (lv, rv) in left_stack.into_iter().zip(right_stack) {
                    merged.push(self.merge_stack_val(lv, rv, &left_end_blk, &right_end_blk)?);
                }
                *stack = merged;
            }

            // Wrapping 64-bit arithmetic & bitwise ops (exact BitVec 64 semantics, zero UB)
            "i64.add" | "+" => self.emit_binop(stack, "add", word)?,
            "i64.sub" | "-" => self.emit_binop(stack, "sub", word)?,
            "i64.mul" | "*" => self.emit_binop(stack, "mul", word)?,
            "i64.and" => self.emit_binop(stack, "and", word)?,
            "i64.or" => self.emit_binop(stack, "or", word)?,
            "i64.xor" => self.emit_binop(stack, "xor", word)?,
            "i64.shl" => {
                let rhs = Self::pop_i64(stack, word)?;
                let lhs = Self::pop_i64(stack, word)?;
                let m = self.fresh_val("sh_");
                let r = self.fresh_val("v_");
                self.emit_line(&format!("{m} = and i64 {rhs}, 63"));
                self.emit_line(&format!("{r} = shl i64 {lhs}, {m}"));
                stack.push(StackVal::I64(r));
            }
            "i64.shr" => {
                let rhs = Self::pop_i64(stack, word)?;
                let lhs = Self::pop_i64(stack, word)?;
                let m = self.fresh_val("sh_");
                let r = self.fresh_val("v_");
                self.emit_line(&format!("{m} = and i64 {rhs}, 63"));
                self.emit_line(&format!("{r} = lshr i64 {lhs}, {m}"));
                stack.push(StackVal::I64(r));
            }
            "i64.neg" => {
                let a = Self::pop_i64(stack, word)?;
                let r = self.fresh_val("v_");
                self.emit_line(&format!("{r} = sub i64 0, {a}"));
                stack.push(StackVal::I64(r));
            }

            // Current loop induction variable (`iter.idx`) -> canonical `nuw nsw` index for auto-vectorization!
            "iter.idx" => {
                let idx = self
                    .iter_idx_stack
                    .last()
                    .ok_or("`iter.idx` used outside an `iterate` loop")?
                    .clone();
                stack.push(StackVal::I64(idx));
            }

            // IEEE-754 binary64 arithmetic, comparisons, and conversions
            "f64.add" => self.emit_fbinop(stack, "fadd", word)?,
            "f64.sub" => self.emit_fbinop(stack, "fsub", word)?,
            "f64.mul" => self.emit_fbinop(stack, "fmul", word)?,
            "f64.div" => self.emit_fbinop(stack, "fdiv", word)?,
            "f64.neg" => {
                let a = Self::pop_f64(stack, word)?;
                let r = self.fresh_val("fv_");
                self.emit_line(&format!("{r} = fneg double {a}"));
                stack.push(StackVal::F64(r));
            }
            "f64.abs" => {
                let a = Self::pop_f64(stack, word)?;
                let r = self.fresh_val("fv_");
                self.uses_fabs = true;
                self.emit_line(&format!("{r} = call double @llvm.fabs.f64(double {a})"));
                stack.push(StackVal::F64(r));
            }
            "f64.lt" => self.emit_fcmp(stack, "olt", word)?,
            "f64.gt" => self.emit_fcmp(stack, "ogt", word)?,
            "i64.to_f64" => {
                let a = Self::pop_i64(stack, word)?;
                let r = self.fresh_val("fv_");
                self.emit_line(&format!("{r} = sitofp i64 {a} to double"));
                stack.push(StackVal::F64(r));
            }
            "f64.to_i64" => {
                let a = Self::pop_f64(stack, word)?;
                let r = self.fresh_val("iv_");
                self.emit_line(&format!("{r} = fptosi double {a} to i64"));
                stack.push(StackVal::I64(r));
            }

            // Comparisons returning i64 (0 or 1)
            "i64.eq" => self.emit_cmp(stack, "eq", word)?,
            "i64.lt" => self.emit_cmp(stack, "slt", word)?,
            "i64.gt" => self.emit_cmp(stack, "sgt", word)?,
            "i64.ult" => self.emit_cmp(stack, "ult", word)?,

            // Conditional: `<cond> [ then ] [ else ] if`
            "if" => {
                let else_q = Self::pop_quote(stack, "if(else)")?;
                let then_q = Self::pop_quote(stack, "if(then)")?;
                let cond_i64 = Self::pop_i64(stack, "if(cond)")?;

                let cond_i1 = self.fresh_val("c_");
                let lbl_then = self.fresh_lbl("if_then");
                let lbl_else = self.fresh_lbl("if_else");
                let lbl_join = self.fresh_lbl("if_join");

                self.emit_line(&format!("{cond_i1} = icmp ne i64 {cond_i64}, 0"));
                self.emit_line(&format!(
                    "br i1 {cond_i1}, label %{lbl_then}, label %{lbl_else}"
                ));

                let mut then_stack = stack.clone();
                self.emit_label(&lbl_then);
                self.compile_exprs(&then_q, &mut then_stack)?;
                let then_end_blk = self.cur_block.clone();
                self.emit_line(&format!("br label %{lbl_join}"));

                let mut else_stack = stack.clone();
                self.emit_label(&lbl_else);
                self.compile_exprs(&else_q, &mut else_stack)?;
                let else_end_blk = self.cur_block.clone();
                self.emit_line(&format!("br label %{lbl_join}"));

                if then_stack.len() != else_stack.len() {
                    return Err(format!(
                        "`if` branch stack-effect mismatch: then={}, else={}",
                        then_stack.len(),
                        else_stack.len()
                    ));
                }

                self.emit_label(&lbl_join);
                let mut merged = Vec::with_capacity(then_stack.len());
                for (tv, ev) in then_stack.into_iter().zip(else_stack) {
                    merged.push(self.merge_stack_val(tv, ev, &then_end_blk, &else_end_blk)?);
                }
                *stack = merged;
            }

            // Counted loop: `<state...> <count> [ body ] iterate`
            // Supports carrying arbitrary scalarized tuples & sum ADTs across loop iterations in SSA registers!
            "iterate" => {
                let body_q = Self::pop_quote(stack, "iterate(body)")?;
                let count = Self::pop_i64(stack, "iterate(count)")?;

                let templates = stack.clone();
                let mut init_flat: Vec<(String, &'static str)> = Vec::new();
                for sv in &templates {
                    sv.flatten_ssa(&mut init_flat)?;
                }

                let pre_blk = self.cur_block.clone();
                let lbl_hdr = self.fresh_lbl("iter_hdr");
                let lbl_body = self.fresh_lbl("iter_body");
                let lbl_exit = self.fresh_lbl("iter_exit");
                let idx_phi = self.fresh_val("i_");
                let idx_next = self.fresh_val("i_next_");
                let cond = self.fresh_val("iter_cmp_");

                let mut state_phis = Vec::with_capacity(init_flat.len());
                for _ in 0..init_flat.len() {
                    state_phis.push(self.fresh_val("st_"));
                }

                let mut cursor = 0usize;
                let mut body_stack: Vec<StackVal> = templates
                    .iter()
                    .map(|t| t.rebuild_from_ssa(&state_phis, &mut cursor))
                    .collect();

                let mut inner_idx_stack = self.iter_idx_stack.clone();
                inner_idx_stack.push(idx_phi.clone());
                let mut body_builder = LlvmSsaBuilder {
                    body: String::new(),
                    next_tmp: self.next_tmp,
                    next_lbl: self.next_lbl,
                    cur_block: lbl_body.clone(),
                    num_buffers: self.num_buffers,
                    iter_idx_stack: inner_idx_stack,
                    known_fns: self.known_fns,
                    uses_fabs: self.uses_fabs,
                    uses_loop_vec: self.uses_loop_vec,
                };
                body_builder.compile_exprs(&body_q, &mut body_stack)?;
                if body_stack.len() != templates.len()
                    || !body_stack
                        .iter()
                        .zip(&templates)
                        .all(|(a, b)| a.shape_matches(b))
                {
                    return Err(
                        "`iterate` body must preserve stack depth and tuple/ADT shapes".to_string(),
                    );
                }
                let mut next_flat: Vec<(String, &'static str)> = Vec::new();
                for sv in &body_stack {
                    sv.flatten_ssa(&mut next_flat)?;
                }
                let body_end_blk = body_builder.cur_block.clone();
                self.next_tmp = body_builder.next_tmp;
                self.next_lbl = body_builder.next_lbl;
                self.uses_fabs = body_builder.uses_fabs;
                self.uses_loop_vec = true;

                self.emit_line(&format!("br label %{lbl_hdr}"));
                self.emit_label(&lbl_hdr);
                self.emit_line(&format!(
                    "{idx_phi} = phi i64 [ 0, %{pre_blk} ], [ {idx_next}, %{body_end_blk} ]"
                ));
                for k in 0..init_flat.len() {
                    let (ref iv, ty) = init_flat[k];
                    let (ref nv, _) = next_flat[k];
                    self.emit_line(&format!(
                        "{} = phi {ty} [ {iv}, %{pre_blk} ], [ {nv}, %{body_end_blk} ]",
                        state_phis[k]
                    ));
                }
                self.emit_line(&format!("{cond} = icmp slt i64 {idx_phi}, {count}"));
                self.emit_line(&format!(
                    "br i1 {cond}, label %{lbl_body}, label %{lbl_exit}"
                ));

                self.emit_label(&lbl_body);
                self.body.push_str(&body_builder.body);
                self.emit_line(&format!("{idx_next} = add nuw nsw i64 {idx_phi}, 1"));
                self.emit_line(&format!("br label %{lbl_hdr}, !llvm.loop !0"));

                self.emit_label(&lbl_exit);
                let mut out_cursor = 0usize;
                *stack = templates
                    .iter()
                    .map(|t| t.rebuild_from_ssa(&state_phis, &mut out_cursor))
                    .collect();
            }

            other => {
                // Multi-function direct call into an earlier `def` in the same `.noble` module
                if let Some(sig) = self.known_fns.get(other) {
                    if sig.num_buffers > self.num_buffers {
                        return Err(format!(
                            "callee `{other}` requires {} buffers, caller only has {}",
                            sig.num_buffers, self.num_buffers
                        ));
                    }
                    let mut popped = Vec::with_capacity(sig.inputs.len());
                    for ty in sig.inputs.iter().rev() {
                        match ty {
                            ScalarTy::I64 => popped.push(("i64", Self::pop_i64(stack, other)?)),
                            ScalarTy::F64 => popped.push(("double", Self::pop_f64(stack, other)?)),
                        }
                    }
                    popped.reverse();
                    let mut call_args: Vec<String> = (0..sig.num_buffers)
                        .map(|b| format!("ptr %buf_{b}"))
                        .collect();
                    for (ty, v) in popped {
                        call_args.push(format!("{ty} {v}"));
                    }
                    let r = self.fresh_val("call_");
                    self.emit_line(&format!(
                        "{r} = call {} @{}({})",
                        sig.output.llvm_name(),
                        sig.name,
                        call_args.join(", ")
                    ));
                    match sig.output {
                        ScalarTy::I64 => stack.push(StackVal::I64(r)),
                        ScalarTy::F64 => stack.push(StackVal::F64(r)),
                    }
                } else {
                    return Err(format!("unsupported Noble native word `{other}`"));
                }
            }
        }
        Ok(())
    }

    fn emit_binop(
        &mut self,
        stack: &mut Vec<StackVal>,
        llvm_op: &str,
        word: &str,
    ) -> Result<(), String> {
        let b = Self::pop_i64(stack, word)?;
        let a = Self::pop_i64(stack, word)?;
        let r = self.fresh_val("v_");
        self.emit_line(&format!("{r} = {llvm_op} i64 {a}, {b}"));
        stack.push(StackVal::I64(r));
        Ok(())
    }

    fn emit_fbinop(
        &mut self,
        stack: &mut Vec<StackVal>,
        llvm_op: &str,
        word: &str,
    ) -> Result<(), String> {
        let b = Self::pop_f64(stack, word)?;
        let a = Self::pop_f64(stack, word)?;
        let r = self.fresh_val("fv_");
        self.emit_line(&format!("{r} = {llvm_op} double {a}, {b}"));
        stack.push(StackVal::F64(r));
        Ok(())
    }

    fn emit_cmp(
        &mut self,
        stack: &mut Vec<StackVal>,
        pred: &str,
        word: &str,
    ) -> Result<(), String> {
        let b = Self::pop_i64(stack, word)?;
        let a = Self::pop_i64(stack, word)?;
        let c = self.fresh_val("cmp_");
        let r = self.fresh_val("zext_");
        self.emit_line(&format!("{c} = icmp {pred} i64 {a}, {b}"));
        self.emit_line(&format!("{r} = zext i1 {c} to i64"));
        stack.push(StackVal::I64(r));
        Ok(())
    }

    fn emit_fcmp(
        &mut self,
        stack: &mut Vec<StackVal>,
        pred: &str,
        word: &str,
    ) -> Result<(), String> {
        let b = Self::pop_f64(stack, word)?;
        let a = Self::pop_f64(stack, word)?;
        let c = self.fresh_val("fcmp_");
        let r = self.fresh_val("zext_");
        self.emit_line(&format!("{c} = fcmp {pred} double {a}, {b}"));
        self.emit_line(&format!("{r} = zext i1 {c} to i64"));
        stack.push(StackVal::I64(r));
        Ok(())
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NobleNativeArtifacts {
    pub schema: String,
    pub fn_name: String,
    pub num_inputs: usize,
    pub num_buffers: usize,
    pub noble_source_blake3: String,
    pub affine_cert: AffineProofCertificate,
    pub llvm_audit: LlvmProvenanceAudit,
    pub llvm_x86_64_ir: String,
    pub llvm_x86_64_blake3: String,
    pub llvm_aarch64_darwin_ir: String,
    pub llvm_aarch64_darwin_blake3: String,
}

#[allow(clippy::too_many_arguments)]
fn render_llvm_module(
    triple: &str,
    datalayout: &str,
    fn_name: &str,
    num_buffers: usize,
    num_inputs: usize,
    source_b3: &str,
    body: &str,
    ret_val: &str,
    uses_fabs: bool,
    uses_loop_vec: bool,
) -> String {
    let mut args: Vec<String> = (0..num_buffers)
        .map(|b| format!("ptr noalias noundef align 8 %buf_{b}"))
        .collect();
    args.extend((0..num_inputs).map(|i| format!("i64 %in_{i}")));
    let decls = if uses_fabs {
        "declare double @llvm.fabs.f64(double)\n\n"
    } else {
        ""
    };
    let meta = if uses_loop_vec {
        "\n!0 = distinct !{!0, !1, !2}\n!1 = !{!\"llvm.loop.vectorize.enable\", i1 true}\n!2 = !{!\"llvm.loop.interleave.count\", i32 4}\n"
    } else {
        ""
    };
    format!(
        "; Noble concatenative source -> SSA LLVM IR (zero runtime stack/ADT alloc, source_blake3={source_b3})\n\
target datalayout = \"{datalayout}\"\n\
target triple = \"{triple}\"\n\n\
{decls}define i64 @{fn_name}({}) {{\n\
entry:\n\
{body}  ret i64 {ret_val}\n\
}}\n{meta}",
        args.join(", ")
    )
}

pub fn lower_noble_to_native_llvm(
    fn_name: &str,
    num_inputs: usize,
    noble_source: &str,
) -> Result<NobleNativeArtifacts, String> {
    lower_noble_to_native_llvm_with_buffers(fn_name, 0, num_inputs, noble_source)
}

/// Lowers pure concatenative Noble code — including stack combinators, tuples (`pair`/`unpair`),
/// tagged sum ADTs (`inl`/`inr`/`case`), `f64` math, branching `if`, counted `iterate` loops
/// with `iter.idx` + `!llvm.loop` vectorization hints, and `noalias` typed buffers — directly
/// into zero-overhead SSA LLVM IR.
pub fn lower_noble_to_native_llvm_with_buffers(
    fn_name: &str,
    num_buffers: usize,
    num_inputs: usize,
    noble_source: &str,
) -> Result<NobleNativeArtifacts, String> {
    // Gate LLVM `noalias` emission on upstream typed affine/linear buffer ownership proof!
    let affine_cert = check_noble_buffer_linearity(fn_name, num_buffers, num_inputs, noble_source)?;

    let tokens = tokenize(noble_source);
    let mut pos = 0usize;
    let exprs = parse_seq(&tokens, &mut pos, false)?;

    let empty_fns = BTreeMap::new();
    let mut stack: Vec<StackVal> = (0..num_inputs)
        .map(|i| StackVal::I64(format!("%in_{i}")))
        .collect();
    let mut builder = LlvmSsaBuilder::new(num_buffers, &empty_fns);
    builder.compile_exprs(&exprs, &mut stack)?;

    if stack.len() != 1 {
        return Err(format!(
            "Noble native function `{fn_name}` must leave exactly 1 i64 result on stack (got {})",
            stack.len()
        ));
    }
    let ret_val = match stack.pop().unwrap() {
        StackVal::I64(v) => v,
        other => {
            return Err(format!(
                "Noble native function `{fn_name}` must return i64, got {other:?}"
            ))
        }
    };

    let src_b3 = blake3_domain("noble-native-src/v1", noble_source.as_bytes());
    let x86_ir = render_llvm_module(
        X86_64_TRIPLE,
        X86_64_DATALAYOUT,
        fn_name,
        num_buffers,
        num_inputs,
        &src_b3,
        &builder.body,
        &ret_val,
        builder.uses_fabs,
        builder.uses_loop_vec,
    );
    let arm_ir = render_llvm_module(
        AARCH64_DARWIN_TRIPLE,
        AARCH64_DARWIN_DATALAYOUT,
        fn_name,
        num_buffers,
        num_inputs,
        &src_b3,
        &builder.body,
        &ret_val,
        builder.uses_fabs,
        builder.uses_loop_vec,
    );
    let llvm_audit = audit_lowered_llvm_provenance(&x86_ir, Some(&affine_cert))?;

    Ok(NobleNativeArtifacts {
        schema: "noble-native-llvm/v1".to_string(),
        fn_name: fn_name.to_string(),
        num_inputs,
        num_buffers,
        noble_source_blake3: src_b3,
        affine_cert,
        llvm_audit,
        llvm_x86_64_blake3: blake3_domain("noble-native-x86_64-llvm/v1", x86_ir.as_bytes()),
        llvm_x86_64_ir: x86_ir,
        llvm_aarch64_darwin_blake3: blake3_domain("noble-native-arm64-llvm/v1", arm_ir.as_bytes()),
        llvm_aarch64_darwin_ir: arm_ir,
    })
}

/// Parsed multi-function Noble declaration from `.noble` source or `noble-codebase` snapshot.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NobleDef {
    pub name: String,
    pub num_buffers: usize,
    pub inputs: Vec<ScalarTy>,
    pub output: ScalarTy,
    pub body: String,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NobleModuleArtifacts {
    pub schema: String,
    pub entry_name: String,
    pub functions: Vec<FnSig>,
    pub source_blake3: String,
    pub llvm_x86_64_ir: String,
    pub llvm_x86_64_blake3: String,
    pub llvm_aarch64_darwin_ir: String,
    pub llvm_aarch64_darwin_blake3: String,
}

fn split_sexpr_forms(src: &str) -> Result<Vec<String>, String> {
    let mut cleaned = String::new();
    for line in src.lines() {
        let s = line.split(";;").next().unwrap_or(line);
        let s = s.split('#').next().unwrap_or(s);
        cleaned.push_str(s);
        cleaned.push('\n');
    }
    let mut forms = Vec::new();
    let mut depth = 0i32;
    let mut start: Option<usize> = None;
    for (idx, ch) in cleaned.char_indices() {
        match ch {
            '(' => {
                if depth == 0 {
                    start = Some(idx);
                }
                depth += 1;
            }
            ')' => {
                depth -= 1;
                if depth < 0 {
                    return Err("unbalanced `)` in .noble module".to_string());
                }
                if depth == 0 {
                    if let Some(st) = start.take() {
                        forms.push(cleaned[st..=idx].to_string());
                    }
                }
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err("unclosed `(` in .noble module".to_string());
    }
    Ok(forms)
}

fn parse_one_noble_def(form: &str) -> Result<Option<NobleDef>, String> {
    let inner = form
        .trim()
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| format!("malformed S-expr form: {form}"))?
        .trim();
    let mut head_it = inner.split_whitespace();
    let kw = head_it.next().unwrap_or("");
    if kw != "def" {
        return Ok(None);
    }
    let name = head_it
        .next()
        .ok_or_else(|| format!("missing function name in `{form}`"))?
        .to_string();

    let after_name = inner
        .strip_prefix("def")
        .unwrap()
        .trim_start()
        .strip_prefix(&name)
        .unwrap()
        .trim();
    let subforms = split_sexpr_forms(after_name)?;

    let mut num_buffers = 0usize;
    let mut inputs = Vec::new();
    let mut output = ScalarTy::I64;
    let mut body: Option<String> = None;

    for sf in subforms {
        let s = sf
            .trim()
            .strip_prefix('(')
            .and_then(|x| x.strip_suffix(')'))
            .unwrap_or("")
            .trim();
        if let Some(rest) = s.strip_prefix("buffers") {
            num_buffers = rest
                .trim()
                .parse::<usize>()
                .map_err(|e| format!("invalid `(buffers ...)` in `{name}`: {e}"))?;
        } else if let Some(rest) = s.strip_prefix("inputs") {
            let trimmed = rest.trim();
            if trimmed.starts_with('(') {
                for pair in split_sexpr_forms(trimmed)? {
                    let p = pair
                        .trim()
                        .strip_prefix('(')
                        .and_then(|x| x.strip_suffix(')'))
                        .unwrap_or("")
                        .trim();
                    let parts: Vec<&str> = p.split_whitespace().collect();
                    if parts.len() == 2 {
                        inputs.push(ScalarTy::parse(parts[1])?);
                    } else if parts.len() == 1 {
                        inputs.push(ScalarTy::parse(parts[0])?);
                    }
                }
            } else {
                for tok in trimmed.split_whitespace() {
                    let ty_tok = tok.split(':').next_back().unwrap_or(tok);
                    inputs.push(ScalarTy::parse(ty_tok)?);
                }
            }
        } else if let Some(rest) = s.strip_prefix("output") {
            let tok = rest.trim();
            let ty_tok = if tok.starts_with('(') {
                tok.trim_matches(|c| c == '(' || c == ')')
                    .split_whitespace()
                    .last()
                    .unwrap_or("i64")
            } else {
                tok.split(':').next_back().unwrap_or(tok)
            };
            output = ScalarTy::parse(ty_tok)?;
        } else if let Some(rest) = s.strip_prefix("body") {
            body = Some(rest.trim().to_string());
        }
    }

    let body = body.ok_or_else(|| format!("missing `(body ...)` in `(def {name} ...)`"))?;
    Ok(Some(NobleDef {
        name,
        num_buffers,
        inputs,
        output,
        body,
    }))
}

/// Parses a multi-definition `.noble` module (`(def <name> (inputs ...) (output ...) (body ...))`).
pub fn parse_noble_module(src: &str) -> Result<Vec<NobleDef>, String> {
    let forms = split_sexpr_forms(src)?;
    let mut defs = Vec::new();
    for f in &forms {
        if let Some(d) = parse_one_noble_def(f)? {
            defs.push(d);
        }
    }
    if defs.is_empty() {
        return Err("no `(def ...)` declarations found in .noble module".to_string());
    }
    Ok(defs)
}

fn parse_stack_effect_sig(sig: &str) -> Result<(Vec<ScalarTy>, ScalarTy), String> {
    let cleaned = sig.replace([':', '(', ')'], " ");
    let parts: Vec<&str> = cleaned.split("--").collect();
    if parts.len() != 2 {
        return Err(format!(
            "expected stack effect `(<in> -- <out>)`, got `{sig}`"
        ));
    }
    let mut inputs = Vec::new();
    for tok in parts[0].split_whitespace() {
        inputs.push(ScalarTy::parse(tok)?);
    }
    let out_toks: Vec<&str> = parts[1].split_whitespace().collect();
    if out_toks.len() != 1 {
        return Err(format!("expected single output type in `{sig}`"));
    }
    let output = ScalarTy::parse(out_toks[0])?;
    Ok((inputs, output))
}

fn topo_sort_defs(defs: Vec<NobleDef>, dep_map: &BTreeMap<String, Vec<String>>) -> Vec<NobleDef> {
    let by_name: BTreeMap<String, NobleDef> =
        defs.into_iter().map(|d| (d.name.clone(), d)).collect();
    let mut visited = std::collections::BTreeSet::new();
    let mut ordered = Vec::with_capacity(by_name.len());
    fn visit(
        name: &str,
        by_name: &BTreeMap<String, NobleDef>,
        dep_map: &BTreeMap<String, Vec<String>>,
        visited: &mut std::collections::BTreeSet<String>,
        ordered: &mut Vec<NobleDef>,
    ) {
        if !visited.insert(name.to_string()) {
            return;
        }
        if let Some(deps) = dep_map.get(name) {
            for dep in deps {
                let short = dep.rsplit('.').next().unwrap_or(dep);
                if by_name.contains_key(short) {
                    visit(short, by_name, dep_map, visited, ordered);
                }
            }
        }
        if let Some(d) = by_name.get(name) {
            ordered.push(d.clone());
        }
    }
    for name in by_name.keys() {
        visit(name, &by_name, dep_map, &mut visited, &mut ordered);
    }
    ordered
}

/// Extracts compilable `def` declarations directly from a `noble-codebase` `AspenSnapshot` JSON,
/// supporting BOTH real Noble `DeclRecord`s (`def <name> [ ... ]` + `: ( <in> -- <out> )` signature)
/// with topological dependency ordering AND S-expr `(def ...)` forms.
pub fn extract_noble_defs_from_snapshot(snapshot_json: &str) -> Result<Vec<NobleDef>, String> {
    let v: serde_json::Value =
        serde_json::from_str(snapshot_json).map_err(|e| format!("invalid snapshot JSON: {e}"))?;
    let defs_obj = v
        .get("definitions")
        .and_then(|d| d.as_object())
        .ok_or("snapshot missing `definitions` object")?;
    let mut out = Vec::new();
    let mut dep_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (_hash, rec) in defs_obj {
        if rec.get("kind").and_then(|k| k.as_str()) != Some("def") {
            continue;
        }
        let Some(name) = rec.get("name").and_then(|s| s.as_str()) else {
            continue;
        };
        let Some(raw) = rec.get("raw_source").and_then(|s| s.as_str()) else {
            continue;
        };
        if let Ok(parsed) = parse_noble_module(raw) {
            out.extend(parsed);
            continue;
        }
        // Standard `noble-codebase` `DeclRecord`: `raw_source = "def <name> [ ... ]"`, `signature = ": ( I64 -- I64 )"`
        if let (Some(lbr), Some(rbr)) = (raw.find('['), raw.rfind(']')) {
            if lbr < rbr {
                let body = raw[lbr + 1..rbr].trim().to_string();
                let sig = rec.get("signature").and_then(|s| s.as_str()).unwrap_or("");
                if let Ok((inputs, output)) = parse_stack_effect_sig(sig) {
                    let deps: Vec<String> = rec
                        .get("deps")
                        .and_then(|d| d.as_array())
                        .map(|arr| {
                            arr.iter()
                                .filter_map(|x| x.as_str().map(String::from))
                                .collect()
                        })
                        .unwrap_or_default();
                    dep_map.insert(name.to_string(), deps);
                    out.push(NobleDef {
                        name: name.to_string(),
                        num_buffers: 0,
                        inputs,
                        output,
                        body,
                    });
                }
            }
        }
    }
    if out.is_empty() {
        return Err(
            "no compilable native `def` declarations found in codebase snapshot".to_string(),
        );
    }
    Ok(topo_sort_defs(out, &dep_map))
}

/// Compiles a multi-function `.noble` module into a single LLVM IR module with internal helpers,
/// exported entry function, `noalias` typed buffers, `f64` + `i64` + zero-alloc ADTs/tuples, and
/// both x86_64 ELF and Apple M4 ARM64 Mach-O targets.
pub fn lower_noble_module_to_native_llvm(
    defs: &[NobleDef],
    entry_name: &str,
) -> Result<NobleModuleArtifacts, String> {
    if defs.is_empty() {
        return Err("cannot compile empty Noble module".to_string());
    }
    if !defs.iter().any(|d| d.name == entry_name) {
        return Err(format!("entry function `{entry_name}` not found in module"));
    }

    let mut known_fns: BTreeMap<String, FnSig> = BTreeMap::new();
    let mut ordered_sigs = Vec::with_capacity(defs.len());
    let mut fn_irs = Vec::with_capacity(defs.len());
    let mut any_fabs = false;
    let mut any_loop_vec = false;

    for def in defs {
        let tokens = tokenize(&def.body);
        let mut pos = 0usize;
        let exprs = parse_seq(&tokens, &mut pos, false)?;

        let mut stack: Vec<StackVal> = def
            .inputs
            .iter()
            .enumerate()
            .map(|(i, ty)| match ty {
                ScalarTy::I64 => StackVal::I64(format!("%in_{i}")),
                ScalarTy::F64 => StackVal::F64(format!("%in_{i}")),
            })
            .collect();
        let mut builder = LlvmSsaBuilder::new(def.num_buffers, &known_fns);
        builder.compile_exprs(&exprs, &mut stack)?;

        if stack.len() != 1 {
            return Err(format!(
                "Noble function `{}` must leave exactly 1 result on stack (got {})",
                def.name,
                stack.len()
            ));
        }
        let ret_val = match (def.output, stack.pop().unwrap()) {
            (ScalarTy::I64, StackVal::I64(v)) => v,
            (ScalarTy::F64, StackVal::F64(v)) => v,
            (exp, got) => {
                return Err(format!(
                    "Noble function `{}` declared output {exp:?}, got {got:?}",
                    def.name
                ))
            }
        };

        any_fabs |= builder.uses_fabs;
        any_loop_vec |= builder.uses_loop_vec;

        let mut args: Vec<String> = (0..def.num_buffers)
            .map(|b| format!("ptr noalias noundef align 8 %buf_{b}"))
            .collect();
        for (i, ty) in def.inputs.iter().enumerate() {
            args.push(format!("{} %in_{i}", ty.llvm_name()));
        }
        let linkage = if def.name == entry_name {
            "define"
        } else {
            "define internal"
        };
        fn_irs.push(format!(
            "{linkage} {} @{}({}) {{\nentry:\n{}  ret {} {ret_val}\n}}\n",
            def.output.llvm_name(),
            def.name,
            args.join(", "),
            builder.body,
            def.output.llvm_name(),
        ));

        let sig = FnSig {
            name: def.name.clone(),
            num_buffers: def.num_buffers,
            inputs: def.inputs.clone(),
            output: def.output,
        };
        known_fns.insert(def.name.clone(), sig.clone());
        ordered_sigs.push(sig);
    }

    let canon_src = serde_json::to_string(defs).unwrap_or_default();
    let src_b3 = blake3_domain("noble-native-module/v1", canon_src.as_bytes());
    let decls = if any_fabs {
        "declare double @llvm.fabs.f64(double)\n\n"
    } else {
        ""
    };
    let meta = if any_loop_vec {
        "\n!0 = distinct !{!0, !1, !2}\n!1 = !{!\"llvm.loop.vectorize.enable\", i1 true}\n!2 = !{!\"llvm.loop.interleave.count\", i32 4}\n"
    } else {
        ""
    };
    let all_fns = fn_irs.join("\n");
    let render = |triple: &str, dl: &str| {
        format!(
            "; Noble multi-function module -> SSA LLVM IR (entry={entry_name}, source_blake3={src_b3})\n\
target datalayout = \"{dl}\"\n\
target triple = \"{triple}\"\n\n\
{decls}{all_fns}{meta}"
        )
    };
    let x86_ir = render(X86_64_TRIPLE, X86_64_DATALAYOUT);
    let arm_ir = render(AARCH64_DARWIN_TRIPLE, AARCH64_DARWIN_DATALAYOUT);

    Ok(NobleModuleArtifacts {
        schema: "noble-native-module-llvm/v1".to_string(),
        entry_name: entry_name.to_string(),
        functions: ordered_sigs,
        source_blake3: src_b3,
        llvm_x86_64_blake3: blake3_domain("noble-native-mod-x86_64/v1", x86_ir.as_bytes()),
        llvm_x86_64_ir: x86_ir,
        llvm_aarch64_darwin_blake3: blake3_domain("noble-native-mod-arm64/v1", arm_ir.as_bytes()),
        llvm_aarch64_darwin_ir: arm_ir,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lowers_stack_combinators_if_and_iterate_to_ssa_llvm() {
        let fib_noble = "0 1 rot [ swap over i64.add ] iterate drop";
        let art = lower_noble_to_native_llvm("fib_mod64", 1, fib_noble).unwrap();
        assert!(art.llvm_x86_64_ir.contains("phi i64"));
        assert!(art.llvm_x86_64_ir.contains("add i64"));
        assert!(art.llvm_aarch64_darwin_ir.contains("arm64-apple-darwin"));

        let branch_noble = "over over i64.lt [ i64.sub ] [ i64.add ] if";
        let bart = lower_noble_to_native_llvm("branch_mix", 2, branch_noble).unwrap();
        assert!(bart.llvm_x86_64_ir.contains("icmp slt i64"));
        assert!(bart.llvm_x86_64_ir.contains("phi i64"));

        // Zero-allocation sum ADT + tuple + buffer lowering
        let adt_noble = "over over i64.lt [ i64.sub inl ] [ i64.add inr ] if [ 3 i64.mul 7 i64.add ] [ 5 i64.mul 11 i64.add ] case";
        let aart = lower_noble_to_native_llvm("adt_dispatch", 2, adt_noble).unwrap();
        assert!(aart.llvm_x86_64_ir.contains("phi i1"));
        assert!(aart.llvm_x86_64_ir.contains("case_inl"));

        let tuple_loop = "0 1 pair swap [ unpair swap over i64.add pair ] iterate unpair drop";
        let tart = lower_noble_to_native_llvm("tuple_fib", 1, tuple_loop).unwrap();
        assert!(tart.llvm_x86_64_ir.contains("phi i64"));

        let buf_loop =
            "0 swap [ iter.idx buf0.load 1 i64.add iter.idx swap buf0.store 1 i64.add ] iterate";
        let buf_art = lower_noble_to_native_llvm_with_buffers("buf_inc", 1, 1, buf_loop).unwrap();
        assert!(buf_art
            .llvm_x86_64_ir
            .contains("ptr noalias noundef align 8 %buf_0"));
        assert!(buf_art.llvm_x86_64_ir.contains("!llvm.loop !0"));
        assert!(buf_art.llvm_x86_64_ir.contains("load i64"));
        assert!(buf_art.llvm_x86_64_ir.contains("store i64"));
    }

    #[test]
    fn lowers_multi_function_noble_module_with_f64_and_calls() {
        let src = r#"
;; Multi-function Noble module with helper calls and f64 arithmetic
(def square_i64
  (inputs (x i64))
  (output i64)
  (body dup i64.mul))

(def poly_f64
  (inputs (a f64) (b f64))
  (output f64)
  (body f64.mul 1.5 f64.add f64.abs))

(def noble_main
  (inputs (n i64))
  (output i64)
  (body dup square_i64 swap i64.to_f64 2.5 poly_f64 f64.to_i64 i64.add))
"#;
        let defs = parse_noble_module(src).unwrap();
        assert_eq!(defs.len(), 3);
        let mod_art = lower_noble_module_to_native_llvm(&defs, "noble_main").unwrap();
        assert!(mod_art
            .llvm_x86_64_ir
            .contains("define internal i64 @square_i64"));
        assert!(mod_art
            .llvm_x86_64_ir
            .contains("define internal double @poly_f64"));
        assert!(mod_art.llvm_x86_64_ir.contains("define i64 @noble_main"));
        assert!(mod_art.llvm_x86_64_ir.contains("call double @poly_f64"));
        assert!(mod_art.llvm_x86_64_ir.contains("@llvm.fabs.f64"));
    }
}
