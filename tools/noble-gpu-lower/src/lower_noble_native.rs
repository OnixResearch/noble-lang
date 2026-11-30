use serde::{Deserialize, Serialize};

use crate::ir::blake3_domain;
use crate::lower_llvm_gpu::{X86_64_DATALAYOUT, X86_64_TRIPLE};

pub const AARCH64_DARWIN_TRIPLE: &str = "arm64-apple-darwin";
pub const AARCH64_DARWIN_DATALAYOUT: &str =
    "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32";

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
            (StackVal::Pair(a1, a2), StackVal::Pair(b1, b2)) => {
                a1.shape_matches(b1) && a2.shape_matches(b2)
            }
            (StackVal::Sum { .. }, StackVal::Sum { .. }) => true,
            _ => false,
        }
    }
}

struct LlvmSsaBuilder {
    body: String,
    next_tmp: usize,
    next_lbl: usize,
    cur_block: String,
    num_buffers: usize,
}

impl LlvmSsaBuilder {
    fn new(num_buffers: usize) -> Self {
        Self {
            body: String::new(),
            next_tmp: 0,
            next_lbl: 0,
            cur_block: "entry".to_string(),
            num_buffers,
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

                let mut body_builder = LlvmSsaBuilder {
                    body: String::new(),
                    next_tmp: self.next_tmp,
                    next_lbl: self.next_lbl,
                    cur_block: lbl_body.clone(),
                    num_buffers: self.num_buffers,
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
                self.emit_line(&format!("br label %{lbl_hdr}"));

                self.emit_label(&lbl_exit);
                let mut out_cursor = 0usize;
                *stack = templates
                    .iter()
                    .map(|t| t.rebuild_from_ssa(&state_phis, &mut out_cursor))
                    .collect();
            }

            other => return Err(format!("unsupported Noble native word `{other}`")),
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
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NobleNativeArtifacts {
    pub schema: String,
    pub fn_name: String,
    pub num_inputs: usize,
    pub num_buffers: usize,
    pub noble_source_blake3: String,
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
) -> String {
    let mut args: Vec<String> = (0..num_buffers).map(|b| format!("ptr %buf_{b}")).collect();
    args.extend((0..num_inputs).map(|i| format!("i64 %in_{i}")));
    format!(
        "; Noble concatenative source -> SSA LLVM IR (zero runtime stack/ADT alloc, source_blake3={source_b3})\n\
target datalayout = \"{datalayout}\"\n\
target triple = \"{triple}\"\n\n\
define i64 @{fn_name}({}) {{\n\
entry:\n\
{body}  ret i64 {ret_val}\n\
}}\n",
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
/// tagged sum ADTs (`inl`/`inr`/`case`), branching `if`, counted `iterate` loops, and typed
/// mutable `i64` buffers (`buf0.load`/`buf0.store`) — directly into zero-overhead SSA LLVM IR.
pub fn lower_noble_to_native_llvm_with_buffers(
    fn_name: &str,
    num_buffers: usize,
    num_inputs: usize,
    noble_source: &str,
) -> Result<NobleNativeArtifacts, String> {
    let tokens = tokenize(noble_source);
    let mut pos = 0usize;
    let exprs = parse_seq(&tokens, &mut pos, false)?;

    let mut stack: Vec<StackVal> = (0..num_inputs)
        .map(|i| StackVal::I64(format!("%in_{i}")))
        .collect();
    let mut builder = LlvmSsaBuilder::new(num_buffers);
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
    );

    Ok(NobleNativeArtifacts {
        schema: "noble-native-llvm/v1".to_string(),
        fn_name: fn_name.to_string(),
        num_inputs,
        num_buffers,
        noble_source_blake3: src_b3,
        llvm_x86_64_blake3: blake3_domain("noble-native-x86_64-llvm/v1", x86_ir.as_bytes()),
        llvm_x86_64_ir: x86_ir,
        llvm_aarch64_darwin_blake3: blake3_domain("noble-native-arm64-llvm/v1", arm_ir.as_bytes()),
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

        let buf_loop = "0 swap [ dup buf0.load 1 i64.add over swap buf0.store 1 i64.add ] iterate";
        let buf_art = lower_noble_to_native_llvm_with_buffers("buf_inc", 1, 1, buf_loop).unwrap();
        assert!(buf_art.llvm_x86_64_ir.contains("ptr %buf_0"));
        assert!(buf_art.llvm_x86_64_ir.contains("load i64"));
        assert!(buf_art.llvm_x86_64_ir.contains("store i64"));
    }
}
