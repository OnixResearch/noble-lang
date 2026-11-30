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

#[derive(Clone, Debug)]
enum StackVal {
    I64(String),
    Quote(Vec<Expr>),
}

struct LlvmSsaBuilder {
    body: String,
    next_tmp: usize,
    next_lbl: usize,
    cur_block: String,
}

impl LlvmSsaBuilder {
    fn new() -> Self {
        Self {
            body: String::new(),
            next_tmp: 0,
            next_lbl: 0,
            cur_block: "entry".to_string(),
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
            Some(StackVal::Quote(_)) => Err(format!("`{op}` expected i64, got quotation")),
            None => Err(format!("stack underflow at `{op}`")),
        }
    }

    fn pop_quote(stack: &mut Vec<StackVal>, op: &str) -> Result<Vec<Expr>, String> {
        match stack.pop() {
            Some(StackVal::Quote(q)) => Ok(q),
            Some(StackVal::I64(_)) => Err(format!("`{op}` expected quotation, got i64")),
            None => Err(format!("stack underflow at `{op}`")),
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

            // Wrapping 64-bit arithmetic & bitwise ops (exact BitVec 64 semantics, zero UB)
            "i64.add" | "+" => self.emit_binop(stack, "add", word)?,
            "i64.sub" | "-" => self.emit_binop(stack, "sub", word)?,
            "i64.mul" | "*" => self.emit_binop(stack, "mul", word)?,
            "i64.and" => self.emit_binop(stack, "and", word)?,
            "i64.or" => self.emit_binop(stack, "or", word)?,
            "i64.xor" => self.emit_binop(stack, "xor", word)?,
            "i64.shl" => {
                // Masked shift mod 64 (zero LLVM poison!)
                let rhs = Self::pop_i64(stack, word)?;
                let lhs = Self::pop_i64(stack, word)?;
                let m = self.fresh_val("sh_");
                let r = self.fresh_val("v_");
                self.emit_line(&format!("{m} = and i64 {rhs}, 63"));
                self.emit_line(&format!("{r} = shl i64 {lhs}, {m}"));
                stack.push(StackVal::I64(r));
            }
            "i64.shr" => {
                // Logical unsigned shift right, masked mod 64 (zero LLVM poison!)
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
                    match (tv, ev) {
                        (StackVal::I64(a), StackVal::I64(b)) => {
                            if a == b {
                                merged.push(StackVal::I64(a));
                            } else {
                                let phi = self.fresh_val("phi_");
                                self.emit_line(&format!(
                                    "{phi} = phi i64 [ {a}, %{then_end_blk} ], [ {b}, %{else_end_blk} ]"
                                ));
                                merged.push(StackVal::I64(phi));
                            }
                        }
                        _ => {
                            return Err(
                                "`if` branches must produce i64 values on stack".to_string()
                            );
                        }
                    }
                }
                *stack = merged;
            }

            // Counted loop: `<state...> <count> [ body ] iterate`
            // Runs `body` `max(0, count)` times with zero runtime stack allocation (pure SSA phi loop!).
            "iterate" => {
                let body_q = Self::pop_quote(stack, "iterate(body)")?;
                let count = Self::pop_i64(stack, "iterate(count)")?;

                let state_len = stack.len();
                let mut init_vals = Vec::with_capacity(state_len);
                for sv in stack.iter() {
                    match sv {
                        StackVal::I64(v) => init_vals.push(v.clone()),
                        StackVal::Quote(_) => {
                            return Err("`iterate` state stack must contain i64 values".to_string())
                        }
                    }
                }

                let pre_blk = self.cur_block.clone();
                let lbl_hdr = self.fresh_lbl("iter_hdr");
                let lbl_body = self.fresh_lbl("iter_body");
                let lbl_exit = self.fresh_lbl("iter_exit");
                let idx_phi = self.fresh_val("i_");
                let idx_next = self.fresh_val("i_next_");
                let cond = self.fresh_val("iter_cmp_");

                let mut state_phis = Vec::with_capacity(state_len);
                for _ in 0..state_len {
                    state_phis.push(self.fresh_val("st_"));
                }

                // Compile body into a scratch builder so we know the exact back-edge values & block!
                let mut body_builder = LlvmSsaBuilder {
                    body: String::new(),
                    next_tmp: self.next_tmp,
                    next_lbl: self.next_lbl,
                    cur_block: lbl_body.clone(),
                };
                let mut body_stack: Vec<StackVal> = state_phis
                    .iter()
                    .map(|p| StackVal::I64(p.clone()))
                    .collect();
                body_builder.compile_exprs(&body_q, &mut body_stack)?;
                if body_stack.len() != state_len {
                    return Err(format!(
                        "`iterate` body must preserve stack depth (expected {state_len}, got {})",
                        body_stack.len()
                    ));
                }
                let mut next_vals = Vec::with_capacity(state_len);
                for sv in body_stack {
                    match sv {
                        StackVal::I64(v) => next_vals.push(v),
                        StackVal::Quote(_) => {
                            return Err("`iterate` body must leave i64 values on stack".to_string())
                        }
                    }
                }
                let body_end_blk = body_builder.cur_block.clone();
                self.next_tmp = body_builder.next_tmp;
                self.next_lbl = body_builder.next_lbl;

                // Emit canonical LLVM loop: pre -> hdr -> body -> hdr / exit
                self.emit_line(&format!("br label %{lbl_hdr}"));
                self.emit_label(&lbl_hdr);
                self.emit_line(&format!(
                    "{idx_phi} = phi i64 [ 0, %{pre_blk} ], [ {idx_next}, %{body_end_blk} ]"
                ));
                for k in 0..state_len {
                    self.emit_line(&format!(
                        "{} = phi i64 [ {}, %{pre_blk} ], [ {}, %{body_end_blk} ]",
                        state_phis[k], init_vals[k], next_vals[k]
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
                *stack = state_phis.into_iter().map(StackVal::I64).collect();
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
    pub noble_source_blake3: String,
    pub llvm_x86_64_ir: String,
    pub llvm_x86_64_blake3: String,
    pub llvm_aarch64_darwin_ir: String,
    pub llvm_aarch64_darwin_blake3: String,
}

fn render_llvm_module(
    triple: &str,
    datalayout: &str,
    fn_name: &str,
    num_inputs: usize,
    source_b3: &str,
    body: &str,
    ret_val: &str,
) -> String {
    let args: Vec<String> = (0..num_inputs).map(|i| format!("i64 %in_{i}")).collect();
    format!(
        "; Noble concatenative source -> SSA LLVM IR (zero runtime stack, source_blake3={source_b3})\n\
target datalayout = \"{datalayout}\"\n\
target triple = \"{triple}\"\n\n\
define i64 @{fn_name}({}) {{\n\
entry:\n\
{body}  ret i64 {ret_val}\n\
}}\n",
        args.join(", ")
    )
}

/// Lowers pure concatenative Noble code (stack combinators, wrapping `i64` arithmetic/bitwise,
/// `if` branches, and counted `iterate` loops) directly into zero-overhead SSA LLVM IR for
/// both `x86_64-unknown-linux-gnu` and `arm64-apple-darwin` (compilable via `opt -O3` + `llc -O3`).
pub fn lower_noble_to_native_llvm(
    fn_name: &str,
    num_inputs: usize,
    noble_source: &str,
) -> Result<NobleNativeArtifacts, String> {
    let tokens = tokenize(noble_source);
    let mut pos = 0usize;
    let exprs = parse_seq(&tokens, &mut pos, false)?;

    let mut stack: Vec<StackVal> = (0..num_inputs)
        .map(|i| StackVal::I64(format!("%in_{i}")))
        .collect();
    let mut builder = LlvmSsaBuilder::new();
    builder.compile_exprs(&exprs, &mut stack)?;

    if stack.len() != 1 {
        return Err(format!(
            "Noble native function `{fn_name}` must leave exactly 1 i64 result on stack (got {})",
            stack.len()
        ));
    }
    let ret_val = match stack.pop().unwrap() {
        StackVal::I64(v) => v,
        StackVal::Quote(_) => {
            return Err("Noble native function cannot return a quotation".to_string())
        }
    };

    let src_b3 = blake3_domain("noble-native-src/v1", noble_source.as_bytes());
    let x86_ir = render_llvm_module(
        X86_64_TRIPLE,
        X86_64_DATALAYOUT,
        fn_name,
        num_inputs,
        &src_b3,
        &builder.body,
        &ret_val,
    );
    let arm_ir = render_llvm_module(
        AARCH64_DARWIN_TRIPLE,
        AARCH64_DARWIN_DATALAYOUT,
        fn_name,
        num_inputs,
        &src_b3,
        &builder.body,
        &ret_val,
    );

    Ok(NobleNativeArtifacts {
        schema: "noble-native-llvm/v1".to_string(),
        fn_name: fn_name.to_string(),
        num_inputs,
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
    }
}
