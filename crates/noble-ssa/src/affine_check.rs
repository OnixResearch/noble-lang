use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::ir::blake3_domain;

/// Upstream linear/affine ownership proof certificate (`NOBLE-AFFINE-01`).
/// Emitting LLVM `noalias` on buffer pointers is ONLY sound when justified by this certificate.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct AffineProofCertificate {
    pub schema: String,
    pub fn_name: String,
    pub num_buffers: usize,
    pub proven_disjoint_buffers: bool,
    pub linear_ops_checked: usize,
    pub dup_copy_checks: usize,
    pub certificate_blake3: String,
}

/// Defense-in-depth lowered LLVM-IR provenance backstop report (`NOBLE-LLVM-AUDIT-01`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct LlvmProvenanceAudit {
    pub schema: String,
    pub passed: bool,
    pub noalias_params_checked: usize,
    pub upstream_cert_blake3: String,
    pub audit_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum TyVal {
    /// Pure copyable `Data` (scalars, tuples of Data, sum ADTs of Data).
    Data,
    /// Move-only linear `Buffer` handle rooted at buffer parameter `root_id` (NOT `Copy`!).
    LinearBuf(usize),
    /// Quotation AST tokens.
    Quote(Vec<ATok>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ATok {
    Word(String),
    Quote(Vec<ATok>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RootState {
    Live,
    Moved,
}

fn tokenize_affine(src: &str) -> Result<Vec<ATok>, String> {
    let mut flat = Vec::with_capacity(src.len().saturating_div(4).max(16));
    for line in src.lines() {
        let stripped = line.split('#').next().unwrap_or(line);
        let stripped = stripped.split("//").next().unwrap_or(stripped);
        let mut cur = String::new();
        for ch in stripped.chars() {
            match ch {
                '[' | ']' => {
                    if !cur.is_empty() {
                        flat.push(std::mem::take(&mut cur));
                    }
                    flat.push(ch.to_string());
                }
                c if c.is_whitespace() => {
                    if !cur.is_empty() {
                        flat.push(std::mem::take(&mut cur));
                    }
                }
                c => cur.push(c),
            }
        }
        if !cur.is_empty() {
            flat.push(cur);
        }
    }
    fn parse(flat: &[String], pos: &mut usize, stop: bool) -> Result<Vec<ATok>, String> {
        let mut out = Vec::with_capacity(flat.len().saturating_sub(*pos));
        while *pos < flat.len() {
            match flat[*pos].as_str() {
                "]" => {
                    if stop {
                        *pos = (*pos).saturating_add(1);
                        return Ok(out);
                    }
                    return Err("E_AFFINE_SYNTAX: unexpected `]`".into());
                }
                "[" => {
                    *pos = (*pos).saturating_add(1);
                    out.push(ATok::Quote(parse(flat, pos, true)?));
                }
                w => {
                    *pos = (*pos).saturating_add(1);
                    out.push(ATok::Word(w.to_string()));
                }
            }
        }
        if stop {
            return Err("E_AFFINE_SYNTAX: unclosed `[`".into());
        }
        Ok(out)
    }
    let mut pos = 0;
    parse(&flat, &mut pos, false)
}

struct AffineChecker {
    num_buffers: usize,
    roots: BTreeMap<usize, RootState>,
    linear_ops_checked: usize,
    dup_copy_checks: usize,
}

impl AffineChecker {
    fn new(num_buffers: usize) -> Self {
        let roots: BTreeMap<usize, RootState> = (0..num_buffers)
            .map(|b| (b, RootState::Live))
            .collect();
        Self {
            num_buffers,
            roots,
            linear_ops_checked: 0,
            dup_copy_checks: 0,
        }
    }

    fn require_live_buf(&mut self, idx: usize, op: &str) -> Result<(), String> {
        if idx >= self.num_buffers {
            return Err(format!(
                "E_AFFINE_OOB: buffer `buf{idx}` out of bounds (num_buffers={})",
                self.num_buffers
            ));
        }
        match self.roots.get(&idx) {
            Some(RootState::Live) => {
                self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                Ok(())
            }
            Some(RootState::Moved) => Err(format!(
                "E_AFFINE_USE_AFTER_MOVE: buffer `buf{idx}` used at `{op}` after move/free"
            )),
            None => Err(format!("E_AFFINE_UNKNOWN: unknown buffer `buf{idx}`")),
        }
    }

    fn move_buf(&mut self, idx: usize, op: &str) -> Result<(), String> {
        self.require_live_buf(idx, op)?;
        self.roots.insert(idx, RootState::Moved);
        Ok(())
    }

    fn check_seq(&mut self, seq: &[ATok], stack: &mut Vec<TyVal>) -> Result<(), String> {
        for tok in seq {
            match tok {
                ATok::Quote(q) => stack.push(TyVal::Quote(q.clone())),
                ATok::Word(w) => self.check_word(w, stack)?,
            }
        }
        Ok(())
    }

    fn check_word(&mut self, word: &str, stack: &mut Vec<TyVal>) -> Result<(), String> {
        // Explicit first-class buffer handle push / move / borrow operations:
        // `bufN.handle` pushes a move-only LinearBuf(N) onto the stack (consuming root N until returned or freed).
        // `bufN.free` consumes root N permanently.
        // `bufN.alias` (explicit multi-arg alias check) rejects duplicate root provenance.
        if let Some(rest) = word
            .strip_prefix("buf")
            .or_else(|| word.strip_prefix("fbuf"))
        {
            if let Some((idx_s, op)) = rest.split_once('.') {
                if let Ok(buf_idx) = idx_s.parse::<usize>() {
                    match op {
                        "load" => {
                            self.require_live_buf(buf_idx, word)?;
                            stack.pop().ok_or("E_AFFINE_STACK: underflow at load")?;
                            stack.push(TyVal::Data);
                            return Ok(());
                        }
                        "store" => {
                            self.require_live_buf(buf_idx, word)?;
                            stack
                                .pop()
                                .ok_or("E_AFFINE_STACK: underflow at store(val)")?;
                            stack
                                .pop()
                                .ok_or("E_AFFINE_STACK: underflow at store(idx)")?;
                            return Ok(());
                        }
                        "handle" => {
                            // Moves linear buffer root onto stack as a move-only `LinearBuf` value!
                            self.move_buf(buf_idx, word)?;
                            stack.push(TyVal::LinearBuf(buf_idx));
                            return Ok(());
                        }
                        "free" => {
                            self.move_buf(buf_idx, word)?;
                            return Ok(());
                        }
                        _ => {}
                    }
                }
            }
        }

        // First-class linear buffer ops on stack values
        match word {
            "buf.load" => {
                let _idx = stack.pop().ok_or("E_AFFINE_STACK: buf.load idx")?;
                match stack.pop() {
                    Some(TyVal::LinearBuf(id)) => {
                        self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                        stack.push(TyVal::LinearBuf(id));
                        stack.push(TyVal::Data);
                        return Ok(());
                    }
                    other => {
                        return Err(format!(
                            "E_AFFINE_TYPE: `buf.load` expected LinearBuf, got {other:?}"
                        ))
                    }
                }
            }
            "buf.free" => match stack.pop() {
                Some(TyVal::LinearBuf(_)) => {
                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                    return Ok(());
                }
                other => {
                    return Err(format!(
                        "E_AFFINE_TYPE: `buf.free` expected LinearBuf, got {other:?}"
                    ))
                }
            },
            "buf.pair_call" => {
                // Verifies two linear buffer arguments passed to a callee have disjoint roots!
                let b = stack.pop().ok_or("E_AFFINE_STACK: buf.pair_call b")?;
                let a = stack.pop().ok_or("E_AFFINE_STACK: buf.pair_call a")?;
                match (a, b) {
                    (TyVal::LinearBuf(r1), TyVal::LinearBuf(r2)) => {
                        if r1 == r2 {
                            return Err(format!(
                                "E_AFFINE_ALIAS_VIOLATION: overlapping mutable buffer provenance `buf{r1}` passed twice"
                            ));
                        }
                        self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                        stack.push(TyVal::Data);
                        return Ok(());
                    }
                    other => {
                        return Err(format!(
                            "E_AFFINE_TYPE: `buf.pair_call` expected two LinearBufs, got {other:?}"
                        ))
                    }
                }
            }
            // Core linear typing rule (Fable's insight!): `dup` REQUIRES `Copy` (`Data`)!
            "dup" => {
                let top = stack
                    .last()
                    .ok_or("E_AFFINE_STACK: underflow at `dup`")?
                    .clone();
                if let TyVal::LinearBuf(id) = top {
                    return Err(format!(
                        "E_AFFINE_DUP_LINEAR: cannot duplicate linear Buffer handle `buf{id}` (`dup` requires Copy/Data)"
                    ));
                }
                self.dup_copy_checks = self.dup_copy_checks.saturating_add(1);
                stack.push(top);
                return Ok(());
            }
            "over" => {
                if stack.len() < 2 {
                    return Err("E_AFFINE_STACK: underflow at `over`".into());
                }
                let v = stack[(stack.len()).saturating_sub(2)].clone();
                if let TyVal::LinearBuf(id) = v {
                    return Err(format!(
                        "E_AFFINE_DUP_LINEAR: cannot duplicate linear Buffer handle `buf{id}` via `over` (`over` requires Copy/Data)"
                    ));
                }
                self.dup_copy_checks = self.dup_copy_checks.saturating_add(1);
                stack.push(v);
                return Ok(());
            }
            "drop" => {
                stack.pop().ok_or("E_AFFINE_STACK: underflow at `drop`")?;
                return Ok(());
            }
            "swap" => {
                let b = stack.pop().ok_or("E_AFFINE_STACK: underflow at `swap`")?;
                let a = stack.pop().ok_or("E_AFFINE_STACK: underflow at `swap`")?;
                stack.push(b);
                stack.push(a);
                return Ok(());
            }
            "rot" => {
                let c = stack.pop().ok_or("E_AFFINE_STACK: underflow at `rot`")?;
                let b = stack.pop().ok_or("E_AFFINE_STACK: underflow at `rot`")?;
                let a = stack.pop().ok_or("E_AFFINE_STACK: underflow at `rot`")?;
                stack.push(b);
                stack.push(c);
                stack.push(a);
                return Ok(());
            }
            "dip" => {
                let Some(TyVal::Quote(q)) = stack.pop() else {
                    return Err("E_AFFINE_STACK: `dip` expected quotation".into());
                };
                let saved = stack.pop().ok_or("E_AFFINE_STACK: underflow at `dip`")?;
                self.check_seq(&q, stack)?;
                stack.push(saved);
                return Ok(());
            }
            "pair" => {
                let b = stack.pop().ok_or("E_AFFINE_STACK: pair")?;
                let a = stack.pop().ok_or("E_AFFINE_STACK: pair")?;
                if matches!(a, TyVal::LinearBuf(_)) || matches!(b, TyVal::LinearBuf(_)) {
                    return Err(
                        "E_AFFINE_PAIR_LINEAR: cannot pack move-only LinearBuf into copyable Data pair"
                            .into(),
                    );
                }
                stack.push(TyVal::Data);
                return Ok(());
            }
            "unpair" => {
                stack.pop().ok_or("E_AFFINE_STACK: unpair")?;
                stack.push(TyVal::Data);
                stack.push(TyVal::Data);
                return Ok(());
            }
            "inl" | "inr" => {
                stack.pop().ok_or("E_AFFINE_STACK: inl/inr")?;
                stack.push(TyVal::Data);
                return Ok(());
            }
            "if" => {
                let Some(TyVal::Quote(else_q)) = stack.pop() else {
                    return Err("E_AFFINE_STACK: `if` else quote".into());
                };
                let Some(TyVal::Quote(then_q)) = stack.pop() else {
                    return Err("E_AFFINE_STACK: `if` then quote".into());
                };
                stack.pop().ok_or("E_AFFINE_STACK: `if` cond")?;

                let saved_roots = self.roots.clone();
                let mut then_stack = stack.clone();
                self.check_seq(&then_q, &mut then_stack)?;
                let then_roots = self.roots.clone();

                self.roots = saved_roots;
                let mut else_stack = stack.clone();
                self.check_seq(&else_q, &mut else_stack)?;
                let else_roots = self.roots.clone();

                // Conservative join: moved in EITHER branch -> moved after join!
                for b in 0..self.num_buffers {
                    if then_roots[&b] == RootState::Moved || else_roots[&b] == RootState::Moved {
                        self.roots.insert(b, RootState::Moved);
                    }
                }
                *stack = then_stack;
                return Ok(());
            }
            "case" => {
                let Some(TyVal::Quote(right_q)) = stack.pop() else {
                    return Err("E_AFFINE_STACK: `case` right quote".into());
                };
                let Some(TyVal::Quote(left_q)) = stack.pop() else {
                    return Err("E_AFFINE_STACK: `case` left quote".into());
                };
                stack.pop().ok_or("E_AFFINE_STACK: `case` scrutinee")?;

                let saved_roots = self.roots.clone();
                let mut l_stack = stack.clone();
                l_stack.push(TyVal::Data);
                self.check_seq(&left_q, &mut l_stack)?;
                let l_roots = self.roots.clone();

                self.roots = saved_roots;
                let mut r_stack = stack.clone();
                r_stack.push(TyVal::Data);
                self.check_seq(&right_q, &mut r_stack)?;
                let r_roots = self.roots.clone();

                for b in 0..self.num_buffers {
                    if l_roots[&b] == RootState::Moved || r_roots[&b] == RootState::Moved {
                        self.roots.insert(b, RootState::Moved);
                    }
                }
                *stack = l_stack;
                return Ok(());
            }
            "iterate" => {
                let Some(TyVal::Quote(body_q)) = stack.pop() else {
                    return Err("E_AFFINE_STACK: `iterate` body quote".into());
                };
                stack.pop().ok_or("E_AFFINE_STACK: `iterate` count")?;
                let before_roots = self.roots.clone();
                let mut body_stack = stack.clone();
                self.check_seq(&body_q, &mut body_stack)?;
                // Moving/freeing a buffer inside an unbounded/counted loop would double-free on iteration 2!
                for b in 0..self.num_buffers {
                    if before_roots[&b] == RootState::Live && self.roots[&b] == RootState::Moved {
                        return Err(format!(
                            "E_AFFINE_MOVE_IN_LOOP: cannot move/free linear buffer `buf{b}` inside `iterate` loop (would use-after-move on iteration >= 2)"
                        ));
                    }
                }
                *stack = body_stack;
                return Ok(());
            }
            "iter.idx" => {
                stack.push(TyVal::Data);
                return Ok(());
            }
            "i64.neg" | "f64.neg" | "f64.abs" | "i64.to_f64" | "f64.to_i64" => {
                stack.pop().ok_or("E_AFFINE_STACK: unary op")?;
                stack.push(TyVal::Data);
                return Ok(());
            }
            "i64.add" | "+" | "i64.sub" | "-" | "i64.mul" | "*" | "i64.and" | "i64.or"
            | "i64.xor" | "i64.shl" | "i64.shr" | "i64.eq" | "i64.lt" | "i64.gt" | "i64.ult"
            | "f64.add" | "f64.sub" | "f64.mul" | "f64.div" | "f64.lt" | "f64.gt" => {
                stack.pop().ok_or("E_AFFINE_STACK: binop rhs")?;
                stack.pop().ok_or("E_AFFINE_STACK: binop lhs")?;
                stack.push(TyVal::Data);
                return Ok(());
            }
            _ => {
                // Literal (i64 / hex / f64)
                stack.push(TyVal::Data);
            }
        }
        Ok(())
    }
}

/// Checks upstream linear/affine buffer ownership (`dup: Copy`, no use-after-move, no move-in-loop,
/// disjoint buffer provenance) before lowering, issuing an `AffineProofCertificate` that justifies
/// emitting LLVM `noalias` attributes.
pub fn check_noble_buffer_linearity(
    fn_name: &str,
    num_buffers: usize,
    num_inputs: usize,
    noble_source: &str,
) -> Result<AffineProofCertificate, String> {
    let seq = tokenize_affine(noble_source)?;
    let mut checker = AffineChecker::new(num_buffers);
    let mut stack: Vec<TyVal> = (0..num_inputs).map(|_| TyVal::Data).collect();
    checker.check_seq(&seq, &mut stack)?;

    // Also verify no duplicate linear handles exist simultaneously on the exit stack
    let mut seen_handles = BTreeSet::new();
    for v in &stack {
        if let TyVal::LinearBuf(id) = v {
            if !seen_handles.insert(*id) {
                return Err(format!(
                    "E_AFFINE_ALIAS_VIOLATION: duplicate live LinearBuf `buf{id}` on exit stack"
                ));
            }
        }
    }

    let payload = format!(
        "noble-affine-01|{fn_name}|bufs={num_buffers}|ops={}|dups={}|src={}",
        checker.linear_ops_checked,
        checker.dup_copy_checks,
        blake3_domain("noble-native-src/v1", noble_source.as_bytes())
    );
    Ok(AffineProofCertificate {
        schema: "noble-affine-cert/v1".to_string(),
        fn_name: fn_name.to_string(),
        num_buffers,
        proven_disjoint_buffers: true,
        linear_ops_checked: checker.linear_ops_checked,
        dup_copy_checks: checker.dup_copy_checks,
        certificate_blake3: blake3_domain("noble-affine-cert/v1", payload.as_bytes()),
    })
}

/// Defense-in-depth lowered LLVM-IR provenance backstop audit (`borrIR`-style backstop):
/// Refuses pointer laundering (`inttoptr`), provenance stripping (`ptrtoint`), pointer escapes
/// (`store ptr %buf_`), and any `noalias` parameter lacking an upstream `AffineProofCertificate`.
pub fn audit_lowered_llvm_provenance(
    llvm_ir: &str,
    upstream_cert: Option<&AffineProofCertificate>,
) -> Result<LlvmProvenanceAudit, String> {
    let mut noalias_params_checked = 0usize;
    for (line_no, raw) in llvm_ir.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with(';') {
            continue;
        }
        if line.contains("inttoptr") {
            return Err(format!(
                "E_LLVM_INTTOPTR (line {}): pointer laundering via `inttoptr` forbidden in audited Noble LLVM IR",
                line_no.saturating_add(1)
            ));
        }
        if line.contains("ptrtoint") {
            return Err(format!(
                "E_LLVM_PTRTOINT (line {}): provenance stripping via `ptrtoint` forbidden in audited Noble LLVM IR",
                line_no.saturating_add(1)
            ));
        }
        if line.starts_with("store ptr %buf_") || line.contains("store ptr %buf_") {
            return Err(format!(
                "E_LLVM_PTR_ESCAPE (line {}): escaping linear buffer pointer `%buf_` to memory forbidden",
                line_no.saturating_add(1)
            ));
        }
        if line.starts_with("define ") && line.contains("noalias") {
            let count = line.matches("noalias").count();
            noalias_params_checked = noalias_params_checked.saturating_add(count);
            match upstream_cert {
                Some(c) if c.proven_disjoint_buffers && count <= c.num_buffers => {}
                Some(_) | None => {
                    return Err(format!(
                        "E_LLVM_UNJUSTIFIED_NOALIAS (line {}): `noalias` emitted without valid upstream AffineProofCertificate",
                        line_no.saturating_add(1)
                    ));
                }
            }
        }
    }

    let up_b3 = upstream_cert
        .map(|c| c.certificate_blake3.clone())
        .unwrap_or_else(|| "none".to_string());
    let payload = format!(
        "llvm-audit|noalias={noalias_params_checked}|up={up_b3}|ir={}",
        blake3_domain("noble-llvm-ir/v1", llvm_ir.as_bytes())
    );
    Ok(LlvmProvenanceAudit {
        schema: "noble-llvm-provenance-audit/v1".to_string(),
        passed: true,
        noalias_params_checked,
        upstream_cert_blake3: up_b3,
        audit_blake3: blake3_domain("noble-llvm-audit/v1", payload.as_bytes()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn upstream_affine_checker_and_llvm_backstop_catch_all_hazards() {
        // 1. Valid 4M buffer loop passes and justifies `noalias`
        let ok_src = "[ iter.idx buf0.load 1 i64.add iter.idx swap buf0.store ] iterate 0";
        let cert = check_noble_buffer_linearity("vec_inc", 1, 1, ok_src).unwrap();
        assert!(cert.proven_disjoint_buffers);
        assert!(cert.linear_ops_checked >= 2);

        // 2. `dup` on linear Buffer handle MUST fail (`dup` requires Copy/Data!)
        let bad_dup = "buf0.handle dup buf.pair_call";
        assert!(check_noble_buffer_linearity("bad_dup", 1, 0, bad_dup)
            .unwrap_err()
            .contains("E_AFFINE_DUP_LINEAR"));

        // 3. Use-after-move / use-after-free MUST fail
        let bad_uaf = "buf0.free 0 buf0.load";
        assert!(check_noble_buffer_linearity("bad_uaf", 1, 0, bad_uaf)
            .unwrap_err()
            .contains("E_AFFINE_USE_AFTER_MOVE"));

        // 4. Conditional free in one branch followed by use after join MUST fail
        let bad_join = "0 [ buf0.free ] [ ] if 0 buf0.load";
        assert!(check_noble_buffer_linearity("bad_join", 1, 0, bad_join)
            .unwrap_err()
            .contains("E_AFFINE_USE_AFTER_MOVE"));

        // 5. Moving/freeing buffer inside `iterate` loop MUST fail
        let bad_loop = "10 [ buf0.free ] iterate 0";
        assert!(check_noble_buffer_linearity("bad_loop", 1, 0, bad_loop)
            .unwrap_err()
            .contains("E_AFFINE_MOVE_IN_LOOP"));

        // 6. Lowered LLVM backstop catches `noalias` without cert, `inttoptr`, and `store ptr %buf_`
        let good_ir = "define i64 @vec_inc(ptr noalias noundef align 8 %buf_0, i64 %in_0) {\nentry:\n  ret i64 0\n}\n";
        assert!(audit_lowered_llvm_provenance(good_ir, Some(&cert)).is_ok());
        assert!(audit_lowered_llvm_provenance(good_ir, None)
            .unwrap_err()
            .contains("E_LLVM_UNJUSTIFIED_NOALIAS"));

        let bad_inttoptr =
            "define i64 @f(i64 %x) {\n  %p = inttoptr i64 %x to ptr\n  ret i64 0\n}\n";
        assert!(audit_lowered_llvm_provenance(bad_inttoptr, None)
            .unwrap_err()
            .contains("E_LLVM_INTTOPTR"));

        let bad_escape = "define i64 @f(ptr noalias %buf_0, ptr %slot) {\n  store ptr %buf_0, ptr %slot\n  ret i64 0\n}\n";
        assert!(audit_lowered_llvm_provenance(bad_escape, Some(&cert))
            .unwrap_err()
            .contains("E_LLVM_PTR_ESCAPE"));
    }
}
