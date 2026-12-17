use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::ir::blake3_domain;

/// Maximum allowed nested quotation depth in `tokenize_affine`.
pub const MAX_AFFINE_DEPTH: usize = 64;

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
    fn parse(
        flat: &[String],
        pos: &mut usize,
        stop: bool,
        depth: usize,
    ) -> Result<Vec<ATok>, String> {
        if depth > MAX_AFFINE_DEPTH {
            return Err(format!(
                "E_AFFINE_DEPTH: quotation nesting exceeds MAX_AFFINE_DEPTH ({MAX_AFFINE_DEPTH})"
            ));
        }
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
                    out.push(ATok::Quote(parse(
                        flat,
                        pos,
                        true,
                        depth.saturating_add(1),
                    )?));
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
    parse(&flat, &mut pos, false, 0)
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
                            let idx_val =
                                stack.pop().ok_or("E_AFFINE_STACK: underflow at load")?;
                            if matches!(idx_val, TyVal::LinearBuf(_)) {
                                return Err(format!(
                                    "E_AFFINE_TYPE: `{word}` index cannot be LinearBuf"
                                ));
                            }
                            stack.push(TyVal::Data);
                            return Ok(());
                        }
                        "store" => {
                            self.require_live_buf(buf_idx, word)?;
                            let val = stack
                                .pop()
                                .ok_or("E_AFFINE_STACK: underflow at store(val)")?;
                            let idx_val = stack
                                .pop()
                                .ok_or("E_AFFINE_STACK: underflow at store(idx)")?;
                            if matches!(val, TyVal::LinearBuf(_))
                                || matches!(idx_val, TyVal::LinearBuf(_))
                            {
                                return Err(format!(
                                    "E_AFFINE_TYPE: `{word}` value/index cannot be LinearBuf"
                                ));
                            }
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
                let idx_val = stack.pop().ok_or("E_AFFINE_STACK: buf.load idx")?;
                if matches!(idx_val, TyVal::LinearBuf(_)) {
                    return Err("E_AFFINE_TYPE: `buf.load` index cannot be LinearBuf".into());
                }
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
                let v = stack.pop().ok_or("E_AFFINE_STACK: unpair")?;
                if matches!(v, TyVal::LinearBuf(_)) {
                    return Err(
                        "E_AFFINE_TYPE: `unpair` cannot operate on move-only LinearBuf".into(),
                    );
                }
                stack.push(TyVal::Data);
                stack.push(TyVal::Data);
                return Ok(());
            }
            "inl" | "inr" => {
                let v = stack.pop().ok_or("E_AFFINE_STACK: inl/inr")?;
                if matches!(v, TyVal::LinearBuf(_)) {
                    return Err(format!(
                        "E_AFFINE_TYPE: `{word}` cannot wrap move-only LinearBuf into copyable Data"
                    ));
                }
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
                let cond = stack.pop().ok_or("E_AFFINE_STACK: `if` cond")?;
                if matches!(cond, TyVal::LinearBuf(_)) {
                    return Err("E_AFFINE_TYPE: `if` condition cannot be LinearBuf".into());
                }

                let saved_roots = self.roots.clone();
                let mut then_stack = stack.clone();
                self.check_seq(&then_q, &mut then_stack)?;
                let then_roots = self.roots.clone();

                self.roots = saved_roots;
                let mut else_stack = stack.clone();
                self.check_seq(&else_q, &mut else_stack)?;
                let else_roots = self.roots.clone();

                if then_stack != else_stack {
                    return Err(format!(
                        "E_AFFINE_BRANCH_MISMATCH: `if` branches produce incompatible stacks (then={then_stack:?}, else={else_stack:?})"
                    ));
                }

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
                let scrutinee = stack.pop().ok_or("E_AFFINE_STACK: `case` scrutinee")?;
                if matches!(scrutinee, TyVal::LinearBuf(_)) {
                    return Err("E_AFFINE_TYPE: `case` scrutinee cannot be LinearBuf".into());
                }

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

                if l_stack != r_stack {
                    return Err(format!(
                        "E_AFFINE_BRANCH_MISMATCH: `case` arms produce incompatible stacks (left={l_stack:?}, right={r_stack:?})"
                    ));
                }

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
                let count = stack.pop().ok_or("E_AFFINE_STACK: `iterate` count")?;
                if matches!(count, TyVal::LinearBuf(_)) {
                    return Err("E_AFFINE_TYPE: `iterate` count cannot be LinearBuf".into());
                }
                let before_roots = self.roots.clone();
                let before_linear_slots: Vec<(usize, usize)> = stack
                    .iter()
                    .enumerate()
                    .filter_map(|(pos, v)| match v {
                        TyVal::LinearBuf(id) => Some((pos, *id)),
                        TyVal::Data | TyVal::Quote(_) => None,
                    })
                    .collect();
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
                let after_linear_slots: Vec<(usize, usize)> = body_stack
                    .iter()
                    .enumerate()
                    .filter_map(|(pos, v)| match v {
                        TyVal::LinearBuf(id) => Some((pos, *id)),
                        TyVal::Data | TyVal::Quote(_) => None,
                    })
                    .collect();
                if before_linear_slots != after_linear_slots {
                    return Err(format!(
                        "E_AFFINE_MOVE_IN_LOOP: `iterate` loop body must preserve stack LinearBuf handles (before={before_linear_slots:?}, after={after_linear_slots:?})"
                    ));
                }
                if body_stack != *stack {
                    return Err(format!(
                        "E_AFFINE_LOOP_STACK_MISMATCH: `iterate` loop body must preserve exact stack shape and types (before={stack:?}, after={body_stack:?})"
                    ));
                }
                return Ok(());
            }
            "iter.idx" => {
                stack.push(TyVal::Data);
                return Ok(());
            }
            "i64.neg" | "f64.neg" | "f64.abs" | "i64.to_f64" | "f64.to_i64" => {
                let v = stack.pop().ok_or("E_AFFINE_STACK: unary op")?;
                if matches!(v, TyVal::LinearBuf(_)) {
                    return Err(format!(
                        "E_AFFINE_TYPE: unary op `{word}` cannot operate on LinearBuf"
                    ));
                }
                stack.push(TyVal::Data);
                return Ok(());
            }
            "i64.add" | "+" | "i64.sub" | "-" | "i64.mul" | "*" | "i64.and" | "i64.or"
            | "i64.xor" | "i64.shl" | "i64.shr" | "i64.eq" | "i64.lt" | "i64.gt" | "i64.ult"
            | "f64.add" | "f64.sub" | "f64.mul" | "f64.div" | "f64.lt" | "f64.gt" => {
                let rhs = stack.pop().ok_or("E_AFFINE_STACK: binop rhs")?;
                let lhs = stack.pop().ok_or("E_AFFINE_STACK: binop lhs")?;
                if matches!(rhs, TyVal::LinearBuf(_)) || matches!(lhs, TyVal::LinearBuf(_)) {
                    return Err(format!(
                        "E_AFFINE_TYPE: binary op `{word}` cannot operate on LinearBuf"
                    ));
                }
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

    let src_b3 = blake3_domain("noble-native-src/v1", noble_source.as_bytes());
    let mut payload = Vec::with_capacity(128usize.saturating_add(fn_name.len()));
    push_len_prefixed_str("noble-affine-01", &mut payload);
    push_len_prefixed_str(fn_name, &mut payload);
    payload.extend_from_slice(&(num_buffers as u64).to_le_bytes());
    payload.extend_from_slice(&(checker.linear_ops_checked as u64).to_le_bytes());
    payload.extend_from_slice(&(checker.dup_copy_checks as u64).to_le_bytes());
    push_len_prefixed_str(&src_b3, &mut payload);

    Ok(AffineProofCertificate {
        schema: "noble-affine-cert/v1".to_string(),
        fn_name: fn_name.to_string(),
        num_buffers,
        proven_disjoint_buffers: true,
        linear_ops_checked: checker.linear_ops_checked,
        dup_copy_checks: checker.dup_copy_checks,
        certificate_blake3: blake3_domain("noble-affine-cert/v1", &payload),
    })
}

fn push_len_prefixed_str(s: &str, out: &mut Vec<u8>) {
    out.extend_from_slice(&(s.len() as u64).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

fn is_valid_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_llvm_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'$' | b'-')
}

fn extract_define_fn_name(line: &str) -> Option<&str> {
    let after_at = line.split_once('@')?.1;
    let name_part = after_at.split_once('(')?.0.trim();
    let trimmed = name_part.trim_matches('"');
    if trimmed.is_empty() {
        None
    } else {
        Some(trimmed)
    }
}

fn extract_ssa_names(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let start = i;
            i = i.saturating_add(1);
            while i < bytes.len() && is_llvm_ident_char(bytes[i]) {
                i = i.saturating_add(1);
            }
            if i > start.saturating_add(1) {
                out.push(&s[start..i]);
            }
        } else {
            i = i.saturating_add(1);
        }
    }
    out
}

fn seed_tainted_define_params(line: &str, tainted: &mut BTreeMap<String, BTreeSet<String>>) {
    let Some(open) = line.find('(') else {
        return;
    };
    let Some(close_rel) = line[open..].find(')') else {
        return;
    };
    let params = &line[open.saturating_add(1)..open.saturating_add(close_rel)];
    for param in params.split(',') {
        let p = param.trim();
        let is_tracked_ptr = p.contains("%buf_") || (p.contains("ptr") && p.contains("noalias"));
        if is_tracked_ptr {
            if let Some(name) = extract_ssa_names(p).last() {
                let mut roots = BTreeSet::new();
                roots.insert((*name).to_string());
                tainted.insert((*name).to_string(), roots);
            }
        }
    }
}

fn check_call_alias_args(
    line: &str,
    tainted: &BTreeMap<String, BTreeSet<String>>,
) -> Option<String> {
    let call_pos = line
        .find("call ")
        .or_else(|| line.find("invoke "))?;
    let after_call = &line[call_pos..];
    let open = after_call.find('(')?;
    let close_rel = after_call[open..].rfind(')')?;
    let args_str = &after_call[open.saturating_add(1)..open.saturating_add(close_rel)];
    let mut seen_roots: BTreeSet<String> = BTreeSet::new();
    for arg in args_str.split(',') {
        let mut arg_roots: BTreeSet<String> = BTreeSet::new();
        for name in extract_ssa_names(arg) {
            if let Some(roots) = tainted.get(name) {
                for r in roots {
                    arg_roots.insert(r.clone());
                }
            }
        }
        for r in arg_roots {
            if !seen_roots.insert(r.clone()) {
                return Some(r);
            }
        }
    }
    None
}

/// Defense-in-depth lowered LLVM-IR provenance backstop audit (`borrIR`-style backstop):
/// Refuses pointer laundering (`inttoptr`), provenance stripping (`ptrtoint`), pointer escapes
/// (`store ptr <tainted>` / `ret ptr <tainted>` including GEP/bitcast/phi/select aliases),
/// aliased buffer call arguments, and any `noalias` parameter lacking a valid, matching upstream
/// `AffineProofCertificate`.
pub fn audit_lowered_llvm_provenance(
    llvm_ir: &str,
    upstream_cert: Option<&AffineProofCertificate>,
) -> Result<LlvmProvenanceAudit, String> {
    if let Some(c) = upstream_cert {
        if c.schema != "noble-affine-cert/v1" {
            return Err(format!(
                "E_LLVM_INVALID_CERT: unexpected upstream AffineProofCertificate schema `{}`",
                c.schema
            ));
        }
        if !is_valid_blake3_hex(&c.certificate_blake3) {
            return Err(format!(
                "E_LLVM_INVALID_CERT: upstream AffineProofCertificate certificate_blake3 `{}` is not valid 64-hex BLAKE3",
                c.certificate_blake3
            ));
        }
        if c.fn_name.trim().is_empty() {
            return Err(
                "E_LLVM_INVALID_CERT: upstream AffineProofCertificate fn_name must be non-empty"
                    .to_string(),
            );
        }
    }

    let mut noalias_params_checked = 0usize;
    let mut defined_fns: BTreeSet<String> = BTreeSet::new();
    let mut tainted: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for (line_no, raw) in llvm_ir.lines().enumerate() {
        let stripped = raw.split(';').next().unwrap_or(raw);
        let line = stripped.trim();
        if line.is_empty() {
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

        if line.starts_with("define ") {
            tainted.clear();
            if let Some(fn_name) = extract_define_fn_name(line) {
                defined_fns.insert(fn_name.to_string());
            }
            seed_tainted_define_params(line, &mut tainted);
            if line.contains("noalias") {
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
            continue;
        }

        // Propagate buffer-pointer provenance through GEP / bitcast / addrspacecast / phi / select.
        if let Some((lhs_raw, rhs_raw)) = line.split_once('=') {
            let lhs = lhs_raw.trim();
            if lhs.starts_with('%')
                && (rhs_raw.contains("getelementptr")
                    || rhs_raw.contains("bitcast")
                    || rhs_raw.contains("addrspacecast")
                    || rhs_raw.contains("phi ")
                    || rhs_raw.contains("select "))
            {
                let mut combined: BTreeSet<String> = BTreeSet::new();
                for src_name in extract_ssa_names(rhs_raw) {
                    if let Some(roots) = tainted.get(src_name) {
                        for r in roots {
                            combined.insert(r.clone());
                        }
                    }
                }
                if !combined.is_empty() {
                    tainted.insert(lhs.to_string(), combined);
                }
            }
        }

        // Reject escaping any tracked buffer pointer (or alias) via `store [volatile|atomic] ptr <val>, ...`.
        if let Some(after_store_ptr) = line
            .strip_prefix("store ptr ")
            .or_else(|| line.strip_prefix("store volatile ptr "))
            .or_else(|| line.strip_prefix("store atomic ptr "))
        {
            let stored_val = after_store_ptr
                .split(',')
                .next()
                .unwrap_or("")
                .trim();
            if stored_val.starts_with("%buf_") || tainted.contains_key(stored_val) {
                return Err(format!(
                    "E_LLVM_PTR_ESCAPE (line {}): escaping linear buffer pointer `{stored_val}` to memory forbidden",
                    line_no.saturating_add(1)
                ));
            }
        }

        // Reject returning a tracked buffer pointer (or alias) via `ret ptr <val>`.
        if let Some(after_ret) = line.strip_prefix("ret ptr ") {
            let ret_val = after_ret.split_whitespace().next().unwrap_or("").trim();
            if ret_val.starts_with("%buf_") || tainted.contains_key(ret_val) {
                return Err(format!(
                    "E_LLVM_PTR_ESCAPE (line {}): returning linear buffer pointer `{ret_val}` forbidden",
                    line_no.saturating_add(1)
                ));
            }
        }

        // Reject passing overlapping buffer roots (direct or aliased) to the same `call`/`invoke`.
        if let Some(dup_root) = check_call_alias_args(line, &tainted) {
            return Err(format!(
                "E_LLVM_CALL_ALIAS_VIOLATION (line {}): aliased buffer root `{dup_root}` passed multiple times in call",
                line_no.saturating_add(1)
            ));
        }
    }

    if noalias_params_checked > 0 {
        if let Some(c) = upstream_cert {
            if !defined_fns.contains(&c.fn_name) {
                return Err(format!(
                    "E_LLVM_CERT_FN_MISMATCH: upstream AffineProofCertificate fn_name `{}` does not match any defined function in LLVM IR ({defined_fns:?})",
                    c.fn_name
                ));
            }
        }
    }

    let up_b3 = upstream_cert
        .map(|c| c.certificate_blake3.clone())
        .unwrap_or_else(|| "none".to_string());
    let ir_b3 = blake3_domain("noble-llvm-ir/v1", llvm_ir.as_bytes());
    let mut payload = Vec::with_capacity(160);
    push_len_prefixed_str("llvm-audit", &mut payload);
    payload.extend_from_slice(&(noalias_params_checked as u64).to_le_bytes());
    push_len_prefixed_str(&up_b3, &mut payload);
    push_len_prefixed_str(&ir_b3, &mut payload);
    Ok(LlvmProvenanceAudit {
        schema: "noble-llvm-provenance-audit/v1".to_string(),
        passed: true,
        noalias_params_checked,
        upstream_cert_blake3: up_b3,
        audit_blake3: blake3_domain("noble-llvm-audit/v1", &payload),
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

    #[test]
    fn negative_p1_26b_affine_and_llvm_bypass_controls() {
        // 1. `if` branch LinearBuf mismatch MUST fail
        assert!(
            check_noble_buffer_linearity("if_mismatch", 1, 0, "0 [ buf0.handle ] [ 0 ] if")
                .unwrap_err()
                .contains("E_AFFINE_BRANCH_MISMATCH")
        );

        // 2. `case` arm LinearBuf mismatch MUST fail
        assert!(
            check_noble_buffer_linearity(
                "case_mismatch",
                1,
                0,
                "0 inl [ drop buf0.handle ] [ drop 0 ] case"
            )
            .unwrap_err()
            .contains("E_AFFINE_BRANCH_MISMATCH")
        );

        // 3. LinearBuf operands in inl/inr/unpair/arithmetic ops MUST fail
        for (name, src) in [
            ("inl_linear", "buf0.handle inl"),
            ("inr_linear", "buf0.handle inr"),
            ("unpair_linear", "buf0.handle unpair"),
            ("neg_linear", "buf0.handle i64.neg"),
            ("add_linear", "buf0.handle 1 i64.add"),
        ] {
            let err = check_noble_buffer_linearity(name, 1, 0, src)
                .expect_err(&format!("{name} MUST fail"));
            assert!(err.contains("E_AFFINE_TYPE"), "{name}: unexpected err {err}");
        }

        // 4. Consuming a stack-resident LinearBuf inside `iterate` MUST fail
        let bad_stack_free = "buf0.handle 4 [ buf.free ] iterate";
        assert!(
            check_noble_buffer_linearity("bad_stack_free", 1, 0, bad_stack_free)
                .unwrap_err()
                .contains("E_AFFINE_MOVE_IN_LOOP")
        );

        // 5. Excessive nesting > MAX_AFFINE_DEPTH MUST fail
        let deep = format!(
            "{}0{}",
            "[ ".repeat(MAX_AFFINE_DEPTH + 2),
            " ]".repeat(MAX_AFFINE_DEPTH + 2)
        );
        assert!(
            check_noble_buffer_linearity("deep", 0, 0, &deep)
                .unwrap_err()
                .contains("E_AFFINE_DEPTH")
        );

        // 6. Length-prefixed certificate_blake3 prevents `|` delimiter spoofing
        let c1 = check_noble_buffer_linearity("a|bufs=1", 2, 0, "0").unwrap();
        let c2 = check_noble_buffer_linearity("a", 2, 0, "0").unwrap();
        assert_ne!(c1.certificate_blake3, c2.certificate_blake3);

        // 7. LLVM provenance backstop catches forged cert digest, fn_name mismatch, GEP alias escape, and aliased call
        let ok_cert = check_noble_buffer_linearity("target_fn", 2, 0, "0").unwrap();
        let mut forged_cert = ok_cert.clone();
        forged_cert.certificate_blake3 = "not-a-blake3-hash".to_string();
        let clean_ir = "define i64 @target_fn(ptr noalias %buf_0, ptr noalias %buf_1) {\n  store i64 7, ptr %buf_0\n  ret i64 0\n}\n";
        assert!(audit_lowered_llvm_provenance(clean_ir, Some(&ok_cert)).is_ok());
        assert!(audit_lowered_llvm_provenance(clean_ir, Some(&forged_cert))
            .unwrap_err()
            .contains("E_LLVM_INVALID_CERT"));

        let wrong_fn_ir = "define i64 @other_fn(ptr noalias %buf_0) {\n  ret i64 0\n}\n";
        assert!(audit_lowered_llvm_provenance(wrong_fn_ir, Some(&ok_cert))
            .unwrap_err()
            .contains("E_LLVM_CERT_FN_MISMATCH"));

        let gep_escape_ir = "define i64 @target_fn(ptr noalias %buf_0, ptr %slot) {\n  %p = getelementptr i8, ptr %buf_0, i64 8\n  store ptr %p, ptr %slot\n  ret i64 0\n}\n";
        assert!(audit_lowered_llvm_provenance(gep_escape_ir, Some(&ok_cert))
            .unwrap_err()
            .contains("E_LLVM_PTR_ESCAPE"));

        let aliased_call_ir = "define i64 @target_fn(ptr noalias %buf_0) {\n  %p = getelementptr i8, ptr %buf_0, i64 8\n  %r = call i64 @helper(ptr %buf_0, ptr %p)\n  ret i64 %r\n}\n";
        assert!(audit_lowered_llvm_provenance(aliased_call_ir, Some(&ok_cert))
            .unwrap_err()
            .contains("E_LLVM_CALL_ALIAS_VIOLATION"));
    }

    #[test]
    fn negative_r2_p0_4_iterate_stack_invariance_blocks_dup_and_drop_bypass() {
        // 1. Zero-iteration push bypass: body pushes Data so post-loop stack masks LinearBuf under `dup`
        let dup_bypass = "buf0.handle 0 [ 42 ] iterate dup";
        let err_dup = check_noble_buffer_linearity("dup_bypass", 1, 0, dup_bypass)
            .expect_err("iterate body pushing onto stack MUST be rejected");
        assert!(
            err_dup.contains("E_AFFINE_LOOP_STACK_MISMATCH"),
            "expected E_AFFINE_LOOP_STACK_MISMATCH, got: {err_dup}"
        );

        // 2. Multi-iteration drop bypass: iteration 1 drops Data, iteration 2 drops LinearBuf
        let drop_bypass = "buf0.handle 0 2 [ drop ] iterate";
        let err_drop = check_noble_buffer_linearity("drop_bypass", 1, 0, drop_bypass)
            .expect_err("iterate body shrinking stack MUST be rejected");
        assert!(
            err_drop.contains("E_AFFINE_LOOP_STACK_MISMATCH"),
            "expected E_AFFINE_LOOP_STACK_MISMATCH, got: {err_drop}"
        );
    }
}
