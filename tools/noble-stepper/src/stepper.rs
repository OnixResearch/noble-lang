use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// Bottom-first Noble stack value type tracked incrementally during autoregressive decoding.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum StackTy {
    I64,
    Bool,
    Pair {
        left: Box<StackTy>,
        right: Box<StackTy>,
    },
    List {
        elem: Box<StackTy>,
    },
    Quotation,
    /// Move-only linear host capability handle (e.g. `CudaHandle`, `ArenaHandle`).
    /// Not `Data`: forbids `dup`, silent `drop`, and unconsumed escape.
    LinearResource {
        resource: String,
    },
}

impl StackTy {
    pub fn is_data(&self) -> bool {
        match self {
            StackTy::I64 | StackTy::Bool | StackTy::Quotation => true,
            StackTy::Pair { left, right } => left.is_data() && right.is_data(),
            StackTy::List { elem } => elem.is_data(),
            StackTy::LinearResource { .. } => false,
        }
    }
}

/// User-defined or namespace-imported word arrow (`stack_in -> stack_out`, bottom-first).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct CustomWord {
    pub name: String,
    pub stack_in: Vec<StackTy>,
    pub stack_out: Vec<StackTy>,
    /// Optional host effect name; disallowed when `allow_effects == false`.
    #[serde(default)]
    pub effect: Option<String>,
}

/// Single-agent incremental stack-effect prefix stepper (`STP-MASK-01`).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct PrefixStepper {
    /// Current live stack types, bottom-first (top of stack is `stack.last()`).
    pub stack: Vec<StackTy>,
    /// Required exact output stack for `<EOS>` to become legal.
    pub target_out: Vec<StackTy>,
    pub max_depth: usize,
    pub max_steps: usize,
    pub steps_taken: usize,
    pub allow_effects: bool,
    pub finished: bool,
    pub custom_words: BTreeMap<String, CustomWord>,
}

impl PrefixStepper {
    pub fn new(
        initial_in: Vec<StackTy>,
        target_out: Vec<StackTy>,
        max_depth: usize,
        max_steps: usize,
        allow_effects: bool,
    ) -> Self {
        Self {
            stack: initial_in,
            target_out,
            max_depth,
            max_steps,
            steps_taken: 0,
            allow_effects,
            finished: false,
            custom_words: BTreeMap::new(),
        }
    }

    pub fn register_word(&mut self, word: CustomWord) {
        self.custom_words.insert(word.name.clone(), word);
    }

    /// Checks whether `token` is a statically legal next Noble token from the current stack state.
    pub fn can_accept(&self, token: &str) -> bool {
        if self.finished {
            return false;
        }
        if token == "<EOS>" {
            return self.stack == self.target_out;
        }
        if self.max_steps == 0
            || noble_verified_cores::tools_dev_core::check_stepper_eval_and_rwkv_gate(
                1,
                1,
                self.steps_taken as u64,
                (self.max_steps - 1) as u64,
            )
            .is_err()
        {
            return false;
        }
        let len = self.stack.len();
        match token {
            "true" | "false" => len < self.max_depth,
            "dup" => len >= 1 && len < self.max_depth && self.stack[len - 1].is_data(),
            "drop" => len >= 1 && self.stack[len - 1].is_data(),
            "swap" => len >= 2,
            "over" => len >= 2 && len < self.max_depth && self.stack[len - 2].is_data(),
            "rot" => len >= 3,
            "nip" => len >= 2 && self.stack[len - 2].is_data(),
            "+" | "-" | "*" => {
                len >= 2
                    && self.stack[len - 1] == StackTy::I64
                    && self.stack[len - 2] == StackTy::I64
            }
            "=" | "<" | "<=" | ">" | ">=" => {
                len >= 2
                    && self.stack[len - 1] == StackTy::I64
                    && self.stack[len - 2] == StackTy::I64
            }
            "and" | "or" => {
                len >= 2
                    && self.stack[len - 1] == StackTy::Bool
                    && self.stack[len - 2] == StackTy::Bool
            }
            "not" => len >= 1 && self.stack[len - 1] == StackTy::Bool,
            "pair" => len >= 2,
            "unpair" => {
                len >= 1
                    && len < self.max_depth
                    && matches!(self.stack[len - 1], StackTy::Pair { .. })
            }
            _ => {
                if token.parse::<i64>().is_ok() {
                    return len < self.max_depth;
                }
                if let Some(cw) = self.custom_words.get(token) {
                    if cw.effect.is_some() && !self.allow_effects {
                        return false;
                    }
                    let req = cw.stack_in.len();
                    if len < req {
                        return false;
                    }
                    let next_len = len - req + cw.stack_out.len();
                    if next_len > self.max_depth {
                        return false;
                    }
                    return self.stack[len - req..] == cw.stack_in[..];
                }
                false
            }
        }
    }

    /// Computes a boolean token mask over `vocab`.
    pub fn mask_vocab(&self, vocab: &[String]) -> Vec<bool> {
        vocab.iter().map(|t| self.can_accept(t)).collect()
    }

    /// Computes a packed 64-bit bitmask over `vocab` for zero-copy logit masking.
    pub fn mask_vocab_bits(&self, vocab: &[String]) -> Vec<u64> {
        let words = vocab.len().div_ceil(64);
        let mut bits = vec![0u64; words];
        for (idx, tok) in vocab.iter().enumerate() {
            if self.can_accept(tok) {
                bits[idx / 64] |= 1u64 << (idx % 64);
            }
        }
        bits
    }

    /// Advances the incremental stack state by one token, refusing any ill-typed or linear-violating step.
    pub fn step(&mut self, token: &str) -> Result<(), String> {
        if !self.can_accept(token) {
            return Err(format!(
                "stack-effect refusal for token `{token}` at depth {} (top={:?})",
                self.stack.len(),
                self.stack.last()
            ));
        }
        if token == "<EOS>" {
            self.finished = true;
            return Ok(());
        }
        self.steps_taken += 1;
        match token {
            "true" | "false" => self.stack.push(StackTy::Bool),
            "dup" => {
                let top = self.stack.last().cloned().ok_or("underflow")?;
                self.stack.push(top);
            }
            "drop" => {
                self.stack.pop();
            }
            "swap" => {
                let n = self.stack.len();
                self.stack.swap(n - 1, n - 2);
            }
            "over" => {
                let n = self.stack.len();
                let second = self.stack[n - 2].clone();
                self.stack.push(second);
            }
            "rot" => {
                // a b c -> b c a
                let c = self.stack.pop().ok_or("underflow")?;
                let b = self.stack.pop().ok_or("underflow")?;
                let a = self.stack.pop().ok_or("underflow")?;
                self.stack.push(b);
                self.stack.push(c);
                self.stack.push(a);
            }
            "nip" => {
                let top = self.stack.pop().ok_or("underflow")?;
                self.stack.pop();
                self.stack.push(top);
            }
            "+" | "-" | "*" => {
                self.stack.pop();
                self.stack.pop();
                self.stack.push(StackTy::I64);
            }
            "=" | "<" | "<=" | ">" | ">=" => {
                self.stack.pop();
                self.stack.pop();
                self.stack.push(StackTy::Bool);
            }
            "and" | "or" => {
                self.stack.pop();
                self.stack.pop();
                self.stack.push(StackTy::Bool);
            }
            "not" => {}
            "pair" => {
                let right = self.stack.pop().ok_or("underflow")?;
                let left = self.stack.pop().ok_or("underflow")?;
                self.stack.push(StackTy::Pair {
                    left: Box::new(left),
                    right: Box::new(right),
                });
            }
            "unpair" => {
                if let Some(StackTy::Pair { left, right }) = self.stack.pop() {
                    self.stack.push(*left);
                    self.stack.push(*right);
                }
            }
            _ => {
                if token.parse::<i64>().is_ok() {
                    self.stack.push(StackTy::I64);
                } else if let Some(cw) = self.custom_words.get(token).cloned() {
                    let keep = self.stack.len() - cw.stack_in.len();
                    self.stack.truncate(keep);
                    self.stack.extend(cw.stack_out);
                } else {
                    return Err(format!("unknown token `{token}`"));
                }
            }
        }
        Ok(())
    }
}

/// Batched prefix-masking stepper supporting `B = 2,048` simultaneous RWKV-7 agents.
pub struct BatchStepper {
    pub agents: Vec<PrefixStepper>,
}

impl BatchStepper {
    pub fn uniform(
        batch_size: usize,
        initial_in: Vec<StackTy>,
        target_out: Vec<StackTy>,
        max_depth: usize,
        max_steps: usize,
        allow_effects: bool,
    ) -> Self {
        let proto = PrefixStepper::new(initial_in, target_out, max_depth, max_steps, allow_effects);
        Self {
            agents: vec![proto; batch_size],
        }
    }

    pub fn from_agents(agents: Vec<PrefixStepper>) -> Self {
        Self { agents }
    }

    pub fn mask_batch(&self, vocab: &[String]) -> Vec<Vec<bool>> {
        self.agents.iter().map(|a| a.mask_vocab(vocab)).collect()
    }

    pub fn mask_batch_bits(&self, vocab: &[String]) -> Vec<Vec<u64>> {
        self.agents
            .iter()
            .map(|a| a.mask_vocab_bits(vocab))
            .collect()
    }

    pub fn step_batch(&mut self, tokens: &[String]) -> Result<Vec<Result<(), String>>, String> {
        if tokens.len() != self.agents.len() {
            return Err(format!(
                "batch length mismatch: {} tokens for {} agents",
                tokens.len(),
                self.agents.len()
            ));
        }
        Ok(self
            .agents
            .iter_mut()
            .zip(tokens.iter())
            .map(|(agent, tok)| agent.step(tok))
            .collect())
    }
}

/// Typed SSA value kind tracked during constrained `noble-ssa/0` decoding (`SSA-MASK-01`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum SsaSlotTy {
    I64,
    F64,
    Bool,
    Sum,
    Buffer,
}

impl SsaSlotTy {
    pub const fn is_copy(self) -> bool {
        !matches!(self, Self::Buffer)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct SsaBinding {
    pub ty: SsaSlotTy,
    pub consumed: bool,
    #[serde(default)]
    pub loop_local: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub enum SsaDecodePhase {
    ExpectStmtStart,
    ExpectEq {
        lhs: String,
    },
    ExpectOp {
        lhs: String,
    },
    ExpectArg {
        lhs: String,
        op: String,
        expected: Vec<SsaSlotTy>,
        chosen: Vec<String>,
        result_ty: SsaSlotTy,
        #[serde(default = "default_true")]
        consumes_buffers: bool,
    },
    ExpectStmtOpArg {
        op: String,
        expected: Vec<SsaSlotTy>,
        chosen: Vec<String>,
    },
    ExpectRetArg,
    Done,
}

const fn default_true() -> bool {
    true
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SsaOpSig {
    args: Vec<SsaSlotTy>,
    ret: SsaSlotTy,
    consumes_buffers: bool,
}

fn ssa_op_signature(op: &str) -> Option<SsaOpSig> {
    use SsaSlotTy::{Bool, Buffer, Sum, F64, I64};
    let (args, ret, consumes_buffers) = match op {
        "const.i64" => (vec![I64], I64, true),
        "const.f64" => (vec![F64], F64, true),
        "neg.i64" | "i64.neg" => (vec![I64], I64, true),
        "neg.f64" | "f64.abs" => (vec![F64], F64, true),
        "add.i64" | "sub.i64" | "mul.i64" | "sdiv.i64" | "and.i64" | "or.i64" | "xor.i64"
        | "i64.add" | "i64.sub" | "i64.mul" | "i64.and" | "i64.or" | "i64.xor" | "i64.shl"
        | "i64.shr" | "i64.eq" | "i64.lt" | "i64.gt" | "i64.ult" => (vec![I64, I64], I64, true),
        "eq.i64" | "lt.i64" | "le.i64" | "gt.i64" | "ge.i64" => (vec![I64, I64], Bool, true),
        "add.f64" | "sub.f64" | "mul.f64" | "div.f64" | "f64.add" | "f64.sub" | "f64.mul"
        | "f64.div" => (vec![F64, F64], F64, true),
        "i64.to_f64" => (vec![I64], F64, true),
        "f64.to_i64" => (vec![F64], I64, true),
        "inl" | "inr" => (vec![I64], Sum, true),
        "sum.tag" => (vec![Sum], I64, true),
        "buf.alloc" => (vec![], Buffer, true),
        "buf.load" => (vec![Buffer, I64], I64, false),
        "buf.map" | "buf.store" => (vec![Buffer, I64], Buffer, true),
        "buf.pair" => (vec![Buffer, Buffer], Buffer, true),
        "buf.free" => (vec![Buffer], I64, true),
        _ => return None,
    };
    Some(SsaOpSig {
        args,
        ret,
        consumes_buffers,
    })
}

fn is_valid_ssa_ident(tok: &str) -> bool {
    let Some(rest) = tok.strip_prefix('%') else {
        return false;
    };
    !rest.is_empty() && rest.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_scalar_literal_for(tok: &str, ty: SsaSlotTy) -> bool {
    match ty {
        SsaSlotTy::I64 => tok.parse::<i64>().is_ok(),
        SsaSlotTy::F64 => {
            (tok.contains('.') || tok.contains('e') || tok.contains('E'))
                && tok.parse::<f64>().is_ok()
        }
        SsaSlotTy::Bool => tok == "true" || tok == "false",
        SsaSlotTy::Sum | SsaSlotTy::Buffer => false,
    }
}

/// Scope-, type-, and linearity-aware constrained decoder for `noble-ssa/0` (`SSA-MASK-01`).
///
/// Makes four bug classes unrepresentable at decode time:
/// 1. `E_SSA_REDEF` — re-defining an already-bound `%name` is masked out.
/// 2. `E_UNDEF_VAR` — referencing out-of-scope `%var`s is masked out.
/// 3. `E_TYPE_MISMATCH` — wrong-type operands or return values are masked out.
/// 4. `E_LINEAR_VIOLATION` — reusing a moved `Buffer`, self-aliasing `buf.pair %b, %b`,
///    or returning while leaking unconsumed linear `Buffer`s are all masked out.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SsaPrefixStepper {
    pub bindings: BTreeMap<String, SsaBinding>,
    pub return_ty: SsaSlotTy,
    pub phase: SsaDecodePhase,
    pub max_steps: usize,
    pub steps_taken: usize,
    pub finished: bool,
    #[serde(default)]
    pub in_iterate: bool,
    /// Opt-in budget-aware termination forcing (`GPU-HW-43A`): when `true` and
    /// `can_return_now()` holds at `ExpectStmtStart` with `< 6` steps remaining
    /// (not enough to emit a 4- or 5-step statement plus a 2-step `ret <val>`),
    /// masks out all new statements so only `"ret"` is legal, and allows the
    /// closing `ret <val>` + `<EOS>` to complete cleanly.
    #[serde(default)]
    pub force_ret_before_budget: bool,
}

impl SsaPrefixStepper {
    pub fn new(params: Vec<(String, SsaSlotTy)>, return_ty: SsaSlotTy, max_steps: usize) -> Self {
        let mut bindings = BTreeMap::new();
        for (name, ty) in params {
            bindings.insert(
                name,
                SsaBinding {
                    ty,
                    consumed: false,
                    loop_local: false,
                },
            );
        }
        Self {
            bindings,
            return_ty,
            phase: SsaDecodePhase::ExpectStmtStart,
            max_steps,
            steps_taken: 0,
            finished: false,
            in_iterate: false,
            force_ret_before_budget: false,
        }
    }

    pub fn with_force_ret_before_budget(mut self, enabled: bool) -> Self {
        self.force_ret_before_budget = enabled;
        self
    }

    /// Creates an `SSA-MASK-01` stepper positioned inside an `iterate %n (<idx_var>) { ... }` loop
    /// body: `<idx_var>` and all bindings created inside the loop are marked `loop_local`, so they
    /// cannot escape into the post-loop `ret` statement, while linear `Buffer` parameters must
    /// still be linearly consumed (`buf.store`) before exiting the loop and returning.
    pub fn new_in_iterate(
        outer_params: Vec<(String, SsaSlotTy)>,
        idx_var: String,
        return_ty: SsaSlotTy,
        max_steps: usize,
    ) -> Self {
        let mut s = Self::new(outer_params, return_ty, max_steps);
        s.in_iterate = true;
        s.bindings.insert(
            idx_var,
            SsaBinding {
                ty: SsaSlotTy::I64,
                consumed: false,
                loop_local: true,
            },
        );
        s
    }

    fn live_count(&self, ty: SsaSlotTy) -> usize {
        self.bindings
            .values()
            .filter(|b| !b.consumed && b.ty == ty)
            .count()
    }

    fn live_returnable_count(&self, ty: SsaSlotTy) -> usize {
        self.bindings
            .values()
            .filter(|b| !b.consumed && b.ty == ty && (!self.in_iterate || !b.loop_local))
            .count()
    }

    fn can_satisfy_op(&self, sig: &SsaOpSig) -> bool {
        let needed_bufs = sig.args.iter().filter(|&&t| t == SsaSlotTy::Buffer).count();
        if self.live_count(SsaSlotTy::Buffer) < needed_bufs {
            return false;
        }
        if sig.args.contains(&SsaSlotTy::Sum) && self.live_count(SsaSlotTy::Sum) == 0 {
            return false;
        }
        true
    }

    fn can_return_now(&self) -> bool {
        let live_bufs = self.live_count(SsaSlotTy::Buffer);
        if self.return_ty == SsaSlotTy::Buffer {
            live_bufs == 1
        } else {
            live_bufs == 0 && self.live_returnable_count(self.return_ty) >= 1
        }
    }

    pub fn can_accept(&self, token: &str) -> bool {
        if self.finished {
            return false;
        }
        if token == "<EOS>" {
            return matches!(self.phase, SsaDecodePhase::Done);
        }
        if self.steps_taken >= self.max_steps {
            if !self.force_ret_before_budget {
                return false;
            }
            // When budget-aware termination forcing is enabled, permit completing the closing
            // `ret <val>` sequence so a 5-step binary statement started at 6 steps remaining
            // can still terminate cleanly with `ret <val>` + `<EOS>`.
            let closing_ret_allowed = match &self.phase {
                SsaDecodePhase::ExpectStmtStart => token == "ret" && self.can_return_now(),
                SsaDecodePhase::ExpectRetArg => true,
                _ => false,
            };
            if !closing_ret_allowed {
                return false;
            }
        }
        match &self.phase {
            SsaDecodePhase::ExpectStmtStart => {
                if token == "ret" {
                    return self.can_return_now();
                }
                if self.force_ret_before_budget && self.can_return_now() {
                    let remaining_steps = self.max_steps.saturating_sub(self.steps_taken);
                    if remaining_steps < 6 {
                        return false;
                    }
                }
                if token == "buf.store" {
                    return self.live_count(SsaSlotTy::Buffer) >= 1;
                }
                is_valid_ssa_ident(token) && !self.bindings.contains_key(token)
            }
            SsaDecodePhase::ExpectEq { .. } => token == "=",
            SsaDecodePhase::ExpectOp { .. } => {
                ssa_op_signature(token).is_some_and(|sig| self.can_satisfy_op(&sig))
            }
            SsaDecodePhase::ExpectArg {
                expected, chosen, ..
            }
            | SsaDecodePhase::ExpectStmtOpArg {
                expected, chosen, ..
            } => {
                let idx = chosen.len();
                let Some(&req_ty) = expected.get(idx) else {
                    return false;
                };
                if let Some(binding) = self.bindings.get(token) {
                    if binding.consumed || binding.ty != req_ty {
                        return false;
                    }
                    if !req_ty.is_copy() && chosen.iter().any(|c| c == token) {
                        return false;
                    }
                    true
                } else {
                    is_scalar_literal_for(token, req_ty)
                }
            }
            SsaDecodePhase::ExpectRetArg => {
                if let Some(binding) = self.bindings.get(token) {
                    !binding.consumed
                        && binding.ty == self.return_ty
                        && (!self.in_iterate || !binding.loop_local)
                } else {
                    false
                }
            }
            SsaDecodePhase::Done => false,
        }
    }

    pub fn mask_vocab(&self, vocab: &[String]) -> Vec<bool> {
        vocab.iter().map(|t| self.can_accept(t)).collect()
    }

    pub fn mask_vocab_bits(&self, vocab: &[String]) -> Vec<u64> {
        let words = vocab.len().div_ceil(64);
        let mut bits = vec![0u64; words];
        for (idx, tok) in vocab.iter().enumerate() {
            if self.can_accept(tok) {
                bits[idx / 64] |= 1u64 << (idx % 64);
            }
        }
        bits
    }

    pub fn step(&mut self, token: &str) -> Result<(), String> {
        if !self.can_accept(token) {
            return Err(format!(
                "ssa-mask refusal for token `{token}` in phase {:?}",
                self.phase
            ));
        }
        if token == "<EOS>" {
            self.finished = true;
            return Ok(());
        }
        self.steps_taken += 1;
        let current = self.phase.clone();
        match current {
            SsaDecodePhase::ExpectStmtStart => {
                if token == "ret" {
                    self.phase = SsaDecodePhase::ExpectRetArg;
                } else if token == "buf.store" {
                    self.phase = SsaDecodePhase::ExpectStmtOpArg {
                        op: "buf.store".to_string(),
                        expected: vec![SsaSlotTy::Buffer, SsaSlotTy::I64, SsaSlotTy::I64],
                        chosen: Vec::new(),
                    };
                } else {
                    self.phase = SsaDecodePhase::ExpectEq {
                        lhs: token.to_string(),
                    };
                }
            }
            SsaDecodePhase::ExpectEq { lhs } => {
                self.phase = SsaDecodePhase::ExpectOp { lhs };
            }
            SsaDecodePhase::ExpectOp { lhs } => {
                let sig = ssa_op_signature(token).ok_or_else(|| format!("unknown op `{token}`"))?;
                if sig.args.is_empty() {
                    self.bindings.insert(
                        lhs,
                        SsaBinding {
                            ty: sig.ret,
                            consumed: false,
                            loop_local: self.in_iterate,
                        },
                    );
                    self.phase = SsaDecodePhase::ExpectStmtStart;
                } else {
                    self.phase = SsaDecodePhase::ExpectArg {
                        lhs,
                        op: token.to_string(),
                        expected: sig.args,
                        chosen: Vec::new(),
                        result_ty: sig.ret,
                        consumes_buffers: sig.consumes_buffers,
                    };
                }
            }
            SsaDecodePhase::ExpectArg {
                lhs,
                op,
                expected,
                mut chosen,
                result_ty,
                consumes_buffers,
            } => {
                chosen.push(token.to_string());
                if chosen.len() == expected.len() {
                    if consumes_buffers {
                        for (arg, ty) in chosen.iter().zip(expected.iter()) {
                            if !ty.is_copy() {
                                if let Some(binding) = self.bindings.get_mut(arg) {
                                    binding.consumed = true;
                                }
                            }
                        }
                    }
                    self.bindings.insert(
                        lhs,
                        SsaBinding {
                            ty: result_ty,
                            consumed: false,
                            loop_local: self.in_iterate,
                        },
                    );
                    self.phase = SsaDecodePhase::ExpectStmtStart;
                } else {
                    self.phase = SsaDecodePhase::ExpectArg {
                        lhs,
                        op,
                        expected,
                        chosen,
                        result_ty,
                        consumes_buffers,
                    };
                }
            }
            SsaDecodePhase::ExpectStmtOpArg {
                op,
                expected,
                mut chosen,
            } => {
                chosen.push(token.to_string());
                if chosen.len() == expected.len() {
                    for (arg, ty) in chosen.iter().zip(expected.iter()) {
                        if !ty.is_copy() {
                            if let Some(binding) = self.bindings.get_mut(arg) {
                                binding.consumed = true;
                            }
                        }
                    }
                    self.phase = SsaDecodePhase::ExpectStmtStart;
                } else {
                    self.phase = SsaDecodePhase::ExpectStmtOpArg {
                        op,
                        expected,
                        chosen,
                    };
                }
            }
            SsaDecodePhase::ExpectRetArg => {
                if !self.return_ty.is_copy() {
                    if let Some(binding) = self.bindings.get_mut(token) {
                        binding.consumed = true;
                    }
                }
                self.phase = SsaDecodePhase::Done;
            }
            SsaDecodePhase::Done => {
                return Err("already completed".into());
            }
        }
        Ok(())
    }
}

/// Batched scope- & type-aware `noble-ssa/0` constrained decoder.
pub struct SsaBatchStepper {
    pub agents: Vec<SsaPrefixStepper>,
}

impl SsaBatchStepper {
    pub fn from_agents(agents: Vec<SsaPrefixStepper>) -> Self {
        Self { agents }
    }

    pub fn mask_batch(&self, vocab: &[String]) -> Vec<Vec<bool>> {
        self.agents.iter().map(|a| a.mask_vocab(vocab)).collect()
    }

    pub fn mask_batch_bits(&self, vocab: &[String]) -> Vec<Vec<u64>> {
        self.agents
            .iter()
            .map(|a| a.mask_vocab_bits(vocab))
            .collect()
    }
}

