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
        if self.steps_taken >= self.max_steps {
            return false;
        }
        let len = self.stack.len();
        match token {
            "true" | "false" => len + 1 <= self.max_depth,
            "dup" => len >= 1 && len + 1 <= self.max_depth && self.stack[len - 1].is_data(),
            "drop" => len >= 1 && self.stack[len - 1].is_data(),
            "swap" => len >= 2,
            "over" => len >= 2 && len + 1 <= self.max_depth && self.stack[len - 2].is_data(),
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
                    && len + 1 <= self.max_depth
                    && matches!(self.stack[len - 1], StackTy::Pair { .. })
            }
            _ => {
                if token.parse::<i64>().is_ok() {
                    return len + 1 <= self.max_depth;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn masks_linear_resource_dup_drop_and_allows_valid_completion() {
        let mut s = PrefixStepper::new(
            vec![
                StackTy::LinearResource {
                    resource: "CudaHandle".into(),
                },
                StackTy::I64,
            ],
            vec![StackTy::I64],
            16,
            32,
            false,
        );
        s.register_word(CustomWord {
            name: "cuda.release".into(),
            stack_in: vec![StackTy::LinearResource {
                resource: "CudaHandle".into(),
            }],
            stack_out: vec![],
            effect: None,
        });
        assert!(s.can_accept("dup")); // top is I64
        assert!(!s.can_accept("<EOS>")); // CudaHandle still live
        s.step("swap").unwrap();
        // Now top is LinearResource("CudaHandle")
        assert!(!s.can_accept("dup"), "dup must be masked on linear handle");
        assert!(
            !s.can_accept("drop"),
            "drop must be masked on linear handle"
        );
        assert!(s.can_accept("cuda.release"));
        s.step("cuda.release").unwrap();
        assert!(s.can_accept("<EOS>"));
        s.step("<EOS>").unwrap();
        assert!(s.finished);
    }

    #[test]
    fn batch_2048_masking_and_stepping() {
        let vocab: Vec<String> = vec![
            "0", "1", "2", "dup", "drop", "swap", "+", "-", "*", "=", "<EOS>",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let mut batch = BatchStepper::uniform(
            2048,
            vec![StackTy::I64, StackTy::I64],
            vec![StackTy::I64],
            16,
            16,
            false,
        );
        let masks = batch.mask_batch_bits(&vocab);
        assert_eq!(masks.len(), 2048);
        // Step all 2048 agents with "+" then "<EOS>"
        let step1 = vec!["+".to_string(); 2048];
        let res1 = batch.step_batch(&step1).unwrap();
        assert!(res1.iter().all(Result::is_ok));
        let eos_masks = batch.mask_batch(&vocab);
        assert!(eos_masks.iter().all(|m| *m.last().unwrap()));
    }
}
