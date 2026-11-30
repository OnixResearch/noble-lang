use serde::{Deserialize, Serialize};

/// Exact wrapping 64-bit / boolean runtime value matching `NobleContracts/Model.lean`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum EvalVal {
    I64 {
        value: i64,
    },
    Bool {
        value: bool,
    },
    Pair {
        left: Box<EvalVal>,
        right: Box<EvalVal>,
    },
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CandidateEvalResult {
    pub program_idx: usize,
    pub ok: bool,
    pub error: Option<String>,
    pub outputs: Vec<Vec<EvalVal>>,
    pub checksum_u64: u64,
    pub total_steps: usize,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct BatchEvalSummary {
    pub programs_evaluated: usize,
    pub vectors_per_program: usize,
    pub passed_programs: usize,
    pub failed_programs: usize,
    pub leaked_arenas: usize,
    pub scratch_capacity_retained: usize,
    pub batch_checksum_blake3: String,
    pub results: Vec<CandidateEvalResult>,
}

/// Pooled stateless batch evaluator with zero persistent session arena leak (`STP-MASK-01`).
///
/// Reuses a single bounded scratch stack across `B` candidate programs and `V` test vectors,
/// clearing the scratch buffer before and after every evaluation so memory stays strictly O(depth).
pub struct StatelessEvalPool {
    scratch: Vec<EvalVal>,
    max_depth: usize,
    max_steps: usize,
}

impl StatelessEvalPool {
    pub fn new(max_depth: usize, max_steps: usize) -> Self {
        Self {
            scratch: Vec::with_capacity(max_depth),
            max_depth,
            max_steps,
        }
    }

    pub fn eval_one(
        &mut self,
        tokens: &[String],
        inputs: &[i64],
    ) -> Result<(Vec<EvalVal>, usize), String> {
        self.scratch.clear();
        if inputs.len() > self.max_depth {
            return Err("input stack exceeds max_depth".to_string());
        }
        for &v in inputs {
            self.scratch.push(EvalVal::I64 { value: v });
        }

        let mut steps = 0usize;
        for tok in tokens {
            if tok == "<EOS>" {
                break;
            }
            steps += 1;
            if steps > self.max_steps {
                self.scratch.clear();
                return Err(format!("step budget exceeded ({})", self.max_steps));
            }
            match tok.as_str() {
                "true" => self.push(EvalVal::Bool { value: true })?,
                "false" => self.push(EvalVal::Bool { value: false })?,
                "dup" => {
                    let top = self
                        .scratch
                        .last()
                        .cloned()
                        .ok_or("stack underflow on dup")?;
                    self.push(top)?;
                }
                "drop" => {
                    self.scratch.pop().ok_or("stack underflow on drop")?;
                }
                "swap" => {
                    let n = self.scratch.len();
                    if n < 2 {
                        return Err("stack underflow on swap".to_string());
                    }
                    self.scratch.swap(n - 1, n - 2);
                }
                "over" => {
                    let n = self.scratch.len();
                    if n < 2 {
                        return Err("stack underflow on over".to_string());
                    }
                    let second = self.scratch[n - 2].clone();
                    self.push(second)?;
                }
                "rot" => {
                    let c = self.scratch.pop().ok_or("stack underflow on rot")?;
                    let b = self.scratch.pop().ok_or("stack underflow on rot")?;
                    let a = self.scratch.pop().ok_or("stack underflow on rot")?;
                    self.scratch.push(b);
                    self.scratch.push(c);
                    self.scratch.push(a);
                }
                "nip" => {
                    let top = self.scratch.pop().ok_or("stack underflow on nip")?;
                    self.scratch.pop().ok_or("stack underflow on nip")?;
                    self.scratch.push(top);
                }
                "+" | "-" | "*" => {
                    let b = self.pop_i64(tok)?;
                    let a = self.pop_i64(tok)?;
                    let out = match tok.as_str() {
                        "+" => a.wrapping_add(b),
                        "-" => a.wrapping_sub(b),
                        "*" => a.wrapping_mul(b),
                        _ => unreachable!(),
                    };
                    self.push(EvalVal::I64 { value: out })?;
                }
                "=" | "<" | "<=" | ">" | ">=" => {
                    let b = self.pop_i64(tok)?;
                    let a = self.pop_i64(tok)?;
                    let out = match tok.as_str() {
                        "=" => a == b,
                        "<" => a < b,
                        "<=" => a <= b,
                        ">" => a > b,
                        ">=" => a >= b,
                        _ => unreachable!(),
                    };
                    self.push(EvalVal::Bool { value: out })?;
                }
                "and" | "or" => {
                    let b = self.pop_bool(tok)?;
                    let a = self.pop_bool(tok)?;
                    let out = if tok == "and" { a && b } else { a || b };
                    self.push(EvalVal::Bool { value: out })?;
                }
                "not" => {
                    let a = self.pop_bool("not")?;
                    self.push(EvalVal::Bool { value: !a })?;
                }
                "pair" => {
                    let right = self.scratch.pop().ok_or("stack underflow on pair")?;
                    let left = self.scratch.pop().ok_or("stack underflow on pair")?;
                    self.push(EvalVal::Pair {
                        left: Box::new(left),
                        right: Box::new(right),
                    })?;
                }
                "unpair" => {
                    let p = self.scratch.pop().ok_or("stack underflow on unpair")?;
                    match p {
                        EvalVal::Pair { left, right } => {
                            self.push(*left)?;
                            self.push(*right)?;
                        }
                        _ => return Err("type mismatch on unpair".to_string()),
                    }
                }
                other => {
                    if let Ok(lit) = other.parse::<i64>() {
                        self.push(EvalVal::I64 { value: lit })?;
                    } else {
                        self.scratch.clear();
                        return Err(format!("unknown token `{other}`"));
                    }
                }
            }
        }

        let out = self.scratch.clone();
        self.scratch.clear();
        Ok((out, steps))
    }

    pub fn eval_batch(
        &mut self,
        programs: &[Vec<String>],
        vectors: &[Vec<i64>],
    ) -> BatchEvalSummary {
        let mut results = Vec::with_capacity(programs.len());
        let mut passed = 0usize;
        let mut failed = 0usize;
        let mut batch_hasher = blake3::Hasher::new();
        batch_hasher.update(b"noble-stepper-eval-batch/v1\0");

        for (idx, prog) in programs.iter().enumerate() {
            let mut outputs = Vec::with_capacity(vectors.len());
            let mut checksum: u64 = 0xcbf29ce484222325;
            let mut total_steps = 0usize;
            let mut err_msg = None;

            for vec_in in vectors {
                match self.eval_one(prog, vec_in) {
                    Ok((out, steps)) => {
                        total_steps += steps;
                        for v in &out {
                            mix_val(&mut checksum, v);
                        }
                        outputs.push(out);
                    }
                    Err(e) => {
                        err_msg = Some(e);
                        break;
                    }
                }
            }

            let ok = err_msg.is_none();
            if ok {
                passed += 1;
            } else {
                failed += 1;
            }
            batch_hasher.update(&(idx as u64).to_be_bytes());
            batch_hasher.update(&[u8::from(ok)]);
            batch_hasher.update(&checksum.to_be_bytes());
            results.push(CandidateEvalResult {
                program_idx: idx,
                ok,
                error: err_msg,
                outputs,
                checksum_u64: checksum,
                total_steps,
            });
        }

        // Stateless pool invariant: scratch stack is completely empty after batch completion.
        let leaked_arenas = usize::from(!self.scratch.is_empty());
        BatchEvalSummary {
            programs_evaluated: programs.len(),
            vectors_per_program: vectors.len(),
            passed_programs: passed,
            failed_programs: failed,
            leaked_arenas,
            scratch_capacity_retained: self.scratch.capacity(),
            batch_checksum_blake3: batch_hasher.finalize().to_hex().to_string(),
            results,
        }
    }

    fn push(&mut self, val: EvalVal) -> Result<(), String> {
        if self.scratch.len() >= self.max_depth {
            self.scratch.clear();
            return Err(format!("stack depth exceeded ({})", self.max_depth));
        }
        self.scratch.push(val);
        Ok(())
    }

    fn pop_i64(&mut self, op: &str) -> Result<i64, String> {
        match self.scratch.pop() {
            Some(EvalVal::I64 { value }) => Ok(value),
            Some(_) => {
                self.scratch.clear();
                Err(format!("type mismatch on `{op}`: expected I64"))
            }
            None => {
                self.scratch.clear();
                Err(format!("stack underflow on `{op}`"))
            }
        }
    }

    fn pop_bool(&mut self, op: &str) -> Result<bool, String> {
        match self.scratch.pop() {
            Some(EvalVal::Bool { value }) => Ok(value),
            Some(_) => {
                self.scratch.clear();
                Err(format!("type mismatch on `{op}`: expected Bool"))
            }
            None => {
                self.scratch.clear();
                Err(format!("stack underflow on `{op}`"))
            }
        }
    }
}

fn mix_val(acc: &mut u64, v: &EvalVal) {
    const PRIME: u64 = 0x100000001b3;
    match v {
        EvalVal::I64 { value } => {
            *acc ^= 1;
            *acc = acc.wrapping_mul(PRIME);
            *acc ^= *value as u64;
            *acc = acc.wrapping_mul(PRIME);
        }
        EvalVal::Bool { value } => {
            *acc ^= 2;
            *acc = acc.wrapping_mul(PRIME);
            *acc ^= u64::from(*value);
            *acc = acc.wrapping_mul(PRIME);
        }
        EvalVal::Pair { left, right } => {
            *acc ^= 3;
            *acc = acc.wrapping_mul(PRIME);
            mix_val(acc, left);
            mix_val(acc, right);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_wrapping_i64_and_zero_leak_pool() {
        let mut pool = StatelessEvalPool::new(32, 128);
        // (a + b) * c == c * b + c * a
        let p1: Vec<String> = vec!["+", "*"].into_iter().map(String::from).collect();
        let p2: Vec<String> = vec!["rot", "dup", "rot", "*", "rot", "rot", "*", "+"]
            .into_iter()
            .map(String::from)
            .collect();
        let vectors = vec![vec![3, 5, 7], vec![i64::MAX, 1, 2], vec![-42, 17, 16384]];
        // Note: bottom-first [a, b, c]: `+` pops b,c -> [a, b+c], `*` pops a,(b+c) -> [a*(b+c)]
        let r1 = pool.eval_one(&p1, &vectors[1]).unwrap();
        assert_eq!(
            r1.0,
            vec![EvalVal::I64 {
                value: i64::MAX.wrapping_mul(1i64.wrapping_add(2))
            }]
        );
        let summary = pool.eval_batch(&[p1, p2], &vectors);
        assert_eq!(summary.leaked_arenas, 0);
        assert_eq!(summary.passed_programs, 2);
    }
}
