//! Pure bridge between `noble-ngraph` IR/checkers and external untrusted
//! `ngraph-opt` producers (`ngraph-cert/3`, `ngraph-cert-scoped/0`, `belt`).

use crate::identity::IdentityScheme;

/// Untrusted algebra step decoded from a producer response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlgebraStepWire {
    /// Decimal token for [`crate::cert_algebra::Rule`].
    pub rule_token: u64,
    /// Target node index.
    pub node: u32,
    /// Two operand node indices.
    pub operands: [u32; 2],
    /// Auxiliary node index.
    pub aux: u32,
    /// First operand constant bits.
    pub first_bits: u64,
    /// Second operand constant bits.
    pub second_bits: u64,
    /// Claimed folded constant bits.
    pub claimed: u64,
}

/// Untrusted scoped-fold step decoded from a producer response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopedStepWire {
    /// True for `Rule::Scoped`, false for `Rule::Preflight`.
    pub is_scoped: bool,
    /// Target node index.
    pub node: u32,
    /// Two operand node indices.
    pub operands: [u32; 2],
    /// Operand provenance scopes.
    pub scopes: [crate::cert_scoped::Scope; 2],
    /// First operand constant bits.
    pub first_bits: u64,
    /// Second operand constant bits.
    pub second_bits: u64,
    /// Claimed folded constant bits.
    pub claimed: u64,
}

struct JsonBuf(alloc::string::String);

impl JsonBuf {
    fn new(cap: usize) -> Self {
        Self(alloc::string::String::with_capacity(cap))
    }

    fn push_str(&mut self, text: &str) {
        self.0.push_str(text);
    }

    fn push_char(&mut self, ch: char) {
        self.0.push(ch);
    }

    fn push_u64(&mut self, mut value: u64) {
        let mut digits = [0u8; 20];
        let mut count = 0usize;
        let radix = 10u64;
        assert!(radix != 0);
        loop {
            let digit = u8::try_from(value % radix).unwrap_or(0);
            digits[count] = b'0' + digit;
            count += 1;
            value /= radix;
            if value == 0 {
                break;
            }
        }
        while count > 0 {
            count -= 1;
            self.0.push(char::from(digits[count]));
        }
    }

    fn push_i64(&mut self, value: i64) {
        if value < 0 {
            self.0.push('-');
        }
        self.push_u64(value.unsigned_abs());
    }

    fn push_binary(&mut self, op: &str, a: crate::ir::NodeId, b: crate::ir::NodeId) {
        self.push_str("{\"op\":\"");
        self.push_str(op);
        self.push_str("\",\"a\":");
        self.push_u64(u64::from(a.0));
        self.push_str(",\"b\":");
        self.push_u64(u64::from(b.0));
        self.push_char('}');
    }
}

fn exact_i64_fact(fact: &crate::ir::Fact) -> Option<i64> {
    match fact {
        crate::ir::Fact::Range {
            lo: crate::ir::Literal::I64(lo),
            hi: crate::ir::Literal::I64(hi),
        } => {
            if lo == hi {
                Some(*lo)
            } else {
                None
            }
        }
        crate::ir::Fact::Range {
            lo:
                crate::ir::Literal::Bool(_) | crate::ir::Literal::F32(_) | crate::ir::Literal::I64(_),
            hi:
                crate::ir::Literal::Bool(_) | crate::ir::Literal::F32(_) | crate::ir::Literal::I64(_),
        }
        | crate::ir::Fact::Grid { .. }
        | crate::ir::Fact::Bit
        | crate::ir::Fact::OneHot { .. }
        | crate::ir::Fact::Finite
        | crate::ir::Fact::Shape(_)
        | crate::ir::Fact::Integral => None,
    }
}

/// Encodes an admitted `ngraph-i64/0` graph as an untrusted `ngraph-opt`
/// JSON request. Refuses any non-`I64` profile or out-of-slice operation.
pub fn encode_opt_request(
    graph: &crate::ir::Graph,
    cost_model: &str,
    max_iterations: usize,
    max_enodes: usize,
) -> Result<alloc::string::String, &'static str> {
    if graph.profile != crate::ir::SubProfile::I64 {
        return Err("ngraph-f32/0 is forbidden under EGG-P2");
    }
    let mut buf = JsonBuf::new(256);
    buf.push_str("{\"mode\":\"ngraph-opt\",\"profile\":\"");
    buf.push_str(graph.profile.name());
    buf.push_str("\",\"nodes\":[");
    for (index, node) in graph.nodes.iter().enumerate() {
        if index > 0 {
            buf.push_char(',');
        }
        match &node.op {
            crate::ir::Op::Input(slot) => {
                buf.push_str("{\"op\":\"input\",\"slot\":");
                buf.push_u64(u64::from(*slot));
                buf.push_char('}');
            }
            crate::ir::Op::Const(crate::ir::Literal::I64(value)) => {
                buf.push_str("{\"op\":\"const\",\"value\":");
                buf.push_i64(*value);
                buf.push_char('}');
            }
            crate::ir::Op::I64Add(a, b) => buf.push_binary("i64-add", *a, *b),
            crate::ir::Op::I64Sub(a, b) => buf.push_binary("i64-sub", *a, *b),
            crate::ir::Op::I64Mul(a, b) => buf.push_binary("i64-mul", *a, *b),
            crate::ir::Op::I64Eq(a, b) => buf.push_binary("i64-eq", *a, *b),
            crate::ir::Op::Guard { fact, value } => {
                let Some(exact) = exact_i64_fact(fact) else {
                    return Err("non-exact guard fact is outside EGG-P2");
                };
                buf.push_str("{\"op\":\"guard-exact\",\"value_node\":");
                buf.push_u64(u64::from(value.0));
                buf.push_str(",\"exact\":");
                buf.push_i64(exact);
                buf.push_char('}');
            }
            crate::ir::Op::Param(_)
            | crate::ir::Op::Const(crate::ir::Literal::Bool(_) | crate::ir::Literal::F32(_))
            | crate::ir::Op::F32Add(_, _)
            | crate::ir::Op::F32Sub(_, _)
            | crate::ir::Op::F32Mul(_, _)
            | crate::ir::Op::F32Affine { .. }
            | crate::ir::Op::F32Relu(_)
            | crate::ir::Op::F32Reglu { .. }
            | crate::ir::Op::F32Step(_)
            | crate::ir::Op::F32Select { .. }
            | crate::ir::Op::F32Index { .. } => {
                return Err("node op is outside ngraph-i64/0 EGG-P2");
            }
        }
    }
    buf.push_str("],\"outputs\":[");
    for (index, output) in graph.outputs.iter().enumerate() {
        if index > 0 {
            buf.push_char(',');
        }
        buf.push_u64(u64::from(output.0));
    }
    buf.push_str("],\"input_facts\":[");
    let mut fact_count = 0usize;
    for rec in &graph.facts {
        if matches!(rec.provenance, crate::ir::Provenance::InputValidated) {
            if let Some(exact) = exact_i64_fact(&rec.fact) {
                if fact_count > 0 {
                    buf.push_char(',');
                }
                buf.push_str("{\"node\":");
                buf.push_u64(u64::from(rec.node.0));
                buf.push_str(",\"exact\":");
                buf.push_i64(exact);
                buf.push_char('}');
                fact_count += 1;
            }
        }
    }
    buf.push_str("],\"cost_model\":\"");
    buf.push_str(cost_model);
    buf.push_str("\",\"budgets\":{\"max_iterations\":");
    buf.push_u64(u64::try_from(max_iterations).unwrap_or(0));
    buf.push_str(",\"max_enodes\":");
    buf.push_u64(u64::try_from(max_enodes).unwrap_or(0));
    buf.push_str(",\"max_steps\":");
    buf.push_u64(u64::try_from(crate::cert_algebra::MAX_STEPS).unwrap_or(0));
    buf.push_str("}}");
    Ok(buf.0)
}

/// Independently replays and verifies an untrusted `ngraph-cert/3` witness.
pub fn replay_algebra<H: IdentityScheme>(
    ids: &H,
    original: &crate::ir::Graph,
    raw_steps: &[AlgebraStepWire],
    is_prune: bool,
) -> Result<(crate::ir::Graph, alloc::string::String), &'static str> {
    let mut work = original.clone();
    let left = original.logical_id(ids);
    let mut transitions = alloc::vec::Vec::with_capacity(raw_steps.len() + 1);
    for raw in raw_steps {
        let Some(rule) = crate::cert_algebra::Rule::from_token(raw.rule_token) else {
            return Err("unknown ngraph-cert/3 rule token");
        };
        let step = crate::cert_algebra::Step {
            rule,
            node: crate::ir::NodeId(raw.node),
            operands: [
                crate::ir::NodeId(raw.operands[0]),
                crate::ir::NodeId(raw.operands[1]),
            ],
            aux: crate::ir::NodeId(raw.aux),
            first_bits: raw.first_bits,
            second_bits: raw.second_bits,
            claimed: raw.claimed,
        };
        let tx = crate::cert_algebra::record_step(ids, &mut work, step)
            .map_err(|_| "independent ngraph-cert/3 replay refused step")?;
        transitions.push(tx);
    }
    if is_prune {
        let tx = crate::cert_algebra::record_prune(ids, &mut work)
            .map_err(|_| "independent ngraph-cert/3 prune failed")?;
        transitions.push(tx);
    }
    let deriv = crate::cert_algebra::Derivation {
        revision: alloc::string::String::from(crate::cert_algebra::ALGEBRA_REVISION),
        model: alloc::string::String::from(crate::cert_algebra::MODEL_REVISION),
        steps: transitions,
        left,
        right: work.logical_id(ids),
    };
    let wire = crate::cert_algebra::encode(&deriv);
    let decoded =
        crate::cert_algebra::decode(&wire).map_err(|_| "ngraph-cert/3 wire decode failed")?;
    crate::cert_algebra::check(ids, original, &work, &decoded)
        .map_err(|_| "independent ngraph-cert/3 verification refused")?;
    Ok((work, wire))
}

/// Independently replays and verifies an untrusted `ngraph-cert-scoped/0` witness.
pub fn replay_scoped<H: IdentityScheme>(
    ids: &H,
    original: &crate::ir::Graph,
    raw_steps: &[ScopedStepWire],
) -> Result<(crate::ir::Graph, alloc::string::String), &'static str> {
    let mut work = original.clone();
    let mut steps = alloc::vec::Vec::with_capacity(raw_steps.len());
    for raw in raw_steps {
        let rule = if raw.is_scoped {
            crate::cert_scoped::Rule::Scoped
        } else {
            crate::cert_scoped::Rule::Preflight
        };
        let target = work
            .nodes
            .get_mut(raw.node as usize)
            .ok_or("scoped node out of bounds")?;
        target.op = crate::ir::Op::Const(crate::ir::Literal::I64(raw.claimed.cast_signed()));
        steps.push(crate::cert_scoped::Step {
            rule,
            node: crate::ir::NodeId(raw.node),
            operands: [
                crate::ir::NodeId(raw.operands[0]),
                crate::ir::NodeId(raw.operands[1]),
            ],
            scopes: raw.scopes,
            operand_values: [raw.first_bits, raw.second_bits],
            claimed: raw.claimed,
        });
    }
    let deriv = crate::cert_scoped::Derivation {
        revision: alloc::string::String::from(crate::cert_scoped::SCOPED_REVISION),
        relation: crate::cert_scoped::Relation::Equality,
        steps,
        left: original.logical_id(ids),
        right: work.logical_id(ids),
    };
    if crate::cert_scoped::check(ids, original, &work, &deriv)
        != crate::cert_scoped::Outcome::Accepted
    {
        return Err("independent ngraph-cert-scoped/0 refused");
    }
    let mut buf = JsonBuf::new(64);
    buf.push_str("{\"revision\":\"");
    buf.push_str(&deriv.revision);
    buf.push_str("\",\"relation\":\"");
    buf.push_str(deriv.relation.name());
    buf.push_str("\",\"steps\":");
    buf.push_u64(u64::try_from(deriv.steps.len()).unwrap_or(0));
    buf.push_char('}');
    Ok((work, buf.0))
}

/// Lowers and independently checks an admitted graph against the belt bytecode verifier.
pub fn verify_belt<H: IdentityScheme>(
    ids: &H,
    checked: &crate::check::CheckedGraph,
) -> Result<usize, &'static str> {
    let lowered = crate::belt::lower(
        ids,
        checked,
        crate::belt::NOMINAL_CAPACITY,
        crate::belt::MAX_SAVE_SLOTS,
    )
    .map_err(|_| "belt::lower refused optimized graph")?;
    crate::belt::check(ids, checked, &lowered.bytes)
        .map_err(|_| "independent belt::check refused")?;
    Ok(lowered.instruction_count)
}
