//! Extended algebraic DAG rewrite certificates (`ngraph-cert/3`).
//!
//! This is a separately versioned extension of [`crate::cert`] (`ngraph-cert/0..2`
//! remain unchanged). Every rule corresponds 1-to-1 to a Lean 4.35 theorem proved
//! in `proofs/foundation/NobleFoundation/GraphRewrite.lean` or
//! `proofs/foundation/NobleFoundation/GraphRewriteAlgebra.lean` under strict axioms
//! `[propext, Quot.sound]`.
//!
//! Only admitted, guard-free `ngraph-i64/0` graphs are accepted; `ngraph-f32/0`
//! and guarded graphs are refused (`Refusal::Malformed`) so real-number ring laws
//! never touch IEEE-754 arithmetic and guard-scoped rewrites stay in
//! [`crate::cert_scoped`].

use crate::identity::IdentityScheme;

/// Format revision bound into every accepted `ngraph-cert/3` derivation.
pub const ALGEBRA_REVISION: &str = "ngraph-cert/3";

/// Semantic model revision bound into every accepted derivation (`ngraph-sem/0`).
pub const MODEL_REVISION: &str = crate::ir::SEMANTIC_REVISION;

/// Declared bound on derivation steps: larger certificates are refused before replay.
pub const MAX_STEPS: usize = 256;

/// Decimal tokens per algebraic rewrite step:
/// `rule, node, op0, op1, aux_node, first_bits, second_bits, claimed`.
const STEP_TOKENS: usize = 8;

/// Decimal radix for wire encoding.
const DECIMAL_RADIX: u32 = 10;

/// Maximum decimal digits in a `u64`.
const DECIMAL_DIGITS: usize = 20;

/// One accepted `ngraph-cert/3` algebraic rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// `const x + const y -> const (x + y)` (token 0).
    FoldAddConstants,
    /// `0 + y -> y` (rewire uses to `y`; token 1).
    NeutralAddLeft,
    /// `x * 1 -> x` (rewire uses to `x`; token 2).
    NeutralMulRight,
    /// `const x - const y -> const (x - y)` (token 3).
    FoldSubConstants,
    /// `const x * const y -> const (x * y)` (token 4).
    FoldMulConstants,
    /// `x + 0 -> x` (rewire uses to `x`; token 5).
    NeutralAddRight,
    /// `x - 0 -> x` (rewire uses to `x`; token 6).
    NeutralSubRight,
    /// `1 * y -> y` (rewire uses to `y`; token 7).
    NeutralMulLeft,
    /// `0 * y -> const 0` (total `ngraph-i64/0`; token 8).
    AbsorbMulZeroLeft,
    /// `x * 0 -> const 0` (total `ngraph-i64/0`; token 9).
    AbsorbMulZeroRight,
    /// `x - x -> const 0` (total `ngraph-i64/0`; token 10).
    CancelSubSelf,
    /// `a + b -> b + a` (in-place commutativity; token 11).
    AddComm,
    /// `a * b -> b * a` (in-place commutativity; token 12).
    MulComm,
    /// `x * 2 -> x + x` (strength reduction; token 13).
    MulTwoToAdd,
    /// `x + x -> x * const_2` (reverse strength reduction using existing `const 2`; token 14).
    AddSelfToMulTwo,
    /// Identical op at `aux < node`: rewire uses of `node` to `aux` (CSE; token 15).
    ShareDuplicate,
}

impl Rule {
    /// Stable name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::FoldAddConstants => "fold-add-constants",
            Self::NeutralAddLeft => "neutral-add-left",
            Self::NeutralMulRight => "neutral-mul-right",
            Self::FoldSubConstants => "fold-sub-constants",
            Self::FoldMulConstants => "fold-mul-constants",
            Self::NeutralAddRight => "neutral-add-right",
            Self::NeutralSubRight => "neutral-sub-right",
            Self::NeutralMulLeft => "neutral-mul-left",
            Self::AbsorbMulZeroLeft => "absorb-mul-zero-left",
            Self::AbsorbMulZeroRight => "absorb-mul-zero-right",
            Self::CancelSubSelf => "cancel-sub-self",
            Self::AddComm => "add-comm",
            Self::MulComm => "mul-comm",
            Self::MulTwoToAdd => "mul-two-to-add",
            Self::AddSelfToMulTwo => "add-self-to-mul-two",
            Self::ShareDuplicate => "share-duplicate",
        }
    }

    /// Stable wire token matching `design.md` §3.1.
    #[must_use]
    pub const fn token(self) -> u64 {
        match self {
            Self::FoldAddConstants => 0,
            Self::NeutralAddLeft => 1,
            Self::NeutralMulRight => 2,
            Self::FoldSubConstants => 3,
            Self::FoldMulConstants => 4,
            Self::NeutralAddRight => 5,
            Self::NeutralSubRight => 6,
            Self::NeutralMulLeft => 7,
            Self::AbsorbMulZeroLeft => 8,
            Self::AbsorbMulZeroRight => 9,
            Self::CancelSubSelf => 10,
            Self::AddComm => 11,
            Self::MulComm => 12,
            Self::MulTwoToAdd => 13,
            Self::AddSelfToMulTwo => 14,
            Self::ShareDuplicate => 15,
        }
    }

    /// Decodes a wire token; unknown tokens return `None`.
    #[must_use]
    pub const fn from_token(token: u64) -> Option<Self> {
        match token {
            0 => Some(Self::FoldAddConstants),
            1 => Some(Self::NeutralAddLeft),
            2 => Some(Self::NeutralMulRight),
            3 => Some(Self::FoldSubConstants),
            4 => Some(Self::FoldMulConstants),
            5 => Some(Self::NeutralAddRight),
            6 => Some(Self::NeutralSubRight),
            7 => Some(Self::NeutralMulLeft),
            8 => Some(Self::AbsorbMulZeroLeft),
            9 => Some(Self::AbsorbMulZeroRight),
            10 => Some(Self::CancelSubSelf),
            11 => Some(Self::AddComm),
            12 => Some(Self::MulComm),
            13 => Some(Self::MulTwoToAdd),
            14 => Some(Self::AddSelfToMulTwo),
            15 => Some(Self::ShareDuplicate),
            _ => None,
        }
    }
}

/// One algebraic rewrite premise in canonical ordered form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    /// Rule identity.
    pub rule: Rule,
    /// Rewritten node index.
    pub node: crate::ir::NodeId,
    /// Ordered operand identities of `node` (zeros for `ShareDuplicate`).
    pub operands: [crate::ir::NodeId; 2],
    /// Auxiliary earlier node (`const 2` for `AddSelfToMulTwo`, earlier duplicate for `ShareDuplicate`, else `NodeId(0)`).
    pub aux: crate::ir::NodeId,
    /// First constant bits (or `0`).
    pub first_bits: u64,
    /// Second constant bits (or `0`).
    pub second_bits: u64,
    /// Claimed folded constant bits (or `0` for non-folding rules).
    pub claimed: u64,
}

/// One chained transition in `ngraph-cert/3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    /// Apply one algebraic rewrite step.
    Rewrite(Step),
    /// Checker-derived creation-order pruning of unreachable non-interface nodes.
    PruneUnreachable,
}

/// One transition bound to its exact before/after logical graph digests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transition {
    /// The transition to replay.
    pub action: Action,
    /// Logical digest immediately before this transition.
    pub before: crate::ir::Digest,
    /// Logical digest immediately after this transition.
    pub after: crate::ir::Digest,
}

/// A replayable `ngraph-cert/3` algebraic chained derivation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation {
    /// Format revision (`ngraph-cert/3`).
    pub revision: alloc::string::String,
    /// Semantic model revision (`ngraph-sem/0`).
    pub model: alloc::string::String,
    /// Ordered transitions.
    pub steps: alloc::vec::Vec<Transition>,
    /// Logical digest of the original graph.
    pub left: crate::ir::Digest,
    /// Logical digest of the optimized graph.
    pub right: crate::ir::Digest,
}

/// Checks whether `graph` is in the pure, guard-free `ngraph-i64/0` fragment.
fn is_total_i64_graph(graph: &crate::ir::Graph) -> bool {
    if graph.profile != crate::ir::SubProfile::I64 {
        return false;
    }
    graph.nodes.iter().all(|node| {
        matches!(
            node.op,
            crate::ir::Op::Input(_)
                | crate::ir::Op::Const(crate::ir::Literal::I64(_) | crate::ir::Literal::Bool(_))
                | crate::ir::Op::I64Add(_, _)
                | crate::ir::Op::I64Sub(_, _)
                | crate::ir::Op::I64Mul(_, _)
                | crate::ir::Op::I64Eq(_, _)
        )
    })
}

fn const_i64_bits(graph: &crate::ir::Graph, id: crate::ir::NodeId) -> Option<u64> {
    match graph.nodes.get(id.index())?.op {
        crate::ir::Op::Const(crate::ir::Literal::I64(value)) => Some(value.cast_unsigned()),
        crate::ir::Op::Const(crate::ir::Literal::Bool(_) | crate::ir::Literal::F32(_))
        | crate::ir::Op::Input(_)
        | crate::ir::Op::Param(_)
        | crate::ir::Op::I64Add(_, _)
        | crate::ir::Op::I64Sub(_, _)
        | crate::ir::Op::I64Mul(_, _)
        | crate::ir::Op::I64Eq(_, _)
        | crate::ir::Op::F32Add(_, _)
        | crate::ir::Op::F32Sub(_, _)
        | crate::ir::Op::F32Mul(_, _)
        | crate::ir::Op::F32Affine { .. }
        | crate::ir::Op::F32Relu(_)
        | crate::ir::Op::F32Reglu { .. }
        | crate::ir::Op::F32Step(_)
        | crate::ir::Op::F32Select { .. }
        | crate::ir::Op::F32Index { .. }
        | crate::ir::Op::Guard { .. } => None,
    }
}

fn checked_bits(
    graph: &crate::ir::Graph,
    id: crate::ir::NodeId,
    declared: u64,
) -> Result<u64, crate::cert::Refusal> {
    let actual = const_i64_bits(graph, id).ok_or(crate::cert::Refusal::Malformed)?;
    if actual != declared {
        return Err(crate::cert::Refusal::ConstantMismatch);
    }
    Ok(actual)
}

fn rewire_references(graph: &mut crate::ir::Graph, from: crate::ir::NodeId, to: crate::ir::NodeId) {
    let replace = |id: crate::ir::NodeId| if id == from { to } else { id };
    for node in &mut graph.nodes {
        node.op = match &node.op {
            crate::ir::Op::I64Add(a, b) => crate::ir::Op::I64Add(replace(*a), replace(*b)),
            crate::ir::Op::I64Sub(a, b) => crate::ir::Op::I64Sub(replace(*a), replace(*b)),
            crate::ir::Op::I64Mul(a, b) => crate::ir::Op::I64Mul(replace(*a), replace(*b)),
            crate::ir::Op::I64Eq(a, b) => crate::ir::Op::I64Eq(replace(*a), replace(*b)),
            other => other.clone(),
        };
    }
    for out in &mut graph.outputs {
        *out = replace(*out);
    }
    for fact in &mut graph.facts {
        fact.node = replace(fact.node);
        if let crate::ir::Fact::OneHot { group, .. } = &mut fact.fact {
            for member in group {
                *member = replace(*member);
            }
        }
        if let crate::ir::Provenance::Guard(guard) = &mut fact.provenance {
            *guard = replace(*guard);
        }
    }
}

fn prune_unreachable_i64(
    graph: &crate::ir::Graph,
) -> Result<crate::ir::Graph, crate::cert::Refusal> {
    let node_count = graph.nodes.len();
    let mut live = alloc::vec![false; node_count];
    let mut work = alloc::vec::Vec::with_capacity(node_count);
    work.extend_from_slice(&graph.outputs);
    for (index, node) in graph.nodes.iter().enumerate() {
        if matches!(node.op, crate::ir::Op::Input(_)) {
            let id = u32::try_from(index).map_err(|_| crate::cert::Refusal::Malformed)?;
            work.push(crate::ir::NodeId(id));
        }
    }
    for fact in &graph.facts {
        work.push(fact.node);
    }
    while let Some(node) = work.pop() {
        let Some(is_live) = live.get_mut(node.index()) else {
            return Err(crate::cert::Refusal::Malformed);
        };
        if core::mem::replace(is_live, true) {
            continue;
        }
        let Some(source) = graph.nodes.get(node.index()) else {
            return Err(crate::cert::Refusal::Malformed);
        };
        source.op.visit_operands(|operand| work.push(operand));
    }

    let mut mapping = alloc::vec![None; node_count];
    let mut next = 0u32;
    for (old, is_live) in live.iter().copied().enumerate() {
        if is_live {
            mapping[old] = Some(crate::ir::NodeId(next));
            next = next.checked_add(1).ok_or(crate::cert::Refusal::Malformed)?;
        }
    }
    let remap = |id: crate::ir::NodeId| {
        mapping
            .get(id.index())
            .copied()
            .flatten()
            .ok_or(crate::cert::Refusal::Malformed)
    };
    let mut pruned = graph.clone();
    pruned.nodes = alloc::vec::Vec::with_capacity(next as usize);
    for (index, node) in graph.nodes.iter().enumerate() {
        if live[index] {
            let op = match &node.op {
                crate::ir::Op::Input(slot) => crate::ir::Op::Input(*slot),
                crate::ir::Op::Const(lit) => crate::ir::Op::Const(*lit),
                crate::ir::Op::I64Add(a, b) => crate::ir::Op::I64Add(remap(*a)?, remap(*b)?),
                crate::ir::Op::I64Sub(a, b) => crate::ir::Op::I64Sub(remap(*a)?, remap(*b)?),
                crate::ir::Op::I64Mul(a, b) => crate::ir::Op::I64Mul(remap(*a)?, remap(*b)?),
                crate::ir::Op::I64Eq(a, b) => crate::ir::Op::I64Eq(remap(*a)?, remap(*b)?),
                _ => return Err(crate::cert::Refusal::Malformed),
            };
            pruned.nodes.push(crate::ir::Node {
                op,
                origin: node.origin.clone(),
            });
        }
    }
    pruned.outputs = graph
        .outputs
        .iter()
        .map(|id| remap(*id))
        .collect::<Result<_, _>>()?;
    pruned.facts = graph
        .facts
        .iter()
        .map(|fact| {
            Ok(crate::ir::FactRecord {
                node: remap(fact.node)?,
                fact: fact.fact.clone(),
                provenance: fact.provenance.clone(),
            })
        })
        .collect::<Result<_, crate::cert::Refusal>>()?;
    Ok(pruned)
}

fn require_eq<T: PartialEq>(actual: T, expected: T) -> Result<(), crate::cert::Refusal> {
    if actual != expected {
        return Err(crate::cert::Refusal::Malformed);
    }
    Ok(())
}

fn validate_step(graph: &crate::ir::Graph, step: Step) -> Result<(), crate::cert::Refusal> {
    let index = step.node.index();
    let op = &graph
        .nodes
        .get(index)
        .ok_or(crate::cert::Refusal::Malformed)?
        .op;
    if step.rule != Rule::ShareDuplicate {
        for operand in step.operands {
            if operand.index() >= index {
                return Err(crate::cert::Refusal::Malformed);
            }
        }
    }
    let zero_node = crate::ir::NodeId(0);
    match (step.rule, op) {
        (Rule::FoldAddConstants, crate::ir::Op::I64Add(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(step.aux, zero_node)?;
            let x = checked_bits(graph, *a, step.first_bits)?;
            let y = checked_bits(graph, *b, step.second_bits)?;
            if step.claimed != x.wrapping_add(y) {
                return Err(crate::cert::Refusal::ClaimMismatch);
            }
        }
        (Rule::FoldSubConstants, crate::ir::Op::I64Sub(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(step.aux, zero_node)?;
            let x = checked_bits(graph, *a, step.first_bits)?;
            let y = checked_bits(graph, *b, step.second_bits)?;
            if step.claimed != x.wrapping_sub(y) {
                return Err(crate::cert::Refusal::ClaimMismatch);
            }
        }
        (Rule::FoldMulConstants, crate::ir::Op::I64Mul(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(step.aux, zero_node)?;
            let x = checked_bits(graph, *a, step.first_bits)?;
            let y = checked_bits(graph, *b, step.second_bits)?;
            if step.claimed != x.wrapping_mul(y) {
                return Err(crate::cert::Refusal::ClaimMismatch);
            }
        }
        (Rule::NeutralAddLeft, crate::ir::Op::I64Add(a, b))
        | (Rule::AbsorbMulZeroLeft, crate::ir::Op::I64Mul(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(step.aux, zero_node)?;
            require_eq(checked_bits(graph, *a, step.first_bits)?, 0)?;
            require_eq(step.second_bits, 0)?;
            require_eq(step.claimed, 0)?;
        }
        (Rule::NeutralAddRight, crate::ir::Op::I64Add(a, b))
        | (Rule::NeutralSubRight, crate::ir::Op::I64Sub(a, b))
        | (Rule::AbsorbMulZeroRight, crate::ir::Op::I64Mul(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(step.aux, zero_node)?;
            require_eq(checked_bits(graph, *b, step.second_bits)?, 0)?;
            require_eq(step.first_bits, 0)?;
            require_eq(step.claimed, 0)?;
        }
        (Rule::NeutralMulLeft, crate::ir::Op::I64Mul(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(step.aux, zero_node)?;
            require_eq(checked_bits(graph, *a, step.first_bits)?, 1)?;
            require_eq(step.second_bits, 1)?;
            require_eq(step.claimed, 0)?;
        }
        (Rule::NeutralMulRight, crate::ir::Op::I64Mul(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(step.aux, zero_node)?;
            require_eq(checked_bits(graph, *b, step.second_bits)?, 1)?;
            require_eq(step.first_bits, 1)?;
            require_eq(step.claimed, 0)?;
        }
        (Rule::CancelSubSelf, crate::ir::Op::I64Sub(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(*a, *b)?;
            require_eq(step.aux, zero_node)?;
            require_eq(step.first_bits, 0)?;
            require_eq(step.second_bits, 0)?;
            require_eq(step.claimed, 0)?;
        }
        (Rule::AddComm, crate::ir::Op::I64Add(a, b))
        | (Rule::MulComm, crate::ir::Op::I64Mul(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(step.aux, zero_node)?;
            require_eq(step.first_bits, 0)?;
            require_eq(step.second_bits, 0)?;
            require_eq(step.claimed, 0)?;
        }
        (Rule::MulTwoToAdd, crate::ir::Op::I64Mul(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(step.aux, zero_node)?;
            require_eq(checked_bits(graph, *b, step.second_bits)?, 2)?;
            require_eq(step.first_bits, 0)?;
            require_eq(step.claimed, 0)?;
        }
        (Rule::AddSelfToMulTwo, crate::ir::Op::I64Add(a, b)) => {
            require_eq(step.operands, [*a, *b])?;
            require_eq(*a, *b)?;
            if step.aux.index() >= index {
                return Err(crate::cert::Refusal::Malformed);
            }
            require_eq(checked_bits(graph, step.aux, step.second_bits)?, 2)?;
            require_eq(step.first_bits, 0)?;
            require_eq(step.claimed, 0)?;
        }
        (Rule::ShareDuplicate, node_op) => {
            require_eq(step.operands, [zero_node, zero_node])?;
            if step.aux.index() >= index {
                return Err(crate::cert::Refusal::Malformed);
            }
            require_eq(step.first_bits, 0)?;
            require_eq(step.second_bits, 0)?;
            require_eq(step.claimed, 0)?;
            let earlier = &graph
                .nodes
                .get(step.aux.index())
                .ok_or(crate::cert::Refusal::Malformed)?
                .op;
            if earlier != node_op {
                return Err(crate::cert::Refusal::Malformed);
            }
        }
        _ => return Err(crate::cert::Refusal::Malformed),
    }
    Ok(())
}

fn replay_step(
    graph: &crate::ir::Graph,
    step: Step,
) -> Result<crate::ir::Graph, crate::cert::Refusal> {
    let mut next = graph.clone();
    match step.rule {
        Rule::FoldAddConstants
        | Rule::FoldSubConstants
        | Rule::FoldMulConstants
        | Rule::AbsorbMulZeroLeft
        | Rule::AbsorbMulZeroRight
        | Rule::CancelSubSelf => {
            let target = next
                .nodes
                .get_mut(step.node.index())
                .ok_or(crate::cert::Refusal::Malformed)?;
            target.op = crate::ir::Op::Const(crate::ir::Literal::I64(step.claimed.cast_signed()));
        }
        Rule::NeutralAddLeft | Rule::NeutralMulLeft => {
            rewire_references(&mut next, step.node, step.operands[1]);
        }
        Rule::NeutralAddRight | Rule::NeutralSubRight | Rule::NeutralMulRight => {
            rewire_references(&mut next, step.node, step.operands[0]);
        }
        Rule::AddComm => {
            let target = next
                .nodes
                .get_mut(step.node.index())
                .ok_or(crate::cert::Refusal::Malformed)?;
            target.op = crate::ir::Op::I64Add(step.operands[1], step.operands[0]);
        }
        Rule::MulComm => {
            let target = next
                .nodes
                .get_mut(step.node.index())
                .ok_or(crate::cert::Refusal::Malformed)?;
            target.op = crate::ir::Op::I64Mul(step.operands[1], step.operands[0]);
        }
        Rule::MulTwoToAdd => {
            let target = next
                .nodes
                .get_mut(step.node.index())
                .ok_or(crate::cert::Refusal::Malformed)?;
            target.op = crate::ir::Op::I64Add(step.operands[0], step.operands[0]);
        }
        Rule::AddSelfToMulTwo => {
            let target = next
                .nodes
                .get_mut(step.node.index())
                .ok_or(crate::cert::Refusal::Malformed)?;
            target.op = crate::ir::Op::I64Mul(step.operands[0], step.aux);
        }
        Rule::ShareDuplicate => {
            rewire_references(&mut next, step.node, step.aux);
        }
    }
    Ok(next)
}

/// Applies and records one algebraic rewrite step, returning its digest-bound [`Transition`].
pub fn record_step(
    ids: &dyn IdentityScheme,
    graph: &mut crate::ir::Graph,
    step: Step,
) -> Result<Transition, crate::cert::Refusal> {
    if !is_total_i64_graph(graph) {
        return Err(crate::cert::Refusal::Malformed);
    }
    let before = graph.logical_id(ids);
    validate_step(graph, step)?;
    *graph = replay_step(graph, step)?;
    let after = graph.logical_id(ids);
    Ok(Transition {
        action: Action::Rewrite(step),
        before,
        after,
    })
}

/// Applies and records a final creation-order unreachable-node prune transition.
pub fn record_prune(
    ids: &dyn IdentityScheme,
    graph: &mut crate::ir::Graph,
) -> Result<Transition, crate::cert::Refusal> {
    if !is_total_i64_graph(graph) {
        return Err(crate::cert::Refusal::Malformed);
    }
    let before = graph.logical_id(ids);
    *graph = prune_unreachable_i64(graph)?;
    let after = graph.logical_id(ids);
    Ok(Transition {
        action: Action::PruneUnreachable,
        before,
        after,
    })
}

/// Independently verifies a `ngraph-cert/3` derivation by replaying every step from `graph`
/// and comparing every intermediate digest and the final graph with `result`.
pub fn check(
    ids: &dyn IdentityScheme,
    graph: &crate::ir::Graph,
    result: &crate::ir::Graph,
    derivation: &Derivation,
) -> Result<(), crate::cert::Refusal> {
    if derivation.revision != ALGEBRA_REVISION {
        return Err(crate::cert::Refusal::StaleRevision);
    }
    if derivation.model != MODEL_REVISION {
        return Err(crate::cert::Refusal::StaleModel);
    }
    if derivation.steps.len() > MAX_STEPS {
        return Err(crate::cert::Refusal::TooManySteps);
    }
    if !is_total_i64_graph(graph) || !is_total_i64_graph(result) {
        return Err(crate::cert::Refusal::Malformed);
    }
    if graph.logical_id(ids) != derivation.left || result.logical_id(ids) != derivation.right {
        return Err(crate::cert::Refusal::EndpointMismatch);
    }
    let mut current = graph.clone();
    let mut is_pruned = false;
    for (position, transition) in derivation.steps.iter().enumerate() {
        if current.logical_id(ids) != transition.before {
            return Err(crate::cert::Refusal::EndpointMismatch);
        }
        current = match transition.action {
            Action::Rewrite(step) => {
                if is_pruned {
                    return Err(crate::cert::Refusal::Order);
                }
                validate_step(&current, step)?;
                replay_step(&current, step)?
            }
            Action::PruneUnreachable => {
                if is_pruned || position + 1 != derivation.steps.len() {
                    return Err(crate::cert::Refusal::Order);
                }
                is_pruned = true;
                prune_unreachable_i64(&current)?
            }
        };
        if current.logical_id(ids) != transition.after {
            return Err(crate::cert::Refusal::ResultMismatch);
        }
    }
    if current != *result {
        return Err(crate::cert::Refusal::ResultMismatch);
    }
    Ok(())
}

// justification: appending to an owned String matches crate::cert::push_decimal without fallible I/O.
#[allow(tigerstyle::borrowed_argument_types)]
fn push_decimal(out: &mut alloc::string::String, value: u64) {
    let mut digits = ['0'; DECIMAL_DIGITS];
    let mut at = DECIMAL_DIGITS;
    let mut rest = value;
    let radix = u64::from(DECIMAL_RADIX);
    assert!(radix != 0);
    loop {
        at -= 1;
        let digit = u32::try_from(rest % radix).unwrap_or(0);
        digits[at] = char::from_digit(digit, DECIMAL_RADIX).unwrap_or('0');
        rest /= radix;
        if rest == 0 {
            break;
        }
    }
    for &digit in &digits[at..] {
        out.push(digit);
    }
}

// justification: appending digest bytes to an owned String mirrors cert.rs.
#[allow(tigerstyle::borrowed_argument_types)]
fn push_digest(out: &mut alloc::string::String, digest: &crate::ir::Digest) {
    for &byte in digest {
        out.push(' ');
        push_decimal(out, u64::from(byte));
    }
}

fn decimal(token: &str) -> Option<u64> {
    if token.is_empty() {
        return None;
    }
    let mut value = 0u64;
    for ch in token.chars() {
        let digit = ch.to_digit(DECIMAL_RADIX)?;
        value = value
            .checked_mul(u64::from(DECIMAL_RADIX))?
            .checked_add(u64::from(digit))?;
    }
    Some(value)
}

fn decode_digest<'a>(
    tokens: &mut impl Iterator<Item = &'a str>,
) -> Result<crate::ir::Digest, crate::cert::Refusal> {
    let mut digest = [0u8; 32];
    for slot in &mut digest {
        let raw = tokens
            .next()
            .and_then(decimal)
            .ok_or(crate::cert::Refusal::Malformed)?;
        *slot = u8::try_from(raw).map_err(|_| crate::cert::Refusal::Malformed)?;
    }
    Ok(digest)
}

/// Encodes a `ngraph-cert/3` derivation as canonical space-separated decimal tokens.
#[must_use]
pub fn encode(derivation: &Derivation) -> alloc::string::String {
    let mut wire = alloc::string::String::new();
    wire.push_str(&derivation.revision);
    wire.push(' ');
    wire.push_str(&derivation.model);
    wire.push(' ');
    push_decimal(
        &mut wire,
        u64::try_from(derivation.steps.len()).unwrap_or(u64::MAX),
    );
    push_digest(&mut wire, &derivation.left);
    push_digest(&mut wire, &derivation.right);
    for transition in &derivation.steps {
        match transition.action {
            Action::Rewrite(step) => {
                wire.push_str(" 0");
                for value in [
                    step.rule.token(),
                    u64::from(step.node.0),
                    u64::from(step.operands[0].0),
                    u64::from(step.operands[1].0),
                    u64::from(step.aux.0),
                    step.first_bits,
                    step.second_bits,
                    step.claimed,
                ] {
                    wire.push(' ');
                    push_decimal(&mut wire, value);
                }
            }
            Action::PruneUnreachable => {
                wire.push_str(" 1");
            }
        }
        push_digest(&mut wire, &transition.before);
        push_digest(&mut wire, &transition.after);
    }
    wire
}

/// Decodes a `ngraph-cert/3` wire envelope, refusing stale revisions, over-bound counts,
/// unknown rules, and trailing tokens before allocating unbounded memory.
pub fn decode(wire: &str) -> Result<Derivation, crate::cert::Refusal> {
    let mut tokens = wire.split(' ');
    let revision = tokens.next().ok_or(crate::cert::Refusal::Malformed)?;
    if revision != ALGEBRA_REVISION {
        return Err(crate::cert::Refusal::StaleRevision);
    }
    let model = tokens.next().ok_or(crate::cert::Refusal::Malformed)?;
    if model != MODEL_REVISION {
        return Err(crate::cert::Refusal::StaleModel);
    }
    let declared = tokens
        .next()
        .and_then(decimal)
        .ok_or(crate::cert::Refusal::Malformed)?;
    let count = usize::try_from(declared).map_err(|_| crate::cert::Refusal::TooManySteps)?;
    if count > MAX_STEPS {
        return Err(crate::cert::Refusal::TooManySteps);
    }
    let left = decode_digest(&mut tokens)?;
    let right = decode_digest(&mut tokens)?;
    let mut steps = alloc::vec::Vec::with_capacity(count);
    for _ in 0..count {
        let tag = tokens
            .next()
            .and_then(decimal)
            .ok_or(crate::cert::Refusal::Malformed)?;
        let action = match tag {
            0 => {
                let mut fields = [0u64; STEP_TOKENS];
                for slot in &mut fields {
                    *slot = tokens
                        .next()
                        .and_then(decimal)
                        .ok_or(crate::cert::Refusal::Malformed)?;
                }
                let rule = Rule::from_token(fields[0]).ok_or(crate::cert::Refusal::Malformed)?;
                let node = crate::ir::NodeId(
                    u32::try_from(fields[1]).map_err(|_| crate::cert::Refusal::Malformed)?,
                );
                let op0 = crate::ir::NodeId(
                    u32::try_from(fields[2]).map_err(|_| crate::cert::Refusal::Malformed)?,
                );
                let op1 = crate::ir::NodeId(
                    u32::try_from(fields[3]).map_err(|_| crate::cert::Refusal::Malformed)?,
                );
                let aux = crate::ir::NodeId(
                    u32::try_from(fields[4]).map_err(|_| crate::cert::Refusal::Malformed)?,
                );
                Action::Rewrite(Step {
                    rule,
                    node,
                    operands: [op0, op1],
                    aux,
                    first_bits: fields[5],
                    second_bits: fields[6],
                    claimed: fields[7],
                })
            }
            1 => Action::PruneUnreachable,
            _ => return Err(crate::cert::Refusal::Malformed),
        };
        let before = decode_digest(&mut tokens)?;
        let after = decode_digest(&mut tokens)?;
        steps.push(Transition {
            action,
            before,
            after,
        });
    }
    if tokens.next().is_some() {
        return Err(crate::cert::Refusal::Malformed);
    }
    Ok(Derivation {
        revision: alloc::string::String::from(revision),
        model: alloc::string::String::from(model),
        steps,
        left,
        right,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TestIds;
    struct TestHasher(u64);

    impl crate::identity::IdentityHasher for TestHasher {
        fn update(&mut self, bytes: &[u8]) {
            for &byte in bytes {
                self.0 = self.0.wrapping_mul(131).wrapping_add(u64::from(byte));
            }
        }
        fn finish(self: alloc::boxed::Box<Self>) -> crate::ir::Digest {
            let mut out = [0u8; 32];
            out[..8].copy_from_slice(&self.0.to_le_bytes());
            out
        }
    }

    impl crate::identity::IdentityScheme for TestIds {
        fn name(&self) -> &'static str {
            "cert-algebra-test"
        }
        fn start(&self) -> alloc::boxed::Box<dyn crate::identity::IdentityHasher + '_> {
            alloc::boxed::Box::new(TestHasher(7))
        }
    }

    #[test]
    fn algebraic_chain_cse_and_prune_roundtrip_and_tamper_rejects() {
        let ids = TestIds;
        // ((x * 2) + (x * 2)) + 0  where x*2 is duplicated across two nodes
        let mut b = crate::ir::GraphBuilder::new(
            crate::ir::SubProfile::I64,
            crate::ir::Subject::authored(&ids, "egg-case-06-unit"),
        );
        let x = b.input(crate::ir::ScalarType::I64);
        let c2 = b.i64_const(2);
        let m1 = b.op(crate::ir::Op::I64Mul(x, c2));
        let m2 = b.op(crate::ir::Op::I64Mul(x, c2));
        let sum = b.op(crate::ir::Op::I64Add(m1, m2));
        let c0 = b.i64_const(0);
        let out = b.op(crate::ir::Op::I64Add(sum, c0));
        b.output(out);
        let original = b.finish();
        let left = original.logical_id(&ids);

        let mut work = original.clone();
        let steps = alloc::vec![
            // 1. ShareDuplicate: m2 -> m1
            record_step(
                &ids,
                &mut work,
                Step {
                    rule: Rule::ShareDuplicate,
                    node: m2,
                    operands: [crate::ir::NodeId(0), crate::ir::NodeId(0)],
                    aux: m1,
                    first_bits: 0,
                    second_bits: 0,
                    claimed: 0,
                },
            )
            .expect("share duplicate"),
            // 2. NeutralAddRight: (sum + 0) -> sum
            record_step(
                &ids,
                &mut work,
                Step {
                    rule: Rule::NeutralAddRight,
                    node: out,
                    operands: [sum, c0],
                    aux: crate::ir::NodeId(0),
                    first_bits: 0,
                    second_bits: 0,
                    claimed: 0,
                },
            )
            .expect("neutral add right"),
            // 3. MulTwoToAdd: (x * 2) -> (x + x)
            record_step(
                &ids,
                &mut work,
                Step {
                    rule: Rule::MulTwoToAdd,
                    node: m1,
                    operands: [x, c2],
                    aux: crate::ir::NodeId(0),
                    first_bits: 0,
                    second_bits: 2,
                    claimed: 0,
                },
            )
            .expect("mul two to add"),
            // 4. Prune unreachable nodes (c2, m2, c0, out)
            record_prune(&ids, &mut work).expect("prune"),
        ];

        let derivation = Derivation {
            revision: alloc::string::String::from(ALGEBRA_REVISION),
            model: alloc::string::String::from(MODEL_REVISION),
            steps,
            left,
            right: work.logical_id(&ids),
        };
        let wire = encode(&derivation);
        let decoded = decode(&wire).expect("decode cert/3");
        assert_eq!(decoded, derivation);
        assert!(check(&ids, &original, &work, &decoded).is_ok());

        // Differential evaluation parity across boundary inputs
        let checked_orig = crate::check::check(&ids, original.clone()).expect("orig admitted");
        let checked_opt = crate::check::check(&ids, work.clone()).expect("opt admitted");
        assert!(work.nodes.len() < original.nodes.len());
        for sample in [0i64, 1, -1, 42, i64::MAX, i64::MIN] {
            let input = crate::eval::i64_inputs(&[sample]);
            let mut c1 = crate::eval::Control::default();
            let mut c2 = crate::eval::Control::default();
            let r1 = crate::eval::reference(&checked_orig, &input, None, &mut c1);
            let r2 = crate::eval::reference(&checked_opt, &input, None, &mut c2);
            assert!(r1.obs.obs_eq(&r2.obs));
        }

        // EGG-CASE-03 tamper control: swap rule token to CancelSubSelf on an Add node
        let mut tampered = derivation;
        if let Action::Rewrite(ref mut step) = tampered.steps[1].action {
            step.rule = Rule::CancelSubSelf;
        }
        assert_eq!(
            check(&ids, &original, &work, &tampered),
            Err(crate::cert::Refusal::Malformed)
        );
    }

    #[test]
    fn refuses_f32_and_guarded_graphs() {
        let ids = TestIds;
        let mut b = crate::ir::GraphBuilder::new(
            crate::ir::SubProfile::F32,
            crate::ir::Subject::authored(&ids, "f32-refusal"),
        );
        let x = b.input(crate::ir::ScalarType::F32);
        b.output(x);
        let f32_graph = b.finish();
        let deriv = Derivation {
            revision: alloc::string::String::from(ALGEBRA_REVISION),
            model: alloc::string::String::from(MODEL_REVISION),
            steps: alloc::vec::Vec::new(),
            left: f32_graph.logical_id(&ids),
            right: f32_graph.logical_id(&ids),
        };
        assert_eq!(
            check(&ids, &f32_graph, &f32_graph, &deriv),
            Err(crate::cert::Refusal::Malformed)
        );
    }
}
