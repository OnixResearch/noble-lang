use std::collections::{BTreeSet, HashMap};
use std::time::Instant;

use egglog::ast::Literal;
use egglog::{CommandOutput, EGraph, Term};

use crate::protocol::{
    AlgebraCertStep, CostModel, CostSummary, NgraphNode, NgraphOptRequest, ProducerStats, Response,
    ScopedCertStep,
};

fn node_model_cost(node: &NgraphNode, model: CostModel) -> u64 {
    match (model, node) {
        (CostModel::Nodes, _) => 1,
        (CostModel::Belt, NgraphNode::Input { .. } | NgraphNode::Const { .. }) => 1,
        (CostModel::Belt, NgraphNode::I64Add { .. } | NgraphNode::I64Sub { .. }) => 2,
        (CostModel::Belt, NgraphNode::I64Mul { .. } | NgraphNode::I64Eq { .. }) => 3,
        (CostModel::U32Pair, NgraphNode::Input { .. } | NgraphNode::Const { .. }) => 1,
        (CostModel::U32Pair, NgraphNode::I64Add { .. } | NgraphNode::I64Sub { .. }) => 3,
        (CostModel::U32Pair, NgraphNode::I64Eq { .. }) => 2,
        (CostModel::U32Pair, NgraphNode::I64Mul { .. }) => 12,
        (_, _) => 1,
    }
}

fn live_mask(nodes: &[NgraphNode], outputs: &[u32]) -> Vec<bool> {
    let mut live = vec![false; nodes.len()];
    let mut stack: Vec<u32> = outputs.to_vec();
    for (idx, node) in nodes.iter().enumerate() {
        if matches!(
            node,
            NgraphNode::Input { .. } | NgraphNode::GuardExact { .. }
        ) {
            stack.push(idx as u32);
        }
    }
    while let Some(id) = stack.pop() {
        let i = id as usize;
        if i >= nodes.len() || live[i] {
            continue;
        }
        live[i] = true;
        match nodes[i] {
            NgraphNode::I64Add { a, b }
            | NgraphNode::I64Sub { a, b }
            | NgraphNode::I64Mul { a, b }
            | NgraphNode::I64Eq { a, b } => {
                stack.push(a);
                stack.push(b);
            }
            NgraphNode::GuardExact { value_node, .. } => stack.push(value_node),
            _ => {}
        }
    }
    live
}

/// Computes DAG-aware cost (respecting shared `NodeId`s + belt live-value width).
fn dag_cost(nodes: &[NgraphNode], outputs: &[u32], model: CostModel) -> (usize, u64, u64) {
    let live = live_mask(nodes, outputs);
    let mut live_count = 0usize;
    let mut model_cost = 0u64;
    let mut last_use = vec![0usize; nodes.len()];
    for (idx, node) in nodes.iter().enumerate() {
        if !live[idx] {
            continue;
        }
        live_count += 1;
        model_cost += node_model_cost(node, model);
        match *node {
            NgraphNode::I64Add { a, b }
            | NgraphNode::I64Sub { a, b }
            | NgraphNode::I64Mul { a, b }
            | NgraphNode::I64Eq { a, b } => {
                last_use[a as usize] = last_use[a as usize].max(idx);
                last_use[b as usize] = last_use[b as usize].max(idx);
            }
            _ => {}
        }
    }
    for &o in outputs {
        if (o as usize) < nodes.len() {
            last_use[o as usize] = nodes.len();
        }
    }
    let mut max_live_width = 0u64;
    if model == CostModel::Belt {
        for step in 0..nodes.len() {
            let mut active = 0u64;
            for def in 0..=step {
                if live[def] && last_use[def] >= step {
                    active += 1;
                }
            }
            max_live_width = max_live_width.max(active);
        }
        model_cost += max_live_width * 2;
    }
    (live_count, model_cost, max_live_width)
}

fn rewire_nodes(nodes: &mut [NgraphNode], outputs: &mut [u32], from: u32, to: u32) {
    let rep = |x: u32| if x == from { to } else { x };
    for node in nodes.iter_mut() {
        match node {
            NgraphNode::I64Add { a, b }
            | NgraphNode::I64Sub { a, b }
            | NgraphNode::I64Mul { a, b }
            | NgraphNode::I64Eq { a, b } => {
                *a = rep(*a);
                *b = rep(*b);
            }
            NgraphNode::GuardExact { value_node, .. } => {
                *value_node = rep(*value_node);
            }
            _ => {}
        }
    }
    for out in outputs.iter_mut() {
        *out = rep(*out);
    }
}

/// Egglog Datalog program that derives `ngraph-cert-scoped/0` guard-dominated and
/// input-fact-pinned constant folds while respecting canonical node dominance (`g < n`).
const SCOPED_DATALOG_PROGRAM: &str = r#"
(relation NodeAdd (i64 i64 i64))
(relation NodeSub (i64 i64 i64))
(relation NodeMul (i64 i64 i64))
(relation NodeConst (i64 i64))
(relation InputFactConst (i64 i64))
(relation GuardPins (i64 i64 i64))

; Known single-value scope per operand:
;   kind = 0 (constant), 1 (input-fact), 2 (guard)
;   guard_id = -1 unless kind = 2
(relation ValConst (i64 i64 i64 i64))

; Datalog ngraph-facts/0 interval, bit, and grid transfer over guarded DAGs
(relation NodeRange (i64 i64 i64 i64 i64))
(relation NodeBit (i64))
(relation NodeGrid (i64 i64))

(rule ((NodeConst n v)) ((ValConst n v 0 -1) (NodeRange n v v 0 -1)))
(rule ((InputFactConst n v)) ((ValConst n v 1 -1) (NodeRange n v v 1 -1)))
(rule ((GuardPins g n v)) ((ValConst n v 2 g) (NodeRange n v v 2 g)))
(rule ((NodeRange n c c k g)) ((ValConst n c k g)))
(rule ((NodeRange n 0 1 _ _)) ((NodeBit n)))
(rule ((NodeAdd idx a b)
       (NodeRange a lo1 hi1 ka ga) (< ga idx)
       (NodeRange b lo2 hi2 kb gb) (< gb idx)
       (<= -4000000000000000000 lo1) (<= hi1 4000000000000000000)
       (<= -4000000000000000000 lo2) (<= hi2 4000000000000000000))
      ((NodeRange idx (+ lo1 lo2) (+ hi1 hi2) (max ka kb) (max ga gb))))
(rule ((NodeSub idx a b)
       (NodeRange a lo1 hi1 ka ga) (< ga idx)
       (NodeRange b lo2 hi2 kb gb) (< gb idx)
       (<= -4000000000000000000 lo1) (<= hi1 4000000000000000000)
       (<= -4000000000000000000 lo2) (<= hi2 4000000000000000000))
      ((NodeRange idx (- lo1 hi2) (- hi1 lo2) (max ka kb) (max ga gb))))
(rule ((NodeMul idx a b) (NodeBit a) (NodeBit b)) ((NodeBit idx)))
(rule ((NodeAdd idx a b) (NodeGrid a k) (NodeGrid b k)) ((NodeGrid idx k)))
(rule ((NodeSub idx a b) (NodeGrid a k) (NodeGrid b k)) ((NodeGrid idx k)))
(rule ((NodeMul idx a b) (NodeGrid a k1) (NodeGrid b k2))
      ((NodeGrid idx (min (+ k1 k2) 63))))

; Valid scoped fold candidate at node `idx` (op_kind: 0=add, 1=sub, 2=mul):
; Guard dominance strictly enforced by `(< g idx)` so first-failing-guard order is preserved!
(relation ScopedFold (i64 i64 i64 i64 i64 i64 i64 i64 i64 i64))

(rule ((NodeAdd idx a b)
       (ValConst a va ka ga) (< ga idx)
       (ValConst b vb kb gb) (< gb idx))
      ((ScopedFold idx 0 a b ka ga va kb gb vb)))

(rule ((NodeSub idx a b)
       (ValConst a va ka ga) (< ga idx)
       (ValConst b vb kb gb) (< gb idx))
      ((ScopedFold idx 1 a b ka ga va kb gb vb)))

(rule ((NodeMul idx a b)
       (ValConst a va ka ga) (< ga idx)
       (ValConst b vb kb gb) (< gb idx))
      ((ScopedFold idx 2 a b ka ga va kb gb vb)))
"#;

/// Egglog Datalog + equality-saturation program for guard-free `ngraph-i64/0` DAGs.
/// Discovers algebraic folds, neutrals, zero-absorption, self-sub, CSE (`ShareDuplicate`),
/// and strength-reduction (`MulTwoToAdd` / `AddSelfToMulTwo`) in one fixpoint.
const ALGEBRA_DATALOG_PROGRAM: &str = r#"
(relation NodeInput (i64 i64))
(relation NodeConst (i64 i64))
(relation NodeAdd (i64 i64 i64))
(relation NodeSub (i64 i64 i64))
(relation NodeMul (i64 i64 i64))
(relation NodeEq (i64 i64 i64))

; Candidate actions: (rule_token, node, op0, op1, aux, bits0, bits1)
(relation Candidate (i64 i64 i64 i64 i64 i64 i64))

; 0: FoldAddConstants
(rule ((NodeAdd n a b) (NodeConst a x) (NodeConst b y))
      ((Candidate 0 n a b 0 x y)))
; 1: NeutralAddLeft (0 + b)
(rule ((NodeAdd n a b) (NodeConst a 0))
      ((Candidate 1 n a b 0 0 0)))
; 2: NeutralMulRight (a * 1)
(rule ((NodeMul n a b) (NodeConst b 1))
      ((Candidate 2 n a b 0 1 1)))
; 3: FoldSubConstants
(rule ((NodeSub n a b) (NodeConst a x) (NodeConst b y))
      ((Candidate 3 n a b 0 x y)))
; 4: FoldMulConstants
(rule ((NodeMul n a b) (NodeConst a x) (NodeConst b y))
      ((Candidate 4 n a b 0 x y)))
; 5: NeutralAddRight (a + 0)
(rule ((NodeAdd n a b) (NodeConst b 0))
      ((Candidate 5 n a b 0 0 0)))
; 6: NeutralSubRight (a - 0)
(rule ((NodeSub n a b) (NodeConst b 0))
      ((Candidate 6 n a b 0 0 0)))
; 7: NeutralMulLeft (1 * b)
(rule ((NodeMul n a b) (NodeConst a 1))
      ((Candidate 7 n a b 0 1 1)))
; 8: AbsorbMulZeroLeft (0 * b)
(rule ((NodeMul n a b) (NodeConst a 0))
      ((Candidate 8 n a b 0 0 0)))
; 9: AbsorbMulZeroRight (a * 0)
(rule ((NodeMul n a b) (NodeConst b 0))
      ((Candidate 9 n a b 0 0 0)))
; 10: CancelSubSelf (a - a)
(rule ((NodeSub n a a))
      ((Candidate 10 n a a 0 0 0)))
; 11: AddComm canonicalization when a > b (exposes CSE on a+b vs b+a)
(rule ((NodeAdd n a b) (> a b))
      ((Candidate 11 n a b 0 0 0)))
; 12: MulComm canonicalization when a > b
(rule ((NodeMul n a b) (> a b))
      ((Candidate 12 n a b 0 0 0)))
; 13: MulTwoToAdd (a * 2 -> a + a)
(rule ((NodeMul n a b) (NodeConst b 2))
      ((Candidate 13 n a b 0 0 2)))
; 14: AddSelfToMulTwo (a + a -> a * const2 when const2 < n)
(rule ((NodeAdd n a a) (NodeConst c 2) (< c n))
      ((Candidate 14 n a a c 0 2)))
; 15: ShareDuplicate (identical earlier op u < v)
(rule ((NodeConst u x) (NodeConst v x) (< u v))
      ((Candidate 15 v 0 0 u 0 0)))
(rule ((NodeAdd u a b) (NodeAdd v a b) (< u v))
      ((Candidate 15 v 0 0 u 0 0)))
(rule ((NodeSub u a b) (NodeSub v a b) (< u v))
      ((Candidate 15 v 0 0 u 0 0)))
(rule ((NodeMul u a b) (NodeMul v a b) (< u v))
      ((Candidate 15 v 0 0 u 0 0)))
(rule ((NodeEq u a b) (NodeEq v a b) (< u v))
      ((Candidate 15 v 0 0 u 0 0)))
"#;

fn count_enodes(egraph: &mut EGraph) -> usize {
    match egraph.parse_and_run_program(None, "(print-size)") {
        Ok(outputs) => outputs
            .into_iter()
            .filter_map(|o| match o {
                CommandOutput::PrintAllFunctionsSize(v) => {
                    Some(v.into_iter().map(|(_, n)| n).sum::<usize>())
                }
                _ => None,
            })
            .sum(),
        Err(_) => 0,
    }
}

fn rule_name(tok: u64) -> &'static str {
    match tok {
        0 => "fold-add-constants",
        1 => "neutral-add-left",
        2 => "neutral-mul-right",
        3 => "fold-sub-constants",
        4 => "fold-mul-constants",
        5 => "neutral-add-right",
        6 => "neutral-sub-right",
        7 => "neutral-mul-left",
        8 => "absorb-mul-zero-left",
        9 => "absorb-mul-zero-right",
        10 => "cancel-sub-self",
        11 => "add-comm",
        12 => "mul-comm",
        13 => "mul-two-to-add",
        14 => "add-self-to-mul-two",
        15 => "share-duplicate",
        _ => "unknown",
    }
}

fn scope_kind_name(k: i64) -> &'static str {
    match k {
        0 => "constant",
        1 => "input-fact",
        _ => "guard",
    }
}

fn handle_scoped(req: &NgraphOptRequest, start: Instant) -> Response {
    let mut egraph = EGraph::default();
    if let Err(err) = egraph.parse_and_run_program(None, SCOPED_DATALOG_PROGRAM) {
        return Response::unknown(
            "producer-internal",
            format!("egglog scoped program failed: {err}"),
            ProducerStats::default(),
        );
    }
    let mut facts = String::new();
    for (idx, node) in req.nodes.iter().enumerate() {
        match *node {
            NgraphNode::Const { value } => facts.push_str(&format!("(NodeConst {idx} {value})\n")),
            NgraphNode::I64Add { a, b } => facts.push_str(&format!("(NodeAdd {idx} {a} {b})\n")),
            NgraphNode::I64Sub { a, b } => facts.push_str(&format!("(NodeSub {idx} {a} {b})\n")),
            NgraphNode::I64Mul { a, b } => facts.push_str(&format!("(NodeMul {idx} {a} {b})\n")),
            NgraphNode::GuardExact { value_node, exact } => {
                facts.push_str(&format!("(GuardPins {idx} {value_node} {exact})\n"));
            }
            _ => {}
        }
    }
    for inf in &req.input_facts {
        facts.push_str(&format!("(InputFactConst {} {})\n", inf.node, inf.exact));
    }
    facts.push_str("(run 3)\n(print-function ScopedFold 256)\n");
    let outputs = match egraph.parse_and_run_program(None, &facts) {
        Ok(o) => o,
        Err(err) => {
            return Response::unknown(
                "producer-internal",
                format!("egglog scoped run failed: {err}"),
                ProducerStats::default(),
            );
        }
    };
    let enodes = count_enodes(&mut egraph);
    let mut best_per_node: HashMap<u32, ScopedCertStep> = HashMap::new();
    for out in outputs {
        if let CommandOutput::PrintFunction(_, dag, pairs, _) = out {
            for (key_id, _) in pairs {
                if let Term::App(_, args) = dag.get(key_id) {
                    if args.len() == 10 {
                        let ints: Option<Vec<i64>> = args
                            .iter()
                            .map(|tid| match dag.get(*tid) {
                                Term::Lit(Literal::Int(v)) => Some(*v),
                                _ => None,
                            })
                            .collect();
                        if let Some(v) = ints {
                            let idx = v[0] as u32;
                            let op_kind = v[1];
                            let a = v[2] as u32;
                            let b = v[3] as u32;
                            let ka = v[4];
                            let ga = v[5];
                            let va = v[6].cast_unsigned();
                            let kb = v[7];
                            let gb = v[8];
                            let vb = v[9].cast_unsigned();
                            let claimed = match op_kind {
                                0 => va.wrapping_add(vb),
                                1 => va.wrapping_sub(vb),
                                _ => va.wrapping_mul(vb),
                            };
                            let kind = if ka == 2 || kb == 2 {
                                "fold-scoped"
                            } else {
                                "fold-preflight"
                            };
                            // Prefer guard/input-fact folds; skip pure constant-constant already covered by cert/2
                            if ka == 0 && kb == 0 {
                                continue;
                            }
                            best_per_node.entry(idx).or_insert(ScopedCertStep {
                                kind: kind.to_string(),
                                node: idx,
                                operands: [a, b],
                                first_scope: scope_kind_name(ka).to_string(),
                                first_guard: if ka == 2 { Some(ga as u32) } else { None },
                                first_bits: va,
                                second_scope: scope_kind_name(kb).to_string(),
                                second_guard: if kb == 2 { Some(gb as u32) } else { None },
                                second_bits: vb,
                                claimed,
                            });
                        }
                    }
                }
            }
        }
    }
    let mut steps: Vec<ScopedCertStep> = best_per_node.into_values().collect();
    steps.sort_by_key(|s| s.node);
    let (orig_nodes, orig_model_cost, _) = dag_cost(&req.nodes, &req.outputs, req.cost_model);
    let rules_used = steps
        .iter()
        .map(|s| s.kind.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    Response {
        schema: "noble-egglog-worker/v1".to_string(),
        status: "ok".to_string(),
        category: "checked-candidate".to_string(),
        message: None,
        lean_proof: None,
        lean_theorem: None,
        preuse_term: None,
        ngraph_cert_steps: None,
        scoped_cert_steps: Some(steps),
        prune_unreachable: Some(false),
        optimized_wire: None,
        wire_steps: None,
        cost_summary: Some(CostSummary {
            orig_alloc_cost: 0,
            opt_alloc_cost: 0,
            orig_step_cost: orig_nodes as u64,
            opt_step_cost: orig_nodes as u64,
            orig_nodes,
            opt_nodes: orig_nodes,
            orig_depth: orig_nodes,
            opt_depth: orig_nodes,
            orig_model_cost,
            opt_model_cost: orig_model_cost,
        }),
        babble_result: None,
        stats: ProducerStats {
            iterations: 1,
            enodes,
            elapsed_ms: start.elapsed().as_millis() as u64,
            rules_used,
        },
    }
}

pub fn handle(req: &NgraphOptRequest) -> Response {
    let start = Instant::now();
    if req.profile != "ngraph-i64/0" {
        return Response::unsupported(
            "outside-profile",
            format!(
                "profile `{}` is outside EGG-P2 (IEEE-754 F32 ring rewrites are forbidden)",
                req.profile
            ),
        );
    }
    let mut has_guard = false;
    for node in &req.nodes {
        match node {
            NgraphNode::F32Op { name } => {
                return Response::unsupported(
                    "outside-profile",
                    format!("F32 op `{name}` is forbidden under EGG-P2"),
                );
            }
            NgraphNode::I64Div { .. } => {
                return Response::unsupported(
                    "outside-profile",
                    "trapping division `i64.div` is outside total EGG-P2 (refuses mul_zero erasure)",
                );
            }
            NgraphNode::GuardExact { .. } => has_guard = true,
            _ => {}
        }
    }
    if has_guard || !req.input_facts.is_empty() {
        return handle_scoped(req, start);
    }

    let (orig_live, orig_model_cost, _) = dag_cost(&req.nodes, &req.outputs, req.cost_model);
    let mut nodes = req.nodes.clone();
    let mut outputs = req.outputs.clone();
    let mut steps: Vec<AlgebraCertStep> = Vec::new();
    let mut rules_used = BTreeSet::new();
    let mut total_enodes = 0usize;
    let mut iterations = 0usize;

    for _ in 0..req.budgets.max_iterations {
        if steps.len() >= req.budgets.max_steps {
            break;
        }
        let mut egraph = EGraph::default();
        if let Err(err) = egraph.parse_and_run_program(None, ALGEBRA_DATALOG_PROGRAM) {
            return Response::unknown(
                "producer-internal",
                format!("egglog algebra prelude failed: {err}"),
                ProducerStats::default(),
            );
        }
        let live = live_mask(&nodes, &outputs);
        let mut facts = String::new();
        for (idx, node) in nodes.iter().enumerate() {
            if !live[idx] {
                continue;
            }
            match *node {
                NgraphNode::Input { slot } => {
                    facts.push_str(&format!("(NodeInput {idx} {slot})\n"))
                }
                NgraphNode::Const { value } => {
                    facts.push_str(&format!("(NodeConst {idx} {value})\n"))
                }
                NgraphNode::I64Add { a, b } => {
                    facts.push_str(&format!("(NodeAdd {idx} {a} {b})\n"))
                }
                NgraphNode::I64Sub { a, b } => {
                    facts.push_str(&format!("(NodeSub {idx} {a} {b})\n"))
                }
                NgraphNode::I64Mul { a, b } => {
                    facts.push_str(&format!("(NodeMul {idx} {a} {b})\n"))
                }
                NgraphNode::I64Eq { a, b } => facts.push_str(&format!("(NodeEq {idx} {a} {b})\n")),
                _ => {}
            }
        }
        facts.push_str("(run 1)\n(print-function Candidate 512)\n");
        let run_out = match egraph.parse_and_run_program(None, &facts) {
            Ok(o) => o,
            Err(err) => {
                return Response::unknown(
                    "producer-internal",
                    format!("egglog algebra run failed: {err}"),
                    ProducerStats {
                        iterations,
                        enodes: total_enodes,
                        elapsed_ms: start.elapsed().as_millis() as u64,
                        rules_used: rules_used.into_iter().collect(),
                    },
                );
            }
        };
        iterations += 1;
        let iter_enodes = count_enodes(&mut egraph);
        total_enodes = total_enodes.max(iter_enodes);
        if total_enodes > req.budgets.max_enodes {
            return Response::unknown(
                "producer-exhausted",
                format!(
                    "egglog enode cap exceeded ({total_enodes} > {})",
                    req.budgets.max_enodes
                ),
                ProducerStats {
                    iterations,
                    enodes: total_enodes,
                    elapsed_ms: start.elapsed().as_millis() as u64,
                    rules_used: rules_used.into_iter().collect(),
                },
            );
        }

        // Collect all egglog-discovered Datalog candidates
        let mut cands: Vec<(u64, u32, u32, u32, u32, i64, i64)> = Vec::new();
        for out in run_out {
            if let CommandOutput::PrintFunction(_, dag, pairs, _) = out {
                for (key_id, _) in pairs {
                    if let Term::App(_, args) = dag.get(key_id) {
                        if args.len() == 7 {
                            let ints: Option<Vec<i64>> = args
                                .iter()
                                .map(|tid| match dag.get(*tid) {
                                    Term::Lit(Literal::Int(v)) => Some(*v),
                                    _ => None,
                                })
                                .collect();
                            if let Some(v) = ints {
                                cands.push((
                                    v[0] as u64,
                                    v[1] as u32,
                                    v[2] as u32,
                                    v[3] as u32,
                                    v[4] as u32,
                                    v[5],
                                    v[6],
                                ));
                            }
                        }
                    }
                }
            }
        }
        // Deterministic priority: CSE(15) & folds(0,3,4,8,9,10) & neutrals(1,2,5,6,7)
        // before cost-model strength reduction(13,14) and canonicalizing comm(11,12).
        cands.sort_by_key(|c| {
            let prio = match c.0 {
                15 => 0,
                0 | 3 | 4 | 8 | 9 | 10 => 1,
                1 | 2 | 5 | 6 | 7 => 2,
                13 => {
                    if req.cost_model == CostModel::U32Pair || req.cost_model == CostModel::Belt {
                        3
                    } else {
                        9
                    }
                }
                14 => 9, // only fire AddSelfToMulTwo if explicitly cheaper (never in u32-pair)
                11 | 12 => 4,
                _ => 10,
            };
            (prio, c.1, c.0, c.4)
        });

        let mut applied_any = false;
        let (_, cur_model_cost, _) = dag_cost(&nodes, &outputs, req.cost_model);

        for (tok, node_id, op0, op1, aux, b0, b1) in cands {
            // Skip strength reductions that increase model cost (monotone cost guard)
            if tok == 13 && req.cost_model == CostModel::Nodes {
                continue;
            }
            if tok == 14 {
                continue;
            }
            // Apply tentatively on clone to enforce strict monotone DAG cost for non-canonical rules
            let mut trial_nodes = nodes.clone();
            let mut trial_outputs = outputs.clone();
            let b0u = b0.cast_unsigned();
            let b1u = b1.cast_unsigned();
            let mut claimed = 0u64;
            match tok {
                0 => {
                    claimed = b0u.wrapping_add(b1u);
                    trial_nodes[node_id as usize] = NgraphNode::Const {
                        value: claimed.cast_signed(),
                    };
                }
                3 => {
                    claimed = b0u.wrapping_sub(b1u);
                    trial_nodes[node_id as usize] = NgraphNode::Const {
                        value: claimed.cast_signed(),
                    };
                }
                4 => {
                    claimed = b0u.wrapping_mul(b1u);
                    trial_nodes[node_id as usize] = NgraphNode::Const {
                        value: claimed.cast_signed(),
                    };
                }
                8 | 9 | 10 => {
                    claimed = 0;
                    trial_nodes[node_id as usize] = NgraphNode::Const { value: 0 };
                }
                1 | 7 => rewire_nodes(&mut trial_nodes, &mut trial_outputs, node_id, op1),
                2 | 5 | 6 => rewire_nodes(&mut trial_nodes, &mut trial_outputs, node_id, op0),
                11 => {
                    trial_nodes[node_id as usize] = NgraphNode::I64Add { a: op1, b: op0 };
                }
                12 => {
                    trial_nodes[node_id as usize] = NgraphNode::I64Mul { a: op1, b: op0 };
                }
                13 => {
                    trial_nodes[node_id as usize] = NgraphNode::I64Add { a: op0, b: op0 };
                }
                15 => rewire_nodes(&mut trial_nodes, &mut trial_outputs, node_id, aux),
                _ => continue,
            }
            let (_, next_model_cost, _) = dag_cost(&trial_nodes, &trial_outputs, req.cost_model);
            // Monotone cost policy: never allow a step that increases model cost
            if next_model_cost > cur_model_cost {
                continue;
            }
            nodes = trial_nodes;
            outputs = trial_outputs;
            rules_used.insert(rule_name(tok).to_string());
            steps.push(AlgebraCertStep {
                rule_token: tok,
                rule_name: rule_name(tok).to_string(),
                node: node_id,
                operands: [op0, op1],
                aux,
                first_bits: b0u,
                second_bits: b1u,
                claimed,
            });
            applied_any = true;
            break;
        }
        if !applied_any {
            break;
        }
    }

    let (opt_live, opt_model_cost, _) = dag_cost(&nodes, &outputs, req.cost_model);
    let should_prune = opt_live < req.nodes.len();
    Response {
        schema: "noble-egglog-worker/v1".to_string(),
        status: "ok".to_string(),
        category: "checked-candidate".to_string(),
        message: None,
        lean_proof: None,
        lean_theorem: None,
        preuse_term: None,
        ngraph_cert_steps: Some(steps),
        scoped_cert_steps: None,
        prune_unreachable: Some(should_prune),
        optimized_wire: None,
        wire_steps: None,
        cost_summary: Some(CostSummary {
            orig_alloc_cost: 0,
            opt_alloc_cost: 0,
            orig_step_cost: orig_live as u64,
            opt_step_cost: opt_live as u64,
            orig_nodes: orig_live,
            opt_nodes: opt_live,
            orig_depth: orig_live,
            opt_depth: opt_live,
            orig_model_cost,
            opt_model_cost,
        }),
        babble_result: None,
        stats: ProducerStats {
            iterations,
            enodes: total_enodes,
            elapsed_ms: start.elapsed().as_millis() as u64,
            rules_used: rules_used.into_iter().collect(),
        },
    }
}
