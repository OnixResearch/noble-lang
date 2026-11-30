use std::collections::BTreeSet;
use std::time::Instant;

use egglog::{CommandOutput, EGraph};

use crate::protocol::{CostSummary, ProducerStats, Response, WireExpr, WireOptRequest};

/// Computes `(alloc_cost, step_cost, nodes, compose_depth)` for monotone quota checks (`EGG-CASE-08`).
fn wire_metrics(expr: &WireExpr) -> (u64, u64, usize, usize) {
    match expr {
        WireExpr::Id => (0, 0, 1, 0),
        WireExpr::Swap => (0, 1, 1, 0),
        WireExpr::Dup { .. } => (1, 1, 1, 0),
        WireExpr::Drop { .. } => (0, 1, 1, 0),
        WireExpr::Atom {
            alloc_cost,
            step_cost,
            ..
        } => (*alloc_cost, *step_cost, 1, 0),
        WireExpr::Dip { body } => {
            let (a, s, n, d) = wire_metrics(body);
            (a + 1, s + 2, n + 1, d + 1)
        }
        WireExpr::Compose { left, right } => {
            let (al, sl, nl, dl) = wire_metrics(left);
            let (ar, sr, nr, dr) = wire_metrics(right);
            // Each runtime `compose` node allocates a composition cell (1 unit) and adds 1 step + depth
            (al + ar + 1, sl + sr + 1, nl + nr + 1, dl.max(dr) + 1)
        }
        WireExpr::Reflect { body } => {
            let (a, s, n, d) = wire_metrics(body);
            (a + 1, s + 1, n + 1, d + 1)
        }
    }
}

/// Datalog safety analysis run inside `egglog 3.0.0`:
/// Computes `ReflectEscapes`, `HasEffect`, `Trapping`, and `NonData` over every node id.
const WIRE_SAFETY_DATALOG: &str = r#"
(relation NodeKind (i64 String))
(relation Child1 (i64 i64))
(relation Child2 (i64 i64 i64))
(relation RawReflect (i64))
(relation RawEffect (i64))
(relation RawTrapping (i64))
(relation RawNonData (i64))

; Derived safety closures
(relation ReflectEscapes (i64))
(relation HasEffect (i64))
(relation Trapping (i64))
(relation NonData (i64))
(relation UnsafeForRewrite (i64))

; Any node under a Reflect boundary is frozen (`reflect` observes exact recipe AST shape!)
(rule ((RawReflect n)) ((ReflectEscapes n)))
(rule ((ReflectEscapes p) (Child1 p c)) ((ReflectEscapes c)))
(rule ((ReflectEscapes p) (Child2 p l r)) ((ReflectEscapes l) (ReflectEscapes r)))

; Bottom-up effect, trap, and non-Data (linear Resource/LiveRef) propagation
(rule ((RawEffect n)) ((HasEffect n)))
(rule ((HasEffect c) (Child1 p c)) ((HasEffect p)))
(rule ((HasEffect l) (Child2 p l r)) ((HasEffect p)))
(rule ((HasEffect r) (Child2 p l r)) ((HasEffect p)))

(rule ((RawTrapping n)) ((Trapping n)))
(rule ((Trapping c) (Child1 p c)) ((Trapping p)))
(rule ((Trapping l) (Child2 p l r)) ((Trapping p)))
(rule ((Trapping r) (Child2 p l r)) ((Trapping p)))

(rule ((RawNonData n)) ((NonData n)))
(rule ((NonData c) (Child1 p c)) ((NonData p)))
(rule ((NonData l) (Child2 p l r)) ((NonData p)))
(rule ((NonData r) (Child2 p l r)) ((NonData p)))

(rule ((ReflectEscapes n)) ((UnsafeForRewrite n)))
(rule ((HasEffect n)) ((UnsafeForRewrite n)))
(rule ((Trapping n)) ((UnsafeForRewrite n)))
"#;

struct IndexedTree {
    facts: String,
    next_id: usize,
}

impl IndexedTree {
    fn new() -> Self {
        Self {
            facts: String::new(),
            next_id: 0,
        }
    }

    fn emit(&mut self, expr: &WireExpr) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        match expr {
            WireExpr::Id => self.facts.push_str(&format!("(NodeKind {id} \"id\")\n")),
            WireExpr::Swap => self.facts.push_str(&format!("(NodeKind {id} \"swap\")\n")),
            WireExpr::Dup { is_data } => {
                self.facts.push_str(&format!("(NodeKind {id} \"dup\")\n"));
                if !is_data {
                    self.facts.push_str(&format!("(RawNonData {id})\n"));
                }
            }
            WireExpr::Drop { is_data } => {
                self.facts.push_str(&format!("(NodeKind {id} \"drop\")\n"));
                if !is_data {
                    self.facts.push_str(&format!("(RawNonData {id})\n"));
                }
            }
            WireExpr::Atom {
                has_effect,
                trapping,
                is_data,
                ..
            } => {
                self.facts.push_str(&format!("(NodeKind {id} \"atom\")\n"));
                if *has_effect {
                    self.facts.push_str(&format!("(RawEffect {id})\n"));
                }
                if *trapping {
                    self.facts.push_str(&format!("(RawTrapping {id})\n"));
                }
                if !is_data {
                    self.facts.push_str(&format!("(RawNonData {id})\n"));
                }
            }
            WireExpr::Dip { body } => {
                let c = self.emit(body);
                self.facts.push_str(&format!("(NodeKind {id} \"dip\")\n"));
                self.facts.push_str(&format!("(Child1 {id} {c})\n"));
            }
            WireExpr::Compose { left, right } => {
                let l = self.emit(left);
                let r = self.emit(right);
                self.facts
                    .push_str(&format!("(NodeKind {id} \"compose\")\n"));
                self.facts.push_str(&format!("(Child2 {id} {l} {r})\n"));
            }
            WireExpr::Reflect { body } => {
                let c = self.emit(body);
                self.facts
                    .push_str(&format!("(NodeKind {id} \"reflect\")\n"));
                self.facts.push_str(&format!("(Child1 {id} {c})\n"));
                self.facts.push_str(&format!("(RawReflect {id})\n"));
            }
        }
        id
    }
}

fn query_id_set(egraph: &mut EGraph, rel: &str) -> BTreeSet<usize> {
    let mut set = BTreeSet::new();
    if let Ok(outputs) = egraph.parse_and_run_program(None, &format!("(print-function {rel} 4096)"))
    {
        for out in outputs {
            if let CommandOutput::PrintFunction(_, dag, pairs, _) = out {
                for (key_id, _) in pairs {
                    if let egglog::Term::App(_, args) = dag.get(key_id) {
                        if let Some(first) = args.first() {
                            if let egglog::Term::Lit(egglog::ast::Literal::Int(v)) = dag.get(*first)
                            {
                                set.insert(*v as usize);
                            }
                        }
                    }
                }
            }
        }
    }
    set
}

fn flatten_compose(expr: WireExpr, out: &mut Vec<WireExpr>) {
    match expr {
        WireExpr::Compose { left, right } => {
            flatten_compose(*left, out);
            flatten_compose(*right, out);
        }
        other => out.push(other),
    }
}

/// Builds a balanced binary `Compose` tree from a flat sequence, collapsing depth from
/// `O(k)` to `O(log2 k)` (preventing O11-2's 63-composition `recipe leaves` / depth exhaustion!).
fn build_balanced(items: &[WireExpr]) -> WireExpr {
    match items.len() {
        0 => WireExpr::Id,
        1 => items[0].clone(),
        n => {
            let mid = n / 2;
            WireExpr::Compose {
                left: Box::new(build_balanced(&items[..mid])),
                right: Box::new(build_balanced(&items[mid..])),
            }
        }
    }
}

fn optimize_node(
    expr: &WireExpr,
    cursor: &mut usize,
    unsafe_ids: &BTreeSet<usize>,
    non_data_ids: &BTreeSet<usize>,
    steps: &mut Vec<String>,
) -> WireExpr {
    let id = *cursor;
    *cursor += 1;
    let is_unsafe = unsafe_ids.contains(&id);

    match expr {
        WireExpr::Id
        | WireExpr::Swap
        | WireExpr::Dup { .. }
        | WireExpr::Drop { .. }
        | WireExpr::Atom { .. } => expr.clone(),
        WireExpr::Reflect { body } => {
            // Advance cursor through body without rewriting anything inside `Reflect`!
            let frozen = optimize_node(body, cursor, unsafe_ids, non_data_ids, steps);
            WireExpr::Reflect {
                body: Box::new(frozen),
            }
        }
        WireExpr::Dip { body } => {
            let opt_body = optimize_node(body, cursor, unsafe_ids, non_data_ids, steps);
            if !is_unsafe && matches!(opt_body, WireExpr::Id) {
                steps.push("wire_dip_id".to_string());
                return WireExpr::Id;
            }
            WireExpr::Dip {
                body: Box::new(opt_body),
            }
        }
        WireExpr::Compose { left, right } => {
            let opt_l = optimize_node(left, cursor, unsafe_ids, non_data_ids, steps);
            let opt_r = optimize_node(right, cursor, unsafe_ids, non_data_ids, steps);
            if is_unsafe {
                // Frozen by Datalog `ReflectEscapes`, `HasEffect`, or `Trapping`
                return WireExpr::Compose {
                    left: Box::new(opt_l),
                    right: Box::new(opt_r),
                };
            }
            // Collect pure compose spine and simplify adjacent peepholes
            let mut flat = Vec::new();
            flatten_compose(opt_l, &mut flat);
            flatten_compose(opt_r, &mut flat);

            let mut cleaned: Vec<WireExpr> = Vec::with_capacity(flat.len());
            for item in flat {
                if matches!(item, WireExpr::Id) {
                    steps.push("wire_compose_id".to_string());
                    continue;
                }
                if let Some(prev) = cleaned.last() {
                    // swap ; swap -> id
                    if matches!(prev, WireExpr::Swap) && matches!(item, WireExpr::Swap) {
                        cleaned.pop();
                        steps.push("wire_swap_swap".to_string());
                        continue;
                    }
                    // dup ; drop -> id ONLY when `is_data` (Datalog `NonData` absent!)
                    if !non_data_ids.contains(&id)
                        && matches!(prev, WireExpr::Dup { is_data: true })
                        && matches!(item, WireExpr::Drop { is_data: true })
                    {
                        cleaned.pop();
                        steps.push("wire_dup_drop_data".to_string());
                        continue;
                    }
                    // dip(f) ; dip(g) -> dip(compose(f, g))
                    if let (WireExpr::Dip { body: f }, WireExpr::Dip { body: g }) = (prev, &item) {
                        let fused = WireExpr::Dip {
                            body: Box::new(WireExpr::Compose {
                                left: f.clone(),
                                right: g.clone(),
                            }),
                        };
                        cleaned.pop();
                        cleaned.push(fused);
                        steps.push("wire_dip_fuse".to_string());
                        continue;
                    }
                }
                cleaned.push(item);
            }
            let balanced = build_balanced(&cleaned);
            let (_, _, _, orig_d) = wire_metrics(expr);
            let (_, _, _, new_d) = wire_metrics(&balanced);
            if new_d < orig_d {
                steps.push("wire_compose_rebalance".to_string());
            }
            balanced
        }
    }
}

pub fn handle(req: &WireOptRequest) -> Response {
    let start = Instant::now();
    let (orig_alloc, orig_step, orig_nodes, orig_depth) = wire_metrics(&req.expr);

    // Step 1: Run egglog 3.0.0 Datalog safety analysis (`ReflectEscapes`, `HasEffect`, `Trapping`, `NonData`)
    let mut egraph = EGraph::default();
    if let Err(err) = egraph.parse_and_run_program(None, WIRE_SAFETY_DATALOG) {
        return Response::unknown(
            "producer-internal",
            format!("egglog wire safety prelude failed: {err}"),
            ProducerStats::default(),
        );
    }
    let mut idx_tree = IndexedTree::new();
    let _root = idx_tree.emit(&req.expr);
    let prog = format!(
        "{}(run {})\n",
        idx_tree.facts,
        req.budgets.max_iterations.max(4)
    );
    if let Err(err) = egraph.parse_and_run_program(None, &prog) {
        return Response::unknown(
            "producer-internal",
            format!("egglog wire safety run failed: {err}"),
            ProducerStats::default(),
        );
    }
    let unsafe_ids = query_id_set(&mut egraph, "UnsafeForRewrite");
    let non_data_ids = query_id_set(&mut egraph, "NonData");
    let enodes = match egraph.parse_and_run_program(None, "(print-size)") {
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
    };

    // Step 2: Apply safety-gated rewrites
    let mut cursor = 0usize;
    let mut steps = Vec::new();
    let candidate = optimize_node(
        &req.expr,
        &mut cursor,
        &unsafe_ids,
        &non_data_ids,
        &mut steps,
    );

    // Step 3: Enforce strict monotone `(alloc_cost, step_cost)` quota policy (`EGG-CASE-08`)
    let (opt_alloc, opt_step, opt_nodes, opt_depth) = wire_metrics(&candidate);
    let (final_expr, final_steps, f_alloc, f_step, f_nodes, f_depth) =
        if opt_alloc <= orig_alloc && opt_step <= orig_step {
            (candidate, steps, opt_alloc, opt_step, opt_nodes, opt_depth)
        } else {
            (
                req.expr.clone(),
                vec!["monotone-cost-rejected".to_string()],
                orig_alloc,
                orig_step,
                orig_nodes,
                orig_depth,
            )
        };

    let rules_used = final_steps
        .iter()
        .cloned()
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
        scoped_cert_steps: None,
        prune_unreachable: None,
        optimized_wire: Some(final_expr),
        wire_steps: Some(final_steps),
        cost_summary: Some(CostSummary {
            orig_alloc_cost: orig_alloc,
            opt_alloc_cost: f_alloc,
            orig_step_cost: orig_step,
            opt_step_cost: f_step,
            orig_nodes,
            opt_nodes: f_nodes,
            orig_depth,
            opt_depth: f_depth,
            orig_model_cost: orig_step + orig_alloc,
            opt_model_cost: f_step + f_alloc,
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
