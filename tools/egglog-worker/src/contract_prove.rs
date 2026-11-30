use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use crate::egg_p1::{
    check_expr_profile, emit_needed_datalog_helpers, expr_to_lean, prove_goal_to_lean,
};
use crate::protocol::{ContractProveRequest, Expr, Hypothesis, ProducerStats, ProofGoal, Response};

#[derive(Clone, Debug)]
enum StackOp {
    LitI64(i64),
    Word(u32),
}

#[derive(Clone, Debug)]
enum ParsedTerm {
    Bool(bool),
    I64(i64),
    Input(usize),
    Output(usize),
    Param(usize),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Eq(usize, usize),
    Lt(usize, usize),
    Le(usize, usize),
    And(usize, usize),
}

struct ParsedObligation {
    node_names: Vec<String>,
    ops: Vec<StackOp>,
    num_inputs: usize,
    num_outputs: usize,
    num_params: usize,
    expr_names: Vec<String>,
    exprs: BTreeMap<usize, ParsedTerm>,
    precondition: usize,
    postcondition: usize,
}

fn parse_ty_list(rhs: &str) -> Result<usize, String> {
    let trimmed = rhs.trim();
    if trimmed == "[]" {
        return Ok(0);
    }
    let inner = trimmed
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("malformed Ty list `{trimmed}`"))?;
    let mut count = 0usize;
    for part in inner.split(',') {
        let tok = part.trim();
        if tok.is_empty() {
            continue;
        }
        if tok != ".i64" {
            return Err(format!(
                "non-I64 contract type `{tok}` is outside EGG-P1 contract-prove profile"
            ));
        }
        count += 1;
    }
    Ok(count)
}

fn parse_expr_ref(tok: &str) -> Result<usize, String> {
    tok.trim()
        .strip_prefix("expression_")
        .ok_or_else(|| format!("expected expression_N, got `{tok}`"))?
        .parse::<usize>()
        .map_err(|_| format!("invalid expression index `{tok}`"))
}

fn parse_int_parens(s: &str) -> Result<i64, String> {
    let t = s.trim();
    let stripped = t
        .strip_prefix('(')
        .and_then(|x| x.strip_suffix(')'))
        .unwrap_or(t)
        .trim();
    stripped
        .parse::<i64>()
        .map_err(|_| format!("invalid i64 literal `{t}`"))
}

fn parse_obligation(src: &str) -> Result<ParsedObligation, String> {
    let mut nodes: BTreeMap<usize, StackOp> = BTreeMap::new();
    let mut node_names = Vec::new();
    let mut program_order: Vec<usize> = Vec::new();
    let mut num_inputs = None;
    let mut num_outputs = None;
    let mut num_params = None;
    let mut exprs: BTreeMap<usize, ParsedTerm> = BTreeMap::new();
    let mut expr_names = Vec::new();
    let mut precondition = None;
    let mut postcondition = None;

    for raw_line in src.lines() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix("def node_") {
            let (idx_s, rhs) = rest
                .split_once(": Op :=")
                .ok_or_else(|| format!("malformed node def `{line}`"))?;
            let idx: usize = idx_s
                .trim()
                .parse()
                .map_err(|_| format!("invalid node index `{idx_s}`"))?;
            node_names.push(format!("MC1Obligation.node_{idx}"));
            let rhs = rhs.trim();
            let op = if let Some(w) = rhs.strip_prefix(".word ") {
                let code: u32 = w
                    .trim()
                    .parse()
                    .map_err(|_| format!("invalid word code `{w}`"))?;
                if !matches!(code, 0 | 1 | 2 | 4 | 5 | 6) {
                    return Err(format!(
                        "stack word `.word {code}` is outside EGG-P1 straight-line I64 profile"
                    ));
                }
                StackOp::Word(code)
            } else if let Some(lit_rest) = rhs.strip_prefix(".lit (.i64 (BitVec.ofInt 64 ") {
                let inner = lit_rest
                    .strip_suffix("))")
                    .ok_or_else(|| format!("malformed i64 literal op `{rhs}`"))?;
                StackOp::LitI64(parse_int_parens(inner)?)
            } else {
                return Err(format!(
                    "program op `{rhs}` is outside EGG-P1 straight-line I64 profile"
                ));
            };
            nodes.insert(idx, op);
        } else if let Some(rest) = line.strip_prefix("def program : List Op :=") {
            let inner = rest
                .trim()
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| format!("malformed program list `{rest}`"))?;
            for part in inner.split(',') {
                let tok = part.trim();
                if tok.is_empty() {
                    continue;
                }
                let idx: usize = tok
                    .strip_prefix("node_")
                    .ok_or_else(|| format!("unexpected program item `{tok}`"))?
                    .parse()
                    .map_err(|_| format!("invalid program node index `{tok}`"))?;
                program_order.push(idx);
            }
        } else if let Some(rest) = line.strip_prefix("def inputTypes : List Ty :=") {
            num_inputs = Some(parse_ty_list(rest)?);
        } else if let Some(rest) = line.strip_prefix("def outputTypes : List Ty :=") {
            num_outputs = Some(parse_ty_list(rest)?);
        } else if let Some(rest) = line.strip_prefix("def paramTypes : List Ty :=") {
            num_params = Some(parse_ty_list(rest)?);
        } else if let Some(rest) = line.strip_prefix("def expression_") {
            let (idx_s, rhs) = rest
                .split_once(": Term :=")
                .ok_or_else(|| format!("malformed expression def `{line}`"))?;
            let idx: usize = idx_s
                .trim()
                .parse()
                .map_err(|_| format!("invalid expression index `{idx_s}`"))?;
            expr_names.push(format!("MC1Obligation.expression_{idx}"));
            let rhs = rhs.trim();
            let term = if rhs == ".bool true" {
                ParsedTerm::Bool(true)
            } else if rhs == ".bool false" {
                ParsedTerm::Bool(false)
            } else if let Some(v) = rhs.strip_prefix(".i64 ") {
                ParsedTerm::I64(parse_int_parens(v)?)
            } else if let Some(v) = rhs.strip_prefix(".input ") {
                ParsedTerm::Input(
                    v.trim()
                        .parse()
                        .map_err(|_| format!("invalid input idx `{v}`"))?,
                )
            } else if let Some(v) = rhs.strip_prefix(".output ") {
                ParsedTerm::Output(
                    v.trim()
                        .parse()
                        .map_err(|_| format!("invalid output idx `{v}`"))?,
                )
            } else if let Some(v) = rhs.strip_prefix(".param ") {
                ParsedTerm::Param(
                    v.trim()
                        .parse()
                        .map_err(|_| format!("invalid param idx `{v}`"))?,
                )
            } else if let Some(args) = rhs.strip_prefix(".add ") {
                let (a, b) = args
                    .split_once(' ')
                    .ok_or_else(|| format!("malformed .add `{rhs}`"))?;
                ParsedTerm::Add(parse_expr_ref(a)?, parse_expr_ref(b)?)
            } else if let Some(args) = rhs.strip_prefix(".sub ") {
                let (a, b) = args
                    .split_once(' ')
                    .ok_or_else(|| format!("malformed .sub `{rhs}`"))?;
                ParsedTerm::Sub(parse_expr_ref(a)?, parse_expr_ref(b)?)
            } else if let Some(args) = rhs.strip_prefix(".mul ") {
                let (a, b) = args
                    .split_once(' ')
                    .ok_or_else(|| format!("malformed .mul `{rhs}`"))?;
                ParsedTerm::Mul(parse_expr_ref(a)?, parse_expr_ref(b)?)
            } else if let Some(args) = rhs.strip_prefix(".eq ") {
                let (a, b) = args
                    .split_once(' ')
                    .ok_or_else(|| format!("malformed .eq `{rhs}`"))?;
                ParsedTerm::Eq(parse_expr_ref(a)?, parse_expr_ref(b)?)
            } else if let Some(args) = rhs.strip_prefix(".lt ") {
                let (a, b) = args
                    .split_once(' ')
                    .ok_or_else(|| format!("malformed .lt `{rhs}`"))?;
                ParsedTerm::Lt(parse_expr_ref(a)?, parse_expr_ref(b)?)
            } else if let Some(args) = rhs.strip_prefix(".le ") {
                let (a, b) = args
                    .split_once(' ')
                    .ok_or_else(|| format!("malformed .le `{rhs}`"))?;
                ParsedTerm::Le(parse_expr_ref(a)?, parse_expr_ref(b)?)
            } else if let Some(args) = rhs.strip_prefix(".and ") {
                let (a, b) = args
                    .split_once(' ')
                    .ok_or_else(|| format!("malformed .and `{rhs}`"))?;
                ParsedTerm::And(parse_expr_ref(a)?, parse_expr_ref(b)?)
            } else {
                return Err(format!(
                    "contract term `{rhs}` is outside EGG-P1 contract-prove profile"
                ));
            };
            exprs.insert(idx, term);
        } else if let Some(rest) = line.strip_prefix("def precondition : Term :=") {
            precondition = Some(parse_expr_ref(rest)?);
        } else if let Some(rest) = line.strip_prefix("def postcondition : Term :=") {
            postcondition = Some(parse_expr_ref(rest)?);
        }
    }

    let mut ops = Vec::with_capacity(program_order.len());
    for idx in program_order {
        let op = nodes
            .get(&idx)
            .ok_or_else(|| format!("missing node_{idx} definition"))?;
        ops.push(op.clone());
    }

    Ok(ParsedObligation {
        node_names,
        ops,
        num_inputs: num_inputs.ok_or_else(|| "missing inputTypes".to_string())?,
        num_outputs: num_outputs.ok_or_else(|| "missing outputTypes".to_string())?,
        num_params: num_params.ok_or_else(|| "missing paramTypes".to_string())?,
        expr_names,
        exprs,
        precondition: precondition.ok_or_else(|| "missing precondition".to_string())?,
        postcondition: postcondition.ok_or_else(|| "missing postcondition".to_string())?,
    })
}

fn sym_exec(ops: &[StackOp], num_inputs: usize) -> Result<Vec<Expr>, String> {
    let mut stack: Vec<Expr> = (0..num_inputs)
        .map(|i| Expr::Var {
            name: format!("x{i}"),
        })
        .collect();
    for op in ops {
        match op {
            StackOp::LitI64(v) => stack.push(Expr::Lit { value: *v }),
            StackOp::Word(0) => {
                let top = stack
                    .last()
                    .cloned()
                    .ok_or_else(|| "dup on empty stack".to_string())?;
                stack.push(top);
            }
            StackOp::Word(1) => {
                stack
                    .pop()
                    .ok_or_else(|| "drop on empty stack".to_string())?;
            }
            StackOp::Word(2) => {
                let n = stack.len();
                if n < 2 {
                    return Err("swap needs 2 stack items".to_string());
                }
                stack.swap(n - 1, n - 2);
            }
            StackOp::Word(4) => {
                let b = stack.pop().ok_or_else(|| "add underflow".to_string())?;
                let a = stack.pop().ok_or_else(|| "add underflow".to_string())?;
                stack.push(Expr::Add {
                    left: Box::new(a),
                    right: Box::new(b),
                });
            }
            StackOp::Word(5) => {
                let b = stack.pop().ok_or_else(|| "sub underflow".to_string())?;
                let a = stack.pop().ok_or_else(|| "sub underflow".to_string())?;
                stack.push(Expr::Sub {
                    left: Box::new(a),
                    right: Box::new(b),
                });
            }
            StackOp::Word(6) => {
                let b = stack.pop().ok_or_else(|| "mul underflow".to_string())?;
                let a = stack.pop().ok_or_else(|| "mul underflow".to_string())?;
                stack.push(Expr::Mul {
                    left: Box::new(a),
                    right: Box::new(b),
                });
            }
            StackOp::Word(other) => {
                return Err(format!("unsupported word `.word {other}`"));
            }
        }
    }
    Ok(stack)
}

fn term_to_expr(
    id: usize,
    exprs: &BTreeMap<usize, ParsedTerm>,
    sym_outputs: Option<&[Expr]>,
) -> Result<Expr, String> {
    let term = exprs
        .get(&id)
        .ok_or_else(|| format!("missing expression_{id}"))?;
    match term {
        ParsedTerm::I64(v) => Ok(Expr::Lit { value: *v }),
        ParsedTerm::Input(i) => Ok(Expr::Var {
            name: format!("x{i}"),
        }),
        ParsedTerm::Param(i) => Ok(Expr::Var {
            name: format!("p{i}"),
        }),
        ParsedTerm::Output(i) => {
            let outs = sym_outputs
                .ok_or_else(|| "output reference in precondition is invalid".to_string())?;
            outs.get(*i)
                .cloned()
                .ok_or_else(|| format!("output index {i} out of bounds"))
        }
        ParsedTerm::Add(a, b) => Ok(Expr::Add {
            left: Box::new(term_to_expr(*a, exprs, sym_outputs)?),
            right: Box::new(term_to_expr(*b, exprs, sym_outputs)?),
        }),
        ParsedTerm::Sub(a, b) => Ok(Expr::Sub {
            left: Box::new(term_to_expr(*a, exprs, sym_outputs)?),
            right: Box::new(term_to_expr(*b, exprs, sym_outputs)?),
        }),
        ParsedTerm::Mul(a, b) => Ok(Expr::Mul {
            left: Box::new(term_to_expr(*a, exprs, sym_outputs)?),
            right: Box::new(term_to_expr(*b, exprs, sym_outputs)?),
        }),
        other => Err(format!("expected I64 arithmetic term, found `{other:?}`")),
    }
}

/// Tree shape of a boolean `And` expression so we can destructure `hpre` and construct `hpost`
/// with exact Lean `And.left` / `And.right` / `And.intro` projections!
#[derive(Clone, Debug)]
enum PropTree<T> {
    True,
    Atom(T),
    And(Box<PropTree<T>>, Box<PropTree<T>>),
}

fn extract_pre_tree(
    id: usize,
    exprs: &BTreeMap<usize, ParsedTerm>,
    path: &str,
    hyps: &mut Vec<(String, Hypothesis, String)>,
) -> Result<bool, String> {
    let term = exprs
        .get(&id)
        .ok_or_else(|| format!("missing expression_{id}"))?;
    match term {
        ParsedTerm::Bool(true) => Ok(false),
        ParsedTerm::Bool(false) => Ok(true), // vacuous
        ParsedTerm::And(a, b) => {
            let va = extract_pre_tree(*a, exprs, &format!("{path}.1"), hyps)?;
            let vb = extract_pre_tree(*b, exprs, &format!("{path}.2"), hyps)?;
            Ok(va || vb)
        }
        ParsedTerm::Eq(a, b) => {
            let lhs = term_to_expr(*a, exprs, None)?;
            let rhs = term_to_expr(*b, exprs, None)?;
            let name = format!("hpre_{}", hyps.len());
            hyps.push((
                name.clone(),
                Hypothesis::Eq { name, lhs, rhs },
                path.to_string(),
            ));
            Ok(false)
        }
        ParsedTerm::Lt(a, b) => {
            let lhs = term_to_expr(*a, exprs, None)?;
            let rhs = term_to_expr(*b, exprs, None)?;
            let name = format!("hpre_{}", hyps.len());
            hyps.push((
                name.clone(),
                Hypothesis::Lt { name, lhs, rhs },
                path.to_string(),
            ));
            Ok(false)
        }
        ParsedTerm::Le(a, b) => {
            let lhs = term_to_expr(*a, exprs, None)?;
            let rhs = term_to_expr(*b, exprs, None)?;
            let name = format!("hpre_{}", hyps.len());
            hyps.push((
                name.clone(),
                Hypothesis::Le { name, lhs, rhs },
                path.to_string(),
            ));
            Ok(false)
        }
        other => Err(format!(
            "precondition form `{other:?}` is outside EGG-P1 contract-prove profile"
        )),
    }
}

fn extract_post_tree(
    id: usize,
    exprs: &BTreeMap<usize, ParsedTerm>,
    sym_outputs: &[Expr],
) -> Result<PropTree<ProofGoal>, String> {
    let term = exprs
        .get(&id)
        .ok_or_else(|| format!("missing expression_{id}"))?;
    match term {
        ParsedTerm::Bool(true) => Ok(PropTree::True),
        ParsedTerm::And(a, b) => Ok(PropTree::And(
            Box::new(extract_post_tree(*a, exprs, sym_outputs)?),
            Box::new(extract_post_tree(*b, exprs, sym_outputs)?),
        )),
        ParsedTerm::Eq(a, b) => Ok(PropTree::Atom(ProofGoal::Eq {
            lhs: term_to_expr(*a, exprs, Some(sym_outputs))?,
            rhs: term_to_expr(*b, exprs, Some(sym_outputs))?,
        })),
        ParsedTerm::Lt(a, b) => Ok(PropTree::Atom(ProofGoal::Lt {
            lhs: term_to_expr(*a, exprs, Some(sym_outputs))?,
            rhs: term_to_expr(*b, exprs, Some(sym_outputs))?,
        })),
        ParsedTerm::Le(a, b) => Ok(PropTree::Atom(ProofGoal::Le {
            lhs: term_to_expr(*a, exprs, Some(sym_outputs))?,
            rhs: term_to_expr(*b, exprs, Some(sym_outputs))?,
        })),
        other => Err(format!(
            "postcondition form `{other:?}` is outside EGG-P1 contract-prove profile"
        )),
    }
}

fn collect_goals<'a>(tree: &'a PropTree<ProofGoal>, out: &mut Vec<&'a ProofGoal>) {
    match tree {
        PropTree::True => {}
        PropTree::Atom(g) => out.push(g),
        PropTree::And(a, b) => {
            collect_goals(a, out);
            collect_goals(b, out);
        }
    }
}

fn build_post_bool_term(tree: &PropTree<ProofGoal>, idx: &mut usize, call_args: &str) -> String {
    match tree {
        PropTree::True => "rfl".to_string(),
        PropTree::Atom(goal) => {
            let cur = *idx;
            *idx += 1;
            let call = if call_args.is_empty() {
                format!("egg_conj_{cur}")
            } else {
                format!("(egg_conj_{cur} {call_args})")
            };
            match goal {
                ProofGoal::Eq { .. } => format!(
                    "(@decide_eq_true _ (Classical.propDecidable _) (congrArg Value.i64 {call}))"
                ),
                ProofGoal::Lt { .. } | ProofGoal::Le { .. } => {
                    format!("(decide_eq_true {call})")
                }
                _ => unreachable!(),
            }
        }
        PropTree::And(a, b) => {
            let sa = build_post_bool_term(a, idx, call_args);
            let sb = build_post_bool_term(b, idx, call_args);
            format!("((Bool.and_eq_true _ _).mpr ⟨{sa}, {sb}⟩)")
        }
    }
}

fn emit_pre_unpack(
    id: usize,
    exprs: &BTreeMap<usize, ParsedTerm>,
    cur_var: &str,
    out_lines: &mut Vec<String>,
    hyp_idx: &mut usize,
) -> Result<(), String> {
    let term = exprs
        .get(&id)
        .ok_or_else(|| format!("missing expression_{id}"))?;
    match term {
        ParsedTerm::Bool(true) | ParsedTerm::Bool(false) => Ok(()),
        ParsedTerm::And(a, b) => {
            let lv = format!("{cur_var}_l");
            let rv = format!("{cur_var}_r");
            out_lines.push(format!(
                "  have ⟨{lv}, {rv}⟩ := (Bool.and_eq_true _ _).mp {cur_var}\n"
            ));
            emit_pre_unpack(*a, exprs, &lv, out_lines, hyp_idx)?;
            emit_pre_unpack(*b, exprs, &rv, out_lines, hyp_idx)?;
            Ok(())
        }
        ParsedTerm::Eq(_, _) => {
            let i = *hyp_idx;
            *hyp_idx += 1;
            out_lines.push(format!(
                "  have hpre_{i} := Value.i64.inj (@of_decide_eq_true _ (Classical.propDecidable _) {cur_var})\n"
            ));
            Ok(())
        }
        ParsedTerm::Lt(_, _) | ParsedTerm::Le(_, _) => {
            let i = *hyp_idx;
            *hyp_idx += 1;
            out_lines.push(format!("  have hpre_{i} := of_decide_eq_true {cur_var}\n"));
            Ok(())
        }
        other => Err(format!("unexpected pre term `{other:?}`")),
    }
}

pub fn handle(req: &ContractProveRequest) -> Response {
    let start = Instant::now();
    let obl = match parse_obligation(&req.obligation_lean) {
        Ok(o) => o,
        Err(msg) => return Response::unsupported("outside-profile", msg),
    };
    let sym_outputs = match sym_exec(&obl.ops, obl.num_inputs) {
        Ok(s) => s,
        Err(msg) => return Response::unsupported("outside-profile", msg),
    };
    if sym_outputs.len() != obl.num_outputs {
        return Response::unsupported(
            "outside-profile",
            format!(
                "symbolic output arity {} does not match outputTypes {}",
                sym_outputs.len(),
                obl.num_outputs
            ),
        );
    }

    let mut pre_hyps = Vec::new();
    let is_vacuous = match extract_pre_tree(obl.precondition, &obl.exprs, "hpre", &mut pre_hyps) {
        Ok(v) => v,
        Err(msg) => return Response::unsupported("outside-profile", msg),
    };

    if is_vacuous {
        let lean_source = "import MC1Obligation\nopen NobleContracts\nnamespace MC1Proof\ntheorem proof : MC1Obligation.claim :=\n  fun _tail _before _params _hi _hp hpre => absurd hpre (holds_false _ _ _)\nend MC1Proof\n".to_string();
        return Response {
            schema: "noble-egglog-worker/v1".to_string(),
            status: "ok".to_string(),
            category: "checked-candidate".to_string(),
            message: None,
            lean_proof: Some("vacuous".to_string()),
            lean_theorem: Some(lean_source),
            preuse_term: None,
            ngraph_cert_steps: None,
            scoped_cert_steps: None,
            prune_unreachable: None,
            optimized_wire: None,
            wire_steps: None,
            cost_summary: None,
            babble_result: None,
            stats: ProducerStats {
                iterations: 0,
                enodes: 0,
                elapsed_ms: start.elapsed().as_millis() as u64,
                rules_used: vec!["vacuous_false_pre".to_string()],
            },
        };
    }

    let post_tree = match extract_post_tree(obl.postcondition, &obl.exprs, &sym_outputs) {
        Ok(t) => t,
        Err(msg) => return Response::unsupported("outside-profile", msg),
    };

    let mut goals = Vec::new();
    collect_goals(&post_tree, &mut goals);

    let hyps: Vec<Hypothesis> = pre_hyps.iter().map(|(_, h, _)| h.clone()).collect();
    for g in &goals {
        let exprs = match g {
            ProofGoal::Eq { lhs, rhs }
            | ProofGoal::Lt { lhs, rhs }
            | ProofGoal::Le { lhs, rhs } => vec![lhs, rhs],
            ProofGoal::InRange { expr, .. }
            | ProofGoal::IsBit { expr }
            | ProofGoal::OnGrid { expr, .. } => vec![expr],
        };
        for e in exprs {
            if let Err(msg) = check_expr_profile(e, "mc1") {
                return Response::unsupported("outside-profile", msg);
            }
        }
    }

    let mut conj_theorems = Vec::new();
    let mut any_datalog_helpers = false;
    let mut total_iters = 0usize;
    let mut max_enodes = 0usize;
    let mut all_rules = BTreeSet::new();

    // Build shared binders for each conjunct helper theorem
    let mut binders = String::new();
    for i in 0..obl.num_inputs {
        binders.push_str(&format!(" (x{i} : BitVec 64)"));
    }
    for i in 0..obl.num_params {
        binders.push_str(&format!(" (p{i} : BitVec 64)"));
    }
    for (hname, hyp, _) in &pre_hyps {
        match hyp {
            Hypothesis::Eq { lhs, rhs, .. } => {
                binders.push_str(&format!(
                    " ({hname} : {} = {})",
                    expr_to_lean(lhs),
                    expr_to_lean(rhs)
                ));
            }
            Hypothesis::Lt { lhs, rhs, .. } => {
                binders.push_str(&format!(
                    " ({hname} : BitVec.toInt {} < BitVec.toInt {})",
                    expr_to_lean(lhs),
                    expr_to_lean(rhs)
                ));
            }
            Hypothesis::Le { lhs, rhs, .. } => {
                binders.push_str(&format!(
                    " ({hname} : BitVec.toInt {} ≤ BitVec.toInt {})",
                    expr_to_lean(lhs),
                    expr_to_lean(rhs)
                ));
            }
            _ => {}
        }
    }

    for (idx, goal) in goals.iter().enumerate() {
        let solved = match prove_goal_to_lean(goal, &hyps, &req.budgets) {
            Ok(s) => s,
            Err((cat, msg)) => {
                return Response::unknown(
                    &cat,
                    msg,
                    ProducerStats {
                        iterations: total_iters,
                        enodes: max_enodes,
                        elapsed_ms: start.elapsed().as_millis() as u64,
                        rules_used: all_rules.into_iter().collect(),
                    },
                );
            }
        };
        if solved.uses_datalog_helpers {
            any_datalog_helpers = true;
        }
        total_iters += solved.iterations;
        max_enodes = max_enodes.max(solved.enodes);
        for r in solved.rules_used {
            all_rules.insert(r);
        }
        let goal_prop = match goal {
            ProofGoal::Eq { lhs, rhs } => {
                format!("{} = {}", expr_to_lean(lhs), expr_to_lean(rhs))
            }
            ProofGoal::Lt { lhs, rhs } => format!(
                "BitVec.toInt {} < BitVec.toInt {}",
                expr_to_lean(lhs),
                expr_to_lean(rhs)
            ),
            ProofGoal::Le { lhs, rhs } => format!(
                "BitVec.toInt {} ≤ BitVec.toInt {}",
                expr_to_lean(lhs),
                expr_to_lean(rhs)
            ),
            _ => unreachable!(),
        };
        conj_theorems.push(format!(
            "private theorem egg_conj_{idx}{binders} : {goal_prop} :=\n  {}\n",
            solved.lean_term
        ));
    }

    // Assemble complete MC1Proof.lean proving `MC1Obligation.claim`
    let mut lean = String::new();
    lean.push_str("import MC1Obligation\nopen NobleContracts\nnamespace MC1Proof\n\n");
    // Flat per-op Run inversion helpers keep proof expression depth O(1) per op (avoiding MC1_DEPTH_LIMIT).
    let mut need_lit = false;
    let mut need_dup = false;
    let mut need_drop = false;
    let mut need_swap = false;
    let mut need_add = false;
    let mut need_sub = false;
    let mut need_mul = false;
    for op in &obl.ops {
        match op {
            StackOp::LitI64(_) => need_lit = true,
            StackOp::Word(0) => need_dup = true,
            StackOp::Word(1) => need_drop = true,
            StackOp::Word(2) => need_swap = true,
            StackOp::Word(4) => need_add = true,
            StackOp::Word(5) => need_sub = true,
            StackOp::Word(6) => need_mul = true,
            _ => {}
        }
    }
    if need_lit {
        lean.push_str("private theorem run_lit_inv {v : Value} {ops : List Op} {s t : Stack} (h : Run (.lit v :: ops) s t) : Run ops (v :: s) t := by\n  cases h with | cons hs hr => cases hs; exact hr\n\n");
    }
    if need_dup {
        lean.push_str("private theorem run_dup_inv {v : Value} {ops : List Op} {s t : Stack} (h : Run (.word 0 :: ops) (v :: s) t) : Run ops (v :: v :: s) t := by\n  cases h with | cons hs hr => cases hs; exact hr\n\n");
    }
    if need_drop {
        lean.push_str("private theorem run_drop_inv {v : Value} {ops : List Op} {s t : Stack} (h : Run (.word 1 :: ops) (v :: s) t) : Run ops s t := by\n  cases h with | cons hs hr => cases hs; exact hr\n\n");
    }
    if need_swap {
        lean.push_str("private theorem run_swap_inv {a b : Value} {ops : List Op} {s t : Stack} (h : Run (.word 2 :: ops) (b :: a :: s) t) : Run ops (a :: b :: s) t := by\n  cases h with | cons hs hr => cases hs; exact hr\n\n");
    }
    if need_add {
        lean.push_str("private theorem run_add_inv {a b : BitVec 64} {ops : List Op} {s t : Stack} (h : Run (.word 4 :: ops) (.i64 b :: .i64 a :: s) t) : Run ops (.i64 (a + b) :: s) t := by\n  cases h with | cons hs hr => cases hs; exact hr\n\n");
    }
    if need_sub {
        lean.push_str("private theorem run_sub_inv {a b : BitVec 64} {ops : List Op} {s t : Stack} (h : Run (.word 5 :: ops) (.i64 b :: .i64 a :: s) t) : Run ops (.i64 (a - b) :: s) t := by\n  cases h with | cons hs hr => cases hs; exact hr\n\n");
    }
    if need_mul {
        lean.push_str("private theorem run_mul_inv {a b : BitVec 64} {ops : List Op} {s t : Stack} (h : Run (.word 6 :: ops) (.i64 b :: .i64 a :: s) t) : Run ops (.i64 (a * b) :: s) t := by\n  cases h with | cons hs hr => cases hs; exact hr\n\n");
    }
    if any_datalog_helpers {
        let all_conj = conj_theorems.join("\n");
        lean.push_str(&emit_needed_datalog_helpers(&all_conj));
    }
    for thm in &conj_theorems {
        lean.push_str(thm);
        lean.push('\n');
    }

    let mut unfold_list = vec![
        "MC1Obligation.claim".to_string(),
        "MC1Obligation.program".to_string(),
        "MC1Obligation.inputTypes".to_string(),
        "MC1Obligation.outputTypes".to_string(),
        "MC1Obligation.paramTypes".to_string(),
        "MC1Obligation.precondition".to_string(),
        "MC1Obligation.postcondition".to_string(),
    ];
    unfold_list.extend(obl.node_names.iter().cloned());
    unfold_list.extend(obl.expr_names.iter().cloned());

    lean.push_str("theorem proof : MC1Obligation.claim := by\n");
    lean.push_str(&format!("  dsimp only [{}]\n", unfold_list.join(", ")));
    lean.push_str("  intro tail before params hi hp hpre final he\n");

    // Destructure input stack typing (`hi`)
    for i in 0..obl.num_inputs {
        lean.push_str(&format!(
            "  cases hi with | cons hi_{i} hi => cases hi_{i} with | i64 =>\n"
        ));
    }
    lean.push_str("  cases hi\n");
    // Destructure parameter stack typing (`hp`)
    for i in 0..obl.num_params {
        lean.push_str(&format!(
            "  cases hp with | cons hp_{i} hp => cases hp_{i} with | i64 =>\n"
        ));
    }
    lean.push_str("  cases hp\n");
    if obl.num_inputs + obl.num_params > 0 {
        let mut names = Vec::new();
        for i in 0..obl.num_inputs {
            names.push(format!("x{i}"));
        }
        for i in 0..obl.num_params {
            names.push(format!("p{i}"));
        }
        lean.push_str(&format!("  rename_i {}\n", names.join(" ")));
    }

    // Invert Exec along straight-line ops using flat O(1)-depth helper lemmas
    lean.push_str("  unfold Exec at he\n");
    lean.push_str("  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at he\n");
    for op in &obl.ops {
        let helper = match op {
            StackOp::LitI64(_) => "run_lit_inv",
            StackOp::Word(0) => "run_dup_inv",
            StackOp::Word(1) => "run_drop_inv",
            StackOp::Word(2) => "run_swap_inv",
            StackOp::Word(4) => "run_add_inv",
            StackOp::Word(5) => "run_sub_inv",
            StackOp::Word(6) => "run_mul_inv",
            _ => unreachable!(),
        };
        lean.push_str(&format!("  have he := {helper} he\n"));
    }

    let out_values: Vec<String> = sym_outputs
        .iter()
        .map(|e| format!("Value.i64 {}", expr_to_lean(e)))
        .collect();
    let after_list = format!("[{}]", out_values.join(", "));
    lean.push_str(&format!(
        "  have hfinal : final = tail ++ {after_list} := by\n"
    ));
    lean.push_str(&format!(
        "    have hrev : final.reverse = (tail ++ {after_list}).reverse := by\n"
    ));
    lean.push_str("      generalize hfr : final.reverse = fr at he\n");
    lean.push_str("      cases he\n      simp [List.reverse_append]\n");
    lean.push_str("    have hr := congrArg List.reverse hrev\n");
    lean.push_str("    simpa using hr\n");

    let mut stack_typed = ".nil".to_string();
    for _ in 0..obl.num_outputs {
        stack_typed = format!("(.cons .i64 {stack_typed})");
    }
    lean.push_str(&format!(
        "  refine ⟨{after_list}, hfinal, {stack_typed}, ?_⟩\n"
    ));

    if !pre_hyps.is_empty() {
        lean.push_str("  have hpre_b : _ = true := Value.bool.inj (Option.some.inj hpre)\n");
        let mut unpack_lines = Vec::new();
        let mut hidx = 0usize;
        if let Err(msg) = emit_pre_unpack(
            obl.precondition,
            &obl.exprs,
            "hpre_b",
            &mut unpack_lines,
            &mut hidx,
        ) {
            return Response::unknown("producer-internal", msg, ProducerStats::default());
        }
        for l in unpack_lines {
            lean.push_str(&l);
        }
    }

    let mut call_args_parts = Vec::new();
    for i in 0..obl.num_inputs {
        call_args_parts.push(format!("x{i}"));
    }
    for i in 0..obl.num_params {
        call_args_parts.push(format!("p{i}"));
    }
    for i in 0..pre_hyps.len() {
        call_args_parts.push(format!("hpre_{i}"));
    }
    let call_args = call_args_parts.join(" ");
    let mut cidx = 0usize;
    let post_bool_term = build_post_bool_term(&post_tree, &mut cidx, &call_args);
    lean.push_str(&format!(
        "  exact congrArg (fun _b => some (Value.bool _b)) {post_bool_term}\n"
    ));
    lean.push_str("\nend MC1Proof\n");

    Response {
        schema: "noble-egglog-worker/v1".to_string(),
        status: "ok".to_string(),
        category: "checked-candidate".to_string(),
        message: None,
        lean_proof: Some(post_bool_term),
        lean_theorem: Some(lean),
        preuse_term: None,
        ngraph_cert_steps: None,
        scoped_cert_steps: None,
        prune_unreachable: None,
        optimized_wire: None,
        wire_steps: None,
        cost_summary: None,
        babble_result: None,
        stats: ProducerStats {
            iterations: total_iters,
            enodes: max_enodes,
            elapsed_ms: start.elapsed().as_millis() as u64,
            rules_used: all_rules.into_iter().collect(),
        },
    }
}
