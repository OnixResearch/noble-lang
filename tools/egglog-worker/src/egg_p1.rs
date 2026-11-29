use std::collections::BTreeSet;
use std::time::Instant;

use egglog::ast::Literal;
use egglog::proof::{Justification, ProofId, ProofStore};
use egglog::{CommandOutput, EGraph, Term, TermDag, TermId};

use crate::protocol::{EggP1Request, Expr, Hypothesis, ProducerStats, ProofGoal, Response};

/// Checks if an expression stays strictly within the pure `BitVec 64` fragment.
fn check_expr_profile(expr: &Expr, target: &str) -> Result<(), String> {
    match expr {
        Expr::Var { .. } | Expr::Lit { .. } => Ok(()),
        Expr::Add { left, right } | Expr::Sub { left, right } | Expr::Mul { left, right } => {
            check_expr_profile(left, target)?;
            check_expr_profile(right, target)
        }
        Expr::Div { .. } => Err("division is partial/trapping and outside EGG-P1".to_string()),
        Expr::Effect { name } => {
            Err(format!("host effect `{name}` is outside EGG-P1"))
        }
        Expr::Pair { .. } => Err(format!(
            "Pair sort is outside `{target}` EGG-P1 fragment (Sort3 admits only I64 and Bool)"
        )),
    }
}

fn expr_to_egglog(expr: &Expr) -> String {
    match expr {
        Expr::Var { name } => format!("(Var \"{name}\")"),
        Expr::Lit { value } => format!("(Lit {value})"),
        Expr::Add { left, right } => format!("(Add {} {})", expr_to_egglog(left), expr_to_egglog(right)),
        Expr::Sub { left, right } => format!("(Sub {} {})", expr_to_egglog(left), expr_to_egglog(right)),
        Expr::Mul { left, right } => format!("(Mul {} {})", expr_to_egglog(left), expr_to_egglog(right)),
        Expr::Div { .. } | Expr::Effect { .. } | Expr::Pair { .. } => unreachable!(),
    }
}

fn expr_to_lean(expr: &Expr) -> String {
    match expr {
        Expr::Var { name } => name.clone(),
        Expr::Lit { value } => format!("(BitVec.ofInt 64 ({value}))"),
        Expr::Add { left, right } => format!("({} + {})", expr_to_lean(left), expr_to_lean(right)),
        Expr::Sub { left, right } => format!("({} - {})", expr_to_lean(left), expr_to_lean(right)),
        Expr::Mul { left, right } => format!("({} * {})", expr_to_lean(left), expr_to_lean(right)),
        Expr::Div { .. } | Expr::Effect { .. } | Expr::Pair { .. } => unreachable!(),
    }
}

fn term_to_lean(dag: &TermDag, id: TermId) -> Result<String, String> {
    match dag.get(id) {
        Term::App(head, args) => match (head.as_str(), args.as_slice()) {
            ("Var", [v]) => match dag.get(*v) {
                Term::Lit(Literal::String(s)) => Ok(s.clone()),
                other => Err(format!("unexpected Var arg: {other:?}")),
            },
            ("Lit", [v]) => match dag.get(*v) {
                Term::Lit(Literal::Int(n)) => Ok(format!("(BitVec.ofInt 64 ({n}))")),
                other => Err(format!("unexpected Lit arg: {other:?}")),
            },
            ("Add", [a, b]) => Ok(format!("({} + {})", term_to_lean(dag, *a)?, term_to_lean(dag, *b)?)),
            ("Sub", [a, b]) => Ok(format!("({} - {})", term_to_lean(dag, *a)?, term_to_lean(dag, *b)?)),
            ("Mul", [a, b]) => Ok(format!("({} * {})", term_to_lean(dag, *a)?, term_to_lean(dag, *b)?)),
            _ => Err(format!("unsupported term constructor `{head}`")),
        },
        other => Err(format!("unexpected non-App term in ProofStore: {other:?}")),
    }
}

fn term_to_preuse(dag: &TermDag, id: TermId) -> Result<String, String> {
    match dag.get(id) {
        Term::App(head, args) => match (head.as_str(), args.as_slice()) {
            ("Var", [v]) => match dag.get(*v) {
                Term::Lit(Literal::String(s)) => Ok(s.clone()),
                other => Err(format!("unexpected Var arg: {other:?}")),
            },
            ("Lit", [v]) => match dag.get(*v) {
                Term::Lit(Literal::Int(n)) => Ok(format!("{n}")),
                other => Err(format!("unexpected Lit arg: {other:?}")),
            },
            ("Add", [a, b]) => Ok(format!("(add {} {})", term_to_preuse(dag, *a)?, term_to_preuse(dag, *b)?)),
            ("Sub", [a, b]) => Ok(format!("(sub {} {})", term_to_preuse(dag, *a)?, term_to_preuse(dag, *b)?)),
            ("Mul", [a, b]) => Ok(format!("(mul {} {})", term_to_preuse(dag, *a)?, term_to_preuse(dag, *b)?)),
            _ => Err(format!("unsupported term constructor `{head}`")),
        },
        other => Err(format!("unexpected non-App term in ProofStore: {other:?}")),
    }
}

/// Core egglog program defining wrapping `BitVec 64` algebra + Datalog `Lt`/`Le` relations.
const BITVEC64_PRELUDE: &str = r#"
(datatype Expr
  (Var String)
  (Lit i64)
  (Add Expr Expr)
  (Sub Expr Expr)
  (Mul Expr Expr))

(datatype Goal (GoalReached))
(datatype OrderFact (LtRel Expr Expr) (LeRel Expr Expr))

; Core total BitVec 64 ring equations
(rule ((= e (Add a b))) ((union e (Add b a))) :name "bv64_add_comm")
(rule ((= e (Add (Add a b) c))) ((union e (Add a (Add b c)))) :name "bv64_add_assoc_ltr")
(rule ((= e (Add a (Add b c)))) ((union e (Add (Add a b) c))) :name "bv64_add_assoc_rtl")
(rule ((= e (Add a (Lit 0)))) ((union e a)) :name "bv64_add_zero")
(rule ((= e (Add (Lit 0) a))) ((union e a)) :name "bv64_zero_add")
(rule ((= e (Mul a b))) ((union e (Mul b a))) :name "bv64_mul_comm")
(rule ((= e (Mul (Mul a b) c))) ((union e (Mul a (Mul b c)))) :name "bv64_mul_assoc_ltr")
(rule ((= e (Mul a (Mul b c)))) ((union e (Mul (Mul a b) c))) :name "bv64_mul_assoc_rtl")
(rule ((= e (Mul a (Lit 1)))) ((union e a)) :name "bv64_mul_one")
(rule ((= e (Mul (Lit 1) a))) ((union e a)) :name "bv64_one_mul")
(rule ((= e (Mul a (Lit 0)))) ((union e (Lit 0))) :name "bv64_mul_zero")
(rule ((= e (Mul (Lit 0) a))) ((union e (Lit 0))) :name "bv64_zero_mul")
(rule ((= e (Mul a (Add b c)))) ((union e (Add (Mul a b) (Mul a c)))) :name "bv64_mul_add_ltr")
(rule ((= e (Add (Mul a b) (Mul a c)))) ((union e (Mul a (Add b c)))) :name "bv64_mul_add_rtl")
(rule ((= e (Mul (Add a b) c))) ((union e (Add (Mul a c) (Mul b c)))) :name "bv64_add_mul_ltr")
(rule ((= e (Add (Mul a c) (Mul b c)))) ((union e (Mul (Add a b) c))) :name "bv64_add_mul_rtl")
(rule ((= e (Sub a (Lit 0)))) ((union e a)) :name "bv64_sub_zero")
(rule ((= e (Sub a a))) ((union e (Lit 0))) :name "bv64_sub_self")
(rule ((= e (Sub (Add a b) b))) ((union e a)) :name "bv64_add_sub_cancel")

; Datalog order relations closed under e-graph equivalence
(rule ((LtRel a b)) ((LeRel a b)) :name "order_lt_implies_le")
(rule ((LtRel a b) (LtRel b c)) ((LtRel a c)) :name "order_lt_trans")
(rule ((LeRel a b) (LeRel b c)) ((LeRel a c)) :name "order_le_trans")
(rule ((LtRel a b) (LeRel b c)) ((LtRel a c)) :name "order_lt_le_trans")
(rule ((LeRel a b) (LtRel b c)) ((LtRel a c)) :name "order_le_lt_trans")
"#;

/// Rule subset strictly available in `preuse-r3` (either built-in `Rule3` or `bv64-algebra@1` lemmas).
const PREUSE_PRELUDE: &str = r#"
(datatype Expr
  (Var String)
  (Lit i64)
  (Add Expr Expr)
  (Sub Expr Expr)
  (Mul Expr Expr))

(datatype Goal (GoalReached))
(datatype OrderFact (LtRel Expr Expr) (LeRel Expr Expr))

; Built-in Rule3 rules in named_v3.rs
(rule ((= e (Add a b))) ((union e (Add b a))) :name "bv64_add_comm")
(rule ((= e (Add (Add a b) c))) ((union e (Add a (Add b c)))) :name "bv64_add_assoc_ltr")
(rule ((= e (Add a (Add b c)))) ((union e (Add (Add a b) c))) :name "bv64_add_assoc_rtl")
(rule ((= e (Mul a (Add b c)))) ((union e (Add (Mul a b) (Mul a c)))) :name "bv64_mul_add_ltr")
(rule ((= e (Add (Mul a b) (Mul a c)))) ((union e (Mul a (Add b c)))) :name "bv64_mul_add_rtl")
; Reviewed lemma-backed rules (imported via `(use <lemma_module>.<name>)`)
(rule ((= e (Mul a b))) ((union e (Mul b a))) :name "bv64_mul_comm")
(rule ((= e (Mul (Add a b) c))) ((union e (Add (Mul a c) (Mul b c)))) :name "bv64_add_mul_ltr")
(rule ((= e (Add (Mul a c) (Mul b c)))) ((union e (Mul (Add a b) c))) :name "bv64_add_mul_rtl")
(rule ((= e (Add a (Lit 0)))) ((union e a)) :name "bv64_add_zero")
(rule ((= e (Mul a (Lit 1)))) ((union e a)) :name "bv64_mul_one")

; Datalog order closure over local facts
(rule ((LtRel a b)) ((LeRel a b)) :name "order_lt_implies_le")
(rule ((LtRel a b) (LtRel b c)) ((LtRel a c)) :name "order_lt_trans")
(rule ((LeRel a b) (LeRel b c)) ((LeRel a c)) :name "order_le_trans")
"#;

fn lower_rule_to_lean(
    name: &str,
    lookup: &dyn Fn(&str) -> Option<TermId>,
    dag: &TermDag,
    rules_used: &mut BTreeSet<String>,
) -> Result<(String, String, String), String> {
    rules_used.insert(name.to_string());
    let arg = |k: &str| -> Result<String, String> {
        let tid = lookup(k)
            .ok_or_else(|| format!("rule `{name}` missing substitution `{k}`"))?;
        term_to_lean(dag, tid)
    };
    let (pat_l, pat_r, proof) = match name {
        "bv64_add_comm" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("({a} + {b})"),
                format!("({b} + {a})"),
                format!("(@BitVec.add_comm 64 {a} {b})"),
            )
        }
        "bv64_add_assoc_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} + {b}) + {c})"),
                format!("({a} + ({b} + {c}))"),
                format!("(@BitVec.add_assoc 64 {a} {b} {c})"),
            )
        }
        "bv64_add_assoc_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("({a} + ({b} + {c}))"),
                format!("(({a} + {b}) + {c})"),
                format!("(Eq.symm (@BitVec.add_assoc 64 {a} {b} {c}))"),
            )
        }
        "bv64_add_zero" => {
            let a = arg("a")?;
            (
                format!("({a} + (BitVec.ofInt 64 (0)))"),
                a.clone(),
                format!("(@BitVec.add_zero 64 {a})"),
            )
        }
        "bv64_zero_add" => {
            let a = arg("a")?;
            (
                format!("((BitVec.ofInt 64 (0)) + {a})"),
                a.clone(),
                format!("(@BitVec.zero_add 64 {a})"),
            )
        }
        "bv64_mul_comm" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("({a} * {b})"),
                format!("({b} * {a})"),
                format!("(@BitVec.mul_comm 64 {a} {b})"),
            )
        }
        "bv64_mul_assoc_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} * {b}) * {c})"),
                format!("({a} * ({b} * {c}))"),
                format!("(@BitVec.mul_assoc 64 {a} {b} {c})"),
            )
        }
        "bv64_mul_assoc_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("({a} * ({b} * {c}))"),
                format!("(({a} * {b}) * {c})"),
                format!("(Eq.symm (@BitVec.mul_assoc 64 {a} {b} {c}))"),
            )
        }
        "bv64_mul_one" => {
            let a = arg("a")?;
            (
                format!("({a} * (BitVec.ofInt 64 (1)))"),
                a.clone(),
                format!("(@BitVec.mul_one 64 {a})"),
            )
        }
        "bv64_one_mul" => {
            let a = arg("a")?;
            (
                format!("((BitVec.ofInt 64 (1)) * {a})"),
                a.clone(),
                format!("(@BitVec.one_mul 64 {a})"),
            )
        }
        "bv64_mul_zero" => {
            let a = arg("a")?;
            (
                format!("({a} * (BitVec.ofInt 64 (0)))"),
                "(BitVec.ofInt 64 (0))".to_string(),
                format!("(@BitVec.mul_zero 64 {a})"),
            )
        }
        "bv64_zero_mul" => {
            let a = arg("a")?;
            (
                format!("((BitVec.ofInt 64 (0)) * {a})"),
                "(BitVec.ofInt 64 (0))".to_string(),
                format!("(@BitVec.zero_mul 64 {a})"),
            )
        }
        "bv64_mul_add_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("({a} * ({b} + {c}))"),
                format!("(({a} * {b}) + ({a} * {c}))"),
                format!("(@BitVec.mul_add 64 {a} {b} {c})"),
            )
        }
        "bv64_mul_add_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} * {b}) + ({a} * {c}))"),
                format!("({a} * ({b} + {c}))"),
                format!("(Eq.symm (@BitVec.mul_add 64 {a} {b} {c}))"),
            )
        }
        "bv64_add_mul_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} + {b}) * {c})"),
                format!("(({a} * {c}) + ({b} * {c}))"),
                format!("(@BitVec.add_mul 64 {a} {b} {c})"),
            )
        }
        "bv64_add_mul_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} * {c}) + ({b} * {c}))"),
                format!("(({a} + {b}) * {c})"),
                format!("(Eq.symm (@BitVec.add_mul 64 {a} {b} {c}))"),
            )
        }
        "bv64_sub_zero" => {
            let a = arg("a")?;
            (
                format!("({a} - (BitVec.ofInt 64 (0)))"),
                a.clone(),
                format!("(@BitVec.sub_zero 64 {a})"),
            )
        }
        "bv64_sub_self" => {
            let a = arg("a")?;
            (
                format!("({a} - {a})"),
                "(BitVec.ofInt 64 (0))".to_string(),
                format!("(@BitVec.sub_self 64 {a})"),
            )
        }
        "bv64_add_sub_cancel" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("(({a} + {b}) - {b})"),
                a.clone(),
                format!("(@BitVec.add_sub_cancel 64 {a} {b})"),
            )
        }
        other => return Err(format!("unmapped rule `{other}` in ProofStore")),
    };
    Ok((pat_l, pat_r, proof))
}

fn lower_proof_to_lean(
    store: &ProofStore,
    pid: ProofId,
    eq_hyps: &[(String, String, String)],
    rules_used: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    if depth > 256 {
        return Err("proof recursion depth exceeded".to_string());
    }
    let proof = store.get(pid);
    let dag = store.term_dag();
    let lhs = proof.lhs();
    let rhs = proof.rhs();
    if lhs == rhs {
        return Ok(format!("(Eq.refl {})", term_to_lean(dag, lhs)?));
    }
    match proof.justification() {
        Justification::Fiat => {
            let ls = term_to_lean(dag, lhs)?;
            let rs = term_to_lean(dag, rhs)?;
            if ls == rs {
                return Ok(format!("(Eq.refl {ls})"));
            }
            for (hname, hl, hr) in eq_hyps {
                if *hl == ls && *hr == rs {
                    return Ok(hname.clone());
                }
                if *hl == rs && *hr == ls {
                    return Ok(format!("(Eq.symm {hname})"));
                }
            }
            Err(format!("unexpected Fiat equality `{ls} = {rs}`"))
        }
        Justification::Sym(inner) => {
            let inner_s = lower_proof_to_lean(store, *inner, eq_hyps, rules_used, depth + 1)?;
            Ok(format!("(Eq.symm {inner_s})"))
        }
        Justification::Trans(p1, p2) => {
            let s1 = lower_proof_to_lean(store, *p1, eq_hyps, rules_used, depth + 1)?;
            let s2 = lower_proof_to_lean(store, *p2, eq_hyps, rules_used, depth + 1)?;
            Ok(format!("(Eq.trans {s1} {s2})"))
        }
        Justification::Congr {
            proof: base,
            child_index,
            child_proof,
        } => {
            let base_p = store.get(*base);
            let base_s = lower_proof_to_lean(store, *base, eq_hyps, rules_used, depth + 1)?;
            let child_s = lower_proof_to_lean(store, *child_proof, eq_hyps, rules_used, depth + 1)?;
            let ctx = match dag.get(base_p.rhs()) {
                Term::App(head, args) => match (head.as_str(), args.as_slice(), *child_index) {
                    ("Add", [_, b], 0) => format!("(fun _v => _v + {})", term_to_lean(dag, *b)?),
                    ("Add", [a, _], 1) => format!("(fun _v => {} + _v)", term_to_lean(dag, *a)?),
                    ("Sub", [_, b], 0) => format!("(fun _v => _v - {})", term_to_lean(dag, *b)?),
                    ("Sub", [a, _], 1) => format!("(fun _v => {} - _v)", term_to_lean(dag, *a)?),
                    ("Mul", [_, b], 0) => format!("(fun _v => _v * {})", term_to_lean(dag, *b)?),
                    ("Mul", [a, _], 1) => format!("(fun _v => {} * _v)", term_to_lean(dag, *a)?),
                    _ => return Err(format!("unsupported Congr head `{head}` index {child_index}")),
                },
                other => return Err(format!("unexpected Congr rhs term: {other:?}")),
            };
            let step = format!("(congrArg {ctx} {child_s})");
            if base_p.lhs() == base_p.rhs() {
                Ok(step)
            } else {
                Ok(format!("(Eq.trans {base_s} {step})"))
            }
        }
        Justification::Rule {
            name,
            premise_proofs,
            substitution,
        } => {
            let (pat_l, pat_r, rule_eq) = lower_rule_to_lean(
                name,
                &|k| substitution.get(k).copied(),
                dag,
                rules_used,
            )?;
            let ls = term_to_lean(dag, lhs)?;
            let rs = term_to_lean(dag, rhs)?;
            // Build `chain : e = pat_r` where `prem : e = pat_l` (or `pat_l = e`).
            let (chain_l, chain_r, chain_proof) = if let Some(&prem_id) = premise_proofs.first() {
                let prem = store.get(prem_id);
                let pl = term_to_lean(dag, prem.lhs())?;
                let pr = term_to_lean(dag, prem.rhs())?;
                if pl == pr {
                    (pat_l, pat_r, rule_eq)
                } else if pr == pat_l {
                    let ps = lower_proof_to_lean(store, prem_id, eq_hyps, rules_used, depth + 1)?;
                    (pl, pat_r, format!("(Eq.trans {ps} {rule_eq})"))
                } else if pl == pat_l {
                    let ps = lower_proof_to_lean(store, prem_id, eq_hyps, rules_used, depth + 1)?;
                    (pr, pat_r, format!("(Eq.trans (Eq.symm {ps}) {rule_eq})"))
                } else {
                    (pat_l, pat_r, rule_eq)
                }
            } else {
                (pat_l, pat_r, rule_eq)
            };
            if ls == chain_l && rs == chain_r {
                Ok(chain_proof)
            } else if ls == chain_r && rs == chain_l {
                Ok(format!("(Eq.symm {chain_proof})"))
            } else {
                Err(format!(
                    "rule `{name}` orientation mismatch: expected `{ls} = {rs}`, built `{chain_l} = {chain_r}`"
                ))
            }
        }
        other => Err(format!("unsupported ProofStore justification: {other:?}")),
    }
}

fn preuse_symm(lhs: &str, proof: &str) -> String {
    format!("(subst (motive (_v I64) (eq _v {lhs})) {proof} (refl {lhs}))")
}

fn preuse_trans(lhs: &str, p1: &str, p2: &str) -> String {
    format!("(subst (motive (_v I64) (eq {lhs} _v)) {p2} {p1})")
}

fn lower_rule_to_preuse(
    name: &str,
    lookup: &dyn Fn(&str) -> Option<TermId>,
    dag: &TermDag,
    lemma_mod: Option<&str>,
    rules_used: &mut BTreeSet<String>,
) -> Result<(String, String, String), String> {
    rules_used.insert(name.to_string());
    let arg = |k: &str| -> Result<String, String> {
        let tid = lookup(k)
            .ok_or_else(|| format!("rule `{name}` missing substitution `{k}`"))?;
        term_to_preuse(dag, tid)
    };
    let lm = lemma_mod.unwrap_or("bv64-algebra@1");
    let (pl, pr, proof) = match name {
        "bv64_add_comm" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("(add {a} {b})"),
                format!("(add {b} {a})"),
                format!("(bv-add-comm {a} {b})"),
            )
        }
        "bv64_add_assoc_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(add (add {a} {b}) {c})"),
                format!("(add {a} (add {b} {c}))"),
                format!("(bv-add-assoc {a} {b} {c})"),
            )
        }
        "bv64_add_assoc_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            let l = format!("(add (add {a} {b}) {c})");
            let r = format!("(add {a} (add {b} {c}))");
            (r, l.clone(), preuse_symm(&l, &format!("(bv-add-assoc {a} {b} {c})")))
        }
        "bv64_mul_add_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(mul {a} (add {b} {c}))"),
                format!("(add (mul {a} {b}) (mul {a} {c}))"),
                format!("(bv-mul-add {a} {b} {c})"),
            )
        }
        "bv64_mul_add_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            let l = format!("(mul {a} (add {b} {c}))");
            let r = format!("(add (mul {a} {b}) (mul {a} {c}))");
            (r, l.clone(), preuse_symm(&l, &format!("(bv-mul-add {a} {b} {c})")))
        }
        "bv64_mul_comm" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("(mul {a} {b})"),
                format!("(mul {b} {a})"),
                format!("(apply (apply (use {lm}.mul-comm) {a}) {b})"),
            )
        }
        "bv64_add_mul_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(mul (add {a} {b}) {c})"),
                format!("(add (mul {a} {c}) (mul {b} {c}))"),
                format!("(apply (apply (apply (use {lm}.add-mul) {a}) {b}) {c})"),
            )
        }
        "bv64_add_mul_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            let l = format!("(mul (add {a} {b}) {c})");
            let r = format!("(add (mul {a} {c}) (mul {b} {c}))");
            let p = format!("(apply (apply (apply (use {lm}.add-mul) {a}) {b}) {c})");
            (r, l.clone(), preuse_symm(&l, &p))
        }
        "bv64_add_zero" => {
            let a = arg("a")?;
            (
                format!("(add {a} 0)"),
                a.clone(),
                format!("(apply (use {lm}.add-zero) {a})"),
            )
        }
        "bv64_mul_one" => {
            let a = arg("a")?;
            (
                format!("(mul {a} 1)"),
                a.clone(),
                format!("(apply (use {lm}.mul-one) {a})"),
            )
        }
        other => return Err(format!("rule `{other}` is not in the preuse-r3 slice")),
    };
    Ok((pl, pr, proof))
}

fn lower_proof_to_preuse(
    store: &ProofStore,
    pid: ProofId,
    eq_hyps: &[(String, String, String)],
    lemma_mod: Option<&str>,
    rules_used: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    if depth > 256 {
        return Err("proof recursion depth exceeded".to_string());
    }
    let proof = store.get(pid);
    let dag = store.term_dag();
    let lhs = proof.lhs();
    let rhs = proof.rhs();
    let ls = term_to_preuse(dag, lhs)?;
    if lhs == rhs {
        return Ok(format!("(refl {ls})"));
    }
    match proof.justification() {
        Justification::Fiat => {
            let rs = term_to_preuse(dag, rhs)?;
            if ls == rs {
                return Ok(format!("(refl {ls})"));
            }
            for (hname, hl, hr) in eq_hyps {
                if *hl == ls && *hr == rs {
                    return Ok(format!("(use {hname})"));
                }
                if *hl == rs && *hr == ls {
                    return Ok(preuse_symm(hl, &format!("(use {hname})")));
                }
            }
            Err(format!("unexpected Fiat equality `{ls} = {rs}`"))
        }
        Justification::Sym(inner) => {
            let inner_p = store.get(*inner);
            let inner_lhs = term_to_preuse(dag, inner_p.lhs())?;
            let inner_s =
                lower_proof_to_preuse(store, *inner, eq_hyps, lemma_mod, rules_used, depth + 1)?;
            Ok(preuse_symm(&inner_lhs, &inner_s))
        }
        Justification::Trans(p1, p2) => {
            let s1 = lower_proof_to_preuse(store, *p1, eq_hyps, lemma_mod, rules_used, depth + 1)?;
            let s2 = lower_proof_to_preuse(store, *p2, eq_hyps, lemma_mod, rules_used, depth + 1)?;
            Ok(preuse_trans(&ls, &s1, &s2))
        }
        Justification::Congr {
            proof: base,
            child_index,
            child_proof,
        } => {
            let base_p = store.get(*base);
            let base_lhs = term_to_preuse(dag, base_p.lhs())?;
            let base_s =
                lower_proof_to_preuse(store, *base, eq_hyps, lemma_mod, rules_used, depth + 1)?;
            let child_s = lower_proof_to_preuse(
                store,
                *child_proof,
                eq_hyps,
                lemma_mod,
                rules_used,
                depth + 1,
            )?;
            let motive_rhs = match dag.get(base_p.rhs()) {
                Term::App(head, args) => match (head.as_str(), args.as_slice(), *child_index) {
                    ("Add", [_, b], 0) => format!("(add _v {})", term_to_preuse(dag, *b)?),
                    ("Add", [a, _], 1) => format!("(add {} _v)", term_to_preuse(dag, *a)?),
                    ("Sub", [_, b], 0) => format!("(sub _v {})", term_to_preuse(dag, *b)?),
                    ("Sub", [a, _], 1) => format!("(sub {} _v)", term_to_preuse(dag, *a)?),
                    ("Mul", [_, b], 0) => format!("(mul _v {})", term_to_preuse(dag, *b)?),
                    ("Mul", [a, _], 1) => format!("(mul {} _v)", term_to_preuse(dag, *a)?),
                    _ => return Err(format!("unsupported Congr head `{head}`")),
                },
                other => return Err(format!("unexpected Congr rhs term: {other:?}")),
            };
            Ok(format!(
                "(subst (motive (_v I64) (eq {base_lhs} {motive_rhs})) {child_s} {base_s})"
            ))
        }
        Justification::Rule {
            name,
            premise_proofs,
            substitution,
        } => {
            let (pat_l, pat_r, rule_eq) = lower_rule_to_preuse(
                name,
                &|k| substitution.get(k).copied(),
                dag,
                lemma_mod,
                rules_used,
            )?;
            let rs = term_to_preuse(dag, rhs)?;
            let (chain_l, chain_r, chain_proof) = if let Some(&prem_id) = premise_proofs.first() {
                let prem = store.get(prem_id);
                let pl = term_to_preuse(dag, prem.lhs())?;
                let pr = term_to_preuse(dag, prem.rhs())?;
                if pl == pr {
                    (pat_l, pat_r, rule_eq)
                } else if pr == pat_l {
                    let ps = lower_proof_to_preuse(
                        store,
                        prem_id,
                        eq_hyps,
                        lemma_mod,
                        rules_used,
                        depth + 1,
                    )?;
                    (pl.clone(), pat_r, preuse_trans(&pl, &ps, &rule_eq))
                } else if pl == pat_l {
                    let ps = lower_proof_to_preuse(
                        store,
                        prem_id,
                        eq_hyps,
                        lemma_mod,
                        rules_used,
                        depth + 1,
                    )?;
                    let sym_p = preuse_symm(&pl, &ps);
                    (pr.clone(), pat_r, preuse_trans(&pr, &sym_p, &rule_eq))
                } else {
                    (pat_l, pat_r, rule_eq)
                }
            } else {
                (pat_l, pat_r, rule_eq)
            };
            if ls == chain_l && rs == chain_r {
                Ok(chain_proof)
            } else if ls == chain_r && rs == chain_l {
                Ok(preuse_symm(&chain_l, &chain_proof))
            } else {
                Err(format!(
                    "preuse rule `{name}` orientation mismatch: expected `{ls} = {rs}`, built `{chain_l} = {chain_r}`"
                ))
            }
        }
        other => Err(format!("unsupported ProofStore justification: {other:?}")),
    }
}

/// Lowers a Datalog `Lt`/`Le` proof tree from `egglog 3.0.0`'s `ProofStore` into a tactic-free Lean 4.35 term!
fn lower_order_proof_to_lean(
    store: &ProofStore,
    pid: ProofId,
    eq_hyps: &[(String, String, String)],
    order_hyps: &[(String, String, String, String)],
    rules_used: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    if depth > 256 {
        return Err("order proof recursion depth exceeded".to_string());
    }
    let proof = store.get(pid);
    let dag = store.term_dag();
    match proof.justification() {
        Justification::Fiat => {
            // Match constructor (LtRel a b) or (LeRel a b) against order_hyps
            if let Term::App(head, args) = dag.get(proof.lhs()) {
                if args.len() == 2 {
                    let ls = term_to_lean(dag, args[0])?;
                    let rs = term_to_lean(dag, args[1])?;
                    let kind = if head == "LtRel" { "lt" } else { "le" };
                    for (hname, hkind, hl, hr) in order_hyps {
                        if hkind == kind && *hl == ls && *hr == rs {
                            return Ok(hname.clone());
                        }
                    }
                }
            }
            Err(format!("unmatched order Fiat: {:?}", dag.get(proof.lhs())))
        }
        Justification::Rule {
            name,
            premise_proofs,
            ..
        } => {
            rules_used.insert(name.clone());
            match name.as_str() {
                "order_lt_implies_le" => {
                    let p = lower_order_proof_to_lean(
                        store,
                        premise_proofs[0],
                        eq_hyps,
                        order_hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.le_of_lt {p})"))
                }
                "order_lt_trans" => {
                    let p1 = lower_order_proof_to_lean(
                        store,
                        premise_proofs[0],
                        eq_hyps,
                        order_hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    let p2 = lower_order_proof_to_lean(
                        store,
                        premise_proofs[1],
                        eq_hyps,
                        order_hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.lt_trans {p1} {p2})"))
                }
                "order_le_trans" => {
                    let p1 = lower_order_proof_to_lean(
                        store,
                        premise_proofs[0],
                        eq_hyps,
                        order_hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    let p2 = lower_order_proof_to_lean(
                        store,
                        premise_proofs[1],
                        eq_hyps,
                        order_hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.le_trans {p1} {p2})"))
                }
                "order_lt_le_trans" => {
                    let p1 = lower_order_proof_to_lean(
                        store,
                        premise_proofs[0],
                        eq_hyps,
                        order_hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    let p2 = lower_order_proof_to_lean(
                        store,
                        premise_proofs[1],
                        eq_hyps,
                        order_hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.lt_of_lt_of_le {p1} {p2})"))
                }
                "order_le_lt_trans" => {
                    let p1 = lower_order_proof_to_lean(
                        store,
                        premise_proofs[0],
                        eq_hyps,
                        order_hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    let p2 = lower_order_proof_to_lean(
                        store,
                        premise_proofs[1],
                        eq_hyps,
                        order_hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.lt_of_le_of_lt {p1} {p2})"))
                }
                _ => Err(format!("unsupported order rule `{name}`")),
            }
        }
        Justification::Congr {
            proof: base,
            child_index,
            child_proof,
        } => {
            let base_p = store.get(*base);
            let base_s = lower_order_proof_to_lean(
                store,
                *base,
                eq_hyps,
                order_hyps,
                rules_used,
                depth + 1,
            )?;
            let eq_s = lower_proof_to_lean(store, *child_proof, eq_hyps, rules_used, depth + 1)?;
            let (op_head, args) = match dag.get(base_p.rhs()) {
                Term::App(h, a) if a.len() == 2 => (h.as_str(), a.as_slice()),
                other => return Err(format!("unexpected order Congr term: {other:?}")),
            };
            let rel = if op_head == "LtRel" { "<" } else { "≤" };
            let motive = match *child_index {
                0 => format!(
                    "(fun _v : BitVec 64 => BitVec.toInt _v {rel} BitVec.toInt {})",
                    term_to_lean(dag, args[1])?
                ),
                1 => format!(
                    "(fun _v : BitVec 64 => BitVec.toInt {} {rel} BitVec.toInt _v)",
                    term_to_lean(dag, args[0])?
                ),
                idx => return Err(format!("invalid order Congr child index {idx}")),
            };
            Ok(format!("(@Eq.subst (BitVec 64) {motive} _ _ {eq_s} {base_s})"))
        }
        Justification::Trans(p1, p2) => {
            // Trans on OrderFact constructors comes from rewriting arguments via Congr
            let first = store.get(*p1);
            if first.lhs() == first.rhs() {
                lower_order_proof_to_lean(store, *p2, eq_hyps, order_hyps, rules_used, depth + 1)
            } else {
                lower_order_proof_to_lean(store, *p1, eq_hyps, order_hyps, rules_used, depth + 1)
            }
        }
        Justification::Sym(inner) => {
            lower_order_proof_to_lean(store, *inner, eq_hyps, order_hyps, rules_used, depth + 1)
        }
        other => Err(format!("unsupported order justification: {other:?}")),
    }
}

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

pub fn handle(req: &EggP1Request) -> Response {
    let start = Instant::now();
    if req.target != "mc1" && req.target != "preuse-r3" {
        return Response::unsupported(
            "outside-profile",
            format!("unknown EGG-P1 target `{}`; expected `mc1` or `preuse-r3`", req.target),
        );
    }

    // Step 1: Profile check BEFORE invoking egglog (EGG-CASE-05)
    let goal_exprs = match &req.goal {
        ProofGoal::Eq { lhs, rhs } | ProofGoal::Lt { lhs, rhs } | ProofGoal::Le { lhs, rhs } => {
            [lhs, rhs]
        }
    };
    for expr in goal_exprs {
        if let Err(msg) = check_expr_profile(expr, &req.target) {
            return Response::unsupported("outside-profile", msg);
        }
    }
    for hyp in &req.hypotheses {
        let (l, r) = match hyp {
            Hypothesis::Eq { lhs, rhs, .. }
            | Hypothesis::Lt { lhs, rhs, .. }
            | Hypothesis::Le { lhs, rhs, .. } => (lhs, rhs),
        };
        if let Err(msg) = check_expr_profile(l, &req.target) {
            return Response::unsupported("outside-profile", msg);
        }
        if let Err(msg) = check_expr_profile(r, &req.target) {
            return Response::unsupported("outside-profile", msg);
        }
    }

    // Step 2: Initialize proof-producing egglog 3.0.0 e-graph
    let mut egraph = EGraph::new_with_proofs();
    let prelude = if req.target == "preuse-r3" {
        PREUSE_PRELUDE
    } else {
        BITVEC64_PRELUDE
    };
    if let Err(err) = egraph.parse_and_run_program(None, prelude) {
        return Response::unknown(
            "producer-internal",
            format!("egglog prelude failed: {err}"),
            ProducerStats::default(),
        );
    }

    let mut eq_hyps_lean = Vec::new();
    let mut eq_hyps_preuse = Vec::new();
    let mut order_hyps_lean = Vec::new();
    let mut setup = String::new();
    for hyp in &req.hypotheses {
        match hyp {
            Hypothesis::Eq { name, lhs, rhs } => {
                let le = expr_to_egglog(lhs);
                let re = expr_to_egglog(rhs);
                setup.push_str(&format!("(union {le} {re})\n"));
                eq_hyps_lean.push((name.clone(), expr_to_lean(lhs), expr_to_lean(rhs)));
                let lp = expr_to_preuse_direct(lhs);
                let rp = expr_to_preuse_direct(rhs);
                eq_hyps_preuse.push((name.clone(), lp, rp));
            }
            Hypothesis::Lt { name, lhs, rhs } => {
                let le = expr_to_egglog(lhs);
                let re = expr_to_egglog(rhs);
                setup.push_str(&format!("(LtRel {le} {re})\n"));
                order_hyps_lean.push((
                    name.clone(),
                    "lt".to_string(),
                    expr_to_lean(lhs),
                    expr_to_lean(rhs),
                ));
            }
            Hypothesis::Le { name, lhs, rhs } => {
                let le = expr_to_egglog(lhs);
                let re = expr_to_egglog(rhs);
                setup.push_str(&format!("(LeRel {le} {re})\n"));
                order_hyps_lean.push((
                    name.clone(),
                    "le".to_string(),
                    expr_to_lean(lhs),
                    expr_to_lean(rhs),
                ));
            }
        }
    }

    let (goal_lhs, goal_rhs, goal_trigger) = match &req.goal {
        ProofGoal::Eq { lhs, rhs } => {
            let le = expr_to_egglog(lhs);
            let re = expr_to_egglog(rhs);
            setup.push_str(&format!("(let __goal_lhs {le})\n(let __goal_rhs {re})\n"));
            (
                lhs,
                rhs,
                format!("(rule ((= {le} {re})) ((GoalReached)) :name \"goal_done\")\n"),
            )
        }
        ProofGoal::Lt { lhs, rhs } => {
            let le = expr_to_egglog(lhs);
            let re = expr_to_egglog(rhs);
            setup.push_str(&format!("(let __goal_lhs {le})\n(let __goal_rhs {re})\n"));
            (
                lhs,
                rhs,
                format!("(rule ((LtRel {le} {re})) ((GoalReached)) :name \"goal_done\")\n"),
            )
        }
        ProofGoal::Le { lhs, rhs } => {
            let le = expr_to_egglog(lhs);
            let re = expr_to_egglog(rhs);
            setup.push_str(&format!("(let __goal_lhs {le})\n(let __goal_rhs {re})\n"));
            (
                lhs,
                rhs,
                format!("(rule ((LeRel {le} {re})) ((GoalReached)) :name \"goal_done\")\n"),
            )
        }
    };
    setup.push_str(&goal_trigger);

    if let Err(err) = egraph.parse_and_run_program(None, &setup) {
        return Response::unknown(
            "producer-internal",
            format!("egglog setup failed: {err}"),
            ProducerStats::default(),
        );
    }

    // Step 3: Bounded saturation loop enforcing disjoint producer budgets (EGG-CASE-02)
    let mut iterations = 0usize;
    let mut enodes = count_enodes(&mut egraph);
    let mut proved_pair: Option<(ProofStore, ProofId)> = None;

    for iter in 0..=req.budgets.max_iterations {
        if let Ok(outputs) = egraph.parse_and_run_program(None, "(prove-exists GoalReached)") {
            for out in outputs {
                if let CommandOutput::ProveExists {
                    proof_store,
                    proof_id,
                } = out
                {
                    proved_pair = Some((proof_store, proof_id));
                    break;
                }
            }
            if proved_pair.is_some() {
                break;
            }
        }
        if iter == req.budgets.max_iterations {
            break;
        }
        if enodes > req.budgets.max_enodes {
            return Response::unknown(
                "producer-exhausted",
                format!(
                    "egglog enode budget exceeded ({enodes} > {})",
                    req.budgets.max_enodes
                ),
                ProducerStats {
                    iterations,
                    enodes,
                    elapsed_ms: start.elapsed().as_millis() as u64,
                    rules_used: vec![],
                },
            );
        }
        if let Err(err) = egraph.parse_and_run_program(None, "(run 1)") {
            return Response::unknown(
                "producer-internal",
                format!("egglog run failed: {err}"),
                ProducerStats {
                    iterations,
                    enodes,
                    elapsed_ms: start.elapsed().as_millis() as u64,
                    rules_used: vec![],
                },
            );
        }
        iterations += 1;
        enodes = count_enodes(&mut egraph);
        if enodes > req.budgets.max_enodes {
            return Response::unknown(
                "producer-exhausted",
                format!(
                    "egglog enode budget exceeded ({enodes} > {})",
                    req.budgets.max_enodes
                ),
                ProducerStats {
                    iterations,
                    enodes,
                    elapsed_ms: start.elapsed().as_millis() as u64,
                    rules_used: vec![],
                },
            );
        }
    }

    let Some((store, root_id)) = proved_pair else {
        return Response::unknown(
            "producer-exhausted",
            format!(
                "goal not reached within {} iterations ({enodes} enodes)",
                req.budgets.max_iterations
            ),
            ProducerStats {
                iterations,
                enodes,
                elapsed_ms: start.elapsed().as_millis() as u64,
                rules_used: vec![],
            },
        );
    };

    // `(prove-exists GoalReached)` returns either the `goal_done` rule node or directly its
    // normalized premise proof (`Trans`/`Rule`/`Congr`/`Fiat`).
    let premise_id = match store.get(root_id).justification() {
        Justification::Rule {
            name,
            premise_proofs,
            ..
        } if name == "goal_done" && !premise_proofs.is_empty() => premise_proofs[0],
        _ => root_id,
    };

    let mut rules_used = BTreeSet::new();
    let mut lean_proof = None;
    let mut lean_theorem = None;
    let mut preuse_term = None;

    if req.target == "mc1" {
        let proof_res = match &req.goal {
            ProofGoal::Eq { .. } => {
                lower_proof_to_lean(&store, premise_id, &eq_hyps_lean, &mut rules_used, 0)
            }
            ProofGoal::Lt { .. } | ProofGoal::Le { .. } => lower_order_proof_to_lean(
                &store,
                premise_id,
                &eq_hyps_lean,
                &order_hyps_lean,
                &mut rules_used,
                0,
            ),
        };
        let lowered = match proof_res {
            Ok(s) => s,
            Err(err) => {
                return Response::unknown(
                    "producer-trace-invalid",
                    err,
                    ProducerStats {
                        iterations,
                        enodes,
                        elapsed_ms: start.elapsed().as_millis() as u64,
                        rules_used: rules_used.into_iter().collect(),
                    },
                );
            }
        };
        // Assemble complete standalone tactic-free Lean 4.35 theorem for direct kernel check.
        let mut binders = String::new();
        for v in &req.vars {
            binders.push_str(&format!(" ({v} : BitVec 64)"));
        }
        for hyp in &req.hypotheses {
            match hyp {
                Hypothesis::Eq { name, lhs, rhs } => {
                    binders.push_str(&format!(
                        " ({name} : {} = {})",
                        expr_to_lean(lhs),
                        expr_to_lean(rhs)
                    ));
                }
                Hypothesis::Lt { name, lhs, rhs } => {
                    binders.push_str(&format!(
                        " ({name} : BitVec.toInt {} < BitVec.toInt {})",
                        expr_to_lean(lhs),
                        expr_to_lean(rhs)
                    ));
                }
                Hypothesis::Le { name, lhs, rhs } => {
                    binders.push_str(&format!(
                        " ({name} : BitVec.toInt {} ≤ BitVec.toInt {})",
                        expr_to_lean(lhs),
                        expr_to_lean(rhs)
                    ));
                }
            }
        }
        let goal_prop = match &req.goal {
            ProofGoal::Eq { .. } => {
                format!("{} = {}", expr_to_lean(goal_lhs), expr_to_lean(goal_rhs))
            }
            ProofGoal::Lt { .. } => format!(
                "BitVec.toInt {} < BitVec.toInt {}",
                expr_to_lean(goal_lhs),
                expr_to_lean(goal_rhs)
            ),
            ProofGoal::Le { .. } => format!(
                "BitVec.toInt {} ≤ BitVec.toInt {}",
                expr_to_lean(goal_lhs),
                expr_to_lean(goal_rhs)
            ),
        };
        lean_theorem = Some(format!(
            "theorem egg_p1_bridge{binders} : {goal_prop} :=\n  {lowered}\n"
        ));
        lean_proof = Some(lowered);
    } else {
        let ProofGoal::Eq { .. } = &req.goal else {
            return Response::unsupported(
                "outside-profile",
                "preuse-r3 term synthesis currently lowers equality bridges; use mc1 target for Lt/Le",
            );
        };
        match lower_proof_to_preuse(
            &store,
            premise_id,
            &eq_hyps_preuse,
            req.lemma_module.as_deref(),
            &mut rules_used,
            0,
        ) {
            Ok(term) => preuse_term = Some(term),
            Err(err) => {
                return Response::unknown(
                    "producer-trace-invalid",
                    err,
                    ProducerStats {
                        iterations,
                        enodes,
                        elapsed_ms: start.elapsed().as_millis() as u64,
                        rules_used: rules_used.into_iter().collect(),
                    },
                );
            }
        }
    }

    Response {
        schema: "noble-egglog-worker/v1".to_string(),
        status: "ok".to_string(),
        category: "checked-candidate".to_string(),
        message: None,
        lean_proof,
        lean_theorem,
        preuse_term,
        ngraph_cert_steps: None,
        scoped_cert_steps: None,
        prune_unreachable: None,
        optimized_wire: None,
        wire_steps: None,
        cost_summary: None,
        stats: ProducerStats {
            iterations,
            enodes,
            elapsed_ms: start.elapsed().as_millis() as u64,
            rules_used: rules_used.into_iter().collect(),
        },
    }
}

fn expr_to_preuse_direct(expr: &Expr) -> String {
    match expr {
        Expr::Var { name } => name.clone(),
        Expr::Lit { value } => format!("{value}"),
        Expr::Add { left, right } => format!(
            "(add {} {})",
            expr_to_preuse_direct(left),
            expr_to_preuse_direct(right)
        ),
        Expr::Sub { left, right } => format!(
            "(sub {} {})",
            expr_to_preuse_direct(left),
            expr_to_preuse_direct(right)
        ),
        Expr::Mul { left, right } => format!(
            "(mul {} {})",
            expr_to_preuse_direct(left),
            expr_to_preuse_direct(right)
        ),
        Expr::Div { .. } | Expr::Effect { .. } | Expr::Pair { .. } => unreachable!(),
    }
}
