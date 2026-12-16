#![forbid(unsafe_code)]

mod babble;
mod contract_prove;
mod egg_p1;
mod ngraph_opt;
mod protocol;
mod wire_opt;

use std::io::Read as _;

use protocol::{ProducerStats, Request, Response};

fn dispatch(req: &Request) -> Response {
    match req {
        Request::EggP1(r) => egg_p1::handle(r),
        Request::ContractProve(r) => contract_prove::handle(r),
        Request::NgraphOpt(r) => ngraph_opt::handle(r),
        Request::WireOpt(r) => wire_opt::handle(r),
        Request::BabbleExtract(r) => babble::handle(r),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let input = if args.len() == 3 && args[1] == "--request" {
        match std::fs::read_to_string(&args[2]) {
            Ok(s) => s,
            Err(err) => {
                let resp = Response::unknown(
                    "producer-internal",
                    format!("failed reading request file: {err}"),
                    ProducerStats::default(),
                );
                println!("{}", serde_json::to_string(&resp).unwrap_or_default());
                std::process::exit(2);
            }
        }
    } else if args.len() == 2 && args[1] == "--version" {
        println!("noble-egglog-worker 0.1.0 (egglog 3.0.0)");
        return;
    } else {
        let mut buf = String::new();
        if let Err(err) = std::io::stdin().read_to_string(&mut buf) {
            let resp = Response::unknown(
                "producer-internal",
                format!("failed reading stdin: {err}"),
                ProducerStats::default(),
            );
            println!("{}", serde_json::to_string(&resp).unwrap_or_default());
            std::process::exit(2);
        }
        buf
    };

    let req: Request = match serde_json::from_str(&input) {
        Ok(r) => r,
        Err(err) => {
            let resp = Response::unknown(
                "producer-internal",
                format!("invalid JSON request: {err}"),
                ProducerStats::default(),
            );
            println!("{}", serde_json::to_string(&resp).unwrap_or_default());
            std::process::exit(2);
        }
    };

    let resp = dispatch(&req);
    println!("{}", serde_json::to_string(&resp).unwrap_or_default());
}

#[cfg(test)]
mod tests {
    use super::*;
    use protocol::*;

    fn var(s: &str) -> Expr {
        Expr::Var {
            name: s.to_string(),
        }
    }
    fn add(l: Expr, r: Expr) -> Expr {
        Expr::Add {
            left: Box::new(l),
            right: Box::new(r),
        }
    }
    fn mul(l: Expr, r: Expr) -> Expr {
        Expr::Mul {
            left: Box::new(l),
            right: Box::new(r),
        }
    }

    #[test]
    fn egg_case_04_mc1_and_preuse_bitvec_bridge() {
        // ((a + b) * c) = (c * b + c * a)
        let lhs = mul(add(var("a"), var("b")), var("c"));
        let rhs = add(mul(var("c"), var("b")), mul(var("c"), var("a")));
        let mc1_resp = dispatch(&Request::EggP1(EggP1Request {
            target: "mc1".to_string(),
            vars: vec!["a".into(), "b".into(), "c".into()],
            goal: ProofGoal::Eq {
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },
            hypotheses: vec![],
            lemma_module: None,
            budgets: Budgets::default(),
        }));
        assert_eq!(mc1_resp.status, "ok", "mc1 resp: {mc1_resp:?}");
        assert!(mc1_resp.lean_theorem.is_some());

        let preuse_resp = dispatch(&Request::EggP1(EggP1Request {
            target: "preuse-r3".to_string(),
            vars: vec!["a".into(), "b".into(), "c".into()],
            goal: ProofGoal::Eq { lhs, rhs },
            hypotheses: vec![],
            lemma_module: Some("bv64-algebra@1".to_string()),
            budgets: Budgets::default(),
        }));
        assert_eq!(preuse_resp.status, "ok", "preuse resp: {preuse_resp:?}");
        let term = preuse_resp.preuse_term.unwrap();
        assert!(term.contains("bv64-algebra@1") || term.contains("bv-add-comm"));
    }

    #[test]
    fn egg_case_04_contextual_facts_and_lt_le_datalog() {
        // Given h0: y = a + b, h1: x < b + a, h2: y <= z, prove x < z
        let resp = dispatch(&Request::EggP1(EggP1Request {
            target: "mc1".to_string(),
            vars: vec!["a".into(), "b".into(), "x".into(), "y".into(), "z".into()],
            goal: ProofGoal::Lt {
                lhs: var("x"),
                rhs: var("z"),
            },
            hypotheses: vec![
                Hypothesis::Eq {
                    name: "h0".into(),
                    lhs: var("y"),
                    rhs: add(var("a"), var("b")),
                },
                Hypothesis::Lt {
                    name: "h1".into(),
                    lhs: var("x"),
                    rhs: add(var("b"), var("a")),
                },
                Hypothesis::Le {
                    name: "h2".into(),
                    lhs: var("y"),
                    rhs: var("z"),
                },
            ],
            lemma_module: None,
            budgets: Budgets::default(),
        }));
        assert_eq!(resp.status, "ok", "contextual lt resp: {resp:?}");
        let thm = resp.lean_theorem.unwrap();
        assert!(thm.contains("Int.lt_of_lt_of_le"));
    }

    #[test]
    fn egg_case_02_producer_exhaustion() {
        let lhs = mul(add(var("a"), var("b")), var("c"));
        let rhs = add(mul(var("c"), var("b")), mul(var("c"), var("a")));
        let resp = dispatch(&Request::EggP1(EggP1Request {
            target: "mc1".to_string(),
            vars: vec!["a".into(), "b".into(), "c".into()],
            goal: ProofGoal::Eq { lhs, rhs },
            hypotheses: vec![],
            lemma_module: None,
            budgets: Budgets {
                max_iterations: 0,
                max_enodes: 100,
                max_steps: 10,
            },
        }));
        assert_eq!(resp.status, "unknown");
        assert_eq!(resp.category, "producer-exhausted");
    }

    #[test]
    fn egg_case_05_outside_profile_refusals() {
        let resp = dispatch(&Request::EggP1(EggP1Request {
            target: "preuse-r3".to_string(),
            vars: vec!["a".into()],
            goal: ProofGoal::Eq {
                lhs: Expr::Effect {
                    name: "test.emit".into(),
                },
                rhs: var("a"),
            },
            hypotheses: vec![],
            lemma_module: None,
            budgets: Budgets::default(),
        }));
        assert_eq!(resp.status, "unsupported");
        assert_eq!(resp.category, "outside-profile");

        let f32_resp = dispatch(&Request::NgraphOpt(NgraphOptRequest {
            profile: "ngraph-f32/0".to_string(),
            nodes: vec![NgraphNode::F32Op {
                name: "f32.add".into(),
            }],
            outputs: vec![0],
            input_facts: vec![],
            cost_model: CostModel::Nodes,
            budgets: Budgets::default(),
        }));
        assert_eq!(f32_resp.status, "unsupported");
        assert_eq!(f32_resp.category, "outside-profile");
    }

    #[test]
    fn egg_case_06_and_07_ngraph_algebra_and_guarded_datalog() {
        // EGG-CASE-06: ((x * 2) + (x * 2)) + 0 under u32-pair cost model
        let resp = dispatch(&Request::NgraphOpt(NgraphOptRequest {
            profile: "ngraph-i64/0".to_string(),
            nodes: vec![
                NgraphNode::Input { slot: 0 },
                NgraphNode::Const { value: 2 },
                NgraphNode::I64Mul { a: 0, b: 1 },
                NgraphNode::I64Mul { a: 0, b: 1 },
                NgraphNode::I64Add { a: 2, b: 3 },
                NgraphNode::Const { value: 0 },
                NgraphNode::I64Add { a: 4, b: 5 },
            ],
            outputs: vec![6],
            input_facts: vec![],
            cost_model: CostModel::U32Pair,
            budgets: Budgets::default(),
        }));
        assert_eq!(resp.status, "ok");
        let steps = resp.ngraph_cert_steps.unwrap();
        assert!(steps.iter().any(|s| s.rule_token == 15)); // ShareDuplicate CSE
        assert!(steps.iter().any(|s| s.rule_token == 5)); // NeutralAddRight
        assert!(steps.iter().any(|s| s.rule_token == 13)); // MulTwoToAdd under u32-pair
        let cs = resp.cost_summary.unwrap();
        assert!(cs.opt_model_cost < cs.orig_model_cost);

        // EGG-CASE-07a: (a / b) * 0 refuses mul_zero erasure
        let div_resp = dispatch(&Request::NgraphOpt(NgraphOptRequest {
            profile: "ngraph-i64/0".to_string(),
            nodes: vec![
                NgraphNode::Input { slot: 0 },
                NgraphNode::Input { slot: 1 },
                NgraphNode::I64Div { a: 0, b: 1 },
                NgraphNode::Const { value: 0 },
                NgraphNode::I64Mul { a: 2, b: 3 },
            ],
            outputs: vec![4],
            input_facts: vec![],
            cost_model: CostModel::Nodes,
            budgets: Budgets::default(),
        }));
        assert_eq!(div_resp.status, "unsupported");

        // EGG-CASE-07b: guard_dominates Datalog folds ONLY nodes AFTER the guard
        let guarded_resp = dispatch(&Request::NgraphOpt(NgraphOptRequest {
            profile: "ngraph-i64/0".to_string(),
            nodes: vec![
                NgraphNode::Input { slot: 0 },
                NgraphNode::Const { value: 10 },
                NgraphNode::I64Add { a: 0, b: 1 }, // node 2 BEFORE guard 3 -> MUST NOT fold!
                NgraphNode::GuardExact {
                    value_node: 0,
                    exact: 5,
                },
                NgraphNode::I64Add { a: 0, b: 1 }, // node 4 AFTER guard 3 -> folds to 15!
            ],
            outputs: vec![2, 4],
            input_facts: vec![],
            cost_model: CostModel::Nodes,
            budgets: Budgets::default(),
        }));
        assert_eq!(guarded_resp.status, "ok");
        let scoped = guarded_resp.scoped_cert_steps.unwrap();
        assert_eq!(scoped.len(), 1);
        assert_eq!(scoped[0].node, 4);
        assert_eq!(scoped[0].claimed, 15);
    }

    #[test]
    fn egg_case_09_wire_flattening_and_reflect_and_resource_guards() {
        // Build 64-deep left-nested pure compose chain (O11-2 cliff!)
        let mut chain = WireExpr::Atom {
            name: "inc".into(),
            has_effect: false,
            trapping: false,
            is_data: true,
            alloc_cost: 0,
            step_cost: 1,
        };
        for _ in 0..63 {
            chain = WireExpr::Compose {
                left: Box::new(chain),
                right: Box::new(WireExpr::Atom {
                    name: "inc".into(),
                    has_effect: false,
                    trapping: false,
                    is_data: true,
                    alloc_cost: 0,
                    step_cost: 1,
                }),
            };
        }
        let resp = dispatch(&Request::WireOpt(WireOptRequest {
            expr: chain,
            budgets: Budgets::default(),
        }));
        assert_eq!(resp.status, "ok");
        let cs = resp.cost_summary.unwrap();
        assert_eq!(cs.orig_depth, 63);
        assert_eq!(cs.opt_depth, 6); // log2(64) = 6!
        assert!(cs.opt_alloc_cost <= cs.orig_alloc_cost);
        assert!(cs.opt_step_cost <= cs.orig_step_cost);

        // Reflected compose tree MUST stay byte-for-byte unchanged
        let reflected = WireExpr::Reflect {
            body: Box::new(WireExpr::Compose {
                left: Box::new(WireExpr::Id),
                right: Box::new(WireExpr::Swap),
            }),
        };
        let rresp = dispatch(&Request::WireOpt(WireOptRequest {
            expr: reflected.clone(),
            budgets: Budgets::default(),
        }));
        assert_eq!(rresp.optimized_wire.unwrap(), reflected);

        // Non-Data (linear Resource) dup;drop MUST NOT be rewritten
        let linear = WireExpr::Compose {
            left: Box::new(WireExpr::Dup { is_data: false }),
            right: Box::new(WireExpr::Drop { is_data: false }),
        };
        let lresp = dispatch(&Request::WireOpt(WireOptRequest {
            expr: linear.clone(),
            budgets: Budgets::default(),
        }));
        assert_eq!(lresp.optimized_wire.unwrap(), linear);
    }

    #[test]
    fn egg_datalog_range_bit_grid_proofs() {
        // 1. Range interval transfer + weakening (guard elimination):
        //    0 <= x <= 10, 0 <= y <= 20 => 5 <= (x + y) + 5 <= 35
        let expr = add(add(var("x"), var("y")), Expr::Lit { value: 5 });
        let rresp = dispatch(&Request::EggP1(EggP1Request {
            target: "mc1".into(),
            vars: vec!["x".into(), "y".into()],
            goal: ProofGoal::InRange {
                expr: expr.clone(),
                lo: 0,
                hi: 40,
            },
            hypotheses: vec![
                Hypothesis::InRange {
                    name: "hx".into(),
                    expr: var("x"),
                    lo: 0,
                    hi: 10,
                },
                Hypothesis::InRange {
                    name: "hy".into(),
                    expr: var("y"),
                    lo: 0,
                    hi: 20,
                },
            ],
            lemma_module: None,
            budgets: Budgets::default(),
        }));
        assert_eq!(rresp.status, "ok", "range resp: {rresp:?}");
        assert!(rresp.lean_theorem.unwrap().contains("bv64_range_add"));

        // 2. Exact bit theory: IsBit(a) /\ InRange(b, 0, 1) => IsBit(a * b)
        let bresp = dispatch(&Request::EggP1(EggP1Request {
            target: "mc1".into(),
            vars: vec!["a".into(), "b".into()],
            goal: ProofGoal::IsBit {
                expr: mul(var("a"), var("b")),
            },
            hypotheses: vec![
                Hypothesis::IsBit {
                    name: "ha".into(),
                    expr: var("a"),
                },
                Hypothesis::InRange {
                    name: "hb".into(),
                    expr: var("b"),
                    lo: 0,
                    hi: 1,
                },
            ],
            lemma_module: None,
            budgets: Budgets::default(),
        }));
        assert_eq!(bresp.status, "ok", "bit resp: {bresp:?}");
        assert!(bresp.lean_theorem.unwrap().contains("bv64_bit_mul"));

        // 3. Power-of-2 grid alignment: 2^3 | a, 2^2 | b => 2^4 | (a * b + 16)
        let gexpr = add(mul(var("a"), var("b")), Expr::Lit { value: 16 });
        let gresp = dispatch(&Request::EggP1(EggP1Request {
            target: "mc1".into(),
            vars: vec!["a".into(), "b".into()],
            goal: ProofGoal::OnGrid {
                expr: gexpr,
                log2: 4,
            },
            hypotheses: vec![
                Hypothesis::OnGrid {
                    name: "ha".into(),
                    expr: var("a"),
                    log2: 3,
                },
                Hypothesis::OnGrid {
                    name: "hb".into(),
                    expr: var("b"),
                    log2: 2,
                },
            ],
            lemma_module: None,
            budgets: Budgets::default(),
        }));
        assert_eq!(gresp.status, "ok", "grid resp: {gresp:?}");
        assert!(gresp.lean_theorem.unwrap().contains("bv64_grid_add"));
    }

    #[test]
    fn egg_contract_prove_mc1_obligation() {
        let obl = r#"
import NobleContracts
import NobleContracts.Expression

open NobleContracts
namespace MC1Obligation

def irRevision : Nat := 1
def semanticRevision : Nat := 0
def node_0 : Op := .word 4
def node_1 : Op := .lit (.i64 (BitVec.ofInt 64 (5)))
def node_2 : Op := .word 4
def program : List Op := [node_0, node_1, node_2]

def inputTypes : List Ty := [.i64, .i64]
def outputTypes : List Ty := [.i64]
def paramTypes : List Ty := []
def expression_0 : Term := .i64 (0)
def expression_1 : Term := .input 0
def expression_2 : Term := .le expression_0 expression_1
def expression_3 : Term := .i64 (10)
def expression_4 : Term := .le expression_1 expression_3
def expression_5 : Term := .and expression_2 expression_4
def expression_6 : Term := .input 1
def expression_7 : Term := .le expression_0 expression_6
def expression_8 : Term := .i64 (20)
def expression_9 : Term := .le expression_6 expression_8
def expression_10 : Term := .and expression_7 expression_9
def expression_11 : Term := .and expression_5 expression_10
def expression_12 : Term := .i64 (5)
def expression_13 : Term := .output 0
def expression_14 : Term := .le expression_12 expression_13
def expression_15 : Term := .i64 (35)
def expression_16 : Term := .le expression_13 expression_15
def expression_17 : Term := .and expression_14 expression_16
def precondition : Term := expression_11
def postcondition : Term := expression_17
def claim : Prop := exportedClaim program inputTypes outputTypes paramTypes
  (Holds precondition) (Holds postcondition)

end MC1Obligation
"#;
        let resp = dispatch(&Request::ContractProve(ContractProveRequest {
            obligation_lean: obl.to_string(),
            budgets: Budgets::default(),
        }));
        assert_eq!(resp.status, "ok", "contract-prove resp: {resp:?}");
        let lean = resp.lean_theorem.unwrap();
        assert!(lean.contains("theorem proof : MC1Obligation.claim"));
        assert!(lean.contains("bv64_range_add"));
    }
}
