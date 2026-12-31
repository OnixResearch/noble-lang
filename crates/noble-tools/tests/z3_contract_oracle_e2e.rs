#![forbid(unsafe_code)]
//! Live end-to-end tests for the untrusted Z3 SMT-LIB2 (`QF_BV`) counterexample & loop-invariant
//! hint oracle (`crates/noble-tools/src/z3_contract_oracle.rs`, `0` TCB trust).
//!
//! Discovers `z3` strictly via `NOBLE_Z3_BIN` / `VERUS_Z3_PATH` / `PATH` (zero hardcoded paths).

use std::path::PathBuf;

use noble_tools::z3_contract_oracle::{
    compute_query_blake3, discover_z3_binary, encode_contract_check_smt2,
    parse_contract_spec_block, resolve_z3_binary_with_env, run_z3_contract_oracle,
    synthesize_loop_hints_with_z3, LoopInvariantVerdict, Z3OracleConfig, Z3OracleVerdict,
    E_Z3_CONTRACT_PARSE, MAX_PRED_DEPTH, Z3_LOOP_HINT_SCHEMA, Z3_ORACLE_HONESTY_NOTE,
    Z3_ORACLE_REPORT_SCHEMA,
};

fn live_z3_config() -> Z3OracleConfig {
    let cfg = Z3OracleConfig::new().with_timeout_secs(10);
    assert!(
        discover_z3_binary(&cfg).is_some(),
        "live Z3 binary must be discoverable via NOBLE_Z3_BIN, VERUS_Z3_PATH, or PATH"
    );
    cfg
}

fn assert_untrusted_report_invariants(
    report: &noble_tools::z3_contract_oracle::Z3ContractOracleReport,
) {
    assert_eq!(report.schema(), Z3_ORACLE_REPORT_SCHEMA);
    assert!(!report.trusted(), "Z3 report must NEVER be trusted");
    assert!(!report.admitted(), "Z3 report must NEVER set admitted=true");
    assert!(
        !report.execution_admitted(),
        "Z3 report must NEVER set execution_admitted=true"
    );
    assert_eq!(report.honesty_note(), Z3_ORACLE_HONESTY_NOTE);
    assert_eq!(report.ssa_blake3().len(), 64);
    assert_eq!(report.query_blake3().len(), 64);
    assert_eq!(
        report.query_blake3(),
        compute_query_blake3(report.ssa_blake3(), report.smt2_query().as_bytes())
    );
    let json = serde_json::to_value(report).expect("serialize Z3ContractOracleReport");
    assert_eq!(json["trusted"], serde_json::Value::Bool(false));
    assert_eq!(json["admitted"], serde_json::Value::Bool(false));
    assert_eq!(json["execution_admitted"], serde_json::Value::Bool(false));
    assert_eq!(json["schema"], Z3_ORACLE_REPORT_SCHEMA);
    assert_eq!(json["honesty_note"], Z3_ORACLE_HONESTY_NOTE);
}

#[test]
fn buggy_add_one_contract_returns_u64_max_wraparound_counterexample() {
    let src = r#"
@ensures ret > %x
fn add_one(%x: u64) -> u64 {
  %c1 = const 1
  %r = i64.add %x, %c1
  ret %r
}
"#;
    let spec = parse_contract_spec_block(src).expect("parse buggy add_one");
    let query = encode_contract_check_smt2(&spec).expect("encode QF_BV query");
    assert!(query.smt2.contains("(set-logic QF_BV)"));
    assert!(query.smt2.contains("(bvadd "));
    assert_eq!(query.checked_clauses, 1);

    let report = run_z3_contract_oracle(&spec, &live_z3_config()).expect("run live Z3");
    assert_untrusted_report_invariants(&report);
    assert_eq!(report.fn_name(), "add_one");

    match report.verdict() {
        Z3OracleVerdict::Counterexample {
            bindings,
            failing_clause,
        } => {
            assert_eq!(failing_clause, "ret > %x");
            assert_eq!(
                bindings.get("%x").copied(),
                Some(u64::MAX),
                "Z3 must catch 64-bit wraparound at %x == u64::MAX"
            );
            assert_eq!(
                bindings.get("ret").copied(),
                Some(0),
                "u64::MAX.wrapping_add(1) must evaluate to 0"
            );
        }
        other => panic!("expected concrete Counterexample for wraparound bug, got {other:?}"),
    }
}

#[test]
fn fixed_add_one_contract_returns_unsat_hint_only_and_never_admits() {
    let src = r#"
@requires %x < 0xffffffffffffffff
@ensures ret > %x
@ensures ret == %x + 1
fn add_one(%x: u64) -> u64 {
  %c1 = const 1
  %r = i64.add %x, %c1
  ret %r
}
"#;
    let spec = parse_contract_spec_block(src).expect("parse fixed add_one");
    let report = run_z3_contract_oracle(&spec, &live_z3_config()).expect("run live Z3");
    assert_untrusted_report_invariants(&report);

    match report.verdict() {
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses,
            lean_hint_skeleton,
        } => {
            assert_eq!(*checked_clauses, 2);
            assert!(lean_hint_skeleton.contains("UNTRUSTED Z3 QF_BV HINT SKELETON ONLY"));
            assert!(lean_hint_skeleton.contains("theorem hint_add_one_contract"));
            assert!(lean_hint_skeleton.contains("BitVec 64"));
            assert!(lean_hint_skeleton.contains("NobleNativeRefineExt4"));
        }
        other => panic!("expected UnsatHintOnly for fixed add_one, got {other:?}"),
    }
}

#[test]
fn multi_clause_pinpoints_exact_failing_ensures_clause() {
    let src = r#"
@requires %x < 0xffffffffffffffff
@ensures ret > %x
@ensures ret <= 100
fn add_one_bounded(%x: u64) -> u64 {
  %c1 = const 1
  %r = i64.add %x, %c1
  ret %r
}
"#;
    let spec = parse_contract_spec_block(src).expect("parse multi-clause spec");
    let report = run_z3_contract_oracle(&spec, &live_z3_config()).expect("run live Z3");
    assert_untrusted_report_invariants(&report);

    match report.verdict() {
        Z3OracleVerdict::Counterexample {
            bindings,
            failing_clause,
        } => {
            assert_eq!(failing_clause, "ret <= 100");
            let x = bindings["%x"];
            let r = bindings["ret"];
            assert!(x < u64::MAX);
            assert_eq!(r, x.wrapping_add(1));
            assert!(r > 100);
        }
        other => panic!("expected Counterexample on second clause, got {other:?}"),
    }
}

#[test]
fn bitwise_and_if_nz_branch_clamp_verified_vs_off_by_one_bug() {
    let verified_src = r#"
@ensures ret <= 255 && (ret & 0xffffffffffffff00) == 0
@ensures ((%x & %mask) <= 255) => (ret == (%x & %mask))
fn clamp_mask_ok(%x: u64, %mask: u64) -> u64 {
  %c255 = const 255
  %masked = i64.and %x, %mask
  %over = i64.ult %c255, %masked
  let mut %out = 0
  if %over {
    %out = const 255
  } else {
    %out = copy %masked
  }
  ret %out
}
"#;
    let ok_spec = parse_contract_spec_block(verified_src).expect("parse clamp_mask_ok");
    let ok_report = run_z3_contract_oracle(&ok_spec, &live_z3_config()).expect("run Z3 ok clamp");
    assert_untrusted_report_invariants(&ok_report);
    match ok_report.verdict() {
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses,
            lean_hint_skeleton,
        } => {
            assert_eq!(*checked_clauses, 2);
            assert!(lean_hint_skeleton.contains("theorem hint_clamp_mask_ok_contract"));
        }
        other => panic!("expected UnsatHintOnly for verified clamp_mask_ok, got {other:?}"),
    }

    let buggy_src = r#"
@ensures ret <= 255
fn clamp_mask_off_by_one(%x: u64, %mask: u64) -> u64 {
  %c255 = const 255
  %c256 = const 256
  %masked = i64.and %x, %mask
  %over = i64.ult %c256, %masked
  let mut %out = 0
  if %over {
    %out = const 255
  } else {
    %out = copy %masked
  }
  ret %out
}
"#;
    let bug_spec = parse_contract_spec_block(buggy_src).expect("parse clamp_mask_off_by_one");
    let bug_report =
        run_z3_contract_oracle(&bug_spec, &live_z3_config()).expect("run Z3 off-by-one clamp");
    assert_untrusted_report_invariants(&bug_report);
    match bug_report.verdict() {
        Z3OracleVerdict::Counterexample {
            bindings,
            failing_clause,
        } => {
            assert_eq!(failing_clause, "ret <= 255");
            let x = bindings["%x"];
            let mask = bindings["%mask"];
            assert_eq!(
                x & mask,
                256,
                "off-by-one threshold must leak masked == 256"
            );
            assert_eq!(bindings["ret"], 256);
        }
        other => panic!("expected exact off-by-one Counterexample, got {other:?}"),
    }
}

#[test]
fn bitwise_shift_xor_or_and_boolean_ops_contract_checks_live() {
    let src = r#"
@requires !(%x > 0xff)
@ensures ((ret >> 4) == (%x & 0x0f)) || (ret == 0)
@ensures (ret & 0x0f) == (%x ^ %x)
fn shift_pack(%x: u64) -> u64 {
  %c4 = const 4
  %cmask = const 0x0f
  %low = i64.and %x, %cmask
  %sh = i64.shl %low, %c4
  ret %sh
}
"#;
    let spec = parse_contract_spec_block(src).expect("parse shift_pack");
    let report = run_z3_contract_oracle(&spec, &live_z3_config()).expect("run live Z3 shift_pack");
    assert_untrusted_report_invariants(&report);
    assert!(matches!(
        report.verdict(),
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses: 2,
            ..
        }
    ));
}

#[test]
fn loop_invariant_hint_synthesizes_linear_invariant_and_refutes_false_candidates() {
    let synth_src = r#"
@ensures ret == 34
fn linear_accum(%unused: u64) -> u64 {
  %n = const 8
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let spec = parse_contract_spec_block(synth_src).expect("parse linear_accum");
    let cfg = live_z3_config();

    let contract_report = run_z3_contract_oracle(&spec, &cfg).expect("unrolled loop contract");
    assert_untrusted_report_invariants(&contract_report);
    assert!(matches!(
        contract_report.verdict(),
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses: 1,
            ..
        }
    ));

    let hint = synthesize_loop_hints_with_z3(&spec, &cfg).expect("synthesize linear loop hint");
    assert_eq!(hint.schema(), Z3_LOOP_HINT_SCHEMA);
    assert!(!hint.trusted());
    assert!(!hint.admitted());
    assert!(!hint.execution_admitted());
    assert_eq!(hint.honesty_note(), Z3_ORACLE_HONESTY_NOTE);
    assert_eq!(hint.acc_var(), "%acc");
    assert_eq!(hint.iter_var(), "%i");
    assert_eq!(hint.step_const(), 3);
    assert_eq!(hint.init_const(), 10);
    assert_eq!(hint.bound_const(), Some(8));

    match hint.verdict() {
        LoopInvariantVerdict::VerifiedHintOnly {
            invariant_formula,
            post_bound_formula,
            base_case_unsat,
            inductive_step_unsat,
            post_bound_unsat,
            lean_hint_text,
        } => {
            assert_eq!(invariant_formula, "%acc == 3 * %i + 10");
            assert_eq!(post_bound_formula, "%acc <= 34");
            assert!(*base_case_unsat);
            assert!(*inductive_step_unsat);
            assert!(*post_bound_unsat);
            assert!(lean_hint_text.contains("UNTRUSTED Z3 QF_BV LOOP INVARIANT HINT ONLY"));
            assert!(lean_hint_text.contains("NobleNativeRefineExt4"));
            assert!(lean_hint_text.contains("hint_linear_accum_loop_inv"));
        }
        other => panic!("expected VerifiedHintOnly loop invariant, got {other:?}"),
    }

    let false_step_src = r#"
@invariant %acc == 2 * %i + 10
fn linear_accum_bad_step(%unused: u64) -> u64 {
  %n = const 8
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let bad_step_spec = parse_contract_spec_block(false_step_src).expect("parse bad step inv");
    let bad_step_hint =
        synthesize_loop_hints_with_z3(&bad_step_spec, &cfg).expect("check false step inv");
    assert!(!bad_step_hint.trusted());
    assert!(!bad_step_hint.admitted());
    assert!(!bad_step_hint.execution_admitted());
    match bad_step_hint.verdict() {
        LoopInvariantVerdict::CandidateRefuted {
            failed_obligation,
            candidate_formula,
            counterexample,
        } => {
            assert_eq!(*failed_obligation, "inductive_step");
            assert_eq!(candidate_formula, "%acc == 2 * %i + 10");
            let iter = counterexample["%i"];
            let acc = counterexample["%acc"];
            assert!(iter < 8);
            assert_eq!(acc, 2u64.wrapping_mul(iter).wrapping_add(10));
        }
        other => panic!("expected CandidateRefuted on inductive_step, got {other:?}"),
    }

    let false_base_src = r#"
@invariant %acc == 3 * %i + 99
fn linear_accum_bad_base(%unused: u64) -> u64 {
  %n = const 8
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let bad_base_spec = parse_contract_spec_block(false_base_src).expect("parse bad base inv");
    let bad_base_hint =
        synthesize_loop_hints_with_z3(&bad_base_spec, &cfg).expect("check false base inv");
    assert!(!bad_base_hint.trusted());
    match bad_base_hint.verdict() {
        LoopInvariantVerdict::CandidateRefuted {
            failed_obligation,
            counterexample,
            ..
        } => {
            assert_eq!(*failed_obligation, "base_case");
            assert_eq!(counterexample.get("%i").copied(), Some(0));
            assert_eq!(counterexample.get("%acc").copied(), Some(10));
        }
        other => panic!("expected CandidateRefuted on base_case, got {other:?}"),
    }
}

#[test]
fn missing_z3_degrades_honestly_to_solver_unavailable_and_malformed_contracts_fail_closed() {
    let valid_src = r#"
@requires %x < 10
@ensures ret == %x + 1
fn inc(%x: u64) -> u64 {
  %c1 = const 1
  %r = i64.add %x, %c1
  ret %r
}
"#;
    let spec = parse_contract_spec_block(valid_src).expect("parse valid inc");
    let missing_cfg =
        Z3OracleConfig::new().with_z3_bin(PathBuf::from("/nonexistent/noble-missing-z3-bin"));
    assert!(discover_z3_binary(&missing_cfg).is_none());
    assert!(resolve_z3_binary_with_env(None, None, None, Some("/nonexistent-z3-dir")).is_none());

    let report = run_z3_contract_oracle(&spec, &missing_cfg).expect("honest SolverUnavailable");
    assert_untrusted_report_invariants(&report);
    assert!(matches!(
        report.verdict(),
        Z3OracleVerdict::SolverUnavailable { .. }
    ));

    let loop_src = r#"
fn simple_loop(%unused: u64) -> u64 {
  %n = const 4
  %step = const 2
  let mut %acc = 0
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let loop_spec = parse_contract_spec_block(loop_src).expect("parse simple_loop");
    let loop_hint =
        synthesize_loop_hints_with_z3(&loop_spec, &missing_cfg).expect("loop SolverUnavailable");
    assert!(!loop_hint.trusted());
    assert!(!loop_hint.admitted());
    assert!(!loop_hint.execution_admitted());
    assert!(matches!(
        loop_hint.verdict(),
        LoopInvariantVerdict::SolverUnavailable { .. }
    ));

    let malformed_cases: &[(&str, &str)] = &[
        (
            "empty_ensures",
            "@ensures   \nfn f(%x: u64) -> u64 {\n  ret %x\n}\n",
        ),
        (
            "trailing_tokens",
            "@ensures ret > %x %x\nfn f(%x: u64) -> u64 {\n  ret %x\n}\n",
        ),
        (
            "missing_cmp_op",
            "@ensures ret + 1\nfn f(%x: u64) -> u64 {\n  ret %x\n}\n",
        ),
        (
            "unknown_var",
            "@ensures ret > %unknown\nfn f(%x: u64) -> u64 {\n  ret %x\n}\n",
        ),
        (
            "ret_in_requires",
            "@requires ret > 0\n@ensures ret == %x\nfn f(%x: u64) -> u64 {\n  ret %x\n}\n",
        ),
        (
            "unknown_directive",
            "@bogus %x > 0\nfn f(%x: u64) -> u64 {\n  ret %x\n}\n",
        ),
    ];
    for &(label, bad_src) in malformed_cases {
        let err = parse_contract_spec_block(bad_src)
            .expect_err(&format!("malformed case `{label}` must fail closed"));
        assert_eq!(
            err.code, E_Z3_CONTRACT_PARSE,
            "case `{label}` must return {E_Z3_CONTRACT_PARSE}, got {err}"
        );
    }

    let deep_parens_open = "(".repeat(MAX_PRED_DEPTH + 4);
    let deep_parens_close = ")".repeat(MAX_PRED_DEPTH + 4);
    let too_deep_src = format!(
        "@ensures {deep_parens_open}ret == %x{deep_parens_close}\nfn f(%x: u64) -> u64 {{\n  ret %x\n}}\n"
    );
    let deep_err = parse_contract_spec_block(&too_deep_src).expect_err("deep nesting must fail");
    assert_eq!(deep_err.code, E_Z3_CONTRACT_PARSE);
}
