#![forbid(unsafe_code)]
//! Live end-to-end tests for the untrusted Z3 SMT-LIB2 (`QF_BV`) counterexample & loop-invariant
//! hint oracle (`crates/noble-tools/src/z3_contract_oracle.rs`, `0` TCB trust).
//!
//! Discovers `z3` strictly via `NOBLE_Z3_BIN` / `VERUS_Z3_PATH` / `PATH` (zero hardcoded paths).

use std::fs;
use std::path::PathBuf;

use noble_tools::z3_contract_oracle::{
    compute_query_blake3, discover_z3_binary, encode_contract_check_smt2,
    parse_contract_spec_block, resolve_z3_binary_with_env, run_z3_contract_oracle,
    synthesize_behavioral_loop_hint_with_z3, synthesize_loop_hints_with_z3, LoopInvariantVerdict,
    Z3OracleConfig, Z3OracleVerdict, E_Z3_CONTRACT_PARSE, E_Z3_UNSUPPORTED_STMT, MAX_PRED_DEPTH,
    Z3_BEHAVIORAL_LOOP_HINT_SCHEMA, Z3_LOOP_HINT_SCHEMA, Z3_ORACLE_HONESTY_NOTE,
    Z3_ORACLE_REPORT_SCHEMA,
};

fn live_z3_config() -> Z3OracleConfig {
    let cfg = Z3OracleConfig::new().with_timeout_secs(10);
    assert!(
        discover_z3_binary(&cfg).is_some(),
        "live Z3 binary must be discoverable via NOBLE_Z3_BIN, VERUS_Z3_PATH, or PATH (`z3` or `verus`/../libexec/verus/z3)"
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

#[test]
fn h3_break_if_guards_same_iteration_tail_and_preserves_iter_slot() {
    let cfg = live_z3_config();

    let break_valid_src = r#"
@requires %x <= 5
@ensures ret == %x
fn break_mid_iter_ok(%x: u64) -> u64 {
  %n = const 5
  %one = const 1
  let mut %acc = 0
  for %i in 0..%n {
    %stop = i64.eq %i, %x
    break_if %stop
    %tmp = const 1
    %acc = i64.add %acc, %tmp
  }
  ret %acc
}
"#;
    let valid_spec = parse_contract_spec_block(break_valid_src).expect("parse break_mid_iter_ok");
    let valid_report = run_z3_contract_oracle(&valid_spec, &cfg).expect("run Z3 break_mid_iter_ok");
    assert_untrusted_report_invariants(&valid_report);
    assert!(
        matches!(
            valid_report.verdict(),
            Z3OracleVerdict::UnsatHintOnly {
                checked_clauses: 1,
                ..
            }
        ),
        "statement after break_if must not run on the breaking iteration, got {:?}",
        valid_report.verdict()
    );

    let break_cex_src = r#"
@requires %x < 5
@ensures ret == %x + 1
fn break_mid_iter_cex(%x: u64) -> u64 {
  %n = const 5
  %one = const 1
  let mut %acc = 0
  for %i in 0..%n {
    %stop = i64.eq %i, %x
    break_if %stop
    %acc = i64.add %acc, %one
  }
  ret %acc
}
"#;
    let cex_spec = parse_contract_spec_block(break_cex_src).expect("parse break_mid_iter_cex");
    let cex_report = run_z3_contract_oracle(&cex_spec, &cfg).expect("run Z3 break_mid_iter_cex");
    assert_untrusted_report_invariants(&cex_report);
    match cex_report.verdict() {
        Z3OracleVerdict::Counterexample {
            bindings,
            failing_clause,
        } => {
            assert_eq!(failing_clause, "ret == %x + 1");
            let x = bindings["%x"];
            assert!(x < 5);
            assert_eq!(
                bindings["ret"], x,
                "breaking iteration must leave acc at x, not x + 1"
            );
        }
        other => panic!("expected Counterexample proving break_if stops tail, got {other:?}"),
    }

    let break_in_branch_src = r#"
@requires %x <= 5
@ensures ret == %x
fn break_inside_if_ok(%x: u64) -> u64 {
  %n = const 5
  %one = const 1
  let mut %acc = 0
  for %i in 0..%n {
    %stop = i64.eq %i, %x
    if %stop {
      break_if %one
    } else {
      %noop = const 0
    }
    %acc = i64.add %acc, %one
  }
  ret %acc
}
"#;
    let branch_spec =
        parse_contract_spec_block(break_in_branch_src).expect("parse break_inside_if_ok");
    let branch_report =
        run_z3_contract_oracle(&branch_spec, &cfg).expect("run Z3 break_inside_if_ok");
    assert!(matches!(
        branch_report.verdict(),
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses: 1,
            ..
        }
    ));

    let break_iter_src = r#"
@requires %x < 5
@ensures ret == %x
fn break_preserves_iter(%x: u64) -> u64 {
  %n = const 5
  let mut %i = 99
  for %i in 0..%n {
    %stop = i64.eq %i, %x
    break_if %stop
  }
  ret %i
}
"#;
    let break_iter_spec =
        parse_contract_spec_block(break_iter_src).expect("parse break_preserves_iter");
    let break_iter_report =
        run_z3_contract_oracle(&break_iter_spec, &cfg).expect("run Z3 break_preserves_iter");
    assert!(matches!(
        break_iter_report.verdict(),
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses: 1,
            ..
        }
    ));
}

#[test]
fn h3_for_loop_iter_slot_zero_trip_and_normal_exit_match_evaluator() {
    let cfg = live_z3_config();

    let zero_trip_src = r#"
@ensures ret == 0
fn zero_trip_iter(%unused: u64) -> u64 {
  %n = const 0
  %one = const 1
  let mut %i = 99
  let mut %acc = 7
  for %i in 0..%n {
    %acc = i64.add %acc, %one
  }
  ret %i
}
"#;
    let zero_spec = parse_contract_spec_block(zero_trip_src).expect("parse zero_trip_iter");
    let zero_report = run_z3_contract_oracle(&zero_spec, &cfg).expect("run Z3 zero_trip_iter");
    assert_untrusted_report_invariants(&zero_report);
    assert!(matches!(
        zero_report.verdict(),
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses: 1,
            ..
        }
    ));

    let normal_exit_ok_src = r#"
@ensures ret == 4
fn normal_exit_iter_ok(%unused: u64) -> u64 {
  %n = const 4
  %one = const 1
  let mut %i = 99
  let mut %acc = 0
  for %i in 0..%n {
    %acc = i64.add %acc, %one
  }
  ret %i
}
"#;
    let normal_ok_spec =
        parse_contract_spec_block(normal_exit_ok_src).expect("parse normal_exit_iter_ok");
    let normal_ok_report =
        run_z3_contract_oracle(&normal_ok_spec, &cfg).expect("run Z3 normal_exit_iter_ok");
    assert!(matches!(
        normal_ok_report.verdict(),
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses: 1,
            ..
        }
    ));

    let normal_exit_off_by_one_src = r#"
@ensures ret == 3
fn normal_exit_iter_bug(%unused: u64) -> u64 {
  %n = const 4
  %one = const 1
  let mut %i = 99
  let mut %acc = 0
  for %i in 0..%n {
    %acc = i64.add %acc, %one
  }
  ret %i
}
"#;
    let normal_bug_spec =
        parse_contract_spec_block(normal_exit_off_by_one_src).expect("parse normal_exit_iter_bug");
    let normal_bug_report =
        run_z3_contract_oracle(&normal_bug_spec, &cfg).expect("run Z3 normal_exit_iter_bug");
    match normal_bug_report.verdict() {
        Z3OracleVerdict::Counterexample { bindings, .. } => {
            assert_eq!(
                bindings.get("ret").copied(),
                Some(4),
                "normal exit iter_slot must equal trip_count (4), not trip_count - 1"
            );
        }
        other => panic!("expected Counterexample with ret == 4, got {other:?}"),
    }
}

#[test]
fn h4_loop_hint_rejects_extra_body_stmts_and_pre_loop_mutations() {
    let cfg = live_z3_config();

    let unsupported_body_cases: &[(&str, &str)] = &[
        (
            "extra_mul_after_add",
            r#"
fn non_linear_mul(%unused: u64) -> u64 {
  %n = const 4
  %step = const 3
  %two = const 2
  let mut %acc = 1
  for %i in 0..%n {
    %acc = i64.add %acc, %step
    %acc = i64.mul %acc, %two
  }
  ret %acc
}
"#,
        ),
        (
            "second_add_in_body",
            r#"
fn double_add(%unused: u64) -> u64 {
  %n = const 4
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#,
        ),
        (
            "break_if_in_body",
            r#"
fn linear_with_break(%cond: u64) -> u64 {
  %n = const 4
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
    break_if %cond
  }
  ret %acc
}
"#,
        ),
        (
            "if_nz_in_body",
            r#"
fn linear_with_if(%cond: u64) -> u64 {
  %n = const 4
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
    if %cond {
      %acc = const 0
    } else {
      %acc = copy %acc
    }
  }
  ret %acc
}
"#,
        ),
        (
            "exponential_self_add",
            r#"
fn self_double(%unused: u64) -> u64 {
  %n = const 4
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %acc
  }
  ret %acc
}
"#,
        ),
        (
            "pre_loop_acc_binop_mutation",
            r#"
fn pre_loop_mutated_acc(%x: u64) -> u64 {
  %n = const 4
  %step = const 3
  let mut %acc = 10
  %acc = i64.add %acc, %x
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#,
        ),
        (
            "pre_loop_acc_copy_param",
            r#"
fn pre_loop_copied_acc(%x: u64) -> u64 {
  %n = const 4
  %step = const 3
  let mut %acc = 10
  %acc = copy %x
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#,
        ),
        (
            "pre_loop_acc_branch_mutation",
            r#"
fn pre_loop_branched_acc(%cond: u64) -> u64 {
  %n = const 4
  %step = const 3
  let mut %acc = 10
  if %cond {
    %acc = const 20
  } else {
    %acc = const 10
  }
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#,
        ),
    ];

    for &(label, src) in unsupported_body_cases {
        let spec = parse_contract_spec_block(src).expect(label);
        let err = synthesize_loop_hints_with_z3(&spec, &cfg)
            .expect_err(&format!("case `{label}` must fail closed"));
        assert_eq!(
            err.code, E_Z3_UNSUPPORTED_STMT,
            "case `{label}` must return {E_Z3_UNSUPPORTED_STMT}, got {err}"
        );
    }

    // Positive check: pre-loop constant fold + temp-copy update body works cleanly.
    let valid_pre_fold_src = r#"
fn pre_fold_temp_copy(%unused: u64) -> u64 {
  %n = const 4
  %step = const 3
  %c5 = const 5
  let mut %acc = 10
  %acc = i64.add %acc, %c5
  for %i in 0..%n {
    %tmp = i64.add %acc, %step
    %acc = copy %tmp
  }
  ret %acc
}
"#;
    let valid_spec = parse_contract_spec_block(valid_pre_fold_src).expect("parse pre_fold");
    let hint = synthesize_loop_hints_with_z3(&valid_spec, &cfg).expect("synthesize pre_fold");
    assert_eq!(hint.init_const(), 15);
    assert_eq!(hint.step_const(), 3);
    assert!(matches!(
        hint.verdict(),
        LoopInvariantVerdict::VerifiedHintOnly {
            ref invariant_formula,
            ref post_bound_formula,
            ..
        } if invariant_formula == "%acc == 3 * %i + 15" && post_bound_formula == "%acc <= 27"
    ));
}

#[test]
fn h4_symbolic_bound_wraparound_caught_and_non_param_local_bound_resolved() {
    let cfg = live_z3_config();

    // Unbounded symbolic param trip count MUST be refuted on 64-bit wraparound (`no_wrap_64`).
    let unbounded_sym_src = r#"
fn sym_wrap_unbounded(%n: u64) -> u64 {
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let unbounded_spec =
        parse_contract_spec_block(unbounded_sym_src).expect("parse sym_wrap_unbounded");
    let unbounded_hint =
        synthesize_loop_hints_with_z3(&unbounded_spec, &cfg).expect("run sym_wrap_unbounded");
    assert!(!unbounded_hint.trusted());
    assert_eq!(unbounded_hint.bound_const(), None);
    match unbounded_hint.verdict() {
        LoopInvariantVerdict::CandidateRefuted {
            failed_obligation,
            counterexample,
            ..
        } => {
            assert_eq!(*failed_obligation, "no_wrap_64");
            let n_val = counterexample["%n"];
            assert!(
                10u128 + 3u128 * u128::from(n_val) > u128::from(u64::MAX),
                "counterexample %n={n_val} must witness true 64-bit unsigned overflow"
            );
        }
        other => panic!("expected CandidateRefuted on no_wrap_64, got {other:?}"),
    }

    // Guarded symbolic param trip count via `@requires` succeeds and emits explicit Lean no-wrap.
    let guarded_sym_src = r#"
@requires %n <= 1000
fn sym_wrap_guarded(%n: u64) -> u64 {
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let guarded_spec = parse_contract_spec_block(guarded_sym_src).expect("parse sym_wrap_guarded");
    let guarded_hint =
        synthesize_loop_hints_with_z3(&guarded_spec, &cfg).expect("run sym_wrap_guarded");
    match guarded_hint.verdict() {
        LoopInvariantVerdict::VerifiedHintOnly {
            post_bound_formula,
            lean_hint_text,
            ..
        } => {
            assert!(post_bound_formula.contains("10 + 3 * %n < 2^64"));
            assert!(lean_hint_text.contains("def hint_sym_wrap_guarded_no_wrap (n : BitVec 64)"));
            assert!(lean_hint_text.contains("10 + 3 * n.toNat < 2 ^ 64"));
        }
        other => panic!("expected VerifiedHintOnly for guarded symbolic bound, got {other:?}"),
    }

    // Non-param local `count_slot` masked to `<= 15`: resolved cleanly with 0 undeclared SMT syms.
    let local_bound_ok_src = r#"
fn local_masked_bound(%x: u64) -> u64 {
  %mask = const 15
  %n = i64.and %x, %mask
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let local_ok_spec =
        parse_contract_spec_block(local_bound_ok_src).expect("parse local_masked_bound");
    let local_ok_hint =
        synthesize_loop_hints_with_z3(&local_ok_spec, &cfg).expect("run local_masked_bound");
    assert_eq!(local_ok_hint.bound_const(), None);
    match local_ok_hint.verdict() {
        LoopInvariantVerdict::VerifiedHintOnly { lean_hint_text, .. } => {
            assert!(lean_hint_text.contains("def hint_local_masked_bound_no_wrap (n : BitVec 64)"));
        }
        other => {
            panic!("expected VerifiedHintOnly for masked non-param local count_slot, got {other:?}")
        }
    }

    // Non-param local `count_slot` that CAN wrap: caught by `no_wrap_64` (never `Unknown`/undeclared).
    let local_bound_wrap_src = r#"
fn local_unbounded_wrap(%x: u64) -> u64 {
  %one = const 1
  %n = i64.add %x, %one
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let local_wrap_spec =
        parse_contract_spec_block(local_bound_wrap_src).expect("parse local_unbounded_wrap");
    let local_wrap_hint =
        synthesize_loop_hints_with_z3(&local_wrap_spec, &cfg).expect("run local_unbounded_wrap");
    match local_wrap_hint.verdict() {
        LoopInvariantVerdict::CandidateRefuted {
            failed_obligation,
            counterexample,
            ..
        } => {
            assert_eq!(*failed_obligation, "no_wrap_64");
            let x_val = counterexample["%x"];
            let n_val = counterexample["%n"];
            assert_eq!(n_val, x_val.wrapping_add(1));
            assert!(10u128 + 3u128 * u128::from(n_val) > u128::from(u64::MAX));
        }
        other => {
            panic!("expected CandidateRefuted(no_wrap_64) for non-param local wrap, got {other:?}")
        }
    }
}

#[test]
fn m6_immutable_let_pre_bounds_all_invariants_and_dotted_ident_rejection() {
    let cfg = live_z3_config();

    // 1. Immutable `let %x =` bindings are recorded in slot tables and work end-to-end.
    let immutable_let_src = r#"
@ensures ret == 34
@invariant %acc == 3 * %i + 10
fn immutable_let_loop(%unused: u64) -> u64 {
  let %n = const 8
  let %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let let_spec = parse_contract_spec_block(immutable_let_src).expect("parse immutable let");
    assert!(let_spec.name_to_slot.contains_key("%n"));
    assert!(let_spec.name_to_slot.contains_key("%step"));
    let let_report = run_z3_contract_oracle(&let_spec, &cfg).expect("run Z3 immutable let");
    assert!(matches!(
        let_report.verdict(),
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses: 1,
            ..
        }
    ));
    let let_hint = synthesize_loop_hints_with_z3(&let_spec, &cfg).expect("hint immutable let");
    assert!(matches!(
        let_hint.verdict(),
        LoopInvariantVerdict::VerifiedHintOnly { .. }
    ));

    // 2. `build_loop_vc_header` enforces `@pre arg_bounds` preconditions in loop VCs.
    let pre_bound_loop_src = r#"
@pre arg_bounds 0 0 100
@invariant %acc == 3 * %i + 10
@invariant %acc <= 310
fn loop_uses_pre_bounds(%n: u64) -> u64 {
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let pre_spec = parse_contract_spec_block(pre_bound_loop_src).expect("parse @pre loop");
    let pre_hint = synthesize_loop_hints_with_z3(&pre_spec, &cfg).expect("verify @pre loop");
    match pre_hint.verdict() {
        LoopInvariantVerdict::VerifiedHintOnly {
            invariant_formula,
            lean_hint_text,
            ..
        } => {
            assert_eq!(invariant_formula, "%acc == 3 * %i + 10 && %acc <= 310");
            assert!(lean_hint_text.contains("∧"));
            assert!(lean_hint_text.contains("hint_loop_uses_pre_bounds_no_wrap"));
        }
        other => panic!("expected VerifiedHintOnly using @pre arg_bounds, got {other:?}"),
    }

    // 3. ALL `@invariant` clauses are checked (never silently dropping clauses after `.first()`).
    let second_inv_false_base_src = r#"
@invariant %acc == 3 * %i + 10
@invariant %acc == 999
fn second_inv_bad_base(%unused: u64) -> u64 {
  %n = const 8
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let bad_base_spec =
        parse_contract_spec_block(second_inv_false_base_src).expect("parse second_inv_bad_base");
    let bad_base_hint =
        synthesize_loop_hints_with_z3(&bad_base_spec, &cfg).expect("check second_inv_bad_base");
    match bad_base_hint.verdict() {
        LoopInvariantVerdict::CandidateRefuted {
            failed_obligation,
            candidate_formula,
            ..
        } => {
            assert_eq!(*failed_obligation, "base_case");
            assert_eq!(candidate_formula, "%acc == 999");
        }
        other => panic!("expected second @invariant refuted on base_case, got {other:?}"),
    }

    let second_inv_false_step_src = r#"
@invariant %acc == 3 * %i + 10
@invariant %acc <= 20
fn second_inv_bad_step(%unused: u64) -> u64 {
  %n = const 8
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let bad_step_spec =
        parse_contract_spec_block(second_inv_false_step_src).expect("parse second_inv_bad_step");
    let bad_step_hint =
        synthesize_loop_hints_with_z3(&bad_step_spec, &cfg).expect("check second_inv_bad_step");
    match bad_step_hint.verdict() {
        LoopInvariantVerdict::CandidateRefuted {
            failed_obligation,
            candidate_formula,
            ..
        } => {
            assert_eq!(*failed_obligation, "inductive_step");
            assert_eq!(candidate_formula, "%acc <= 20");
        }
        other => panic!("expected second @invariant refuted on inductive_step, got {other:?}"),
    }

    // 4. Dotted variable names (`%a.b`) are rejected cleanly at parse time so invalid Lean
    //    binders like `(a.b : BitVec 64)` can never be emitted.
    let dotted_cases: &[(&str, &str)] = &[
        (
            "dotted_param",
            "@ensures ret == %a.b\nfn f(%a.b: u64) -> u64 {\n  ret %a.b\n}\n",
        ),
        (
            "dotted_local",
            "@ensures ret == %x\nfn f(%x: u64) -> u64 {\n  %a.b = copy %x\n  ret %a.b\n}\n",
        ),
        (
            "dotted_iter",
            "@ensures ret == 0\nfn f(%x: u64) -> u64 {\n  %n = const 2\n  for %i.0 in 0..%n {\n    %y = copy %x\n  }\n  ret %x\n}\n",
        ),
        (
            "dotted_in_clause",
            "@ensures ret == %x.0\nfn f(%x: u64) -> u64 {\n  ret %x\n}\n",
        ),
    ];
    for &(label, src) in dotted_cases {
        let err = parse_contract_spec_block(src)
            .expect_err(&format!("dotted ident `{label}` must be rejected"));
        assert_eq!(
            err.code, E_Z3_CONTRACT_PARSE,
            "dotted ident `{label}` must return {E_Z3_CONTRACT_PARSE}, got {err}"
        );
    }
}

#[test]
fn h1_z3_discovery_resolves_verus_sibling_libexec_z3_via_path_and_fails_closed() {
    let base = std::env::temp_dir().join(format!("noble_z3_verus_discover_{}", std::process::id()));
    let _ = fs::remove_dir_all(&base);
    let bin_dir = base.join("bin");
    let libexec_dir = base.join("libexec").join("verus");
    fs::create_dir_all(&bin_dir).expect("create fake bin dir");
    fs::create_dir_all(&libexec_dir).expect("create fake libexec/verus dir");

    let fake_verus = bin_dir.join("verus");
    let fake_z3 = libexec_dir.join("z3");
    fs::write(&fake_verus, b"#!/bin/sh\n").expect("write fake verus");

    // Without libexec/verus/z3, resolution fails closed (`None`).
    let bin_path_str = bin_dir.to_string_lossy().into_owned();
    assert_eq!(
        resolve_z3_binary_with_env(None, None, None, Some(&bin_path_str)),
        None,
        "missing ../libexec/verus/z3 must fail closed"
    );

    // With ../libexec/verus/z3 present next to `verus` on PATH, resolution discovers it.
    fs::write(&fake_z3, b"#!/bin/sh\n").expect("write fake z3");
    assert_eq!(
        resolve_z3_binary_with_env(None, None, None, Some(&bin_path_str)),
        Some(fake_z3.clone()),
        "verus on PATH must resolve ../libexec/verus/z3"
    );

    // Direct `z3` on PATH takes precedence over `verus` sibling.
    let direct_z3 = bin_dir.join("z3");
    fs::write(&direct_z3, b"#!/bin/sh\n").expect("write direct z3");
    assert_eq!(
        resolve_z3_binary_with_env(None, None, None, Some(&bin_path_str)),
        Some(direct_z3),
        "direct z3 on PATH must take precedence over verus sibling"
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn behavioral_loop_hint_bundle_synthesizes_ranking_nowrap_and_refutes_wraparound() {
    let cfg = live_z3_config();

    let safe_loop_src = r#"
fn safe_linear_sum(%unused: u64) -> u64 {
  %n = const 8
  %step = const 7
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let safe_spec = parse_contract_spec_block(safe_loop_src).expect("parse safe_linear_sum");
    let safe_hint = synthesize_behavioral_loop_hint_with_z3(&safe_spec, &cfg)
        .expect("synthesize behavioral loop hint");
    assert_eq!(safe_hint.schema(), Z3_BEHAVIORAL_LOOP_HINT_SCHEMA);
    assert!(!safe_hint.trusted());
    assert!(!safe_hint.admitted());
    assert!(!safe_hint.execution_admitted());
    assert_eq!(safe_hint.init_const(), 10);
    assert_eq!(safe_hint.step_const(), 7);
    assert_eq!(safe_hint.bound_const(), Some(8));
    assert!(matches!(
        safe_hint.invariant_verdict(),
        LoopInvariantVerdict::VerifiedHintOnly {
            base_case_unsat: true,
            inductive_step_unsat: true,
            post_bound_unsat: true,
            ..
        }
    ));
    assert!(safe_hint.ranking_strictly_decreasing_unsat());
    assert!(safe_hint.no_wrap_64_unsat());
    assert!(safe_hint.is_all_obligations_unsat());
    let lean_expr = safe_hint
        .ext5_hint_lean_expr()
        .expect("sound hint must produce NobleNativeExt5.Z3LoopInvHint Lean expression");
    assert!(lean_expr.contains("initConst := 10#64"));
    assert!(lean_expr.contains("stepConst := 7#64"));
    assert!(lean_expr.contains("maxTrips := 8"));
    assert!(lean_expr.contains("NobleNativeExt5.Z3LoopInvHint"));

    // Negative control 1: constant-bound 64-bit wraparound fails closed before Z3!
    let const_wrap_src = r#"
fn wrap_const_sum(%unused: u64) -> u64 {
  %n = const 10
  %step = const 3
  let mut %acc = 18446744073709551610
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let const_wrap_spec = parse_contract_spec_block(const_wrap_src).expect("parse wrap_const_sum");
    let const_wrap_err = synthesize_behavioral_loop_hint_with_z3(&const_wrap_spec, &cfg)
        .expect_err("constant 64-bit wraparound must fail closed");
    assert_eq!(const_wrap_err.code, E_Z3_CONTRACT_PARSE);

    // Negative control 2: symbolic-bound wraparound MUST fail Z3 `no_wrap_64_unsat` and emit no hint!
    let sym_wrap_src = r#"
fn wrap_sym_sum(%n: u64) -> u64 {
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#;
    let sym_wrap_spec = parse_contract_spec_block(sym_wrap_src).expect("parse wrap_sym_sum");
    let sym_wrap_hint = synthesize_behavioral_loop_hint_with_z3(&sym_wrap_spec, &cfg)
        .expect("synthesize wrap_sym_sum hint");
    assert!(!sym_wrap_hint.trusted());
    assert!(!sym_wrap_hint.admitted());
    assert!(!sym_wrap_hint.no_wrap_64_unsat());
    assert!(!sym_wrap_hint.is_all_obligations_unsat());
    assert!(sym_wrap_hint.ext5_hint_lean_expr().is_none());
}

#[test]
fn audit2_extract_linear_loop_rejects_post_loop_multi_loop_unmodeled_pre_and_wrong_ret_slot() {
    let cfg = live_z3_config();
    let cases: &[(&str, &str)] = &[
        (
            "post_loop_mutation",
            r#"
fn post_loop_mut(%unused: u64) -> u64 {
  %n = const 4
  %step = const 3
  %one = const 1
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  %acc = i64.add %acc, %one
  ret %acc
}
"#,
        ),
        (
            "multiple_loops",
            r#"
fn two_loops(%unused: u64) -> u64 {
  %n = const 4
  %step = const 3
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  for %j in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#,
        ),
        (
            "unmodeled_pre_loop_if_unrelated_slot",
            r#"
fn pre_if_unrelated(%cond: u64) -> u64 {
  %n = const 4
  %step = const 3
  let mut %acc = 10
  let mut %other = 0
  if %cond {
    %other = const 1
  } else {
    %other = const 2
  }
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
"#,
        ),
        (
            "wrong_ret_slot",
            r#"
fn wrong_ret(%unused: u64) -> u64 {
  %n = const 4
  %step = const 3
  %other = const 999
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %other
}
"#,
        ),
    ];

    for &(label, src) in cases {
        let spec = parse_contract_spec_block(src).expect(label);
        let err1 = synthesize_loop_hints_with_z3(&spec, &cfg).expect_err(&format!(
            "synthesize_loop_hints_with_z3 must reject `{label}`"
        ));
        assert_eq!(
            err1.code, E_Z3_UNSUPPORTED_STMT,
            "case `{label}` expected {E_Z3_UNSUPPORTED_STMT}, got {err1}"
        );
        let err2 = synthesize_behavioral_loop_hint_with_z3(&spec, &cfg).expect_err(&format!(
            "synthesize_behavioral_loop_hint_with_z3 must reject `{label}`"
        ));
        assert_eq!(
            err2.code, E_Z3_UNSUPPORTED_STMT,
            "behavioral case `{label}` expected {E_Z3_UNSUPPORTED_STMT}, got {err2}"
        );
    }
}
