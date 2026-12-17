#![forbid(unsafe_code)]

use std::path::Path;
use std::process::Command;
use std::time::Instant;

use noble_lower::vc_cert_solver::{
    build_noble_mem_zero_align_bitmask_vc, build_nssa_lia_vc_suite, build_resp_reply_cursor_cc_vc,
    check_fastvc_release_admission, lift_vc_cert_to_lean4, solve_congruence_closure,
    solve_farkas_lia, solve_interval_bitmask, CcProblem, FarkasLiaProblem, FastVcReplayEvidence,
    IntervalBitmaskProblem, OwnedVcProofCert, TripleKernelReplayWitness, VcSolveOutcome,
};
use noble_pcc_elf_core::meta_audit_core::{
    scan_lean_forbidden_tokens, scan_rust_forbidden_tokens,
};
use noble_pcc_elf_core::vc_cert_checker_core::{
    local_vc_receipt_permits_spec_verified, verify_bitmask_interval_cert, verify_cc_cert,
    verify_farkas_lia_cert, CcBinOp, CcCert, CcProofStep, CcStepRule, CcTerm, FarkasMode,
    IntervalBitmaskCert, LocalVcEvidenceStatus, RangeExpr, RangeFact, RangeHyp, RangeProofStep,
    RangeStepRule, VcCertError,
};

fn resolve_lean_bin() -> Option<std::path::PathBuf> {
    if let Ok(bin) = std::env::var("LEAN_BIN") {
        let p = std::path::PathBuf::from(bin);
        if p.is_file() {
            return Some(p);
        }
    }
    if let Ok(dir) = std::env::var("NOBLE_TOOLCHAIN_DIR") {
        let p = std::path::PathBuf::from(dir).join("bin").join("lean");
        if p.is_file() {
            return Some(p);
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for entry in std::env::split_paths(&path_var) {
            let p = entry.join("lean");
            if p.is_file() {
                return Some(p);
            }
        }
    }
    None
}

#[test]
fn fastvc_suite_discharges_and_verus_checks_under_10ms() {
    let mut latencies_us: Vec<u128> = Vec::new();

    // 1. Full LIA suite (`noble_mem_zero`, `resp_reply_format`, rational scale=2, dead branch)
    for prob in build_nssa_lia_vc_suite() {
        let outcome = solve_farkas_lia(&prob);
        match outcome {
            VcSolveOutcome::Certified {
                cert,
                receipt,
                solve_and_check_us,
            } => {
                assert_eq!(receipt.status, LocalVcEvidenceStatus::LocalVcCheckedUnreplayed);
                assert!(!receipt.admitted_for_release);
                assert!(!receipt.spec_verified);
                assert!(!local_vc_receipt_permits_spec_verified(receipt));

                let t_chk = Instant::now();
                assert_eq!(cert.verify_with_verus_core(), Ok(receipt));
                assert!(
                    t_chk.elapsed().as_micros() < 2_000,
                    "Verus checker exceeded 2ms on {}",
                    prob.name
                );
                latencies_us.push(solve_and_check_us);
            }
            other => panic!("expected Certified for LIA VC `{}`, got {other:?}", prob.name),
        }
    }

    // 2. Congruence-closure VC (`resp_reply_format` cursor equivalence)
    let cc_prob = build_resp_reply_cursor_cc_vc();
    match solve_congruence_closure(&cc_prob) {
        VcSolveOutcome::Certified {
            cert,
            receipt,
            solve_and_check_us,
        } => {
            assert_eq!(receipt.status, LocalVcEvidenceStatus::LocalVcCheckedUnreplayed);
            let t_chk = Instant::now();
            assert_eq!(cert.verify_with_verus_core(), Ok(receipt));
            assert!(t_chk.elapsed().as_micros() < 2_000);
            latencies_us.push(solve_and_check_us);
        }
        other => panic!("expected Certified for CC VC, got {other:?}"),
    }

    // 3. Interval & bitmask VCs (`noble_mem_zero` 8-byte aligned stride + BitAnd/Shr mask)
    let bm_prob = build_noble_mem_zero_align_bitmask_vc();
    match solve_interval_bitmask(&bm_prob) {
        VcSolveOutcome::Certified {
            cert,
            receipt,
            solve_and_check_us,
        } => {
            assert_eq!(receipt.status, LocalVcEvidenceStatus::LocalVcCheckedUnreplayed);
            let t_chk = Instant::now();
            assert_eq!(cert.verify_with_verus_core(), Ok(receipt));
            assert!(t_chk.elapsed().as_micros() < 2_000);
            latencies_us.push(solve_and_check_us);
        }
        other => panic!("expected Certified for Bitmask VC, got {other:?}"),
    }

    let mask_prob = IntervalBitmaskProblem {
        name: "resp_len_bitand_mask".to_string(),
        num_vars: 1,
        exprs: vec![
            RangeExpr::Var { var_idx: 0 },
            RangeExpr::Const { value: 0x3ff },
            RangeExpr::BitAnd { lhs: 0, rhs: 1 },
            RangeExpr::ShrConst { arg: 2, shift: 2 },
        ],
        hyps: vec![RangeHyp {
            var_idx: 0,
            fact: RangeFact {
                lo: 0,
                hi: u64::MAX,
                must_zero: 0,
                must_one: 0,
            },
        }],
        goal_expr_id: 3,
        goal_fact: RangeFact {
            lo: 0,
            hi: 255,
            must_zero: !255u64,
            must_one: 0,
        },
    };
    match solve_interval_bitmask(&mask_prob) {
        VcSolveOutcome::Certified {
            receipt,
            solve_and_check_us,
            ..
        } => {
            assert_eq!(receipt.status, LocalVcEvidenceStatus::LocalVcCheckedUnreplayed);
            latencies_us.push(solve_and_check_us);
        }
        other => panic!("expected Certified for BitAnd/Shr VC, got {other:?}"),
    }

    latencies_us.sort_unstable();
    let median_us = latencies_us[latencies_us.len() / 2];
    let max_us = *latencies_us.last().expect("non-empty latencies");
    assert!(
        median_us < 10_000,
        "median solve+check latency {median_us} us exceeded 10 ms budget"
    );
    assert!(
        max_us < 10_000,
        "max solve+check latency {max_us} us exceeded 10 ms budget"
    );
}

#[test]
fn fastvc_invalid_vcs_emit_concrete_counterexamples() {
    // 1. Invalid LIA: `i <= len` does NOT imply `i + 1 <= len` (counterexample: i == len)
    let bad_lia = FarkasLiaProblem {
        name: "invalid_off_by_one".to_string(),
        num_vars: 2,
        hyp_coeffs: vec![1, -1, 0, 1],
        hyp_rhs: vec![0, 16],
        goal_coeffs: vec![1, -1],
        goal_rhs: -1,
    };
    match solve_farkas_lia(&bad_lia) {
        VcSolveOutcome::Counterexample { assignment, .. } => {
            assert_eq!(assignment.len(), 2);
            let (i, len) = (assignment[0] as i128, assignment[1] as i128);
            assert!(i - len <= 0 && len <= 16, "counterexample must satisfy hyps");
            assert!(i - len > -1, "counterexample must falsify goal");
        }
        other => panic!("expected Counterexample for invalid LIA VC, got {other:?}"),
    }

    // 2. Invalid CC: `x == y` does NOT imply `x == z`
    let bad_cc = CcProblem {
        name: "invalid_cc_unrelated".to_string(),
        num_vars: 3,
        terms: vec![
            CcTerm::Var { var_idx: 0 },
            CcTerm::Var { var_idx: 1 },
            CcTerm::Var { var_idx: 2 },
        ],
        hyp_eqs: vec![(0, 1)],
        goal_lhs: 0,
        goal_rhs: 2,
    };
    match solve_congruence_closure(&bad_cc) {
        VcSolveOutcome::Counterexample { assignment, .. } => {
            assert_eq!(assignment.len(), 3);
            assert_eq!(assignment[0], assignment[1], "hyp x == y must hold");
            assert_ne!(assignment[0], assignment[2], "goal x == z must be falsified");
        }
        other => panic!("expected Counterexample for invalid CC VC, got {other:?}"),
    }

    // 3. Invalid Bitmask: 4-byte aligned base does NOT guarantee 8-byte alignment
    let bad_bm = IntervalBitmaskProblem {
        name: "invalid_align4_as_align8".to_string(),
        num_vars: 2,
        exprs: vec![
            RangeExpr::Var { var_idx: 0 },
            RangeExpr::Var { var_idx: 1 },
            RangeExpr::ShlConst { arg: 1, shift: 3 },
            RangeExpr::Add { lhs: 0, rhs: 2 },
        ],
        hyps: vec![
            RangeHyp {
                var_idx: 0,
                fact: RangeFact {
                    lo: 0x1004,
                    hi: 0x2000,
                    must_zero: 3,
                    must_one: 0,
                },
            },
            RangeHyp {
                var_idx: 1,
                fact: RangeFact {
                    lo: 0,
                    hi: 15,
                    must_zero: !15u64,
                    must_one: 0,
                },
            },
        ],
        goal_expr_id: 3,
        goal_fact: RangeFact {
            lo: 0x1000,
            hi: 0x3000,
            must_zero: 7,
            must_one: 0,
        },
    };
    match solve_interval_bitmask(&bad_bm) {
        VcSolveOutcome::Counterexample { assignment, .. } => {
            assert_eq!(assignment.len(), 2);
            let sum = assignment[0].wrapping_add(assignment[1] << 3);
            assert_ne!(sum & 7, 0, "counterexample must falsify 8-byte alignment");
        }
        other => panic!("expected Counterexample for invalid Bitmask VC, got {other:?}"),
    }
}

#[test]
fn fastvc_forged_certificates_rejected_fail_closed() {
    // 1. Mutate a certified LIA Farkas multiplier by 1 bit -> rejected!
    let probs = build_nssa_lia_vc_suite();
    let VcSolveOutcome::Certified {
        cert: OwnedVcProofCert::FarkasLia(valid_lia),
        ..
    } = solve_farkas_lia(&probs[0])
    else {
        panic!("expected Certified LIA");
    };
    let mut flipped = valid_lia.clone();
    flipped.multipliers[0] ^= 1;
    assert_eq!(
        verify_farkas_lia_cert(&flipped.as_core_cert()),
        Err(VcCertError::FarkasCoeffNotDominated)
    );
    let mut zero_scale = valid_lia.clone();
    zero_scale.mode = FarkasMode::ImpliesGoal { scale: 0 };
    assert_eq!(
        verify_farkas_lia_cert(&zero_scale.as_core_cert()),
        Err(VcCertError::ZeroScale)
    );

    // 2. Mutate a certified CC proof step & try CommBinary on non-commutative SubWrap -> rejected!
    let VcSolveOutcome::Certified {
        cert: OwnedVcProofCert::CongruenceClosure(valid_cc),
        ..
    } = solve_congruence_closure(&build_resp_reply_cursor_cc_vc())
    else {
        panic!("expected Certified CC");
    };
    let mut bad_cc = valid_cc.clone();
    bad_cc.steps.last_mut().expect("non-empty").lhs = 0;
    assert!(verify_cc_cert(&bad_cc.as_core_cert()).is_err());

    let sub_terms = [
        CcTerm::Var { var_idx: 0 },
        CcTerm::Var { var_idx: 1 },
        CcTerm::Binary { op: CcBinOp::SubWrap, lhs: 0, rhs: 1 },
        CcTerm::Binary { op: CcBinOp::SubWrap, lhs: 1, rhs: 0 },
    ];
    let sub_forged_steps = [CcProofStep {
        lhs: 2,
        rhs: 3,
        rule: CcStepRule::CommBinary,
    }];
    let sub_forged = CcCert {
        num_vars: 2,
        terms: &sub_terms,
        hyp_eqs: &[],
        goal_lhs: 2,
        goal_rhs: 3,
        steps: &sub_forged_steps,
    };
    assert_eq!(verify_cc_cert(&sub_forged), Err(VcCertError::CcRuleMismatch));

    // 3. Forged bitmask / overflow / underflow / shift >= 64 -> rejected!
    let overflow_exprs = [
        RangeExpr::Var { var_idx: 0 },
        RangeExpr::Const { value: 1 },
        RangeExpr::Add { lhs: 0, rhs: 1 },
    ];
    let overflow_hyps = [RangeHyp {
        var_idx: 0,
        fact: RangeFact {
            lo: 0,
            hi: u64::MAX,
            must_zero: 0,
            must_one: 0,
        },
    }];
    let overflow_steps = [
        RangeProofStep {
            expr_id: 0,
            fact: overflow_hyps[0].fact,
            rule: RangeStepRule::Hyp { hyp_idx: 0 },
        },
        RangeProofStep {
            expr_id: 1,
            fact: RangeFact {
                lo: 1,
                hi: 1,
                must_zero: !1u64,
                must_one: 1,
            },
            rule: RangeStepRule::ConstVal,
        },
        RangeProofStep {
            expr_id: 2,
            fact: RangeFact {
                lo: 1,
                hi: u64::MAX,
                must_zero: 0,
                must_one: 0,
            },
            rule: RangeStepRule::AddNoOverflow {
                lhs_step: 0,
                rhs_step: 1,
                align_bits: 0,
            },
        },
    ];
    let overflow_cert = IntervalBitmaskCert {
        num_vars: 1,
        exprs: &overflow_exprs,
        hyps: &overflow_hyps,
        goal_expr_id: 2,
        goal_fact: RangeFact {
            lo: 1,
            hi: u64::MAX,
            must_zero: 0,
            must_one: 0,
        },
        steps: &overflow_steps,
    };
    assert_eq!(
        verify_bitmask_interval_cert(&overflow_cert),
        Err(VcCertError::RangeAddOverflow)
    );
}

#[test]
fn fastvc_deterministic_lean4_lifting_pure_axioms_and_non_promotion_gate() {
    let lia_probs = build_nssa_lia_vc_suite();
    let VcSolveOutcome::Certified {
        cert: lia_cert,
        receipt: lia_receipt,
        ..
    } = solve_farkas_lia(&lia_probs[0])
    else {
        panic!("expected Certified LIA");
    };

    // Unlifted local check MUST NEVER promote to `spec_verified`!
    assert!(
        check_fastvc_release_admission(lia_receipt, &FastVcReplayEvidence::LocalUnreplayedOnly)
            .is_err()
    );

    // Deterministic lifting
    let lift_a = lift_vc_cert_to_lean4("noble_mem_zero_write_bounds", &lia_cert)
        .expect("lift LIA to Lean 4.35");
    let lift_b = lift_vc_cert_to_lean4("noble_mem_zero_write_bounds", &lia_cert)
        .expect("lift LIA deterministic");
    assert_eq!(lift_a, lift_b);
    assert_eq!(
        scan_lean_forbidden_tokens(lift_a.lean_source.as_bytes()),
        Ok(()),
        "lifted LIA Lean proof must contain zero sorry/admit/native_decide/bv_decide"
    );

    // Replay witness rejects wrong nanoda stack size or incomplete kernel replay, and passes when valid.
    assert!(
        TripleKernelReplayWitness::from_verified_replay(&lift_a, 4_194_304, true, true).is_err()
    );
    assert!(
        TripleKernelReplayWitness::from_verified_replay(
            &lift_a,
            TripleKernelReplayWitness::REQUIRED_NANODA_STACK_BYTES,
            false,
            true,
        )
        .is_err()
    );
    let witness = TripleKernelReplayWitness::from_verified_replay(
        &lift_a,
        TripleKernelReplayWitness::REQUIRED_NANODA_STACK_BYTES,
        true,
        true,
    )
    .expect("construct valid replay witness");
    assert!(check_fastvc_release_admission(
        lia_receipt,
        &FastVcReplayEvidence::TripleKernelReplayed(witness),
    )
    .is_ok());

    let VcSolveOutcome::Certified { cert: cc_cert, .. } =
        solve_congruence_closure(&build_resp_reply_cursor_cc_vc())
    else {
        panic!("expected Certified CC");
    };
    let lift_cc =
        lift_vc_cert_to_lean4("resp_reply_format_cursor_cc", &cc_cert).expect("lift CC to Lean 4");
    assert_eq!(
        scan_lean_forbidden_tokens(lift_cc.lean_source.as_bytes()),
        Ok(()),
        "lifted CC Lean proof must contain zero sorry/admit/native_decide/bv_decide"
    );

    // Lift IntervalBitmask VCs (`AddNoOverflow` + `ShlConst` + `Weaken`, plus `BitAnd` + `ShrConst`)!
    let VcSolveOutcome::Certified { cert: bm_cert, .. } =
        solve_interval_bitmask(&build_noble_mem_zero_align_bitmask_vc())
    else {
        panic!("expected Certified IntervalBitmask");
    };
    let lift_bm = lift_vc_cert_to_lean4("noble_mem_zero_align8_bitmask", &bm_cert)
        .expect("lift IntervalBitmask to Lean 4.35");
    assert_eq!(
        scan_lean_forbidden_tokens(lift_bm.lean_source.as_bytes()),
        Ok(()),
        "lifted IntervalBitmask Lean proof must contain zero sorry/admit/native_decide/bv_decide"
    );

    let mask_prob = IntervalBitmaskProblem {
        name: "resp_len_bitand_mask".to_string(),
        num_vars: 1,
        exprs: vec![
            RangeExpr::Var { var_idx: 0 },
            RangeExpr::Const { value: 0x3ff },
            RangeExpr::BitAnd { lhs: 0, rhs: 1 },
            RangeExpr::ShrConst { arg: 2, shift: 2 },
        ],
        hyps: vec![RangeHyp {
            var_idx: 0,
            fact: RangeFact {
                lo: 0,
                hi: u64::MAX,
                must_zero: 0,
                must_one: 0,
            },
        }],
        goal_expr_id: 3,
        goal_fact: RangeFact {
            lo: 0,
            hi: 255,
            must_zero: !255u64,
            must_one: 0,
        },
    };
    let VcSolveOutcome::Certified {
        cert: bm_mask_cert, ..
    } = solve_interval_bitmask(&mask_prob)
    else {
        panic!("expected Certified BitAnd/Shr IntervalBitmask");
    };
    let lift_bm_mask = lift_vc_cert_to_lean4("resp_len_bitand_shr_bitmask", &bm_mask_cert)
        .expect("lift BitAnd/Shr IntervalBitmask to Lean 4.35");
    assert_eq!(
        scan_lean_forbidden_tokens(lift_bm_mask.lean_source.as_bytes()),
        Ok(()),
        "lifted BitAnd/Shr Lean proof must contain zero sorry/admit/native_decide/bv_decide"
    );

    // If pinned Lean 4.35 is available via LEAN_BIN / NOBLE_TOOLCHAIN_DIR / PATH, live-check ALL lifted proofs (LIA, CC, IntervalBitmask) and verify pure axioms!
    if let Some(lean_bin) = resolve_lean_bin() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-fastvc-lean-check-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&tmp_dir).expect("create temp dir");
        for lifted in [&lift_a, &lift_cc, &lift_bm, &lift_bm_mask] {
            let file_path = tmp_dir.join(format!("{}.lean", lifted.theorem_name));
            std::fs::write(&file_path, &lifted.lean_source).expect("write lean file");
            let out = Command::new(&lean_bin)
                .arg(&file_path)
                .output()
                .expect("run pinned Lean 4.35");
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success(),
                "Lean 4.35 rejected lifted proof {}:\nstdout:\n{stdout}\nstderr:\n{stderr}\nsource:\n{}",
                lifted.theorem_name,
                lifted.lean_source
            );
            assert!(
                !stdout.contains("sorryAx")
                    && !stdout.contains("ofReduceBool")
                    && !stdout.contains("ofReduceNat"),
                "lifted proof {} used forbidden axioms:\n{stdout}",
                lifted.theorem_name
            );
        }
        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}

#[test]
fn meta_audit_core_dogfoods_both_new_verus_cores_cleanly() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let elf_core_src = manifest_dir
        .parent()
        .expect("crates/")
        .join("noble-pcc-elf-core/src");
    for file in ["meta_audit_core.rs", "vc_cert_checker_core.rs"] {
        let bytes = std::fs::read(elf_core_src.join(file)).expect("read Verus core source");
        assert_eq!(
            scan_rust_forbidden_tokens(&bytes),
            Ok(()),
            "Verus core `{file}` failed meta_audit_core::scan_rust_forbidden_tokens"
        );
    }
}
