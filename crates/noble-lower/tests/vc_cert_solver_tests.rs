#![forbid(unsafe_code)]

use std::path::Path;
use std::process::Command;
use std::time::Instant;

use noble_lower::vc_cert_solver::{
    build_bounded_loop_inv_induct_vc, build_crypto_bv_congruence_vc,
    build_noble_mem_zero_align_bitmask_vc, build_nssa_lia_vc_suite, build_resp_reply_cursor_cc_vc,
    build_signed_lia_farkas_vc, build_slice_copy_disjoint_frame_vc,
    check_fastvc_release_admission, compute_owned_vc_cert_digest, lift_fast_vc_bundle_to_lean4,
    lift_vc_cert_against_noble_fast_vc_sound, lift_vc_cert_to_lean4, solve_bv_congruence,
    solve_congruence_closure, solve_farkas_lia, solve_interval_bitmask, solve_lia_farkas,
    solve_loop_inv_induct, solve_slice_disjoint_frame, BoundLocalVcReceipt, CcProblem,
    FarkasLiaProblem, FastVcReplayEvidence, IntervalBitmaskProblem, LiftedLeanProof,
    LoopInvInductProblem, OwnedIntervalBitmaskCert, OwnedVcProofCert, SynthesizedFastVcBundle,
    UntrustedLocalDiagnosticReplay, VcLiftError, VcSolveOutcome,
};
use noble_lower::vcgen_synth::{
    synthesize_and_prove_nssa_fastvc_bundle, FastVcFactorySliceConfig, VCGEN_FASTVC_FACTORY_SCHEMA,
    VCGEN_SYNTH_TRUST_ROLE,
};
use noble_pcc_elf_core::meta_audit_core::{
    scan_lean_forbidden_tokens, scan_rust_forbidden_tokens,
};
use noble_pcc_elf_core::vc_cert_checker_core::{
    local_vc_receipt_permits_spec_verified, verify_bitmask_interval_cert,
    verify_bv_congruence_cert, verify_cc_cert, verify_farkas_lia_cert, verify_lia_farkas_cert,
    verify_slice_disjoint_frame_cert, BvCongExpr, BvCongHyp, BvCongRule, BvCongStep,
    BvCongruenceCert, BvMaskFact, CcBinOp, CcCert, CcProofStep, CcStepRule, CcTerm, FarkasMode,
    IntervalBitmaskCert, LiaFarkasCert, LiaVarDomain, LocalVcEvidenceStatus, RangeExpr, RangeFact,
    RangeHyp, RangeProofStep, RangeStepRule, SliceDisjointFrameCert, SliceWindow, VcCertError,
    VcProofCertKind,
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

fn live_check_lifted_proofs_against_noble_fast_vc_sound(
    tag: &str,
    lifted_proofs: &[&LiftedLeanProof],
) {
    let lean_bin = resolve_lean_bin()
        .expect("pinned Lean 4.35 binary must be available for live soundness replay");
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("repo root");
    let proof_dir = repo_root.join("verification/gpu-lower/proofs");
    let sound_lean = proof_dir.join("NobleFastVcSound.lean");
    assert!(
        sound_lean.is_file(),
        "missing NobleFastVcSound.lean at {}",
        sound_lean.display()
    );

    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-fastvc-sound-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("create temp olean dir");

    // 1. Compile `NobleFastVcSound.lean` to a private temp `.olean` (never inside repo!)
    let olean_out = tmp_dir.join("NobleFastVcSound.olean");
    let comp = Command::new(&lean_bin)
        .arg("-R")
        .arg(&proof_dir)
        .arg("-o")
        .arg(&olean_out)
        .arg(&sound_lean)
        .output()
        .expect("compile NobleFastVcSound.lean");
    assert!(
        comp.status.success(),
        "Lean 4.35 failed to compile NobleFastVcSound.lean:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );

    // 2. Live-check every lifted proof module against the compiled `NobleFastVcSound.olean`
    for lifted in lifted_proofs {
        assert_eq!(
            scan_lean_forbidden_tokens(lifted.lean_source.as_bytes()),
            Ok(()),
            "lifted proof `{}` contains forbidden Lean tokens",
            lifted.theorem_name
        );
        let file_path = tmp_dir.join(format!("{}.lean", lifted.theorem_name));
        std::fs::write(&file_path, &lifted.lean_source).expect("write lifted lean file");
        let out = Command::new(&lean_bin)
            .env("LEAN_PATH", &tmp_dir)
            .arg(&file_path)
            .output()
            .expect("run Lean 4.35 on lifted proof");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "Lean 4.35 rejected lifted proof `{}`:\nstdout:\n{stdout}\nstderr:\n{stderr}\nsource:\n{}",
            lifted.theorem_name,
            lifted.lean_source
        );
        assert!(
            !stdout.contains("sorryAx")
                && !stdout.contains("ofReduceBool")
                && !stdout.contains("ofReduceNat")
                && !stdout.contains("Lean.trustCompiler"),
            "lifted proof `{}` used forbidden axioms:\n{stdout}",
            lifted.theorem_name
        );
        assert!(
            stdout.contains(&format!("'NobleFastVcLifted.{}'", lifted.theorem_name)),
            "expected `#print axioms` output for `{}`, got:\n{stdout}",
            lifted.theorem_name
        );
    }

    let _ = std::fs::remove_dir_all(&tmp_dir);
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

    let lia_bound = BoundLocalVcReceipt::verify_cert(&lia_cert)
        .expect("bind local Verus receipt to cert_blake3");
    assert_eq!(lia_bound.receipt(), lia_receipt);
    assert_eq!(lia_bound.cert_blake3(), &compute_owned_vc_cert_digest(&lia_cert));

    // Deterministic lifting
    let lift_a = lift_vc_cert_to_lean4("noble_mem_zero_write_bounds", &lia_cert)
        .expect("lift LIA to Lean 4.35");
    let lift_b = lift_vc_cert_to_lean4("noble_mem_zero_write_bounds", &lia_cert)
        .expect("lift LIA deterministic");
    assert_eq!(lift_a, lift_b);
    assert_eq!(lift_a.cert_blake3, *lia_bound.cert_blake3());
    assert_eq!(
        scan_lean_forbidden_tokens(lift_a.lean_source.as_bytes()),
        Ok(()),
        "lifted LIA Lean proof must contain zero sorry/admit/native_decide/bv_decide"
    );

    // Unlifted local check MUST NEVER promote to `spec_verified`!
    assert_eq!(
        check_fastvc_release_admission(
            &lia_bound,
            &lift_a,
            &FastVcReplayEvidence::LocalUnreplayedOnly,
        ),
        Err("E_FASTVC_UNLIFTED_LOCAL_CHECK_CANNOT_PROMOTE_SPEC_VERIFIED")
    );

    // Untrusted diagnostic replay in `noble-lower` ALWAYS sets release_admitted=false and
    // independent_kernel_verified=false, binds strictly to `cert_blake3`/`lifted_blake3`,
    // and can NEVER mint release admission (only `noble-pcc` can mint admission).
    let diag_a = UntrustedLocalDiagnosticReplay::record_untrusted_diagnostic(&lift_a)
        .expect("record non-authoritative local diagnostic replay");
    assert!(!diag_a.release_admitted());
    assert!(!diag_a.independent_kernel_verified());
    assert_eq!(diag_a.cert_blake3(), lia_bound.cert_blake3());
    assert_eq!(diag_a.lifted_blake3(), &lift_a.canonical_blake3);
    assert_eq!(
        check_fastvc_release_admission(
            &lia_bound,
            &lift_a,
            &FastVcReplayEvidence::UntrustedLocalDiagnostic(diag_a.clone()),
        ),
        Err("E_FASTVC_NOBLE_LOWER_CANNOT_MINT_RELEASE_ADMISSION")
    );

    let VcSolveOutcome::Certified { cert: cc_cert, .. } =
        solve_congruence_closure(&build_resp_reply_cursor_cc_vc())
    else {
        panic!("expected Certified CC");
    };
    let cc_bound = BoundLocalVcReceipt::verify_cert(&cc_cert)
        .expect("bind local CC Verus receipt");
    let lift_cc =
        lift_vc_cert_to_lean4("resp_reply_format_cursor_cc", &cc_cert).expect("lift CC to Lean 4");
    assert_eq!(
        scan_lean_forbidden_tokens(lift_cc.lean_source.as_bytes()),
        Ok(()),
        "lifted CC Lean proof must contain zero sorry/admit/native_decide/bv_decide"
    );

    // Cross-certificate receipt <-> lifted-proof binding mismatch MUST fail closed!
    assert_eq!(
        check_fastvc_release_admission(
            &cc_bound,
            &lift_a,
            &FastVcReplayEvidence::UntrustedLocalDiagnostic(diag_a.clone()),
        ),
        Err("E_FASTVC_RECEIPT_CERT_BINDING_MISMATCH")
    );
    let diag_cc = UntrustedLocalDiagnosticReplay::record_untrusted_diagnostic(&lift_cc)
        .expect("record CC diagnostic replay");
    assert_eq!(
        check_fastvc_release_admission(
            &lia_bound,
            &lift_a,
            &FastVcReplayEvidence::UntrustedLocalDiagnostic(diag_cc),
        ),
        Err("E_FASTVC_REPLAY_LIFT_BINDING_MISMATCH")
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

#[test]
fn fastvc_v2_four_new_theories_solve_verus_check_and_live_lean4_sound() {
    // 1. Signed `LiaFarkas` (`SignedI64` exact equality column check)
    let signed_prob = build_signed_lia_farkas_vc();
    let VcSolveOutcome::Certified {
        cert: lia_cert,
        receipt: lia_rcpt,
        ..
    } = solve_lia_farkas(&signed_prob)
    else {
        panic!("expected Certified SignedI64 LiaFarkas");
    };
    assert_eq!(lia_rcpt.kind, VcProofCertKind::LiaFarkas);
    assert_eq!(lia_rcpt.status, LocalVcEvidenceStatus::LocalVcCheckedUnreplayed);
    assert!(!lia_rcpt.admitted_for_release && !lia_rcpt.spec_verified);
    assert!(!local_vc_receipt_permits_spec_verified(lia_rcpt));

    // 2. 64-bit `BvCongruence` (crypto-style mask + shift + xor + wrapping add)
    let bv_prob = build_crypto_bv_congruence_vc();
    let VcSolveOutcome::Certified {
        cert: bv_cert,
        receipt: bv_rcpt,
        ..
    } = solve_bv_congruence(&bv_prob)
    else {
        panic!("expected Certified BvCongruence");
    };
    assert_eq!(bv_rcpt.kind, VcProofCertKind::BvCongruence);
    assert!(!bv_rcpt.admitted_for_release && !bv_rcpt.spec_verified);

    // 3. `SliceDisjointFrame` (disjoint write/frame buffers + sub-writes)
    let slice_prob = build_slice_copy_disjoint_frame_vc();
    let VcSolveOutcome::Certified {
        cert: slice_cert,
        receipt: slice_rcpt,
        ..
    } = solve_slice_disjoint_frame(&slice_prob)
    else {
        panic!("expected Certified SliceDisjointFrame");
    };
    assert_eq!(slice_rcpt.kind, VcProofCertKind::SliceDisjointFrame);
    assert!(!slice_rcpt.admitted_for_release && !slice_rcpt.spec_verified);

    // 4. `LoopInvInduct` (Base + Preservation + Fuel Non-Neg + Strict Fuel Decrease + Exit)
    let loop_prob = build_bounded_loop_inv_induct_vc();
    let VcSolveOutcome::Certified {
        cert: loop_cert,
        receipt: loop_rcpt,
        ..
    } = solve_loop_inv_induct(&loop_prob)
    else {
        panic!("expected Certified LoopInvInduct");
    };
    assert_eq!(loop_rcpt.kind, VcProofCertKind::LoopInvInduct);
    assert!(!loop_rcpt.admitted_for_release && !loop_rcpt.spec_verified);

    // 5. Existing `IntervalBitmask` lifted against `NobleFastVcSound`
    let VcSolveOutcome::Certified { cert: ibm_cert, .. } =
        solve_interval_bitmask(&build_noble_mem_zero_align_bitmask_vc())
    else {
        panic!("expected Certified IntervalBitmask");
    };

    // Individual lifts + combined digest-bound bundle lift
    let lift_lia = lift_vc_cert_to_lean4("v2_signed_lia_farkas", &lia_cert).expect("lift lia");
    let lift_bv = lift_vc_cert_to_lean4("v2_crypto_bv_congruence", &bv_cert).expect("lift bv");
    let lift_slice =
        lift_vc_cert_to_lean4("v2_slice_disjoint_frame", &slice_cert).expect("lift slice");
    let lift_loop = lift_vc_cert_to_lean4("v2_loop_inv_induct", &loop_cert).expect("lift loop");
    let lift_ibm = lift_vc_cert_against_noble_fast_vc_sound("v2_interval_bitmask", &ibm_cert)
        .expect("lift interval bitmask against NobleFastVcSound");

    let (bundle, receipts) = SynthesizedFastVcBundle::build_verified(
        "all_five_theories_bundle".to_string(),
        vec![
            ("interval_bitmask".to_string(), ibm_cert),
            ("lia_farkas".to_string(), lia_cert),
            ("bv_congruence".to_string(), bv_cert),
            ("slice_disjoint_frame".to_string(), slice_cert),
            ("loop_inv_induct".to_string(), loop_cert),
        ],
    )
    .expect("build verified 5-theory bundle");
    assert_eq!(receipts.len(), 5);
    assert_eq!(bundle.verify_integrity_and_verus().expect("verify bundle").len(), 5);
    let lift_bundle = lift_fast_vc_bundle_to_lean4("v2_all_five_theories_bundle", &bundle)
        .expect("lift 5-theory bundle");
    let lift_bundle_det = lift_fast_vc_bundle_to_lean4("v2_all_five_theories_bundle", &bundle)
        .expect("deterministic bundle lift");
    assert_eq!(lift_bundle, lift_bundle_det);

    live_check_lifted_proofs_against_noble_fast_vc_sound(
        "five_theories",
        &[
            &lift_lia,
            &lift_bv,
            &lift_slice,
            &lift_loop,
            &lift_ibm,
            &lift_bundle,
        ],
    );
}

#[test]
fn fastvc_v2_closed_loop_nssa_proof_factory_nested_slice_and_crypto_live_lean4() {
    let mem_fill_nssa = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn noble_mem_fill(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %byte = i64.and %val, %c255
  for %i in 0..%len {
    buf.store.u8 %out, %i, %byte
  }
  ret %len
}
"#;
    let slice_copy_nssa = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn slice_copy(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  for %i in 0..%len {
    %b = buf.load.u8 %ro, %i
    buf.store.u8 %out, %i, %b
  }
  ret %len
}
"#;
    let nested_2d_nssa = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn nested_2d_round_mix(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 4
  %c5a = const 90
  for %i in 0..%len {
    %acc = i64.and %val, %c255
    for %r in 0..%rounds {
      %acc = i64.xor %acc, %c5a
    }
    %outb = i64.and %acc, %c255
    buf.store.u8 %out, %i, %outb
  }
  ret %len
}
"#;
    let crypto_nssa = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn crypto_chacha_mask_mix(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %c15 = const 15
  %c4 = const 4
  %c2 = const 2
  %c5a = const 90
  %c16 = const 16
  %rounds = const 4
  for %i in 0..%len {
    %b = buf.load.u8 %ro, %i
    %lo = i64.and %b, %c15
    %sh = i64.shl %lo, %c4
    %hi = i64.shr %b, %c2
    %mix = i64.xor %sh, %hi
    %acc = i64.or %mix, %c5a
    for %r in 0..%rounds {
      %acc = i64.xor %acc, %c5a
      %acc = i64.add %acc, %c16
    }
    %outb = i64.and %acc, %c255
    buf.store.u8 %out, %i, %outb
  }
  ret %len
}
"#;

    let explicit_cfg = FastVcFactorySliceConfig {
        write_slice: SliceWindow {
            base: 0x3000_0000,
            len: 8192,
        },
        frame_slice: SliceWindow {
            base: 0x1000_0000,
            len: 8192,
        },
        sub_writes: vec![
            SliceWindow {
                base: 0x3000_0000,
                len: 4096,
            },
            SliceWindow {
                base: 0x3000_1000,
                len: 4096,
            },
        ],
    };

    let r_fill = synthesize_and_prove_nssa_fastvc_bundle(mem_fill_nssa, None)
        .expect("factory mem_fill");
    let r_copy = synthesize_and_prove_nssa_fastvc_bundle(slice_copy_nssa, None)
        .expect("factory slice_copy");
    let r_nested = synthesize_and_prove_nssa_fastvc_bundle(nested_2d_nssa, None)
        .expect("factory nested_2d");
    let r_crypto = synthesize_and_prove_nssa_fastvc_bundle(crypto_nssa, Some(&explicit_cfg))
        .expect("factory crypto_chacha_mask_mix");

    for rep in [&r_fill, &r_copy, &r_nested, &r_crypto] {
        assert_eq!(rep.schema(), VCGEN_FASTVC_FACTORY_SCHEMA);
        assert_eq!(rep.trust_role(), VCGEN_SYNTH_TRUST_ROLE);
        assert!(!rep.execution_admitted());
        assert!(!rep.verus_receipts().is_empty());
        for &rcpt in rep.verus_receipts() {
            assert_eq!(rcpt.status, LocalVcEvidenceStatus::LocalVcCheckedUnreplayed);
            assert!(!rcpt.admitted_for_release && !rcpt.spec_verified);
        }
        assert_eq!(
            rep.bundle()
                .verify_integrity_and_verus()
                .expect("factory bundle must verify cleanly")
                .len(),
            rep.bundle().entries.len()
        );
    }

    // Confirm nested + crypto kernels synthesize all 4 new proof-carrying certificate kinds
    assert!(r_nested
        .verus_receipts()
        .iter()
        .filter(|r| r.kind == VcProofCertKind::LoopInvInduct)
        .count()
        == 2);
    for expected_kind in [
        VcProofCertKind::LoopInvInduct,
        VcProofCertKind::LiaFarkas,
        VcProofCertKind::BvCongruence,
        VcProofCertKind::SliceDisjointFrame,
    ] {
        assert!(
            r_crypto
                .verus_receipts()
                .iter()
                .any(|r| r.kind == expected_kind),
            "crypto factory bundle missing {expected_kind:?}"
        );
    }

    // Live Lean 4.35 verification of all 4 automatically synthesized bundle proofs!
    live_check_lifted_proofs_against_noble_fast_vc_sound(
        "factory_nssa",
        &[
            r_fill.lifted_lean(),
            r_copy.lifted_lean(),
            r_nested.lifted_lean(),
            r_crypto.lifted_lean(),
        ],
    );
}

#[test]
fn fastvc_v2_fail_closed_negative_controls_forged_weights_wraparound_overlap_induction_tamper() {
    // 1. Forged negative Farkas weight (`-1`) MUST be rejected fail-closed
    let neg_weight_cert = LiaFarkasCert {
        num_vars: 1,
        domain: LiaVarDomain::NonNegativeU64,
        hyp_coeffs: &[-1],
        hyp_rhs: &[0],
        goal_coeffs: &[1],
        goal_rhs: 0,
        multipliers: &[-1],
        scale: 1,
    };
    assert_eq!(
        verify_lia_farkas_cert(&neg_weight_cert),
        Err(VcCertError::NegativeFarkasMultiplier)
    );

    // Zero/negative scale rejected
    let zero_scale_cert = LiaFarkasCert {
        num_vars: 1,
        domain: LiaVarDomain::NonNegativeU64,
        hyp_coeffs: &[1],
        hyp_rhs: &[5],
        goal_coeffs: &[1],
        goal_rhs: 5,
        multipliers: &[1],
        scale: 0,
    };
    assert_eq!(
        verify_lia_farkas_cert(&zero_scale_cert),
        Err(VcCertError::ZeroScale)
    );

    // SignedI64 rejects inequality-only column slack (requires exact equality!)
    let signed_slack_cert = LiaFarkasCert {
        num_vars: 1,
        domain: LiaVarDomain::SignedI64,
        hyp_coeffs: &[2],
        hyp_rhs: &[10],
        goal_coeffs: &[1],
        goal_rhs: 10,
        multipliers: &[1],
        scale: 1,
    };
    assert_eq!(
        verify_lia_farkas_cert(&signed_slack_cert),
        Err(VcCertError::FarkasCoeffNotDominated)
    );

    // 2. Mod-2^64 wraparound controls (SliceBoundsOverflow + BvCongruence wraparound/shift)
    let wrap_slice_cert = SliceDisjointFrameCert {
        write_slice: SliceWindow {
            base: u64::MAX - 4,
            len: 8,
        },
        frame_slice: SliceWindow {
            base: 0x1000,
            len: 64,
        },
        sub_writes: &[],
    };
    assert_eq!(
        verify_slice_disjoint_frame_cert(&wrap_slice_cert),
        Err(VcCertError::SliceBoundsOverflow)
    );

    let bad_bv_mask_cert = BvCongruenceCert {
        num_vars: 1,
        exprs: &[BvCongExpr::Var { var_idx: 0 }],
        hyps: &[BvCongHyp {
            var_idx: 0,
            fact: BvMaskFact {
                mask: 0x0f,
                val: 0x10, // inconsistent: bit 4 set outside mask 0x0f!
            },
        }],
        goal_expr_id: 0,
        goal_fact: BvMaskFact {
            mask: 0x0f,
            val: 0x10,
        },
        steps: &[BvCongStep {
            expr_id: 0,
            fact: BvMaskFact {
                mask: 0x0f,
                val: 0x10,
            },
            rule: BvCongRule::Hyp { hyp_idx: 0 },
        }],
    };
    assert_eq!(
        verify_bv_congruence_cert(&bad_bv_mask_cert),
        Err(VcCertError::BvInvalidMaskFact)
    );

    let bad_bv_shift_cert = BvCongruenceCert {
        num_vars: 1,
        exprs: &[
            BvCongExpr::Var { var_idx: 0 },
            BvCongExpr::ShlConst { arg: 0, shift: 64 },
        ],
        hyps: &[BvCongHyp {
            var_idx: 0,
            fact: BvMaskFact { mask: 0, val: 0 },
        }],
        goal_expr_id: 1,
        goal_fact: BvMaskFact { mask: 0, val: 0 },
        steps: &[
            BvCongStep {
                expr_id: 0,
                fact: BvMaskFact { mask: 0, val: 0 },
                rule: BvCongRule::Hyp { hyp_idx: 0 },
            },
            BvCongStep {
                expr_id: 1,
                fact: BvMaskFact { mask: 0, val: 0 },
                rule: BvCongRule::ShlConstRule { arg_step: 0 },
            },
        ],
    };
    assert_eq!(
        verify_bv_congruence_cert(&bad_bv_shift_cert),
        Err(VcCertError::BvShiftOutOfBounds)
    );

    // Forged AddLowBitsRule attempting to preserve a non-low-bit mask across mod-2^64 addition
    let forged_bv_add_cert = BvCongruenceCert {
        num_vars: 1,
        exprs: &[
            BvCongExpr::Var { var_idx: 0 },
            BvCongExpr::Const { value: 1 },
            BvCongExpr::AddWrap { lhs: 0, rhs: 1 },
        ],
        hyps: &[BvCongHyp {
            var_idx: 0,
            fact: BvMaskFact {
                mask: 0x8000_0000_0000_0000,
                val: 0,
            },
        }],
        goal_expr_id: 2,
        goal_fact: BvMaskFact {
            mask: 0x8000_0000_0000_0000,
            val: 0,
        },
        steps: &[
            BvCongStep {
                expr_id: 0,
                fact: BvMaskFact {
                    mask: 0x8000_0000_0000_0000,
                    val: 0,
                },
                rule: BvCongRule::Hyp { hyp_idx: 0 },
            },
            BvCongStep {
                expr_id: 1,
                fact: BvMaskFact {
                    mask: u64::MAX,
                    val: 1,
                },
                rule: BvCongRule::ConstVal,
            },
            BvCongStep {
                expr_id: 2,
                fact: BvMaskFact {
                    mask: 0x8000_0000_0000_0000,
                    val: 0,
                },
                rule: BvCongRule::AddLowBitsRule {
                    lhs_step: 0,
                    rhs_step: 1,
                    low_bits: 64,
                },
            },
        ],
    };
    assert_eq!(
        verify_bv_congruence_cert(&forged_bv_add_cert),
        Err(VcCertError::BvRuleMismatch)
    );

    // 3. Overlapping slice frame & out-of-bounds sub-write rejected fail-closed
    let overlap_cert = SliceDisjointFrameCert {
        write_slice: SliceWindow {
            base: 0x1000,
            len: 0x100,
        },
        frame_slice: SliceWindow {
            base: 0x10ff,
            len: 0x100,
        },
        sub_writes: &[],
    };
    assert_eq!(
        verify_slice_disjoint_frame_cert(&overlap_cert),
        Err(VcCertError::SliceFrameOverlap)
    );

    let oob_sub_cert = SliceDisjointFrameCert {
        write_slice: SliceWindow {
            base: 0x2000,
            len: 64,
        },
        frame_slice: SliceWindow {
            base: 0x1000,
            len: 64,
        },
        sub_writes: &[SliceWindow {
            base: 0x2000,
            len: 65,
        }],
    };
    assert_eq!(
        verify_slice_disjoint_frame_cert(&oob_sub_cert),
        Err(VcCertError::SubWriteOutOfBounds)
    );

    let overlap_cfg = FastVcFactorySliceConfig {
        write_slice: SliceWindow {
            base: 0x1000,
            len: 256,
        },
        frame_slice: SliceWindow {
            base: 0x1080,
            len: 256,
        },
        sub_writes: vec![],
    };
    let simple_nssa = r#"
fn simple_copy(buf.u8 %ro, buf.u8 %out, %len: i64) -> i64 {
  for %i in 0..%len {
    %b = buf.load.u8 %ro, %i
    buf.store.u8 %out, %i, %b
  }
  ret %len
}
"#;
    let err = synthesize_and_prove_nssa_fastvc_bundle(simple_nssa, Some(&overlap_cfg))
        .expect_err("overlapping slice config must fail closed");
    assert_eq!(err.code, "E_SYNTH_SLICE_FRAME_FAILED");

    // 4. Broken induction preservation (`i' = i + 2` breaks `i <= len`) AND non-decreasing fuel
    let broken_step_prob = LoopInvInductProblem {
        name: "broken_step_plus_two".to_string(),
        num_vars: 2,
        domain: LiaVarDomain::NonNegativeU64,
        pre_coeffs: vec![1, 0],
        pre_rhs: vec![0],
        inv_coeffs: vec![1, -1],
        inv_rhs: vec![0],
        guard_coeffs: vec![1, -1],
        guard_rhs: vec![-1],
        not_guard_coeffs: vec![-1, 1],
        not_guard_rhs: vec![0],
        step_coeffs: vec![
            -1, 0, 1, 0, // i' - i <= 2
            1, 0, -1, 0, // i - i' <= -2
            0, -1, 0, 1,
            0, 1, 0, -1,
        ],
        step_rhs: vec![2, -2, 0, 0],
        variant_coeffs: vec![-1, 1],
        variant_const: 0,
        post_coeffs: vec![-1, 1],
        post_rhs: 0,
    };
    match solve_loop_inv_induct(&broken_step_prob) {
        VcSolveOutcome::Counterexample { detail, .. } => {
            assert!(
                detail.contains("preservation"),
                "expected preservation counterexample, got: {detail}"
            );
        }
        other => panic!("expected Counterexample for broken induction step, got {other:?}"),
    }

    // Mutate a valid `LoopInvInduct` cert's step sub-certificate so preservation fails in Verus core
    let VcSolveOutcome::Certified {
        cert: OwnedVcProofCert::LoopInvInduct(mut forged_loop),
        ..
    } = solve_loop_inv_induct(&build_bounded_loop_inv_induct_vc())
    else {
        panic!("expected Certified LoopInvInduct");
    };
    forged_loop.step_rhs[0] = 2; // claim i' - i <= 2 while reusing i' - i <= 1 sub-cert!
    assert_eq!(
        OwnedVcProofCert::LoopInvInduct(forged_loop).verify_with_verus_core(),
        Err(VcCertError::LoopStepCertMismatch)
    );

    // 5. Tampered bundle digest MUST fail closed on both verification and Lean lifting!
    let VcSolveOutcome::Certified { cert: slice_cert, .. } =
        solve_slice_disjoint_frame(&build_slice_copy_disjoint_frame_vc())
    else {
        panic!("expected Certified SliceDisjointFrame");
    };
    let (mut bundle, _) = SynthesizedFastVcBundle::build_verified(
        "tamper_test".to_string(),
        vec![("slice".to_string(), slice_cert)],
    )
    .expect("build valid bundle");
    bundle.bundle_blake3[0] ^= 0x01;
    assert_eq!(
        bundle.verify_integrity_and_verus(),
        Err("E_FASTVC_BUNDLE_DIGEST_MISMATCH")
    );
    assert_eq!(
        lift_fast_vc_bundle_to_lean4("tampered_bundle_should_fail", &bundle),
        Err("E_FASTVC_BUNDLE_DIGEST_MISMATCH")
    );
}

#[test]
fn fastvc_p0_bundle_digest_binds_full_cert_contents_and_rules() {
    // 1. IntervalBitmask: same-length replacement of `exprs`, `hyps`, and `steps` MUST change
    //    `bundle_blake3` and be rejected by `verify_integrity_and_verus()`!
    let VcSolveOutcome::Certified {
        cert: OwnedVcProofCert::IntervalBitmask(ibm_cert),
        ..
    } = solve_interval_bitmask(&build_noble_mem_zero_align_bitmask_vc())
    else {
        panic!("expected Certified IntervalBitmask");
    };
    let (base_ibm_bundle, _) = SynthesizedFastVcBundle::build_verified(
        "p0_ibm_digest".to_string(),
        vec![("ibm".to_string(), OwnedVcProofCert::IntervalBitmask(ibm_cert.clone()))],
    )
    .expect("build valid IntervalBitmask bundle");

    // 1a. Mutate `exprs` in-place (same length!)
    let mut ibm_mut_expr = base_ibm_bundle.clone();
    if let OwnedVcProofCert::IntervalBitmask(ref mut c) = ibm_mut_expr.entries[0].1 {
        c.exprs[2] = RangeExpr::ShlConst { arg: 1, shift: 4 };
    }
    assert_ne!(
        SynthesizedFastVcBundle::compute_digest(&ibm_mut_expr.fn_name, &ibm_mut_expr.entries),
        base_ibm_bundle.bundle_blake3,
        "mutating IntervalBitmask exprs (same length) MUST change bundle_blake3"
    );
    assert_eq!(
        ibm_mut_expr.verify_integrity_and_verus(),
        Err("E_FASTVC_BUNDLE_DIGEST_MISMATCH")
    );

    // 1b. Mutate `hyps` in-place (same length!)
    let mut ibm_mut_hyp = base_ibm_bundle.clone();
    if let OwnedVcProofCert::IntervalBitmask(ref mut c) = ibm_mut_hyp.entries[0].1 {
        c.hyps[0].fact.lo = 0x1_0008;
    }
    assert_ne!(
        SynthesizedFastVcBundle::compute_digest(&ibm_mut_hyp.fn_name, &ibm_mut_hyp.entries),
        base_ibm_bundle.bundle_blake3,
        "mutating IntervalBitmask hyps (same length) MUST change bundle_blake3"
    );
    assert_eq!(
        ibm_mut_hyp.verify_integrity_and_verus(),
        Err("E_FASTVC_BUNDLE_DIGEST_MISMATCH")
    );

    // 1c. Mutate `steps` in-place (same length!)
    let mut ibm_mut_step = base_ibm_bundle.clone();
    if let OwnedVcProofCert::IntervalBitmask(ref mut c) = ibm_mut_step.entries[0].1 {
        c.steps[0].fact.hi = c.steps[0].fact.hi.saturating_add(8);
    }
    assert_ne!(
        SynthesizedFastVcBundle::compute_digest(&ibm_mut_step.fn_name, &ibm_mut_step.entries),
        base_ibm_bundle.bundle_blake3,
        "mutating IntervalBitmask steps (same length) MUST change bundle_blake3"
    );
    assert_eq!(
        ibm_mut_step.verify_integrity_and_verus(),
        Err("E_FASTVC_BUNDLE_DIGEST_MISMATCH")
    );

    // 2. CongruenceClosure: same-length replacement of `terms`, `hyp_eqs`, and `steps` MUST
    //    change `bundle_blake3` and be rejected by `verify_integrity_and_verus()`!
    let VcSolveOutcome::Certified {
        cert: OwnedVcProofCert::CongruenceClosure(cc_cert),
        ..
    } = solve_congruence_closure(&build_resp_reply_cursor_cc_vc())
    else {
        panic!("expected Certified CongruenceClosure");
    };
    let (base_cc_bundle, _) = SynthesizedFastVcBundle::build_verified(
        "p0_cc_digest".to_string(),
        vec![("cc".to_string(), OwnedVcProofCert::CongruenceClosure(cc_cert.clone()))],
    )
    .expect("build valid CC bundle");

    let mut cc_mut_term = base_cc_bundle.clone();
    if let OwnedVcProofCert::CongruenceClosure(ref mut c) = cc_mut_term.entries[0].1 {
        c.terms[4] = CcTerm::Binary {
            op: CcBinOp::BitXor,
            lhs: 1,
            rhs: 3,
        };
    }
    assert_ne!(
        SynthesizedFastVcBundle::compute_digest(&cc_mut_term.fn_name, &cc_mut_term.entries),
        base_cc_bundle.bundle_blake3,
        "mutating CongruenceClosure terms (same length) MUST change bundle_blake3"
    );
    assert_eq!(
        cc_mut_term.verify_integrity_and_verus(),
        Err("E_FASTVC_BUNDLE_DIGEST_MISMATCH")
    );

    let mut cc_mut_hyp = base_cc_bundle.clone();
    if let OwnedVcProofCert::CongruenceClosure(ref mut c) = cc_mut_hyp.entries[0].1 {
        c.hyp_eqs[0] = (0, 2);
    }
    assert_ne!(
        SynthesizedFastVcBundle::compute_digest(&cc_mut_hyp.fn_name, &cc_mut_hyp.entries),
        base_cc_bundle.bundle_blake3,
        "mutating CongruenceClosure hyp_eqs (same length) MUST change bundle_blake3"
    );
    assert_eq!(
        cc_mut_hyp.verify_integrity_and_verus(),
        Err("E_FASTVC_BUNDLE_DIGEST_MISMATCH")
    );

    let mut cc_mut_step = base_cc_bundle.clone();
    if let OwnedVcProofCert::CongruenceClosure(ref mut c) = cc_mut_step.entries[0].1 {
        c.steps[0].rule = if matches!(c.steps[0].rule, CcStepRule::Refl) {
            CcStepRule::EvalConst
        } else {
            CcStepRule::Refl
        };
    }
    assert_ne!(
        SynthesizedFastVcBundle::compute_digest(&cc_mut_step.fn_name, &cc_mut_step.entries),
        base_cc_bundle.bundle_blake3,
        "mutating CongruenceClosure steps (same length) MUST change bundle_blake3"
    );
    assert_eq!(
        cc_mut_step.verify_integrity_and_verus(),
        Err("E_FASTVC_BUNDLE_DIGEST_MISMATCH")
    );

    // 3. BvCongruence: mutating ONLY `st.rule` (preserving `expr_id` and `fact`) MUST change
    //    `bundle_blake3` and be rejected by `verify_integrity_and_verus()`!
    let VcSolveOutcome::Certified {
        cert: OwnedVcProofCert::BvCongruence(bv_cert),
        ..
    } = solve_bv_congruence(&build_crypto_bv_congruence_vc())
    else {
        panic!("expected Certified BvCongruence");
    };
    let (base_bv_bundle, _) = SynthesizedFastVcBundle::build_verified(
        "p0_bv_digest".to_string(),
        vec![("bv".to_string(), OwnedVcProofCert::BvCongruence(bv_cert.clone()))],
    )
    .expect("build valid BvCongruence bundle");

    let mut bv_mut_rule = base_bv_bundle.clone();
    if let OwnedVcProofCert::BvCongruence(ref mut c) = bv_mut_rule.entries[0].1 {
        let last = c.steps.last_mut().expect("non-empty steps");
        last.rule = BvCongRule::ConstVal;
    }
    assert_ne!(
        SynthesizedFastVcBundle::compute_digest(&bv_mut_rule.fn_name, &bv_mut_rule.entries),
        base_bv_bundle.bundle_blake3,
        "mutating BvCongruence step.rule MUST change bundle_blake3"
    );
    assert_eq!(
        bv_mut_rule.verify_integrity_and_verus(),
        Err("E_FASTVC_BUNDLE_DIGEST_MISMATCH")
    );

    // 4. FarkasLia: length-prefix boundary disambiguation (same concatenated elements,
    //    different slice lengths) MUST produce distinct digests!
    let VcSolveOutcome::Certified {
        cert: OwnedVcProofCert::FarkasLia(lia_a),
        ..
    } = solve_farkas_lia(&build_nssa_lia_vc_suite()[0])
    else {
        panic!("expected Certified FarkasLia");
    };
    let mut lia_b = lia_a.clone();
    let moved = lia_b.hyp_coeffs.pop().expect("non-empty hyp_coeffs");
    lia_b.goal_coeffs.insert(0, moved);
    assert_ne!(
        compute_owned_vc_cert_digest(&OwnedVcProofCert::FarkasLia(lia_a)),
        compute_owned_vc_cert_digest(&OwnedVcProofCert::FarkasLia(lia_b)),
        "FarkasLia digest MUST length-prefix every slice to prevent boundary collisions"
    );
}

#[test]
fn fastvc_p1_standalone_interval_bitmask_weakened_steps_and_theorem_name_injection() {
    // 1. Construct a Verus-valid `OwnedIntervalBitmaskCert` with weakened `Hyp`, weakened
    //    `ConstVal`, weakened `ShlConstRule`, weakened `AddNoOverflow`, AND weakened final `goal_fact`!
    let weakened_cert = OwnedVcProofCert::IntervalBitmask(OwnedIntervalBitmaskCert {
        num_vars: 2,
        exprs: vec![
            RangeExpr::Var { var_idx: 0 },            // 0: base
            RangeExpr::Var { var_idx: 1 },            // 1: idx
            RangeExpr::Const { value: 16 },           // 2: 16
            RangeExpr::ShlConst { arg: 1, shift: 3 }, // 3: idx << 3
            RangeExpr::Add { lhs: 0, rhs: 3 },        // 4: base + (idx << 3)
            RangeExpr::Add { lhs: 4, rhs: 2 },        // 5: (base + (idx << 3)) + 16
        ],
        hyps: vec![
            RangeHyp {
                var_idx: 0,
                fact: RangeFact {
                    lo: 0x1000,
                    hi: 0x2000,
                    must_zero: 15, // 16-byte aligned
                    must_one: 0,
                },
            },
            RangeHyp {
                var_idx: 1,
                fact: RangeFact {
                    lo: 0,
                    hi: 63,
                    must_zero: !63u64,
                    must_one: 0,
                },
            },
        ],
        goal_expr_id: 5,
        // Final goal weakened strictly beyond last step's fact!
        goal_fact: RangeFact {
            lo: 0x0800,
            hi: 0x4000,
            must_zero: 3, // weakened from 7
            must_one: 0,
        },
        steps: vec![
            // Weakened Hyp step (lo=0x1000..0x2000, mz=15 weakened to lo=0x1000..0x2000, mz=7)
            RangeProofStep {
                expr_id: 0,
                fact: RangeFact {
                    lo: 0x1000,
                    hi: 0x2000,
                    must_zero: 7,
                    must_one: 0,
                },
                rule: RangeStepRule::Hyp { hyp_idx: 0 },
            },
            RangeProofStep {
                expr_id: 1,
                fact: RangeFact {
                    lo: 0,
                    hi: 63,
                    must_zero: !63u64,
                    must_one: 0,
                },
                rule: RangeStepRule::Hyp { hyp_idx: 1 },
            },
            // Weakened ConstVal step (exact 16 weakened to [8, 32], must_zero=7, must_one=0)
            RangeProofStep {
                expr_id: 2,
                fact: RangeFact {
                    lo: 8,
                    hi: 32,
                    must_zero: 7,
                    must_one: 0,
                },
                rule: RangeStepRule::ConstVal,
            },
            // Weakened ShlConstRule step (derived [0, 504], mz=!504 weakened to [0, 512], mz=7)
            RangeProofStep {
                expr_id: 3,
                fact: RangeFact {
                    lo: 0,
                    hi: 512,
                    must_zero: 7,
                    must_one: 0,
                },
                rule: RangeStepRule::ShlConstRule { arg_step: 1 },
            },
            // Weakened AddNoOverflow step (derived [0x1000, 0x2200] weakened to [0x0f00, 0x2400])
            RangeProofStep {
                expr_id: 4,
                fact: RangeFact {
                    lo: 0x0f00,
                    hi: 0x2400,
                    must_zero: 7,
                    must_one: 0,
                },
                rule: RangeStepRule::AddNoOverflow {
                    lhs_step: 0,
                    rhs_step: 3,
                    align_bits: 3,
                },
            },
            // Weakened AddNoOverflow step (derived [0x0f08, 0x2420] weakened to [0x0e00, 0x3000])
            RangeProofStep {
                expr_id: 5,
                fact: RangeFact {
                    lo: 0x0e00,
                    hi: 0x3000,
                    must_zero: 7,
                    must_one: 0,
                },
                rule: RangeStepRule::AddNoOverflow {
                    lhs_step: 4,
                    rhs_step: 2,
                    align_bits: 3,
                },
            },
        ],
    });

    // Must pass Verus-verified checker AND standalone Lean 4.35 lifter AND live Lean 4.35!
    assert!(weakened_cert.verify_with_verus_core().is_ok());
    let lifted_weak = lift_vc_cert_to_lean4("weakened_interval_bitmask_live", &weakened_cert)
        .expect("standalone lifter must accept Verus-valid weakened IntervalBitmask steps");
    assert_eq!(
        scan_lean_forbidden_tokens(lifted_weak.lean_source.as_bytes()),
        Ok(())
    );

    let lean_bin =
        resolve_lean_bin().expect("pinned Lean 4.35 must be available for weakened step check");
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-fastvc-weakened-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let file_path = tmp_dir.join("weakened_interval_bitmask_live.lean");
    std::fs::write(&file_path, &lifted_weak.lean_source).expect("write weakened lean file");
    let out = Command::new(&lean_bin)
        .arg(&file_path)
        .output()
        .expect("run Lean 4.35 on weakened IntervalBitmask proof");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Lean 4.35 rejected standalone weakened IntervalBitmask proof:\nstdout:\n{stdout}\nstderr:\n{stderr}\nsource:\n{}",
        lifted_weak.lean_source
    );
    assert!(
        !stdout.contains("sorryAx")
            && !stdout.contains("ofReduceBool")
            && !stdout.contains("ofReduceNat"),
        "weakened IntervalBitmask proof used forbidden axioms:\n{stdout}"
    );
    let _ = std::fs::remove_dir_all(&tmp_dir);

    // 2. Theorem name injection / invalid identifiers MUST fail closed in ALL THREE lifters!
    let (bundle, _) = SynthesizedFastVcBundle::build_verified(
        "inj_test".to_string(),
        vec![("weak".to_string(), weakened_cert.clone())],
    )
    .expect("build bundle");
    let long_name = "a".repeat(129);
    let injected_names = [
        "foo : True := by sorry --",
        "",
        "1starts_with_digit",
        "has-hyphen",
        "has space",
        "good\naxiom evil : False",
        "theorem",
        "sorry",
        "axiom",
        "_",
        long_name.as_str(),
    ];
    for bad_name in injected_names {
        assert!(
            matches!(
                lift_vc_cert_to_lean4(bad_name, &weakened_cert),
                Err(VcLiftError::InvalidTheoremName(_))
            ),
            "lift_vc_cert_to_lean4 must reject injected/invalid theorem_name `{bad_name}`"
        );
        assert!(
            matches!(
                lift_vc_cert_against_noble_fast_vc_sound(bad_name, &weakened_cert),
                Err(VcLiftError::InvalidTheoremName(_))
            ),
            "lift_vc_cert_against_noble_fast_vc_sound must reject `{bad_name}`"
        );
        assert!(
            lift_fast_vc_bundle_to_lean4(bad_name, &bundle).is_err(),
            "lift_fast_vc_bundle_to_lean4 must reject `{bad_name}`"
        );
    }
}

#[test]
fn fastvc_p1_ast_driven_nssa_factory_tracks_bounds_offsets_and_rejects_invalid_mutations() {
    // 1. Mutating concrete loop bound `%n` changes the synthesized `LoopInvInduct` + `LiaFarkas`
    //    VCs and `bundle_blake3`, and exceeding buffer capacity fails closed!
    let bounded_n8 = r#"
@requires slice %ro base=0x10000000 len=16
@requires slice %out base=0x20000000 len=16
fn bounded_fill(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %n = const 8
  %byte = i64.and %val, %c255
  for %i in 0..%n {
    buf.store.u8 %out, %i, %byte
  }
  ret %n
}
"#;
    let bounded_n12 = bounded_n8.replace("%n = const 8", "%n = const 12");
    let bounded_n20_oob = bounded_n8.replace("%n = const 8", "%n = const 20");

    let rep8 = synthesize_and_prove_nssa_fastvc_bundle(bounded_n8, None)
        .expect("n=8 <= len=16 must succeed");
    let rep12 = synthesize_and_prove_nssa_fastvc_bundle(&bounded_n12, None)
        .expect("n=12 <= len=16 must succeed");
    assert_ne!(
        rep8.bundle().bundle_blake3,
        rep12.bundle().bundle_blake3,
        "mutating .nssa loop bound MUST change synthesized VC bundle_blake3"
    );
    // Confirm actual constant bounds 8 vs 12 are embedded in the LoopInvInduct certificates
    let loop8_rhs = rep8
        .bundle()
        .entries
        .iter()
        .find_map(|(_, c)| match c {
            OwnedVcProofCert::LoopInvInduct(l) => Some(l.inv_rhs.clone()),
            _ => None,
        })
        .expect("loop cert in rep8");
    let loop12_rhs = rep12
        .bundle()
        .entries
        .iter()
        .find_map(|(_, c)| match c {
            OwnedVcProofCert::LoopInvInduct(l) => Some(l.inv_rhs.clone()),
            _ => None,
        })
        .expect("loop cert in rep12");
    assert!(loop8_rhs.contains(&8) && !loop8_rhs.contains(&12));
    assert!(loop12_rhs.contains(&12) && !loop12_rhs.contains(&8));

    let err_oob = synthesize_and_prove_nssa_fastvc_bundle(&bounded_n20_oob, None)
        .expect_err("n=20 > len=16 MUST fail closed");
    assert_eq!(err_oob.code, "E_SYNTH_LIA_COUNTEREXAMPLE");

    // 2. Mutating `@requires slice` base/len and loop index offset changes the synthesized
    //    `SliceDisjointFrame` + `LiaFarkas` VCs, and invalid offsets/overlaps fail closed!
    let offset_ok_nssa = r#"
@requires slice %ro base=0x10000000 len=64
@requires slice %out base=0x20000000 len=64
fn offset_fill(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %n = const 32
  %off = const 4
  %byte = i64.and %val, %c255
  for %i in 0..%n {
    %idx = i64.add %i, %off
    buf.store.u8 %out, %idx, %byte
  }
  ret %n
}
"#;
    let offset_reloc = offset_ok_nssa.replace("base=0x20000000", "base=0x30000000");
    let offset_oob = offset_ok_nssa.replace("%off = const 4", "%off = const 40");
    let slice_overlap = offset_ok_nssa.replace("base=0x20000000", "base=0x10000020");

    let rep_off = synthesize_and_prove_nssa_fastvc_bundle(offset_ok_nssa, None)
        .expect("32 + 4 <= 64 must succeed");
    let rep_reloc = synthesize_and_prove_nssa_fastvc_bundle(&offset_reloc, None)
        .expect("relocated disjoint slice must succeed");
    assert_ne!(
        rep_off.bundle().bundle_blake3,
        rep_reloc.bundle().bundle_blake3,
        "mutating @requires slice base MUST change synthesized VC bundle_blake3"
    );
    let has_reloc_base = rep_reloc.bundle().entries.iter().any(|(_, c)| match c {
        OwnedVcProofCert::SliceDisjointFrame(s) => s.write_slice.base == 0x3000_0000,
        _ => false,
    });
    assert!(has_reloc_base, "SliceDisjointFrame must embed actual parsed base 0x3000_0000");

    let err_off_oob = synthesize_and_prove_nssa_fastvc_bundle(&offset_oob, None)
        .expect_err("32 + 40 > 64 MUST fail closed");
    assert_eq!(err_off_oob.code, "E_SYNTH_LIA_COUNTEREXAMPLE");

    let err_overlap = synthesize_and_prove_nssa_fastvc_bundle(&slice_overlap, None)
        .expect_err("overlapping @requires slices MUST fail closed");
    assert_eq!(err_overlap.code, "E_SYNTH_SLICE_FRAME_FAILED");

    // 3. No dummy `[0x2000_0000, +4096)` slice is fabricated when `slice_cfg == None` and no
    //    `@requires slice` is declared!
    let no_slice_decl = r#"
@pre readable_const 0 8
fn no_dummy_slice(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  for %i in 0..%len {
    %b = buf.load.u8 %ro, %i
    buf.store.u8 %out, %i, %b
  }
  ret %len
}
"#;
    let rep_no_slice = synthesize_and_prove_nssa_fastvc_bundle(no_slice_decl, None)
        .expect("symbolic slice copy without concrete slice geometry succeeds");
    assert!(
        !rep_no_slice
            .bundle()
            .entries
            .iter()
            .any(|(_, c)| matches!(c, OwnedVcProofCert::SliceDisjointFrame(_))),
        "must NOT fabricate dummy SliceDisjointFrame when neither slice_cfg nor @requires slice is supplied"
    );

    // 4. Symbolic loop index mutation (`%i + 1` on `0..%len`) MUST fail closed!
    let symbolic_oob_offset = r#"
@pre readable_const 0 8
fn sym_off_by_one(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c1 = const 1
  for %i in 0..%len {
    %idx = i64.add %i, %c1
    %b = buf.load.u8 %ro, %i
    buf.store.u8 %out, %idx, %b
  }
  ret %len
}
"#;
    let err_sym = synthesize_and_prove_nssa_fastvc_bundle(symbolic_oob_offset, None)
        .expect_err("symbolic i + 1 store under 0..len MUST fail closed");
    assert_eq!(err_sym.code, "E_SYNTH_LIA_COUNTEREXAMPLE");

    // 5. Unsupported constructs & unsound mutations MUST fail closed!
    let branch_nssa = r#"
@pre readable_const 0 8
fn with_branch(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  if %val {
    %c0 = const 0
    buf.store.u8 %out, %c0, %c0
  } else {
    %c1 = const 1
  }
  ret %len
}
"#;
    let err_branch = synthesize_and_prove_nssa_fastvc_bundle(branch_nssa, None)
        .expect_err("unsupported `if` statement MUST fail closed");
    assert_eq!(err_branch.code, "E_SYNTH_UNSUPPORTED_STMT");

    let mutate_iter_nssa = r#"
@pre readable_const 0 8
fn mutates_iter(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c1 = const 1
  for %i in 0..%len {
    %i = i64.add %i, %c1
  }
  ret %len
}
"#;
    let err_mut_iter = synthesize_and_prove_nssa_fastvc_bundle(mutate_iter_nssa, None)
        .expect_err("mutating loop iterator MUST fail closed");
    assert_eq!(err_mut_iter.code, "E_SYNTH_LOOP_MUTATES_BOUND_OR_ITER");

    let unbounded_idx_nssa = r#"
@pre readable_const 0 8
fn unbounded_idx(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c0 = const 0
  buf.store.u8 %out, %val, %c0
  ret %len
}
"#;
    let err_unbounded = synthesize_and_prove_nssa_fastvc_bundle(unbounded_idx_nssa, None)
        .expect_err("unbounded variable memory index MUST fail closed");
    assert_eq!(err_unbounded.code, "E_SYNTH_UNBOUNDED_MEM_INDEX");

    // 6. Sound loop-invariant BvCongruence fixed point: toggling bit 0 inside a loop MUST NOT
    //    unroll once and falsely claim bit 0 is fixed!
    let toggle_bit0_nssa = r#"
@pre readable_const 0 8
fn toggle_bit0(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c1 = const 1
  %c255 = const 255
  %acc = const 1
  for %r in 0..%len {
    %acc = i64.xor %acc, %c1
  }
  %outb = i64.and %acc, %c255
  for %i in 0..%len {
    buf.store.u8 %out, %i, %outb
  }
  ret %len
}
"#;
    let rep_toggle = synthesize_and_prove_nssa_fastvc_bundle(toggle_bit0_nssa, None)
        .expect("toggle_bit0 loop invariant must synthesize soundly");
    for (_, cert) in &rep_toggle.bundle().entries {
        if let OwnedVcProofCert::BvCongruence(bv) = cert {
            assert_eq!(
                bv.goal_fact.mask & 1,
                0,
                "toggling bit 0 across arbitrary iterations MUST NOT claim bit 0 is fixed (no 1-iter unrolling!)"
            );
        }
    }

    // Live Lean 4.35 verification of all newly synthesized AST-driven bundles!
    live_check_lifted_proofs_against_noble_fast_vc_sound(
        "p1_ast_factory",
        &[
            rep8.lifted_lean(),
            rep12.lifted_lean(),
            rep_off.lifted_lean(),
            rep_reloc.lifted_lean(),
            rep_toggle.lifted_lean(),
        ],
    );
}
