#![forbid(unsafe_code)]
//! Deterministic E2E Integration Test for the Zero-POSIX / Zero-Trust Auto-Optimizing `.npkg`
//! W^X Hot-Swap Pipeline (`crates/noble-embed/tests/zerotrust_autoopt_hotswap_e2e.rs`).
//!
//! Runs 100% offline (<5s, zero network, zero subprocesses, zero POSIX syscalls inside the core)
//! inside `nix flake check --offline` and verifies:
//! 1. Stage 1 baseline `v1` (`24 * n + 18`, 16 B, stack 64 B) passes SP 800-208 LMS `.npkg`,
//!    `CERTIFIED_BOUND_COMMITMENT_DOMAIN`, `#![no_std]` `NoStdLeanKernel` CIC typechecking,
//!    honest `ReleaseProfile::CompilationVerified` + `ProofScope::BoundedDomain { 1024 }`
//!    private-constructor `AdmissionCapability` (`leakage = None`, `spec_agreement =
//!    NotEstablished`, only `final_memory.stack_bound` established),
//!    `ZeroTrustSlotController<InMemorySlotStorage>`, and `BareMetalWxDispatcher`
//!    (`RW+NX -> anti-TOCTOU re-hash -> R+X -> TLB flush -> gen 1`).
//! 2. Stage 2 untrusted optimizer `v2` (`10 * n + 8`, 8 B, stack 32 B) dominates `v1` (`2.40x`
//!    tighter slope), stages on disjoint 4 KiB page (`0x101000`), atomically swaps `gen 1 -> gen 2`,
//!    and revokes `gen 1` (`0x100000`).
//! 3. Stage 3 live 5-attack adversarial red-team battery blocks ALL 5 attacks fail-closed without
//!    disturbing active `gen 2` (`v2`):
//!    - Attack A: 1-bit `.npkg` code tamper -> `E_NPKG_CORE_SECTION_HASH_MISMATCH`
//!    - Attack B: forged tighter `ProvenBound` -> `E_BOUND_COMMITMENT_MISMATCH`
//!    - Attack C: regressed weaker `v3` (`40 * n + 50`) -> retained `v2` @ `gen 2`
//!    - Attack D: executing revoked `gen 1` page -> `E_BM_WX_SLOT_REVOKED`
//!    - Attack E: overclaim promotion of verified `v2` `CompilationVerified`/`BoundedDomain`
//!      evidence (`leakage = None`) to `ReleaseProfile::SecretHandlingExecution` ->
//!      `E_ADMISSION_MISSING_SPEC_AGREEMENT` (plus `CallableCalleeWitness` denial
//!      `E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE` and strict unbounded policy denial
//!      `E_ADMISSION_BOUNDED_DOMAIN_REJECTED`)
//! 4. Stage 4 final receipt JSON serializes cleanly with honest profile/scope disclosure
//!    (`proof_scope_honest_note`), exact counts, digests, and invariants.

#[path = "../examples/zerotrust_autoopt_hotswap.rs"]
mod demo;

use noble_pcc::release::CERTIFIED_BOUND_COMMITMENT_DOMAIN;
use noble_verify_core::evidence::{
    E_ADMISSION_BOUNDED_DOMAIN_REJECTED, E_ADMISSION_MISSING_LEAKAGE_POLICY,
    E_ADMISSION_MISSING_SPEC_AGREEMENT, E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
};
use noble_verify_core::ports::NOSTD_LEAN_KERNEL_ID;
use noble_verify_core::pqc_lms::encode_hex;

#[test]
fn zerotrust_autoopt_npkg_wx_hotswap_end_to_end_and_five_attacks() {
    let report = demo::run_full_demo().expect("4-stage zero-trust auto-opt hot-swap must succeed");

    // Global metadata, honest profile/scope alignment, & Zero-POSIX guarantees
    assert_eq!(report.schema, "noble-zerotrust-autoopt-hotswap-receipt/v1");
    assert!(report.zero_posix_core);
    assert_eq!(report.release_profile, "compilation_verified");
    assert_eq!(report.proof_scope, "bounded_domain(max_input_measure=1024)");
    assert_eq!(report.leakage_policy_established, "none");
    assert!(!report.spec_agreement_established);
    assert!(!report.caller_visible_final_memory_complete);
    assert_eq!(report.proof_scope_honest_note, demo::PROOF_SCOPE_HONEST_NOTE);
    assert!(report.proof_scope_honest_note.contains("NoStdLeanKernel"));
    assert!(report.proof_scope_honest_note.contains("NobleSystemMasterE2E"));
    assert!(report.proof_scope_honest_note.contains("NobleAeadUniversalE2E"));
    assert!(report
        .proof_scope_honest_note
        .contains("NobleCnsa2UniversalChannelE2E"));
    assert_eq!(
        report.bound_commitment_domain,
        CERTIFIED_BOUND_COMMITMENT_DOMAIN
    );

    let expected_v1_b3 = encode_hex(blake3::hash(&demo::CODE_V1).as_bytes());
    let expected_v2_b3 = encode_hex(blake3::hash(&demo::CODE_V2).as_bytes());

    // Stage 1: Baseline v1 -> gen 1 @ 0x100000
    let s1 = &report.stage1_baseline_v1;
    assert_eq!(s1.label, "v1-baseline");
    assert_eq!(s1.decision, "installed_initial_gen1");
    assert_eq!(s1.release_profile, "compilation_verified");
    assert_eq!(s1.proof_scope, "bounded_domain(max_input_measure=1024)");
    assert!(!s1.leakage_established);
    assert_eq!(s1.artifact_blake3, expected_v1_b3);
    assert_eq!(s1.code_len_bytes, demo::CODE_V1.len());
    assert_eq!(s1.bound_formula, "24*n + 18");
    assert_eq!(s1.bound_at_n0, 18);
    assert_eq!(s1.bound_at_n1024, 24_594);
    assert_eq!(s1.stack_bound_bytes, 64);
    assert_eq!(s1.lms_leaf_q, 0);
    assert_eq!(s1.lean_kernel_id, NOSTD_LEAN_KERNEL_ID);
    assert!(
        s1.lean_checked_decls >= 20,
        "expected >= 20 Lean 4.35 declarations checked for v1, got {}",
        s1.lean_checked_decls
    );
    assert!(s1.lean_checked_theorems >= 1);
    assert!(s1.lean_steps_used > 0);
    assert!(s1.lean_axioms.is_empty(), "expected 0 axioms for v1");
    assert_eq!(s1.active_generation, 1);
    assert_eq!(s1.active_base_vaddr_hex, "0x100000");
    assert_eq!(s1.revoked_generation, None);

    // Stage 2: Optimized v2 -> gen 2 @ disjoint 4 KiB page 0x101000, gen 1 revoked
    let s2 = &report.stage2_hotswap_v2;
    assert_eq!(s2.label, "v2-autoopt");
    assert_eq!(s2.decision, "hotswapped_proven_step_bound_strictly_tighter");
    assert_eq!(s2.release_profile, "compilation_verified");
    assert_eq!(s2.proof_scope, "bounded_domain(max_input_measure=1024)");
    assert!(!s2.leakage_established);
    assert_eq!(s2.artifact_blake3, expected_v2_b3);
    assert_eq!(s2.code_len_bytes, demo::CODE_V2.len());
    assert_eq!(s2.bound_formula, "10*n + 8");
    assert_eq!(s2.bound_at_n0, 8);
    assert_eq!(s2.bound_at_n1024, 10_248);
    assert_eq!(s2.stack_bound_bytes, 32);
    assert_eq!(s2.lms_leaf_q, 1);
    assert_eq!(s2.lean_kernel_id, NOSTD_LEAN_KERNEL_ID);
    assert!(
        s2.lean_checked_decls >= 20,
        "expected >= 20 Lean 4.35 declarations checked for v2, got {}",
        s2.lean_checked_decls
    );
    assert!(s2.lean_axioms.is_empty(), "expected 0 axioms for v2");
    assert_eq!(s2.active_generation, 2);
    assert_eq!(s2.active_base_vaddr_hex, "0x101000");
    assert_eq!(s2.revoked_generation, Some(1));
    assert_eq!(s2.revoked_base_vaddr_hex.as_deref(), Some("0x100000"));
    assert_eq!(report.bound_order_v2_vs_v1, "lhs_strictly_tighter");
    assert_eq!(report.bound_improvement_ratio_slope, "2.40x");
    assert_eq!(report.bound_improvement_ratio_n1024, "2.40x");

    // Stage 3: Live 5-attack adversarial red-team battery (all 5 fail closed, gen 2 preserved)
    assert_eq!(report.redteam_total_count, 5);
    assert_eq!(report.redteam_blocked_count, 5);
    assert_eq!(report.stage3_redteam_attacks.len(), 5);

    let atk_a = &report.stage3_redteam_attacks[0];
    assert_eq!(atk_a.attack_id, "Attack A");
    assert!(atk_a.blocked);
    assert_eq!(atk_a.error_code, "E_NPKG_CORE_SECTION_HASH_MISMATCH");
    assert_eq!(atk_a.active_gen_preserved, 2);
    assert_eq!(atk_a.active_artifact_preserved, expected_v2_b3);

    let atk_b = &report.stage3_redteam_attacks[1];
    assert_eq!(atk_b.attack_id, "Attack B");
    assert!(atk_b.blocked);
    assert_eq!(atk_b.error_code, demo::E_BOUND_COMMITMENT_MISMATCH);
    assert_eq!(atk_b.active_gen_preserved, 2);
    assert_eq!(atk_b.active_artifact_preserved, expected_v2_b3);

    let atk_c = &report.stage3_redteam_attacks[2];
    assert_eq!(atk_c.attack_id, "Attack C");
    assert!(atk_c.blocked);
    assert_eq!(atk_c.error_code, "E_SLOT_RETAINED_STRONGER_INCUMBENT");
    assert_eq!(atk_c.active_gen_preserved, 2);
    assert_eq!(atk_c.active_artifact_preserved, expected_v2_b3);

    let atk_d = &report.stage3_redteam_attacks[3];
    assert_eq!(atk_d.attack_id, "Attack D");
    assert!(atk_d.blocked);
    assert_eq!(atk_d.error_code, "E_BM_WX_SLOT_REVOKED");
    assert_eq!(atk_d.active_gen_preserved, 2);
    assert_eq!(atk_d.active_artifact_preserved, expected_v2_b3);

    let atk_e = &report.stage3_redteam_attacks[4];
    assert_eq!(atk_e.attack_id, "Attack E");
    assert!(atk_e.blocked);
    assert_eq!(atk_e.error_code, E_ADMISSION_MISSING_SPEC_AGREEMENT);
    assert!(atk_e.detail.contains(E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE));
    assert!(atk_e.detail.contains(E_ADMISSION_BOUNDED_DOMAIN_REJECTED));
    assert!(atk_e.detail.contains("leakage=None"));
    assert_eq!(atk_e.active_gen_preserved, 2);
    assert_eq!(atk_e.active_artifact_preserved, expected_v2_b3);

    // Stage 4: Final Receipt integrity & JSON serialization
    assert_eq!(report.final_active_generation, 2);
    assert_eq!(report.final_active_vaddr_hex, "0x101000");
    assert_eq!(report.final_active_artifact_blake3, expected_v2_b3);
    assert!(
        report.total_lean_decls_checked >= 60,
        "expected >= 60 total Lean 4.35 decls checked across v1/v2/v3, got {}",
        report.total_lean_decls_checked
    );

    let json = serde_json::to_string_pretty(&report).expect("serialize demo report to JSON");
    assert!(json.contains("\"release_profile\": \"compilation_verified\""));
    assert!(json.contains("\"proof_scope\": \"bounded_domain(max_input_measure=1024)\""));
    assert!(json.contains("\"leakage_policy_established\": \"none\""));
    assert!(json.contains("\"proof_scope_honest_note\""));
    assert!(json.contains("\"final_active_generation\": 2"));
    assert!(json.contains("\"redteam_blocked_count\": 5"));
    assert!(json.contains("\"redteam_total_count\": 5"));
    assert!(json.contains("E_BOUND_COMMITMENT_MISMATCH"));
    assert!(json.contains("E_BM_WX_SLOT_REVOKED"));
    assert!(json.contains(E_ADMISSION_MISSING_SPEC_AGREEMENT));
    assert!(!json.contains("\"release_profile\": \"secret_handling_execution\""));
    assert!(!json.contains("\"proof_scope\": \"unbounded_symbolic\""));
}

#[test]
fn callable_callee_without_leakage_rejected_fail_closed_for_secret_handling() {
    use std::collections::BTreeMap;
    use noble_verify_core::evidence::{
        AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
        LeakagePolicyKind, ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence,
        ResourceObserverKind, SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    };
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
        ResourceUnit,
    };

    let checker_digest = *blake3::hash(b"noble-honest-leakage-gate-test/v1").as_bytes();
    let spec_id = *blake3::hash(b"noble-spec/v1:mac_mix_zerotrust").as_bytes();
    let artifact_b3 = *blake3::hash(&demo::CODE_V2).as_bytes();
    let stmt_digest = *blake3::hash(b"noble-stmt-digest/v1:v2").as_bytes();

    let mut policy = ConsumerAdmissionPolicy::strict(checker_digest).expect("strict policy");
    policy.allow_bounded_domain = true;
    policy.allowed_bounded_domain = Some(1024);
    policy.required_leakage_policy = Some(LeakagePolicyKind::ConstantTimeControlAndAddress);

    let authority = policy
        .mint_verified_authority(stmt_digest)
        .expect("mint consumer authority");
    let thm = |name: &str| {
        TheoremRef::new(
            "ZeroTrustAutoOpt",
            name,
            *blake3::hash(name.as_bytes()).as_bytes(),
        )
        .expect("theorem ref")
    };
    let dom = InputDomain::new(
        "packet_len_u64_le_1024",
        BTreeMap::from([(
            "n".to_string(),
            InputParamRange {
                min: 0,
                max: Some(1024),
            },
        )]),
    )
    .expect("valid domain");
    let step_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        dom,
        BoundExpr::Linear {
            coeff: 10,
            var: "n".to_string(),
            offset: 8,
        },
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "kernel_certified_thm",
    )
    .expect("step bound");
    let stack_bound = ProvenBound::new(
        ResourceUnit::StackBytes,
        InputDomain::new("unit_const", BTreeMap::new()).expect("const domain"),
        BoundExpr::Const(32),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "kernel_certified_thm.stack_bound",
    )
    .expect("stack bound");

    // Even when CallableCallee obligations are fully populated, omitting `leakage` (`None`)
    // MUST still be rejected fail-closed for `ReleaseProfile::SecretHandlingExecution`.
    let callee_without_leakage = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "noble_mac_mix".to_string(),
            artifact_blake3: artifact_b3,
            source_ssa_blake3: *blake3::hash(b"noble_mac_mix.nssa").as_bytes(),
            spec_id: Some(spec_id),
            checker_digest,
            statement_authority: authority,
        },
        ExecutionModel::X86_64StoreWorld,
        ProofScope::BoundedDomain {
            max_input_measure: 1024,
        },
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry_ok")),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::Established(thm("ret_val")),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("out_bytes")),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("frame_pres")),
                private_frame_extent: PropertyStatus::Established(thm("priv_frame")),
                stack_safety: PropertyStatus::Established(thm("stack_safe")),
                return_slot_integrity: PropertyStatus::Established(thm("ret_slot")),
                region_frame_disjointness: PropertyStatus::Established(thm("reg_disj")),
                stack_bound: PropertyStatus::Established(stack_bound),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id,
                behavioral_spec_ref: thm("spec_agree"),
            }),
            termination: PropertyStatus::Established(thm("terminates")),
            execution_bound: ResourceEvidence::proven(step_bound),
            access_safety: PropertyStatus::Established(thm("access_safe")),
            abi_restoration: PropertyStatus::Established(thm("abi_restore")),
            leakage: None,
        },
    )
    .expect("construct callee evidence without leakage");

    let err = policy
        .authorize(
            &callee_without_leakage,
            ReleaseProfile::SecretHandlingExecution,
        )
        .expect_err("CallableCallee evidence without leakage MUST fail closed for SecretHandlingExecution");
    assert_eq!(err.code, E_ADMISSION_MISSING_LEAKAGE_POLICY);
}

#[test]
fn nostd_lean_kernel_rejects_sorry_injection_and_cross_artifact_proof_transplant() {
    use noble_verify_core::lean_kernel_nostd::KernelCheckLimits;
    use noble_verify_core::option_b_dag::{
        E_NOSTD_OPTB_FORBIDDEN_AXIOM, E_NOSTD_OPTB_STMT_MISMATCH,
    };
    use noble_verify_core::ports::{NoStdLeanKernel, ProofKernelPort};

    let kernel = NoStdLeanKernel::new();
    let limits = KernelCheckLimits::default_nostd();

    let v1_ndjson = format!("{}{}", demo::LEAN435_EXPORT_PRELUDE, demo::LEAN435_V1_SUFFIX);
    let v2_ndjson = format!("{}{}", demo::LEAN435_EXPORT_PRELUDE, demo::LEAN435_V2_SUFFIX);
    let v2_b3 = *blake3::hash(&demo::CODE_V2).as_bytes();
    let v2_binding = demo::build_consumer_option_b_binding(&v2_b3, demo::CODE_V2.len(), 10, 8, 32)
        .expect("build v2 consumer binding");

    // 1. Injecting `sorryAx` into a genuine Lean 4.35 export fails closed immediately.
    let forged_sorry = format!(
        "{v2_ndjson}{{\"in\":999991,\"str\":{{\"pre\":0,\"str\":\"sorryAx\"}}}}\n{{\"ie\":999991,\"sort\":0}}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":999991,\"type\":999991}}}}\n"
    );
    let err_sorry =
        ProofKernelPort::verify_option_b_export(&kernel, forged_sorry.as_bytes(), &v2_binding, &limits)
            .expect_err("injected sorryAx must fail closed");
    assert_eq!(err_sorry.code(), E_NOSTD_OPTB_FORBIDDEN_AXIOM);

    // 2. Transplanting v1's genuine Lean 4.35 proof onto v2's consumer binding fails closed.
    let err_transplant =
        ProofKernelPort::verify_option_b_export(&kernel, v1_ndjson.as_bytes(), &v2_binding, &limits)
            .expect_err("cross-artifact proof transplant must fail closed");
    assert_eq!(err_transplant.code(), E_NOSTD_OPTB_STMT_MISMATCH);
}
