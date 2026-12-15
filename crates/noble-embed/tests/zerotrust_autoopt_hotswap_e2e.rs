#![forbid(unsafe_code)]
//! Deterministic E2E Integration Test for the Zero-POSIX / Zero-Trust Auto-Optimizing `.npkg`
//! W^X Hot-Swap Pipeline (`crates/noble-embed/tests/zerotrust_autoopt_hotswap_e2e.rs`).
//!
//! Runs 100% offline (<5s, zero network, zero subprocesses, zero POSIX syscalls inside the core)
//! inside `nix flake check --offline` and verifies:
//! 1. Stage 1 baseline `v1` (`24 * n + 18`, 16 B, stack 64 B) passes SP 800-208 LMS `.npkg`,
//!    `CERTIFIED_BOUND_COMMITMENT_DOMAIN`, `#![no_std]` `NoStdLeanKernel` CIC typechecking,
//!    private-constructor `AdmissionCapability`, `ZeroTrustSlotController<InMemorySlotStorage>`,
//!    and `BareMetalWxDispatcher` (`RW+NX -> anti-TOCTOU re-hash -> R+X -> TLB flush -> gen 1`).
//! 2. Stage 2 untrusted optimizer `v2` (`10 * n + 8`, 8 B, stack 32 B) dominates `v1` (`2.40x`
//!    tighter slope), stages on disjoint 4 KiB page (`0x101000`), atomically swaps `gen 1 -> gen 2`,
//!    and revokes `gen 1` (`0x100000`).
//! 3. Stage 3 live 4-attack adversarial red-team battery blocks ALL 4 attacks fail-closed without
//!    disturbing active `gen 2` (`v2`):
//!    - Attack A: 1-bit `.npkg` code tamper -> `E_NPKG_CORE_SECTION_HASH_MISMATCH`
//!    - Attack B: forged tighter `ProvenBound` -> `E_BOUND_COMMITMENT_MISMATCH`
//!    - Attack C: regressed weaker `v3` (`40 * n + 50`) -> retained `v2` @ `gen 2`
//!    - Attack D: executing revoked `gen 1` page -> `E_BM_WX_SLOT_REVOKED`
//! 4. Stage 4 final receipt JSON serializes cleanly with exact counts, digests, and invariants.

#[path = "../examples/zerotrust_autoopt_hotswap.rs"]
mod demo;

use noble_pcc::release::CERTIFIED_BOUND_COMMITMENT_DOMAIN;
use noble_verify_core::ports::NOSTD_LEAN_KERNEL_ID;
use noble_verify_core::pqc_lms::encode_hex;

#[test]
fn zerotrust_autoopt_npkg_wx_hotswap_end_to_end_and_four_attacks() {
    let report = demo::run_full_demo().expect("4-stage zero-trust auto-opt hot-swap must succeed");

    // Global metadata & Zero-POSIX guarantees
    assert_eq!(report.schema, "noble-zerotrust-autoopt-hotswap-receipt/v1");
    assert!(report.zero_posix_core);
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

    // Stage 3: Live 4-attack adversarial red-team battery (all 4 fail closed, gen 2 preserved)
    assert_eq!(report.redteam_total_count, 4);
    assert_eq!(report.redteam_blocked_count, 4);
    assert_eq!(report.stage3_redteam_attacks.len(), 4);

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
    assert!(json.contains("\"final_active_generation\": 2"));
    assert!(json.contains("\"redteam_blocked_count\": 4"));
    assert!(json.contains("E_BOUND_COMMITMENT_MISMATCH"));
    assert!(json.contains("E_BM_WX_SLOT_REVOKED"));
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
