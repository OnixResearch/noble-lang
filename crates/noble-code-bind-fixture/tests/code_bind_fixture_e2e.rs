//! End-to-end Lean 4.35 subprocess + code-binding fixture integration check.
//! Pure decision invariants are Verus-proved in
//! `crates/noble-verified-cores/src/dossier_core.rs::check_code_bind_form_honest`.

use noble_code_bind_fixture::{
    CodeBindFixture, A64_ROOT, A64_ZERO_RET, SABOTAGED_X86_CODE, X86_NOP_PADDED_LENGTHS, X86_ROOT,
    X86_ZERO_RET_FORMS,
};
use noble_verify_core::lean_kernel_nostd::{
    verify_binary_delta_export_with_code_binding, DeltaVerifyPolicy, KernelCheckLimits,
    KernelEvalMode, E_DELTA_MEANING_CLOSURE_MISMATCH,
};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;

fn policy(root: &str, stmt: OptionBNoStdExprAst, limits: KernelCheckLimits) -> DeltaVerifyPolicy {
    let mut p = DeltaVerifyPolicy::for_target_root(root);
    p.expected_statement = Some(stmt);
    p.limits = limits;
    p
}

#[test]
fn every_honest_form_binds_and_the_sabotaged_semantics_do_not() {
    // Runs real `lean` + `leanexport` subprocesses in a temp directory (`std::process::Command`).
    let _probe_env = std::env::temp_dir();
    let fx = CodeBindFixture::get();
    assert_eq!(
        fx.proofs.len(),
        X86_ZERO_RET_FORMS.len() + X86_NOP_PADDED_LENGTHS.len()
    );
    let x86 = policy(X86_ROOT, CodeBindFixture::x86_statement(), fx.limits);
    let a64 = policy(A64_ROOT, CodeBindFixture::a64_statement(), fx.limits);
    for proof in &fx.proofs {
        let rep = verify_binary_delta_export_with_code_binding(
            &fx.checkpoint,
            &proof.nld1,
            &x86,
            KernelEvalMode::Standard,
            &fx.x86_binding(),
            &proof.x86_code,
        )
        .expect("honest x86 variant binds");
        assert_eq!(rep.meaning_closure_blake3(), Some(fx.x86_pin));
        verify_binary_delta_export_with_code_binding(
            &fx.checkpoint,
            &proof.nld1,
            &a64,
            KernelEvalMode::Standard,
            &fx.a64_binding(),
            &A64_ZERO_RET,
        )
        .expect("honest a64 code binds");
    }
    let err = verify_binary_delta_export_with_code_binding(
        &fx.checkpoint,
        &fx.sabotaged_nld1,
        &x86,
        KernelEvalMode::Standard,
        &fx.x86_binding(),
        &SABOTAGED_X86_CODE,
    )
    .unwrap_err();
    assert_eq!(err.code, E_DELTA_MEANING_CLOSURE_MISMATCH);
}
