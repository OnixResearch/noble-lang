//! Verus-verified `#![no_std]` Tooling, RTL/Foundry RSI Loop,
//! and `xtask` Hygiene/Admission/Release/Wiring Gate Core (`noble-tools`, `noble-workflow-tools`, `xtask`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for `noble-tools`, `noble-workflow-tools`, and `xtask`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkflowXtaskCoreError {
    ToolsGateFailed,
    RtlOrRsiLoopRejected,
    XtaskHygieneOrAdmissionFailed,
    XtaskReleaseOrWiringFailed,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_tools_gate_ok(
    linkset_ok: bool,
    guard_ok: bool,
    valence_ok: bool,
    dogfood_ok: bool,
) -> bool {
    linkset_ok && guard_ok && valence_ok && dogfood_ok
}

pub open spec fn spec_rtl_rsi_ok(
    rtl_ok: bool,
    sandbox_ok: bool,
    pareto_improved: bool,
    proofs_ok: bool,
) -> bool {
    rtl_ok && sandbox_ok && pareto_improved && proofs_ok
}

pub open spec fn spec_xtask_hygiene_ok(
    hygiene_passed: u32,
    hygiene_total: u32,
    admission_violations: u32,
    verus_errors: u32,
) -> bool {
    hygiene_total > 0u32
        && hygiene_passed == hygiene_total
        && admission_violations == 0u32
        && verus_errors == 0u32
}

pub open spec fn spec_xtask_release_ok(
    readme_synced: bool,
    vault_clean: bool,
    tools_wired: bool,
    bundle_ok: bool,
) -> bool {
    readme_synced && vault_clean && tools_wired && bundle_ok
}

} // verus!

/// Enforce `noble-tools` linkset, two-level guard, Valence bridge, and self-dogfood readiness.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_tools_gate_ok(linkset_ok, guard_ok, valence_ok, dogfood_ok),
            res == Ok::<(), WorkflowXtaskCoreError>(()) <==> spec_tools_gate_ok(linkset_ok, guard_ok, valence_ok, dogfood_ok),
            res == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::ToolsGateFailed)
                <==> !spec_tools_gate_ok(linkset_ok, guard_ok, valence_ok, dogfood_ok),
    )
)]
pub fn check_tools_linkset_and_dogfood_gate(
    linkset_ok: bool,
    guard_ok: bool,
    valence_ok: bool,
    dogfood_ok: bool,
) -> Result<(), WorkflowXtaskCoreError> {
    if linkset_ok && guard_ok && valence_ok && dogfood_ok {
        Ok(())
    } else {
        Err(WorkflowXtaskCoreError::ToolsGateFailed)
    }
}

/// Enforce `noble-workflow-tools` RTL LAP, sandbox isolation, Pareto improvement, and proof closure.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_rtl_rsi_ok(rtl_ok, sandbox_ok, pareto_improved, proofs_ok),
            res == Ok::<(), WorkflowXtaskCoreError>(()) <==> spec_rtl_rsi_ok(rtl_ok, sandbox_ok, pareto_improved, proofs_ok),
            res == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::RtlOrRsiLoopRejected)
                <==> !spec_rtl_rsi_ok(rtl_ok, sandbox_ok, pareto_improved, proofs_ok),
    )
)]
pub fn check_rtl_foundry_and_rsi_loop_gate(
    rtl_ok: bool,
    sandbox_ok: bool,
    pareto_improved: bool,
    proofs_ok: bool,
) -> Result<(), WorkflowXtaskCoreError> {
    if rtl_ok && sandbox_ok && pareto_improved && proofs_ok {
        Ok(())
    } else {
        Err(WorkflowXtaskCoreError::RtlOrRsiLoopRejected)
    }
}

/// Enforce `xtask` all-gates hygiene pass, zero admission violations, and zero Verus errors.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_xtask_hygiene_ok(hygiene_passed, hygiene_total, admission_violations, verus_errors),
            res == Ok::<(), WorkflowXtaskCoreError>(()) <==> spec_xtask_hygiene_ok(hygiene_passed, hygiene_total, admission_violations, verus_errors),
            res == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::XtaskHygieneOrAdmissionFailed)
                <==> !spec_xtask_hygiene_ok(hygiene_passed, hygiene_total, admission_violations, verus_errors),
    )
)]
pub fn check_xtask_hygiene_and_admission_gate(
    hygiene_passed: u32,
    hygiene_total: u32,
    admission_violations: u32,
    verus_errors: u32,
) -> Result<(), WorkflowXtaskCoreError> {
    if hygiene_total > 0 && hygiene_passed == hygiene_total && admission_violations == 0 && verus_errors == 0 {
        Ok(())
    } else {
        Err(WorkflowXtaskCoreError::XtaskHygieneOrAdmissionFailed)
    }
}

/// Enforce `xtask` README sync, Mneme vault hygiene, tools wiring, and release bundle integrity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_xtask_release_ok(readme_synced, vault_clean, tools_wired, bundle_ok),
            res == Ok::<(), WorkflowXtaskCoreError>(()) <==> spec_xtask_release_ok(readme_synced, vault_clean, tools_wired, bundle_ok),
            res == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::XtaskReleaseOrWiringFailed)
                <==> !spec_xtask_release_ok(readme_synced, vault_clean, tools_wired, bundle_ok),
    )
)]
pub fn check_xtask_release_vault_and_wiring_gate(
    readme_synced: bool,
    vault_clean: bool,
    tools_wired: bool,
    bundle_ok: bool,
) -> Result<(), WorkflowXtaskCoreError> {
    if readme_synced && vault_clean && tools_wired && bundle_ok {
        Ok(())
    } else {
        Err(WorkflowXtaskCoreError::XtaskReleaseOrWiringFailed)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_workflow_and_xtask_core_invariants() {
    let r1 = check_tools_linkset_and_dogfood_gate(true, true, true, true);
    assert(r1 == Ok::<(), WorkflowXtaskCoreError>(()));
    let r2 = check_tools_linkset_and_dogfood_gate(true, false, true, true);
    assert(r2 == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::ToolsGateFailed));

    let r3 = check_rtl_foundry_and_rsi_loop_gate(true, true, true, true);
    assert(r3 == Ok::<(), WorkflowXtaskCoreError>(()));
    let r4 = check_rtl_foundry_and_rsi_loop_gate(true, true, true, false);
    assert(r4 == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::RtlOrRsiLoopRejected));

    let r5 = check_xtask_hygiene_and_admission_gate(18u32, 18u32, 0u32, 0u32);
    assert(r5 == Ok::<(), WorkflowXtaskCoreError>(()));
    let r6 = check_xtask_hygiene_and_admission_gate(17u32, 18u32, 0u32, 0u32);
    assert(r6 == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::XtaskHygieneOrAdmissionFailed));
    let r7 = check_xtask_hygiene_and_admission_gate(18u32, 18u32, 1u32, 0u32);
    assert(r7 == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::XtaskHygieneOrAdmissionFailed));
    let r8 = check_xtask_hygiene_and_admission_gate(18u32, 18u32, 0u32, 1u32);
    assert(r8 == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::XtaskHygieneOrAdmissionFailed));

    let r9 = check_xtask_release_vault_and_wiring_gate(true, true, true, true);
    assert(r9 == Ok::<(), WorkflowXtaskCoreError>(()));
    let r10 = check_xtask_release_vault_and_wiring_gate(false, true, true, true);
    assert(r10 == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::XtaskReleaseOrWiringFailed));
    let r11 = check_xtask_release_vault_and_wiring_gate(true, true, false, true);
    assert(r11 == Err::<(), WorkflowXtaskCoreError>(WorkflowXtaskCoreError::XtaskReleaseOrWiringFailed));
}

} // verus!
