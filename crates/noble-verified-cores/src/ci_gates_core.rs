//! Verus-verified `#![no_std]` CI Gate Policy, Ratchet, Route-Binding,
//! Lean Duplicate-Decl, TCB Footprint, and Verus AST Hygiene Core (`noble-ci-gates`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for `noble-ci-gates` policy enforcement.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CiGatesCoreError {
    BaselineManifestMismatch,
    LapOrParserAuditFailed,
    LeanDupOrRouteUnbound,
    DossierOrClaimsUnverified,
    TcbFootprintOrLedgerFailed,
    VerusAstCheatOrBypass,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_baseline_ok(expected_count: u32, actual_count: u32, digest_match: bool) -> bool {
    expected_count == actual_count && digest_match
}

pub open spec fn spec_lap_and_parser_clean(
    forbidden_raw_count: u32,
    catchall_count: u32,
    allow_count: u32,
) -> bool {
    forbidden_raw_count == 0u32 && catchall_count == 0u32 && allow_count == 0u32
}

pub open spec fn spec_routes_and_dups_clean(
    dup_decl_count: u32,
    unbound_routes: u32,
    uncovered_routes: u32,
) -> bool {
    dup_decl_count == 0u32 && unbound_routes == 0u32 && uncovered_routes == 0u32
}

pub open spec fn spec_tcb_ledger_ok(
    actual_loc: u64,
    ceiling_loc: u64,
    rules_failed: u32,
    lock_ok: bool,
) -> bool {
    actual_loc <= ceiling_loc && rules_failed == 0u32 && lock_ok
}

pub open spec fn spec_verus_ast_clean(
    cheat_tokens: u32,
    cfg_bypasses: u32,
    truncated_pins: u32,
) -> bool {
    cheat_tokens == 0u32 && cfg_bypasses == 0u32 && truncated_pins == 0u32
}

} // verus!

/// Enforce baseline manifest entry count and canonical digest parity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_baseline_ok(expected_count, actual_count, digest_match),
            res == Ok::<(), CiGatesCoreError>(()) <==> spec_baseline_ok(expected_count, actual_count, digest_match),
            res == Err::<(), CiGatesCoreError>(CiGatesCoreError::BaselineManifestMismatch) <==> !spec_baseline_ok(expected_count, actual_count, digest_match),
    )
)]
pub fn check_baseline_manifest_parity(
    expected_count: u32,
    actual_count: u32,
    digest_match: bool,
) -> Result<(), CiGatesCoreError> {
    if expected_count == actual_count && digest_match {
        Ok(())
    } else {
        Err(CiGatesCoreError::BaselineManifestMismatch)
    }
}

/// Enforce zero `Raw(...)` LAP constructors, zero wildcard catch-alls, and zero `#[allow(...)]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_lap_and_parser_clean(forbidden_raw_count, catchall_count, allow_count),
            res == Ok::<(), CiGatesCoreError>(()) <==> spec_lap_and_parser_clean(forbidden_raw_count, catchall_count, allow_count),
            res == Err::<(), CiGatesCoreError>(CiGatesCoreError::LapOrParserAuditFailed)
                <==> !spec_lap_and_parser_clean(forbidden_raw_count, catchall_count, allow_count),
    )
)]
pub fn check_parser_refinement_and_lap_audit(
    forbidden_raw_count: u32,
    catchall_count: u32,
    allow_count: u32,
) -> Result<(), CiGatesCoreError> {
    if forbidden_raw_count == 0 && catchall_count == 0 && allow_count == 0 {
        Ok(())
    } else {
        Err(CiGatesCoreError::LapOrParserAuditFailed)
    }
}

/// Enforce zero duplicate Lean declarations and 100% route binding/coverage.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_routes_and_dups_clean(dup_decl_count, unbound_routes, uncovered_routes),
            res == Ok::<(), CiGatesCoreError>(()) <==> spec_routes_and_dups_clean(dup_decl_count, unbound_routes, uncovered_routes),
            res == Err::<(), CiGatesCoreError>(CiGatesCoreError::LeanDupOrRouteUnbound)
                <==> !spec_routes_and_dups_clean(dup_decl_count, unbound_routes, uncovered_routes),
    )
)]
pub fn check_lean_dup_and_route_binding(
    dup_decl_count: u32,
    unbound_routes: u32,
    uncovered_routes: u32,
) -> Result<(), CiGatesCoreError> {
    if dup_decl_count == 0 && unbound_routes == 0 && uncovered_routes == 0 {
        Ok(())
    } else {
        Err(CiGatesCoreError::LeanDupOrRouteUnbound)
    }
}

/// Enforce live dossier gate, release claim binding, and triple-kernel readiness.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (dossier_ok && claims_bound && triple_kernel_ok),
            res == Ok::<(), CiGatesCoreError>(()) <==> (dossier_ok && claims_bound && triple_kernel_ok),
            res == Err::<(), CiGatesCoreError>(CiGatesCoreError::DossierOrClaimsUnverified) <==> !(dossier_ok && claims_bound && triple_kernel_ok),
    )
)]
pub fn check_dossier_and_release_claims_gate(
    dossier_ok: bool,
    claims_bound: bool,
    triple_kernel_ok: bool,
) -> Result<(), CiGatesCoreError> {
    if dossier_ok && claims_bound && triple_kernel_ok {
        Ok(())
    } else {
        Err(CiGatesCoreError::DossierOrClaimsUnverified)
    }
}

/// Enforce monotonic TCB LOC ceiling, zero failed rule-ledger checks, and valid `tcb.lock`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_tcb_ledger_ok(actual_loc, ceiling_loc, rules_failed, lock_ok),
            res == Ok::<(), CiGatesCoreError>(()) <==> spec_tcb_ledger_ok(actual_loc, ceiling_loc, rules_failed, lock_ok),
            res == Err::<(), CiGatesCoreError>(CiGatesCoreError::TcbFootprintOrLedgerFailed)
                <==> !spec_tcb_ledger_ok(actual_loc, ceiling_loc, rules_failed, lock_ok),
    )
)]
pub fn check_tcb_footprint_and_ledger_ratchet(
    actual_loc: u64,
    ceiling_loc: u64,
    rules_failed: u32,
    lock_ok: bool,
) -> Result<(), CiGatesCoreError> {
    if actual_loc <= ceiling_loc && rules_failed == 0 && lock_ok {
        Ok(())
    } else {
        Err(CiGatesCoreError::TcbFootprintOrLedgerFailed)
    }
}

/// Enforce zero Verus cheat tokens, zero `cfg(not(verus_keep_ghost))` bypasses, and zero truncated pins.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_verus_ast_clean(cheat_tokens, cfg_bypasses, truncated_pins),
            res == Ok::<(), CiGatesCoreError>(()) <==> spec_verus_ast_clean(cheat_tokens, cfg_bypasses, truncated_pins),
            res == Err::<(), CiGatesCoreError>(CiGatesCoreError::VerusAstCheatOrBypass) <==> !spec_verus_ast_clean(cheat_tokens, cfg_bypasses, truncated_pins),
    )
)]
pub fn check_verus_ast_and_safety_diagnose(
    cheat_tokens: u32,
    cfg_bypasses: u32,
    truncated_pins: u32,
) -> Result<(), CiGatesCoreError> {
    if cheat_tokens == 0 && cfg_bypasses == 0 && truncated_pins == 0 {
        Ok(())
    } else {
        Err(CiGatesCoreError::VerusAstCheatOrBypass)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_ci_gates_core_all_policies() {
    let r1 = check_baseline_manifest_parity(10u32, 10u32, true);
    assert(r1 == Ok::<(), CiGatesCoreError>(()));
    let r2 = check_baseline_manifest_parity(10u32, 9u32, true);
    assert(r2 == Err::<(), CiGatesCoreError>(CiGatesCoreError::BaselineManifestMismatch));
    let r3 = check_baseline_manifest_parity(10u32, 10u32, false);
    assert(r3 == Err::<(), CiGatesCoreError>(CiGatesCoreError::BaselineManifestMismatch));

    let r4 = check_parser_refinement_and_lap_audit(0u32, 0u32, 0u32);
    assert(r4 == Ok::<(), CiGatesCoreError>(()));
    let r5 = check_parser_refinement_and_lap_audit(1u32, 0u32, 0u32);
    assert(r5 == Err::<(), CiGatesCoreError>(CiGatesCoreError::LapOrParserAuditFailed));
    let r6 = check_parser_refinement_and_lap_audit(0u32, 1u32, 0u32);
    assert(r6 == Err::<(), CiGatesCoreError>(CiGatesCoreError::LapOrParserAuditFailed));

    let r7 = check_lean_dup_and_route_binding(0u32, 0u32, 0u32);
    assert(r7 == Ok::<(), CiGatesCoreError>(()));
    let r8 = check_lean_dup_and_route_binding(1u32, 0u32, 0u32);
    assert(r8 == Err::<(), CiGatesCoreError>(CiGatesCoreError::LeanDupOrRouteUnbound));
    let r9 = check_lean_dup_and_route_binding(0u32, 1u32, 0u32);
    assert(r9 == Err::<(), CiGatesCoreError>(CiGatesCoreError::LeanDupOrRouteUnbound));

    let r10 = check_dossier_and_release_claims_gate(true, true, true);
    assert(r10 == Ok::<(), CiGatesCoreError>(()));
    let r11 = check_dossier_and_release_claims_gate(true, false, true);
    assert(r11 == Err::<(), CiGatesCoreError>(CiGatesCoreError::DossierOrClaimsUnverified));

    let r12 = check_tcb_footprint_and_ledger_ratchet(16394u64, 16396u64, 0u32, true);
    assert(r12 == Ok::<(), CiGatesCoreError>(()));
    let r13 = check_tcb_footprint_and_ledger_ratchet(16397u64, 16396u64, 0u32, true);
    assert(r13 == Err::<(), CiGatesCoreError>(CiGatesCoreError::TcbFootprintOrLedgerFailed));
    let r14 = check_tcb_footprint_and_ledger_ratchet(16394u64, 16396u64, 1u32, true);
    assert(r14 == Err::<(), CiGatesCoreError>(CiGatesCoreError::TcbFootprintOrLedgerFailed));

    let r15 = check_verus_ast_and_safety_diagnose(0u32, 0u32, 0u32);
    assert(r15 == Ok::<(), CiGatesCoreError>(()));
    let r16 = check_verus_ast_and_safety_diagnose(1u32, 0u32, 0u32);
    assert(r16 == Err::<(), CiGatesCoreError>(CiGatesCoreError::VerusAstCheatOrBypass));
    let r17 = check_verus_ast_and_safety_diagnose(0u32, 1u32, 0u32);
    assert(r17 == Err::<(), CiGatesCoreError>(CiGatesCoreError::VerusAstCheatOrBypass));
}

} // verus!
