//! Verus-verified `#![no_std]` Spec-Dossier Standards Binding, Anti-Bypass,
//! and Code-Bind Honesty Core (`noble-spec-dossier`, `noble-code-bind-fixture`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for Dual-Spec Dossier & standards binding gates.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DossierCoreError {
    MissingAstBlake3OrDefMismatch,
    SymlinkForbidden,
    DossierNotFrozen,
    MutantSurvived,
    DigestOrPinMismatch,
    ForbiddenLeanBypassToken,
    CodeBindSabotaged,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_standard_binding_ok(
    has_ast_blake3: bool,
    defs_match: bool,
    theorem_pinned: bool,
) -> bool {
    has_ast_blake3 && defs_match && theorem_pinned
}

pub open spec fn spec_dossier_admissible(
    is_frozen: bool,
    is_symlink: bool,
    mutants_total: u32,
    mutants_killed: u32,
    digest_ok: bool,
    theorem_ok: bool,
) -> bool {
    is_frozen
        && !is_symlink
        && mutants_total > 0u32
        && mutants_killed == mutants_total
        && digest_ok
        && theorem_ok
}

pub open spec fn spec_lean_source_clean(
    has_sorry: bool,
    has_axiom: bool,
    has_of_reduce: bool,
    has_native_decide: bool,
) -> bool {
    !has_sorry && !has_axiom && !has_of_reduce && !has_native_decide
}

} // verus!

/// Enforce stapled standard-spec binding: requires AST BLAKE3, definition parity, and theorem pin.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_standard_binding_ok(has_ast_blake3, defs_match, theorem_pinned),
            res == Ok::<(), DossierCoreError>(()) <==> spec_standard_binding_ok(has_ast_blake3, defs_match, theorem_pinned),
            res == Err::<(), DossierCoreError>(DossierCoreError::MissingAstBlake3OrDefMismatch)
                <==> !spec_standard_binding_ok(has_ast_blake3, defs_match, theorem_pinned),
    )
)]
pub fn check_standard_spec_binding(
    has_ast_blake3: bool,
    defs_match: bool,
    theorem_pinned: bool,
) -> Result<(), DossierCoreError> {
    if has_ast_blake3 && defs_match && theorem_pinned {
        Ok(())
    } else {
        Err(DossierCoreError::MissingAstBlake3OrDefMismatch)
    }
}

/// Fail-closed dossier admission gate: refuses symlinks, unfrozen drafts,
/// any surviving mutant (`< 100%` kill rate), or digest/theorem pin mismatch.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_dossier_admissible(
                is_frozen, is_symlink, mutants_total, mutants_killed, digest_ok, theorem_ok
            ),
            res.is_ok() ==> res == Ok::<(), DossierCoreError>(()),
            match res {
                Ok(()) => is_frozen && !is_symlink && mutants_total > 0u32 && mutants_killed == mutants_total && digest_ok && theorem_ok,
                Err(DossierCoreError::SymlinkForbidden) => is_symlink,
                Err(DossierCoreError::DossierNotFrozen) => !is_symlink && !is_frozen,
                Err(DossierCoreError::MutantSurvived) => !is_symlink && is_frozen && (mutants_total == 0u32 || mutants_killed != mutants_total),
                Err(DossierCoreError::DigestOrPinMismatch) => !is_symlink && is_frozen && mutants_total > 0u32
                    && mutants_killed == mutants_total && (!digest_ok || !theorem_ok),
                Err(_) => false,
            },
    )
)]
pub fn check_dossier_admission_gate(
    is_frozen: bool,
    is_symlink: bool,
    mutants_total: u32,
    mutants_killed: u32,
    digest_ok: bool,
    theorem_ok: bool,
) -> Result<(), DossierCoreError> {
    if is_symlink {
        return Err(DossierCoreError::SymlinkForbidden);
    }
    if !is_frozen {
        return Err(DossierCoreError::DossierNotFrozen);
    }
    if mutants_total == 0 || mutants_killed != mutants_total {
        return Err(DossierCoreError::MutantSurvived);
    }
    if !digest_ok || !theorem_ok {
        return Err(DossierCoreError::DigestOrPinMismatch);
    }
    Ok(())
}

/// Enforce full-file Lean anti-bypass scan cleanliness (`0` sorry/axiom/ofReduce/native_decide).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_lean_source_clean(has_sorry, has_axiom, has_of_reduce, has_native_decide),
            res == Ok::<(), DossierCoreError>(()) <==> spec_lean_source_clean(has_sorry, has_axiom, has_of_reduce, has_native_decide),
            res == Err::<(), DossierCoreError>(DossierCoreError::ForbiddenLeanBypassToken)
                <==> !spec_lean_source_clean(has_sorry, has_axiom, has_of_reduce, has_native_decide),
    )
)]
pub fn check_lean_source_clean(
    has_sorry: bool,
    has_axiom: bool,
    has_of_reduce: bool,
    has_native_decide: bool,
) -> Result<(), DossierCoreError> {
    if !has_sorry && !has_axiom && !has_of_reduce && !has_native_decide {
        Ok(())
    } else {
        Err(DossierCoreError::ForbiddenLeanBypassToken)
    }
}

/// Enforce code-binding fixture honesty: honest forms bind, sabotaged semantics fail closed.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (!is_sabotaged && code_hash_bound),
            res == Ok::<(), DossierCoreError>(()) <==> (!is_sabotaged && code_hash_bound),
            res == Err::<(), DossierCoreError>(DossierCoreError::CodeBindSabotaged) <==> !(!is_sabotaged && code_hash_bound),
    )
)]
pub fn check_code_bind_form_honest(
    is_sabotaged: bool,
    code_hash_bound: bool,
) -> Result<(), DossierCoreError> {
    if !is_sabotaged && code_hash_bound {
        Ok(())
    } else {
        Err(DossierCoreError::CodeBindSabotaged)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_dossier_and_code_bind_invariants() {
    let r1 = check_standard_spec_binding(true, true, true);
    assert(r1 == Ok::<(), DossierCoreError>(()));
    let r2 = check_standard_spec_binding(false, true, true);
    assert(r2 == Err::<(), DossierCoreError>(DossierCoreError::MissingAstBlake3OrDefMismatch));
    let r3 = check_standard_spec_binding(true, false, true);
    assert(r3 == Err::<(), DossierCoreError>(DossierCoreError::MissingAstBlake3OrDefMismatch));

    let r4 = check_dossier_admission_gate(true, false, 12u32, 12u32, true, true);
    assert(r4 == Ok::<(), DossierCoreError>(()));
    let r5 = check_dossier_admission_gate(true, true, 12u32, 12u32, true, true);
    assert(r5 == Err::<(), DossierCoreError>(DossierCoreError::SymlinkForbidden));
    let r6 = check_dossier_admission_gate(false, false, 12u32, 12u32, true, true);
    assert(r6 == Err::<(), DossierCoreError>(DossierCoreError::DossierNotFrozen));
    let r7 = check_dossier_admission_gate(true, false, 12u32, 11u32, true, true);
    assert(r7 == Err::<(), DossierCoreError>(DossierCoreError::MutantSurvived));
    let r8 = check_dossier_admission_gate(true, false, 0u32, 0u32, true, true);
    assert(r8 == Err::<(), DossierCoreError>(DossierCoreError::MutantSurvived));
    let r9 = check_dossier_admission_gate(true, false, 12u32, 12u32, false, true);
    assert(r9 == Err::<(), DossierCoreError>(DossierCoreError::DigestOrPinMismatch));

    let r10 = check_lean_source_clean(false, false, false, false);
    assert(r10 == Ok::<(), DossierCoreError>(()));
    let r11 = check_lean_source_clean(false, true, false, false);
    assert(r11 == Err::<(), DossierCoreError>(DossierCoreError::ForbiddenLeanBypassToken));
    let r12 = check_lean_source_clean(false, false, true, false);
    assert(r12 == Err::<(), DossierCoreError>(DossierCoreError::ForbiddenLeanBypassToken));

    let r13 = check_code_bind_form_honest(false, true);
    assert(r13 == Ok::<(), DossierCoreError>(()));
    let r14 = check_code_bind_form_honest(true, true);
    assert(r14 == Err::<(), DossierCoreError>(DossierCoreError::CodeBindSabotaged));
    let r15 = check_code_bind_form_honest(false, false);
    assert(r15 == Err::<(), DossierCoreError>(DossierCoreError::CodeBindSabotaged));
}

} // verus!
