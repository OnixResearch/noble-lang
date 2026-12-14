//! Verus-verified `#![no_std]` TCB Policy Admission, Nested Leakage Monotonicity,
//! Witness Leakage Coherence, and Checked Resource-Bound Arithmetic Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Required-property bit: return-value refinement.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROP_RETURN_VALUE: u32 = 1u32 << 0;
/// Required-property bit: memory/register access safety.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROP_ACCESS_SAFETY: u32 = 1u32 << 1;
/// Required-property bit: ABI callee-saved restoration.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROP_ABI_RESTORATION: u32 = 1u32 << 2;
/// Required-property bit: termination.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROP_TERMINATION: u32 = 1u32 << 3;
/// Required-property bit: resource accounting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROP_RESOURCE_ACCOUNTING: u32 = 1u32 << 4;
/// Required-property bit: behavioral specification agreement.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROP_SPEC_AGREEMENT: u32 = 1u32 << 5;
/// Required-property bit: caller-visible final-memory obligations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROP_FINAL_MEMORY: u32 = 1u32 << 6;
/// Required-property bit: constant-time / leakage policy evidence.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROP_LEAKAGE: u32 = 1u32 << 7;

/// Bitmask of properties required for [`CoreReleaseProfile::CompilationVerified`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const REQUIRED_PROPS_COMPILATION: u32 = PROP_RETURN_VALUE
    | PROP_ACCESS_SAFETY
    | PROP_ABI_RESTORATION
    | PROP_TERMINATION
    | PROP_RESOURCE_ACCOUNTING;

/// Bitmask of properties required for [`CoreReleaseProfile::SpecVerified`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const REQUIRED_PROPS_SPEC: u32 = REQUIRED_PROPS_COMPILATION | PROP_SPEC_AGREEMENT;

/// Bitmask of properties required for [`CoreReleaseProfile::CallableCallee`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const REQUIRED_PROPS_CALLABLE: u32 = REQUIRED_PROPS_SPEC | PROP_FINAL_MEMORY;

/// Bitmask of properties required for [`CoreReleaseProfile::SecretHandlingExecution`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const REQUIRED_PROPS_SECRET: u32 = REQUIRED_PROPS_CALLABLE | PROP_LEAKAGE;

/// Closed enum of release admission profiles verified by [`admit_policy_decision`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreReleaseProfile {
    CompilationVerified,
    SpecVerified,
    CallableCallee,
    SecretHandlingExecution,
}

/// Closed enum classifying an artifact's formal execution model.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreExecutionModelKind {
    ModelOnly,
    DirectAdmitted,
    BridgedToAdmitted,
}

/// Closed enum representing proof scope for policy admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreProofScope {
    UnboundedSymbolic,
    BoundedDomain { max_input_measure: u64 },
}

/// Complete POD decision input for [`admit_policy_decision`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmissionPolicyInput {
    pub profile: CoreReleaseProfile,
    pub checker_digest_nonzero: bool,
    pub checker_digest_matches: bool,
    pub consumer_owned_statement: bool,
    pub proof_scope: CoreProofScope,
    pub allow_bounded_domain: bool,
    pub allowed_bounded_domain: u64,
    pub model_kind: CoreExecutionModelKind,
    pub target_model_admitted: bool,
    pub bridge_registered: bool,
    pub bridge_transferred_mask: u32,
    pub has_proven_bound: bool,
    pub bound_sample_value: u64,
    pub bound_model_matches: bool,
    pub stack_bound_model_matches: bool,
    pub has_return_value: bool,
    pub has_access_safety: bool,
    pub has_abi_restoration: bool,
    pub has_termination: bool,
    pub has_spec_agreement: bool,
    pub spec_id_matches: bool,
    pub has_complete_final_memory: bool,
    pub has_leakage_policy: bool,
    pub required_leakage_observer: u8,
    pub evidence_leakage_observer: u8,
    pub required_leakage_rank: u8,
    pub evidence_leakage_rank: u8,
}

/// Fail-closed error codes returned by [`admit_policy_decision`],
/// [`check_nested_leakage_monotonicity`], [`check_witness_leakage_coherence`],
/// and checked bound arithmetic.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmissionCoreError {
    CheckerDigestRequired,
    StatementNotConsumerOwned,
    CheckerDigestMismatch,
    BoundedDomainRejected,
    ModelNotAdmitted,
    UntrustedBridge,
    BridgePropertyNotTransferred,
    BoundRequired,
    BoundPlaceholderForbidden,
    BoundModelMismatch,
    StackBoundModelMismatch,
    MissingReturnValue,
    MissingAccessSafety,
    MissingAbiRestoration,
    MissingTermination,
    MissingSpecAgreement,
    SpecIdMismatch,
    IncompleteFinalMemory,
    MissingLeakagePolicy,
    LeakageObserverMismatch,
    LeakagePolicyWeakened,
    LeakageDeclassificationEscalation,
    BoundOverflow,
    PlaceholderSentinel,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Required property bitmask for a given [`CoreReleaseProfile`].
pub open spec fn spec_required_props_for_profile(profile: CoreReleaseProfile) -> u32 {
    match profile {
        CoreReleaseProfile::CompilationVerified => REQUIRED_PROPS_COMPILATION,
        CoreReleaseProfile::SpecVerified => REQUIRED_PROPS_SPEC,
        CoreReleaseProfile::CallableCallee => REQUIRED_PROPS_CALLABLE,
        CoreReleaseProfile::SecretHandlingExecution => REQUIRED_PROPS_SECRET,
    }
}

/// Exact proof-scope admission predicate.
///
/// On default release policies (`allow_bounded_domain == false`), every
/// `BoundedDomain` scope is unconditionally rejected.
pub open spec fn spec_proof_scope_admitted(input: AdmissionPolicyInput) -> bool {
    match input.proof_scope {
        CoreProofScope::UnboundedSymbolic => true,
        CoreProofScope::BoundedDomain { max_input_measure } => {
            input.allow_bounded_domain
                && input.allowed_bounded_domain > 0u64
                && input.allowed_bounded_domain < u64::MAX
                && max_input_measure == input.allowed_bounded_domain
        },
    }
}

/// Exact execution-model admission predicate (including registered semantic bridge
/// transferring every property required by `input.profile`).
pub open spec fn spec_execution_model_admitted(input: AdmissionPolicyInput) -> bool {
    match input.model_kind {
        CoreExecutionModelKind::ModelOnly => false,
        CoreExecutionModelKind::DirectAdmitted => input.target_model_admitted,
        CoreExecutionModelKind::BridgedToAdmitted => {
            let req = spec_required_props_for_profile(input.profile);
            input.target_model_admitted
                && input.bridge_registered
                && (input.bridge_transferred_mask & req) == req
        },
    }
}

/// Exact `ProvenBound` validity predicate (present, non-placeholder `< u64::MAX`,
/// execution model coherent, and stack-bound model coherent).
pub open spec fn spec_proven_bound_valid(input: AdmissionPolicyInput) -> bool {
    input.has_proven_bound
        && input.bound_sample_value < u64::MAX
        && input.bound_model_matches
        && input.stack_bound_model_matches
}

/// Exact profile-required property predicate across all four release profiles.
pub open spec fn spec_profile_properties_satisfied(input: AdmissionPolicyInput) -> bool {
    let base_ok = input.has_return_value
        && input.has_access_safety
        && input.has_abi_restoration
        && input.has_termination;
    let spec_ok = input.has_spec_agreement && input.spec_id_matches;
    let callable_ok = input.has_complete_final_memory;
    let secret_ok = input.has_leakage_policy
        && input.evidence_leakage_observer == input.required_leakage_observer
        && input.evidence_leakage_rank >= input.required_leakage_rank;
    match input.profile {
        CoreReleaseProfile::CompilationVerified => base_ok,
        CoreReleaseProfile::SpecVerified => base_ok && spec_ok,
        CoreReleaseProfile::CallableCallee => base_ok && spec_ok && callable_ok,
        CoreReleaseProfile::SecretHandlingExecution => base_ok && spec_ok && callable_ok && secret_ok,
    }
}

/// Complete authorization predicate for [`admit_policy_decision`].
pub open spec fn spec_admit_policy_ok(input: AdmissionPolicyInput) -> bool {
    input.checker_digest_nonzero
        && input.consumer_owned_statement
        && input.checker_digest_matches
        && spec_proof_scope_admitted(input)
        && spec_execution_model_admitted(input)
        && spec_proven_bound_valid(input)
        && spec_profile_properties_satisfied(input)
}

/// Exact nested leakage monotonicity predicate:
/// observer matches, policy rank never weakens, and declassification never escalates.
pub open spec fn spec_nested_leakage_monotone(
    enclosing_observer: u8,
    enclosing_rank: u8,
    enclosing_allow_declass: bool,
    nested_observer: u8,
    nested_rank: u8,
    nested_allow_declass: bool,
) -> bool {
    nested_observer == enclosing_observer
        && nested_rank >= enclosing_rank
        && (!nested_allow_declass || enclosing_allow_declass)
}

/// Exact witness-and-contract leakage coherence predicate for a nested callee context.
pub open spec fn spec_witness_leakage_coherent(
    nested_observer: u8,
    nested_rank: u8,
    nested_allow_declass: bool,
    has_witness_evidence: bool,
    witness_rank: u8,
    has_callee_contract: bool,
    contract_observer: u8,
    contract_rank: u8,
    contract_allow_declass: bool,
) -> bool {
    (!has_witness_evidence || nested_rank >= witness_rank)
        && (!has_callee_contract
            || spec_nested_leakage_monotone(
                contract_observer,
                contract_rank,
                contract_allow_declass,
                nested_observer,
                nested_rank,
                nested_allow_declass,
            ))
}

/// Exact non-overflowing, non-placeholder predicate for `a + b`.
pub open spec fn spec_bound_add_ok(a: u64, b: u64) -> bool {
    a < u64::MAX && b < u64::MAX && (a as int) + (b as int) < u64::MAX as int
}

/// Exact non-overflowing, non-placeholder predicate for `a * b`.
pub open spec fn spec_bound_mul_ok(a: u64, b: u64) -> bool {
    a < u64::MAX && b < u64::MAX && (a as int) * (b as int) < u64::MAX as int
}

/// Exact non-overflowing, non-placeholder predicate for `a * s + b`.
pub open spec fn spec_bound_affine_ok(a: u64, s: u64, b: u64) -> bool {
    a < u64::MAX
        && s < u64::MAX
        && b < u64::MAX
        && (a as int) * (s as int) + (b as int) < u64::MAX as int
}

/// Proves the strict monotone hierarchy of required property bitmasks across
/// all four [`CoreReleaseProfile`] tiers:
/// `CompilationVerified ⊂ SpecVerified ⊂ CallableCallee ⊂ SecretHandlingExecution`.
pub proof fn lemma_required_props_monotone()
    ensures
        REQUIRED_PROPS_COMPILATION == 0x1fu32,
        REQUIRED_PROPS_SPEC == 0x3fu32,
        REQUIRED_PROPS_CALLABLE == 0x7fu32,
        REQUIRED_PROPS_SECRET == 0xffu32,
        (REQUIRED_PROPS_SPEC & REQUIRED_PROPS_COMPILATION) == REQUIRED_PROPS_COMPILATION,
        (REQUIRED_PROPS_CALLABLE & REQUIRED_PROPS_SPEC) == REQUIRED_PROPS_SPEC,
        (REQUIRED_PROPS_SECRET & REQUIRED_PROPS_CALLABLE) == REQUIRED_PROPS_CALLABLE,
{
    assert((1u32 << 0u32) == 1u32) by (bit_vector);
    assert((1u32 << 1u32) == 2u32) by (bit_vector);
    assert((1u32 << 2u32) == 4u32) by (bit_vector);
    assert((1u32 << 3u32) == 8u32) by (bit_vector);
    assert((1u32 << 4u32) == 16u32) by (bit_vector);
    assert((1u32 << 5u32) == 32u32) by (bit_vector);
    assert((1u32 << 6u32) == 64u32) by (bit_vector);
    assert((1u32 << 7u32) == 128u32) by (bit_vector);
    assert((1u32 | 2u32 | 4u32 | 8u32 | 16u32) == 0x1fu32) by (bit_vector);
    assert((0x1fu32 | 32u32) == 0x3fu32) by (bit_vector);
    assert((0x3fu32 | 64u32) == 0x7fu32) by (bit_vector);
    assert((0x7fu32 | 128u32) == 0xffu32) by (bit_vector);
    assert((0x3fu32 & 0x1fu32) == 0x1fu32) by (bit_vector);
    assert((0x7fu32 & 0x3fu32) == 0x3fu32) by (bit_vector);
    assert((0xffu32 & 0x7fu32) == 0x7fu32) by (bit_vector);
}

/// Proves that on release policies (`allow_bounded_domain == false`), any
/// `CoreProofScope::BoundedDomain` is unconditionally rejected by [`spec_admit_policy_ok`].
pub proof fn lemma_release_rejects_bounded_domain(
    input: AdmissionPolicyInput,
    max_input_measure: u64,
)
    requires
        !input.allow_bounded_domain,
        input.proof_scope == (CoreProofScope::BoundedDomain { max_input_measure }),
    ensures
        !spec_proof_scope_admitted(input),
        !spec_admit_policy_ok(input),
{
}

/// Proves that `check_nested_leakage_monotonicity` is transitive: if `b` is
/// monotone w.r.t. `a` and `c` is monotone w.r.t. `b`, then `c` is monotone w.r.t. `a`.
pub proof fn lemma_nested_leakage_monotone_transitive(
    obs_a: u8,
    rank_a: u8,
    declass_a: bool,
    obs_b: u8,
    rank_b: u8,
    declass_b: bool,
    obs_c: u8,
    rank_c: u8,
    declass_c: bool,
)
    requires
        spec_nested_leakage_monotone(obs_a, rank_a, declass_a, obs_b, rank_b, declass_b),
        spec_nested_leakage_monotone(obs_b, rank_b, declass_b, obs_c, rank_c, declass_c),
    ensures
        spec_nested_leakage_monotone(obs_a, rank_a, declass_a, obs_c, rank_c, declass_c),
{
}

} // verus!

/// Returns the required property bitmask for `profile`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_required_props_for_profile(profile),
    )
)]
pub fn required_props_for_profile(profile: CoreReleaseProfile) -> u32 {
    match profile {
        CoreReleaseProfile::CompilationVerified => REQUIRED_PROPS_COMPILATION,
        CoreReleaseProfile::SpecVerified => REQUIRED_PROPS_SPEC,
        CoreReleaseProfile::CallableCallee => REQUIRED_PROPS_CALLABLE,
        CoreReleaseProfile::SecretHandlingExecution => REQUIRED_PROPS_SECRET,
    }
}

/// Verus-verified `#![no_std]` policy authorization core.
///
/// Proves `Ok(())` IFF every requirement for `input.profile` holds:
/// - non-zero pinned checker digest matching evidence, consumer-owned statement authority,
/// - admitted proof scope (rejecting `BoundedDomain` on release policies unless explicitly opted in),
/// - admitted execution model (or registered bridge transferring every required profile property),
/// - valid non-placeholder `ProvenBound` (`< u64::MAX`) with coherent bound & stack-bound models,
/// - all required profile properties (`CompilationVerified` <= `SpecVerified` <= `CallableCallee`
///   <= `SecretHandlingExecution`), including matching leakage observer and monotone policy rank.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_admit_policy_ok(*input),
            match res {
                Ok(()) => spec_admit_policy_ok(*input),
                Err(_) => !spec_admit_policy_ok(*input),
            },
    )
)]
pub fn admit_policy_decision(input: &AdmissionPolicyInput) -> Result<(), AdmissionCoreError> {
    let AdmissionPolicyInput {
        profile,
        checker_digest_nonzero,
        checker_digest_matches,
        consumer_owned_statement,
        proof_scope,
        allow_bounded_domain,
        allowed_bounded_domain,
        model_kind,
        target_model_admitted,
        bridge_registered,
        bridge_transferred_mask,
        has_proven_bound,
        bound_sample_value,
        bound_model_matches,
        stack_bound_model_matches,
        has_return_value,
        has_access_safety,
        has_abi_restoration,
        has_termination,
        has_spec_agreement,
        spec_id_matches,
        has_complete_final_memory,
        has_leakage_policy,
        required_leakage_observer,
        evidence_leakage_observer,
        required_leakage_rank,
        evidence_leakage_rank,
    } = *input;

    if !checker_digest_nonzero {
        return Err(AdmissionCoreError::CheckerDigestRequired);
    }
    if !consumer_owned_statement {
        return Err(AdmissionCoreError::StatementNotConsumerOwned);
    }
    if !checker_digest_matches {
        return Err(AdmissionCoreError::CheckerDigestMismatch);
    }

    match proof_scope {
        CoreProofScope::UnboundedSymbolic => {}
        CoreProofScope::BoundedDomain { max_input_measure } => {
            if !allow_bounded_domain
                || allowed_bounded_domain == 0u64
                || allowed_bounded_domain == u64::MAX
                || max_input_measure != allowed_bounded_domain
            {
                return Err(AdmissionCoreError::BoundedDomainRejected);
            }
        }
    }

    let req_mask = required_props_for_profile(profile);
    match model_kind {
        CoreExecutionModelKind::ModelOnly => {
            return Err(AdmissionCoreError::ModelNotAdmitted);
        }
        CoreExecutionModelKind::DirectAdmitted => {
            if !target_model_admitted {
                return Err(AdmissionCoreError::ModelNotAdmitted);
            }
        }
        CoreExecutionModelKind::BridgedToAdmitted => {
            if !target_model_admitted {
                return Err(AdmissionCoreError::ModelNotAdmitted);
            }
            if !bridge_registered {
                return Err(AdmissionCoreError::UntrustedBridge);
            }
            if (bridge_transferred_mask & req_mask) != req_mask {
                return Err(AdmissionCoreError::BridgePropertyNotTransferred);
            }
        }
    }

    if !has_proven_bound {
        return Err(AdmissionCoreError::BoundRequired);
    }
    if bound_sample_value == u64::MAX {
        return Err(AdmissionCoreError::BoundPlaceholderForbidden);
    }
    if !bound_model_matches {
        return Err(AdmissionCoreError::BoundModelMismatch);
    }
    if !stack_bound_model_matches {
        return Err(AdmissionCoreError::StackBoundModelMismatch);
    }

    if !has_return_value {
        return Err(AdmissionCoreError::MissingReturnValue);
    }
    if !has_access_safety {
        return Err(AdmissionCoreError::MissingAccessSafety);
    }
    if !has_abi_restoration {
        return Err(AdmissionCoreError::MissingAbiRestoration);
    }
    if !has_termination {
        return Err(AdmissionCoreError::MissingTermination);
    }

    match profile {
        CoreReleaseProfile::CompilationVerified => return Ok(()),
        CoreReleaseProfile::SpecVerified
        | CoreReleaseProfile::CallableCallee
        | CoreReleaseProfile::SecretHandlingExecution => {}
    }

    if !has_spec_agreement {
        return Err(AdmissionCoreError::MissingSpecAgreement);
    }
    if !spec_id_matches {
        return Err(AdmissionCoreError::SpecIdMismatch);
    }

    match profile {
        CoreReleaseProfile::CompilationVerified | CoreReleaseProfile::SpecVerified => {
            return Ok(());
        }
        CoreReleaseProfile::CallableCallee | CoreReleaseProfile::SecretHandlingExecution => {}
    }

    if !has_complete_final_memory {
        return Err(AdmissionCoreError::IncompleteFinalMemory);
    }

    match profile {
        CoreReleaseProfile::SecretHandlingExecution => {
            if !has_leakage_policy {
                return Err(AdmissionCoreError::MissingLeakagePolicy);
            }
            if evidence_leakage_observer != required_leakage_observer {
                return Err(AdmissionCoreError::LeakageObserverMismatch);
            }
            if evidence_leakage_rank < required_leakage_rank {
                return Err(AdmissionCoreError::LeakagePolicyWeakened);
            }
            Ok(())
        }
        CoreReleaseProfile::CompilationVerified
        | CoreReleaseProfile::SpecVerified
        | CoreReleaseProfile::CallableCallee => Ok(()),
    }
}

/// Verus-verified nested call-site leakage monotonicity check.
///
/// Proves `Ok(())` IFF `nested_observer == enclosing_observer`,
/// `nested_rank >= enclosing_rank`, and `(!nested_allow_declass || enclosing_allow_declass)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nested_leakage_monotone(
                enclosing_observer,
                enclosing_rank,
                enclosing_allow_declass,
                nested_observer,
                nested_rank,
                nested_allow_declass,
            ),
            match res {
                Ok(()) => {
                    nested_observer == enclosing_observer
                        && nested_rank >= enclosing_rank
                        && (!nested_allow_declass || enclosing_allow_declass)
                },
                Err(AdmissionCoreError::LeakageObserverMismatch) => {
                    nested_observer != enclosing_observer
                },
                Err(AdmissionCoreError::LeakagePolicyWeakened) => {
                    nested_observer == enclosing_observer && nested_rank < enclosing_rank
                },
                Err(AdmissionCoreError::LeakageDeclassificationEscalation) => {
                    nested_observer == enclosing_observer
                        && nested_rank >= enclosing_rank
                        && nested_allow_declass
                        && !enclosing_allow_declass
                },
                Err(_) => false,
            },
    )
)]
pub fn check_nested_leakage_monotonicity(
    enclosing_observer: u8,
    enclosing_rank: u8,
    enclosing_allow_declass: bool,
    nested_observer: u8,
    nested_rank: u8,
    nested_allow_declass: bool,
) -> Result<(), AdmissionCoreError> {
    if nested_observer != enclosing_observer {
        return Err(AdmissionCoreError::LeakageObserverMismatch);
    }
    if nested_rank < enclosing_rank {
        return Err(AdmissionCoreError::LeakagePolicyWeakened);
    }
    if nested_allow_declass && !enclosing_allow_declass {
        return Err(AdmissionCoreError::LeakageDeclassificationEscalation);
    }
    Ok(())
}

/// Verus-verified coherence check binding a nested callee's leakage context to
/// both its mid-callee witness evidence and its declared callee leakage contract.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_witness_leakage_coherent(
                nested_observer,
                nested_rank,
                nested_allow_declass,
                has_witness_evidence,
                witness_rank,
                has_callee_contract,
                contract_observer,
                contract_rank,
                contract_allow_declass,
            ),
            match res {
                Ok(()) => spec_witness_leakage_coherent(
                    nested_observer,
                    nested_rank,
                    nested_allow_declass,
                    has_witness_evidence,
                    witness_rank,
                    has_callee_contract,
                    contract_observer,
                    contract_rank,
                    contract_allow_declass,
                ),
                Err(AdmissionCoreError::LeakageObserverMismatch)
                | Err(AdmissionCoreError::LeakagePolicyWeakened)
                | Err(AdmissionCoreError::LeakageDeclassificationEscalation) => {
                    !spec_witness_leakage_coherent(
                        nested_observer,
                        nested_rank,
                        nested_allow_declass,
                        has_witness_evidence,
                        witness_rank,
                        has_callee_contract,
                        contract_observer,
                        contract_rank,
                        contract_allow_declass,
                    )
                },
                Err(_) => false,
            },
    )
)]
pub fn check_witness_leakage_coherence(
    nested_observer: u8,
    nested_rank: u8,
    nested_allow_declass: bool,
    has_witness_evidence: bool,
    witness_rank: u8,
    has_callee_contract: bool,
    contract_observer: u8,
    contract_rank: u8,
    contract_allow_declass: bool,
) -> Result<(), AdmissionCoreError> {
    if has_witness_evidence && nested_rank < witness_rank {
        return Err(AdmissionCoreError::LeakagePolicyWeakened);
    }
    if has_callee_contract {
        return check_nested_leakage_monotonicity(
            contract_observer,
            contract_rank,
            contract_allow_declass,
            nested_observer,
            nested_rank,
            nested_allow_declass,
        );
    }
    Ok(())
}

/// Checked `u64` resource-bound addition rejecting `u64::MAX` placeholders and overflow.
///
/// Proves exact mathematical integer equality (`sum as int == a as int + b as int`)
/// and strict `< u64::MAX` sentinel exclusion.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_bound_add_ok(a, b),
            match res {
                Ok(sum) => {
                    a < u64::MAX
                        && b < u64::MAX
                        && sum < u64::MAX
                        && sum as int == (a as int) + (b as int)
                },
                Err(AdmissionCoreError::PlaceholderSentinel) => {
                    a == u64::MAX
                        || b == u64::MAX
                        || (a as int) + (b as int) == u64::MAX as int
                },
                Err(AdmissionCoreError::BoundOverflow) => {
                    a < u64::MAX
                        && b < u64::MAX
                        && (a as int) + (b as int) > u64::MAX as int
                },
                Err(_) => false,
            },
    )
)]
pub fn checked_bound_add_u64(a: u64, b: u64) -> Result<u64, AdmissionCoreError> {
    if a == u64::MAX || b == u64::MAX {
        return Err(AdmissionCoreError::PlaceholderSentinel);
    }
    let sum = match a.checked_add(b) {
        Some(v) => v,
        None => return Err(AdmissionCoreError::BoundOverflow),
    };
    if sum == u64::MAX {
        return Err(AdmissionCoreError::PlaceholderSentinel);
    }
    Ok(sum)
}

/// Checked `u64` resource-bound multiplication rejecting `u64::MAX` placeholders and overflow.
///
/// Proves exact mathematical integer equality (`prod as int == a as int * b as int`)
/// and strict `< u64::MAX` sentinel exclusion.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_bound_mul_ok(a, b),
            match res {
                Ok(prod) => {
                    a < u64::MAX
                        && b < u64::MAX
                        && prod < u64::MAX
                        && prod as int == (a as int) * (b as int)
                },
                Err(AdmissionCoreError::PlaceholderSentinel) => {
                    a == u64::MAX
                        || b == u64::MAX
                        || (a as int) * (b as int) == u64::MAX as int
                },
                Err(AdmissionCoreError::BoundOverflow) => {
                    a < u64::MAX
                        && b < u64::MAX
                        && (a as int) * (b as int) > u64::MAX as int
                },
                Err(_) => false,
            },
    )
)]
pub fn checked_bound_mul_u64(a: u64, b: u64) -> Result<u64, AdmissionCoreError> {
    if a == u64::MAX || b == u64::MAX {
        return Err(AdmissionCoreError::PlaceholderSentinel);
    }
    let prod = match a.checked_mul(b) {
        Some(v) => v,
        None => return Err(AdmissionCoreError::BoundOverflow),
    };
    if prod == u64::MAX {
        return Err(AdmissionCoreError::PlaceholderSentinel);
    }
    Ok(prod)
}

/// Checked `u64` affine bound evaluation `a * s + b` rejecting `u64::MAX` placeholders
/// and overflow.
///
/// Proves exact mathematical integer equality (`val as int == a as int * s as int + b as int`)
/// and strict `< u64::MAX` sentinel exclusion.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_bound_affine_ok(a, s, b),
            match res {
                Ok(val) => {
                    a < u64::MAX
                        && s < u64::MAX
                        && b < u64::MAX
                        && val < u64::MAX
                        && val as int == (a as int) * (s as int) + (b as int)
                },
                Err(AdmissionCoreError::PlaceholderSentinel)
                | Err(AdmissionCoreError::BoundOverflow) => !spec_bound_affine_ok(a, s, b),
                Err(_) => false,
            },
    )
)]
pub fn checked_bound_eval_affine(a: u64, s: u64, b: u64) -> Result<u64, AdmissionCoreError> {
    if b == u64::MAX {
        return Err(AdmissionCoreError::PlaceholderSentinel);
    }
    let prod = match checked_bound_mul_u64(a, s) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    checked_bound_add_u64(prod, b)
}
