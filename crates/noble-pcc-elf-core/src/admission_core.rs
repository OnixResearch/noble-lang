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

/// Mandatory strict 8 MiB stack limit for `nanoda_bin` offline proof-commit replay (`[P1-WIP-2]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROOF_COMMIT_NANODA_STACK_BYTES: u64 = 8_388_608u64;

/// Closed enum of receipt Option B statement authorities (`[P2-1]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreStatementAuthority {
    None,
    LegacyCallerSupplied,
    ConsumerGenerated,
}

/// Closed enum of receipt verification depths (`[P2-1]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreVerificationDepth {
    None,
    StatementChecked,
    CompilationVerified,
    SpecVerified,
}

/// Complete POD input for [`validate_stack_bound_against_evidence`] (`[P1-1]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StackBoundEvidenceInput {
    pub theorem_verified: bool,
    pub has_proved_max_stack: bool,
    pub proved_max_stack_bytes: u64,
    pub is_stack_bytes_unit: bool,
    pub is_static_peak_stack_rule: bool,
    pub is_store_world_model: bool,
    pub input_domain_empty: bool,
    pub is_const_bound: bool,
    pub declared_bound_bytes: u64,
}

/// Narrow closed error enum for [`validate_stack_bound_against_evidence`] and
/// [`validate_receipt_bound_authority_coupling`] (`[P1-1]`, `[P2-1]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiptBoundCoreError {
    BoundTheoremMismatch,
    BoundUnproved,
    ZeroBoundDigest,
    LegacyStatementForbidden,
    InvalidVerificationDepth,
}

/// Per-kernel POD input for [`validate_proof_commit_offline_gate`] (`[P1-WIP-2]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofCommitKernelGateInput {
    pub offline_sandbox: bool,
    pub invocation_matches: bool,
    pub lean_version_valid: bool,
    pub kernel_binary_nonzero: bool,
    pub kernel_binary_pin_matches: bool,
    pub export_matches: bool,
    pub sorry_count: u64,
    pub status_verified: bool,
    pub verified_decl_count: u64,
    pub nanoda_stack_size_bytes: u64,
}

/// Complete triple-kernel + Verus POD input for [`validate_proof_commit_offline_gate`] (`[P1-WIP-2]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofCommitOfflineGateInput {
    pub verus_verified: bool,
    pub nanoda: ProofCommitKernelGateInput,
    pub con_ron: ProofCommitKernelGateInput,
    pub leanchecker_paranoid: ProofCommitKernelGateInput,
}

/// Narrow closed error enum for [`validate_proof_commit_offline_gate`] (`[P1-WIP-2]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofCommitGateError {
    VerusGateFailed,
    NonOfflineSandbox,
    KernelFlagViolation,
    LeanVersionInvalid,
    KernelBinaryZero,
    KernelBinaryPinMismatch,
    NanodaStackMismatch,
    KernelExportMismatch,
    SorryForbidden,
    KernelNotVerified,
    ZeroVerifiedDecls,
}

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

/// Exact full witness-and-contract leakage coherence predicate enforcing observer,
/// rank, and declassification monotonicity against both witness evidence and contract.
pub open spec fn spec_witness_leakage_coherent_full(
    nested_observer: u8,
    nested_rank: u8,
    nested_allow_declass: bool,
    has_witness_evidence: bool,
    witness_observer: u8,
    witness_rank: u8,
    witness_allow_declass: bool,
    has_callee_contract: bool,
    contract_observer: u8,
    contract_rank: u8,
    contract_allow_declass: bool,
) -> bool {
    (!has_witness_evidence
        || spec_nested_leakage_monotone(
            witness_observer,
            witness_rank,
            witness_allow_declass,
            nested_observer,
            nested_rank,
            nested_allow_declass,
        ))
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

/// Proves that full witness-and-contract leakage coherence implies basic coherence.
pub proof fn lemma_witness_leakage_coherent_full_implies_basic(
    nested_observer: u8,
    nested_rank: u8,
    nested_allow_declass: bool,
    has_witness_evidence: bool,
    witness_observer: u8,
    witness_rank: u8,
    witness_allow_declass: bool,
    has_callee_contract: bool,
    contract_observer: u8,
    contract_rank: u8,
    contract_allow_declass: bool,
)
    requires
        spec_witness_leakage_coherent_full(
            nested_observer,
            nested_rank,
            nested_allow_declass,
            has_witness_evidence,
            witness_observer,
            witness_rank,
            witness_allow_declass,
            has_callee_contract,
            contract_observer,
            contract_rank,
            contract_allow_declass,
        ),
    ensures
        spec_witness_leakage_coherent(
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
{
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

/// Exact predicate authorizing a `ProvenBound` commitment against live `ReleaseEvidence` (`[P1-1]`):
/// theorem verified in evidence, consumer-proved `StaticPeakStackBytes` on `X86_64StoreWorld`
/// with empty `InputDomain`, and constant declared bound `>= proved_max_stack_bytes` (`< u64::MAX`).
pub open spec fn spec_stack_bound_against_evidence_ok(input: StackBoundEvidenceInput) -> bool {
    input.theorem_verified
        && input.has_proved_max_stack
        && input.is_stack_bytes_unit
        && input.is_static_peak_stack_rule
        && input.is_store_world_model
        && input.input_domain_empty
        && input.is_const_bound
        && input.declared_bound_bytes < u64::MAX
        && input.declared_bound_bytes >= input.proved_max_stack_bytes
}

/// Exact receipt bound-to-authority/depth coupling predicate (`[P2-1]`):
/// whenever a receipt carries `certified_bound_blake3`, the digest MUST be non-zero,
/// `statement_authority` MUST be `ConsumerGenerated`, and `verification_depth` MUST be
/// `CompilationVerified` or `SpecVerified`.
pub open spec fn spec_receipt_bound_authority_coupling_ok(
    has_bound: bool,
    bound_nonzero: bool,
    authority: CoreStatementAuthority,
    depth: CoreVerificationDepth,
) -> bool {
    !has_bound
        || (bound_nonzero
            && authority == CoreStatementAuthority::ConsumerGenerated
            && (depth == CoreVerificationDepth::CompilationVerified
                || depth == CoreVerificationDepth::SpecVerified))
}

/// Exact per-kernel replay gate predicate (`[P1-WIP-2]`):
/// offline sandbox, exact invocation flags, Lean 4.35.0 version pin, non-zero pinned
/// kernel binary digest, exact `nanoda_stack_size_bytes` (`8_388_608` for `nanoda_bin`,
/// `0` for `con-ron` / `leanchecker-paranoid`), matching export digest, zero sorries,
/// verified status, and `verified_decl_count > 0`.
pub open spec fn spec_proof_commit_kernel_ok(
    k: ProofCommitKernelGateInput,
    is_nanoda: bool,
) -> bool {
    k.offline_sandbox
        && k.invocation_matches
        && k.lean_version_valid
        && k.kernel_binary_nonzero
        && k.kernel_binary_pin_matches
        && (if is_nanoda {
            k.nanoda_stack_size_bytes == PROOF_COMMIT_NANODA_STACK_BYTES
        } else {
            k.nanoda_stack_size_bytes == 0u64
        })
        && k.export_matches
        && k.sorry_count == 0u64
        && k.status_verified
        && k.verified_decl_count > 0u64
}

/// Complete offline triple-kernel + Verus proof-commit admission predicate (`[P1-WIP-2]`).
pub open spec fn spec_proof_commit_offline_gate_ok(input: ProofCommitOfflineGateInput) -> bool {
    input.verus_verified
        && spec_proof_commit_kernel_ok(input.nanoda, true)
        && spec_proof_commit_kernel_ok(input.con_ron, false)
        && spec_proof_commit_kernel_ok(input.leanchecker_paranoid, false)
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

#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.is_ok() <==> spec_proof_scope_admitted(*input)))]
fn check_proof_scope(input: &AdmissionPolicyInput) -> Result<(), AdmissionCoreError> {
    match input.proof_scope {
        CoreProofScope::UnboundedSymbolic => Ok(()),
        CoreProofScope::BoundedDomain { max_input_measure } => {
            if !input.allow_bounded_domain
                || input.allowed_bounded_domain == 0u64
                || input.allowed_bounded_domain == u64::MAX
                || max_input_measure != input.allowed_bounded_domain
            {
                return Err(AdmissionCoreError::BoundedDomainRejected);
            }
            Ok(())
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.is_ok() <==> spec_execution_model_admitted(*input)))]
fn check_execution_model(input: &AdmissionPolicyInput) -> Result<(), AdmissionCoreError> {
    let req_mask = required_props_for_profile(input.profile);
    match input.model_kind {
        CoreExecutionModelKind::ModelOnly => Err(AdmissionCoreError::ModelNotAdmitted),
        CoreExecutionModelKind::DirectAdmitted => {
            if !input.target_model_admitted { return Err(AdmissionCoreError::ModelNotAdmitted); }
            Ok(())
        }
        CoreExecutionModelKind::BridgedToAdmitted => {
            if !input.target_model_admitted { return Err(AdmissionCoreError::ModelNotAdmitted); }
            if !input.bridge_registered { return Err(AdmissionCoreError::UntrustedBridge); }
            if (input.bridge_transferred_mask & req_mask) != req_mask {
                return Err(AdmissionCoreError::BridgePropertyNotTransferred);
            }
            Ok(())
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.is_ok() <==> spec_proven_bound_valid(*input)))]
fn check_proven_bound(input: &AdmissionPolicyInput) -> Result<(), AdmissionCoreError> {
    if !input.has_proven_bound { return Err(AdmissionCoreError::BoundRequired); }
    if input.bound_sample_value == u64::MAX { return Err(AdmissionCoreError::BoundPlaceholderForbidden); }
    if !input.bound_model_matches { return Err(AdmissionCoreError::BoundModelMismatch); }
    if !input.stack_bound_model_matches { return Err(AdmissionCoreError::StackBoundModelMismatch); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.is_ok() <==> spec_profile_properties_satisfied(*input)))]
fn check_profile_properties(input: &AdmissionPolicyInput) -> Result<(), AdmissionCoreError> {
    if !input.has_return_value { return Err(AdmissionCoreError::MissingReturnValue); }
    if !input.has_access_safety { return Err(AdmissionCoreError::MissingAccessSafety); }
    if !input.has_abi_restoration { return Err(AdmissionCoreError::MissingAbiRestoration); }
    if !input.has_termination { return Err(AdmissionCoreError::MissingTermination); }
    match input.profile {
        CoreReleaseProfile::CompilationVerified => Ok(()),
        CoreReleaseProfile::SpecVerified => {
            if !input.has_spec_agreement { return Err(AdmissionCoreError::MissingSpecAgreement); }
            if !input.spec_id_matches { return Err(AdmissionCoreError::SpecIdMismatch); }
            Ok(())
        }
        CoreReleaseProfile::CallableCallee => {
            if !input.has_spec_agreement { return Err(AdmissionCoreError::MissingSpecAgreement); }
            if !input.spec_id_matches { return Err(AdmissionCoreError::SpecIdMismatch); }
            if !input.has_complete_final_memory { return Err(AdmissionCoreError::IncompleteFinalMemory); }
            Ok(())
        }
        CoreReleaseProfile::SecretHandlingExecution => {
            if !input.has_spec_agreement { return Err(AdmissionCoreError::MissingSpecAgreement); }
            if !input.spec_id_matches { return Err(AdmissionCoreError::SpecIdMismatch); }
            if !input.has_complete_final_memory { return Err(AdmissionCoreError::IncompleteFinalMemory); }
            if !input.has_leakage_policy { return Err(AdmissionCoreError::MissingLeakagePolicy); }
            if input.evidence_leakage_observer != input.required_leakage_observer {
                return Err(AdmissionCoreError::LeakageObserverMismatch);
            }
            if input.evidence_leakage_rank < input.required_leakage_rank {
                return Err(AdmissionCoreError::LeakagePolicyWeakened);
            }
            Ok(())
        }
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
        profile: _, checker_digest_nonzero, checker_digest_matches, consumer_owned_statement,
        proof_scope: _, allow_bounded_domain: _, allowed_bounded_domain: _, model_kind: _,
        target_model_admitted: _, bridge_registered: _, bridge_transferred_mask: _,
        has_proven_bound: _, bound_sample_value: _, bound_model_matches: _,
        stack_bound_model_matches: _, has_return_value: _, has_access_safety: _,
        has_abi_restoration: _, has_termination: _, has_spec_agreement: _, spec_id_matches: _,
        has_complete_final_memory: _, has_leakage_policy: _, required_leakage_observer: _,
        evidence_leakage_observer: _, required_leakage_rank: _, evidence_leakage_rank: _,
    } = *input;

    if !checker_digest_nonzero { return Err(AdmissionCoreError::CheckerDigestRequired); }
    if !consumer_owned_statement { return Err(AdmissionCoreError::StatementNotConsumerOwned); }
    if !checker_digest_matches { return Err(AdmissionCoreError::CheckerDigestMismatch); }
    match check_proof_scope(input) { Ok(()) => {}, Err(e) => return Err(e) }
    match check_execution_model(input) { Ok(()) => {}, Err(e) => return Err(e) }
    match check_proven_bound(input) { Ok(()) => {}, Err(e) => return Err(e) }
    check_profile_properties(input)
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

/// Verus-verified full coherence check binding a nested callee's leakage context
/// (observer, rank, AND declassification) against both witness evidence and contract.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_witness_leakage_coherent_full(
                nested_observer,
                nested_rank,
                nested_allow_declass,
                has_witness_evidence,
                witness_observer,
                witness_rank,
                witness_allow_declass,
                has_callee_contract,
                contract_observer,
                contract_rank,
                contract_allow_declass,
            ),
            match res {
                Ok(()) => spec_witness_leakage_coherent_full(
                    nested_observer,
                    nested_rank,
                    nested_allow_declass,
                    has_witness_evidence,
                    witness_observer,
                    witness_rank,
                    witness_allow_declass,
                    has_callee_contract,
                    contract_observer,
                    contract_rank,
                    contract_allow_declass,
                ),
                Err(AdmissionCoreError::LeakageObserverMismatch)
                | Err(AdmissionCoreError::LeakagePolicyWeakened)
                | Err(AdmissionCoreError::LeakageDeclassificationEscalation) => {
                    !spec_witness_leakage_coherent_full(
                        nested_observer,
                        nested_rank,
                        nested_allow_declass,
                        has_witness_evidence,
                        witness_observer,
                        witness_rank,
                        witness_allow_declass,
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
pub fn check_witness_leakage_coherence_full(
    nested_observer: u8,
    nested_rank: u8,
    nested_allow_declass: bool,
    has_witness_evidence: bool,
    witness_observer: u8,
    witness_rank: u8,
    witness_allow_declass: bool,
    has_callee_contract: bool,
    contract_observer: u8,
    contract_rank: u8,
    contract_allow_declass: bool,
) -> Result<(), AdmissionCoreError> {
    if has_witness_evidence {
        check_nested_leakage_monotonicity(
            witness_observer,
            witness_rank,
            witness_allow_declass,
            nested_observer,
            nested_rank,
            nested_allow_declass,
        )?;
    }
    if has_callee_contract {
        check_nested_leakage_monotonicity(
            contract_observer,
            contract_rank,
            contract_allow_declass,
            nested_observer,
            nested_rank,
            nested_allow_declass,
        )?;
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
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(0 <= (a as int) * (b as int)) by (nonlinear_arith)
            requires 0 <= a as int, 0 <= b as int;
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

/// Validates that a `ProvenBound` committed into a `ReleaseReceipt` is actually backed
/// by live `ReleaseEvidence` (`[P1-1]`): theorem verified, consumer-proved `StaticPeakStackBytes`
/// on `X86_64StoreWorld` with empty `InputDomain`, and constant bound `>= proved_max_stack_bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_stack_bound_against_evidence_ok(*input),
        match res {
            Ok(()) => spec_stack_bound_against_evidence_ok(*input),
            Err(ReceiptBoundCoreError::BoundTheoremMismatch) => !input.theorem_verified,
            Err(ReceiptBoundCoreError::BoundUnproved) =>
                input.theorem_verified && !spec_stack_bound_against_evidence_ok(*input),
            Err(_) => false,
        },
))]
pub fn validate_stack_bound_against_evidence(
    input: &StackBoundEvidenceInput,
) -> Result<(), ReceiptBoundCoreError> {
    let StackBoundEvidenceInput {
        theorem_verified,
        has_proved_max_stack,
        proved_max_stack_bytes,
        is_stack_bytes_unit,
        is_static_peak_stack_rule,
        is_store_world_model,
        input_domain_empty,
        is_const_bound,
        declared_bound_bytes,
    } = *input;

    if !theorem_verified {
        return Err(ReceiptBoundCoreError::BoundTheoremMismatch);
    }
    if !has_proved_max_stack
        || !is_stack_bytes_unit
        || !is_static_peak_stack_rule
        || !is_store_world_model
        || !input_domain_empty
        || !is_const_bound
        || declared_bound_bytes == u64::MAX
        || declared_bound_bytes < proved_max_stack_bytes
    {
        return Err(ReceiptBoundCoreError::BoundUnproved);
    }
    Ok(())
}

/// Validates receipt bound-to-authority/depth coupling (`[P2-1]`):
/// any receipt carrying `certified_bound_blake3` MUST have a non-zero digest,
/// `ConsumerGenerated` statement authority, and `CompilationVerified | SpecVerified` depth.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_receipt_bound_authority_coupling_ok(
            has_bound,
            bound_nonzero,
            authority,
            depth,
        ),
        match res {
            Ok(()) => spec_receipt_bound_authority_coupling_ok(
                has_bound,
                bound_nonzero,
                authority,
                depth,
            ),
            Err(ReceiptBoundCoreError::ZeroBoundDigest) => has_bound && !bound_nonzero,
            Err(ReceiptBoundCoreError::LegacyStatementForbidden) =>
                has_bound && bound_nonzero && authority != CoreStatementAuthority::ConsumerGenerated,
            Err(ReceiptBoundCoreError::InvalidVerificationDepth) =>
                has_bound
                    && bound_nonzero
                    && authority == CoreStatementAuthority::ConsumerGenerated
                    && depth != CoreVerificationDepth::CompilationVerified
                    && depth != CoreVerificationDepth::SpecVerified,
            Err(_) => false,
        },
))]
pub fn validate_receipt_bound_authority_coupling(
    has_bound: bool,
    bound_nonzero: bool,
    authority: CoreStatementAuthority,
    depth: CoreVerificationDepth,
) -> Result<(), ReceiptBoundCoreError> {
    if !has_bound {
        return Ok(());
    }
    if !bound_nonzero {
        return Err(ReceiptBoundCoreError::ZeroBoundDigest);
    }
    if !matches!(authority, CoreStatementAuthority::ConsumerGenerated) {
        return Err(ReceiptBoundCoreError::LegacyStatementForbidden);
    }
    if !matches!(
        depth,
        CoreVerificationDepth::CompilationVerified | CoreVerificationDepth::SpecVerified
    ) {
        return Err(ReceiptBoundCoreError::InvalidVerificationDepth);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_proof_commit_kernel_ok(*k, is_nanoda),
))]
fn check_proof_commit_single_kernel(
    k: &ProofCommitKernelGateInput,
    is_nanoda: bool,
) -> Result<(), ProofCommitGateError> {
    let ProofCommitKernelGateInput {
        offline_sandbox,
        invocation_matches,
        lean_version_valid,
        kernel_binary_nonzero,
        kernel_binary_pin_matches,
        export_matches,
        sorry_count,
        status_verified,
        verified_decl_count,
        nanoda_stack_size_bytes,
    } = *k;

    if !offline_sandbox {
        return Err(ProofCommitGateError::NonOfflineSandbox);
    }
    if !invocation_matches {
        return Err(ProofCommitGateError::KernelFlagViolation);
    }
    if !lean_version_valid {
        return Err(ProofCommitGateError::LeanVersionInvalid);
    }
    if !kernel_binary_nonzero {
        return Err(ProofCommitGateError::KernelBinaryZero);
    }
    if !kernel_binary_pin_matches {
        return Err(ProofCommitGateError::KernelBinaryPinMismatch);
    }
    if is_nanoda {
        if nanoda_stack_size_bytes != PROOF_COMMIT_NANODA_STACK_BYTES {
            return Err(ProofCommitGateError::NanodaStackMismatch);
        }
    } else if nanoda_stack_size_bytes != 0u64 {
        return Err(ProofCommitGateError::NanodaStackMismatch);
    }
    if !export_matches {
        return Err(ProofCommitGateError::KernelExportMismatch);
    }
    if sorry_count != 0u64 {
        return Err(ProofCommitGateError::SorryForbidden);
    }
    if !status_verified {
        return Err(ProofCommitGateError::KernelNotVerified);
    }
    if verified_decl_count == 0u64 {
        return Err(ProofCommitGateError::ZeroVerifiedDecls);
    }
    Ok(())
}

/// Validates the offline proof-commit triple-kernel + Verus gate (`[P1-WIP-2]`):
/// Verus passed, strict `8_388_608` byte stack for `nanoda_bin` (`0` for `con-ron` and
/// `leanchecker-paranoid`), all 3 independent kernels verified in offline sandbox with
/// exact flags, Lean 4.35.0 version pin, non-zero pinned binary digests, matching export,
/// zero sorries, and `verified_decl_count > 0`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_proof_commit_offline_gate_ok(*input),
        res.is_ok() ==> (
            input.verus_verified
            && input.nanoda.nanoda_stack_size_bytes == PROOF_COMMIT_NANODA_STACK_BYTES
            && input.nanoda.status_verified
            && input.con_ron.status_verified
            && input.leanchecker_paranoid.status_verified
            && input.nanoda.kernel_binary_pin_matches
            && input.con_ron.kernel_binary_pin_matches
            && input.leanchecker_paranoid.kernel_binary_pin_matches
        ),
))]
pub fn validate_proof_commit_offline_gate(
    input: &ProofCommitOfflineGateInput,
) -> Result<(), ProofCommitGateError> {
    let ProofCommitOfflineGateInput {
        verus_verified,
        ref nanoda,
        ref con_ron,
        ref leanchecker_paranoid,
    } = *input;

    if !verus_verified {
        return Err(ProofCommitGateError::VerusGateFailed);
    }
    match check_proof_commit_single_kernel(nanoda, true) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    match check_proof_commit_single_kernel(con_ron, false) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    check_proof_commit_single_kernel(leanchecker_paranoid, false)
}
