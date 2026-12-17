//! Verus-verified Pure `#![no_std]` Zero-Dependency Receipt Admission State Machine,
//! Spec-Verified 4-Tuple Join, ClaimRegistry Join Authority, and `ProvenBound`
//! Non-Forgery Core.
//!
//! Proves:
//! 1. Neither [`CoreReceiptAdmissionState::AuthenticatedUnreplayed`] nor
//!    [`CoreReceiptAdmissionState::StatementCheckedUnadmitted`] can EVER promote to
//!    `admitted = true` or `spec_verified = true`.
//! 2. [`CoreReceiptAdmissionState::SpecVerifiedAdmitted`] strictly requires joined
//!    `(live triple-kernel replay + consumer-owned statement + translation proof +
//!      non-vacuity entry witness at exact signed stack bound + pinned spec equality)`
//!    on identical `(spec_id, contract_id, canonical_ssa_blake3, artifact_blake3)`.
//! 3. `ClaimRegistry` release-kernel joins strictly enforce identical
//!    `(spec_id, contract_id, canonical_ssa_blake3, artifact_blake3, abi_id, entry_symbol)`,
//!    non-empty observation models & composition theorem, equal assumptions, and never
//!    upgrade `DeclarativeDisplayOnly` provenance to `CheckerReplayed`.
//! 4. `ProvenBound` commitments cannot be forged or substituted across evidence records.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Closed enum of honest receipt/package admission states (zero invalid states).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreReceiptAdmissionState {
    /// Rejected / denied fail-closed.
    Rejected,
    /// Offline format/LMS-authenticated metadata only (`authenticated_unreplayed`); NEVER admitted.
    AuthenticatedUnreplayed,
    /// Diagnostic statement checked without consumer-owned obligation (`statement_checked_unadmitted`); NEVER admitted.
    StatementCheckedUnadmitted,
    /// Live consumer-owned Option B translation proof verified (`admitted = true`, `spec_verified = false`).
    CompilationVerifiedAdmitted,
    /// Live consumer-owned translation + non-vacuity entry witness + pinned spec equality joined (`admitted = true`, `spec_verified = true`).
    SpecVerifiedAdmitted,
}

/// Closed enum classifying the origin of verification evidence entering the admission state machine.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreReceiptEvidenceKind {
    OfflineFormatRevalidated,
    OfflineLmsAuthenticated,
    DiagnosticStatementReplay,
    LiveConsumerTranslationReplay,
    LiveConsumerSpecJoinedReplay,
}

/// Closed enum of `ClaimRegistry` claim kinds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreClaimKind {
    ModelTheorem,
    SourceProperty,
    ByteRefinement,
    ImageComposition,
    ObservedRun,
}

/// Closed enum of `ClaimRegistry` provenance levels.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreClaimProvenance {
    DeclarativeDisplayOnly,
    CheckerReplayed,
}

/// Narrow closed error enum for `ClaimRegistry::require_release_kernel` pairwise joins.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimJoinPairError {
    MissingByteRefinement,
    MissingSourceProperty,
    ClaimMetadataMismatch,
    MissingCompositionTheorem,
    ClaimAssumptionMismatch,
}

/// Narrow closed error enum for `ProvenBound` non-forgery validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProvenBoundNonForgeryError {
    MissingLiveReplay,
    EvidenceMismatch,
    ZeroDigest,
    LegacyForbidden,
    InvalidDepth,
    TheoremMismatch,
    Unproved,
}

/// Narrow closed error enum for receipt admission and spec-verified join validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiptAdmitCoreError {
    CannotPromoteUnreplayed,
    CannotPromoteStatementChecked,
    InvalidStatePromotion,
    MissingLiveReplay,
    NotConsumerOwned,
    MissingTranslationProof,
    MissingNonVacuityEntryWitness,
    StackBoundMismatch,
    MissingPinnedSpecEquality,
    SpecIdMismatch,
    ContractIdMismatch,
    CanonicalSsaMismatch,
    ArtifactMismatch,
}

/// Complete POD input proving `spec_verified` strictly joins translation, non-vacuity
/// entry witness at the exact signed stack bound, and pinned spec equality on identical
/// `(spec_id, contract_id, canonical_ssa_blake3, artifact_blake3)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecVerifiedJoinInput {
    pub live_triple_kernel_replayed: bool,
    pub consumer_owned_statement: bool,
    pub has_translation_proof: bool,
    pub has_non_vacuity_entry_witness: bool,
    pub entry_witness_stack_bound_bytes: u64,
    pub signed_stack_bound_bytes: u64,
    pub has_pinned_spec_equality: bool,
    pub translation_spec_id: [u8; 32],
    pub spec_eq_spec_id: [u8; 32],
    pub translation_contract_id: [u8; 32],
    pub spec_eq_contract_id: [u8; 32],
    pub translation_canonical_ssa_blake3: [u8; 32],
    pub spec_eq_canonical_ssa_blake3: [u8; 32],
    pub translation_artifact_blake3: [u8; 32],
    pub spec_eq_artifact_blake3: [u8; 32],
}

/// Complete POD input for `ClaimRegistry::require_release_kernel` pairwise join validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimJoinPairInput {
    pub br_kind: CoreClaimKind,
    pub sp_kind: CoreClaimKind,
    pub target_spec_id: [u8; 32],
    pub target_contract_id: [u8; 32],
    pub target_canonical_ssa_blake3: [u8; 32],
    pub target_artifact_blake3: [u8; 32],
    pub br_spec_id: [u8; 32],
    pub br_contract_id: [u8; 32],
    pub br_canonical_ssa_blake3: [u8; 32],
    pub br_artifact_blake3: [u8; 32],
    pub sp_spec_id: [u8; 32],
    pub sp_contract_id: [u8; 32],
    pub sp_canonical_ssa_blake3: [u8; 32],
    pub br_abi_id: [u8; 32],
    pub sp_abi_id: [u8; 32],
    pub entry_symbol_matches: bool,
    pub sp_observation_model_nonempty: bool,
    pub br_observation_model_nonempty: bool,
    pub has_nonempty_composition_theorem: bool,
    pub assumptions_match: bool,
    pub br_provenance: CoreClaimProvenance,
    pub sp_provenance: CoreClaimProvenance,
}

/// Complete POD input proving `ProvenBound` non-forgery and non-substitution against live `ReleaseEvidence`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProvenBoundNonForgeryInput {
    pub live_triple_kernel_replayed: bool,
    pub consumer_owned_statement: bool,
    pub is_compilation_or_spec_depth: bool,
    pub bound_claim_id: [u8; 32],
    pub evidence_claim_id: [u8; 32],
    pub bound_artifact_blake3: [u8; 32],
    pub evidence_artifact_blake3: [u8; 32],
    pub commitment_blake3: [u8; 32],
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

#[cfg(verus_keep_ghost)]
verus! {

/// True iff every byte of a 32-byte array is zero.
pub open spec fn spec_is_zero32(d: Seq<u8>) -> bool {
    d.len() == 32 && (forall|i: int| 0 <= i < 32 ==> #[trigger] d[i] == 0u8)
}

/// True iff admission state `s` grants `admitted = true`.
pub open spec fn spec_state_is_admitted(s: CoreReceiptAdmissionState) -> bool {
    match s {
        CoreReceiptAdmissionState::CompilationVerifiedAdmitted => true,
        CoreReceiptAdmissionState::SpecVerifiedAdmitted => true,
        CoreReceiptAdmissionState::Rejected => false,
        CoreReceiptAdmissionState::AuthenticatedUnreplayed => false,
        CoreReceiptAdmissionState::StatementCheckedUnadmitted => false,
    }
}

/// True iff admission state `s` grants `spec_verified = true`.
pub open spec fn spec_state_is_spec_verified(s: CoreReceiptAdmissionState) -> bool {
    match s {
        CoreReceiptAdmissionState::SpecVerifiedAdmitted => true,
        CoreReceiptAdmissionState::CompilationVerifiedAdmitted => false,
        CoreReceiptAdmissionState::Rejected => false,
        CoreReceiptAdmissionState::AuthenticatedUnreplayed => false,
        CoreReceiptAdmissionState::StatementCheckedUnadmitted => false,
    }
}

/// Pure spec mapping from evidence origin + spec-join result to honest admission state.
pub open spec fn spec_classify_evidence(
    kind: CoreReceiptEvidenceKind,
    spec_join_ok: bool,
) -> CoreReceiptAdmissionState {
    match kind {
        CoreReceiptEvidenceKind::OfflineFormatRevalidated => {
            CoreReceiptAdmissionState::AuthenticatedUnreplayed
        },
        CoreReceiptEvidenceKind::OfflineLmsAuthenticated => {
            CoreReceiptAdmissionState::AuthenticatedUnreplayed
        },
        CoreReceiptEvidenceKind::DiagnosticStatementReplay => {
            CoreReceiptAdmissionState::StatementCheckedUnadmitted
        },
        CoreReceiptEvidenceKind::LiveConsumerTranslationReplay => {
            CoreReceiptAdmissionState::CompilationVerifiedAdmitted
        },
        CoreReceiptEvidenceKind::LiveConsumerSpecJoinedReplay => {
            if spec_join_ok {
                CoreReceiptAdmissionState::SpecVerifiedAdmitted
            } else {
                CoreReceiptAdmissionState::Rejected
            }
        },
    }
}

/// Pure spec for valid non-replay transitions: ONLY identity (`current == target`) or
/// fail-closed downgrade to `Rejected` is permitted without fresh live triple-kernel replay.
pub open spec fn spec_transition_allowed_without_replay(
    current: CoreReceiptAdmissionState,
    target: CoreReceiptAdmissionState,
) -> bool {
    target == CoreReceiptAdmissionState::Rejected || current == target
}

/// Exact authorization predicate for `spec_verified = true`.
pub open spec fn spec_spec_verified_join_ok(input: SpecVerifiedJoinInput) -> bool {
    input.live_triple_kernel_replayed
        && input.consumer_owned_statement
        && input.has_translation_proof
        && input.has_non_vacuity_entry_witness
        && input.entry_witness_stack_bound_bytes == input.signed_stack_bound_bytes
        && input.signed_stack_bound_bytes < u64::MAX
        && input.has_pinned_spec_equality
        && input.translation_spec_id@ =~= input.spec_eq_spec_id@
        && input.translation_contract_id@ =~= input.spec_eq_contract_id@
        && input.translation_canonical_ssa_blake3@ =~= input.spec_eq_canonical_ssa_blake3@
        && input.translation_artifact_blake3@ =~= input.spec_eq_artifact_blake3@
}

/// Exact predicate for `ClaimRegistry::require_release_kernel` pair validity.
pub open spec fn spec_claim_join_pair_ok(input: ClaimJoinPairInput) -> bool {
    input.br_kind == CoreClaimKind::ByteRefinement
        && input.br_spec_id@ =~= input.target_spec_id@
        && input.br_contract_id@ =~= input.target_contract_id@
        && input.br_canonical_ssa_blake3@ =~= input.target_canonical_ssa_blake3@
        && input.br_artifact_blake3@ =~= input.target_artifact_blake3@
        && input.sp_kind == CoreClaimKind::SourceProperty
        && input.sp_spec_id@ =~= input.target_spec_id@
        && input.sp_contract_id@ =~= input.target_contract_id@
        && input.sp_canonical_ssa_blake3@ =~= input.target_canonical_ssa_blake3@
        && input.entry_symbol_matches
        && input.br_abi_id@ =~= input.sp_abi_id@
        && input.sp_observation_model_nonempty
        && input.br_observation_model_nonempty
        && input.has_nonempty_composition_theorem
        && input.assumptions_match
}

/// Exact joined provenance predicate: `CheckerReplayed` IFF BOTH records are `CheckerReplayed`.
pub open spec fn spec_joined_claim_provenance(
    br_prov: CoreClaimProvenance,
    sp_prov: CoreClaimProvenance,
) -> CoreClaimProvenance {
    if br_prov == CoreClaimProvenance::CheckerReplayed
        && sp_prov == CoreClaimProvenance::CheckerReplayed
    {
        CoreClaimProvenance::CheckerReplayed
    } else {
        CoreClaimProvenance::DeclarativeDisplayOnly
    }
}

/// Exact predicate authorizing a `ProvenBound` commitment against live `ReleaseEvidence`.
pub open spec fn spec_proven_bound_non_forgery_ok(input: ProvenBoundNonForgeryInput) -> bool {
    input.live_triple_kernel_replayed
        && input.consumer_owned_statement
        && input.is_compilation_or_spec_depth
        && input.bound_claim_id@ =~= input.evidence_claim_id@
        && input.bound_artifact_blake3@ =~= input.evidence_artifact_blake3@
        && !spec_is_zero32(input.commitment_blake3@)
        && input.theorem_verified
        && input.has_proved_max_stack
        && input.is_stack_bytes_unit
        && input.is_static_peak_stack_rule
        && input.is_store_world_model
        && input.input_domain_empty
        && input.is_const_bound
        && input.declared_bound_bytes < u64::MAX
        && input.declared_bound_bytes >= input.proved_max_stack_bytes
}

proof fn lemma_or_zero_iff(acc: u8, b: u8)
    ensures
        ((acc | b) == 0u8) <==> (acc == 0u8 && b == 0u8),
{
    assert((((acc | b) == 0u8) <==> (acc == 0u8 && b == 0u8))) by (bit_vector);
}

proof fn lemma_or_xor_zero_iff(acc: u8, x: u8, y: u8)
    ensures
        ((acc | (x ^ y)) == 0u8) <==> (acc == 0u8 && x == y),
{
    assert((((acc | (x ^ y)) == 0u8) <==> (acc == 0u8 && x == y))) by (bit_vector);
}

/// Proves that `AuthenticatedUnreplayed` is NEVER `admitted = true`, NEVER `spec_verified = true`,
/// and CANNOT promote to any admitted or spec-verified state without fresh live replay.
pub proof fn lemma_authenticated_unreplayed_never_promotes(target: CoreReceiptAdmissionState)
    ensures
        !spec_state_is_admitted(CoreReceiptAdmissionState::AuthenticatedUnreplayed),
        !spec_state_is_spec_verified(CoreReceiptAdmissionState::AuthenticatedUnreplayed),
        spec_state_is_admitted(target)
            ==> !spec_transition_allowed_without_replay(
                CoreReceiptAdmissionState::AuthenticatedUnreplayed,
                target,
            ),
        spec_state_is_spec_verified(target)
            ==> !spec_transition_allowed_without_replay(
                CoreReceiptAdmissionState::AuthenticatedUnreplayed,
                target,
            ),
{
}

/// Proves that `StatementCheckedUnadmitted` is NEVER `admitted = true`, NEVER `spec_verified = true`,
/// and CANNOT promote to any admitted or spec-verified state without fresh live replay.
pub proof fn lemma_statement_checked_unadmitted_never_promotes(target: CoreReceiptAdmissionState)
    ensures
        !spec_state_is_admitted(CoreReceiptAdmissionState::StatementCheckedUnadmitted),
        !spec_state_is_spec_verified(CoreReceiptAdmissionState::StatementCheckedUnadmitted),
        spec_state_is_admitted(target)
            ==> !spec_transition_allowed_without_replay(
                CoreReceiptAdmissionState::StatementCheckedUnadmitted,
                target,
            ),
        spec_state_is_spec_verified(target)
            ==> !spec_transition_allowed_without_replay(
                CoreReceiptAdmissionState::StatementCheckedUnadmitted,
                target,
            ),
{
}

/// Proves that `OfflineFormatRevalidated`, `OfflineLmsAuthenticated`, and
/// `DiagnosticStatementReplay` can NEVER yield an admitted or spec-verified state
/// regardless of `spec_join_ok`.
pub proof fn lemma_non_live_or_diagnostic_evidence_never_admitted(
    kind: CoreReceiptEvidenceKind,
    spec_join_ok: bool,
)
    requires
        kind == CoreReceiptEvidenceKind::OfflineFormatRevalidated
            || kind == CoreReceiptEvidenceKind::OfflineLmsAuthenticated
            || kind == CoreReceiptEvidenceKind::DiagnosticStatementReplay,
    ensures
        !spec_state_is_admitted(spec_classify_evidence(kind, spec_join_ok)),
        !spec_state_is_spec_verified(spec_classify_evidence(kind, spec_join_ok)),
{
}

/// Proves that `spec_verified` strictly requires joined `(translation + non-vacuity entry witness
/// at exact signed stack bound + pinned spec equality)` on identical
/// `(spec_id, contract_id, canonical_ssa_blake3, artifact_blake3)`.
pub proof fn lemma_spec_verified_requires_full_joined_identity(input: SpecVerifiedJoinInput)
    requires
        spec_spec_verified_join_ok(input),
    ensures
        input.live_triple_kernel_replayed,
        input.consumer_owned_statement,
        input.has_translation_proof,
        input.has_non_vacuity_entry_witness,
        input.entry_witness_stack_bound_bytes == input.signed_stack_bound_bytes,
        input.has_pinned_spec_equality,
        input.translation_spec_id@ =~= input.spec_eq_spec_id@,
        input.translation_contract_id@ =~= input.spec_eq_contract_id@,
        input.translation_canonical_ssa_blake3@ =~= input.spec_eq_canonical_ssa_blake3@,
        input.translation_artifact_blake3@ =~= input.spec_eq_artifact_blake3@,
{
}

/// Proves that a `DeclarativeDisplayOnly` claim can NEVER upgrade a joined claim to `CheckerReplayed`.
pub proof fn lemma_declarative_claim_never_upgrades_provenance(
    br_prov: CoreClaimProvenance,
    sp_prov: CoreClaimProvenance,
)
    requires
        br_prov == CoreClaimProvenance::DeclarativeDisplayOnly
            || sp_prov == CoreClaimProvenance::DeclarativeDisplayOnly,
    ensures
        spec_joined_claim_provenance(br_prov, sp_prov) == CoreClaimProvenance::DeclarativeDisplayOnly,
{
}

/// Proves that cross-evidence `ProvenBound` substitution, under-reported stack bounds,
/// or zero commitments are unconditionally rejected.
pub proof fn lemma_proven_bound_forged_or_substituted_rejected(input: ProvenBoundNonForgeryInput)
    requires
        !(input.bound_claim_id@ =~= input.evidence_claim_id@)
            || !(input.bound_artifact_blake3@ =~= input.evidence_artifact_blake3@)
            || spec_is_zero32(input.commitment_blake3@)
            || input.declared_bound_bytes < input.proved_max_stack_bytes
            || input.declared_bound_bytes == u64::MAX
            || !input.consumer_owned_statement
            || !input.live_triple_kernel_replayed,
    ensures
        !spec_proven_bound_non_forgery_ok(input),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@ =~= b@),
))]
#[inline]
fn bytes32_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0u8;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i as int ==> #[trigger] a@[k] == b@[k]),
        decreases 32 - i,
    ))]
    while i < 32 {
        let next = diff | (a[i] ^ b[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_or_xor_zero_iff(diff, a@[i as int], b@[i as int]);
        }
        diff = next;
        i = i + 1;
    }
    diff == 0u8
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_zero32(d@),
))]
#[inline]
fn bytes32_is_zero(d: &[u8; 32]) -> bool {
    let mut acc: u8 = 0u8;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            (acc == 0u8) <==> (forall|k: int| 0 <= k < i as int ==> #[trigger] d@[k] == 0u8),
        decreases 32 - i,
    ))]
    while i < 32 {
        let next = acc | d[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_or_zero_iff(acc, d@[i as int]);
        }
        acc = next;
        i = i + 1;
    }
    acc == 0u8
}

/// Returns `true` IFF `state` grants `admitted = true`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_state_is_admitted(state),
))]
pub fn receipt_state_is_admitted(state: CoreReceiptAdmissionState) -> bool {
    match state {
        CoreReceiptAdmissionState::CompilationVerifiedAdmitted => true,
        CoreReceiptAdmissionState::SpecVerifiedAdmitted => true,
        CoreReceiptAdmissionState::Rejected => false,
        CoreReceiptAdmissionState::AuthenticatedUnreplayed => false,
        CoreReceiptAdmissionState::StatementCheckedUnadmitted => false,
    }
}

/// Returns `true` IFF `state` grants `spec_verified = true`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_state_is_spec_verified(state),
))]
pub fn receipt_state_is_spec_verified(state: CoreReceiptAdmissionState) -> bool {
    match state {
        CoreReceiptAdmissionState::SpecVerifiedAdmitted => true,
        CoreReceiptAdmissionState::CompilationVerifiedAdmitted => false,
        CoreReceiptAdmissionState::Rejected => false,
        CoreReceiptAdmissionState::AuthenticatedUnreplayed => false,
        CoreReceiptAdmissionState::StatementCheckedUnadmitted => false,
    }
}

/// Classify verification evidence into its honest [`CoreReceiptAdmissionState`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_classify_evidence(kind, spec_join_ok),
        (kind == CoreReceiptEvidenceKind::OfflineFormatRevalidated
            || kind == CoreReceiptEvidenceKind::OfflineLmsAuthenticated
            || kind == CoreReceiptEvidenceKind::DiagnosticStatementReplay)
            ==> (!spec_state_is_admitted(res) && !spec_state_is_spec_verified(res)),
))]
pub fn classify_receipt_evidence(
    kind: CoreReceiptEvidenceKind,
    spec_join_ok: bool,
) -> CoreReceiptAdmissionState {
    match kind {
        CoreReceiptEvidenceKind::OfflineFormatRevalidated => {
            CoreReceiptAdmissionState::AuthenticatedUnreplayed
        }
        CoreReceiptEvidenceKind::OfflineLmsAuthenticated => {
            CoreReceiptAdmissionState::AuthenticatedUnreplayed
        }
        CoreReceiptEvidenceKind::DiagnosticStatementReplay => {
            CoreReceiptAdmissionState::StatementCheckedUnadmitted
        }
        CoreReceiptEvidenceKind::LiveConsumerTranslationReplay => {
            CoreReceiptAdmissionState::CompilationVerifiedAdmitted
        }
        CoreReceiptEvidenceKind::LiveConsumerSpecJoinedReplay => {
            if spec_join_ok {
                CoreReceiptAdmissionState::SpecVerifiedAdmitted
            } else {
                CoreReceiptAdmissionState::Rejected
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == match s {
            CoreReceiptAdmissionState::Rejected => 0u8,
            CoreReceiptAdmissionState::AuthenticatedUnreplayed => 1u8,
            CoreReceiptAdmissionState::StatementCheckedUnadmitted => 2u8,
            CoreReceiptAdmissionState::CompilationVerifiedAdmitted => 3u8,
            CoreReceiptAdmissionState::SpecVerifiedAdmitted => 4u8,
        },
))]
#[inline]
fn admission_state_tag(s: CoreReceiptAdmissionState) -> u8 {
    match s {
        CoreReceiptAdmissionState::Rejected => 0u8,
        CoreReceiptAdmissionState::AuthenticatedUnreplayed => 1u8,
        CoreReceiptAdmissionState::StatementCheckedUnadmitted => 2u8,
        CoreReceiptAdmissionState::CompilationVerifiedAdmitted => 3u8,
        CoreReceiptAdmissionState::SpecVerifiedAdmitted => 4u8,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a == b),
))]
#[inline]
fn admission_state_eq(a: CoreReceiptAdmissionState, b: CoreReceiptAdmissionState) -> bool {
    admission_state_tag(a) == admission_state_tag(b)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (k == CoreClaimKind::ByteRefinement),
))]
#[inline]
fn is_byte_refinement(k: CoreClaimKind) -> bool {
    match k {
        CoreClaimKind::ByteRefinement => true,
        CoreClaimKind::ModelTheorem
        | CoreClaimKind::SourceProperty
        | CoreClaimKind::ImageComposition
        | CoreClaimKind::ObservedRun => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (k == CoreClaimKind::SourceProperty),
))]
#[inline]
fn is_source_property(k: CoreClaimKind) -> bool {
    match k {
        CoreClaimKind::SourceProperty => true,
        CoreClaimKind::ModelTheorem
        | CoreClaimKind::ByteRefinement
        | CoreClaimKind::ImageComposition
        | CoreClaimKind::ObservedRun => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (p == CoreClaimProvenance::CheckerReplayed),
))]
#[inline]
fn is_checker_replayed(p: CoreClaimProvenance) -> bool {
    match p {
        CoreClaimProvenance::CheckerReplayed => true,
        CoreClaimProvenance::DeclarativeDisplayOnly => false,
    }
}

/// Fail-closed state transition gate: forbids promoting `AuthenticatedUnreplayed` or
/// `StatementCheckedUnadmitted` to `admitted = true` or `spec_verified = true` without
/// fresh live triple-kernel replay.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_transition_allowed_without_replay(current, target),
        match res {
            Ok(next) => {
                next == target
                    && spec_transition_allowed_without_replay(current, target)
                    && (current == CoreReceiptAdmissionState::AuthenticatedUnreplayed
                        ==> (!spec_state_is_admitted(next) && !spec_state_is_spec_verified(next)))
                    && (current == CoreReceiptAdmissionState::StatementCheckedUnadmitted
                        ==> (!spec_state_is_admitted(next) && !spec_state_is_spec_verified(next)))
            },
            Err(_) => !spec_transition_allowed_without_replay(current, target),
        }
))]
pub fn transition_receipt_state_without_replay(
    current: CoreReceiptAdmissionState,
    target: CoreReceiptAdmissionState,
) -> Result<CoreReceiptAdmissionState, ReceiptAdmitCoreError> {
    if admission_state_eq(target, CoreReceiptAdmissionState::Rejected)
        || admission_state_eq(current, target)
    {
        return Ok(target);
    }
    match current {
        CoreReceiptAdmissionState::AuthenticatedUnreplayed => {
            Err(ReceiptAdmitCoreError::CannotPromoteUnreplayed)
        }
        CoreReceiptAdmissionState::StatementCheckedUnadmitted => {
            Err(ReceiptAdmitCoreError::CannotPromoteStatementChecked)
        }
        CoreReceiptAdmissionState::Rejected
        | CoreReceiptAdmissionState::CompilationVerifiedAdmitted
        | CoreReceiptAdmissionState::SpecVerifiedAdmitted => {
            Err(ReceiptAdmitCoreError::InvalidStatePromotion)
        }
    }
}

/// Validate that all prerequisites for `SpecVerifiedAdmitted` hold simultaneously on
/// identical `(spec_id, contract_id, canonical_ssa_blake3, artifact_blake3)` and exact
/// signed stack bound.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_spec_verified_join_ok(*input),
        match res {
            Ok(state) => {
                state == CoreReceiptAdmissionState::SpecVerifiedAdmitted
                    && spec_state_is_admitted(state)
                    && spec_state_is_spec_verified(state)
                    && spec_spec_verified_join_ok(*input)
            },
            Err(_) => !spec_spec_verified_join_ok(*input),
        }
))]
pub fn validate_spec_verified_join(
    input: &SpecVerifiedJoinInput,
) -> Result<CoreReceiptAdmissionState, ReceiptAdmitCoreError> {
    let SpecVerifiedJoinInput {
        live_triple_kernel_replayed,
        consumer_owned_statement,
        has_translation_proof,
        has_non_vacuity_entry_witness,
        entry_witness_stack_bound_bytes,
        signed_stack_bound_bytes,
        has_pinned_spec_equality,
        translation_spec_id,
        spec_eq_spec_id,
        translation_contract_id,
        spec_eq_contract_id,
        translation_canonical_ssa_blake3,
        spec_eq_canonical_ssa_blake3,
        translation_artifact_blake3,
        spec_eq_artifact_blake3,
    } = *input;

    if !live_triple_kernel_replayed {
        return Err(ReceiptAdmitCoreError::MissingLiveReplay);
    }
    if !consumer_owned_statement {
        return Err(ReceiptAdmitCoreError::NotConsumerOwned);
    }
    if !has_translation_proof {
        return Err(ReceiptAdmitCoreError::MissingTranslationProof);
    }
    if !has_non_vacuity_entry_witness {
        return Err(ReceiptAdmitCoreError::MissingNonVacuityEntryWitness);
    }
    if entry_witness_stack_bound_bytes != signed_stack_bound_bytes
        || signed_stack_bound_bytes == u64::MAX
    {
        return Err(ReceiptAdmitCoreError::StackBoundMismatch);
    }
    if !has_pinned_spec_equality {
        return Err(ReceiptAdmitCoreError::MissingPinnedSpecEquality);
    }
    if !bytes32_eq(&translation_spec_id, &spec_eq_spec_id) {
        return Err(ReceiptAdmitCoreError::SpecIdMismatch);
    }
    if !bytes32_eq(&translation_contract_id, &spec_eq_contract_id) {
        return Err(ReceiptAdmitCoreError::ContractIdMismatch);
    }
    if !bytes32_eq(
        &translation_canonical_ssa_blake3,
        &spec_eq_canonical_ssa_blake3,
    ) {
        return Err(ReceiptAdmitCoreError::CanonicalSsaMismatch);
    }
    if !bytes32_eq(&translation_artifact_blake3, &spec_eq_artifact_blake3) {
        return Err(ReceiptAdmitCoreError::ArtifactMismatch);
    }
    Ok(CoreReceiptAdmissionState::SpecVerifiedAdmitted)
}

/// Validate a `(ByteRefinement, SourceProperty)` candidate pair for `ClaimRegistry::require_release_kernel`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_claim_join_pair_ok(*input),
        match res {
            Ok(prov) => {
                spec_claim_join_pair_ok(*input)
                    && prov == spec_joined_claim_provenance(input.br_provenance, input.sp_provenance)
                    && (prov == CoreClaimProvenance::CheckerReplayed
                        <==> (input.br_provenance == CoreClaimProvenance::CheckerReplayed
                            && input.sp_provenance == CoreClaimProvenance::CheckerReplayed))
            },
            Err(_) => !spec_claim_join_pair_ok(*input),
        }
))]
pub fn validate_claim_registry_join_pair(
    input: &ClaimJoinPairInput,
) -> Result<CoreClaimProvenance, ClaimJoinPairError> {
    let ClaimJoinPairInput {
        br_kind,
        sp_kind,
        target_spec_id,
        target_contract_id,
        target_canonical_ssa_blake3,
        target_artifact_blake3,
        br_spec_id,
        br_contract_id,
        br_canonical_ssa_blake3,
        br_artifact_blake3,
        sp_spec_id,
        sp_contract_id,
        sp_canonical_ssa_blake3,
        br_abi_id,
        sp_abi_id,
        entry_symbol_matches,
        sp_observation_model_nonempty,
        br_observation_model_nonempty,
        has_nonempty_composition_theorem,
        assumptions_match,
        br_provenance,
        sp_provenance,
    } = *input;

    if !is_byte_refinement(br_kind)
        || !bytes32_eq(&br_spec_id, &target_spec_id)
        || !bytes32_eq(&br_contract_id, &target_contract_id)
        || !bytes32_eq(&br_canonical_ssa_blake3, &target_canonical_ssa_blake3)
        || !bytes32_eq(&br_artifact_blake3, &target_artifact_blake3)
    {
        return Err(ClaimJoinPairError::MissingByteRefinement);
    }
    if !is_source_property(sp_kind)
        || !bytes32_eq(&sp_spec_id, &target_spec_id)
        || !bytes32_eq(&sp_contract_id, &target_contract_id)
        || !bytes32_eq(&sp_canonical_ssa_blake3, &target_canonical_ssa_blake3)
    {
        return Err(ClaimJoinPairError::MissingSourceProperty);
    }
    if !entry_symbol_matches
        || !bytes32_eq(&br_abi_id, &sp_abi_id)
        || !sp_observation_model_nonempty
        || !br_observation_model_nonempty
    {
        return Err(ClaimJoinPairError::ClaimMetadataMismatch);
    }
    if !has_nonempty_composition_theorem {
        return Err(ClaimJoinPairError::MissingCompositionTheorem);
    }
    if !assumptions_match {
        return Err(ClaimJoinPairError::ClaimAssumptionMismatch);
    }
    if is_checker_replayed(br_provenance) && is_checker_replayed(sp_provenance) {
        Ok(CoreClaimProvenance::CheckerReplayed)
    } else {
        Ok(CoreClaimProvenance::DeclarativeDisplayOnly)
    }
}

/// Validate `ProvenBound` non-forgery and non-substitution against live `ReleaseEvidence`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_proven_bound_non_forgery_ok(*input),
        match res {
            Ok(()) => spec_proven_bound_non_forgery_ok(*input),
            Err(_) => !spec_proven_bound_non_forgery_ok(*input),
        }
))]
pub fn validate_proven_bound_non_forgery(
    input: &ProvenBoundNonForgeryInput,
) -> Result<(), ProvenBoundNonForgeryError> {
    let ProvenBoundNonForgeryInput {
        live_triple_kernel_replayed,
        consumer_owned_statement,
        is_compilation_or_spec_depth,
        bound_claim_id,
        evidence_claim_id,
        bound_artifact_blake3,
        evidence_artifact_blake3,
        commitment_blake3,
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

    if !live_triple_kernel_replayed {
        return Err(ProvenBoundNonForgeryError::MissingLiveReplay);
    }
    if !bytes32_eq(&bound_claim_id, &evidence_claim_id)
        || !bytes32_eq(&bound_artifact_blake3, &evidence_artifact_blake3)
    {
        return Err(ProvenBoundNonForgeryError::EvidenceMismatch);
    }
    if bytes32_is_zero(&commitment_blake3) {
        return Err(ProvenBoundNonForgeryError::ZeroDigest);
    }
    if !consumer_owned_statement {
        return Err(ProvenBoundNonForgeryError::LegacyForbidden);
    }
    if !is_compilation_or_spec_depth {
        return Err(ProvenBoundNonForgeryError::InvalidDepth);
    }
    if !theorem_verified {
        return Err(ProvenBoundNonForgeryError::TheoremMismatch);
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
        return Err(ProvenBoundNonForgeryError::Unproved);
    }
    Ok(())
}
