//! Verus-verified `#![no_std]` Reflective Dependency-Cut Ablation, Strictly Subtractive
//! Store-Node Promotion Gain, and `$ why` Provenance Non-Forgeable Witness Core.
//!
//! Shifts Noble's reflective promotion invariants left into Verus SMT proofs:
//! - Dependency-cut ablation isolation: non-zero spec & receipt digests, irrelevant-input
//!   ablation hitting warm CAS with Lean stripped and producing bit-identical output, AND
//!   fail-closed rejection of tampered or missing required dependencies.
//! - Strictly subtractive store-node promotion gain: non-zero spec/callee/receipt digests,
//!   strict byte reduction (`promoted_non_ws_bytes < original_non_ws_bytes`) with exact
//!   underflow-free `saved_non_ws_bytes = original - promoted > 0`, passing differential
//!   parity, non-downgraded constant-time level (`ct_level_after >= ct_level_before`), and
//!   bounded post-promotion stack (`stack_after_bytes <= PROMOTION_MAX_STACK_BYTES`).
//! - `$ why` provenance completeness: non-zero spec & provenance digests, at least
//!   `PROMOTION_MIN_COPIES (2)` disjoint copies, at least `PROMOTION_MIN_REMOVABLE_BYTES (1)`
//!   removable non-whitespace bytes, and non-empty motivating friction & removal counterexample.
//!
//! Single-source design: every executable function has exactly one body, annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the exact same safe POD-only Rust
//! code is verified by Verus (`--no-cheating`) and compiled by `rustc` for bare-metal
//! targets with zero code duplication, zero raw pointers, zero `unsafe`, zero proof
//! bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Minimum disjoint copy count required for reflective store-node promotion (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROMOTION_MIN_COPIES: u64 = 2u64;

/// Maximum permitted post-promotion stack frame bound in bytes (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROMOTION_MAX_STACK_BYTES: u64 = 4096u64;

/// Minimum estimated removable non-whitespace bytes required for `$ why` provenance (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROMOTION_MIN_REMOVABLE_BYTES: u64 = 1u64;

/// Closed fail-closed error enum for reflective dependency-cut ablation, subtractive
/// store-node promotion gain, and `$ why` provenance verification checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreReflectiveError {
    ZeroSpecDigest,
    ZeroReceiptDigest,
    ZeroCalleeDigest,
    IrrelevantAblationCacheMiss,
    IrrelevantAblationLeanNotStripped,
    IrrelevantAblationOutputDiverged,
    RequiredDepTamperNotRejected,
    RequiredDepMissingNotRejected,
    NotStrictlySubtractive,
    DifferentialParityFailed,
    CtLevelDowngraded,
    StackBoundExceeded,
    InsufficientCopies,
    MissingWhyEvidence,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_dependency_cut_ablation`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::reflective_promotion_core::VerifiedDepCutAblationWitness;
/// let _forged = VerifiedDepCutAblationWitness {
///     spec_nonzero: true,
///     receipt_nonzero: true,
///     irrelevant_cache_hit: true,
///     irrelevant_lean_stripped: true,
///     irrelevant_output_eq: true,
///     required_tamper_rejected: true,
///     required_missing_rejected: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::reflective_promotion_core::VerifiedDepCutAblationWitness;
/// let _forged_failed_ablation = VerifiedDepCutAblationWitness {
///     spec_nonzero: true,
///     receipt_nonzero: true,
///     irrelevant_cache_hit: false,
///     irrelevant_lean_stripped: false,
///     irrelevant_output_eq: false,
///     required_tamper_rejected: false,
///     required_missing_rejected: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDepCutAblationWitness {
    spec_nonzero: bool,
    receipt_nonzero: bool,
    irrelevant_cache_hit: bool,
    irrelevant_lean_stripped: bool,
    irrelevant_output_eq: bool,
    required_tamper_rejected: bool,
    required_missing_rejected: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedDepCutAblationWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dep_cut_witness_spec_nonzero(*self))
    )]
    pub const fn spec_nonzero(&self) -> bool {
        self.spec_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dep_cut_witness_receipt_nonzero(*self))
    )]
    pub const fn receipt_nonzero(&self) -> bool {
        self.receipt_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dep_cut_witness_irrelevant_cache_hit(*self))
    )]
    pub const fn irrelevant_cache_hit(&self) -> bool {
        self.irrelevant_cache_hit
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dep_cut_witness_irrelevant_lean_stripped(*self))
    )]
    pub const fn irrelevant_lean_stripped(&self) -> bool {
        self.irrelevant_lean_stripped
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dep_cut_witness_irrelevant_output_eq(*self))
    )]
    pub const fn irrelevant_output_eq(&self) -> bool {
        self.irrelevant_output_eq
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dep_cut_witness_required_tamper_rejected(*self))
    )]
    pub const fn required_tamper_rejected(&self) -> bool {
        self.required_tamper_rejected
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dep_cut_witness_required_missing_rejected(*self))
    )]
    pub const fn required_missing_rejected(&self) -> bool {
        self.required_missing_rejected
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_reflective_promotion_gain`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::reflective_promotion_core::VerifiedPromotionGainWitness;
/// let _forged = VerifiedPromotionGainWitness {
///     original_non_ws_bytes: 512,
///     promoted_non_ws_bytes: 384,
///     saved_non_ws_bytes: 128,
///     ct_level_before: 2,
///     ct_level_after: 2,
///     stack_after_bytes: 256,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::reflective_promotion_core::VerifiedPromotionGainWitness;
/// let _forged_bloat = VerifiedPromotionGainWitness {
///     original_non_ws_bytes: 256,
///     promoted_non_ws_bytes: 512,
///     saved_non_ws_bytes: 0,
///     ct_level_before: 3,
///     ct_level_after: 1,
///     stack_after_bytes: 8192,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedPromotionGainWitness {
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
    saved_non_ws_bytes: u64,
    ct_level_before: u8,
    ct_level_after: u8,
    stack_after_bytes: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedPromotionGainWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_promotion_witness_original_bytes(*self))
    )]
    pub const fn original_non_ws_bytes(&self) -> u64 {
        self.original_non_ws_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_promotion_witness_promoted_bytes(*self))
    )]
    pub const fn promoted_non_ws_bytes(&self) -> u64 {
        self.promoted_non_ws_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_promotion_witness_saved_bytes(*self))
    )]
    pub const fn saved_non_ws_bytes(&self) -> u64 {
        self.saved_non_ws_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_promotion_witness_ct_level_before(*self))
    )]
    pub const fn ct_level_before(&self) -> u8 {
        self.ct_level_before
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_promotion_witness_ct_level_after(*self))
    )]
    pub const fn ct_level_after(&self) -> u8 {
        self.ct_level_after
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_promotion_witness_stack_after_bytes(*self))
    )]
    pub const fn stack_after_bytes(&self) -> u64 {
        self.stack_after_bytes
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_why_provenance_record`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::reflective_promotion_core::VerifiedWhyProvenanceWitness;
/// let _forged = VerifiedWhyProvenanceWitness {
///     copies: 2,
///     est_removable_non_ws_bytes: 160,
///     has_motivating_friction: true,
///     has_counterexample_if_removed: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::reflective_promotion_core::VerifiedWhyProvenanceWitness;
/// let _forged_empty = VerifiedWhyProvenanceWitness {
///     copies: 1,
///     est_removable_non_ws_bytes: 0,
///     has_motivating_friction: false,
///     has_counterexample_if_removed: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWhyProvenanceWitness {
    copies: u64,
    est_removable_non_ws_bytes: u64,
    has_motivating_friction: bool,
    has_counterexample_if_removed: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWhyProvenanceWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_why_witness_copies(*self))
    )]
    pub const fn copies(&self) -> u64 {
        self.copies
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_why_witness_est_removable_bytes(*self))
    )]
    pub const fn est_removable_non_ws_bytes(&self) -> u64 {
        self.est_removable_non_ws_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_why_witness_has_motivating_friction(*self))
    )]
    pub const fn has_motivating_friction(&self) -> bool {
        self.has_motivating_friction
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_why_witness_has_counterexample_if_removed(*self))
    )]
    pub const fn has_counterexample_if_removed(&self) -> bool {
        self.has_counterexample_if_removed
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_dep_cut_witness_spec_nonzero(w: VerifiedDepCutAblationWitness) -> bool {
    w.spec_nonzero
}

pub closed spec fn spec_dep_cut_witness_receipt_nonzero(w: VerifiedDepCutAblationWitness) -> bool {
    w.receipt_nonzero
}

pub closed spec fn spec_dep_cut_witness_irrelevant_cache_hit(
    w: VerifiedDepCutAblationWitness,
) -> bool {
    w.irrelevant_cache_hit
}

pub closed spec fn spec_dep_cut_witness_irrelevant_lean_stripped(
    w: VerifiedDepCutAblationWitness,
) -> bool {
    w.irrelevant_lean_stripped
}

pub closed spec fn spec_dep_cut_witness_irrelevant_output_eq(
    w: VerifiedDepCutAblationWitness,
) -> bool {
    w.irrelevant_output_eq
}

pub closed spec fn spec_dep_cut_witness_required_tamper_rejected(
    w: VerifiedDepCutAblationWitness,
) -> bool {
    w.required_tamper_rejected
}

pub closed spec fn spec_dep_cut_witness_required_missing_rejected(
    w: VerifiedDepCutAblationWitness,
) -> bool {
    w.required_missing_rejected
}

pub closed spec fn spec_promotion_witness_original_bytes(w: VerifiedPromotionGainWitness) -> u64 {
    w.original_non_ws_bytes
}

pub closed spec fn spec_promotion_witness_promoted_bytes(w: VerifiedPromotionGainWitness) -> u64 {
    w.promoted_non_ws_bytes
}

pub closed spec fn spec_promotion_witness_saved_bytes(w: VerifiedPromotionGainWitness) -> u64 {
    w.saved_non_ws_bytes
}

pub closed spec fn spec_promotion_witness_ct_level_before(w: VerifiedPromotionGainWitness) -> u8 {
    w.ct_level_before
}

pub closed spec fn spec_promotion_witness_ct_level_after(w: VerifiedPromotionGainWitness) -> u8 {
    w.ct_level_after
}

pub closed spec fn spec_promotion_witness_stack_after_bytes(w: VerifiedPromotionGainWitness) -> u64 {
    w.stack_after_bytes
}

pub closed spec fn spec_why_witness_copies(w: VerifiedWhyProvenanceWitness) -> u64 {
    w.copies
}

pub closed spec fn spec_why_witness_est_removable_bytes(w: VerifiedWhyProvenanceWitness) -> u64 {
    w.est_removable_non_ws_bytes
}

pub closed spec fn spec_why_witness_has_motivating_friction(w: VerifiedWhyProvenanceWitness) -> bool {
    w.has_motivating_friction
}

pub closed spec fn spec_why_witness_has_counterexample_if_removed(
    w: VerifiedWhyProvenanceWitness,
) -> bool {
    w.has_counterexample_if_removed
}

/// Non-zero predicate across the spec and receipt digests of a dependency-cut ablation receipt.
pub open spec fn spec_dep_cut_digests_nonzero(spec_nonzero: bool, receipt_nonzero: bool) -> bool {
    spec_nonzero && receipt_nonzero
}

/// Irrelevant-input ablation isolation predicate: warm CAS hit, Lean stripped, and bit-identical output.
pub open spec fn spec_dep_cut_irrelevant_isolated(
    irrelevant_cache_hit: bool,
    irrelevant_lean_stripped: bool,
    irrelevant_output_eq: bool,
) -> bool {
    irrelevant_cache_hit && irrelevant_lean_stripped && irrelevant_output_eq
}

/// Required-dependency fail-closed enforcement predicate: both tamper and removal are rejected.
pub open spec fn spec_dep_cut_required_enforced(
    required_tamper_rejected: bool,
    required_missing_rejected: bool,
) -> bool {
    required_tamper_rejected && required_missing_rejected
}

/// Complete dependency-cut ablation validity predicate.
pub open spec fn spec_dep_cut_ablation_valid(
    spec_nonzero: bool,
    receipt_nonzero: bool,
    irrelevant_cache_hit: bool,
    irrelevant_lean_stripped: bool,
    irrelevant_output_eq: bool,
    required_tamper_rejected: bool,
    required_missing_rejected: bool,
) -> bool {
    spec_dep_cut_digests_nonzero(spec_nonzero, receipt_nonzero)
        && spec_dep_cut_irrelevant_isolated(
            irrelevant_cache_hit,
            irrelevant_lean_stripped,
            irrelevant_output_eq,
        )
        && spec_dep_cut_required_enforced(required_tamper_rejected, required_missing_rejected)
}

/// Non-zero predicate across all 3 mandatory digests of a reflective store-node promotion gain.
pub open spec fn spec_promotion_digests_nonzero(
    spec_nonzero: bool,
    callee_nonzero: bool,
    receipt_nonzero: bool,
) -> bool {
    spec_nonzero && callee_nonzero && receipt_nonzero
}

/// Strict subtractivity predicate: promoted non-whitespace bytes MUST be strictly less than original.
pub open spec fn spec_promotion_strictly_subtractive(
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
) -> bool {
    promoted_non_ws_bytes < original_non_ws_bytes
}

/// Mathematical byte savings of a store-node promotion (`original - promoted`).
pub open spec fn spec_promotion_saved_bytes(
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
) -> int {
    (original_non_ws_bytes as int) - (promoted_non_ws_bytes as int)
}

/// Non-downgrade constant-time security level predicate (`ct_level_after >= ct_level_before`).
pub open spec fn spec_promotion_ct_non_downgraded(ct_level_before: u8, ct_level_after: u8) -> bool {
    ct_level_after >= ct_level_before
}

/// Post-promotion stack bound predicate (`stack_after_bytes <= PROMOTION_MAX_STACK_BYTES`).
pub open spec fn spec_promotion_stack_within_bound(stack_after_bytes: u64) -> bool {
    stack_after_bytes <= PROMOTION_MAX_STACK_BYTES
}

/// Complete reflective store-node promotion gain validity predicate.
pub open spec fn spec_promotion_gain_valid(
    spec_nonzero: bool,
    callee_nonzero: bool,
    receipt_nonzero: bool,
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
    differential_parity_passed: bool,
    ct_level_before: u8,
    ct_level_after: u8,
    stack_after_bytes: u64,
) -> bool {
    spec_promotion_digests_nonzero(spec_nonzero, callee_nonzero, receipt_nonzero)
        && spec_promotion_strictly_subtractive(original_non_ws_bytes, promoted_non_ws_bytes)
        && differential_parity_passed
        && spec_promotion_ct_non_downgraded(ct_level_before, ct_level_after)
        && spec_promotion_stack_within_bound(stack_after_bytes)
}

/// Non-zero predicate across spec and provenance digests of a `$ why` provenance record.
pub open spec fn spec_why_digests_nonzero(spec_nonzero: bool, provenance_nonzero: bool) -> bool {
    spec_nonzero && provenance_nonzero
}

/// Evidence completeness predicate for a `$ why` provenance record.
pub open spec fn spec_why_evidence_complete(
    has_motivating_friction: bool,
    has_counterexample_if_removed: bool,
) -> bool {
    has_motivating_friction && has_counterexample_if_removed
}

/// Complete `$ why` provenance record validity predicate.
pub open spec fn spec_why_provenance_valid(
    spec_nonzero: bool,
    provenance_nonzero: bool,
    copies: u64,
    est_removable_non_ws_bytes: u64,
    has_motivating_friction: bool,
    has_counterexample_if_removed: bool,
) -> bool {
    spec_why_digests_nonzero(spec_nonzero, provenance_nonzero)
        && copies >= PROMOTION_MIN_COPIES
        && est_removable_non_ws_bytes >= PROMOTION_MIN_REMOVABLE_BYTES
        && spec_why_evidence_complete(has_motivating_friction, has_counterexample_if_removed)
}

/// Universal refutation: if EITHER the spec digest or receipt digest is zero,
/// [`spec_dep_cut_ablation_valid`] NEVER holds and [`VerifiedDepCutAblationWitness`] can NEVER be minted.
pub proof fn lemma_dep_cut_zero_digest_rejected(
    spec_nonzero: bool,
    receipt_nonzero: bool,
    irrelevant_cache_hit: bool,
    irrelevant_lean_stripped: bool,
    irrelevant_output_eq: bool,
    required_tamper_rejected: bool,
    required_missing_rejected: bool,
)
    requires
        !spec_nonzero || !receipt_nonzero,
    ensures
        !spec_dep_cut_digests_nonzero(spec_nonzero, receipt_nonzero),
        !spec_dep_cut_ablation_valid(
            spec_nonzero,
            receipt_nonzero,
            irrelevant_cache_hit,
            irrelevant_lean_stripped,
            irrelevant_output_eq,
            required_tamper_rejected,
            required_missing_rejected,
        ),
{
}

/// Universal refutation: if ANY irrelevant-input ablation check fails (cache miss, Lean not
/// stripped, or output divergence), [`spec_dep_cut_ablation_valid`] NEVER holds and
/// [`VerifiedDepCutAblationWitness`] can NEVER be minted.
pub proof fn lemma_dep_cut_irrelevant_input_failure_rejected(
    spec_nonzero: bool,
    receipt_nonzero: bool,
    irrelevant_cache_hit: bool,
    irrelevant_lean_stripped: bool,
    irrelevant_output_eq: bool,
    required_tamper_rejected: bool,
    required_missing_rejected: bool,
)
    requires
        !irrelevant_cache_hit || !irrelevant_lean_stripped || !irrelevant_output_eq,
    ensures
        !spec_dep_cut_irrelevant_isolated(
            irrelevant_cache_hit,
            irrelevant_lean_stripped,
            irrelevant_output_eq,
        ),
        !spec_dep_cut_ablation_valid(
            spec_nonzero,
            receipt_nonzero,
            irrelevant_cache_hit,
            irrelevant_lean_stripped,
            irrelevant_output_eq,
            required_tamper_rejected,
            required_missing_rejected,
        ),
{
}

/// Universal refutation: if EITHER required-dependency check fails (tamper not rejected or
/// missing dependency not rejected), [`spec_dep_cut_ablation_valid`] NEVER holds and
/// [`VerifiedDepCutAblationWitness`] can NEVER be minted.
pub proof fn lemma_dep_cut_required_dep_failure_rejected(
    spec_nonzero: bool,
    receipt_nonzero: bool,
    irrelevant_cache_hit: bool,
    irrelevant_lean_stripped: bool,
    irrelevant_output_eq: bool,
    required_tamper_rejected: bool,
    required_missing_rejected: bool,
)
    requires
        !required_tamper_rejected || !required_missing_rejected,
    ensures
        !spec_dep_cut_required_enforced(required_tamper_rejected, required_missing_rejected),
        !spec_dep_cut_ablation_valid(
            spec_nonzero,
            receipt_nonzero,
            irrelevant_cache_hit,
            irrelevant_lean_stripped,
            irrelevant_output_eq,
            required_tamper_rejected,
            required_missing_rejected,
        ),
{
}

/// Soundness extraction: a valid dependency-cut ablation guarantees all 7 invariants hold simultaneously.
pub proof fn lemma_dep_cut_ablation_valid_implies_all_seven_invariants(
    spec_nonzero: bool,
    receipt_nonzero: bool,
    irrelevant_cache_hit: bool,
    irrelevant_lean_stripped: bool,
    irrelevant_output_eq: bool,
    required_tamper_rejected: bool,
    required_missing_rejected: bool,
)
    requires
        spec_dep_cut_ablation_valid(
            spec_nonzero,
            receipt_nonzero,
            irrelevant_cache_hit,
            irrelevant_lean_stripped,
            irrelevant_output_eq,
            required_tamper_rejected,
            required_missing_rejected,
        ),
    ensures
        spec_nonzero,
        receipt_nonzero,
        irrelevant_cache_hit,
        irrelevant_lean_stripped,
        irrelevant_output_eq,
        required_tamper_rejected,
        required_missing_rejected,
{
}

/// Universal refutation: if ANY of the 3 mandatory promotion digests (`spec`, `callee`, `receipt`)
/// is zero, [`spec_promotion_gain_valid`] NEVER holds and [`VerifiedPromotionGainWitness`]
/// can NEVER be minted.
pub proof fn lemma_promotion_zero_digest_rejected(
    spec_nonzero: bool,
    callee_nonzero: bool,
    receipt_nonzero: bool,
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
    differential_parity_passed: bool,
    ct_level_before: u8,
    ct_level_after: u8,
    stack_after_bytes: u64,
)
    requires
        !spec_nonzero || !callee_nonzero || !receipt_nonzero,
    ensures
        !spec_promotion_digests_nonzero(spec_nonzero, callee_nonzero, receipt_nonzero),
        !spec_promotion_gain_valid(
            spec_nonzero,
            callee_nonzero,
            receipt_nonzero,
            original_non_ws_bytes,
            promoted_non_ws_bytes,
            differential_parity_passed,
            ct_level_before,
            ct_level_after,
            stack_after_bytes,
        ),
{
}

/// Universal refutation: any byte bloat or zero-gain promotion
/// (`promoted_non_ws_bytes >= original_non_ws_bytes`) NEVER satisfies [`spec_promotion_gain_valid`]
/// and can NEVER mint [`VerifiedPromotionGainWitness`].
pub proof fn lemma_promotion_byte_bloat_rejected(
    spec_nonzero: bool,
    callee_nonzero: bool,
    receipt_nonzero: bool,
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
    differential_parity_passed: bool,
    ct_level_before: u8,
    ct_level_after: u8,
    stack_after_bytes: u64,
)
    requires
        promoted_non_ws_bytes >= original_non_ws_bytes,
    ensures
        !spec_promotion_strictly_subtractive(original_non_ws_bytes, promoted_non_ws_bytes),
        spec_promotion_saved_bytes(original_non_ws_bytes, promoted_non_ws_bytes) <= 0,
        !spec_promotion_gain_valid(
            spec_nonzero,
            callee_nonzero,
            receipt_nonzero,
            original_non_ws_bytes,
            promoted_non_ws_bytes,
            differential_parity_passed,
            ct_level_before,
            ct_level_after,
            stack_after_bytes,
        ),
{
}

/// Universal refutation: any failed differential parity check (`!differential_parity_passed`)
/// NEVER satisfies [`spec_promotion_gain_valid`] and can NEVER mint [`VerifiedPromotionGainWitness`].
pub proof fn lemma_promotion_differential_parity_failed_rejected(
    spec_nonzero: bool,
    callee_nonzero: bool,
    receipt_nonzero: bool,
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
    differential_parity_passed: bool,
    ct_level_before: u8,
    ct_level_after: u8,
    stack_after_bytes: u64,
)
    requires
        !differential_parity_passed,
    ensures
        !spec_promotion_gain_valid(
            spec_nonzero,
            callee_nonzero,
            receipt_nonzero,
            original_non_ws_bytes,
            promoted_non_ws_bytes,
            differential_parity_passed,
            ct_level_before,
            ct_level_after,
            stack_after_bytes,
        ),
{
}

/// Universal refutation: any constant-time security level downgrade (`ct_level_after < ct_level_before`)
/// NEVER satisfies [`spec_promotion_gain_valid`] and can NEVER mint [`VerifiedPromotionGainWitness`].
pub proof fn lemma_promotion_ct_downgrade_rejected(
    spec_nonzero: bool,
    callee_nonzero: bool,
    receipt_nonzero: bool,
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
    differential_parity_passed: bool,
    ct_level_before: u8,
    ct_level_after: u8,
    stack_after_bytes: u64,
)
    requires
        ct_level_after < ct_level_before,
    ensures
        !spec_promotion_ct_non_downgraded(ct_level_before, ct_level_after),
        !spec_promotion_gain_valid(
            spec_nonzero,
            callee_nonzero,
            receipt_nonzero,
            original_non_ws_bytes,
            promoted_non_ws_bytes,
            differential_parity_passed,
            ct_level_before,
            ct_level_after,
            stack_after_bytes,
        ),
{
}

/// Universal refutation: any post-promotion stack overflow (`stack_after_bytes > PROMOTION_MAX_STACK_BYTES`)
/// NEVER satisfies [`spec_promotion_gain_valid`] and can NEVER mint [`VerifiedPromotionGainWitness`].
pub proof fn lemma_promotion_stack_overflow_rejected(
    spec_nonzero: bool,
    callee_nonzero: bool,
    receipt_nonzero: bool,
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
    differential_parity_passed: bool,
    ct_level_before: u8,
    ct_level_after: u8,
    stack_after_bytes: u64,
)
    requires
        stack_after_bytes > PROMOTION_MAX_STACK_BYTES,
    ensures
        !spec_promotion_stack_within_bound(stack_after_bytes),
        !spec_promotion_gain_valid(
            spec_nonzero,
            callee_nonzero,
            receipt_nonzero,
            original_non_ws_bytes,
            promoted_non_ws_bytes,
            differential_parity_passed,
            ct_level_before,
            ct_level_after,
            stack_after_bytes,
        ),
{
}

/// Soundness extraction: a valid promotion gain guarantees exact positive savings without underflow,
/// passing differential parity, non-downgraded CT level, and bounded stack usage simultaneously.
pub proof fn lemma_promotion_gain_valid_implies_exact_savings_and_bounds(
    spec_nonzero: bool,
    callee_nonzero: bool,
    receipt_nonzero: bool,
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
    differential_parity_passed: bool,
    ct_level_before: u8,
    ct_level_after: u8,
    stack_after_bytes: u64,
)
    requires
        spec_promotion_gain_valid(
            spec_nonzero,
            callee_nonzero,
            receipt_nonzero,
            original_non_ws_bytes,
            promoted_non_ws_bytes,
            differential_parity_passed,
            ct_level_before,
            ct_level_after,
            stack_after_bytes,
        ),
    ensures
        spec_nonzero,
        callee_nonzero,
        receipt_nonzero,
        promoted_non_ws_bytes < original_non_ws_bytes,
        spec_promotion_saved_bytes(original_non_ws_bytes, promoted_non_ws_bytes) >= 1,
        (promoted_non_ws_bytes as int)
            + spec_promotion_saved_bytes(original_non_ws_bytes, promoted_non_ws_bytes)
            == (original_non_ws_bytes as int),
        differential_parity_passed,
        ct_level_after >= ct_level_before,
        stack_after_bytes <= PROMOTION_MAX_STACK_BYTES,
{
}

/// Universal refutation: if EITHER the spec digest or provenance digest is zero,
/// [`spec_why_provenance_valid`] NEVER holds and [`VerifiedWhyProvenanceWitness`] can NEVER be minted.
pub proof fn lemma_why_zero_digest_rejected(
    spec_nonzero: bool,
    provenance_nonzero: bool,
    copies: u64,
    est_removable_non_ws_bytes: u64,
    has_motivating_friction: bool,
    has_counterexample_if_removed: bool,
)
    requires
        !spec_nonzero || !provenance_nonzero,
    ensures
        !spec_why_digests_nonzero(spec_nonzero, provenance_nonzero),
        !spec_why_provenance_valid(
            spec_nonzero,
            provenance_nonzero,
            copies,
            est_removable_non_ws_bytes,
            has_motivating_friction,
            has_counterexample_if_removed,
        ),
{
}

/// Universal refutation: any candidate with `copies < PROMOTION_MIN_COPIES (2)` NEVER satisfies
/// [`spec_why_provenance_valid`] and can NEVER mint [`VerifiedWhyProvenanceWitness`].
pub proof fn lemma_why_insufficient_copies_rejected(
    spec_nonzero: bool,
    provenance_nonzero: bool,
    copies: u64,
    est_removable_non_ws_bytes: u64,
    has_motivating_friction: bool,
    has_counterexample_if_removed: bool,
)
    requires
        copies < PROMOTION_MIN_COPIES,
    ensures
        !spec_why_provenance_valid(
            spec_nonzero,
            provenance_nonzero,
            copies,
            est_removable_non_ws_bytes,
            has_motivating_friction,
            has_counterexample_if_removed,
        ),
{
}

/// Universal refutation: any candidate with `est_removable_non_ws_bytes < PROMOTION_MIN_REMOVABLE_BYTES (1)`
/// NEVER satisfies [`spec_why_provenance_valid`] and can NEVER mint [`VerifiedWhyProvenanceWitness`].
pub proof fn lemma_why_non_subtractive_bytes_rejected(
    spec_nonzero: bool,
    provenance_nonzero: bool,
    copies: u64,
    est_removable_non_ws_bytes: u64,
    has_motivating_friction: bool,
    has_counterexample_if_removed: bool,
)
    requires
        est_removable_non_ws_bytes < PROMOTION_MIN_REMOVABLE_BYTES,
    ensures
        !spec_why_provenance_valid(
            spec_nonzero,
            provenance_nonzero,
            copies,
            est_removable_non_ws_bytes,
            has_motivating_friction,
            has_counterexample_if_removed,
        ),
{
}

/// Universal refutation: if EITHER motivating friction or removal counterexample is missing,
/// [`spec_why_provenance_valid`] NEVER holds and [`VerifiedWhyProvenanceWitness`] can NEVER be minted.
pub proof fn lemma_why_missing_evidence_rejected(
    spec_nonzero: bool,
    provenance_nonzero: bool,
    copies: u64,
    est_removable_non_ws_bytes: u64,
    has_motivating_friction: bool,
    has_counterexample_if_removed: bool,
)
    requires
        !has_motivating_friction || !has_counterexample_if_removed,
    ensures
        !spec_why_evidence_complete(has_motivating_friction, has_counterexample_if_removed),
        !spec_why_provenance_valid(
            spec_nonzero,
            provenance_nonzero,
            copies,
            est_removable_non_ws_bytes,
            has_motivating_friction,
            has_counterexample_if_removed,
        ),
{
}

/// Soundness extraction: a valid `$ why` provenance record guarantees non-zero digests,
/// `copies >= 2`, `est_removable_non_ws_bytes >= 1`, and complete motivating friction & counterexample.
pub proof fn lemma_why_provenance_valid_implies_all_six_invariants(
    spec_nonzero: bool,
    provenance_nonzero: bool,
    copies: u64,
    est_removable_non_ws_bytes: u64,
    has_motivating_friction: bool,
    has_counterexample_if_removed: bool,
)
    requires
        spec_why_provenance_valid(
            spec_nonzero,
            provenance_nonzero,
            copies,
            est_removable_non_ws_bytes,
            has_motivating_friction,
            has_counterexample_if_removed,
        ),
    ensures
        spec_nonzero,
        provenance_nonzero,
        copies >= PROMOTION_MIN_COPIES,
        est_removable_non_ws_bytes >= PROMOTION_MIN_REMOVABLE_BYTES,
        has_motivating_friction,
        has_counterexample_if_removed,
{
}

} // verus!

/// Verus-verified dependency-cut ablation receipt validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedDepCutAblationWitness)` is returned IFF:
/// 1. Both `spec_nonzero` and `receipt_nonzero` hold,
/// 2. Irrelevant-input ablation hits warm CAS, strips Lean, and preserves bit-identical output, AND
/// 3. Required-dependency tamper and removal are both rejected fail-closed.
///
/// Fails closed with the exact deterministic [`CoreReflectiveError`] variant for the first
/// violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_dep_cut_ablation_valid(
                spec_nonzero,
                receipt_nonzero,
                irrelevant_cache_hit,
                irrelevant_lean_stripped,
                irrelevant_output_eq,
                required_tamper_rejected,
                required_missing_rejected,
            ),
            match res {
                Ok(w) => {
                    spec_dep_cut_ablation_valid(
                        spec_nonzero,
                        receipt_nonzero,
                        irrelevant_cache_hit,
                        irrelevant_lean_stripped,
                        irrelevant_output_eq,
                        required_tamper_rejected,
                        required_missing_rejected,
                    )
                        && spec_dep_cut_witness_spec_nonzero(w)
                        && spec_dep_cut_witness_receipt_nonzero(w)
                        && spec_dep_cut_witness_irrelevant_cache_hit(w)
                        && spec_dep_cut_witness_irrelevant_lean_stripped(w)
                        && spec_dep_cut_witness_irrelevant_output_eq(w)
                        && spec_dep_cut_witness_required_tamper_rejected(w)
                        && spec_dep_cut_witness_required_missing_rejected(w)
                },
                Err(err) => {
                    !spec_dep_cut_ablation_valid(
                        spec_nonzero,
                        receipt_nonzero,
                        irrelevant_cache_hit,
                        irrelevant_lean_stripped,
                        irrelevant_output_eq,
                        required_tamper_rejected,
                        required_missing_rejected,
                    )
                        && (
                            (err == CoreReflectiveError::ZeroSpecDigest && !spec_nonzero)
                            || (err == CoreReflectiveError::ZeroReceiptDigest
                                && spec_nonzero
                                && !receipt_nonzero)
                            || (err == CoreReflectiveError::IrrelevantAblationCacheMiss
                                && spec_nonzero
                                && receipt_nonzero
                                && !irrelevant_cache_hit)
                            || (err == CoreReflectiveError::IrrelevantAblationLeanNotStripped
                                && spec_nonzero
                                && receipt_nonzero
                                && irrelevant_cache_hit
                                && !irrelevant_lean_stripped)
                            || (err == CoreReflectiveError::IrrelevantAblationOutputDiverged
                                && spec_nonzero
                                && receipt_nonzero
                                && irrelevant_cache_hit
                                && irrelevant_lean_stripped
                                && !irrelevant_output_eq)
                            || (err == CoreReflectiveError::RequiredDepTamperNotRejected
                                && spec_nonzero
                                && receipt_nonzero
                                && irrelevant_cache_hit
                                && irrelevant_lean_stripped
                                && irrelevant_output_eq
                                && !required_tamper_rejected)
                            || (err == CoreReflectiveError::RequiredDepMissingNotRejected
                                && spec_nonzero
                                && receipt_nonzero
                                && irrelevant_cache_hit
                                && irrelevant_lean_stripped
                                && irrelevant_output_eq
                                && required_tamper_rejected
                                && !required_missing_rejected)
                        )
                },
            },
    )
)]
pub fn verify_dependency_cut_ablation(
    spec_nonzero: bool,
    receipt_nonzero: bool,
    irrelevant_cache_hit: bool,
    irrelevant_lean_stripped: bool,
    irrelevant_output_eq: bool,
    required_tamper_rejected: bool,
    required_missing_rejected: bool,
) -> Result<VerifiedDepCutAblationWitness, CoreReflectiveError> {
    if !spec_nonzero {
        return Err(CoreReflectiveError::ZeroSpecDigest);
    }
    if !receipt_nonzero {
        return Err(CoreReflectiveError::ZeroReceiptDigest);
    }
    if !irrelevant_cache_hit {
        return Err(CoreReflectiveError::IrrelevantAblationCacheMiss);
    }
    if !irrelevant_lean_stripped {
        return Err(CoreReflectiveError::IrrelevantAblationLeanNotStripped);
    }
    if !irrelevant_output_eq {
        return Err(CoreReflectiveError::IrrelevantAblationOutputDiverged);
    }
    if !required_tamper_rejected {
        return Err(CoreReflectiveError::RequiredDepTamperNotRejected);
    }
    if !required_missing_rejected {
        return Err(CoreReflectiveError::RequiredDepMissingNotRejected);
    }
    Ok(VerifiedDepCutAblationWitness {
        spec_nonzero,
        receipt_nonzero,
        irrelevant_cache_hit,
        irrelevant_lean_stripped,
        irrelevant_output_eq,
        required_tamper_rejected,
        required_missing_rejected,
    })
}

/// Verus-verified strictly subtractive reflective store-node promotion gain validator and
/// witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedPromotionGainWitness)` is returned IFF:
/// 1. All 3 digests (`spec`, `callee`, `receipt`) are non-zero,
/// 2. `promoted_non_ws_bytes < original_non_ws_bytes` (computing exact
///    `saved_non_ws_bytes = original_non_ws_bytes - promoted_non_ws_bytes > 0` without underflow),
/// 3. `differential_parity_passed == true`,
/// 4. `ct_level_after >= ct_level_before`, AND
/// 5. `stack_after_bytes <= PROMOTION_MAX_STACK_BYTES (4096)`.
///
/// Fails closed with the exact deterministic [`CoreReflectiveError`] variant for the first
/// violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_promotion_gain_valid(
                spec_nonzero,
                callee_nonzero,
                receipt_nonzero,
                original_non_ws_bytes,
                promoted_non_ws_bytes,
                differential_parity_passed,
                ct_level_before,
                ct_level_after,
                stack_after_bytes,
            ),
            match res {
                Ok(w) => {
                    spec_promotion_gain_valid(
                        spec_nonzero,
                        callee_nonzero,
                        receipt_nonzero,
                        original_non_ws_bytes,
                        promoted_non_ws_bytes,
                        differential_parity_passed,
                        ct_level_before,
                        ct_level_after,
                        stack_after_bytes,
                    )
                        && spec_promotion_witness_original_bytes(w) == original_non_ws_bytes
                        && spec_promotion_witness_promoted_bytes(w) == promoted_non_ws_bytes
                        && (spec_promotion_witness_saved_bytes(w) as int)
                            == spec_promotion_saved_bytes(
                                original_non_ws_bytes,
                                promoted_non_ws_bytes,
                            )
                        && spec_promotion_witness_saved_bytes(w) > 0u64
                        && (spec_promotion_witness_promoted_bytes(w) as int)
                            + (spec_promotion_witness_saved_bytes(w) as int)
                            == (spec_promotion_witness_original_bytes(w) as int)
                        && spec_promotion_witness_ct_level_before(w) == ct_level_before
                        && spec_promotion_witness_ct_level_after(w) == ct_level_after
                        && spec_promotion_witness_ct_level_after(w)
                            >= spec_promotion_witness_ct_level_before(w)
                        && spec_promotion_witness_stack_after_bytes(w) == stack_after_bytes
                        && spec_promotion_witness_stack_after_bytes(w)
                            <= PROMOTION_MAX_STACK_BYTES
                },
                Err(err) => {
                    !spec_promotion_gain_valid(
                        spec_nonzero,
                        callee_nonzero,
                        receipt_nonzero,
                        original_non_ws_bytes,
                        promoted_non_ws_bytes,
                        differential_parity_passed,
                        ct_level_before,
                        ct_level_after,
                        stack_after_bytes,
                    )
                        && (
                            (err == CoreReflectiveError::ZeroSpecDigest && !spec_nonzero)
                            || (err == CoreReflectiveError::ZeroCalleeDigest
                                && spec_nonzero
                                && !callee_nonzero)
                            || (err == CoreReflectiveError::ZeroReceiptDigest
                                && spec_nonzero
                                && callee_nonzero
                                && !receipt_nonzero)
                            || (err == CoreReflectiveError::NotStrictlySubtractive
                                && spec_promotion_digests_nonzero(
                                    spec_nonzero,
                                    callee_nonzero,
                                    receipt_nonzero,
                                )
                                && promoted_non_ws_bytes >= original_non_ws_bytes)
                            || (err == CoreReflectiveError::DifferentialParityFailed
                                && spec_promotion_digests_nonzero(
                                    spec_nonzero,
                                    callee_nonzero,
                                    receipt_nonzero,
                                )
                                && spec_promotion_strictly_subtractive(
                                    original_non_ws_bytes,
                                    promoted_non_ws_bytes,
                                )
                                && !differential_parity_passed)
                            || (err == CoreReflectiveError::CtLevelDowngraded
                                && spec_promotion_digests_nonzero(
                                    spec_nonzero,
                                    callee_nonzero,
                                    receipt_nonzero,
                                )
                                && spec_promotion_strictly_subtractive(
                                    original_non_ws_bytes,
                                    promoted_non_ws_bytes,
                                )
                                && differential_parity_passed
                                && ct_level_after < ct_level_before)
                            || (err == CoreReflectiveError::StackBoundExceeded
                                && spec_promotion_digests_nonzero(
                                    spec_nonzero,
                                    callee_nonzero,
                                    receipt_nonzero,
                                )
                                && spec_promotion_strictly_subtractive(
                                    original_non_ws_bytes,
                                    promoted_non_ws_bytes,
                                )
                                && differential_parity_passed
                                && spec_promotion_ct_non_downgraded(
                                    ct_level_before,
                                    ct_level_after,
                                )
                                && stack_after_bytes > PROMOTION_MAX_STACK_BYTES)
                        )
                },
            },
    )
)]
pub fn verify_reflective_promotion_gain(
    spec_nonzero: bool,
    callee_nonzero: bool,
    receipt_nonzero: bool,
    original_non_ws_bytes: u64,
    promoted_non_ws_bytes: u64,
    differential_parity_passed: bool,
    ct_level_before: u8,
    ct_level_after: u8,
    stack_after_bytes: u64,
) -> Result<VerifiedPromotionGainWitness, CoreReflectiveError> {
    if !spec_nonzero {
        return Err(CoreReflectiveError::ZeroSpecDigest);
    }
    if !callee_nonzero {
        return Err(CoreReflectiveError::ZeroCalleeDigest);
    }
    if !receipt_nonzero {
        return Err(CoreReflectiveError::ZeroReceiptDigest);
    }
    if promoted_non_ws_bytes >= original_non_ws_bytes {
        return Err(CoreReflectiveError::NotStrictlySubtractive);
    }
    let saved_non_ws_bytes: u64 = original_non_ws_bytes - promoted_non_ws_bytes;
    if !differential_parity_passed {
        return Err(CoreReflectiveError::DifferentialParityFailed);
    }
    if ct_level_after < ct_level_before {
        return Err(CoreReflectiveError::CtLevelDowngraded);
    }
    if stack_after_bytes > PROMOTION_MAX_STACK_BYTES {
        return Err(CoreReflectiveError::StackBoundExceeded);
    }
    Ok(VerifiedPromotionGainWitness {
        original_non_ws_bytes,
        promoted_non_ws_bytes,
        saved_non_ws_bytes,
        ct_level_before,
        ct_level_after,
        stack_after_bytes,
    })
}

/// Verus-verified `$ why` provenance record validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedWhyProvenanceWitness)` is returned IFF:
/// 1. Both `spec_nonzero` and `provenance_nonzero` hold,
/// 2. `copies >= PROMOTION_MIN_COPIES (2)`,
/// 3. `est_removable_non_ws_bytes >= PROMOTION_MIN_REMOVABLE_BYTES (1)`, AND
/// 4. Both `has_motivating_friction` and `has_counterexample_if_removed` hold.
///
/// Fails closed with the exact deterministic [`CoreReflectiveError`] variant for the first
/// violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_why_provenance_valid(
                spec_nonzero,
                provenance_nonzero,
                copies,
                est_removable_non_ws_bytes,
                has_motivating_friction,
                has_counterexample_if_removed,
            ),
            match res {
                Ok(w) => {
                    spec_why_provenance_valid(
                        spec_nonzero,
                        provenance_nonzero,
                        copies,
                        est_removable_non_ws_bytes,
                        has_motivating_friction,
                        has_counterexample_if_removed,
                    )
                        && spec_why_witness_copies(w) == copies
                        && spec_why_witness_copies(w) >= PROMOTION_MIN_COPIES
                        && spec_why_witness_est_removable_bytes(w) == est_removable_non_ws_bytes
                        && spec_why_witness_est_removable_bytes(w)
                            >= PROMOTION_MIN_REMOVABLE_BYTES
                        && spec_why_witness_has_motivating_friction(w)
                        && spec_why_witness_has_counterexample_if_removed(w)
                },
                Err(err) => {
                    !spec_why_provenance_valid(
                        spec_nonzero,
                        provenance_nonzero,
                        copies,
                        est_removable_non_ws_bytes,
                        has_motivating_friction,
                        has_counterexample_if_removed,
                    )
                        && (
                            (err == CoreReflectiveError::ZeroSpecDigest && !spec_nonzero)
                            || (err == CoreReflectiveError::ZeroReceiptDigest
                                && spec_nonzero
                                && !provenance_nonzero)
                            || (err == CoreReflectiveError::InsufficientCopies
                                && spec_why_digests_nonzero(spec_nonzero, provenance_nonzero)
                                && copies < PROMOTION_MIN_COPIES)
                            || (err == CoreReflectiveError::NotStrictlySubtractive
                                && spec_why_digests_nonzero(spec_nonzero, provenance_nonzero)
                                && copies >= PROMOTION_MIN_COPIES
                                && est_removable_non_ws_bytes < PROMOTION_MIN_REMOVABLE_BYTES)
                            || (err == CoreReflectiveError::MissingWhyEvidence
                                && spec_why_digests_nonzero(spec_nonzero, provenance_nonzero)
                                && copies >= PROMOTION_MIN_COPIES
                                && est_removable_non_ws_bytes >= PROMOTION_MIN_REMOVABLE_BYTES
                                && (!has_motivating_friction || !has_counterexample_if_removed))
                        )
                },
            },
    )
)]
pub fn verify_why_provenance_record(
    spec_nonzero: bool,
    provenance_nonzero: bool,
    copies: u64,
    est_removable_non_ws_bytes: u64,
    has_motivating_friction: bool,
    has_counterexample_if_removed: bool,
) -> Result<VerifiedWhyProvenanceWitness, CoreReflectiveError> {
    if !spec_nonzero {
        return Err(CoreReflectiveError::ZeroSpecDigest);
    }
    if !provenance_nonzero {
        return Err(CoreReflectiveError::ZeroReceiptDigest);
    }
    if copies < PROMOTION_MIN_COPIES {
        return Err(CoreReflectiveError::InsufficientCopies);
    }
    if est_removable_non_ws_bytes < PROMOTION_MIN_REMOVABLE_BYTES {
        return Err(CoreReflectiveError::NotStrictlySubtractive);
    }
    if !has_motivating_friction || !has_counterexample_if_removed {
        return Err(CoreReflectiveError::MissingWhyEvidence);
    }
    Ok(VerifiedWhyProvenanceWitness {
        copies,
        est_removable_non_ws_bytes,
        has_motivating_friction,
        has_counterexample_if_removed,
    })
}
