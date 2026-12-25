//! Verus-verified `#![no_std]` Option B Custody Chain, Monotonic Verification-Depth Ordering,
//! Consumer-Generated Statement-Authority Policy, Bounded `con-ron --jobs` Validation,
//! and Non-Forgeable Witness Core.
//!
//! Shifts Option B custody and admission invariants left into Verus SMT proofs:
//! - Monotonic verification depth ordering (`StatementChecked(1) < CompilationVerified(2) <
//!   SpecVerified(3)`), rejecting any depth regression or unknown rank fail-closed.
//! - Consumer-generated statement authority policy: whenever `require_consumer == true`,
//!   `LegacyCallerSupplied` (`is_consumer_generated == false`) is unconditionally rejected.
//! - Bounded `con-ron --verified --jobs=<N>` concurrency: `1 <= jobs <= 8` (`CON_RON_JOBS_MIN = 1`,
//!   `CON_RON_JOBS_MAX = 8`), rejecting `0` or `> 8` fail-closed.
//! - Complete 6-digest + 2-pin Option B custody chain (`artifact_nonzero`, `claim_nonzero`,
//!   `source_nonzero`, `base_nonzero`, `export_nonzero`, `receipt_nonzero`,
//!   `artifact_matches_expected`, `claim_matches_expected`), rejecting any zero or mismatched
//!   custody link with an explicit closed error variant.
//!
//! Single-source design: every executable function has exactly one body, annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the exact same safe POD-only Rust
//! code is verified by Verus (`--no-cheating`) and compiled by `rustc` for bare-metal
//! targets with zero code duplication, zero raw pointers, zero `unsafe`, zero proof
//! bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Unknown or invalid verification-depth rank sentinel (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CUSTODY_DEPTH_UNKNOWN: u8 = 0u8;

/// Numeric rank for `VerificationDepth::StatementChecked` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CUSTODY_DEPTH_STATEMENT_CHECKED: u8 = 1u8;

/// Numeric rank for `VerificationDepth::CompilationVerified` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CUSTODY_DEPTH_COMPILATION_VERIFIED: u8 = 2u8;

/// Numeric rank for `VerificationDepth::SpecVerified` (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CUSTODY_DEPTH_SPEC_VERIFIED: u8 = 3u8;

/// Minimum permitted `con-ron --verified --jobs` worker count (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CON_RON_JOBS_MIN: u8 = 1u8;

/// Maximum permitted `con-ron --verified --jobs` worker count (`8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CON_RON_JOBS_MAX: u8 = 8u8;

/// Exact number of mandatory non-zero BLAKE3 custody digests in an Option B receipt (`6`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CUSTODY_DIGEST_FIELD_COUNT: usize = 6usize;

/// Closed fail-closed error enum for Option B custody, depth, authority, and `con-ron` jobs checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreCustodyError {
    ZeroArtifactDigest,
    ZeroClaimId,
    ZeroSourceClosure,
    ZeroBaseClosure,
    ZeroExportDigest,
    ZeroReceiptDigest,
    DepthRegression,
    LegacyAuthorityForbidden,
    InvalidConRonJobs,
    ArtifactMismatch,
    ClaimIdMismatch,
}

/// Closed total ordering of Option B verification depths:
/// `StatementChecked(1) < CompilationVerified(2) < SpecVerified(3)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CustodyDepthRank {
    StatementChecked,
    CompilationVerified,
    SpecVerified,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CustodyDepthRank {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_custody_depth_rank_u8(*self)))]
    pub const fn as_u8(&self) -> u8 {
        match *self {
            CustodyDepthRank::StatementChecked => CUSTODY_DEPTH_STATEMENT_CHECKED,
            CustodyDepthRank::CompilationVerified => CUSTODY_DEPTH_COMPILATION_VERIFIED,
            CustodyDepthRank::SpecVerified => CUSTODY_DEPTH_SPEC_VERIFIED,
        }
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_depth_meets_minimum`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_custody_core::VerifiedDepthWitness;
/// let _forged = VerifiedDepthWitness {
///     observed_rank: 3,
///     required_rank: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_custody_core::VerifiedDepthWitness;
/// let _forged_regression = VerifiedDepthWitness {
///     observed_rank: 1,
///     required_rank: 3,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDepthWitness {
    observed_rank: u8,
    required_rank: u8,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedDepthWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_depth_witness_observed_rank(*self)))]
    pub const fn observed_rank(&self) -> u8 {
        self.observed_rank
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_depth_witness_required_rank(*self)))]
    pub const fn required_rank(&self) -> u8 {
        self.required_rank
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_statement_authority_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_custody_core::VerifiedStatementAuthorityWitness;
/// let _forged = VerifiedStatementAuthorityWitness {
///     require_consumer: true,
///     is_consumer_generated: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedStatementAuthorityWitness {
    require_consumer: bool,
    is_consumer_generated: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedStatementAuthorityWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_authority_witness_require_consumer(*self)))]
    pub const fn require_consumer(&self) -> bool {
        self.require_consumer
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_authority_witness_is_consumer_generated(*self)))]
    pub const fn is_consumer_generated(&self) -> bool {
        self.is_consumer_generated
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_con_ron_jobs`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_custody_core::VerifiedConRonJobsWitness;
/// let _forged = VerifiedConRonJobsWitness { jobs: 0 };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedConRonJobsWitness {
    jobs: u8,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedConRonJobsWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_con_ron_jobs_witness_jobs(*self)))]
    pub const fn jobs(&self) -> u8 {
        self.jobs
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_option_b_custody_chain`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness;
/// let _forged = VerifiedOptionBCustodyWitness {
///     artifact_nonzero: true,
///     claim_nonzero: true,
///     source_nonzero: true,
///     base_nonzero: true,
///     export_nonzero: true,
///     receipt_nonzero: true,
///     artifact_matches_expected: true,
///     claim_matches_expected: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness;
/// let _forged_mismatch = VerifiedOptionBCustodyWitness {
///     artifact_nonzero: true,
///     claim_nonzero: true,
///     source_nonzero: true,
///     base_nonzero: true,
///     export_nonzero: true,
///     receipt_nonzero: false,
///     artifact_matches_expected: false,
///     claim_matches_expected: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedOptionBCustodyWitness {
    artifact_nonzero: bool,
    claim_nonzero: bool,
    source_nonzero: bool,
    base_nonzero: bool,
    export_nonzero: bool,
    receipt_nonzero: bool,
    artifact_matches_expected: bool,
    claim_matches_expected: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedOptionBCustodyWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_custody_witness_artifact_nonzero(*self)))]
    pub const fn artifact_nonzero(&self) -> bool {
        self.artifact_nonzero
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_custody_witness_claim_nonzero(*self)))]
    pub const fn claim_nonzero(&self) -> bool {
        self.claim_nonzero
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_custody_witness_source_nonzero(*self)))]
    pub const fn source_nonzero(&self) -> bool {
        self.source_nonzero
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_custody_witness_base_nonzero(*self)))]
    pub const fn base_nonzero(&self) -> bool {
        self.base_nonzero
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_custody_witness_export_nonzero(*self)))]
    pub const fn export_nonzero(&self) -> bool {
        self.export_nonzero
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_custody_witness_receipt_nonzero(*self)))]
    pub const fn receipt_nonzero(&self) -> bool {
        self.receipt_nonzero
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_custody_witness_artifact_matches_expected(*self)))]
    pub const fn artifact_matches_expected(&self) -> bool {
        self.artifact_matches_expected
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_custody_witness_claim_matches_expected(*self)))]
    pub const fn claim_matches_expected(&self) -> bool {
        self.claim_matches_expected
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_depth_witness_observed_rank(w: VerifiedDepthWitness) -> u8 {
    w.observed_rank
}

pub closed spec fn spec_depth_witness_required_rank(w: VerifiedDepthWitness) -> u8 {
    w.required_rank
}

pub closed spec fn spec_authority_witness_require_consumer(
    w: VerifiedStatementAuthorityWitness,
) -> bool {
    w.require_consumer
}

pub closed spec fn spec_authority_witness_is_consumer_generated(
    w: VerifiedStatementAuthorityWitness,
) -> bool {
    w.is_consumer_generated
}

pub closed spec fn spec_con_ron_jobs_witness_jobs(w: VerifiedConRonJobsWitness) -> u8 {
    w.jobs
}

pub closed spec fn spec_custody_witness_artifact_nonzero(w: VerifiedOptionBCustodyWitness) -> bool {
    w.artifact_nonzero
}

pub closed spec fn spec_custody_witness_claim_nonzero(w: VerifiedOptionBCustodyWitness) -> bool {
    w.claim_nonzero
}

pub closed spec fn spec_custody_witness_source_nonzero(w: VerifiedOptionBCustodyWitness) -> bool {
    w.source_nonzero
}

pub closed spec fn spec_custody_witness_base_nonzero(w: VerifiedOptionBCustodyWitness) -> bool {
    w.base_nonzero
}

pub closed spec fn spec_custody_witness_export_nonzero(w: VerifiedOptionBCustodyWitness) -> bool {
    w.export_nonzero
}

pub closed spec fn spec_custody_witness_receipt_nonzero(w: VerifiedOptionBCustodyWitness) -> bool {
    w.receipt_nonzero
}

pub closed spec fn spec_custody_witness_artifact_matches_expected(
    w: VerifiedOptionBCustodyWitness,
) -> bool {
    w.artifact_matches_expected
}

pub closed spec fn spec_custody_witness_claim_matches_expected(
    w: VerifiedOptionBCustodyWitness,
) -> bool {
    w.claim_matches_expected
}

/// Canonical numeric rank of a [`CustodyDepthRank`] variant.
pub open spec fn spec_custody_depth_rank_u8(d: CustodyDepthRank) -> u8 {
    match d {
        CustodyDepthRank::StatementChecked => CUSTODY_DEPTH_STATEMENT_CHECKED,
        CustodyDepthRank::CompilationVerified => CUSTODY_DEPTH_COMPILATION_VERIFIED,
        CustodyDepthRank::SpecVerified => CUSTODY_DEPTH_SPEC_VERIFIED,
    }
}

/// Canonical fail-closed depth rank decoding:
/// - `1` (`StatementChecked`) -> `1`,
/// - `2` (`CompilationVerified`) -> `2`,
/// - `3` (`SpecVerified`) -> `3`,
/// - any other byte -> `0` (`CUSTODY_DEPTH_UNKNOWN`).
pub open spec fn spec_depth_rank(depth: u8) -> u8 {
    if depth == CUSTODY_DEPTH_STATEMENT_CHECKED {
        CUSTODY_DEPTH_STATEMENT_CHECKED
    } else if depth == CUSTODY_DEPTH_COMPILATION_VERIFIED {
        CUSTODY_DEPTH_COMPILATION_VERIFIED
    } else if depth == CUSTODY_DEPTH_SPEC_VERIFIED {
        CUSTODY_DEPTH_SPEC_VERIFIED
    } else {
        CUSTODY_DEPTH_UNKNOWN
    }
}

/// Predicate asserting that a raw depth rank decodes to one of the 3 known depths `{1, 2, 3}`.
pub open spec fn spec_depth_rank_known(rank: u8) -> bool {
    spec_depth_rank(rank) != CUSTODY_DEPTH_UNKNOWN
}

/// Monotonic minimum-depth predicate: both `observed_rank` and `required_rank` are known
/// depths in `{1, 2, 3}` and `observed_rank >= required_rank`.
pub open spec fn spec_depth_meets_minimum(observed_rank: u8, required_rank: u8) -> bool {
    spec_depth_rank_known(observed_rank)
        && spec_depth_rank_known(required_rank)
        && spec_depth_rank(observed_rank) >= spec_depth_rank(required_rank)
}

/// Statement-authority policy predicate:
/// when `require_consumer == true`, `is_consumer_generated` MUST be `true`
/// (`LegacyCallerSupplied` is unconditionally forbidden).
pub open spec fn spec_statement_authority_allowed(
    require_consumer: bool,
    is_consumer_generated: bool,
) -> bool {
    !require_consumer || is_consumer_generated
}

/// Bounded `con-ron --verified --jobs` predicate: `1 <= jobs <= 8`.
pub open spec fn spec_con_ron_jobs_valid(jobs: u8) -> bool {
    jobs >= CON_RON_JOBS_MIN && jobs <= CON_RON_JOBS_MAX
}

/// Non-zero predicate across all 6 Option B custody digests:
/// artifact, claim ID, source closure, base closure, export, and receipt.
pub open spec fn spec_custody_all_six_digests_nonzero(
    artifact_nonzero: bool,
    claim_nonzero: bool,
    source_nonzero: bool,
    base_nonzero: bool,
    export_nonzero: bool,
    receipt_nonzero: bool,
) -> bool {
    artifact_nonzero
        && claim_nonzero
        && source_nonzero
        && base_nonzero
        && export_nonzero
        && receipt_nonzero
}

/// Expected-pin equality predicate across artifact digest and claim ID.
pub open spec fn spec_custody_pins_matched(
    artifact_matches_expected: bool,
    claim_matches_expected: bool,
) -> bool {
    artifact_matches_expected && claim_matches_expected
}

/// Complete Option B custody chain validity predicate:
/// all 6 custody digests are non-zero AND both artifact and claim ID match expected pins.
pub open spec fn spec_option_b_custody_chain_valid(
    artifact_nonzero: bool,
    claim_nonzero: bool,
    source_nonzero: bool,
    base_nonzero: bool,
    export_nonzero: bool,
    receipt_nonzero: bool,
    artifact_matches_expected: bool,
    claim_matches_expected: bool,
) -> bool {
    spec_custody_all_six_digests_nonzero(
        artifact_nonzero,
        claim_nonzero,
        source_nonzero,
        base_nonzero,
        export_nonzero,
        receipt_nonzero,
    )
        && spec_custody_pins_matched(artifact_matches_expected, claim_matches_expected)
}

/// Proves the strict total ordering of Option B verification depths:
/// `StatementChecked(1) < CompilationVerified(2) < SpecVerified(3)`, and that
/// `0` and all ranks `> 3` map strictly to `CUSTODY_DEPTH_UNKNOWN` (`0`).
pub proof fn lemma_depth_rank_strict_total_order()
    ensures
        spec_custody_depth_rank_u8(CustodyDepthRank::StatementChecked)
            == CUSTODY_DEPTH_STATEMENT_CHECKED,
        spec_custody_depth_rank_u8(CustodyDepthRank::CompilationVerified)
            == CUSTODY_DEPTH_COMPILATION_VERIFIED,
        spec_custody_depth_rank_u8(CustodyDepthRank::SpecVerified) == CUSTODY_DEPTH_SPEC_VERIFIED,
        spec_custody_depth_rank_u8(CustodyDepthRank::StatementChecked)
            < spec_custody_depth_rank_u8(CustodyDepthRank::CompilationVerified),
        spec_custody_depth_rank_u8(CustodyDepthRank::CompilationVerified)
            < spec_custody_depth_rank_u8(CustodyDepthRank::SpecVerified),
        spec_depth_rank_known(CUSTODY_DEPTH_STATEMENT_CHECKED),
        spec_depth_rank_known(CUSTODY_DEPTH_COMPILATION_VERIFIED),
        spec_depth_rank_known(CUSTODY_DEPTH_SPEC_VERIFIED),
        !spec_depth_rank_known(CUSTODY_DEPTH_UNKNOWN),
        forall|d: u8| d == 0u8 || d > CUSTODY_DEPTH_SPEC_VERIFIED ==> #[trigger] spec_depth_rank(d)
            == CUSTODY_DEPTH_UNKNOWN,
{
}

/// Proves reflexivity and transitivity of [`spec_depth_meets_minimum`] over known depth ranks.
pub proof fn lemma_depth_meets_minimum_reflexive_and_transitive(a: u8, b: u8, c: u8)
    ensures
        spec_depth_rank_known(a) ==> spec_depth_meets_minimum(a, a),
        (spec_depth_meets_minimum(a, b) && spec_depth_meets_minimum(b, c))
            ==> spec_depth_meets_minimum(a, c),
{
}

/// Universal refutation: any observed rank strictly below the required rank, or any unknown
/// observed or required rank (`0` or `> 3`), NEVER satisfies [`spec_depth_meets_minimum`]
/// and can NEVER mint [`VerifiedDepthWitness`].
pub proof fn lemma_depth_regression_or_unknown_rejected(observed_rank: u8, required_rank: u8)
    requires
        !spec_depth_rank_known(observed_rank)
            || !spec_depth_rank_known(required_rank)
            || spec_depth_rank(observed_rank) < spec_depth_rank(required_rank),
    ensures
        !spec_depth_meets_minimum(observed_rank, required_rank),
{
}

/// Universal refutation: whenever `require_consumer == true`, `LegacyCallerSupplied`
/// (`is_consumer_generated == false`) NEVER satisfies [`spec_statement_authority_allowed`]
/// and can NEVER mint [`VerifiedStatementAuthorityWitness`].
pub proof fn lemma_legacy_statement_authority_rejected_when_consumer_required(
    require_consumer: bool,
    is_consumer_generated: bool,
)
    requires
        require_consumer && !is_consumer_generated,
    ensures
        !spec_statement_authority_allowed(require_consumer, is_consumer_generated),
{
}

/// Universal refutation: any `con-ron` job count with `jobs == 0` or `jobs > CON_RON_JOBS_MAX`
/// (`8`) NEVER satisfies [`spec_con_ron_jobs_valid`] and can NEVER mint
/// [`VerifiedConRonJobsWitness`].
pub proof fn lemma_con_ron_jobs_out_of_bounds_rejected(jobs: u8)
    requires
        jobs == 0u8 || jobs > CON_RON_JOBS_MAX,
    ensures
        !spec_con_ron_jobs_valid(jobs),
{
}

/// Universal refutation: if ANY of the 6 mandatory Option B custody digests is zero
/// (artifact, claim ID, source closure, base closure, export, or receipt),
/// [`spec_custody_all_six_digests_nonzero`] and [`spec_option_b_custody_chain_valid`]
/// NEVER hold, so [`VerifiedOptionBCustodyWitness`] can NEVER be minted.
pub proof fn lemma_custody_zero_digest_rejected(
    artifact_nonzero: bool,
    claim_nonzero: bool,
    source_nonzero: bool,
    base_nonzero: bool,
    export_nonzero: bool,
    receipt_nonzero: bool,
    artifact_matches_expected: bool,
    claim_matches_expected: bool,
)
    requires
        !artifact_nonzero
            || !claim_nonzero
            || !source_nonzero
            || !base_nonzero
            || !export_nonzero
            || !receipt_nonzero,
    ensures
        !spec_custody_all_six_digests_nonzero(
            artifact_nonzero,
            claim_nonzero,
            source_nonzero,
            base_nonzero,
            export_nonzero,
            receipt_nonzero,
        ),
        !spec_option_b_custody_chain_valid(
            artifact_nonzero,
            claim_nonzero,
            source_nonzero,
            base_nonzero,
            export_nonzero,
            receipt_nonzero,
            artifact_matches_expected,
            claim_matches_expected,
        ),
{
}

/// Universal refutation: if EITHER the artifact digest or the claim ID fails to match
/// its expected consumer pin, [`spec_custody_pins_matched`] and
/// [`spec_option_b_custody_chain_valid`] NEVER hold, so [`VerifiedOptionBCustodyWitness`]
/// can NEVER be minted.
pub proof fn lemma_custody_pin_mismatch_rejected(
    artifact_nonzero: bool,
    claim_nonzero: bool,
    source_nonzero: bool,
    base_nonzero: bool,
    export_nonzero: bool,
    receipt_nonzero: bool,
    artifact_matches_expected: bool,
    claim_matches_expected: bool,
)
    requires
        !artifact_matches_expected || !claim_matches_expected,
    ensures
        !spec_custody_pins_matched(artifact_matches_expected, claim_matches_expected),
        !spec_option_b_custody_chain_valid(
            artifact_nonzero,
            claim_nonzero,
            source_nonzero,
            base_nonzero,
            export_nonzero,
            receipt_nonzero,
            artifact_matches_expected,
            claim_matches_expected,
        ),
{
}

/// Soundness extraction: a valid Option B custody chain implies all 6 digests are non-zero
/// and both artifact and claim ID match their expected pins simultaneously.
pub proof fn lemma_custody_valid_chain_implies_all_eight_invariants(
    artifact_nonzero: bool,
    claim_nonzero: bool,
    source_nonzero: bool,
    base_nonzero: bool,
    export_nonzero: bool,
    receipt_nonzero: bool,
    artifact_matches_expected: bool,
    claim_matches_expected: bool,
)
    requires
        spec_option_b_custody_chain_valid(
            artifact_nonzero,
            claim_nonzero,
            source_nonzero,
            base_nonzero,
            export_nonzero,
            receipt_nonzero,
            artifact_matches_expected,
            claim_matches_expected,
        ),
    ensures
        artifact_nonzero,
        claim_nonzero,
        source_nonzero,
        base_nonzero,
        export_nonzero,
        receipt_nonzero,
        artifact_matches_expected,
        claim_matches_expected,
{
}

} // verus!

/// Verus-verified fail-closed Option B verification-depth rank decoder.
///
/// Maps `StatementChecked(1) -> 1`, `CompilationVerified(2) -> 2`, `SpecVerified(3) -> 3`,
/// and every unknown byte (`0` or `> 3`) to `CUSTODY_DEPTH_UNKNOWN` (`0`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_depth_rank(depth),
            (res != CUSTODY_DEPTH_UNKNOWN) <==> spec_depth_rank_known(depth),
            res == CUSTODY_DEPTH_UNKNOWN
                || (res >= CUSTODY_DEPTH_STATEMENT_CHECKED
                    && res <= CUSTODY_DEPTH_SPEC_VERIFIED
                    && res == depth),
    )
)]
pub const fn depth_rank(depth: u8) -> u8 {
    if depth == CUSTODY_DEPTH_STATEMENT_CHECKED {
        CUSTODY_DEPTH_STATEMENT_CHECKED
    } else if depth == CUSTODY_DEPTH_COMPILATION_VERIFIED {
        CUSTODY_DEPTH_COMPILATION_VERIFIED
    } else if depth == CUSTODY_DEPTH_SPEC_VERIFIED {
        CUSTODY_DEPTH_SPEC_VERIFIED
    } else {
        CUSTODY_DEPTH_UNKNOWN
    }
}

/// Verus-verified Option B monotonic depth-ordering validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedDepthWitness)` is returned IFF both `observed_rank`
/// and `required_rank` decode to known depths in `{1, 2, 3}` and `observed_rank >= required_rank`.
/// Any regression or unknown rank fails closed with [`CoreCustodyError::DepthRegression`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_depth_meets_minimum(observed_rank, required_rank),
            match res {
                Ok(w) => {
                    spec_depth_meets_minimum(observed_rank, required_rank)
                        && spec_depth_witness_observed_rank(w) == spec_depth_rank(observed_rank)
                        && spec_depth_witness_required_rank(w) == spec_depth_rank(required_rank)
                        && spec_depth_witness_observed_rank(w) >= spec_depth_witness_required_rank(w)
                        && spec_depth_witness_observed_rank(w) >= CUSTODY_DEPTH_STATEMENT_CHECKED
                        && spec_depth_witness_observed_rank(w) <= CUSTODY_DEPTH_SPEC_VERIFIED
                        && spec_depth_witness_required_rank(w) >= CUSTODY_DEPTH_STATEMENT_CHECKED
                        && spec_depth_witness_required_rank(w) <= CUSTODY_DEPTH_SPEC_VERIFIED
                },
                Err(err) => {
                    err == CoreCustodyError::DepthRegression
                        && !spec_depth_meets_minimum(observed_rank, required_rank)
                },
            },
    )
)]
pub fn verify_depth_meets_minimum(
    observed_rank: u8,
    required_rank: u8,
) -> Result<VerifiedDepthWitness, CoreCustodyError> {
    let obs = depth_rank(observed_rank);
    let req = depth_rank(required_rank);
    if obs == CUSTODY_DEPTH_UNKNOWN || req == CUSTODY_DEPTH_UNKNOWN || obs < req {
        return Err(CoreCustodyError::DepthRegression);
    }
    Ok(VerifiedDepthWitness {
        observed_rank: obs,
        required_rank: req,
    })
}

/// Verus-verified Option B statement-authority policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedStatementAuthorityWitness)` is returned IFF
/// `!require_consumer || is_consumer_generated`. Whenever `require_consumer == true` and
/// `is_consumer_generated == false` (`LegacyCallerSupplied`), fails closed with
/// [`CoreCustodyError::LegacyAuthorityForbidden`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_statement_authority_allowed(
                require_consumer,
                is_consumer_generated,
            ),
            match res {
                Ok(w) => {
                    spec_statement_authority_allowed(require_consumer, is_consumer_generated)
                        && (!require_consumer || is_consumer_generated)
                        && spec_authority_witness_require_consumer(w) == require_consumer
                        && spec_authority_witness_is_consumer_generated(w) == is_consumer_generated
                },
                Err(err) => {
                    err == CoreCustodyError::LegacyAuthorityForbidden
                        && require_consumer
                        && !is_consumer_generated
                        && !spec_statement_authority_allowed(
                            require_consumer,
                            is_consumer_generated,
                        )
                },
            },
    )
)]
pub fn verify_statement_authority_policy(
    require_consumer: bool,
    is_consumer_generated: bool,
) -> Result<VerifiedStatementAuthorityWitness, CoreCustodyError> {
    if require_consumer && !is_consumer_generated {
        return Err(CoreCustodyError::LegacyAuthorityForbidden);
    }
    Ok(VerifiedStatementAuthorityWitness {
        require_consumer,
        is_consumer_generated,
    })
}

/// Verus-verified `con-ron --verified --jobs=<N>` bounds validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedConRonJobsWitness)` is returned IFF
/// `CON_RON_JOBS_MIN (1) <= jobs <= CON_RON_JOBS_MAX (8)`. Any `jobs == 0` or `jobs > 8`
/// fails closed with [`CoreCustodyError::InvalidConRonJobs`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_con_ron_jobs_valid(jobs),
            match res {
                Ok(w) => {
                    spec_con_ron_jobs_valid(jobs)
                        && spec_con_ron_jobs_witness_jobs(w) == jobs
                        && spec_con_ron_jobs_witness_jobs(w) >= CON_RON_JOBS_MIN
                        && spec_con_ron_jobs_witness_jobs(w) <= CON_RON_JOBS_MAX
                },
                Err(err) => {
                    err == CoreCustodyError::InvalidConRonJobs
                        && !spec_con_ron_jobs_valid(jobs)
                        && (jobs == 0u8 || jobs > CON_RON_JOBS_MAX)
                },
            },
    )
)]
pub fn verify_con_ron_jobs(jobs: u8) -> Result<VerifiedConRonJobsWitness, CoreCustodyError> {
    if jobs < CON_RON_JOBS_MIN || jobs > CON_RON_JOBS_MAX {
        return Err(CoreCustodyError::InvalidConRonJobs);
    }
    Ok(VerifiedConRonJobsWitness { jobs })
}

/// Verus-verified Option B 6-digest + 2-pin custody chain validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedOptionBCustodyWitness)` is returned IFF:
/// 1. All 6 mandatory custody digests (`artifact`, `claim_id`, `source_closure`,
///    `base_closure`, `export`, `receipt`) are non-zero, AND
/// 2. Both `artifact` and `claim_id` match their expected consumer pins.
///
/// Fails closed with the exact deterministic [`CoreCustodyError`] variant for the first
/// missing/zero/mismatched custody link.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_option_b_custody_chain_valid(
                artifact_nonzero,
                claim_nonzero,
                source_nonzero,
                base_nonzero,
                export_nonzero,
                receipt_nonzero,
                artifact_matches_expected,
                claim_matches_expected,
            ),
            match res {
                Ok(w) => {
                    spec_option_b_custody_chain_valid(
                        artifact_nonzero,
                        claim_nonzero,
                        source_nonzero,
                        base_nonzero,
                        export_nonzero,
                        receipt_nonzero,
                        artifact_matches_expected,
                        claim_matches_expected,
                    )
                        && spec_custody_witness_artifact_nonzero(w)
                        && spec_custody_witness_claim_nonzero(w)
                        && spec_custody_witness_source_nonzero(w)
                        && spec_custody_witness_base_nonzero(w)
                        && spec_custody_witness_export_nonzero(w)
                        && spec_custody_witness_receipt_nonzero(w)
                        && spec_custody_witness_artifact_matches_expected(w)
                        && spec_custody_witness_claim_matches_expected(w)
                },
                Err(err) => {
                    !spec_option_b_custody_chain_valid(
                        artifact_nonzero,
                        claim_nonzero,
                        source_nonzero,
                        base_nonzero,
                        export_nonzero,
                        receipt_nonzero,
                        artifact_matches_expected,
                        claim_matches_expected,
                    )
                        && (
                            (err == CoreCustodyError::ZeroArtifactDigest && !artifact_nonzero)
                            || (err == CoreCustodyError::ZeroClaimId
                                && artifact_nonzero
                                && !claim_nonzero)
                            || (err == CoreCustodyError::ZeroSourceClosure
                                && artifact_nonzero
                                && claim_nonzero
                                && !source_nonzero)
                            || (err == CoreCustodyError::ZeroBaseClosure
                                && artifact_nonzero
                                && claim_nonzero
                                && source_nonzero
                                && !base_nonzero)
                            || (err == CoreCustodyError::ZeroExportDigest
                                && artifact_nonzero
                                && claim_nonzero
                                && source_nonzero
                                && base_nonzero
                                && !export_nonzero)
                            || (err == CoreCustodyError::ZeroReceiptDigest
                                && artifact_nonzero
                                && claim_nonzero
                                && source_nonzero
                                && base_nonzero
                                && export_nonzero
                                && !receipt_nonzero)
                            || (err == CoreCustodyError::ArtifactMismatch
                                && spec_custody_all_six_digests_nonzero(
                                    artifact_nonzero,
                                    claim_nonzero,
                                    source_nonzero,
                                    base_nonzero,
                                    export_nonzero,
                                    receipt_nonzero,
                                )
                                && !artifact_matches_expected)
                            || (err == CoreCustodyError::ClaimIdMismatch
                                && spec_custody_all_six_digests_nonzero(
                                    artifact_nonzero,
                                    claim_nonzero,
                                    source_nonzero,
                                    base_nonzero,
                                    export_nonzero,
                                    receipt_nonzero,
                                )
                                && artifact_matches_expected
                                && !claim_matches_expected)
                        )
                },
            },
    )
)]
pub fn verify_option_b_custody_chain(
    artifact_nonzero: bool,
    claim_nonzero: bool,
    source_nonzero: bool,
    base_nonzero: bool,
    export_nonzero: bool,
    receipt_nonzero: bool,
    artifact_matches_expected: bool,
    claim_matches_expected: bool,
) -> Result<VerifiedOptionBCustodyWitness, CoreCustodyError> {
    if !artifact_nonzero {
        return Err(CoreCustodyError::ZeroArtifactDigest);
    }
    if !claim_nonzero {
        return Err(CoreCustodyError::ZeroClaimId);
    }
    if !source_nonzero {
        return Err(CoreCustodyError::ZeroSourceClosure);
    }
    if !base_nonzero {
        return Err(CoreCustodyError::ZeroBaseClosure);
    }
    if !export_nonzero {
        return Err(CoreCustodyError::ZeroExportDigest);
    }
    if !receipt_nonzero {
        return Err(CoreCustodyError::ZeroReceiptDigest);
    }
    if !artifact_matches_expected {
        return Err(CoreCustodyError::ArtifactMismatch);
    }
    if !claim_matches_expected {
        return Err(CoreCustodyError::ClaimIdMismatch);
    }
    Ok(VerifiedOptionBCustodyWitness {
        artifact_nonzero,
        claim_nonzero,
        source_nonzero,
        base_nonzero,
        export_nonzero,
        receipt_nonzero,
        artifact_matches_expected,
        claim_matches_expected,
    })
}
