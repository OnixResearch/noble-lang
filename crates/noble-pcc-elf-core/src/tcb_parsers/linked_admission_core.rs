//! Verus-verified `#![no_std]` Linked-Callee Window Policy, Store Hotswap Subsumption
//! Policy, and Receipt Quorum Upgrade Policy Core.
//!
//! Shifts Noble's linked-callee admission, store hot-swap subsumption, and triple-kernel
//! receipt quorum upgrade invariants left into Verus SMT proofs:
//! - Linked-callee window policy: bounded non-empty callee machine code
//!   (`1 <= code_len <= LINKED_MAX_CALLEE_CODE_BYTES (1_048_576)`), non-zero code digest
//!   (`code_digest_nonzero`), overflow-free composed stack budget
//!   (`caller_stack_bytes <= max_stack_budget` and
//!   `callee_stack_bytes <= max_stack_budget - caller_stack_bytes`), and bounded call depth
//!   (`1 <= max_call_depth <= LINKED_MAX_CALL_DEPTH (64)` and `call_depth < max_call_depth`).
//! - Store hot-swap subsumption policy: exact `spec_id` preservation (`spec_id_eq`),
//!   strict overflow-free monotonic generation step
//!   (`old_generation < u64::MAX` and `new_generation == old_generation + 1`), non-regressing
//!   stack budget (`new_stack_bytes <= old_stack_budget`), non-downgrading constant-time
//!   assurance level (`new_ct_level >= old_ct_level`), and admitted code-bound replacement
//!   (`new_code_bound_admitted`).
//! - Receipt quorum upgrade policy: valid closed profile rank
//!   (`QUORUM_MIN_PROFILE_RANK (1) <= profile_rank <= QUORUM_MAX_PROFILE_RANK (3)`),
//!   triple-kernel independent verification quorum
//!   (`independent_kernels >= QUORUM_REQUIRED_KERNELS (3)`), live kernel replay
//!   (`live_replayed`), zero dev/CI key acceptance (`!dev_ci_key_used`), and zero unpermitted
//!   axioms (`!unpermitted_axioms`).
//!
//! Single-source design: every executable function has exactly one body, annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the exact same safe POD-only Rust
//! code is verified by Verus (`--no-cheating`) and compiled by `rustc` for bare-metal
//! targets with zero code duplication, zero raw pointers, zero `unsafe`, zero proof
//! bypasses, zero struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Maximum permitted linked callee machine-code length in bytes (`1_048_576` = 1 MiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LINKED_MAX_CALLEE_CODE_BYTES: u64 = 1_048_576u64;

/// Maximum permitted linked call nesting depth (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LINKED_MAX_CALL_DEPTH: u32 = 64u32;

/// Minimum valid receipt quorum profile rank (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const QUORUM_MIN_PROFILE_RANK: u8 = 1u8;

/// Maximum valid receipt quorum profile rank (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const QUORUM_MAX_PROFILE_RANK: u8 = 3u8;

/// Minimum required independent proof kernels for triple-kernel quorum upgrade (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const QUORUM_REQUIRED_KERNELS: u8 = 3u8;

/// Closed fail-closed error enum for linked-callee window admission, store hot-swap
/// subsumption, and receipt quorum upgrade verification checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreLinkedAdmissionError {
    EmptyCalleeCode,
    CalleeCodeTooLarge,
    ZeroCodeDigest,
    CallerStackExceedsBudget,
    ComposedStackBudgetExceeded,
    InvalidMaxCallDepth,
    CallDepthExceeded,
    SpecIdMismatch,
    GenerationOverflow,
    NonMonotonicGeneration,
    StackBudgetRegression,
    CtLevelDowngrade,
    UnadmittedHotswapCode,
    InvalidProfileRank,
    InsufficientKernelQuorum,
    NotLiveReplayed,
    DevCiKeyForbidden,
    UnpermittedAxiomsPresent,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_linked_callee_window_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::linked_admission_core::VerifiedLinkedCalleeWitness;
/// let _forged = VerifiedLinkedCalleeWitness {
///     code_len: 128,
///     composed_stack_bytes: 256,
///     call_depth_after: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::linked_admission_core::VerifiedLinkedCalleeWitness;
/// let _forged_overflow = VerifiedLinkedCalleeWitness {
///     code_len: 0,
///     composed_stack_bytes: u64::MAX,
///     call_depth_after: 65,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedLinkedCalleeWitness {
    code_len: u64,
    composed_stack_bytes: u64,
    call_depth_after: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLinkedCalleeWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_linked_callee_witness_code_len(*self))
    )]
    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_linked_callee_witness_composed_stack_bytes(*self))
    )]
    pub const fn composed_stack_bytes(&self) -> u64 {
        self.composed_stack_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_linked_callee_witness_call_depth_after(*self))
    )]
    pub const fn call_depth_after(&self) -> u32 {
        self.call_depth_after
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_store_hotswap_subsumption_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::linked_admission_core::VerifiedHotswapSubsumptionWitness;
/// let _forged = VerifiedHotswapSubsumptionWitness {
///     new_generation: 2,
///     new_stack_bytes: 512,
///     new_ct_level: 2,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::linked_admission_core::VerifiedHotswapSubsumptionWitness;
/// let _forged_downgrade = VerifiedHotswapSubsumptionWitness {
///     new_generation: 0,
///     new_stack_bytes: u64::MAX,
///     new_ct_level: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedHotswapSubsumptionWitness {
    new_generation: u64,
    new_stack_bytes: u64,
    new_ct_level: u8,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedHotswapSubsumptionWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_hotswap_witness_new_generation(*self))
    )]
    pub const fn new_generation(&self) -> u64 {
        self.new_generation
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_hotswap_witness_new_stack_bytes(*self))
    )]
    pub const fn new_stack_bytes(&self) -> u64 {
        self.new_stack_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_hotswap_witness_new_ct_level(*self))
    )]
    pub const fn new_ct_level(&self) -> u8 {
        self.new_ct_level
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_receipt_quorum_upgrade_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::linked_admission_core::VerifiedQuorumUpgradeWitness;
/// let _forged = VerifiedQuorumUpgradeWitness {
///     profile_rank: 3,
///     independent_kernels: 3,
///     live_replayed: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::linked_admission_core::VerifiedQuorumUpgradeWitness;
/// let _forged_unverified = VerifiedQuorumUpgradeWitness {
///     profile_rank: 0,
///     independent_kernels: 1,
///     live_replayed: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedQuorumUpgradeWitness {
    profile_rank: u8,
    independent_kernels: u8,
    live_replayed: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedQuorumUpgradeWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_quorum_witness_profile_rank(*self))
    )]
    pub const fn profile_rank(&self) -> u8 {
        self.profile_rank
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_quorum_witness_independent_kernels(*self))
    )]
    pub const fn independent_kernels(&self) -> u8 {
        self.independent_kernels
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_quorum_witness_live_replayed(*self))
    )]
    pub const fn live_replayed(&self) -> bool {
        self.live_replayed
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_linked_callee_witness_code_len(w: VerifiedLinkedCalleeWitness) -> u64 {
    w.code_len
}

pub closed spec fn spec_linked_callee_witness_composed_stack_bytes(
    w: VerifiedLinkedCalleeWitness,
) -> u64 {
    w.composed_stack_bytes
}

pub closed spec fn spec_linked_callee_witness_call_depth_after(
    w: VerifiedLinkedCalleeWitness,
) -> u32 {
    w.call_depth_after
}

pub closed spec fn spec_hotswap_witness_new_generation(
    w: VerifiedHotswapSubsumptionWitness,
) -> u64 {
    w.new_generation
}

pub closed spec fn spec_hotswap_witness_new_stack_bytes(
    w: VerifiedHotswapSubsumptionWitness,
) -> u64 {
    w.new_stack_bytes
}

pub closed spec fn spec_hotswap_witness_new_ct_level(
    w: VerifiedHotswapSubsumptionWitness,
) -> u8 {
    w.new_ct_level
}

pub closed spec fn spec_quorum_witness_profile_rank(w: VerifiedQuorumUpgradeWitness) -> u8 {
    w.profile_rank
}

pub closed spec fn spec_quorum_witness_independent_kernels(w: VerifiedQuorumUpgradeWitness) -> u8 {
    w.independent_kernels
}

pub closed spec fn spec_quorum_witness_live_replayed(w: VerifiedQuorumUpgradeWitness) -> bool {
    w.live_replayed
}

/// Complete linked-callee window, overflow-free composed stack budget, and call-depth
/// admission validity predicate.
pub open spec fn spec_linked_callee_window_policy_valid(
    code_len: u64,
    code_digest_nonzero: bool,
    caller_stack_bytes: u64,
    callee_stack_bytes: u64,
    max_stack_budget: u64,
    call_depth: u32,
    max_call_depth: u32,
) -> bool {
    code_len >= 1u64
        && code_len <= LINKED_MAX_CALLEE_CODE_BYTES
        && code_digest_nonzero
        && caller_stack_bytes <= max_stack_budget
        && callee_stack_bytes <= (max_stack_budget - caller_stack_bytes)
        && max_call_depth >= 1u32
        && max_call_depth <= LINKED_MAX_CALL_DEPTH
        && call_depth < max_call_depth
}

/// Complete store hot-swap subsumption validity predicate: identical `spec_id`, strict
/// overflow-free `+1` generation step, non-regressing stack budget, non-downgrading CT
/// level, and admitted code-bound replacement.
pub open spec fn spec_store_hotswap_subsumption_policy_valid(
    spec_id_eq: bool,
    old_generation: u64,
    new_generation: u64,
    old_stack_budget: u64,
    new_stack_bytes: u64,
    old_ct_level: u8,
    new_ct_level: u8,
    new_code_bound_admitted: bool,
) -> bool {
    spec_id_eq
        && old_generation < u64::MAX
        && (new_generation as int) == (old_generation as int) + 1
        && new_stack_bytes <= old_stack_budget
        && new_ct_level >= old_ct_level
        && new_code_bound_admitted
}

/// Complete receipt quorum upgrade validity predicate: closed profile rank `1..=3`,
/// triple-kernel quorum (`>= 3`), live replay, zero dev/CI keys, and zero unpermitted axioms.
pub open spec fn spec_receipt_quorum_upgrade_policy_valid(
    profile_rank: u8,
    independent_kernels: u8,
    live_replayed: bool,
    dev_ci_key_used: bool,
    unpermitted_axioms: bool,
) -> bool {
    profile_rank >= QUORUM_MIN_PROFILE_RANK
        && profile_rank <= QUORUM_MAX_PROFILE_RANK
        && independent_kernels >= QUORUM_REQUIRED_KERNELS
        && live_replayed
        && !dev_ci_key_used
        && !unpermitted_axioms
}

/// Universal refutation: any empty (`0`) or oversized (`> LINKED_MAX_CALLEE_CODE_BYTES`)
/// callee code length NEVER satisfies [`spec_linked_callee_window_policy_valid`] and can
/// NEVER mint [`VerifiedLinkedCalleeWitness`].
pub proof fn lemma_linked_callee_invalid_code_len_rejected(
    code_len: u64,
    code_digest_nonzero: bool,
    caller_stack_bytes: u64,
    callee_stack_bytes: u64,
    max_stack_budget: u64,
    call_depth: u32,
    max_call_depth: u32,
)
    requires
        code_len == 0u64 || code_len > LINKED_MAX_CALLEE_CODE_BYTES,
    ensures
        !spec_linked_callee_window_policy_valid(
            code_len,
            code_digest_nonzero,
            caller_stack_bytes,
            callee_stack_bytes,
            max_stack_budget,
            call_depth,
            max_call_depth,
        ),
{
}

/// Universal refutation: any all-zero callee code digest (`!code_digest_nonzero`) NEVER
/// satisfies [`spec_linked_callee_window_policy_valid`] and can NEVER mint
/// [`VerifiedLinkedCalleeWitness`].
pub proof fn lemma_linked_callee_zero_code_digest_rejected(
    code_len: u64,
    code_digest_nonzero: bool,
    caller_stack_bytes: u64,
    callee_stack_bytes: u64,
    max_stack_budget: u64,
    call_depth: u32,
    max_call_depth: u32,
)
    requires
        !code_digest_nonzero,
    ensures
        !spec_linked_callee_window_policy_valid(
            code_len,
            code_digest_nonzero,
            caller_stack_bytes,
            callee_stack_bytes,
            max_stack_budget,
            call_depth,
            max_call_depth,
        ),
{
}

/// Universal refutation: any caller stack or mathematical composed stack sum exceeding
/// `max_stack_budget` (including any `u64` wraparound attempt) NEVER satisfies
/// [`spec_linked_callee_window_policy_valid`] and can NEVER mint
/// [`VerifiedLinkedCalleeWitness`].
pub proof fn lemma_linked_callee_stack_budget_exceeded_rejected(
    code_len: u64,
    code_digest_nonzero: bool,
    caller_stack_bytes: u64,
    callee_stack_bytes: u64,
    max_stack_budget: u64,
    call_depth: u32,
    max_call_depth: u32,
)
    requires
        caller_stack_bytes > max_stack_budget
            || (caller_stack_bytes as int) + (callee_stack_bytes as int)
                > (max_stack_budget as int),
    ensures
        !spec_linked_callee_window_policy_valid(
            code_len,
            code_digest_nonzero,
            caller_stack_bytes,
            callee_stack_bytes,
            max_stack_budget,
            call_depth,
            max_call_depth,
        ),
{
}

/// Universal refutation: any `max_call_depth` outside `1..=LINKED_MAX_CALL_DEPTH (64)`
/// NEVER satisfies [`spec_linked_callee_window_policy_valid`] and can NEVER mint
/// [`VerifiedLinkedCalleeWitness`].
pub proof fn lemma_linked_callee_invalid_max_depth_rejected(
    code_len: u64,
    code_digest_nonzero: bool,
    caller_stack_bytes: u64,
    callee_stack_bytes: u64,
    max_stack_budget: u64,
    call_depth: u32,
    max_call_depth: u32,
)
    requires
        max_call_depth == 0u32 || max_call_depth > LINKED_MAX_CALL_DEPTH,
    ensures
        !spec_linked_callee_window_policy_valid(
            code_len,
            code_digest_nonzero,
            caller_stack_bytes,
            callee_stack_bytes,
            max_stack_budget,
            call_depth,
            max_call_depth,
        ),
{
}

/// Universal refutation: any call depth at or above `max_call_depth` NEVER satisfies
/// [`spec_linked_callee_window_policy_valid`] and can NEVER mint
/// [`VerifiedLinkedCalleeWitness`].
pub proof fn lemma_linked_callee_call_depth_exceeded_rejected(
    code_len: u64,
    code_digest_nonzero: bool,
    caller_stack_bytes: u64,
    callee_stack_bytes: u64,
    max_stack_budget: u64,
    call_depth: u32,
    max_call_depth: u32,
)
    requires
        call_depth >= max_call_depth,
    ensures
        !spec_linked_callee_window_policy_valid(
            code_len,
            code_digest_nonzero,
            caller_stack_bytes,
            callee_stack_bytes,
            max_stack_budget,
            call_depth,
            max_call_depth,
        ),
{
}

/// Soundness extraction: a valid linked-callee window policy guarantees bounded non-empty
/// code, non-zero code digest, overflow-free composed stack sum within `max_stack_budget`,
/// and overflow-free incremented call depth within `max_call_depth <= 64`.
pub proof fn lemma_linked_callee_window_policy_valid_implies_all_invariants(
    code_len: u64,
    code_digest_nonzero: bool,
    caller_stack_bytes: u64,
    callee_stack_bytes: u64,
    max_stack_budget: u64,
    call_depth: u32,
    max_call_depth: u32,
)
    requires
        spec_linked_callee_window_policy_valid(
            code_len,
            code_digest_nonzero,
            caller_stack_bytes,
            callee_stack_bytes,
            max_stack_budget,
            call_depth,
            max_call_depth,
        ),
    ensures
        code_len >= 1u64,
        code_len <= LINKED_MAX_CALLEE_CODE_BYTES,
        code_digest_nonzero,
        (caller_stack_bytes as int) + (callee_stack_bytes as int) <= (max_stack_budget as int),
        (caller_stack_bytes as int) + (callee_stack_bytes as int) <= (u64::MAX as int),
        max_call_depth >= 1u32,
        max_call_depth <= LINKED_MAX_CALL_DEPTH,
        (call_depth as int) + 1 <= (max_call_depth as int),
        (call_depth as int) + 1 <= (LINKED_MAX_CALL_DEPTH as int),
{
}

/// Universal refutation: any hot-swap with mismatched `spec_id` (`!spec_id_eq`) NEVER
/// satisfies [`spec_store_hotswap_subsumption_policy_valid`] and can NEVER mint
/// [`VerifiedHotswapSubsumptionWitness`].
pub proof fn lemma_hotswap_spec_id_mismatch_rejected(
    spec_id_eq: bool,
    old_generation: u64,
    new_generation: u64,
    old_stack_budget: u64,
    new_stack_bytes: u64,
    old_ct_level: u8,
    new_ct_level: u8,
    new_code_bound_admitted: bool,
)
    requires
        !spec_id_eq,
    ensures
        !spec_store_hotswap_subsumption_policy_valid(
            spec_id_eq,
            old_generation,
            new_generation,
            old_stack_budget,
            new_stack_bytes,
            old_ct_level,
            new_ct_level,
            new_code_bound_admitted,
        ),
{
}

/// Universal refutation: any generation overflow (`old_generation == u64::MAX`), replay,
/// rollback, or skipped generation (`new_generation != old_generation + 1`) NEVER
/// satisfies [`spec_store_hotswap_subsumption_policy_valid`] and can NEVER mint
/// [`VerifiedHotswapSubsumptionWitness`].
pub proof fn lemma_hotswap_generation_non_monotonic_or_overflow_rejected(
    spec_id_eq: bool,
    old_generation: u64,
    new_generation: u64,
    old_stack_budget: u64,
    new_stack_bytes: u64,
    old_ct_level: u8,
    new_ct_level: u8,
    new_code_bound_admitted: bool,
)
    requires
        old_generation == u64::MAX || (new_generation as int) != (old_generation as int) + 1,
    ensures
        !spec_store_hotswap_subsumption_policy_valid(
            spec_id_eq,
            old_generation,
            new_generation,
            old_stack_budget,
            new_stack_bytes,
            old_ct_level,
            new_ct_level,
            new_code_bound_admitted,
        ),
{
}

/// Universal refutation: any stack-budget regression (`new_stack_bytes > old_stack_budget`)
/// NEVER satisfies [`spec_store_hotswap_subsumption_policy_valid`] and can NEVER mint
/// [`VerifiedHotswapSubsumptionWitness`].
pub proof fn lemma_hotswap_stack_budget_regression_rejected(
    spec_id_eq: bool,
    old_generation: u64,
    new_generation: u64,
    old_stack_budget: u64,
    new_stack_bytes: u64,
    old_ct_level: u8,
    new_ct_level: u8,
    new_code_bound_admitted: bool,
)
    requires
        new_stack_bytes > old_stack_budget,
    ensures
        !spec_store_hotswap_subsumption_policy_valid(
            spec_id_eq,
            old_generation,
            new_generation,
            old_stack_budget,
            new_stack_bytes,
            old_ct_level,
            new_ct_level,
            new_code_bound_admitted,
        ),
{
}

/// Universal refutation: any constant-time assurance downgrade
/// (`new_ct_level < old_ct_level`) NEVER satisfies
/// [`spec_store_hotswap_subsumption_policy_valid`] and can NEVER mint
/// [`VerifiedHotswapSubsumptionWitness`].
pub proof fn lemma_hotswap_ct_downgrade_rejected(
    spec_id_eq: bool,
    old_generation: u64,
    new_generation: u64,
    old_stack_budget: u64,
    new_stack_bytes: u64,
    old_ct_level: u8,
    new_ct_level: u8,
    new_code_bound_admitted: bool,
)
    requires
        new_ct_level < old_ct_level,
    ensures
        !spec_store_hotswap_subsumption_policy_valid(
            spec_id_eq,
            old_generation,
            new_generation,
            old_stack_budget,
            new_stack_bytes,
            old_ct_level,
            new_ct_level,
            new_code_bound_admitted,
        ),
{
}

/// Universal refutation: any unadmitted replacement (`!new_code_bound_admitted`) NEVER
/// satisfies [`spec_store_hotswap_subsumption_policy_valid`] and can NEVER mint
/// [`VerifiedHotswapSubsumptionWitness`].
pub proof fn lemma_hotswap_unadmitted_code_rejected(
    spec_id_eq: bool,
    old_generation: u64,
    new_generation: u64,
    old_stack_budget: u64,
    new_stack_bytes: u64,
    old_ct_level: u8,
    new_ct_level: u8,
    new_code_bound_admitted: bool,
)
    requires
        !new_code_bound_admitted,
    ensures
        !spec_store_hotswap_subsumption_policy_valid(
            spec_id_eq,
            old_generation,
            new_generation,
            old_stack_budget,
            new_stack_bytes,
            old_ct_level,
            new_ct_level,
            new_code_bound_admitted,
        ),
{
}

/// Soundness extraction: a valid store hot-swap subsumption guarantees exact `spec_id`
/// equality, strict overflow-free `+1` generation monotonicity, non-widening stack usage,
/// non-downgrading CT level, and admitted code-bound replacement.
pub proof fn lemma_store_hotswap_subsumption_valid_implies_all_invariants(
    spec_id_eq: bool,
    old_generation: u64,
    new_generation: u64,
    old_stack_budget: u64,
    new_stack_bytes: u64,
    old_ct_level: u8,
    new_ct_level: u8,
    new_code_bound_admitted: bool,
)
    requires
        spec_store_hotswap_subsumption_policy_valid(
            spec_id_eq,
            old_generation,
            new_generation,
            old_stack_budget,
            new_stack_bytes,
            old_ct_level,
            new_ct_level,
            new_code_bound_admitted,
        ),
    ensures
        spec_id_eq,
        old_generation < u64::MAX,
        new_generation > old_generation,
        (new_generation as int) == (old_generation as int) + 1,
        new_stack_bytes <= old_stack_budget,
        new_ct_level >= old_ct_level,
        new_code_bound_admitted,
{
}

/// Universal refutation: any profile rank outside `1..=3` NEVER satisfies
/// [`spec_receipt_quorum_upgrade_policy_valid`] and can NEVER mint
/// [`VerifiedQuorumUpgradeWitness`].
pub proof fn lemma_quorum_invalid_profile_rank_rejected(
    profile_rank: u8,
    independent_kernels: u8,
    live_replayed: bool,
    dev_ci_key_used: bool,
    unpermitted_axioms: bool,
)
    requires
        profile_rank < QUORUM_MIN_PROFILE_RANK || profile_rank > QUORUM_MAX_PROFILE_RANK,
    ensures
        !spec_receipt_quorum_upgrade_policy_valid(
            profile_rank,
            independent_kernels,
            live_replayed,
            dev_ci_key_used,
            unpermitted_axioms,
        ),
{
}

/// Universal refutation: fewer than `QUORUM_REQUIRED_KERNELS (3)` independent kernels
/// NEVER satisfies [`spec_receipt_quorum_upgrade_policy_valid`] and can NEVER mint
/// [`VerifiedQuorumUpgradeWitness`].
pub proof fn lemma_quorum_insufficient_kernels_rejected(
    profile_rank: u8,
    independent_kernels: u8,
    live_replayed: bool,
    dev_ci_key_used: bool,
    unpermitted_axioms: bool,
)
    requires
        independent_kernels < QUORUM_REQUIRED_KERNELS,
    ensures
        !spec_receipt_quorum_upgrade_policy_valid(
            profile_rank,
            independent_kernels,
            live_replayed,
            dev_ci_key_used,
            unpermitted_axioms,
        ),
{
}

/// Universal refutation: any receipt lacking live kernel replay (`!live_replayed`) NEVER
/// satisfies [`spec_receipt_quorum_upgrade_policy_valid`] and can NEVER mint
/// [`VerifiedQuorumUpgradeWitness`].
pub proof fn lemma_quorum_not_live_replayed_rejected(
    profile_rank: u8,
    independent_kernels: u8,
    live_replayed: bool,
    dev_ci_key_used: bool,
    unpermitted_axioms: bool,
)
    requires
        !live_replayed,
    ensures
        !spec_receipt_quorum_upgrade_policy_valid(
            profile_rank,
            independent_kernels,
            live_replayed,
            dev_ci_key_used,
            unpermitted_axioms,
        ),
{
}

/// Universal refutation: any receipt signed with a dev/CI key (`dev_ci_key_used`) NEVER
/// satisfies [`spec_receipt_quorum_upgrade_policy_valid`] and can NEVER mint
/// [`VerifiedQuorumUpgradeWitness`].
pub proof fn lemma_quorum_dev_ci_key_rejected(
    profile_rank: u8,
    independent_kernels: u8,
    live_replayed: bool,
    dev_ci_key_used: bool,
    unpermitted_axioms: bool,
)
    requires
        dev_ci_key_used,
    ensures
        !spec_receipt_quorum_upgrade_policy_valid(
            profile_rank,
            independent_kernels,
            live_replayed,
            dev_ci_key_used,
            unpermitted_axioms,
        ),
{
}

/// Universal refutation: any receipt carrying unpermitted axioms (`unpermitted_axioms`)
/// NEVER satisfies [`spec_receipt_quorum_upgrade_policy_valid`] and can NEVER mint
/// [`VerifiedQuorumUpgradeWitness`].
pub proof fn lemma_quorum_unpermitted_axioms_rejected(
    profile_rank: u8,
    independent_kernels: u8,
    live_replayed: bool,
    dev_ci_key_used: bool,
    unpermitted_axioms: bool,
)
    requires
        unpermitted_axioms,
    ensures
        !spec_receipt_quorum_upgrade_policy_valid(
            profile_rank,
            independent_kernels,
            live_replayed,
            dev_ci_key_used,
            unpermitted_axioms,
        ),
{
}

/// Soundness extraction: a valid receipt quorum upgrade guarantees closed profile rank
/// `1..=3`, triple-kernel quorum (`>= 3`), live replay, zero dev/CI key use, and zero
/// unpermitted axioms.
pub proof fn lemma_receipt_quorum_upgrade_valid_implies_all_invariants(
    profile_rank: u8,
    independent_kernels: u8,
    live_replayed: bool,
    dev_ci_key_used: bool,
    unpermitted_axioms: bool,
)
    requires
        spec_receipt_quorum_upgrade_policy_valid(
            profile_rank,
            independent_kernels,
            live_replayed,
            dev_ci_key_used,
            unpermitted_axioms,
        ),
    ensures
        profile_rank >= QUORUM_MIN_PROFILE_RANK,
        profile_rank <= QUORUM_MAX_PROFILE_RANK,
        independent_kernels >= QUORUM_REQUIRED_KERNELS,
        live_replayed,
        !dev_ci_key_used,
        !unpermitted_axioms,
{
}

} // verus!

/// Verus-verified linked-callee window, composed stack budget, and call-depth policy
/// validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedLinkedCalleeWitness)` is returned IFF:
/// 1. `1 <= code_len <= LINKED_MAX_CALLEE_CODE_BYTES (1_048_576)`,
/// 2. `code_digest_nonzero == true`,
/// 3. `caller_stack_bytes <= max_stack_budget` AND
///    `callee_stack_bytes <= max_stack_budget - caller_stack_bytes` (zero `u64` overflow), AND
/// 4. `1 <= max_call_depth <= LINKED_MAX_CALL_DEPTH (64)` AND `call_depth < max_call_depth`.
///
/// Fails closed with the exact deterministic [`CoreLinkedAdmissionError`] variant for the
/// first violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_linked_callee_window_policy_valid(
                code_len,
                code_digest_nonzero,
                caller_stack_bytes,
                callee_stack_bytes,
                max_stack_budget,
                call_depth,
                max_call_depth,
            ),
            match res {
                Ok(w) => {
                    spec_linked_callee_window_policy_valid(
                        code_len,
                        code_digest_nonzero,
                        caller_stack_bytes,
                        callee_stack_bytes,
                        max_stack_budget,
                        call_depth,
                        max_call_depth,
                    )
                        && spec_linked_callee_witness_code_len(w) == code_len
                        && spec_linked_callee_witness_code_len(w) >= 1u64
                        && spec_linked_callee_witness_code_len(w) <= LINKED_MAX_CALLEE_CODE_BYTES
                        && (spec_linked_callee_witness_composed_stack_bytes(w) as int)
                            == (caller_stack_bytes as int) + (callee_stack_bytes as int)
                        && spec_linked_callee_witness_composed_stack_bytes(w) <= max_stack_budget
                        && (spec_linked_callee_witness_call_depth_after(w) as int)
                            == (call_depth as int) + 1
                        && spec_linked_callee_witness_call_depth_after(w) >= 1u32
                        && spec_linked_callee_witness_call_depth_after(w) <= max_call_depth
                        && spec_linked_callee_witness_call_depth_after(w) <= LINKED_MAX_CALL_DEPTH
                },
                Err(err) => {
                    !spec_linked_callee_window_policy_valid(
                        code_len,
                        code_digest_nonzero,
                        caller_stack_bytes,
                        callee_stack_bytes,
                        max_stack_budget,
                        call_depth,
                        max_call_depth,
                    )
                        && (
                            (err == CoreLinkedAdmissionError::EmptyCalleeCode && code_len == 0u64)
                            || (err == CoreLinkedAdmissionError::CalleeCodeTooLarge
                                && code_len > LINKED_MAX_CALLEE_CODE_BYTES)
                            || (err == CoreLinkedAdmissionError::ZeroCodeDigest
                                && code_len >= 1u64
                                && code_len <= LINKED_MAX_CALLEE_CODE_BYTES
                                && !code_digest_nonzero)
                            || (err == CoreLinkedAdmissionError::CallerStackExceedsBudget
                                && code_len >= 1u64
                                && code_len <= LINKED_MAX_CALLEE_CODE_BYTES
                                && code_digest_nonzero
                                && caller_stack_bytes > max_stack_budget)
                            || (err == CoreLinkedAdmissionError::ComposedStackBudgetExceeded
                                && code_len >= 1u64
                                && code_len <= LINKED_MAX_CALLEE_CODE_BYTES
                                && code_digest_nonzero
                                && caller_stack_bytes <= max_stack_budget
                                && callee_stack_bytes > max_stack_budget - caller_stack_bytes)
                            || (err == CoreLinkedAdmissionError::InvalidMaxCallDepth
                                && code_len >= 1u64
                                && code_len <= LINKED_MAX_CALLEE_CODE_BYTES
                                && code_digest_nonzero
                                && caller_stack_bytes <= max_stack_budget
                                && callee_stack_bytes <= max_stack_budget - caller_stack_bytes
                                && (max_call_depth == 0u32
                                    || max_call_depth > LINKED_MAX_CALL_DEPTH))
                            || (err == CoreLinkedAdmissionError::CallDepthExceeded
                                && code_len >= 1u64
                                && code_len <= LINKED_MAX_CALLEE_CODE_BYTES
                                && code_digest_nonzero
                                && caller_stack_bytes <= max_stack_budget
                                && callee_stack_bytes <= max_stack_budget - caller_stack_bytes
                                && max_call_depth >= 1u32
                                && max_call_depth <= LINKED_MAX_CALL_DEPTH
                                && call_depth >= max_call_depth)
                        )
                },
            },
    )
)]
pub fn verify_linked_callee_window_policy(
    code_len: u64,
    code_digest_nonzero: bool,
    caller_stack_bytes: u64,
    callee_stack_bytes: u64,
    max_stack_budget: u64,
    call_depth: u32,
    max_call_depth: u32,
) -> Result<VerifiedLinkedCalleeWitness, CoreLinkedAdmissionError> {
    if code_len == 0u64 {
        return Err(CoreLinkedAdmissionError::EmptyCalleeCode);
    }
    if code_len > LINKED_MAX_CALLEE_CODE_BYTES {
        return Err(CoreLinkedAdmissionError::CalleeCodeTooLarge);
    }
    if !code_digest_nonzero {
        return Err(CoreLinkedAdmissionError::ZeroCodeDigest);
    }
    if caller_stack_bytes > max_stack_budget {
        return Err(CoreLinkedAdmissionError::CallerStackExceedsBudget);
    }
    let remaining_stack: u64 = max_stack_budget - caller_stack_bytes;
    if callee_stack_bytes > remaining_stack {
        return Err(CoreLinkedAdmissionError::ComposedStackBudgetExceeded);
    }
    if max_call_depth == 0u32 || max_call_depth > LINKED_MAX_CALL_DEPTH {
        return Err(CoreLinkedAdmissionError::InvalidMaxCallDepth);
    }
    if call_depth >= max_call_depth {
        return Err(CoreLinkedAdmissionError::CallDepthExceeded);
    }
    let composed_stack_bytes: u64 = caller_stack_bytes + callee_stack_bytes;
    let call_depth_after: u32 = call_depth + 1u32;
    Ok(VerifiedLinkedCalleeWitness {
        code_len,
        composed_stack_bytes,
        call_depth_after,
    })
}

/// Verus-verified store hot-swap subsumption policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedHotswapSubsumptionWitness)` is returned IFF:
/// 1. `spec_id_eq == true`,
/// 2. `old_generation < u64::MAX` AND `new_generation == old_generation + 1`,
/// 3. `new_stack_bytes <= old_stack_budget`,
/// 4. `new_ct_level >= old_ct_level`, AND
/// 5. `new_code_bound_admitted == true`.
///
/// Fails closed with the exact deterministic [`CoreLinkedAdmissionError`] variant for the
/// first violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_store_hotswap_subsumption_policy_valid(
                spec_id_eq,
                old_generation,
                new_generation,
                old_stack_budget,
                new_stack_bytes,
                old_ct_level,
                new_ct_level,
                new_code_bound_admitted,
            ),
            match res {
                Ok(w) => {
                    spec_store_hotswap_subsumption_policy_valid(
                        spec_id_eq,
                        old_generation,
                        new_generation,
                        old_stack_budget,
                        new_stack_bytes,
                        old_ct_level,
                        new_ct_level,
                        new_code_bound_admitted,
                    )
                        && spec_hotswap_witness_new_generation(w) == new_generation
                        && (spec_hotswap_witness_new_generation(w) as int)
                            == (old_generation as int) + 1
                        && spec_hotswap_witness_new_generation(w) > old_generation
                        && spec_hotswap_witness_new_stack_bytes(w) == new_stack_bytes
                        && spec_hotswap_witness_new_stack_bytes(w) <= old_stack_budget
                        && spec_hotswap_witness_new_ct_level(w) == new_ct_level
                        && spec_hotswap_witness_new_ct_level(w) >= old_ct_level
                },
                Err(err) => {
                    !spec_store_hotswap_subsumption_policy_valid(
                        spec_id_eq,
                        old_generation,
                        new_generation,
                        old_stack_budget,
                        new_stack_bytes,
                        old_ct_level,
                        new_ct_level,
                        new_code_bound_admitted,
                    )
                        && (
                            (err == CoreLinkedAdmissionError::SpecIdMismatch && !spec_id_eq)
                            || (err == CoreLinkedAdmissionError::GenerationOverflow
                                && spec_id_eq
                                && old_generation == u64::MAX)
                            || (err == CoreLinkedAdmissionError::NonMonotonicGeneration
                                && spec_id_eq
                                && old_generation < u64::MAX
                                && (new_generation as int) != (old_generation as int) + 1)
                            || (err == CoreLinkedAdmissionError::StackBudgetRegression
                                && spec_id_eq
                                && old_generation < u64::MAX
                                && (new_generation as int) == (old_generation as int) + 1
                                && new_stack_bytes > old_stack_budget)
                            || (err == CoreLinkedAdmissionError::CtLevelDowngrade
                                && spec_id_eq
                                && old_generation < u64::MAX
                                && (new_generation as int) == (old_generation as int) + 1
                                && new_stack_bytes <= old_stack_budget
                                && new_ct_level < old_ct_level)
                            || (err == CoreLinkedAdmissionError::UnadmittedHotswapCode
                                && spec_id_eq
                                && old_generation < u64::MAX
                                && (new_generation as int) == (old_generation as int) + 1
                                && new_stack_bytes <= old_stack_budget
                                && new_ct_level >= old_ct_level
                                && !new_code_bound_admitted)
                        )
                },
            },
    )
)]
pub fn verify_store_hotswap_subsumption_policy(
    spec_id_eq: bool,
    old_generation: u64,
    new_generation: u64,
    old_stack_budget: u64,
    new_stack_bytes: u64,
    old_ct_level: u8,
    new_ct_level: u8,
    new_code_bound_admitted: bool,
) -> Result<VerifiedHotswapSubsumptionWitness, CoreLinkedAdmissionError> {
    if !spec_id_eq {
        return Err(CoreLinkedAdmissionError::SpecIdMismatch);
    }
    if old_generation == u64::MAX {
        return Err(CoreLinkedAdmissionError::GenerationOverflow);
    }
    let expected_generation: u64 = old_generation + 1u64;
    if new_generation != expected_generation {
        return Err(CoreLinkedAdmissionError::NonMonotonicGeneration);
    }
    if new_stack_bytes > old_stack_budget {
        return Err(CoreLinkedAdmissionError::StackBudgetRegression);
    }
    if new_ct_level < old_ct_level {
        return Err(CoreLinkedAdmissionError::CtLevelDowngrade);
    }
    if !new_code_bound_admitted {
        return Err(CoreLinkedAdmissionError::UnadmittedHotswapCode);
    }
    Ok(VerifiedHotswapSubsumptionWitness {
        new_generation,
        new_stack_bytes,
        new_ct_level,
    })
}

/// Verus-verified receipt quorum upgrade policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedQuorumUpgradeWitness)` is returned IFF:
/// 1. `QUORUM_MIN_PROFILE_RANK (1) <= profile_rank <= QUORUM_MAX_PROFILE_RANK (3)`,
/// 2. `independent_kernels >= QUORUM_REQUIRED_KERNELS (3)`,
/// 3. `live_replayed == true`,
/// 4. `dev_ci_key_used == false`, AND
/// 5. `unpermitted_axioms == false`.
///
/// Fails closed with the exact deterministic [`CoreLinkedAdmissionError`] variant for the
/// first violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_receipt_quorum_upgrade_policy_valid(
                profile_rank,
                independent_kernels,
                live_replayed,
                dev_ci_key_used,
                unpermitted_axioms,
            ),
            match res {
                Ok(w) => {
                    spec_receipt_quorum_upgrade_policy_valid(
                        profile_rank,
                        independent_kernels,
                        live_replayed,
                        dev_ci_key_used,
                        unpermitted_axioms,
                    )
                        && spec_quorum_witness_profile_rank(w) == profile_rank
                        && spec_quorum_witness_profile_rank(w) >= QUORUM_MIN_PROFILE_RANK
                        && spec_quorum_witness_profile_rank(w) <= QUORUM_MAX_PROFILE_RANK
                        && spec_quorum_witness_independent_kernels(w) == independent_kernels
                        && spec_quorum_witness_independent_kernels(w) >= QUORUM_REQUIRED_KERNELS
                        && spec_quorum_witness_live_replayed(w)
                },
                Err(err) => {
                    !spec_receipt_quorum_upgrade_policy_valid(
                        profile_rank,
                        independent_kernels,
                        live_replayed,
                        dev_ci_key_used,
                        unpermitted_axioms,
                    )
                        && (
                            (err == CoreLinkedAdmissionError::InvalidProfileRank
                                && (profile_rank < QUORUM_MIN_PROFILE_RANK
                                    || profile_rank > QUORUM_MAX_PROFILE_RANK))
                            || (err == CoreLinkedAdmissionError::InsufficientKernelQuorum
                                && profile_rank >= QUORUM_MIN_PROFILE_RANK
                                && profile_rank <= QUORUM_MAX_PROFILE_RANK
                                && independent_kernels < QUORUM_REQUIRED_KERNELS)
                            || (err == CoreLinkedAdmissionError::NotLiveReplayed
                                && profile_rank >= QUORUM_MIN_PROFILE_RANK
                                && profile_rank <= QUORUM_MAX_PROFILE_RANK
                                && independent_kernels >= QUORUM_REQUIRED_KERNELS
                                && !live_replayed)
                            || (err == CoreLinkedAdmissionError::DevCiKeyForbidden
                                && profile_rank >= QUORUM_MIN_PROFILE_RANK
                                && profile_rank <= QUORUM_MAX_PROFILE_RANK
                                && independent_kernels >= QUORUM_REQUIRED_KERNELS
                                && live_replayed
                                && dev_ci_key_used)
                            || (err == CoreLinkedAdmissionError::UnpermittedAxiomsPresent
                                && profile_rank >= QUORUM_MIN_PROFILE_RANK
                                && profile_rank <= QUORUM_MAX_PROFILE_RANK
                                && independent_kernels >= QUORUM_REQUIRED_KERNELS
                                && live_replayed
                                && !dev_ci_key_used
                                && unpermitted_axioms)
                        )
                },
            },
    )
)]
pub fn verify_receipt_quorum_upgrade_policy(
    profile_rank: u8,
    independent_kernels: u8,
    live_replayed: bool,
    dev_ci_key_used: bool,
    unpermitted_axioms: bool,
) -> Result<VerifiedQuorumUpgradeWitness, CoreLinkedAdmissionError> {
    if profile_rank < QUORUM_MIN_PROFILE_RANK || profile_rank > QUORUM_MAX_PROFILE_RANK {
        return Err(CoreLinkedAdmissionError::InvalidProfileRank);
    }
    if independent_kernels < QUORUM_REQUIRED_KERNELS {
        return Err(CoreLinkedAdmissionError::InsufficientKernelQuorum);
    }
    if !live_replayed {
        return Err(CoreLinkedAdmissionError::NotLiveReplayed);
    }
    if dev_ci_key_used {
        return Err(CoreLinkedAdmissionError::DevCiKeyForbidden);
    }
    if unpermitted_axioms {
        return Err(CoreLinkedAdmissionError::UnpermittedAxiomsPresent);
    }
    Ok(VerifiedQuorumUpgradeWitness {
        profile_rank,
        independent_kernels,
        live_replayed,
    })
}
