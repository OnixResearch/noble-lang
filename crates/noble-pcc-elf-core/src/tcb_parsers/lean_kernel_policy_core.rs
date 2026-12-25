//! Verus-verified `#![no_std]` CIC Kernel Replay Budget, Overlay/Axiom Isolation,
//! and Code-Bound Delta-Binding Admission Policy Core.
//!
//! Shifts `noble-verify-core`'s CIC kernel admission policies left into Verus SMT proofs:
//! - CIC replay budget bounds: strictly positive and bounded fuel (`1 <= fuel <= CIC_MAX_FUEL`),
//!   arena node capacity (`1 <= arena_nodes <= CIC_MAX_ARENA_NODES`), WHNF recursion depth
//!   (`1 <= max_whnf_depth <= CIC_MAX_WHNF_DEPTH`), and universe level ceiling
//!   (`max_universe_level <= CIC_MAX_UNIVERSE_LEVEL`).
//! - Overlay & axiom isolation: monomorphic root theorem, zero `sorryAx`, zero native axioms,
//!   observed axiom bitmask strictly within `CIC_PERMITTED_AXIOM_MASK (0x07)` (`propext`,
//!   `Classical.choice`, `Quot.sound`), non-zero base-closure and overlay-root digests, and
//!   strictly disjoint overlay namespace (`!overlay_shadows_base`).
//! - Code-bound delta-binding admission: non-empty bounded symbol code bytes
//!   (`1 <= code_len <= CIC_MAX_SYMBOL_BYTES`), non-zero expected-code and meaning-closure
//!   digests, and exact equality across code digest, meaning closure, and consumer statement.
//!
//! Single-source design: every executable function has exactly one body, annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the exact same safe POD-only Rust
//! code is verified by Verus (`--no-cheating`) and compiled by `rustc` for bare-metal
//! targets with zero code duplication, zero raw pointers, zero `unsafe`, zero proof
//! bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Maximum permitted CIC kernel replay step fuel (`16_777_216`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_FUEL: u64 = 16_777_216u64;

/// Maximum permitted CIC expression arena node capacity (`1_048_576`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_ARENA_NODES: u64 = 1_048_576u64;

/// Maximum permitted CIC WHNF reduction recursion depth (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_WHNF_DEPTH: u32 = 4096u32;

/// Maximum permitted CIC universe level (`64`; level `0` = `Prop` is valid).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_UNIVERSE_LEVEL: u32 = 64u32;

/// Permitted Lean 4.35 axiom bitmask (`0x07`):
/// bit 0 = `propext`, bit 1 = `Classical.choice`, bit 2 = `Quot.sound`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_PERMITTED_AXIOM_MASK: u32 = 0x07u32;

/// Maximum permitted symbol code byte length for delta-binding admission (`16_777_216`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_SYMBOL_BYTES: u64 = 16_777_216u64;

/// Closed fail-closed error enum for CIC replay budget, overlay/axiom isolation,
/// and code-bound delta-binding policy verification checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreCicPolicyError {
    ZeroFuel,
    FuelExceeded,
    ZeroArenaNodes,
    ArenaNodesExceeded,
    ZeroWhnfDepth,
    WhnfDepthExceeded,
    UniverseLevelExceeded,
    NonMonomorphicRoot,
    ForbiddenSorryAxiom,
    ForbiddenNativeAxiom,
    UnpermittedAxiomBit,
    ZeroBaseClosureDigest,
    ZeroOverlayRootDigest,
    OverlayShadowsBase,
    EmptyCodeBytes,
    CodeBytesExceeded,
    ZeroExpectedCodeDigest,
    ZeroMeaningClosureDigest,
    CodeDigestMismatch,
    MeaningClosureMismatch,
    StatementMismatch,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_cic_replay_budget_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::lean_kernel_policy_core::VerifiedCicBudgetWitness;
/// let _forged = VerifiedCicBudgetWitness {
///     fuel: 4_000_000,
///     arena_nodes: 500_000,
///     max_whnf_depth: 256,
///     max_universe_level: 16,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::lean_kernel_policy_core::VerifiedCicBudgetWitness;
/// let _forged_overflow = VerifiedCicBudgetWitness {
///     fuel: 0,
///     arena_nodes: 2_000_000,
///     max_whnf_depth: 0,
///     max_universe_level: 128,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicBudgetWitness {
    fuel: u64,
    arena_nodes: u64,
    max_whnf_depth: u32,
    max_universe_level: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicBudgetWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_budget_witness_fuel(*self))
    )]
    pub const fn fuel(&self) -> u64 {
        self.fuel
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_budget_witness_arena_nodes(*self))
    )]
    pub const fn arena_nodes(&self) -> u64 {
        self.arena_nodes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_budget_witness_max_whnf_depth(*self))
    )]
    pub const fn max_whnf_depth(&self) -> u32 {
        self.max_whnf_depth
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_budget_witness_max_universe_level(*self))
    )]
    pub const fn max_universe_level(&self) -> u32 {
        self.max_universe_level
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_cic_overlay_axiom_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::lean_kernel_policy_core::VerifiedCicOverlayWitness;
/// let _forged = VerifiedCicOverlayWitness {
///     observed_axiom_mask: 0x07,
///     base_closure_nonzero: true,
///     overlay_root_nonzero: true,
///     root_is_monomorphic_thm: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::lean_kernel_policy_core::VerifiedCicOverlayWitness;
/// let _forged_unpermitted_axiom = VerifiedCicOverlayWitness {
///     observed_axiom_mask: 0x08,
///     base_closure_nonzero: false,
///     overlay_root_nonzero: false,
///     root_is_monomorphic_thm: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicOverlayWitness {
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    root_is_monomorphic_thm: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicOverlayWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_overlay_witness_observed_axiom_mask(*self))
    )]
    pub const fn observed_axiom_mask(&self) -> u32 {
        self.observed_axiom_mask
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_overlay_witness_base_closure_nonzero(*self))
    )]
    pub const fn base_closure_nonzero(&self) -> bool {
        self.base_closure_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_overlay_witness_overlay_root_nonzero(*self))
    )]
    pub const fn overlay_root_nonzero(&self) -> bool {
        self.overlay_root_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_overlay_witness_root_is_monomorphic_thm(*self))
    )]
    pub const fn root_is_monomorphic_thm(&self) -> bool {
        self.root_is_monomorphic_thm
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_cic_delta_binding_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::lean_kernel_policy_core::VerifiedCicDeltaBindingWitness;
/// let _forged = VerifiedCicDeltaBindingWitness {
///     code_len: 64,
///     code_digest_eq: true,
///     meaning_closure_eq: true,
///     statement_eq: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::lean_kernel_policy_core::VerifiedCicDeltaBindingWitness;
/// let _forged_mismatched = VerifiedCicDeltaBindingWitness {
///     code_len: 0,
///     code_digest_eq: false,
///     meaning_closure_eq: false,
///     statement_eq: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicDeltaBindingWitness {
    code_len: u64,
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicDeltaBindingWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_delta_witness_code_len(*self))
    )]
    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_delta_witness_code_digest_eq(*self))
    )]
    pub const fn code_digest_eq(&self) -> bool {
        self.code_digest_eq
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_delta_witness_meaning_closure_eq(*self))
    )]
    pub const fn meaning_closure_eq(&self) -> bool {
        self.meaning_closure_eq
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cic_delta_witness_statement_eq(*self))
    )]
    pub const fn statement_eq(&self) -> bool {
        self.statement_eq
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_cic_budget_witness_fuel(w: VerifiedCicBudgetWitness) -> u64 {
    w.fuel
}

pub closed spec fn spec_cic_budget_witness_arena_nodes(w: VerifiedCicBudgetWitness) -> u64 {
    w.arena_nodes
}

pub closed spec fn spec_cic_budget_witness_max_whnf_depth(w: VerifiedCicBudgetWitness) -> u32 {
    w.max_whnf_depth
}

pub closed spec fn spec_cic_budget_witness_max_universe_level(w: VerifiedCicBudgetWitness) -> u32 {
    w.max_universe_level
}

pub closed spec fn spec_cic_overlay_witness_observed_axiom_mask(
    w: VerifiedCicOverlayWitness,
) -> u32 {
    w.observed_axiom_mask
}

pub closed spec fn spec_cic_overlay_witness_base_closure_nonzero(
    w: VerifiedCicOverlayWitness,
) -> bool {
    w.base_closure_nonzero
}

pub closed spec fn spec_cic_overlay_witness_overlay_root_nonzero(
    w: VerifiedCicOverlayWitness,
) -> bool {
    w.overlay_root_nonzero
}

pub closed spec fn spec_cic_overlay_witness_root_is_monomorphic_thm(
    w: VerifiedCicOverlayWitness,
) -> bool {
    w.root_is_monomorphic_thm
}

pub closed spec fn spec_cic_delta_witness_code_len(w: VerifiedCicDeltaBindingWitness) -> u64 {
    w.code_len
}

pub closed spec fn spec_cic_delta_witness_code_digest_eq(
    w: VerifiedCicDeltaBindingWitness,
) -> bool {
    w.code_digest_eq
}

pub closed spec fn spec_cic_delta_witness_meaning_closure_eq(
    w: VerifiedCicDeltaBindingWitness,
) -> bool {
    w.meaning_closure_eq
}

pub closed spec fn spec_cic_delta_witness_statement_eq(w: VerifiedCicDeltaBindingWitness) -> bool {
    w.statement_eq
}

/// Fuel bound predicate: `1 <= fuel <= CIC_MAX_FUEL`.
pub open spec fn spec_cic_fuel_in_range(fuel: u64) -> bool {
    fuel >= 1u64 && fuel <= CIC_MAX_FUEL
}

/// Arena node capacity bound predicate: `1 <= arena_nodes <= CIC_MAX_ARENA_NODES`.
pub open spec fn spec_cic_arena_nodes_in_range(arena_nodes: u64) -> bool {
    arena_nodes >= 1u64 && arena_nodes <= CIC_MAX_ARENA_NODES
}

/// WHNF recursion depth bound predicate: `1 <= max_whnf_depth <= CIC_MAX_WHNF_DEPTH`.
pub open spec fn spec_cic_whnf_depth_in_range(max_whnf_depth: u32) -> bool {
    max_whnf_depth >= 1u32 && max_whnf_depth <= CIC_MAX_WHNF_DEPTH
}

/// Universe level ceiling predicate: `max_universe_level <= CIC_MAX_UNIVERSE_LEVEL`.
pub open spec fn spec_cic_universe_level_in_range(max_universe_level: u32) -> bool {
    max_universe_level <= CIC_MAX_UNIVERSE_LEVEL
}

/// Complete CIC replay budget policy validity predicate.
pub open spec fn spec_cic_replay_budget_valid(
    fuel: u64,
    arena_nodes: u64,
    max_whnf_depth: u32,
    max_universe_level: u32,
) -> bool {
    spec_cic_fuel_in_range(fuel)
        && spec_cic_arena_nodes_in_range(arena_nodes)
        && spec_cic_whnf_depth_in_range(max_whnf_depth)
        && spec_cic_universe_level_in_range(max_universe_level)
}

/// Permitted axiom bitmask predicate: no bits outside `CIC_PERMITTED_AXIOM_MASK (0x07)` are set.
pub open spec fn spec_cic_axiom_mask_permitted(observed_axiom_mask: u32) -> bool {
    (observed_axiom_mask & !CIC_PERMITTED_AXIOM_MASK) == 0u32
}

/// Non-zero digest predicate across base-closure and overlay-root digests.
pub open spec fn spec_cic_overlay_digests_nonzero(
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
) -> bool {
    base_closure_nonzero && overlay_root_nonzero
}

/// Complete CIC overlay and axiom isolation policy validity predicate.
pub open spec fn spec_cic_overlay_axiom_valid(
    root_is_monomorphic_thm: bool,
    has_sorry: bool,
    has_native_axiom: bool,
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    overlay_shadows_base: bool,
) -> bool {
    root_is_monomorphic_thm
        && !has_sorry
        && !has_native_axiom
        && spec_cic_axiom_mask_permitted(observed_axiom_mask)
        && spec_cic_overlay_digests_nonzero(base_closure_nonzero, overlay_root_nonzero)
        && !overlay_shadows_base
}

/// Symbol code length bound predicate: `1 <= code_len <= CIC_MAX_SYMBOL_BYTES`.
pub open spec fn spec_cic_code_len_in_range(code_len: u64) -> bool {
    code_len >= 1u64 && code_len <= CIC_MAX_SYMBOL_BYTES
}

/// Non-zero digest predicate across expected-code and meaning-closure digests.
pub open spec fn spec_cic_delta_digests_nonzero(
    expected_code_nonzero: bool,
    meaning_closure_nonzero: bool,
) -> bool {
    expected_code_nonzero && meaning_closure_nonzero
}

/// Exact equality predicate across code digest, meaning closure, and consumer statement.
pub open spec fn spec_cic_delta_bindings_equal(
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
) -> bool {
    code_digest_eq && meaning_closure_eq && statement_eq
}

/// Complete CIC code-bound delta-binding admission policy validity predicate.
pub open spec fn spec_cic_delta_binding_valid(
    code_len: u64,
    expected_code_nonzero: bool,
    meaning_closure_nonzero: bool,
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
) -> bool {
    spec_cic_code_len_in_range(code_len)
        && spec_cic_delta_digests_nonzero(expected_code_nonzero, meaning_closure_nonzero)
        && spec_cic_delta_bindings_equal(code_digest_eq, meaning_closure_eq, statement_eq)
}

/// Universal refutation: zero or oversized fuel (`fuel == 0 || fuel > CIC_MAX_FUEL`)
/// NEVER satisfies [`spec_cic_replay_budget_valid`] and can NEVER mint
/// [`VerifiedCicBudgetWitness`].
pub proof fn lemma_cic_budget_invalid_fuel_rejected(
    fuel: u64,
    arena_nodes: u64,
    max_whnf_depth: u32,
    max_universe_level: u32,
)
    requires
        fuel == 0u64 || fuel > CIC_MAX_FUEL,
    ensures
        !spec_cic_fuel_in_range(fuel),
        !spec_cic_replay_budget_valid(fuel, arena_nodes, max_whnf_depth, max_universe_level),
{
}

/// Universal refutation: zero or oversized arena node capacity
/// (`arena_nodes == 0 || arena_nodes > CIC_MAX_ARENA_NODES`) NEVER satisfies
/// [`spec_cic_replay_budget_valid`] and can NEVER mint [`VerifiedCicBudgetWitness`].
pub proof fn lemma_cic_budget_invalid_arena_nodes_rejected(
    fuel: u64,
    arena_nodes: u64,
    max_whnf_depth: u32,
    max_universe_level: u32,
)
    requires
        arena_nodes == 0u64 || arena_nodes > CIC_MAX_ARENA_NODES,
    ensures
        !spec_cic_arena_nodes_in_range(arena_nodes),
        !spec_cic_replay_budget_valid(fuel, arena_nodes, max_whnf_depth, max_universe_level),
{
}

/// Universal refutation: zero or oversized WHNF recursion depth
/// (`max_whnf_depth == 0 || max_whnf_depth > CIC_MAX_WHNF_DEPTH`) NEVER satisfies
/// [`spec_cic_replay_budget_valid`] and can NEVER mint [`VerifiedCicBudgetWitness`].
pub proof fn lemma_cic_budget_invalid_whnf_depth_rejected(
    fuel: u64,
    arena_nodes: u64,
    max_whnf_depth: u32,
    max_universe_level: u32,
)
    requires
        max_whnf_depth == 0u32 || max_whnf_depth > CIC_MAX_WHNF_DEPTH,
    ensures
        !spec_cic_whnf_depth_in_range(max_whnf_depth),
        !spec_cic_replay_budget_valid(fuel, arena_nodes, max_whnf_depth, max_universe_level),
{
}

/// Universal refutation: any universe level above `CIC_MAX_UNIVERSE_LEVEL (64)`
/// NEVER satisfies [`spec_cic_replay_budget_valid`] and can NEVER mint
/// [`VerifiedCicBudgetWitness`].
pub proof fn lemma_cic_budget_universe_level_exceeded_rejected(
    fuel: u64,
    arena_nodes: u64,
    max_whnf_depth: u32,
    max_universe_level: u32,
)
    requires
        max_universe_level > CIC_MAX_UNIVERSE_LEVEL,
    ensures
        !spec_cic_universe_level_in_range(max_universe_level),
        !spec_cic_replay_budget_valid(fuel, arena_nodes, max_whnf_depth, max_universe_level),
{
}

/// Soundness extraction: a valid CIC replay budget guarantees all 4 positive/bounded
/// resource ceilings hold simultaneously.
pub proof fn lemma_cic_replay_budget_valid_implies_all_bounds(
    fuel: u64,
    arena_nodes: u64,
    max_whnf_depth: u32,
    max_universe_level: u32,
)
    requires
        spec_cic_replay_budget_valid(fuel, arena_nodes, max_whnf_depth, max_universe_level),
    ensures
        1u64 <= fuel && fuel <= CIC_MAX_FUEL,
        1u64 <= arena_nodes && arena_nodes <= CIC_MAX_ARENA_NODES,
        1u32 <= max_whnf_depth && max_whnf_depth <= CIC_MAX_WHNF_DEPTH,
        max_universe_level <= CIC_MAX_UNIVERSE_LEVEL,
{
}

/// Exact bit-vector characterization of `CIC_PERMITTED_AXIOM_MASK (0x07)`:
/// clearing all unpermitted bits is equivalent to subset retention under `0x07` and
/// to `observed_axiom_mask <= 0x07`.
pub proof fn lemma_cic_permitted_axiom_mask_equiv(observed_axiom_mask: u32)
    ensures
        spec_cic_axiom_mask_permitted(observed_axiom_mask)
            <==> ((observed_axiom_mask & CIC_PERMITTED_AXIOM_MASK) == observed_axiom_mask),
        spec_cic_axiom_mask_permitted(observed_axiom_mask)
            <==> (observed_axiom_mask <= CIC_PERMITTED_AXIOM_MASK),
{
    assert(
        ((observed_axiom_mask & !0x07u32) == 0u32)
            <==> ((observed_axiom_mask & 0x07u32) == observed_axiom_mask)
    ) by (bit_vector);
    assert(
        ((observed_axiom_mask & !0x07u32) == 0u32) <==> (observed_axiom_mask <= 0x07u32)
    ) by (bit_vector);
}

/// Universal refutation: any non-monomorphic root (`!root_is_monomorphic_thm`)
/// NEVER satisfies [`spec_cic_overlay_axiom_valid`] and can NEVER mint
/// [`VerifiedCicOverlayWitness`].
pub proof fn lemma_cic_overlay_non_monomorphic_root_rejected(
    root_is_monomorphic_thm: bool,
    has_sorry: bool,
    has_native_axiom: bool,
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    overlay_shadows_base: bool,
)
    requires
        !root_is_monomorphic_thm,
    ensures
        !spec_cic_overlay_axiom_valid(
            root_is_monomorphic_thm,
            has_sorry,
            has_native_axiom,
            observed_axiom_mask,
            base_closure_nonzero,
            overlay_root_nonzero,
            overlay_shadows_base,
        ),
{
}

/// Universal refutation: any proof closure referencing `sorryAx` (`has_sorry == true`)
/// NEVER satisfies [`spec_cic_overlay_axiom_valid`] and can NEVER mint
/// [`VerifiedCicOverlayWitness`].
pub proof fn lemma_cic_overlay_sorry_axiom_rejected(
    root_is_monomorphic_thm: bool,
    has_sorry: bool,
    has_native_axiom: bool,
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    overlay_shadows_base: bool,
)
    requires
        has_sorry,
    ensures
        !spec_cic_overlay_axiom_valid(
            root_is_monomorphic_thm,
            has_sorry,
            has_native_axiom,
            observed_axiom_mask,
            base_closure_nonzero,
            overlay_root_nonzero,
            overlay_shadows_base,
        ),
{
}

/// Universal refutation: any proof closure referencing a native axiom
/// (`has_native_axiom == true`, e.g., `Lean.ofReduceBool`) NEVER satisfies
/// [`spec_cic_overlay_axiom_valid`] and can NEVER mint [`VerifiedCicOverlayWitness`].
pub proof fn lemma_cic_overlay_native_axiom_rejected(
    root_is_monomorphic_thm: bool,
    has_sorry: bool,
    has_native_axiom: bool,
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    overlay_shadows_base: bool,
)
    requires
        has_native_axiom,
    ensures
        !spec_cic_overlay_axiom_valid(
            root_is_monomorphic_thm,
            has_sorry,
            has_native_axiom,
            observed_axiom_mask,
            base_closure_nonzero,
            overlay_root_nonzero,
            overlay_shadows_base,
        ),
{
}

/// Universal refutation: any observed axiom bit outside `CIC_PERMITTED_AXIOM_MASK (0x07)`
/// NEVER satisfies [`spec_cic_overlay_axiom_valid`] and can NEVER mint
/// [`VerifiedCicOverlayWitness`].
pub proof fn lemma_cic_overlay_unpermitted_axiom_bit_rejected(
    root_is_monomorphic_thm: bool,
    has_sorry: bool,
    has_native_axiom: bool,
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    overlay_shadows_base: bool,
)
    requires
        (observed_axiom_mask & !CIC_PERMITTED_AXIOM_MASK) != 0u32,
    ensures
        !spec_cic_axiom_mask_permitted(observed_axiom_mask),
        observed_axiom_mask > CIC_PERMITTED_AXIOM_MASK,
        !spec_cic_overlay_axiom_valid(
            root_is_monomorphic_thm,
            has_sorry,
            has_native_axiom,
            observed_axiom_mask,
            base_closure_nonzero,
            overlay_root_nonzero,
            overlay_shadows_base,
        ),
{
    lemma_cic_permitted_axiom_mask_equiv(observed_axiom_mask);
}

/// Universal refutation: if EITHER the base-closure digest or overlay-root digest is zero,
/// [`spec_cic_overlay_axiom_valid`] NEVER holds and [`VerifiedCicOverlayWitness`] can NEVER
/// be minted.
pub proof fn lemma_cic_overlay_zero_digest_rejected(
    root_is_monomorphic_thm: bool,
    has_sorry: bool,
    has_native_axiom: bool,
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    overlay_shadows_base: bool,
)
    requires
        !base_closure_nonzero || !overlay_root_nonzero,
    ensures
        !spec_cic_overlay_digests_nonzero(base_closure_nonzero, overlay_root_nonzero),
        !spec_cic_overlay_axiom_valid(
            root_is_monomorphic_thm,
            has_sorry,
            has_native_axiom,
            observed_axiom_mask,
            base_closure_nonzero,
            overlay_root_nonzero,
            overlay_shadows_base,
        ),
{
}

/// Universal refutation: any overlay shadowing a base environment declaration
/// (`overlay_shadows_base == true`) NEVER satisfies [`spec_cic_overlay_axiom_valid`]
/// and can NEVER mint [`VerifiedCicOverlayWitness`].
pub proof fn lemma_cic_overlay_shadows_base_rejected(
    root_is_monomorphic_thm: bool,
    has_sorry: bool,
    has_native_axiom: bool,
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    overlay_shadows_base: bool,
)
    requires
        overlay_shadows_base,
    ensures
        !spec_cic_overlay_axiom_valid(
            root_is_monomorphic_thm,
            has_sorry,
            has_native_axiom,
            observed_axiom_mask,
            base_closure_nonzero,
            overlay_root_nonzero,
            overlay_shadows_base,
        ),
{
}

/// Soundness extraction: a valid CIC overlay/axiom policy guarantees all 7 isolation
/// invariants hold simultaneously and `observed_axiom_mask <= CIC_PERMITTED_AXIOM_MASK`.
pub proof fn lemma_cic_overlay_axiom_valid_implies_all_seven_invariants(
    root_is_monomorphic_thm: bool,
    has_sorry: bool,
    has_native_axiom: bool,
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    overlay_shadows_base: bool,
)
    requires
        spec_cic_overlay_axiom_valid(
            root_is_monomorphic_thm,
            has_sorry,
            has_native_axiom,
            observed_axiom_mask,
            base_closure_nonzero,
            overlay_root_nonzero,
            overlay_shadows_base,
        ),
    ensures
        root_is_monomorphic_thm,
        !has_sorry,
        !has_native_axiom,
        (observed_axiom_mask & !CIC_PERMITTED_AXIOM_MASK) == 0u32,
        observed_axiom_mask <= CIC_PERMITTED_AXIOM_MASK,
        base_closure_nonzero,
        overlay_root_nonzero,
        !overlay_shadows_base,
{
    lemma_cic_permitted_axiom_mask_equiv(observed_axiom_mask);
}

/// Universal refutation: empty or oversized symbol code bytes
/// (`code_len == 0 || code_len > CIC_MAX_SYMBOL_BYTES`) NEVER satisfy
/// [`spec_cic_delta_binding_valid`] and can NEVER mint [`VerifiedCicDeltaBindingWitness`].
pub proof fn lemma_cic_delta_invalid_code_len_rejected(
    code_len: u64,
    expected_code_nonzero: bool,
    meaning_closure_nonzero: bool,
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
)
    requires
        code_len == 0u64 || code_len > CIC_MAX_SYMBOL_BYTES,
    ensures
        !spec_cic_code_len_in_range(code_len),
        !spec_cic_delta_binding_valid(
            code_len,
            expected_code_nonzero,
            meaning_closure_nonzero,
            code_digest_eq,
            meaning_closure_eq,
            statement_eq,
        ),
{
}

/// Universal refutation: if EITHER the expected-code digest or meaning-closure digest is zero,
/// [`spec_cic_delta_binding_valid`] NEVER holds and [`VerifiedCicDeltaBindingWitness`] can NEVER
/// be minted.
pub proof fn lemma_cic_delta_zero_digest_rejected(
    code_len: u64,
    expected_code_nonzero: bool,
    meaning_closure_nonzero: bool,
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
)
    requires
        !expected_code_nonzero || !meaning_closure_nonzero,
    ensures
        !spec_cic_delta_digests_nonzero(expected_code_nonzero, meaning_closure_nonzero),
        !spec_cic_delta_binding_valid(
            code_len,
            expected_code_nonzero,
            meaning_closure_nonzero,
            code_digest_eq,
            meaning_closure_eq,
            statement_eq,
        ),
{
}

/// Universal refutation: any code digest mismatch (`!code_digest_eq`) NEVER satisfies
/// [`spec_cic_delta_binding_valid`] and can NEVER mint [`VerifiedCicDeltaBindingWitness`].
pub proof fn lemma_cic_delta_code_digest_mismatch_rejected(
    code_len: u64,
    expected_code_nonzero: bool,
    meaning_closure_nonzero: bool,
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
)
    requires
        !code_digest_eq,
    ensures
        !spec_cic_delta_bindings_equal(code_digest_eq, meaning_closure_eq, statement_eq),
        !spec_cic_delta_binding_valid(
            code_len,
            expected_code_nonzero,
            meaning_closure_nonzero,
            code_digest_eq,
            meaning_closure_eq,
            statement_eq,
        ),
{
}

/// Universal refutation: any meaning-closure digest mismatch (`!meaning_closure_eq`) NEVER
/// satisfies [`spec_cic_delta_binding_valid`] and can NEVER mint
/// [`VerifiedCicDeltaBindingWitness`].
pub proof fn lemma_cic_delta_meaning_closure_mismatch_rejected(
    code_len: u64,
    expected_code_nonzero: bool,
    meaning_closure_nonzero: bool,
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
)
    requires
        !meaning_closure_eq,
    ensures
        !spec_cic_delta_bindings_equal(code_digest_eq, meaning_closure_eq, statement_eq),
        !spec_cic_delta_binding_valid(
            code_len,
            expected_code_nonzero,
            meaning_closure_nonzero,
            code_digest_eq,
            meaning_closure_eq,
            statement_eq,
        ),
{
}

/// Universal refutation: any consumer statement mismatch (`!statement_eq`) NEVER satisfies
/// [`spec_cic_delta_binding_valid`] and can NEVER mint [`VerifiedCicDeltaBindingWitness`].
pub proof fn lemma_cic_delta_statement_mismatch_rejected(
    code_len: u64,
    expected_code_nonzero: bool,
    meaning_closure_nonzero: bool,
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
)
    requires
        !statement_eq,
    ensures
        !spec_cic_delta_bindings_equal(code_digest_eq, meaning_closure_eq, statement_eq),
        !spec_cic_delta_binding_valid(
            code_len,
            expected_code_nonzero,
            meaning_closure_nonzero,
            code_digest_eq,
            meaning_closure_eq,
            statement_eq,
        ),
{
}

/// Soundness extraction: a valid CIC code-bound delta-binding policy guarantees bounded
/// non-empty code length, non-zero digests, and exact code/closure/statement equality.
pub proof fn lemma_cic_delta_binding_valid_implies_all_six_invariants(
    code_len: u64,
    expected_code_nonzero: bool,
    meaning_closure_nonzero: bool,
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
)
    requires
        spec_cic_delta_binding_valid(
            code_len,
            expected_code_nonzero,
            meaning_closure_nonzero,
            code_digest_eq,
            meaning_closure_eq,
            statement_eq,
        ),
    ensures
        1u64 <= code_len && code_len <= CIC_MAX_SYMBOL_BYTES,
        expected_code_nonzero,
        meaning_closure_nonzero,
        code_digest_eq,
        meaning_closure_eq,
        statement_eq,
{
}

} // verus!

/// Verus-verified CIC replay budget policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedCicBudgetWitness)` is returned IFF:
/// 1. `1 <= fuel <= CIC_MAX_FUEL`,
/// 2. `1 <= arena_nodes <= CIC_MAX_ARENA_NODES`,
/// 3. `1 <= max_whnf_depth <= CIC_MAX_WHNF_DEPTH`, AND
/// 4. `max_universe_level <= CIC_MAX_UNIVERSE_LEVEL`.
///
/// Fails closed with the exact deterministic [`CoreCicPolicyError`] variant for the first
/// violated bound.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_cic_replay_budget_valid(
                fuel,
                arena_nodes,
                max_whnf_depth,
                max_universe_level,
            ),
            match res {
                Ok(w) => {
                    spec_cic_replay_budget_valid(
                        fuel,
                        arena_nodes,
                        max_whnf_depth,
                        max_universe_level,
                    )
                        && spec_cic_budget_witness_fuel(w) == fuel
                        && spec_cic_budget_witness_fuel(w) >= 1u64
                        && spec_cic_budget_witness_fuel(w) <= CIC_MAX_FUEL
                        && spec_cic_budget_witness_arena_nodes(w) == arena_nodes
                        && spec_cic_budget_witness_arena_nodes(w) >= 1u64
                        && spec_cic_budget_witness_arena_nodes(w) <= CIC_MAX_ARENA_NODES
                        && spec_cic_budget_witness_max_whnf_depth(w) == max_whnf_depth
                        && spec_cic_budget_witness_max_whnf_depth(w) >= 1u32
                        && spec_cic_budget_witness_max_whnf_depth(w) <= CIC_MAX_WHNF_DEPTH
                        && spec_cic_budget_witness_max_universe_level(w) == max_universe_level
                        && spec_cic_budget_witness_max_universe_level(w)
                            <= CIC_MAX_UNIVERSE_LEVEL
                },
                Err(err) => {
                    !spec_cic_replay_budget_valid(
                        fuel,
                        arena_nodes,
                        max_whnf_depth,
                        max_universe_level,
                    )
                        && (
                            (err == CoreCicPolicyError::ZeroFuel && fuel == 0u64)
                            || (err == CoreCicPolicyError::FuelExceeded && fuel > CIC_MAX_FUEL)
                            || (err == CoreCicPolicyError::ZeroArenaNodes
                                && spec_cic_fuel_in_range(fuel)
                                && arena_nodes == 0u64)
                            || (err == CoreCicPolicyError::ArenaNodesExceeded
                                && spec_cic_fuel_in_range(fuel)
                                && arena_nodes > CIC_MAX_ARENA_NODES)
                            || (err == CoreCicPolicyError::ZeroWhnfDepth
                                && spec_cic_fuel_in_range(fuel)
                                && spec_cic_arena_nodes_in_range(arena_nodes)
                                && max_whnf_depth == 0u32)
                            || (err == CoreCicPolicyError::WhnfDepthExceeded
                                && spec_cic_fuel_in_range(fuel)
                                && spec_cic_arena_nodes_in_range(arena_nodes)
                                && max_whnf_depth > CIC_MAX_WHNF_DEPTH)
                            || (err == CoreCicPolicyError::UniverseLevelExceeded
                                && spec_cic_fuel_in_range(fuel)
                                && spec_cic_arena_nodes_in_range(arena_nodes)
                                && spec_cic_whnf_depth_in_range(max_whnf_depth)
                                && max_universe_level > CIC_MAX_UNIVERSE_LEVEL)
                        )
                },
            },
    )
)]
pub fn verify_cic_replay_budget_policy(
    fuel: u64,
    arena_nodes: u64,
    max_whnf_depth: u32,
    max_universe_level: u32,
) -> Result<VerifiedCicBudgetWitness, CoreCicPolicyError> {
    if fuel == 0u64 {
        return Err(CoreCicPolicyError::ZeroFuel);
    }
    if fuel > CIC_MAX_FUEL {
        return Err(CoreCicPolicyError::FuelExceeded);
    }
    if arena_nodes == 0u64 {
        return Err(CoreCicPolicyError::ZeroArenaNodes);
    }
    if arena_nodes > CIC_MAX_ARENA_NODES {
        return Err(CoreCicPolicyError::ArenaNodesExceeded);
    }
    if max_whnf_depth == 0u32 {
        return Err(CoreCicPolicyError::ZeroWhnfDepth);
    }
    if max_whnf_depth > CIC_MAX_WHNF_DEPTH {
        return Err(CoreCicPolicyError::WhnfDepthExceeded);
    }
    if max_universe_level > CIC_MAX_UNIVERSE_LEVEL {
        return Err(CoreCicPolicyError::UniverseLevelExceeded);
    }
    Ok(VerifiedCicBudgetWitness {
        fuel,
        arena_nodes,
        max_whnf_depth,
        max_universe_level,
    })
}

/// Verus-verified CIC overlay and axiom isolation policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedCicOverlayWitness)` is returned IFF:
/// 1. `root_is_monomorphic_thm == true`,
/// 2. `has_sorry == false` and `has_native_axiom == false`,
/// 3. `(observed_axiom_mask & !CIC_PERMITTED_AXIOM_MASK) == 0`,
/// 4. Both `base_closure_nonzero` and `overlay_root_nonzero` hold, AND
/// 5. `overlay_shadows_base == false`.
///
/// Fails closed with the exact deterministic [`CoreCicPolicyError`] variant for the first
/// violated isolation condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_cic_overlay_axiom_valid(
                root_is_monomorphic_thm,
                has_sorry,
                has_native_axiom,
                observed_axiom_mask,
                base_closure_nonzero,
                overlay_root_nonzero,
                overlay_shadows_base,
            ),
            match res {
                Ok(w) => {
                    spec_cic_overlay_axiom_valid(
                        root_is_monomorphic_thm,
                        has_sorry,
                        has_native_axiom,
                        observed_axiom_mask,
                        base_closure_nonzero,
                        overlay_root_nonzero,
                        overlay_shadows_base,
                    )
                        && spec_cic_overlay_witness_observed_axiom_mask(w) == observed_axiom_mask
                        && spec_cic_axiom_mask_permitted(
                            spec_cic_overlay_witness_observed_axiom_mask(w),
                        )
                        && spec_cic_overlay_witness_base_closure_nonzero(w)
                        && spec_cic_overlay_witness_overlay_root_nonzero(w)
                        && spec_cic_overlay_witness_root_is_monomorphic_thm(w)
                },
                Err(err) => {
                    !spec_cic_overlay_axiom_valid(
                        root_is_monomorphic_thm,
                        has_sorry,
                        has_native_axiom,
                        observed_axiom_mask,
                        base_closure_nonzero,
                        overlay_root_nonzero,
                        overlay_shadows_base,
                    )
                        && (
                            (err == CoreCicPolicyError::NonMonomorphicRoot
                                && !root_is_monomorphic_thm)
                            || (err == CoreCicPolicyError::ForbiddenSorryAxiom
                                && root_is_monomorphic_thm
                                && has_sorry)
                            || (err == CoreCicPolicyError::ForbiddenNativeAxiom
                                && root_is_monomorphic_thm
                                && !has_sorry
                                && has_native_axiom)
                            || (err == CoreCicPolicyError::UnpermittedAxiomBit
                                && root_is_monomorphic_thm
                                && !has_sorry
                                && !has_native_axiom
                                && !spec_cic_axiom_mask_permitted(observed_axiom_mask))
                            || (err == CoreCicPolicyError::ZeroBaseClosureDigest
                                && root_is_monomorphic_thm
                                && !has_sorry
                                && !has_native_axiom
                                && spec_cic_axiom_mask_permitted(observed_axiom_mask)
                                && !base_closure_nonzero)
                            || (err == CoreCicPolicyError::ZeroOverlayRootDigest
                                && root_is_monomorphic_thm
                                && !has_sorry
                                && !has_native_axiom
                                && spec_cic_axiom_mask_permitted(observed_axiom_mask)
                                && base_closure_nonzero
                                && !overlay_root_nonzero)
                            || (err == CoreCicPolicyError::OverlayShadowsBase
                                && root_is_monomorphic_thm
                                && !has_sorry
                                && !has_native_axiom
                                && spec_cic_axiom_mask_permitted(observed_axiom_mask)
                                && spec_cic_overlay_digests_nonzero(
                                    base_closure_nonzero,
                                    overlay_root_nonzero,
                                )
                                && overlay_shadows_base)
                        )
                },
            },
    )
)]
pub fn verify_cic_overlay_axiom_policy(
    root_is_monomorphic_thm: bool,
    has_sorry: bool,
    has_native_axiom: bool,
    observed_axiom_mask: u32,
    base_closure_nonzero: bool,
    overlay_root_nonzero: bool,
    overlay_shadows_base: bool,
) -> Result<VerifiedCicOverlayWitness, CoreCicPolicyError> {
    if !root_is_monomorphic_thm {
        return Err(CoreCicPolicyError::NonMonomorphicRoot);
    }
    if has_sorry {
        return Err(CoreCicPolicyError::ForbiddenSorryAxiom);
    }
    if has_native_axiom {
        return Err(CoreCicPolicyError::ForbiddenNativeAxiom);
    }
    if (observed_axiom_mask & !CIC_PERMITTED_AXIOM_MASK) != 0u32 {
        return Err(CoreCicPolicyError::UnpermittedAxiomBit);
    }
    if !base_closure_nonzero {
        return Err(CoreCicPolicyError::ZeroBaseClosureDigest);
    }
    if !overlay_root_nonzero {
        return Err(CoreCicPolicyError::ZeroOverlayRootDigest);
    }
    if overlay_shadows_base {
        return Err(CoreCicPolicyError::OverlayShadowsBase);
    }
    Ok(VerifiedCicOverlayWitness {
        observed_axiom_mask,
        base_closure_nonzero,
        overlay_root_nonzero,
        root_is_monomorphic_thm,
    })
}

/// Verus-verified CIC code-bound delta-binding admission policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedCicDeltaBindingWitness)` is returned IFF:
/// 1. `1 <= code_len <= CIC_MAX_SYMBOL_BYTES`,
/// 2. Both `expected_code_nonzero` and `meaning_closure_nonzero` hold, AND
/// 3. All three exact bindings (`code_digest_eq`, `meaning_closure_eq`, `statement_eq`) hold.
///
/// Fails closed with the exact deterministic [`CoreCicPolicyError`] variant for the first
/// violated admission condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_cic_delta_binding_valid(
                code_len,
                expected_code_nonzero,
                meaning_closure_nonzero,
                code_digest_eq,
                meaning_closure_eq,
                statement_eq,
            ),
            match res {
                Ok(w) => {
                    spec_cic_delta_binding_valid(
                        code_len,
                        expected_code_nonzero,
                        meaning_closure_nonzero,
                        code_digest_eq,
                        meaning_closure_eq,
                        statement_eq,
                    )
                        && spec_cic_delta_witness_code_len(w) == code_len
                        && spec_cic_delta_witness_code_len(w) >= 1u64
                        && spec_cic_delta_witness_code_len(w) <= CIC_MAX_SYMBOL_BYTES
                        && spec_cic_delta_witness_code_digest_eq(w)
                        && spec_cic_delta_witness_meaning_closure_eq(w)
                        && spec_cic_delta_witness_statement_eq(w)
                },
                Err(err) => {
                    !spec_cic_delta_binding_valid(
                        code_len,
                        expected_code_nonzero,
                        meaning_closure_nonzero,
                        code_digest_eq,
                        meaning_closure_eq,
                        statement_eq,
                    )
                        && (
                            (err == CoreCicPolicyError::EmptyCodeBytes && code_len == 0u64)
                            || (err == CoreCicPolicyError::CodeBytesExceeded
                                && code_len > CIC_MAX_SYMBOL_BYTES)
                            || (err == CoreCicPolicyError::ZeroExpectedCodeDigest
                                && spec_cic_code_len_in_range(code_len)
                                && !expected_code_nonzero)
                            || (err == CoreCicPolicyError::ZeroMeaningClosureDigest
                                && spec_cic_code_len_in_range(code_len)
                                && expected_code_nonzero
                                && !meaning_closure_nonzero)
                            || (err == CoreCicPolicyError::CodeDigestMismatch
                                && spec_cic_code_len_in_range(code_len)
                                && spec_cic_delta_digests_nonzero(
                                    expected_code_nonzero,
                                    meaning_closure_nonzero,
                                )
                                && !code_digest_eq)
                            || (err == CoreCicPolicyError::MeaningClosureMismatch
                                && spec_cic_code_len_in_range(code_len)
                                && spec_cic_delta_digests_nonzero(
                                    expected_code_nonzero,
                                    meaning_closure_nonzero,
                                )
                                && code_digest_eq
                                && !meaning_closure_eq)
                            || (err == CoreCicPolicyError::StatementMismatch
                                && spec_cic_code_len_in_range(code_len)
                                && spec_cic_delta_digests_nonzero(
                                    expected_code_nonzero,
                                    meaning_closure_nonzero,
                                )
                                && code_digest_eq
                                && meaning_closure_eq
                                && !statement_eq)
                        )
                },
            },
    )
)]
pub fn verify_cic_delta_binding_policy(
    code_len: u64,
    expected_code_nonzero: bool,
    meaning_closure_nonzero: bool,
    code_digest_eq: bool,
    meaning_closure_eq: bool,
    statement_eq: bool,
) -> Result<VerifiedCicDeltaBindingWitness, CoreCicPolicyError> {
    if code_len == 0u64 {
        return Err(CoreCicPolicyError::EmptyCodeBytes);
    }
    if code_len > CIC_MAX_SYMBOL_BYTES {
        return Err(CoreCicPolicyError::CodeBytesExceeded);
    }
    if !expected_code_nonzero {
        return Err(CoreCicPolicyError::ZeroExpectedCodeDigest);
    }
    if !meaning_closure_nonzero {
        return Err(CoreCicPolicyError::ZeroMeaningClosureDigest);
    }
    if !code_digest_eq {
        return Err(CoreCicPolicyError::CodeDigestMismatch);
    }
    if !meaning_closure_eq {
        return Err(CoreCicPolicyError::MeaningClosureMismatch);
    }
    if !statement_eq {
        return Err(CoreCicPolicyError::StatementMismatch);
    }
    Ok(VerifiedCicDeltaBindingWitness {
        code_len,
        code_digest_eq,
        meaning_closure_eq,
        statement_eq,
    })
}
