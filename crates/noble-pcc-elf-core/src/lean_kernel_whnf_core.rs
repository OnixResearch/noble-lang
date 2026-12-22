//! Verus-verified `#![no_std]` Lean 4.35 WHNF Reduction Step Guards (β, ζ, δ,
//! ι-recursor, K-like, structure-η, `Quot.lift`/`Quot.ind`, `Proj`, pinned `Nat`
//! literal arithmetic) & Fuel-Bounded `is_def_eq` Soundness Preserving `spec_def_eq`
//! (with `Sort 0`-Guarded Proof Irrelevance and Fail-Closed Fuel Exhaustion).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` with zero code duplication, zero `unsafe`,
//! zero proof bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::lean_kernel_level_core::{is_strict_prop_sort, LevelNode};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_level_core::{spec_eval_level, spec_layered_get, spec_layered_len, spec_level_dag_wf, LevelNodeKind};

/// Fail-closed error codes returned by the Verus-verified WHNF & `is_def_eq` core.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhnfCoreError {
    FuelExhausted,
    DepthExceeded,
    UniverseArityMismatch,
    ArithmeticOverflow,
    InvalidNatLit,
}

/// Closed enum enumerating all Lean 4.35 WHNF reduction rules admitted by `NoStdLeanKernel`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhnfRuleKind {
    Beta,
    ZetaLet,
    ZetaFVar,
    Delta,
    IotaRec,
    IotaKLike,
    StructEtaExpand,
    QuotLift,
    QuotInd,
    ProjReduce,
    NatLitExpand,
    NatBuiltinOp,
}

/// Closed enum mirroring `ExportDeclDetail::Def { hints }` reducibility priority.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreReducibilityHint {
    Abbrev,
    Regular(u32),
    Opaque,
}

/// Deterministic lazy-δ unfolding choice in `is_def_eq_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeltaUnfoldSide {
    UnfoldLeft,
    UnfoldRight,
    UnfoldNone,
}

/// Verified slice-offset layout for ι-recursor and K-like reduction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecReductionLayout {
    pub pm_end: usize,
    pub major_idx: usize,
    pub tail_start: usize,
}

/// Closed enum mirroring Lean 4.35 `QuotKind`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreQuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

/// Verified argument-offset layout for `Quot.lift` / `Quot.ind` reduction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuotReductionLayout {
    pub f_idx: usize,
    pub major_idx: usize,
    pub tail_start: usize,
}

/// Closed enum of the 8 pinned Lean 4.35 `Init.Nat.*` fast-path operations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreNatBuiltinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    Beq,
    Ble,
}

/// Verified result of evaluating a pinned `Nat.*` fast-path operation on concrete `u128`s.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NatBuiltinOutcome {
    NatVal(u128),
    BoolVal(bool),
    FallbackToCic,
}

/// Verified decision for `Sort 0`-guarded proof irrelevance inside `is_def_eq_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofIrrelDecision {
    /// One side is a `Sort` or `ForallE`, or the inferred type does not live in `Sort 0`.
    NotApplicable,
    /// Inferred type is provably `Sort 0` (`Prop`) under all valuations: apply proof irrelevance
    /// iff `is_def_eq(t_ty, s_ty)`.
    ApplyRequireTypesEq,
}

/// Single step justification token in the abstract fuel-bounded `is_def_eq` trace verifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefEqStepEvidence {
    /// Syntactic / hash-consed ID reflexivity (`lhs == rhs`).
    Refl,
    /// One WHNF reduction step on `lhs` (`lhs ->_whnf next_lhs`), then continue.
    WhnfLeft { next_lhs: u32, rule: WhnfRuleKind },
    /// One WHNF reduction step on `rhs` (`rhs ->_whnf next_rhs`), then continue.
    WhnfRight { next_rhs: u32, rule: WhnfRuleKind },
    /// `Sort 0`-guarded proof irrelevance: `lhs : t_ty`, `rhs : s_ty`, `t_ty : Sort 0`,
    /// reducing the goal to `t_ty ≡ s_ty`.
    ProofIrrel {
        t_ty: u32,
        s_ty: u32,
        sort_level: u32,
    },
    /// Function η or Structure η justified equivalence step.
    EtaEquiv { next_lhs: u32, next_rhs: u32 },
}

#[cfg(verus_keep_ghost)]
verus! {

/// Priority rank `(tier, height)` matching `KernelChecker::def_unfold_rank`.
pub open spec fn spec_hint_rank_tier(h: CoreReducibilityHint) -> int {
    match h {
        CoreReducibilityHint::Abbrev => 2int,
        CoreReducibilityHint::Regular(_) => 1int,
        CoreReducibilityHint::Opaque => 0int,
    }
}

pub open spec fn spec_hint_rank_height(h: CoreReducibilityHint) -> int {
    match h {
        CoreReducibilityHint::Abbrev => u32::MAX as int,
        CoreReducibilityHint::Regular(v) => v as int,
        CoreReducibilityHint::Opaque => 0int,
    }
}

pub open spec fn spec_hint_geq(l: CoreReducibilityHint, r: CoreReducibilityHint) -> bool {
    spec_hint_rank_tier(l) > spec_hint_rank_tier(r)
        || (spec_hint_rank_tier(l) == spec_hint_rank_tier(r)
            && spec_hint_rank_height(l) >= spec_hint_rank_height(r))
}

/// Exact mathematical specification of `Nat` exponentiation `base^exp`.
pub open spec fn spec_nat_pow(base: nat, exp: nat) -> nat
    decreases exp,
{
    if exp == 0nat {
        1nat
    } else {
        base * spec_nat_pow(base, (exp - 1) as nat)
    }
}

/// Exact Lean 4 `Nat` semantics for all 8 pinned builtin operations.
pub open spec fn spec_nat_op_sound(
    op: CoreNatBuiltinOp,
    nat_and_op_pinned: bool,
    a: u128,
    b: u128,
    out: NatBuiltinOutcome,
) -> bool {
    if !nat_and_op_pinned {
        out == NatBuiltinOutcome::FallbackToCic
    } else {
        match op {
            CoreNatBuiltinOp::Add => match out {
                NatBuiltinOutcome::NatVal(v) => (v as int) == (a as int) + (b as int),
                NatBuiltinOutcome::FallbackToCic => (a as int) + (b as int) > (u128::MAX as int),
                NatBuiltinOutcome::BoolVal(_) => false,
            },
            CoreNatBuiltinOp::Sub => match out {
                NatBuiltinOutcome::NatVal(v) =>
                    ((a >= b && (v as int) == (a as int) - (b as int))
                        || (a < b && v == 0u128)),
                _ => false,
            },
            CoreNatBuiltinOp::Mul => match out {
                NatBuiltinOutcome::NatVal(v) => (v as int) == (a as int) * (b as int),
                NatBuiltinOutcome::FallbackToCic => (a as int) * (b as int) > (u128::MAX as int),
                NatBuiltinOutcome::BoolVal(_) => false,
            },
            CoreNatBuiltinOp::Div => match out {
                NatBuiltinOutcome::NatVal(v) =>
                    ((b == 0u128 && v == 0u128)
                        || (b > 0u128 && (v as int) == (a as int) / (b as int))),
                _ => false,
            },
            CoreNatBuiltinOp::Mod => match out {
                NatBuiltinOutcome::NatVal(v) =>
                    ((b == 0u128 && v == a)
                        || (b > 0u128 && (v as int) == (a as int) % (b as int))),
                _ => false,
            },
            CoreNatBuiltinOp::Pow => match out {
                NatBuiltinOutcome::NatVal(v) =>
                    (b as int) <= (u32::MAX as int)
                    && (v as nat) == spec_nat_pow(a as nat, b as nat),
                NatBuiltinOutcome::FallbackToCic => true,
                NatBuiltinOutcome::BoolVal(_) => false,
            },
            CoreNatBuiltinOp::Beq => out == NatBuiltinOutcome::BoolVal(a == b),
            CoreNatBuiltinOp::Ble => out == NatBuiltinOutcome::BoolVal(a <= b),
        }
    }
}

/// Equivalence relation axioms on an abstract CIC definitional equality relation `spec_def_eq`.
pub open spec fn spec_def_eq_is_equivalence(spec_def_eq: spec_fn(u32, u32) -> bool) -> bool {
    (forall|x: u32| #![trigger spec_def_eq(x, x)] spec_def_eq(x, x))
        && (forall|x: u32, y: u32| #![trigger spec_def_eq(x, y)]
            spec_def_eq(x, y) ==> spec_def_eq(y, x))
        && (forall|x: u32, y: u32, z: u32| #![trigger spec_def_eq(x, y), spec_def_eq(y, z)]
            spec_def_eq(x, y) && spec_def_eq(y, z) ==> spec_def_eq(x, z))
}

/// Soundness of a single `DefEqStepEvidence` witness relative to `spec_def_eq` and the
/// universe level DAG (`base_levels`, `delta_levels`).
pub open spec fn spec_step_evidence_sound(
    spec_def_eq: spec_fn(u32, u32) -> bool,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    lhs: u32,
    rhs: u32,
    step: DefEqStepEvidence,
) -> bool {
    match step {
        DefEqStepEvidence::Refl => lhs == rhs,
        DefEqStepEvidence::WhnfLeft { next_lhs, rule: _ } => spec_def_eq(lhs, next_lhs),
        DefEqStepEvidence::WhnfRight { next_rhs, rule: _ } => spec_def_eq(rhs, next_rhs),
        DefEqStepEvidence::ProofIrrel {
            t_ty,
            s_ty,
            sort_level,
        } => {
            ((sort_level as int) < spec_layered_len(base_levels, delta_levels)
                && (forall|env: spec_fn(u32) -> nat|
                    #![trigger spec_eval_level(base_levels, delta_levels, sort_level as int, env)]
                    spec_eval_level(base_levels, delta_levels, sort_level as int, env) == 0nat)
                && spec_def_eq(t_ty, s_ty))
                ==> spec_def_eq(lhs, rhs)
        },
        DefEqStepEvidence::EtaEquiv { next_lhs, next_rhs } => {
            spec_def_eq(next_lhs, next_rhs) ==> spec_def_eq(lhs, rhs)
        },
    }
}

/// State-threaded soundness of every step traversed along a `DefEqStepEvidence` trace
/// starting from `(lhs, rhs)` at index `idx`.
///
/// Unlike a universal quantifier over arbitrary `(cur_l, cur_r)`, this threads the exact
/// active `(lhs, rhs)` pair produced by each transition so the hypothesis is genuinely
/// satisfiable by non-trivial CIC equivalence relations.
pub open spec fn spec_trace_steps_sound(
    spec_def_eq: spec_fn(u32, u32) -> bool,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    lhs: u32,
    rhs: u32,
    steps: Seq<DefEqStepEvidence>,
    idx: int,
) -> bool
    decreases (if idx < steps.len() { steps.len() - idx } else { 0 }),
{
    if lhs == rhs || idx < 0 || idx >= steps.len() {
        true
    } else {
        let step = steps[idx];
        spec_step_evidence_sound(spec_def_eq, base_levels, delta_levels, lhs, rhs, step)
            && match step {
                DefEqStepEvidence::Refl => true,
                DefEqStepEvidence::WhnfLeft { next_lhs, rule: _ } =>
                    spec_trace_steps_sound(
                        spec_def_eq, base_levels, delta_levels, next_lhs, rhs, steps, idx + 1,
                    ),
                DefEqStepEvidence::WhnfRight { next_rhs, rule: _ } =>
                    spec_trace_steps_sound(
                        spec_def_eq, base_levels, delta_levels, lhs, next_rhs, steps, idx + 1,
                    ),
                DefEqStepEvidence::ProofIrrel { t_ty, s_ty, sort_level: _ } =>
                    spec_trace_steps_sound(
                        spec_def_eq, base_levels, delta_levels, t_ty, s_ty, steps, idx + 1,
                    ),
                DefEqStepEvidence::EtaEquiv { next_lhs, next_rhs } =>
                    spec_trace_steps_sound(
                        spec_def_eq, base_levels, delta_levels, next_lhs, next_rhs, steps, idx + 1,
                    ),
            }
    }
}

/// Non-vacuity witness proving `spec_trace_steps_sound` is satisfied by a non-trivial
/// equivalence relation on a non-empty WHNF derivation trace.
proof fn lemma_trace_steps_sound_non_vacuous(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
)
    ensures
        exists|spec_def_eq: spec_fn(u32, u32) -> bool|
            spec_def_eq_is_equivalence(spec_def_eq)
            && !spec_def_eq(10u32, 30u32)
            && spec_trace_steps_sound(
                spec_def_eq,
                base_levels,
                delta_levels,
                10u32,
                20u32,
                seq![DefEqStepEvidence::WhnfLeft { next_lhs: 20u32, rule: WhnfRuleKind::Beta }],
                0int,
            ),
{
    let eq_rel = |a: u32, b: u32| (a == b) || (a == 10u32 && b == 20u32) || (a == 20u32 && b == 10u32);
    let steps = seq![DefEqStepEvidence::WhnfLeft { next_lhs: 20u32, rule: WhnfRuleKind::Beta }];
    assert(spec_def_eq_is_equivalence(eq_rel));
    assert(!eq_rel(10u32, 30u32));
    assert(spec_step_evidence_sound(eq_rel, base_levels, delta_levels, 10u32, 20u32, steps[0]));
    assert(spec_trace_steps_sound(eq_rel, base_levels, delta_levels, 20u32, 20u32, steps, 1int));
    assert(spec_trace_steps_sound(eq_rel, base_levels, delta_levels, 10u32, 20u32, steps, 0int));
}

/// Proves that `spec_nat_pow(base, a + b) == spec_nat_pow(base, a) * spec_nat_pow(base, b)`.
pub proof fn lemma_nat_pow_add(base: nat, a: nat, b: nat)
    ensures
        spec_nat_pow(base, a + b) == spec_nat_pow(base, a) * spec_nat_pow(base, b),
    decreases a,
{
    if a == 0nat {
        assert(0nat + b == b);
        assert(spec_nat_pow(base, 0nat) == 1nat);
    } else {
        let a1 = (a - 1) as nat;
        lemma_nat_pow_add(base, a1, b);
        assert(a + b == (a1 + b) + 1nat);
        assert(spec_nat_pow(base, a + b) == base * spec_nat_pow(base, a1 + b));
        assert(spec_nat_pow(base, a) == base * spec_nat_pow(base, a1));
        assert(base * (spec_nat_pow(base, a1) * spec_nat_pow(base, b))
            == (base * spec_nat_pow(base, a1)) * spec_nat_pow(base, b)) by (nonlinear_arith);
    }
}

/// Proves that `spec_nat_pow(base, 2 * k) == spec_nat_pow(base * base, k)`.
pub proof fn lemma_nat_pow_square(base: nat, k: nat)
    ensures
        spec_nat_pow(base, 2nat * k) == spec_nat_pow(base * base, k),
    decreases k,
{
    if k == 0nat {
        assert(2nat * 0nat == 0nat);
    } else {
        let k1 = (k - 1) as nat;
        lemma_nat_pow_square(base, k1);
        assert(2nat * k == 2nat * k1 + 2nat);
        assert(spec_nat_pow(base, 2nat * k) == base * spec_nat_pow(base, 2nat * k1 + 1nat));
        assert(spec_nat_pow(base, 2nat * k1 + 1nat) == base * spec_nat_pow(base, 2nat * k1));
        assert(spec_nat_pow(base * base, k) == (base * base) * spec_nat_pow(base * base, k1));
        assert(base * (base * spec_nat_pow(base, 2nat * k1))
            == (base * base) * spec_nat_pow(base, 2nat * k1)) by (nonlinear_arith);
    }
}

/// Predicate indicating step counter `steps` lies within fuel bound `max_steps`
/// (used for fuel-monotonicity postconditions matching `NobleKernelFuelMonotonicity.lean`).
pub open spec fn spec_fuel_within(steps: u64, max_steps: u64) -> bool {
    steps <= max_steps
}

/// Fuel-indexed acceptance specification for `verify_def_eq_trace_fuel_bounded`
/// (`r[MONOKERN-FUEL-01]`, mirroring `NobleKernelFuelMonotonicity.checkDefEqFuel`).
pub open spec fn spec_def_eq_trace_accepts(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    lhs: u32,
    rhs: u32,
    steps: Seq<DefEqStepEvidence>,
    idx: int,
    fuel: nat,
) -> bool
    decreases fuel,
{
    if fuel == 0nat {
        false
    } else if lhs == rhs {
        true
    } else if idx < 0 || idx >= steps.len() {
        false
    } else {
        let nf = (fuel - 1) as nat;
        match steps[idx] {
            DefEqStepEvidence::Refl => lhs == rhs,
            DefEqStepEvidence::WhnfLeft { next_lhs, rule: _ } =>
                spec_def_eq_trace_accepts(base_levels, delta_levels, next_lhs, rhs, steps, idx + 1, nf),
            DefEqStepEvidence::WhnfRight { next_rhs, rule: _ } =>
                spec_def_eq_trace_accepts(base_levels, delta_levels, lhs, next_rhs, steps, idx + 1, nf),
            DefEqStepEvidence::ProofIrrel { t_ty, s_ty, sort_level } =>
                (sort_level as int) < spec_layered_len(base_levels, delta_levels)
                    && (forall|env: spec_fn(u32) -> nat|
                        #![trigger spec_eval_level(base_levels, delta_levels, sort_level as int, env)]
                        spec_eval_level(base_levels, delta_levels, sort_level as int, env) == 0nat)
                    && spec_def_eq_trace_accepts(base_levels, delta_levels, t_ty, s_ty, steps, idx + 1, nf),
            DefEqStepEvidence::EtaEquiv { next_lhs, next_rhs } =>
                spec_def_eq_trace_accepts(base_levels, delta_levels, next_lhs, next_rhs, steps, idx + 1, nf),
        }
    }
}

/// Fuel monotonicity (`fuel1 <= fuel2`) for `spec_def_eq_trace_accepts`, matching
/// `NobleKernelFuelMonotonicity.checkDefEqFuel_fuel_mono`: raising fuel NEVER flips an
/// accepted definitional-equality trace to rejected, and `fuel == 0` ALWAYS fails closed.
pub proof fn lemma_def_eq_trace_fuel_mono(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    lhs: u32,
    rhs: u32,
    steps: Seq<DefEqStepEvidence>,
    idx: int,
    fuel1: nat,
    fuel2: nat,
)
    requires
        fuel1 <= fuel2,
        spec_def_eq_trace_accepts(base_levels, delta_levels, lhs, rhs, steps, idx, fuel1),
    ensures
        spec_def_eq_trace_accepts(base_levels, delta_levels, lhs, rhs, steps, idx, fuel2),
    decreases fuel1,
{
    if fuel1 == 0nat || lhs == rhs || idx < 0 || idx >= steps.len() {
    } else {
        let nf1 = (fuel1 - 1) as nat;
        let nf2 = (fuel2 - 1) as nat;
        match steps[idx] {
            DefEqStepEvidence::Refl => {}
            DefEqStepEvidence::WhnfLeft { next_lhs, rule: _ } => {
                lemma_def_eq_trace_fuel_mono(
                    base_levels, delta_levels, next_lhs, rhs, steps, idx + 1, nf1, nf2,
                );
            }
            DefEqStepEvidence::WhnfRight { next_rhs, rule: _ } => {
                lemma_def_eq_trace_fuel_mono(
                    base_levels, delta_levels, lhs, next_rhs, steps, idx + 1, nf1, nf2,
                );
            }
            DefEqStepEvidence::ProofIrrel { t_ty, s_ty, sort_level: _ } => {
                lemma_def_eq_trace_fuel_mono(
                    base_levels, delta_levels, t_ty, s_ty, steps, idx + 1, nf1, nf2,
                );
            }
            DefEqStepEvidence::EtaEquiv { next_lhs, next_rhs } => {
                lemma_def_eq_trace_fuel_mono(
                    base_levels, delta_levels, next_lhs, next_rhs, steps, idx + 1, nf1, nf2,
                );
            }
        }
    }
}

} // verus!

/// Enforces both logical recursion depth (`depth <= max_depth`) and explicit step fuel
/// (`steps < max_steps`) in one atomic fail-closed guard, with fuel monotonicity
/// (`r[MONOKERN-FUEL-01]`): any `max_steps2 >= max_steps` preserves the exact next step count.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next_steps) =>
                depth <= max_depth
                && steps < max_steps
                && (next_steps as int) == (steps as int) + 1
                && (forall|max_steps2: u64|
                    #![trigger spec_fuel_within(next_steps, max_steps2)]
                    max_steps <= max_steps2 ==> spec_fuel_within(next_steps, max_steps2)),
            Err(WhnfCoreError::DepthExceeded) => depth > max_depth,
            Err(WhnfCoreError::FuelExhausted) => depth <= max_depth && steps >= max_steps,
            Err(_) => false,
        },
))]
pub const fn step_def_eq_budget(
    steps: u64,
    max_steps: u64,
    depth: usize,
    max_depth: usize,
) -> Result<u64, WhnfCoreError> {
    if depth > max_depth {
        return Err(WhnfCoreError::DepthExceeded);
    }
    if steps >= max_steps {
        return Err(WhnfCoreError::FuelExhausted);
    }
    Ok(steps + 1u64)
}

/// Verified β-reduction batch arity: applies `min(lam_chain_len, arg_count)` binders in one
/// `instantiate_rev` pass with proved slice bounds `applied <= lam_chain_len && applied <= arg_count`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= lam_chain_len,
        res <= arg_count,
        (lam_chain_len > 0usize && arg_count > 0usize) ==> res >= 1usize,
        (lam_chain_len <= arg_count ==> res == lam_chain_len),
        (arg_count < lam_chain_len ==> res == arg_count),
))]
pub const fn compute_beta_batch_count(lam_chain_len: usize, arg_count: usize) -> usize {
    if lam_chain_len <= arg_count {
        lam_chain_len
    } else {
        arg_count
    }
}

/// Verified ζ-reduction guard for local let-bound `FVar(id)` substitution.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> has_local_val,
))]
pub const fn guard_zeta_fvar_step(has_local_val: bool) -> bool {
    has_local_val
}

/// Verified δ-unfolding guard for `Def` declarations (`try_unfold_def`):
/// - rejects universe arity mismatch fail-closed with `UniverseArityMismatch`,
/// - returns `Ok(false)` for non-`Def` or missing-value declarations,
/// - returns `Ok(true)` iff `is_def_kind && expected_lps == actual_us && has_value`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(true) => is_def_kind && has_value && expected_lps == actual_us,
            Ok(false) => !is_def_kind || (expected_lps == actual_us && !has_value),
            Err(WhnfCoreError::UniverseArityMismatch) => is_def_kind && expected_lps != actual_us,
            Err(_) => false,
        },
))]
pub const fn guard_delta_unfold(
    is_def_kind: bool,
    has_value: bool,
    expected_lps: usize,
    actual_us: usize,
) -> Result<bool, WhnfCoreError> {
    if !is_def_kind {
        return Ok(false);
    }
    if expected_lps != actual_us {
        return Err(WhnfCoreError::UniverseArityMismatch);
    }
    if !has_value {
        return Ok(false);
    }
    Ok(true)
}

/// Verified lazy-δ unfolding priority selector for `is_def_eq_core` (`Abbrev > Regular(h) > Opaque`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match (left_hint, right_hint) {
            (Some(lh), Some(rh)) =>
                (spec_hint_geq(lh, rh) && res == DeltaUnfoldSide::UnfoldLeft)
                || (!spec_hint_geq(lh, rh) && res == DeltaUnfoldSide::UnfoldRight),
            (Some(_), None) => res == DeltaUnfoldSide::UnfoldLeft,
            (None, Some(_)) => res == DeltaUnfoldSide::UnfoldRight,
            (None, None) => res == DeltaUnfoldSide::UnfoldNone,
        },
))]
pub fn choose_delta_unfold_side(
    left_hint: Option<CoreReducibilityHint>,
    right_hint: Option<CoreReducibilityHint>,
) -> DeltaUnfoldSide {
    match (left_hint, right_hint) {
        (Some(lh), Some(rh)) => {
            let (lt, lval) = match lh {
                CoreReducibilityHint::Abbrev => (2u8, u32::MAX),
                CoreReducibilityHint::Regular(v) => (1u8, v),
                CoreReducibilityHint::Opaque => (0u8, 0u32),
            };
            let (rt, rval) = match rh {
                CoreReducibilityHint::Abbrev => (2u8, u32::MAX),
                CoreReducibilityHint::Regular(v) => (1u8, v),
                CoreReducibilityHint::Opaque => (0u8, 0u32),
            };
            if lt > rt || (lt == rt && lval >= rval) {
                DeltaUnfoldSide::UnfoldLeft
            } else {
                DeltaUnfoldSide::UnfoldRight
            }
        }
        (Some(_), None) => DeltaUnfoldSide::UnfoldLeft,
        (None, Some(_)) => DeltaUnfoldSide::UnfoldRight,
        (None, None) => DeltaUnfoldSide::UnfoldNone,
    }
}

/// Verified checked layout calculation for ι-recursor & K-like reduction (`try_reduce_rec`).
///
/// Proves:
/// - rejects `actual_us != expected_lps` fail-closed (`UniverseArityMismatch`),
/// - zero silent `u64`/`usize` overflow across `num_params + num_motives + num_minors + num_indices`,
/// - when `Ok(Some(layout))`, guarantees exact slice bounds:
///   `num_params <= pm_end <= major_idx < args_len && tail_start == major_idx + 1 <= args_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some(lay)) =>
                actual_us == expected_lps
                && (num_params as int) <= (lay.pm_end as int)
                && (lay.pm_end as int) == (num_params as int) + (num_motives as int) + (num_minors as int)
                && (lay.major_idx as int) == (lay.pm_end as int) + (num_indices as int)
                && lay.major_idx < args_len
                && (lay.tail_start as int) == (lay.major_idx as int) + 1
                && lay.tail_start <= args_len,
            Ok(None) => actual_us == expected_lps,
            Err(WhnfCoreError::UniverseArityMismatch) => actual_us != expected_lps,
            Err(_) => false,
        },
))]
pub fn compute_rec_reduction_layout(
    num_params: u64,
    num_motives: u64,
    num_minors: u64,
    num_indices: u64,
    args_len: usize,
    expected_lps: usize,
    actual_us: usize,
) -> Result<Option<RecReductionLayout>, WhnfCoreError> {
    if actual_us != expected_lps {
        return Err(WhnfCoreError::UniverseArityMismatch);
    }
    if num_motives > u64::MAX - num_params {
        return Ok(None);
    }
    let pm0 = num_params + num_motives;
    if num_minors > u64::MAX - pm0 {
        return Ok(None);
    }
    let pm_end_u64 = pm0 + num_minors;
    if num_indices > u64::MAX - pm_end_u64 {
        return Ok(None);
    }
    let major_idx_u64 = pm_end_u64 + num_indices;
    if major_idx_u64 >= (args_len as u64) {
        return Ok(None);
    }
    let pm_end = pm_end_u64 as usize;
    let major_idx = major_idx_u64 as usize;
    let tail_start = major_idx + 1usize;
    Ok(Some(RecReductionLayout {
        pm_end,
        major_idx,
        tail_start,
    }))
}

/// Verified K-like reduction guard (e.g. `Eq.rec`): admits K-reduction ONLY when `k == true`,
/// there is exactly 1 zero-field rule on a non-mutual inductive (`all_len == 1`), the major
/// premise's type head matches `all[0]`, the constructor universe arity matches, AND the
/// constructor application type is definitionally equal to the major premise's type.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (
            k_flag
                && rules_len == 1usize
                && rule0_nfields == 0u64
                && all_len == 1usize
                && ind_name_matches_all0
                && ctor_lp_arity_matches
                && ctor_ty_def_eq_major_ty
        ),
))]
pub const fn guard_k_like_reduction(
    k_flag: bool,
    rules_len: usize,
    rule0_nfields: u64,
    all_len: usize,
    ind_name_matches_all0: bool,
    ctor_lp_arity_matches: bool,
    ctor_ty_def_eq_major_ty: bool,
) -> bool {
    k_flag
        && rules_len == 1usize
        && rule0_nfields == 0u64
        && all_len == 1usize
        && ind_name_matches_all0
        && ctor_lp_arity_matches
        && ctor_ty_def_eq_major_ty
}

/// Verified ι-recursor constructor field-slice bounds guard: checks exact
/// `major_args_len == num_params + rule_nfields` with zero overflow and returns
/// `(fields_start, fields_end)` satisfying `fields_start <= fields_end == major_args_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some((start, end)) =>
                (start as int) == (num_params as int)
                && (end as int) == (num_params as int) + (rule_nfields as int)
                && start <= end
                && end == major_args_len,
            None => (num_params as int) + (rule_nfields as int) != (major_args_len as int),
        },
))]
pub fn validate_iota_ctor_args(
    num_params: u64,
    rule_nfields: u64,
    major_args_len: usize,
) -> Option<(usize, usize)> {
    if rule_nfields > u64::MAX - num_params {
        return None;
    }
    let expected = num_params + rule_nfields;
    if expected != (major_args_len as u64) {
        return None;
    }
    Some((num_params as usize, major_args_len))
}

/// Verified structure-η expansion guard (`expand_structure_to_ctor`):
/// explicitly forbids η-expanding ANY `Prop` structure (`major_is_prop ==> !res`)!
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (
            is_struct_target
                && !major_is_prop
                && ty_ind_matches
                && (ty_args_len as u64) == num_params
        ),
        major_is_prop ==> !res,
))]
pub const fn guard_struct_eta_expand(
    is_struct_target: bool,
    major_is_prop: bool,
    ty_ind_matches: bool,
    ty_args_len: usize,
    num_params: u64,
) -> bool {
    is_struct_target
        && !major_is_prop
        && ty_ind_matches
        && (ty_args_len as u64) == num_params
}

/// Verified structure-η `is_def_eq` guard (`try_eta_struct`): checks structure eligibility,
/// exact `ctor_args_len == num_params + num_fields`, and `types_def_eq`, returning
/// `Some(num_params as usize)` with proved slice bounds for every field `0..num_fields`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(p) =>
                is_struct_target
                && types_def_eq
                && (p as int) == (num_params as int)
                && (num_params as int) + (num_fields as int) == (ctor_args_len as int),
            None =>
                !is_struct_target
                || !types_def_eq
                || (num_params as int) + (num_fields as int) != (ctor_args_len as int),
        },
))]
pub fn guard_struct_eta_def_eq(
    is_struct_target: bool,
    ctor_args_len: usize,
    num_params: u64,
    num_fields: u64,
    types_def_eq: bool,
) -> Option<usize> {
    if !is_struct_target || !types_def_eq {
        return None;
    }
    if num_fields > u64::MAX - num_params {
        return None;
    }
    let expected = num_params + num_fields;
    if expected != (ctor_args_len as u64) {
        return None;
    }
    Some(num_params as usize)
}

/// Verified `Quot.lift` / `Quot.ind` reduction guard (`try_reduce_quot`):
/// proves exact `(f_idx, major_idx, tail_start)` bounds and `major_args_len == 3` (`m_args[2]` safe).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(lay) =>
                major_is_quot_ctor
                && major_args_len == 3usize
                && lay.f_idx == 3usize
                && lay.f_idx < args_len
                && lay.major_idx < args_len
                && lay.tail_start == lay.major_idx + 1usize
                && lay.tail_start <= args_len
                && ((qkind == CoreQuotKind::Lift && lay.major_idx == 5usize)
                    || (qkind == CoreQuotKind::Ind && lay.major_idx == 4usize)),
            None =>
                qkind == CoreQuotKind::Type
                || qkind == CoreQuotKind::Ctor
                || !major_is_quot_ctor
                || major_args_len != 3usize
                || (qkind == CoreQuotKind::Lift && args_len <= 5usize)
                || (qkind == CoreQuotKind::Ind && args_len <= 4usize),
        },
))]
pub fn guard_quot_reduction(
    qkind: CoreQuotKind,
    args_len: usize,
    major_is_quot_ctor: bool,
    major_args_len: usize,
) -> Option<QuotReductionLayout> {
    let (f_idx, major_idx) = match qkind {
        CoreQuotKind::Lift => (3usize, 5usize),
        CoreQuotKind::Ind => (3usize, 4usize),
        CoreQuotKind::Type | CoreQuotKind::Ctor => return None,
    };
    if args_len <= major_idx || !major_is_quot_ctor || major_args_len != 3usize {
        return None;
    }
    Some(QuotReductionLayout {
        f_idx,
        major_idx,
        tail_start: major_idx + 1usize,
    })
}

/// Verified structure projection reduction guard (`try_reduce_proj`):
/// requires `ctor_induct == proj_type_name`, `proj_idx < num_fields`, and checked
/// `field_pos = num_params + proj_idx < ctor_args_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(field_pos) =>
                ctor_induct == proj_type_name
                && proj_idx < num_fields
                && (field_pos as int) == (num_params as int) + (proj_idx as int)
                && field_pos < ctor_args_len,
            None =>
                ctor_induct != proj_type_name
                || proj_idx >= num_fields
                || (num_params as int) + (proj_idx as int) >= (ctor_args_len as int),
        },
))]
pub fn guard_proj_reduction(
    ctor_induct: u32,
    proj_type_name: u32,
    proj_idx: u64,
    num_params: u64,
    num_fields: u64,
    ctor_args_len: usize,
) -> Option<usize> {
    if ctor_induct != proj_type_name || proj_idx >= num_fields {
        return None;
    }
    if proj_idx > u64::MAX - num_params {
        return None;
    }
    let pos_u64 = num_params + proj_idx;
    if pos_u64 >= (ctor_args_len as u64) {
        return None;
    }
    Some(pos_u64 as usize)
}

/// Verified overflow-free `u128` exponentiation by squaring matching mathematical `spec_nat_pow`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(v) => (v as nat) == spec_nat_pow(base as nat, exp as nat),
            None => true,
        },
))]
pub fn checked_pow_u128(base: u128, exp: u32) -> Option<u128> {
    let mut acc: u128 = 1u128;
    let mut cur_base: u128 = base;
    let mut cur_exp: u32 = exp;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            (acc as nat) * spec_nat_pow(cur_base as nat, cur_exp as nat)
                == spec_nat_pow(base as nat, exp as nat),
        decreases cur_exp,
    ))]
    while cur_exp > 0u32 {
        if (cur_exp % 2u32) == 1u32 {
            if cur_base != 0u128 && acc > u128::MAX / cur_base {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if cur_base != 0u128 {
                    assert(acc <= u128::MAX / cur_base);
                    assert((acc as int) * (cur_base as int) <= (u128::MAX as int)) by (nonlinear_arith)
                        requires acc <= u128::MAX / cur_base, cur_base > 0u128;
                }
            }
            let next_acc = acc * cur_base;
            let e_minus_1 = cur_exp - 1u32;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_nat_pow(cur_base as nat, cur_exp as nat)
                    == (cur_base as nat) * spec_nat_pow(cur_base as nat, e_minus_1 as nat));
                assert((next_acc as nat) * spec_nat_pow(cur_base as nat, e_minus_1 as nat)
                    == (acc as nat) * spec_nat_pow(cur_base as nat, cur_exp as nat)) by (nonlinear_arith)
                    requires
                        (next_acc as nat) == (acc as nat) * (cur_base as nat),
                        spec_nat_pow(cur_base as nat, cur_exp as nat)
                            == (cur_base as nat) * spec_nat_pow(cur_base as nat, e_minus_1 as nat);
            }
            acc = next_acc;
            cur_exp = e_minus_1;
        }
        if cur_exp > 0u32 {
            let half = cur_exp / 2u32;
            if cur_base != 0u128 && cur_base > u128::MAX / cur_base {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if cur_base != 0u128 {
                    assert((cur_base as int) * (cur_base as int) <= (u128::MAX as int)) by (nonlinear_arith)
                        requires cur_base <= u128::MAX / cur_base, cur_base > 0u128;
                }
                assert((cur_exp as nat) == 2nat * (half as nat));
                lemma_nat_pow_square(cur_base as nat, half as nat);
            }
            cur_base = cur_base * cur_base;
            cur_exp = half;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(cur_exp == 0u32);
        assert(spec_nat_pow(cur_base as nat, 0nat) == 1nat);
        assert((acc as nat) * 1nat == (acc as nat));
    }
    Some(acc)
}

/// Verified pinned Lean 4.35 `Nat.*` literal fast-path evaluator (`try_reduce_nat_builtin`).
///
/// Proves:
/// - if `!nat_and_op_pinned`, unconditionally returns `FallbackToCic` (shadowed `Nat.*` can
///   NEVER take the fast path),
/// - exact Lean 4 `Nat` arithmetic semantics (`Div(_, 0) == 0`, `Mod(a, 0) == a`, saturating
///   `Sub`, overflow-safe `Add`/`Mul`/`Pow` falling back to CIC instead of wrapping).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        spec_nat_op_sound(op, nat_and_op_pinned, a, b, res),
))]
pub fn eval_pinned_nat_builtin(
    op: CoreNatBuiltinOp,
    nat_and_op_pinned: bool,
    a: u128,
    b: u128,
) -> NatBuiltinOutcome {
    if !nat_and_op_pinned {
        return NatBuiltinOutcome::FallbackToCic;
    }
    match op {
        CoreNatBuiltinOp::Beq => NatBuiltinOutcome::BoolVal(a == b),
        CoreNatBuiltinOp::Ble => NatBuiltinOutcome::BoolVal(a <= b),
        CoreNatBuiltinOp::Add => {
            if b > u128::MAX - a {
                NatBuiltinOutcome::FallbackToCic
            } else {
                NatBuiltinOutcome::NatVal(a + b)
            }
        }
        CoreNatBuiltinOp::Sub => {
            if a >= b {
                NatBuiltinOutcome::NatVal(a - b)
            } else {
                NatBuiltinOutcome::NatVal(0u128)
            }
        }
        CoreNatBuiltinOp::Mul => {
            if b == 0u128 {
                NatBuiltinOutcome::NatVal(0u128)
            } else if a > u128::MAX / b {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((a as int) * (b as int) > (u128::MAX as int)) by (nonlinear_arith)
                        requires b > 0u128, a > u128::MAX / b;
                }
                NatBuiltinOutcome::FallbackToCic
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((a as int) * (b as int) <= (u128::MAX as int)) by (nonlinear_arith)
                        requires b > 0u128, a <= u128::MAX / b;
                }
                NatBuiltinOutcome::NatVal(a * b)
            }
        }
        CoreNatBuiltinOp::Div => {
            if b == 0u128 {
                NatBuiltinOutcome::NatVal(0u128)
            } else {
                NatBuiltinOutcome::NatVal(a / b)
            }
        }
        CoreNatBuiltinOp::Mod => {
            if b == 0u128 {
                NatBuiltinOutcome::NatVal(a)
            } else {
                NatBuiltinOutcome::NatVal(a % b)
            }
        }
        CoreNatBuiltinOp::Pow => {
            if b > (u32::MAX as u128) {
                NatBuiltinOutcome::FallbackToCic
            } else {
                match checked_pow_u128(a, b as u32) {
                    Some(v) => NatBuiltinOutcome::NatVal(v),
                    None => NatBuiltinOutcome::FallbackToCic,
                }
            }
        }
    }
}

/// Verified `Nat` literal expansion guard (`expand_nat_lit_step`):
/// rejects non-canonical decimal strings fail-closed (`Err(InvalidNatLit)`),
/// and refuses expansion if `Nat` is not pinned (`Ok(false)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(true) => is_canonical_decimal && is_pinned_nat,
            Ok(false) => is_canonical_decimal && !is_pinned_nat,
            Err(WhnfCoreError::InvalidNatLit) => !is_canonical_decimal,
            Err(_) => false,
        },
))]
pub const fn guard_nat_lit_expand(
    is_canonical_decimal: bool,
    is_pinned_nat: bool,
) -> Result<bool, WhnfCoreError> {
    if !is_canonical_decimal {
        return Err(WhnfCoreError::InvalidNatLit);
    }
    Ok(is_pinned_nat)
}

/// Verified `Sort 0`-guarded proof-irrelevance decision (`try_proof_irrel`):
/// composes directly with `lean_kernel_level_core::is_strict_prop_sort` to guarantee
/// proof irrelevance ONLY fires when neither side is `Sort`/`ForallE` AND the inferred
/// type lives strictly in `Sort 0` (`∀ env, eval(u, env) == 0`), NEVER for parametric `Sort u`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
    ensures
        match res {
            Ok(ProofIrrelDecision::ApplyRequireTypesEq) =>
                !lhs_is_sort_or_pi
                && !rhs_is_sort_or_pi
                && (sort_level as int) < spec_layered_len(base_levels@, delta_levels@)
                && (forall|env: spec_fn(u32) -> nat|
                    #![trigger spec_eval_level(base_levels@, delta_levels@, sort_level as int, env)]
                    spec_eval_level(base_levels@, delta_levels@, sort_level as int, env) == 0nat),
            Ok(ProofIrrelDecision::NotApplicable) => true,
            Err(WhnfCoreError::FuelExhausted) => true,
            Err(_) => false,
        },
        ((sort_level as int) < spec_layered_len(base_levels@, delta_levels@)
            && spec_layered_get(base_levels@, delta_levels@, sort_level as int).kind == LevelNodeKind::Param)
            ==> res != Ok(ProofIrrelDecision::ApplyRequireTypesEq),
))]
pub fn guard_proof_irrelevance(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    lhs_is_sort_or_pi: bool,
    rhs_is_sort_or_pi: bool,
    sort_level: u32,
    level_fuel: u32,
) -> Result<ProofIrrelDecision, WhnfCoreError> {
    if lhs_is_sort_or_pi || rhs_is_sort_or_pi {
        return Ok(ProofIrrelDecision::NotApplicable);
    }
    match is_strict_prop_sort(base_levels, delta_levels, sort_level, level_fuel) {
        Ok(true) => Ok(ProofIrrelDecision::ApplyRequireTypesEq),
        Ok(false) => Ok(ProofIrrelDecision::NotApplicable),
        Err(_) => Err(WhnfCoreError::FuelExhausted),
    }
}

/// Fuel-bounded abstract `is_def_eq` derivation checker proving preservation of EVERY
/// sound CIC equivalence relation `spec_def_eq` and fail-closed termination on fuel
/// exhaustion (`fuel == 0 ==> Err(FuelExhausted)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
    ensures
        fuel == 0u32 ==> res == Err(WhnfCoreError::FuelExhausted),
        res == Ok(true) ==> spec_def_eq_trace_accepts(
            base_levels@, delta_levels@, lhs, rhs, steps@, idx as int, fuel as nat,
        ),
        res == Ok(true) ==> forall|spec_def_eq: spec_fn(u32, u32) -> bool|
            #![trigger spec_def_eq(lhs, rhs)]
            (spec_def_eq_is_equivalence(spec_def_eq)
                && spec_trace_steps_sound(
                    spec_def_eq, base_levels@, delta_levels@, lhs, rhs, steps@, idx as int,
                ))
                ==> spec_def_eq(lhs, rhs),
    decreases fuel,
))]
pub fn verify_def_eq_trace_fuel_bounded(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    lhs: u32,
    rhs: u32,
    steps: &[DefEqStepEvidence],
    idx: usize,
    fuel: u32,
) -> Result<bool, WhnfCoreError> {
    if fuel == 0u32 {
        return Err(WhnfCoreError::FuelExhausted);
    }
    if lhs == rhs {
        return Ok(true);
    }
    if idx >= steps.len() {
        return Ok(false);
    }
    let next_fuel = fuel - 1u32;
    let step = steps[idx];
    match step {
        DefEqStepEvidence::Refl => Ok(lhs == rhs),
        DefEqStepEvidence::WhnfLeft { next_lhs, rule: _ } => {
            let sub = verify_def_eq_trace_fuel_bounded(
                base_levels,
                delta_levels,
                next_lhs,
                rhs,
                steps,
                idx + 1usize,
                next_fuel,
            )?;
            if sub {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|spec_def_eq: spec_fn(u32, u32) -> bool|
                        #![trigger spec_def_eq(lhs, rhs)]
                        (spec_def_eq_is_equivalence(spec_def_eq)
                            && spec_trace_steps_sound(
                                spec_def_eq, base_levels@, delta_levels@, lhs, rhs, steps@, idx as int,
                            ))
                        implies spec_def_eq(lhs, rhs) by {
                        assert(spec_step_evidence_sound(
                            spec_def_eq, base_levels@, delta_levels@, lhs, rhs, steps@[idx as int],
                        ));
                        assert(spec_trace_steps_sound(
                            spec_def_eq, base_levels@, delta_levels@, next_lhs, rhs, steps@, (idx + 1usize) as int,
                        ));
                        assert(spec_def_eq(lhs, next_lhs));
                        assert(spec_def_eq(next_lhs, rhs));
                    };
                }
                Ok(true)
            } else {
                Ok(false)
            }
        }
        DefEqStepEvidence::WhnfRight { next_rhs, rule: _ } => {
            let sub = verify_def_eq_trace_fuel_bounded(
                base_levels,
                delta_levels,
                lhs,
                next_rhs,
                steps,
                idx + 1usize,
                next_fuel,
            )?;
            if sub {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|spec_def_eq: spec_fn(u32, u32) -> bool|
                        #![trigger spec_def_eq(lhs, rhs)]
                        (spec_def_eq_is_equivalence(spec_def_eq)
                            && spec_trace_steps_sound(
                                spec_def_eq, base_levels@, delta_levels@, lhs, rhs, steps@, idx as int,
                            ))
                        implies spec_def_eq(lhs, rhs) by {
                        assert(spec_step_evidence_sound(
                            spec_def_eq, base_levels@, delta_levels@, lhs, rhs, steps@[idx as int],
                        ));
                        assert(spec_trace_steps_sound(
                            spec_def_eq, base_levels@, delta_levels@, lhs, next_rhs, steps@, (idx + 1usize) as int,
                        ));
                        assert(spec_def_eq(rhs, next_rhs));
                        assert(spec_def_eq(next_rhs, rhs));
                        assert(spec_def_eq(lhs, next_rhs));
                    };
                }
                Ok(true)
            } else {
                Ok(false)
            }
        }
        DefEqStepEvidence::ProofIrrel {
            t_ty,
            s_ty,
            sort_level,
        } => {
            let irrel = guard_proof_irrelevance(
                base_levels,
                delta_levels,
                false,
                false,
                sort_level,
                fuel,
            )?;
            if matches!(irrel, ProofIrrelDecision::ApplyRequireTypesEq) {
                let tys_eq = verify_def_eq_trace_fuel_bounded(
                    base_levels,
                    delta_levels,
                    t_ty,
                    s_ty,
                    steps,
                    idx + 1usize,
                    next_fuel,
                )?;
                if tys_eq {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|spec_def_eq: spec_fn(u32, u32) -> bool|
                            #![trigger spec_def_eq(lhs, rhs)]
                            (spec_def_eq_is_equivalence(spec_def_eq)
                                && spec_trace_steps_sound(
                                    spec_def_eq, base_levels@, delta_levels@, lhs, rhs, steps@, idx as int,
                                ))
                            implies spec_def_eq(lhs, rhs) by {
                            assert(spec_step_evidence_sound(
                                spec_def_eq, base_levels@, delta_levels@, lhs, rhs, steps@[idx as int],
                            ));
                            assert(spec_trace_steps_sound(
                                spec_def_eq, base_levels@, delta_levels@, t_ty, s_ty, steps@, (idx + 1usize) as int,
                            ));
                            assert(spec_def_eq(t_ty, s_ty));
                        };
                    }
                    return Ok(true);
                }
            }
            Ok(false)
        }
        DefEqStepEvidence::EtaEquiv { next_lhs, next_rhs } => {
            let sub = verify_def_eq_trace_fuel_bounded(
                base_levels,
                delta_levels,
                next_lhs,
                next_rhs,
                steps,
                idx + 1usize,
                next_fuel,
            )?;
            if sub {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|spec_def_eq: spec_fn(u32, u32) -> bool|
                        #![trigger spec_def_eq(lhs, rhs)]
                        (spec_def_eq_is_equivalence(spec_def_eq)
                            && spec_trace_steps_sound(
                                spec_def_eq, base_levels@, delta_levels@, lhs, rhs, steps@, idx as int,
                            ))
                        implies spec_def_eq(lhs, rhs) by {
                        assert(spec_step_evidence_sound(
                            spec_def_eq, base_levels@, delta_levels@, lhs, rhs, steps@[idx as int],
                        ));
                        assert(spec_trace_steps_sound(
                            spec_def_eq, base_levels@, delta_levels@, next_lhs, next_rhs, steps@, (idx + 1usize) as int,
                        ));
                        assert(spec_def_eq(next_lhs, next_rhs));
                    };
                }
                Ok(true)
            } else {
                Ok(false)
            }
        }
    }
}

/// Verus-verified atomic WHNF step-fuel and recursion-depth budget check.
///
/// Guarantees that `depth <= max_depth`, `depth < usize::MAX`, and `steps < max_steps`
/// before advancing both counters by exactly 1 (`(steps + 1, depth + 1)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((next_steps, next_depth)) =>
                depth <= max_depth
                && depth < usize::MAX
                && steps < max_steps
                && steps < u64::MAX
                && next_steps == steps + 1u64
                && next_depth == depth + 1usize,
            Err(WhnfCoreError::DepthExceeded) => depth > max_depth || depth == usize::MAX,
            Err(WhnfCoreError::FuelExhausted) =>
                depth <= max_depth && depth < usize::MAX && (steps >= max_steps || steps == u64::MAX),
            Err(_) => false,
        },
))]
pub fn check_whnf_step_budget_and_depth(
    steps: u64,
    max_steps: u64,
    depth: usize,
    max_depth: usize,
) -> Result<(u64, usize), WhnfCoreError> {
    if depth > max_depth || depth == usize::MAX {
        return Err(WhnfCoreError::DepthExceeded);
    }
    if steps >= max_steps || steps == u64::MAX {
        return Err(WhnfCoreError::FuelExhausted);
    }
    Ok((steps + 1u64, depth + 1usize))
}

/// Verus-verified fuel-charged definitional-equality structural match gate.
///
/// Charges exactly 1 step against `max_steps` (failing closed on fuel exhaustion) and
/// returns `true` iff either the hash-consed expression IDs are identical (`lhs_id == rhs_id`)
/// or the decomposed application heads agree and have identical argument arity.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((next_steps, matched)) =>
                steps < max_steps
                && steps < u64::MAX
                && next_steps == steps + 1u64
                && (matched <==> (lhs_id == rhs_id || (heads_equal && lhs_args_len == rhs_args_len))),
            Err(WhnfCoreError::FuelExhausted) => steps >= max_steps || steps == u64::MAX,
            Err(_) => false,
        },
))]
pub fn check_def_eq_fuel_and_structural_match(
    steps: u64,
    max_steps: u64,
    lhs_id: u32,
    rhs_id: u32,
    lhs_args_len: usize,
    rhs_args_len: usize,
    heads_equal: bool,
) -> Result<(u64, bool), WhnfCoreError> {
    if steps >= max_steps || steps == u64::MAX {
        return Err(WhnfCoreError::FuelExhausted);
    }
    let matched = lhs_id == rhs_id || (heads_equal && lhs_args_len == rhs_args_len);
    Ok((steps + 1u64, matched))
}
