//! Verus-verified `#![no_std]` Universal Affine-Bound Dominance, `u64` No-Overflow,
//! and Nested Sibling Callee Non-Overlap Core (`[P2-4]`, `[P3-12]`).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` with zero code duplication, zero `unsafe`,
//! zero proof bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes returned by [`prove_affine_dominates_domain`],
/// [`prove_affine_no_u64_overflow`], and [`prove_nested_siblings_non_overlapping`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundDominanceError {
    DimensionMismatch,
    InvalidDomainBounds,
    UnboundedDeficit,
    UnboundedVariable,
    ArithmeticOverflow,
    NotDominated,
    U64Overflow,
    SiblingRangeOverflow,
    SiblingRangesOverlap,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Mathematical prefix evaluation of an affine expression:
/// `const_term + sum_{0 <= k < len} coeffs[k] * vars[k]`.
pub open spec fn spec_eval_affine_prefix(
    const_term: u128,
    coeffs: Seq<u128>,
    vars: Seq<nat>,
    len: int,
) -> int
    decreases len,
{
    if len <= 0 {
        const_term as int
    } else {
        spec_eval_affine_prefix(const_term, coeffs, vars, len - 1)
            + (coeffs[len - 1] as int) * (vars[len - 1] as int)
    }
}

/// Exact mathematical affine evaluation over `u128` coefficients and natural variable valuations:
/// `const_term + sum_{0 <= k < coeffs.len()} coeffs[k] * vars[k]`.
pub open spec fn spec_eval_affine_u128(
    const_term: u128,
    coeffs: Seq<u128>,
    vars: Seq<nat>,
) -> int {
    spec_eval_affine_prefix(const_term, coeffs, vars, coeffs.len() as int)
}

/// Membership of a variable valuation `vars` in the mixed bounded/unbounded domain box
/// `∏_i [mins[i], if has_max[i] { maxs[i] } else { +∞ })`.
pub open spec fn spec_env_in_domain(
    vars: Seq<nat>,
    mins: Seq<u64>,
    maxs: Seq<u64>,
    has_max: Seq<bool>,
) -> bool {
    vars.len() == mins.len()
        && mins.len() == maxs.len()
        && mins.len() == has_max.len()
        && forall|i: int| #![trigger vars[i]]
            0 <= i < vars.len() ==>
                (mins[i] as int) <= (vars[i] as int)
                && (has_max[i] ==> (vars[i] as int) <= (maxs[i] as int))
}

/// Upper-bound domain membership for non-negative valuations `vars`:
/// every bounded variable satisfies `vars[i] <= maxs[i]`, while unbounded variables
/// (`!has_max[i]`) range freely over all `nat`.
pub open spec fn spec_env_bounded_above(
    vars: Seq<nat>,
    maxs: Seq<u64>,
    has_max: Seq<bool>,
) -> bool {
    vars.len() == maxs.len()
        && maxs.len() == has_max.len()
        && forall|i: int| #![trigger vars[i]]
            0 <= i < vars.len() ==>
                (has_max[i] ==> (vars[i] as int) <= (maxs[i] as int))
}

/// Exact pairwise non-overlap predicate for sibling call-site placements `[offsets[i], offsets[i] + lens[i])`.
pub open spec fn spec_siblings_non_overlapping(offsets: Seq<u64>, lens: Seq<u64>) -> bool {
    offsets.len() == lens.len()
        && (forall|i: int| #![trigger offsets[i], lens[i]]
            0 <= i < offsets.len() ==>
                (offsets[i] as int) + (lens[i] as int) <= u64::MAX as int)
        && (forall|a: int, b: int| #![trigger offsets[a], offsets[b]]
            0 <= a < b < offsets.len() ==>
                (offsets[a] as int) + (lens[a] as int) <= (offsets[b] as int)
                || (offsets[b] as int) + (lens[b] as int) <= (offsets[a] as int))
}

proof fn lemma_mul_monotone_nonneg(c: int, lo: int, v: int)
    requires
        0 <= c,
        0 <= lo <= v,
    ensures
        c * lo <= c * v,
{
    assert(c * lo <= c * v) by (nonlinear_arith)
        requires
            0 <= c,
            0 <= lo <= v;
}

proof fn lemma_affine_surplus_step(d: u128, r: u128, lo: u64, v: nat)
    requires
        d >= r,
        (lo as int) <= (v as int),
    ensures
        (d as int) * (v as int) - (r as int) * (v as int)
            >= ((d - r) as int) * (lo as int),
{
    let delta: int = (d - r) as int;
    assert((d as int) * (v as int) - (r as int) * (v as int) == delta * (v as int))
        by (nonlinear_arith)
        requires
            d >= r,
            delta == (d - r) as int;
    lemma_mul_monotone_nonneg(delta, lo as int, v as int);
}

proof fn lemma_affine_deficit_step(d: u128, r: u128, hi: u64, v: nat)
    requires
        r > d,
        (v as int) <= (hi as int),
    ensures
        (d as int) * (v as int) - (r as int) * (v as int)
            >= -(((r - d) as int) * (hi as int)),
{
    let delta: int = (r - d) as int;
    assert((d as int) * (v as int) - (r as int) * (v as int) == -(delta * (v as int)))
        by (nonlinear_arith)
        requires
            r > d,
            delta == (r - d) as int;
    lemma_mul_monotone_nonneg(delta, v as int, hi as int);
}

} // verus!

/// Proves universal affine-bound dominance over a mixed bounded/unbounded domain box (`[P2-4]`):
/// `res.is_ok() ==> ∀ vars ∈ domain, spec_eval_affine_u128(decl, vars) >= spec_eval_affine_u128(recomp, vars)`.
///
/// Explicitly handles both bounded `[min, max]` and unbounded `[min, +∞)` variables:
/// rejects whenever `recomp_coeffs[i] > decl_coeffs[i]` on an unbounded variable (`!has_max[i]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            decl_coeffs@.len() == recomp_coeffs@.len()
            && decl_coeffs@.len() == mins@.len()
            && decl_coeffs@.len() == maxs@.len()
            && decl_coeffs@.len() == has_max@.len()
            && (forall|i: int| #![trigger mins@[i], maxs@[i]]
                0 <= i < mins@.len() && has_max@[i] ==> mins@[i] <= maxs@[i])
            && (forall|i: int| #![trigger decl_coeffs@[i], recomp_coeffs@[i]]
                0 <= i < decl_coeffs@.len() && !has_max@[i] ==>
                    recomp_coeffs@[i] <= decl_coeffs@[i])
            && (forall|vars: Seq<nat>|
                #![trigger spec_eval_affine_u128(decl_const, decl_coeffs@, vars)]
                spec_env_in_domain(vars, mins@, maxs@, has_max@) ==>
                    spec_eval_affine_u128(decl_const, decl_coeffs@, vars)
                        >= spec_eval_affine_u128(recomp_const, recomp_coeffs@, vars))
        ),
))]
pub fn prove_affine_dominates_domain(
    decl_const: u128,
    decl_coeffs: &[u128],
    recomp_const: u128,
    recomp_coeffs: &[u128],
    mins: &[u64],
    maxs: &[u64],
    has_max: &[bool],
) -> Result<(), BoundDominanceError> {
    let n = decl_coeffs.len();
    if recomp_coeffs.len() != n || mins.len() != n || maxs.len() != n || has_max.len() != n {
        return Err(BoundDominanceError::DimensionMismatch);
    }

    let mut surplus: u128 = 0;
    let mut deficit: u128 = 0;
    if decl_const >= recomp_const {
        surplus = decl_const - recomp_const;
    } else {
        deficit = recomp_const - decl_const;
    }

    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == decl_coeffs@.len(),
            recomp_coeffs@.len() == n,
            mins@.len() == n,
            maxs@.len() == n,
            has_max@.len() == n,
            0 <= i <= n,
            forall|k: int| #![trigger mins@[k], maxs@[k]]
                0 <= k < i && has_max@[k] ==> mins@[k] <= maxs@[k],
            forall|k: int| #![trigger decl_coeffs@[k], recomp_coeffs@[k]]
                0 <= k < i && !has_max@[k] ==> recomp_coeffs@[k] <= decl_coeffs@[k],
            forall|vars: Seq<nat>|
                #![trigger spec_eval_affine_prefix(decl_const, decl_coeffs@, vars, i as int)]
                spec_env_in_domain(vars, mins@, maxs@, has_max@) ==>
                    spec_eval_affine_prefix(decl_const, decl_coeffs@, vars, i as int)
                        - spec_eval_affine_prefix(recomp_const, recomp_coeffs@, vars, i as int)
                        >= (surplus as int) - (deficit as int),
        decreases n - i,
    ))]
    while i < n {
        let lo = mins[i];
        let hi = maxs[i];
        let bounded = has_max[i];
        if bounded && lo > hi {
            return Err(BoundDominanceError::InvalidDomainBounds);
        }
        let d = decl_coeffs[i];
        let r = recomp_coeffs[i];

        if d >= r {
            let delta = d - r;
            let term_opt = delta.checked_mul(lo as u128);
            let next_surplus = match term_opt {
                Some(t) => surplus.saturating_add(t),
                None => u128::MAX,
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(0 <= (delta as int) * (lo as int)) by (nonlinear_arith)
                    requires 0 <= (delta as int), 0 <= (lo as int);
                assert((next_surplus as int) <= (surplus as int) + (delta as int) * (lo as int));
                assert forall|vars: Seq<nat>|
                    #![trigger spec_eval_affine_prefix(decl_const, decl_coeffs@, vars, (i + 1) as int)]
                    spec_env_in_domain(vars, mins@, maxs@, has_max@) implies
                        spec_eval_affine_prefix(decl_const, decl_coeffs@, vars, (i + 1) as int)
                            - spec_eval_affine_prefix(recomp_const, recomp_coeffs@, vars, (i + 1) as int)
                            >= (next_surplus as int) - (deficit as int)
                by {
                    let prev_d = spec_eval_affine_prefix(decl_const, decl_coeffs@, vars, i as int);
                    let prev_r = spec_eval_affine_prefix(recomp_const, recomp_coeffs@, vars, i as int);
                    assert(prev_d - prev_r >= (surplus as int) - (deficit as int));
                    assert((lo as int) <= (vars[i as int] as int));
                    lemma_affine_surplus_step(d, r, lo, vars[i as int]);
                };
            }
            surplus = next_surplus;
        } else {
            if !bounded {
                return Err(BoundDominanceError::UnboundedDeficit);
            }
            let delta = r - d;
            let term = match delta.checked_mul(hi as u128) {
                Some(t) => t,
                None => return Err(BoundDominanceError::ArithmeticOverflow),
            };
            let next_deficit = match deficit.checked_add(term) {
                Some(v) => v,
                None => return Err(BoundDominanceError::ArithmeticOverflow),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((term as int) == (delta as int) * (hi as int));
                assert((next_deficit as int) == (deficit as int) + (delta as int) * (hi as int));
                assert forall|vars: Seq<nat>|
                    #![trigger spec_eval_affine_prefix(decl_const, decl_coeffs@, vars, (i + 1) as int)]
                    spec_env_in_domain(vars, mins@, maxs@, has_max@) implies
                        spec_eval_affine_prefix(decl_const, decl_coeffs@, vars, (i + 1) as int)
                            - spec_eval_affine_prefix(recomp_const, recomp_coeffs@, vars, (i + 1) as int)
                            >= (surplus as int) - (next_deficit as int)
                by {
                    let prev_d = spec_eval_affine_prefix(decl_const, decl_coeffs@, vars, i as int);
                    let prev_r = spec_eval_affine_prefix(recomp_const, recomp_coeffs@, vars, i as int);
                    assert(prev_d - prev_r >= (surplus as int) - (deficit as int));
                    assert((vars[i as int] as int) <= (hi as int));
                    lemma_affine_deficit_step(d, r, hi, vars[i as int]);
                };
            }
            deficit = next_deficit;
        }

        i = i.saturating_add(1);
    }

    if surplus < deficit {
        return Err(BoundDominanceError::NotDominated);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|vars: Seq<nat>|
            #![trigger spec_eval_affine_u128(decl_const, decl_coeffs@, vars)]
            spec_env_in_domain(vars, mins@, maxs@, has_max@) implies
                spec_eval_affine_u128(decl_const, decl_coeffs@, vars)
                    >= spec_eval_affine_u128(recomp_const, recomp_coeffs@, vars)
        by {
            assert(spec_eval_affine_prefix(decl_const, decl_coeffs@, vars, n as int)
                - spec_eval_affine_prefix(recomp_const, recomp_coeffs@, vars, n as int)
                >= (surplus as int) - (deficit as int));
        };
    }
    Ok(())
}

/// Proves universal `u64` no-overflow for an affine bound across its domain (`[P2-4]`):
/// `res == Ok(max_val) ==> ∀ vars ∈ domain, spec_eval_affine_u128(const_term, coeffs, vars) <= max_val < 2^64`.
///
/// Rejects any non-zero coefficient on an unbounded variable (`!has_max[i]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(max_val) => (
                coeffs@.len() == maxs@.len()
                && coeffs@.len() == has_max@.len()
                && (forall|i: int| #![trigger coeffs@[i], has_max@[i]]
                    0 <= i < coeffs@.len() && !has_max@[i] ==> coeffs@[i] == 0u128)
                && (forall|vars: Seq<nat>|
                    #![trigger spec_eval_affine_u128(const_term, coeffs@, vars)]
                    spec_env_bounded_above(vars, maxs@, has_max@) ==>
                        spec_eval_affine_u128(const_term, coeffs@, vars) <= (max_val as int)
                        && spec_eval_affine_u128(const_term, coeffs@, vars)
                            < 0x1_0000_0000_0000_0000int)
            ),
            Err(_) => true,
        },
))]
pub fn prove_affine_no_u64_overflow(
    const_term: u128,
    coeffs: &[u128],
    maxs: &[u64],
    has_max: &[bool],
) -> Result<u64, BoundDominanceError> {
    let n = coeffs.len();
    if maxs.len() != n || has_max.len() != n {
        return Err(BoundDominanceError::DimensionMismatch);
    }
    if const_term > (u64::MAX as u128) {
        return Err(BoundDominanceError::U64Overflow);
    }
    let mut acc: u64 = const_term as u64;

    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == coeffs@.len(),
            maxs@.len() == n,
            has_max@.len() == n,
            0 <= i <= n,
            forall|k: int| #![trigger coeffs@[k], has_max@[k]]
                0 <= k < i && !has_max@[k] ==> coeffs@[k] == 0u128,
            forall|vars: Seq<nat>|
                #![trigger spec_eval_affine_prefix(const_term, coeffs@, vars, i as int)]
                spec_env_bounded_above(vars, maxs@, has_max@) ==>
                    spec_eval_affine_prefix(const_term, coeffs@, vars, i as int) <= (acc as int),
        decreases n - i,
    ))]
    while i < n {
        let c = coeffs[i];
        if c == 0u128 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|vars: Seq<nat>|
                    #![trigger spec_eval_affine_prefix(const_term, coeffs@, vars, (i + 1) as int)]
                    spec_env_bounded_above(vars, maxs@, has_max@) implies
                        spec_eval_affine_prefix(const_term, coeffs@, vars, (i + 1) as int) <= (acc as int)
                by {
                    assert(spec_eval_affine_prefix(const_term, coeffs@, vars, i as int) <= (acc as int));
                    assert((c as int) * (vars[i as int] as int) == 0);
                };
            }
        } else {
            if !has_max[i] {
                return Err(BoundDominanceError::UnboundedVariable);
            }
            let hi = maxs[i];
            let term_u128 = match c.checked_mul(hi as u128) {
                Some(t) => t,
                None => return Err(BoundDominanceError::U64Overflow),
            };
            if term_u128 > (u64::MAX as u128) {
                return Err(BoundDominanceError::U64Overflow);
            }
            let next_acc = match acc.checked_add(term_u128 as u64) {
                Some(v) => v,
                None => return Err(BoundDominanceError::U64Overflow),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((term_u128 as int) == (c as int) * (hi as int));
                assert((next_acc as int) == (acc as int) + (c as int) * (hi as int));
                assert forall|vars: Seq<nat>|
                    #![trigger spec_eval_affine_prefix(const_term, coeffs@, vars, (i + 1) as int)]
                    spec_env_bounded_above(vars, maxs@, has_max@) implies
                        spec_eval_affine_prefix(const_term, coeffs@, vars, (i + 1) as int) <= (next_acc as int)
                by {
                    assert(spec_eval_affine_prefix(const_term, coeffs@, vars, i as int) <= (acc as int));
                    assert((vars[i as int] as int) <= (hi as int));
                    lemma_mul_monotone_nonneg(c as int, vars[i as int] as int, hi as int);
                };
            }
            acc = next_acc;
        }
        i = i.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert((acc as int) < 0x1_0000_0000_0000_0000int);
        assert forall|vars: Seq<nat>|
            #![trigger spec_eval_affine_u128(const_term, coeffs@, vars)]
            spec_env_bounded_above(vars, maxs@, has_max@) implies
                spec_eval_affine_u128(const_term, coeffs@, vars) <= (acc as int)
                && spec_eval_affine_u128(const_term, coeffs@, vars) < 0x1_0000_0000_0000_0000int
        by {
            assert(spec_eval_affine_prefix(const_term, coeffs@, vars, n as int) <= (acc as int));
        };
    }
    Ok(acc)
}

/// Proves pairwise byte-range non-overlap and no-overflow across sibling callee placements (`[P3-12]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_siblings_non_overlapping(offsets@, lens@),
))]
pub fn prove_nested_siblings_non_overlapping(
    offsets: &[u64],
    lens: &[u64],
) -> Result<(), BoundDominanceError> {
    let n = offsets.len();
    if lens.len() != n {
        return Err(BoundDominanceError::DimensionMismatch);
    }

    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == offsets@.len(),
            lens@.len() == n,
            0 <= i <= n,
            forall|k: int| #![trigger offsets@[k], lens@[k]]
                0 <= k < i ==> (offsets@[k] as int) + (lens@[k] as int) <= u64::MAX as int,
            forall|a: int, b: int| #![trigger offsets@[a], offsets@[b]]
                0 <= a < b < i ==>
                    (offsets@[a] as int) + (lens@[a] as int) <= (offsets@[b] as int)
                    || (offsets@[b] as int) + (lens@[b] as int) <= (offsets@[a] as int),
        decreases n - i,
    ))]
    while i < n {
        let off_i = offsets[i];
        let len_i = lens[i];
        let end_i = match off_i.checked_add(len_i) {
            Some(e) => e,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((offsets@[i as int] as int) + (lens@[i as int] as int) > u64::MAX as int);
                }
                return Err(BoundDominanceError::SiblingRangeOverflow);
            }
        };

        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == offsets@.len(),
                lens@.len() == n,
                0 <= j <= i < n,
                off_i == offsets@[i as int],
                len_i == lens@[i as int],
                (end_i as int) == (off_i as int) + (len_i as int),
                forall|k: int| #![trigger offsets@[k], lens@[k]]
                    0 <= k < i ==> (offsets@[k] as int) + (lens@[k] as int) <= u64::MAX as int,
                forall|a: int| #![trigger offsets@[a]]
                    0 <= a < j ==>
                        (offsets@[a] as int) + (lens@[a] as int) <= (off_i as int)
                        || (end_i as int) <= (offsets@[a] as int),
            decreases i - j,
        ))]
        while j < i {
            let off_j = offsets[j];
            let len_j = lens[j];
            let end_j = off_j.saturating_add(len_j);
            if !(end_j <= off_i || end_i <= off_j) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let a = j as int;
                    let b = i as int;
                    assert(0 <= a < b < n);
                    assert(!((offsets@[a] as int) + (lens@[a] as int) <= (offsets@[b] as int)
                        || (offsets@[b] as int) + (lens@[b] as int) <= (offsets@[a] as int)));
                }
                return Err(BoundDominanceError::SiblingRangesOverlap);
            }
            j = j.saturating_add(1);
        }

        i = i.saturating_add(1);
    }

    Ok(())
}
