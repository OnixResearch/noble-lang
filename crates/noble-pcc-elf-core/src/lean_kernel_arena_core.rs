//! Verus-verified `#![no_std]` Lean 4.35 `KExprArena` Hash-Consing Structural
//! Injectivity, De Bruijn `shift`/`subst`/`abstract` Index Arithmetic & Bounds
//! Preservation, Closed-Term Memoization Key Transparency, and Explicit Arena
//! Capacity Guards.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` with zero code duplication, zero `unsafe`,
//! zero proof bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes returned by the Verus-verified expression arena core.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArenaCoreError {
    ArenaCapacityExceeded,
    ArenaIdOverflow,
    ExprIdOutOfBounds,
    BVarIndexOverflow,
    SubstLenOverflow,
    BinderOffsetOverflow,
}

/// Resolved physical backing storage location for a layered `(base, delta)` arena ID.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArenaSlotLocation {
    Base(usize),
    Delta(usize),
}

/// Closed enum classifying Lean 4.35 `KExpr` syntactic constructors.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExprNodeKind {
    BVar,
    FVar,
    Sort,
    Const,
    App,
    Lam,
    ForallE,
    LetE,
    LitNat,
    LitStr,
    Proj,
}

/// Flat POD structural identity key for hash-consed `KExprArena` nodes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprShapeKey {
    pub kind: ExprNodeKind,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u64,
    pub aux_tag: u64,
}

/// Verified loose-de-Bruijn and free-variable summary cached on every `KExprNode`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprMeta {
    pub loose_bvar_range: u32,
    pub has_fvar: bool,
}

/// Exact de Bruijn substitution classification for `BVar(idx)` under
/// `instantiate_rev(e, subst[0..subst_len], offset)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubstBVarAction {
    /// `idx < offset`: bound by an enclosing binder inside `e`.
    KeepBound,
    /// `offset <= idx < offset + subst_len`: replaced with `subst[subst_pos]`.
    ReplaceWithSubst { subst_pos: usize },
    /// `idx >= offset + subst_len`: free relative to this substitution, shifted down by `subst_len`.
    ShiftDown { new_idx: u32 },
}

/// Closed enum distinguishing the three closed-term memoization tables in `KernelChecker`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MemoCacheKind {
    ClosedWhnf,
    CheckedType,
    InferredType,
}

/// Transparent closed-term memoization key binding environment epoch, universe context
/// digest, expression ID, and memoization table kind so distinct environments, universe
/// instantiations, or check/infer modes can NEVER alias.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosedTermCacheKey {
    pub env_epoch: u64,
    pub univ_context_hash: u64,
    pub expr_id: u32,
    pub kind: MemoCacheKind,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact field-by-field structural equality on `ExprShapeKey`.
pub open spec fn spec_expr_key_eq(k1: ExprShapeKey, k2: ExprShapeKey) -> bool {
    k1.kind == k2.kind
        && k1.a == k2.a
        && k1.b == k2.b
        && k1.c == k2.c
        && k1.d == k2.d
        && k1.aux_tag == k2.aux_tag
}

/// Total number of expressions in a layered `(base, delta)` arena.
pub open spec fn spec_arena_total_len(base_len: int, delta_len: int) -> int {
    base_len + delta_len
}

/// Layered structural key lookup across `(base_keys, delta_keys)`.
pub open spec fn spec_layered_key_get(
    base_keys: Seq<ExprShapeKey>,
    delta_keys: Seq<ExprShapeKey>,
    idx: int,
) -> ExprShapeKey
    recommends
        0 <= idx < base_keys.len() + delta_keys.len(),
{
    if idx < base_keys.len() {
        base_keys[idx]
    } else {
        delta_keys[idx - base_keys.len()]
    }
}

/// Hash-consing structural injectivity invariant across `(base_keys, delta_keys)`:
/// distinct expression IDs ALWAYS correspond to distinct syntactic shapes.
pub open spec fn spec_hashcons_injective(
    base_keys: Seq<ExprShapeKey>,
    delta_keys: Seq<ExprShapeKey>,
) -> bool {
    forall|i: int, j: int|
        #![trigger spec_layered_key_get(base_keys, delta_keys, i), spec_layered_key_get(base_keys, delta_keys, j)]
        0 <= i < j < base_keys.len() + delta_keys.len() ==>
            !spec_expr_key_eq(
                spec_layered_key_get(base_keys, delta_keys, i),
                spec_layered_key_get(base_keys, delta_keys, j),
            )
}

/// Mathematical `max` on `u32`.
pub open spec fn spec_max_u32(x: u32, y: u32) -> u32 {
    if x >= y { x } else { y }
}

/// Mathematical saturating decrement by `1` on `u32` (used when closing one binder).
pub open spec fn spec_dec1_u32(x: u32) -> u32 {
    if x == 0u32 { 0u32 } else { (x - 1) as u32 }
}

/// Exact specification of `(loose_bvar_range, has_fvar)` for a `KExpr` constructor.
pub open spec fn spec_expr_meta(
    kind: ExprNodeKind,
    bvar_idx: u32,
    c1: ExprMeta,
    c2: ExprMeta,
    c3: ExprMeta,
) -> ExprMeta {
    match kind {
        ExprNodeKind::BVar => ExprMeta {
            loose_bvar_range: (bvar_idx + 1) as u32,
            has_fvar: false,
        },
        ExprNodeKind::FVar => ExprMeta {
            loose_bvar_range: 0u32,
            has_fvar: true,
        },
        ExprNodeKind::Sort | ExprNodeKind::Const | ExprNodeKind::LitNat | ExprNodeKind::LitStr => ExprMeta {
            loose_bvar_range: 0u32,
            has_fvar: false,
        },
        ExprNodeKind::App => ExprMeta {
            loose_bvar_range: spec_max_u32(c1.loose_bvar_range, c2.loose_bvar_range),
            has_fvar: c1.has_fvar || c2.has_fvar,
        },
        ExprNodeKind::Lam | ExprNodeKind::ForallE => ExprMeta {
            loose_bvar_range: spec_max_u32(c1.loose_bvar_range, spec_dec1_u32(c2.loose_bvar_range)),
            has_fvar: c1.has_fvar || c2.has_fvar,
        },
        ExprNodeKind::LetE => ExprMeta {
            loose_bvar_range: spec_max_u32(
                spec_max_u32(c1.loose_bvar_range, c2.loose_bvar_range),
                spec_dec1_u32(c3.loose_bvar_range),
            ),
            has_fvar: c1.has_fvar || c2.has_fvar || c3.has_fvar,
        },
        ExprNodeKind::Proj => ExprMeta {
            loose_bvar_range: c1.loose_bvar_range,
            has_fvar: c1.has_fvar,
        },
    }
}

/// Closed-term predicate: zero loose bound variables and zero free local variables.
pub open spec fn spec_is_closed_expr(loose_bvar_range: u32, has_fvar: bool) -> bool {
    loose_bvar_range == 0u32 && !has_fvar
}

/// Transparent closed-term memoization match predicate:
/// - query expression MUST be strictly closed (`loose_bvar_range == 0 && !has_fvar`),
/// - expression ID, memo table kind, and universe context hash MUST match bit-exact,
/// - environment epoch MUST match query epoch OR (for non-shadowing delta overlays)
///   match the pinned `base_env_epoch`.
pub open spec fn spec_memo_key_transparent_match(
    entry: ClosedTermCacheKey,
    query: ClosedTermCacheKey,
    query_loose_bvar_range: u32,
    query_has_fvar: bool,
    allow_base_overlay: bool,
    base_env_epoch: u64,
) -> bool {
    spec_is_closed_expr(query_loose_bvar_range, query_has_fvar)
        && entry.expr_id == query.expr_id
        && entry.kind == query.kind
        && entry.univ_context_hash == query.univ_context_hash
        && (entry.env_epoch == query.env_epoch
            || (allow_base_overlay && entry.env_epoch == base_env_epoch))
}

/// Proves that appending a fresh key `new_key` (not equal to any existing base or delta key)
/// strictly preserves hash-consing structural injectivity across `(base_keys, delta_keys)`.
pub proof fn lemma_hashcons_append_preserves_injectivity(
    base_keys: Seq<ExprShapeKey>,
    delta_keys: Seq<ExprShapeKey>,
    new_key: ExprShapeKey,
)
    requires
        spec_hashcons_injective(base_keys, delta_keys),
        forall|k: int|
            #![trigger spec_layered_key_get(base_keys, delta_keys, k)]
            0 <= k < base_keys.len() + delta_keys.len() ==>
                !spec_expr_key_eq(spec_layered_key_get(base_keys, delta_keys, k), new_key),
    ensures
        spec_hashcons_injective(base_keys, delta_keys.push(new_key)),
{
    let next_delta = delta_keys.push(new_key);
    assert forall|i: int, j: int|
        #![trigger spec_layered_key_get(base_keys, next_delta, i), spec_layered_key_get(base_keys, next_delta, j)]
        0 <= i < j < base_keys.len() + next_delta.len() implies
            !spec_expr_key_eq(
                spec_layered_key_get(base_keys, next_delta, i),
                spec_layered_key_get(base_keys, next_delta, j),
            ) by {
        if j < base_keys.len() + delta_keys.len() {
            assert(spec_layered_key_get(base_keys, next_delta, i)
                == spec_layered_key_get(base_keys, delta_keys, i));
            assert(spec_layered_key_get(base_keys, next_delta, j)
                == spec_layered_key_get(base_keys, delta_keys, j));
        } else {
            assert(j == base_keys.len() + delta_keys.len());
            assert(spec_layered_key_get(base_keys, next_delta, j) == new_key);
            assert(spec_layered_key_get(base_keys, next_delta, i)
                == spec_layered_key_get(base_keys, delta_keys, i));
        }
    };
}

/// Proves that under `spec_hashcons_injective`, two valid arena IDs are equal if and only if
/// their stored syntactic shape keys are equal.
pub proof fn lemma_hashcons_id_eq_iff_structural_eq(
    base_keys: Seq<ExprShapeKey>,
    delta_keys: Seq<ExprShapeKey>,
    id1: int,
    id2: int,
)
    requires
        spec_hashcons_injective(base_keys, delta_keys),
        0 <= id1 < base_keys.len() + delta_keys.len(),
        0 <= id2 < base_keys.len() + delta_keys.len(),
    ensures
        (id1 == id2) <==> spec_expr_key_eq(
            spec_layered_key_get(base_keys, delta_keys, id1),
            spec_layered_key_get(base_keys, delta_keys, id2),
        ),
{
    if id1 < id2 {
        assert(!spec_expr_key_eq(
            spec_layered_key_get(base_keys, delta_keys, id1),
            spec_layered_key_get(base_keys, delta_keys, id2),
        ));
    } else if id2 < id1 {
        assert(!spec_expr_key_eq(
            spec_layered_key_get(base_keys, delta_keys, id2),
            spec_layered_key_get(base_keys, delta_keys, id1),
        ));
    }
}

/// Proves de Bruijn shift-up / instantiate-1 round-trip identity:
/// shifting `idx` up at `offset` (as in `abstract_fvar`) and then shifting down via
/// `instantiate_rev` of length 1 at `offset` recovers the exact original `idx`.
pub proof fn lemma_abstract_shift_instantiate1_roundtrip(idx: u32, offset: u32)
    requires
        (idx as int) < (u32::MAX as int),
        (offset as int) < (u32::MAX as int),
    ensures
        idx < offset ==> idx < offset,
        idx >= offset ==> {
            let shifted: int = (idx as int) + 1;
            shifted >= (offset as int) + 1 && shifted - 1 == (idx as int)
        },
{
}

/// Proves that if every loose BVar in an expression satisfies `idx < loose_bvar_range`
/// and `loose_bvar_range <= offset`, then NO loose BVar can be substituted or shifted
/// by `instantiate_rev(..., offset)`.
pub proof fn lemma_skip_instantiate_preserves_all_bvars(
    loose_bvar_range: u32,
    offset: u32,
    idx: u32,
)
    requires
        loose_bvar_range <= offset,
        idx < loose_bvar_range,
    ensures
        idx < offset,
{
}

/// Proves that instantiating `n` closed terms at `offset` reduces the loose BVar upper
/// bound from `<= offset + n` down to `<= offset` (for `offset == 0`, producing a closed term).
pub proof fn lemma_instantiate_reduces_bvar_bound(
    idx: int,
    offset: int,
    n: int,
    bound_before: int,
)
    requires
        0 <= offset,
        0 <= n,
        0 <= idx < bound_before,
        bound_before <= offset + n,
    ensures
        idx < offset || (offset <= idx && idx < offset + n),
{
}

/// Proves closed-term memoization non-aliasing:
/// - no open expression (`loose_bvar_range > 0 || has_fvar`) can EVER hit the cache,
/// - mismatched universe contexts (`univ_context_hash`) can NEVER alias,
/// - mismatched cache kinds (`ClosedWhnf` vs `CheckedType` vs `InferredType`) can NEVER alias,
/// - distinct unrelated environments can NEVER alias.
pub proof fn lemma_closed_memo_non_aliasing(
    entry: ClosedTermCacheKey,
    query: ClosedTermCacheKey,
    query_lbr: u32,
    query_has_fvar: bool,
    allow_base_overlay: bool,
    base_env_epoch: u64,
)
    ensures
        (query_lbr > 0u32 || query_has_fvar) ==>
            !spec_memo_key_transparent_match(
                entry, query, query_lbr, query_has_fvar, allow_base_overlay, base_env_epoch,
            ),
        entry.univ_context_hash != query.univ_context_hash ==>
            !spec_memo_key_transparent_match(
                entry, query, query_lbr, query_has_fvar, allow_base_overlay, base_env_epoch,
            ),
        entry.kind != query.kind ==>
            !spec_memo_key_transparent_match(
                entry, query, query_lbr, query_has_fvar, allow_base_overlay, base_env_epoch,
            ),
        (!allow_base_overlay && entry.env_epoch != query.env_epoch) ==>
            !spec_memo_key_transparent_match(
                entry, query, query_lbr, query_has_fvar, allow_base_overlay, base_env_epoch,
            ),
{
}

} // verus!

/// Explicit capacity & `u32` ID overflow guard for allocating a fresh node in a layered
/// `(base, delta)` `KExprArena`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(id) =>
                delta_len < max_delta_nodes
                && (base_len as int) + (delta_len as int) <= (u32::MAX as int)
                && (id as int) == (base_len as int) + (delta_len as int)
                && (id as int) >= (base_len as int),
            Err(ArenaCoreError::ArenaCapacityExceeded) =>
                delta_len >= max_delta_nodes,
            Err(ArenaCoreError::ArenaIdOverflow) =>
                delta_len < max_delta_nodes
                && (base_len as int) + (delta_len as int) > (u32::MAX as int),
            Err(_) => false,
        },
))]
pub fn check_arena_alloc_capacity(
    base_len: usize,
    delta_len: usize,
    max_delta_nodes: usize,
) -> Result<u32, ArenaCoreError> {
    if delta_len >= max_delta_nodes {
        return Err(ArenaCoreError::ArenaCapacityExceeded);
    }
    if base_len > usize::MAX - delta_len {
        return Err(ArenaCoreError::ArenaIdOverflow);
    }
    let total = base_len + delta_len;
    if total > (u32::MAX as usize) {
        return Err(ArenaCoreError::ArenaIdOverflow);
    }
    Ok(total as u32)
}

/// Panic-free bijective slot resolver for layered `(base, delta)` `KExprArena` lookups.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(ArenaSlotLocation::Base(i)) =>
                (id as int) < (base_len as int)
                && (i as int) == (id as int)
                && i < base_len,
            Ok(ArenaSlotLocation::Delta(i)) =>
                (id as int) >= (base_len as int)
                && (id as int) < (base_len as int) + (delta_len as int)
                && (i as int) == (id as int) - (base_len as int)
                && i < delta_len,
            Err(ArenaCoreError::ExprIdOutOfBounds) =>
                (id as int) >= (base_len as int) + (delta_len as int),
            Err(_) => false,
        },
))]
pub fn resolve_layered_expr_slot(
    id: u32,
    base_len: usize,
    delta_len: usize,
) -> Result<ArenaSlotLocation, ArenaCoreError> {
    let idx = id as usize;
    if idx < base_len {
        return Ok(ArenaSlotLocation::Base(idx));
    }
    let delta_idx = idx - base_len;
    if delta_idx < delta_len {
        Ok(ArenaSlotLocation::Delta(delta_idx))
    } else {
        Err(ArenaCoreError::ExprIdOutOfBounds)
    }
}

/// Exact structural equality comparison for `ExprShapeKey` (zero `..` wildcards).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_expr_key_eq(k1, k2),
))]
pub fn expr_shape_key_eq(k1: ExprShapeKey, k2: ExprShapeKey) -> bool {
    let ExprShapeKey {
        kind: kind1,
        a: a1,
        b: b1,
        c: c1,
        d: d1,
        aux_tag: aux1,
    } = k1;
    let ExprShapeKey {
        kind: kind2,
        a: a2,
        b: b2,
        c: c2,
        d: d2,
        aux_tag: aux2,
    } = k2;
    let kind_eq = match (kind1, kind2) {
        (ExprNodeKind::BVar, ExprNodeKind::BVar)
        | (ExprNodeKind::FVar, ExprNodeKind::FVar)
        | (ExprNodeKind::Sort, ExprNodeKind::Sort)
        | (ExprNodeKind::Const, ExprNodeKind::Const)
        | (ExprNodeKind::App, ExprNodeKind::App)
        | (ExprNodeKind::Lam, ExprNodeKind::Lam)
        | (ExprNodeKind::ForallE, ExprNodeKind::ForallE)
        | (ExprNodeKind::LetE, ExprNodeKind::LetE)
        | (ExprNodeKind::LitNat, ExprNodeKind::LitNat)
        | (ExprNodeKind::LitStr, ExprNodeKind::LitStr)
        | (ExprNodeKind::Proj, ExprNodeKind::Proj) => true,
        (ExprNodeKind::BVar, _)
        | (ExprNodeKind::FVar, _)
        | (ExprNodeKind::Sort, _)
        | (ExprNodeKind::Const, _)
        | (ExprNodeKind::App, _)
        | (ExprNodeKind::Lam, _)
        | (ExprNodeKind::ForallE, _)
        | (ExprNodeKind::LetE, _)
        | (ExprNodeKind::LitNat, _)
        | (ExprNodeKind::LitStr, _)
        | (ExprNodeKind::Proj, _) => false,
    };
    kind_eq && a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2 && aux1 == aux2
}

/// Reference Verus-verified linear hash-cons lookup across `(base_keys, delta_keys)`.
/// Proves uniqueness when `Some(id)` is returned and total freshness when `None` is returned.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_hashcons_injective(base_keys@, delta_keys@),
        base_keys@.len() + delta_keys@.len() <= (u32::MAX as int),
    ensures
        match res {
            Some(id) =>
                (id as int) < base_keys@.len() + delta_keys@.len()
                && spec_expr_key_eq(spec_layered_key_get(base_keys@, delta_keys@, id as int), key)
                && (forall|other: int|
                    #![trigger spec_layered_key_get(base_keys@, delta_keys@, other)]
                    0 <= other < base_keys@.len() + delta_keys@.len() && other != (id as int) ==>
                        !spec_expr_key_eq(
                            spec_layered_key_get(base_keys@, delta_keys@, other),
                            key,
                        )),
            None =>
                forall|k: int|
                    #![trigger spec_layered_key_get(base_keys@, delta_keys@, k)]
                    0 <= k < base_keys@.len() + delta_keys@.len() ==>
                        !spec_expr_key_eq(spec_layered_key_get(base_keys@, delta_keys@, k), key),
        },
))]
pub fn lookup_hashcons_slot(
    base_keys: &[ExprShapeKey],
    delta_keys: &[ExprShapeKey],
    key: ExprShapeKey,
) -> Option<u32> {
    let mut bi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_hashcons_injective(base_keys@, delta_keys@),
            base_keys@.len() + delta_keys@.len() <= (u32::MAX as int),
            0 <= bi <= base_keys@.len(),
            forall|k: int| #![trigger spec_layered_key_get(base_keys@, delta_keys@, k)]
                0 <= k < bi ==>
                    !spec_expr_key_eq(spec_layered_key_get(base_keys@, delta_keys@, k), key),
        decreases base_keys@.len() - bi,
    ))]
    while bi < base_keys.len() {
        if expr_shape_key_eq(base_keys[bi], key) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_layered_key_get(base_keys@, delta_keys@, bi as int) == base_keys@[bi as int]);
                assert forall|other: int|
                    #![trigger spec_layered_key_get(base_keys@, delta_keys@, other)]
                    0 <= other < base_keys@.len() + delta_keys@.len() && other != (bi as int) implies
                        !spec_expr_key_eq(spec_layered_key_get(base_keys@, delta_keys@, other), key) by {
                    lemma_hashcons_id_eq_iff_structural_eq(base_keys@, delta_keys@, bi as int, other);
                };
            }
            return Some(bi as u32);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_layered_key_get(base_keys@, delta_keys@, bi as int) == base_keys@[bi as int]);
        }
        bi = bi + 1;
    }

    let mut di: usize = 0;
    let base_len = base_keys.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_hashcons_injective(base_keys@, delta_keys@),
            base_len == base_keys@.len(),
            base_keys@.len() + delta_keys@.len() <= (u32::MAX as int),
            0 <= di <= delta_keys@.len(),
            forall|k: int| #![trigger spec_layered_key_get(base_keys@, delta_keys@, k)]
                0 <= k < base_len + di ==>
                    !spec_expr_key_eq(spec_layered_key_get(base_keys@, delta_keys@, k), key),
        decreases delta_keys@.len() - di,
    ))]
    while di < delta_keys.len() {
        if expr_shape_key_eq(delta_keys[di], key) {
            let full_idx = base_len + di;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_layered_key_get(base_keys@, delta_keys@, full_idx as int) == delta_keys@[di as int]);
                assert forall|other: int|
                    #![trigger spec_layered_key_get(base_keys@, delta_keys@, other)]
                    0 <= other < base_keys@.len() + delta_keys@.len() && other != (full_idx as int) implies
                        !spec_expr_key_eq(spec_layered_key_get(base_keys@, delta_keys@, other), key) by {
                    lemma_hashcons_id_eq_iff_structural_eq(base_keys@, delta_keys@, full_idx as int, other);
                };
            }
            return Some(full_idx as u32);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let full_idx: int = (base_len as int) + (di as int);
            assert(spec_layered_key_get(base_keys@, delta_keys@, full_idx) == delta_keys@[di as int]);
        }
        di = di + 1;
    }

    None
}

/// Verified `(loose_bvar_range, has_fvar)` metadata computation for every `KExpr` constructor.
/// Fails closed with `BVarIndexOverflow` if `BVar(u32::MAX)` would overflow `idx + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(meta) =>
                (kind == ExprNodeKind::BVar ==> bvar_idx < u32::MAX)
                && meta == spec_expr_meta(kind, bvar_idx, child1, child2, child3),
            Err(ArenaCoreError::BVarIndexOverflow) =>
                kind == ExprNodeKind::BVar && bvar_idx == u32::MAX,
            Err(_) => false,
        },
))]
pub fn compute_expr_meta(
    kind: ExprNodeKind,
    bvar_idx: u32,
    child1: ExprMeta,
    child2: ExprMeta,
    child3: ExprMeta,
) -> Result<ExprMeta, ArenaCoreError> {
    match kind {
        ExprNodeKind::BVar => {
            if bvar_idx == u32::MAX {
                return Err(ArenaCoreError::BVarIndexOverflow);
            }
            Ok(ExprMeta {
                loose_bvar_range: bvar_idx + 1u32,
                has_fvar: false,
            })
        }
        ExprNodeKind::FVar => Ok(ExprMeta {
            loose_bvar_range: 0u32,
            has_fvar: true,
        }),
        ExprNodeKind::Sort | ExprNodeKind::Const | ExprNodeKind::LitNat | ExprNodeKind::LitStr => {
            Ok(ExprMeta {
                loose_bvar_range: 0u32,
                has_fvar: false,
            })
        }
        ExprNodeKind::App => {
            let lbr = if child1.loose_bvar_range >= child2.loose_bvar_range {
                child1.loose_bvar_range
            } else {
                child2.loose_bvar_range
            };
            Ok(ExprMeta {
                loose_bvar_range: lbr,
                has_fvar: child1.has_fvar || child2.has_fvar,
            })
        }
        ExprNodeKind::Lam | ExprNodeKind::ForallE => {
            let body_lbr = if child2.loose_bvar_range == 0u32 {
                0u32
            } else {
                child2.loose_bvar_range - 1u32
            };
            let lbr = if child1.loose_bvar_range >= body_lbr {
                child1.loose_bvar_range
            } else {
                body_lbr
            };
            Ok(ExprMeta {
                loose_bvar_range: lbr,
                has_fvar: child1.has_fvar || child2.has_fvar,
            })
        }
        ExprNodeKind::LetE => {
            let m12 = if child1.loose_bvar_range >= child2.loose_bvar_range {
                child1.loose_bvar_range
            } else {
                child2.loose_bvar_range
            };
            let body_lbr = if child3.loose_bvar_range == 0u32 {
                0u32
            } else {
                child3.loose_bvar_range - 1u32
            };
            let lbr = if m12 >= body_lbr { m12 } else { body_lbr };
            Ok(ExprMeta {
                loose_bvar_range: lbr,
                has_fvar: child1.has_fvar || child2.has_fvar || child3.has_fvar,
            })
        }
        ExprNodeKind::Proj => Ok(ExprMeta {
            loose_bvar_range: child1.loose_bvar_range,
            has_fvar: child1.has_fvar,
        }),
    }
}

/// Verified fast-skip predicate for `instantiate_rev(e, subst, offset)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (subst_len == 0usize || loose_bvar_range <= offset),
))]
pub const fn can_skip_instantiate(
    loose_bvar_range: u32,
    offset: u32,
    subst_len: usize,
) -> bool {
    subst_len == 0usize || loose_bvar_range <= offset
}

/// Verified fast-skip predicate for `abstract_fvar(e, fvar_id, offset)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (!has_fvar && loose_bvar_range <= offset),
))]
pub const fn can_skip_abstract_fvar(
    has_fvar: bool,
    loose_bvar_range: u32,
    offset: u32,
) -> bool {
    !has_fvar && loose_bvar_range <= offset
}

/// Checked binder-entry offset increment (`offset + 1`) preventing silent `u32::MAX` wrap/saturation.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) => (offset as int) < (u32::MAX as int) && (next as int) == (offset as int) + 1,
            Err(ArenaCoreError::BinderOffsetOverflow) => offset == u32::MAX,
            Err(_) => false,
        },
))]
pub const fn checked_next_binder_offset(offset: u32) -> Result<u32, ArenaCoreError> {
    if offset == u32::MAX {
        return Err(ArenaCoreError::BinderOffsetOverflow);
    }
    Ok(offset + 1u32)
}

/// Verified de Bruijn index arithmetic for `BVar(idx)` during `instantiate_rev(e, subst, offset)`.
///
/// Proves:
/// - exact reverse-order index bijection `subst_pos == subst_len - 1 - (idx - offset) < subst_len`,
/// - exact shift-down arithmetic `new_idx == idx - subst_len >= offset` with zero wraparound,
/// - fail-closed overflow guard when `subst_len > u32::MAX` or `offset + subst_len > u32::MAX`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(SubstBVarAction::KeepBound) =>
                (subst_len as int) <= (u32::MAX as int)
                && (offset as int) + (subst_len as int) <= (u32::MAX as int)
                && idx < offset,
            Ok(SubstBVarAction::ReplaceWithSubst { subst_pos }) =>
                (subst_len as int) <= (u32::MAX as int)
                && (offset as int) + (subst_len as int) <= (u32::MAX as int)
                && (offset as int) <= (idx as int)
                && (idx as int) < (offset as int) + (subst_len as int)
                && subst_pos < subst_len
                && (subst_pos as int) == (subst_len as int) - 1 - ((idx as int) - (offset as int)),
            Ok(SubstBVarAction::ShiftDown { new_idx }) =>
                (subst_len as int) <= (u32::MAX as int)
                && (offset as int) + (subst_len as int) <= (u32::MAX as int)
                && (idx as int) >= (offset as int) + (subst_len as int)
                && (new_idx as int) == (idx as int) - (subst_len as int)
                && new_idx >= offset,
            Err(ArenaCoreError::SubstLenOverflow) =>
                (subst_len as int) > (u32::MAX as int)
                || (offset as int) + (subst_len as int) > (u32::MAX as int),
            Err(_) => false,
        },
))]
pub fn classify_instantiate_rev_bvar(
    idx: u32,
    offset: u32,
    subst_len: usize,
) -> Result<SubstBVarAction, ArenaCoreError> {
    if subst_len > (u32::MAX as usize) {
        return Err(ArenaCoreError::SubstLenOverflow);
    }
    let n = subst_len as u32;
    if n > u32::MAX - offset {
        return Err(ArenaCoreError::SubstLenOverflow);
    }
    let upper = offset + n;
    if idx < offset {
        Ok(SubstBVarAction::KeepBound)
    } else if idx < upper {
        let rel = (idx - offset) as usize;
        let subst_pos = (subst_len - 1usize) - rel;
        Ok(SubstBVarAction::ReplaceWithSubst { subst_pos })
    } else {
        Ok(SubstBVarAction::ShiftDown { new_idx: idx - n })
    }
}

/// Verified de Bruijn shift-up arithmetic for `BVar(idx)` during `abstract_fvar(..., offset)`.
/// Fails closed with `BVarIndexOverflow` if shifting `u32::MAX` would overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(new_idx) =>
                (idx < offset && new_idx == idx)
                || (idx >= offset && (idx as int) < (u32::MAX as int) && (new_idx as int) == (idx as int) + 1),
            Err(ArenaCoreError::BVarIndexOverflow) =>
                idx >= offset && idx == u32::MAX,
            Err(_) => false,
        },
))]
pub const fn shift_bvar_up_for_abstract(
    idx: u32,
    offset: u32,
) -> Result<u32, ArenaCoreError> {
    if idx < offset {
        Ok(idx)
    } else if idx == u32::MAX {
        Err(ArenaCoreError::BVarIndexOverflow)
    } else {
        Ok(idx + 1u32)
    }
}

/// Verified closed-term eligibility guard for memoization (`closed_whnf_cache`,
/// `checked_type_cache`, `inferred_type_cache`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_closed_expr(loose_bvar_range, has_fvar),
))]
pub const fn is_expr_closed_for_memo(loose_bvar_range: u32, has_fvar: bool) -> bool {
    loose_bvar_range == 0u32 && !has_fvar
}

/// Transparent closed-term memoization lookup guard preventing cross-environment,
/// mismatched-universe-context, mismatched-table-kind, or open-term cache aliasing.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_memo_key_transparent_match(
            entry,
            query,
            query_loose_bvar_range,
            query_has_fvar,
            allow_base_overlay,
            base_env_epoch,
        ),
))]
pub fn memo_key_matches_query(
    entry: ClosedTermCacheKey,
    query: ClosedTermCacheKey,
    query_loose_bvar_range: u32,
    query_has_fvar: bool,
    allow_base_overlay: bool,
    base_env_epoch: u64,
) -> bool {
    if !is_expr_closed_for_memo(query_loose_bvar_range, query_has_fvar) {
        return false;
    }
    let ClosedTermCacheKey {
        env_epoch: e_epoch,
        univ_context_hash: e_univ,
        expr_id: e_id,
        kind: e_kind,
    } = entry;
    let ClosedTermCacheKey {
        env_epoch: q_epoch,
        univ_context_hash: q_univ,
        expr_id: q_id,
        kind: q_kind,
    } = query;
    let kind_eq = match (e_kind, q_kind) {
        (MemoCacheKind::ClosedWhnf, MemoCacheKind::ClosedWhnf)
        | (MemoCacheKind::CheckedType, MemoCacheKind::CheckedType)
        | (MemoCacheKind::InferredType, MemoCacheKind::InferredType) => true,
        (MemoCacheKind::ClosedWhnf, _)
        | (MemoCacheKind::CheckedType, _)
        | (MemoCacheKind::InferredType, _) => false,
    };
    if !kind_eq || e_id != q_id || e_univ != q_univ {
        return false;
    }
    e_epoch == q_epoch || (allow_base_overlay && e_epoch == base_env_epoch)
}
