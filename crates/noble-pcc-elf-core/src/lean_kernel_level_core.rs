//! Verus-verified `#![no_std]` Lean 4.35 Universe Level Algebra, Explicit-Fuel
//! Fail-Closed Termination, `Sort 0`-Only Proof-Irrelevance Guard, and `NLD1`
//! Delta Non-Shadowing / Acyclicity Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` with zero code duplication, zero `unsafe`,
//! zero proof bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Closed enum of Lean 4.35 universe level AST node constructors.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LevelNodeKind {
    Zero,
    Succ,
    Max,
    IMax,
    Param,
}

/// Flat POD arena node for a Lean 4.35 universe level (`#![no_std]`, zero heap).
///
/// Field semantics by `kind`:
/// - `Zero`: `a == 0`, `b == 0`
/// - `Succ`: `a` is the child level ID (`a < node_idx`)
/// - `Max` / `IMax`: `a` and `b` are child level IDs (`a < node_idx && b < node_idx`)
/// - `Param`: `a` is the canonical universe parameter name ID
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LevelNode {
    pub kind: LevelNodeKind,
    pub a: u32,
    pub b: u32,
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.kind == LevelNodeKind::Zero && res.a == 0u32 && res.b == 0u32,
))]
pub const fn level_node_zero() -> LevelNode {
    LevelNode {
        kind: LevelNodeKind::Zero,
        a: 0u32,
        b: 0u32,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.kind == LevelNodeKind::Succ && res.a == inner && res.b == 0u32,
))]
pub const fn level_node_succ(inner: u32) -> LevelNode {
    LevelNode {
        kind: LevelNodeKind::Succ,
        a: inner,
        b: 0u32,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.kind == LevelNodeKind::Max && res.a == lhs && res.b == rhs,
))]
pub const fn level_node_max(lhs: u32, rhs: u32) -> LevelNode {
    LevelNode {
        kind: LevelNodeKind::Max,
        a: lhs,
        b: rhs,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.kind == LevelNodeKind::IMax && res.a == lhs && res.b == rhs,
))]
pub const fn level_node_imax(lhs: u32, rhs: u32) -> LevelNode {
    LevelNode {
        kind: LevelNodeKind::IMax,
        a: lhs,
        b: rhs,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.kind == LevelNodeKind::Param && res.a == param_id && res.b == 0u32,
))]
pub const fn level_node_param(param_id: u32) -> LevelNode {
    LevelNode {
        kind: LevelNodeKind::Param,
        a: param_id,
        b: 0u32,
    }
}

/// Fail-closed error codes returned by the Verus-verified `#![no_std]` Lean kernel level core.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanKernelLevelError {
    FuelExhausted,
    DepthExceeded,
    InvalidLevelId,
    LevelDagCycle,
    OffsetOverflow,
    DeltaBaseHashMismatch,
    DeltaBaseCountMismatch,
    DeltaBaseNotSorted,
    DeltaShadowsBaseDecl,
    DeltaDuplicateDecl,
    DeltaDagCycle,
    DeltaInvalidRank,
}

/// Normalized `(base, offset)` representation where `eval(id) == eval(base) + offset`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NormLevelResult {
    pub base: u32,
    pub offset: u32,
}

/// Verified smart-reduction decision for `Max(a, b)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaxReduction {
    First,
    Second,
    ShiftCommon {
        base_a: u32,
        rem_a: u32,
        base_b: u32,
        rem_b: u32,
        common: u32,
    },
    KeepMax,
}

/// Verified smart-reduction decision for `IMax(a, b)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IMaxReduction {
    Zero,
    Second,
    MaxOfBoth,
    KeepIMax,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Total node count across a layered `(base_nodes, delta_nodes)` arena.
pub open spec fn spec_layered_len(base: Seq<LevelNode>, delta: Seq<LevelNode>) -> int {
    (base.len() as int) + (delta.len() as int)
}

/// Element access across a layered `(base_nodes, delta_nodes)` arena.
pub open spec fn spec_layered_get(base: Seq<LevelNode>, delta: Seq<LevelNode>, idx: int) -> LevelNode
    recommends
        0 <= idx < spec_layered_len(base, delta),
{
    if idx < base.len() {
        base[idx]
    } else {
        delta[idx - base.len()]
    }
}

/// Well-formedness of a layered universe level DAG:
/// - index `0` exists and is `LevelNodeKind::Zero`,
/// - every `Succ`/`Max`/`IMax` child index is strictly smaller than its parent index
///   (guaranteeing strict DAG acyclicity and structural termination of `spec_eval_level`).
pub open spec fn spec_level_dag_wf(base: Seq<LevelNode>, delta: Seq<LevelNode>) -> bool {
    spec_layered_len(base, delta) > 0
        && spec_layered_get(base, delta, 0).kind == LevelNodeKind::Zero
        && forall|i: int| #![trigger spec_layered_get(base, delta, i)]
            0 <= i < spec_layered_len(base, delta) ==> {
                let n = spec_layered_get(base, delta, i);
                match n.kind {
                    LevelNodeKind::Zero => true,
                    LevelNodeKind::Param => true,
                    LevelNodeKind::Succ => (n.a as int) < i,
                    LevelNodeKind::Max => (n.a as int) < i && (n.b as int) < i,
                    LevelNodeKind::IMax => (n.a as int) < i && (n.b as int) < i,
                }
            }
}

/// Mathematical `max` on `nat`.
pub open spec fn spec_max(x: nat, y: nat) -> nat {
    if x >= y { x } else { y }
}

/// Exact Lean 4 `imax` semantics on `nat`: `0` when `y == 0`, otherwise `max(x, y)`.
pub open spec fn spec_imax(x: nat, y: nat) -> nat {
    if y == 0 { 0 } else { spec_max(x, y) }
}

/// Denotational semantics of a Lean 4.35 universe level node under parameter valuation `env`.
pub open spec fn spec_eval_level(
    base: Seq<LevelNode>,
    delta: Seq<LevelNode>,
    id: int,
    env: spec_fn(u32) -> nat,
) -> nat
    decreases id,
{
    if !spec_level_dag_wf(base, delta) || id < 0 || id >= spec_layered_len(base, delta) {
        0nat
    } else {
        let n = spec_layered_get(base, delta, id);
        match n.kind {
            LevelNodeKind::Zero => 0nat,
            LevelNodeKind::Param => env(n.a),
            LevelNodeKind::Succ => spec_eval_level(base, delta, n.a as int, env) + 1nat,
            LevelNodeKind::Max => spec_max(
                spec_eval_level(base, delta, n.a as int, env),
                spec_eval_level(base, delta, n.b as int, env),
            ),
            LevelNodeKind::IMax => spec_imax(
                spec_eval_level(base, delta, n.a as int, env),
                spec_eval_level(base, delta, n.b as int, env),
            ),
        }
    }
}

/// Fundamental `IMax` zero/succ/idempotence/upper-bound algebraic laws.
pub proof fn lemma_imax_laws(x: nat, y: nat)
    ensures
        spec_imax(x, 0nat) == 0nat,
        spec_imax(x, y + 1nat) == spec_max(x, y + 1nat),
        spec_imax(0nat, y) == y,
        spec_imax(x, x) == x,
        spec_imax(x, y) <= spec_max(x, y),
        y <= spec_imax(x, y),
{
}

/// Strictly increasing sequence predicate (guarantees zero duplicate IDs).
pub open spec fn spec_strictly_sorted_u32(s: Seq<u32>) -> bool {
    forall|i: int, j: int| #![trigger s[i], s[j]]
        0 <= i < j < s.len() ==> s[i] < s[j]
}

/// Exact pairwise disjointness between base and delta declaration IDs (zero shadowing).
pub open spec fn spec_disjoint_u32(a: Seq<u32>, b: Seq<u32>) -> bool {
    forall|i: int, j: int| #![trigger a[i], b[j]]
        0 <= i < a.len() && 0 <= j < b.len() ==> a[i] != b[j]
}

/// Complete `NLD1` delta non-shadowing & base-commitment agreement predicate.
pub open spec fn spec_delta_non_shadowing_valid(
    base_hash: Seq<u8>,
    delta_hash: Seq<u8>,
    base_count: u64,
    delta_count: u64,
    base_ids: Seq<u32>,
    delta_ids: Seq<u32>,
) -> bool {
    base_hash.len() == 32
        && delta_hash.len() == 32
        && (forall|k: int| #![trigger base_hash[k], delta_hash[k]] 0 <= k < 32 ==> base_hash[k] == delta_hash[k])
        && base_count == delta_count
        && spec_strictly_sorted_u32(base_ids)
        && spec_strictly_sorted_u32(delta_ids)
        && spec_disjoint_u32(base_ids, delta_ids)
}

/// Strict rank-ordering predicate for an acyclic delta dependency DAG.
pub open spec fn spec_edge_rank_ok(
    num_nodes: int,
    edge_src: Seq<usize>,
    edge_dst: Seq<usize>,
    rank: Seq<usize>,
    e: int,
) -> bool {
    0 <= (edge_src[e] as int) < num_nodes
        && 0 <= (edge_dst[e] as int) < num_nodes
        && rank[edge_src[e] as int] < rank[edge_dst[e] as int]
}

pub open spec fn spec_dag_strict_rank_order(
    num_nodes: int,
    edge_src: Seq<usize>,
    edge_dst: Seq<usize>,
    rank: Seq<usize>,
) -> bool {
    edge_src.len() == edge_dst.len()
        && rank.len() == num_nodes
        && forall|e: int| #![trigger edge_src[e]] #![trigger edge_dst[e]]
            0 <= e < edge_src.len() ==> spec_edge_rank_ok(num_nodes, edge_src, edge_dst, rank, e)
}

/// Directed edge predicate on `(edge_src, edge_dst)`.
pub open spec fn spec_has_edge(
    edge_src: Seq<usize>,
    edge_dst: Seq<usize>,
    u: usize,
    v: usize,
) -> bool {
    exists|e: int| #![trigger edge_src[e], edge_dst[e]]
        0 <= e < edge_src.len() && edge_src[e] == u && edge_dst[e] == v
}

/// Valid directed path of length `path.len() - 1` in `(edge_src, edge_dst)`.
pub open spec fn spec_is_directed_path(
    edge_src: Seq<usize>,
    edge_dst: Seq<usize>,
    path: Seq<usize>,
) -> bool {
    path.len() >= 2
        && forall|k: int| #![trigger path[k], path[k + 1]]
            0 <= k < path.len() - 1 ==> spec_has_edge(edge_src, edge_dst, path[k], path[k + 1])
}

/// Proves by induction on path length that ANY strict rank order implies total
/// acyclicity: no non-empty directed cycle of ANY length can exist in the delta DAG.
pub proof fn lemma_strict_rank_implies_acyclic(
    num_nodes: int,
    edge_src: Seq<usize>,
    edge_dst: Seq<usize>,
    rank: Seq<usize>,
    path: Seq<usize>,
)
    requires
        spec_dag_strict_rank_order(num_nodes, edge_src, edge_dst, rank),
        spec_is_directed_path(edge_src, edge_dst, path),
    ensures
        (path[0] as int) < num_nodes,
        (path[path.len() - 1] as int) < num_nodes,
        rank[path[0] as int] < rank[path[path.len() - 1] as int],
        path[0] != path[path.len() - 1],
    decreases path.len(),
{
    let n = path.len();
    assert(path[0int + 1] == path[1]);
    assert(spec_has_edge(edge_src, edge_dst, path[0], path[1]));
    let e0 = choose|e: int| 0 <= e < edge_src.len() && edge_src[e] == path[0] && edge_dst[e] == path[1];
    assert(edge_src[e0] == path[0] && edge_dst[e0] == path[1]);
    assert(rank[path[0] as int] < rank[path[1] as int]);
    if n > 2 {
        let tail = path.subrange(1int, n as int);
        assert(tail.len() == n - 1);
        assert(forall|k: int| #![trigger tail[k], tail[k + 1]]
            0 <= k < tail.len() - 1 ==> {
                &&& tail[k] == path[k + 1]
                &&& tail[k + 1] == path[k + 2]
                &&& spec_has_edge(edge_src, edge_dst, tail[k], tail[k + 1])
            });
        lemma_strict_rank_implies_acyclic(num_nodes, edge_src, edge_dst, rank, tail);
        assert(tail[0] == path[1]);
        assert(tail[tail.len() - 1] == path[n - 1]);
    }
}

/// Proves that `Param(p)` evaluates to `1` under the constant-1 valuation, hence
/// can NEVER satisfy `forall|env| eval(Param p, env) == 0`.
pub proof fn lemma_param_not_strict_prop(
    base: Seq<LevelNode>,
    delta: Seq<LevelNode>,
    id: int,
)
    requires
        spec_level_dag_wf(base, delta),
        0 <= id < spec_layered_len(base, delta),
        spec_layered_get(base, delta, id).kind == LevelNodeKind::Param,
    ensures
        !(forall|env: spec_fn(u32) -> nat| spec_eval_level(base, delta, id, env) == 0nat),
{
    let env1: spec_fn(u32) -> nat = |_p: u32| 1nat;
    assert(spec_eval_level(base, delta, id, env1) == 1nat);
}

/// Exact `Pi` (`ForallE`) sort predicativity / impredicativity predicate (`imax` law):
/// `Pi` into `Prop` is impredicative in `Prop` and `Pi` into `Type` NEVER collapses into `Prop`.
pub open spec fn spec_pi_sort_predicativity_sound(
    dom_is_prop: bool,
    cod_is_prop: bool,
    res_is_prop: bool,
    res_matches_imax: bool,
) -> bool {
    (dom_is_prop || !dom_is_prop) && res_matches_imax && (res_is_prop <==> cod_is_prop)
}

/// Exact anti-Girard strict universe-rank ascent predicate (`Sort u : Sort (u + 1)`):
/// `type_level_rank > src_level_rank` universally forbids `Sort u : Sort u`.
pub open spec fn spec_sort_no_girard_self_typing(
    src_level_rank: u32,
    type_level_rank: u32,
) -> bool {
    type_level_rank > src_level_rank
}

/// Universal refutation lemma proving:
/// (a) Girard self-typing `Sort u : Sort u` (or any non-increasing rank) is ALWAYS rejected,
/// (b) `Pi` into non-`Prop` (`cod_is_prop == false`) NEVER collapses into `Prop` (`res_is_prop == true`),
/// (c) `Pi` into `Prop` (`cod_is_prop == true`) ALWAYS inhabits `Prop` (`res_is_prop == true`),
/// (d) any `imax` mismatch (`res_matches_imax == false`) is ALWAYS rejected.
pub proof fn lemma_refutation_girard_self_typing_and_pi_prop_collapse()
    ensures
        forall|u: u32| !#[trigger] spec_sort_no_girard_self_typing(u, u),
        forall|src: u32, ty: u32|
            ty <= src ==> !#[trigger] spec_sort_no_girard_self_typing(src, ty),
        forall|dom_is_prop: bool, res_matches_imax: bool|
            !#[trigger] spec_pi_sort_predicativity_sound(dom_is_prop, false, true, res_matches_imax),
        forall|dom_is_prop: bool, res_matches_imax: bool|
            !#[trigger] spec_pi_sort_predicativity_sound(dom_is_prop, true, false, res_matches_imax),
        forall|dom_is_prop: bool, cod_is_prop: bool, res_is_prop: bool|
            !#[trigger] spec_pi_sort_predicativity_sound(dom_is_prop, cod_is_prop, res_is_prop, false),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n) => (id as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && n == spec_layered_get(base_nodes@, delta_nodes@, id as int),
            Err(LeanKernelLevelError::InvalidLevelId) =>
                (id as int) >= spec_layered_len(base_nodes@, delta_nodes@),
            Err(_) => false,
        },
))]
fn get_layered_node(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    id: u32,
) -> Result<LevelNode, LeanKernelLevelError> {
    let idx = id as usize;
    let base_len = base_nodes.len();
    if idx < base_len {
        return Ok(base_nodes[idx]);
    }
    let delta_idx = idx - base_len;
    if delta_idx < delta_nodes.len() {
        return Ok(delta_nodes[delta_idx]);
    }
    Err(LeanKernelLevelError::InvalidLevelId)
}

/// Explicit-fuel step budget consumer (fail-closed on `steps >= max_steps`, zero overflow).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        steps >= max_steps ==> res == Err(LeanKernelLevelError::FuelExhausted),
        steps < max_steps ==> res == Ok((steps + 1u64) as u64) && (steps as int) + 1 <= max_steps as int,
))]
pub fn consume_fuel(steps: u64, max_steps: u64) -> Result<u64, LeanKernelLevelError> {
    if steps >= max_steps {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    Ok(steps + 1u64)
}

/// Explicit logical depth bound checker (fail-closed on `depth > max_depth`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> depth <= max_depth,
        depth > max_depth ==> res == Err(LeanKernelLevelError::DepthExceeded),
))]
pub fn check_depth_bound(depth: usize, max_depth: usize) -> Result<(), LeanKernelLevelError> {
    if depth > max_depth {
        return Err(LeanKernelLevelError::DepthExceeded);
    }
    Ok(())
}

/// Validates well-formedness & strict DAG acyclicity of a layered `(base_nodes, delta_nodes)`
/// universe level arena: index `0` is `Zero` and every child index is strictly `< parent_idx`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_level_dag_wf(base_nodes@, delta_nodes@),
))]
pub fn validate_level_dag_wf(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
) -> Result<(), LeanKernelLevelError> {
    let base_len = base_nodes.len();
    let delta_len = delta_nodes.len();
    if base_len == 0 && delta_len == 0 {
        return Err(LeanKernelLevelError::InvalidLevelId);
    }
    let node0 = if base_len > 0 { base_nodes[0] } else { delta_nodes[0] };
    if !matches!(node0.kind, LevelNodeKind::Zero) {
        return Err(LeanKernelLevelError::LevelDagCycle);
    }

    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            base_len == base_nodes@.len(),
            delta_len == delta_nodes@.len(),
            spec_layered_len(base_nodes@, delta_nodes@) > 0,
            spec_layered_get(base_nodes@, delta_nodes@, 0).kind == LevelNodeKind::Zero,
            0 <= i <= base_len,
            forall|k: int| #![trigger spec_layered_get(base_nodes@, delta_nodes@, k)]
                0 <= k < i ==> {
                    let n = spec_layered_get(base_nodes@, delta_nodes@, k);
                    match n.kind {
                        LevelNodeKind::Zero => true,
                        LevelNodeKind::Param => true,
                        LevelNodeKind::Succ => (n.a as int) < k,
                        LevelNodeKind::Max => (n.a as int) < k && (n.b as int) < k,
                        LevelNodeKind::IMax => (n.a as int) < k && (n.b as int) < k,
                    }
                },
        decreases base_len - i,
    ))]
    while i < base_len {
        let LevelNode { kind, a, b } = base_nodes[i];
        match kind {
            LevelNodeKind::Zero | LevelNodeKind::Param => {}
            LevelNodeKind::Succ => {
                if (a as usize) >= i {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(spec_layered_get(base_nodes@, delta_nodes@, i as int) == base_nodes@[i as int]);
                    }
                    return Err(LeanKernelLevelError::LevelDagCycle);
                }
            }
            LevelNodeKind::Max | LevelNodeKind::IMax => {
                if (a as usize) >= i || (b as usize) >= i {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(spec_layered_get(base_nodes@, delta_nodes@, i as int) == base_nodes@[i as int]);
                    }
                    return Err(LeanKernelLevelError::LevelDagCycle);
                }
            }
        }
        i = i + 1;
    }

    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            base_len == base_nodes@.len(),
            delta_len == delta_nodes@.len(),
            spec_layered_len(base_nodes@, delta_nodes@) > 0,
            spec_layered_get(base_nodes@, delta_nodes@, 0).kind == LevelNodeKind::Zero,
            0 <= j <= delta_len,
            forall|k: int| #![trigger spec_layered_get(base_nodes@, delta_nodes@, k)]
                0 <= k < base_len + j ==> {
                    let n = spec_layered_get(base_nodes@, delta_nodes@, k);
                    match n.kind {
                        LevelNodeKind::Zero => true,
                        LevelNodeKind::Param => true,
                        LevelNodeKind::Succ => (n.a as int) < k,
                        LevelNodeKind::Max => (n.a as int) < k && (n.b as int) < k,
                        LevelNodeKind::IMax => (n.a as int) < k && (n.b as int) < k,
                    }
                },
        decreases delta_len - j,
    ))]
    while j < delta_len {
        let LevelNode { kind, a, b } = delta_nodes[j];
        let global_i_gt_a = (a as usize) < base_len || ((a as usize) - base_len) < j;
        let global_i_gt_b = (b as usize) < base_len || ((b as usize) - base_len) < j;
        match kind {
            LevelNodeKind::Zero | LevelNodeKind::Param => {}
            LevelNodeKind::Succ => {
                if !global_i_gt_a {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let gi: int = (base_len as int) + (j as int);
                        assert(spec_layered_get(base_nodes@, delta_nodes@, gi) == delta_nodes@[j as int]);
                    }
                    return Err(LeanKernelLevelError::LevelDagCycle);
                }
            }
            LevelNodeKind::Max | LevelNodeKind::IMax => {
                if !global_i_gt_a || !global_i_gt_b {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let gi: int = (base_len as int) + (j as int);
                        assert(spec_layered_get(base_nodes@, delta_nodes@, gi) == delta_nodes@[j as int]);
                    }
                    return Err(LeanKernelLevelError::LevelDagCycle);
                }
            }
        }
        j = j + 1;
    }

    Ok(())
}

/// Fuel-bounded sound check that `id` evaluates to `> 0` under EVERY universe valuation `env`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_nodes@, delta_nodes@),
    ensures
        fuel == 0u32 ==> res == Err(LeanKernelLevelError::FuelExhausted),
        res == Ok(true) ==> (id as int) < spec_layered_len(base_nodes@, delta_nodes@)
            && forall|env: spec_fn(u32) -> nat|
                spec_eval_level(base_nodes@, delta_nodes@, id as int, env) > 0nat,
    decreases fuel,
))]
pub fn is_definitely_nonzero(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    id: u32,
    fuel: u32,
) -> Result<bool, LeanKernelLevelError> {
    if fuel == 0u32 {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    let next_fuel = fuel - 1u32;
    let LevelNode { kind, a, b } = get_layered_node(base_nodes, delta_nodes, id)?;
    match kind {
        LevelNodeKind::Zero | LevelNodeKind::Param => Ok(false),
        LevelNodeKind::Succ => Ok(true),
        LevelNodeKind::Max => {
            if is_definitely_nonzero(base_nodes, delta_nodes, a, next_fuel)? {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: spec_fn(u32) -> nat|
                        spec_eval_level(base_nodes@, delta_nodes@, id as int, env) > 0nat by {
                        assert(spec_eval_level(base_nodes@, delta_nodes@, a as int, env) > 0nat);
                    };
                }
                return Ok(true);
            }
            let r = is_definitely_nonzero(base_nodes, delta_nodes, b, next_fuel)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if r {
                    assert forall|env: spec_fn(u32) -> nat|
                        spec_eval_level(base_nodes@, delta_nodes@, id as int, env) > 0nat by {
                        assert(spec_eval_level(base_nodes@, delta_nodes@, b as int, env) > 0nat);
                    };
                }
            }
            Ok(r)
        }
        LevelNodeKind::IMax => {
            let r = is_definitely_nonzero(base_nodes, delta_nodes, b, next_fuel)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if r {
                    assert forall|env: spec_fn(u32) -> nat|
                        spec_eval_level(base_nodes@, delta_nodes@, id as int, env) > 0nat by {
                        assert(spec_eval_level(base_nodes@, delta_nodes@, b as int, env) > 0nat);
                    };
                }
            }
            Ok(r)
        }
    }
}

/// Fuel-bounded `Succ`-peeling helper proving `eval(id) == eval(base) + off` for all `env`,
/// with `nodes[base].kind != Succ`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_nodes@, delta_nodes@),
    ensures
        fuel == 0u32 ==> res == Err(LeanKernelLevelError::FuelExhausted),
        match res {
            Ok((base_id, off)) =>
                (base_id as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && (id as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && spec_layered_get(base_nodes@, delta_nodes@, base_id as int).kind != LevelNodeKind::Succ
                && forall|env: spec_fn(u32) -> nat|
                    spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                        == spec_eval_level(base_nodes@, delta_nodes@, base_id as int, env) + off as nat,
            Err(_) => true,
        },
))]
pub fn to_offset_checked(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    id: u32,
    fuel: u32,
) -> Result<(u32, u32), LeanKernelLevelError> {
    if fuel == 0u32 {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    let mut cur = id;
    let mut off: u32 = 0;
    let mut rem_fuel = fuel;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fuel > 0u32,
            spec_level_dag_wf(base_nodes@, delta_nodes@),
            forall|env: spec_fn(u32) -> nat|
                spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                    == spec_eval_level(base_nodes@, delta_nodes@, cur as int, env) + off as nat,
            (cur == id && off == 0u32) || (
                (id as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && (cur as int) < spec_layered_len(base_nodes@, delta_nodes@)
            ),
        decreases rem_fuel,
    ))]
    loop {
        if rem_fuel == 0u32 {
            return Err(LeanKernelLevelError::FuelExhausted);
        }
        rem_fuel = rem_fuel - 1u32;
        let LevelNode { kind, a, b: _ } = get_layered_node(base_nodes, delta_nodes, cur)?;
        match kind {
            LevelNodeKind::Succ => {
                if off == u32::MAX {
                    return Err(LeanKernelLevelError::OffsetOverflow);
                }
                cur = a;
                off = off + 1u32;
            }
            LevelNodeKind::Zero
            | LevelNodeKind::Max
            | LevelNodeKind::IMax
            | LevelNodeKind::Param => {
                return Ok((cur, off));
            }
        }
    }
}

/// Fuel-bounded universe level normalizer collapsing `Succ` chains, `Max(0, x)`/`Max(x, 0)`/
/// `Max(x, x)`, and `IMax(x, 0)`/`IMax(0, x)`/`IMax(x, x)` while proving exact semantic
/// preservation `eval(id) == eval(res.base) + res.offset` for all `env`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_nodes@, delta_nodes@),
    ensures
        fuel == 0u32 ==> res == Err(LeanKernelLevelError::FuelExhausted),
        match res {
            Ok(nr) =>
                (id as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && (nr.base as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && forall|env: spec_fn(u32) -> nat|
                    spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                        == spec_eval_level(base_nodes@, delta_nodes@, nr.base as int, env) + nr.offset as nat,
            Err(_) => true,
        },
    decreases fuel,
))]
pub fn norm_level(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    id: u32,
    fuel: u32,
) -> Result<NormLevelResult, LeanKernelLevelError> {
    if fuel == 0u32 {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    let next_fuel = fuel - 1u32;
    let (base_id, off) = to_offset_checked(base_nodes, delta_nodes, id, fuel)?;
    let LevelNode { kind, a, b } = get_layered_node(base_nodes, delta_nodes, base_id)?;
    match kind {
        LevelNodeKind::Max => {
            if a == b {
                let inner = norm_level(base_nodes, delta_nodes, a, next_fuel)?;
                let Some(total_off) = off.checked_add(inner.offset) else {
                    return Err(LeanKernelLevelError::OffsetOverflow);
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: spec_fn(u32) -> nat|
                        spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, inner.base as int, env) + total_off as nat by {
                        assert(spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, base_id as int, env) + off as nat);
                        assert(spec_eval_level(base_nodes@, delta_nodes@, a as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, inner.base as int, env) + inner.offset as nat);
                    };
                }
                return Ok(NormLevelResult {
                    base: inner.base,
                    offset: total_off,
                });
            }
            if a == 0u32 {
                let inner = norm_level(base_nodes, delta_nodes, b, next_fuel)?;
                let Some(total_off) = off.checked_add(inner.offset) else {
                    return Err(LeanKernelLevelError::OffsetOverflow);
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: spec_fn(u32) -> nat|
                        spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, inner.base as int, env) + total_off as nat by {
                        assert(spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, base_id as int, env) + off as nat);
                        assert(spec_eval_level(base_nodes@, delta_nodes@, 0int, env) == 0nat);
                        assert(spec_eval_level(base_nodes@, delta_nodes@, b as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, inner.base as int, env) + inner.offset as nat);
                    };
                }
                return Ok(NormLevelResult {
                    base: inner.base,
                    offset: total_off,
                });
            }
            if b == 0u32 {
                let inner = norm_level(base_nodes, delta_nodes, a, next_fuel)?;
                let Some(total_off) = off.checked_add(inner.offset) else {
                    return Err(LeanKernelLevelError::OffsetOverflow);
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: spec_fn(u32) -> nat|
                        spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, inner.base as int, env) + total_off as nat by {
                        assert(spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, base_id as int, env) + off as nat);
                        assert(spec_eval_level(base_nodes@, delta_nodes@, 0int, env) == 0nat);
                        assert(spec_eval_level(base_nodes@, delta_nodes@, a as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, inner.base as int, env) + inner.offset as nat);
                    };
                }
                return Ok(NormLevelResult {
                    base: inner.base,
                    offset: total_off,
                });
            }
            Ok(NormLevelResult {
                base: base_id,
                offset: off,
            })
        }
        LevelNodeKind::IMax => {
            if b == 0u32 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: spec_fn(u32) -> nat|
                        spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, 0int, env) + off as nat by {
                        assert(spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, base_id as int, env) + off as nat);
                    };
                }
                return Ok(NormLevelResult {
                    base: 0u32,
                    offset: off,
                });
            }
            if a == 0u32 || a == b {
                let inner = norm_level(base_nodes, delta_nodes, b, next_fuel)?;
                let Some(total_off) = off.checked_add(inner.offset) else {
                    return Err(LeanKernelLevelError::OffsetOverflow);
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: spec_fn(u32) -> nat|
                        spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, inner.base as int, env) + total_off as nat by {
                        assert(spec_eval_level(base_nodes@, delta_nodes@, id as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, base_id as int, env) + off as nat);
                        assert(spec_eval_level(base_nodes@, delta_nodes@, 0int, env) == 0nat);
                        assert(spec_eval_level(base_nodes@, delta_nodes@, b as int, env)
                            == spec_eval_level(base_nodes@, delta_nodes@, inner.base as int, env) + inner.offset as nat);
                    };
                }
                return Ok(NormLevelResult {
                    base: inner.base,
                    offset: total_off,
                });
            }
            Ok(NormLevelResult {
                base: base_id,
                offset: off,
            })
        }
        LevelNodeKind::Zero | LevelNodeKind::Param | LevelNodeKind::Succ => Ok(NormLevelResult {
            base: base_id,
            offset: off,
        }),
    }
}

/// Verus-verified smart `Max(a, b)` reduction classifier (`mk_max` algebraic soundness).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_nodes@, delta_nodes@),
    ensures
        fuel == 0u32 ==> res == Err(LeanKernelLevelError::FuelExhausted),
        match res {
            Ok(MaxReduction::First) =>
                (a as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && (b as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && forall|env: spec_fn(u32) -> nat|
                    spec_max(
                        spec_eval_level(base_nodes@, delta_nodes@, a as int, env),
                        spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
                    ) == spec_eval_level(base_nodes@, delta_nodes@, a as int, env),
            Ok(MaxReduction::Second) =>
                (a as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && (b as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && forall|env: spec_fn(u32) -> nat|
                    spec_max(
                        spec_eval_level(base_nodes@, delta_nodes@, a as int, env),
                        spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
                    ) == spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
            Ok(MaxReduction::ShiftCommon { base_a, rem_a, base_b, rem_b, common }) =>
                (base_a as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && (base_b as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && common > 0u32
                && forall|env: spec_fn(u32) -> nat|
                    spec_max(
                        spec_eval_level(base_nodes@, delta_nodes@, a as int, env),
                        spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
                    ) == spec_max(
                        spec_eval_level(base_nodes@, delta_nodes@, base_a as int, env) + rem_a as nat,
                        spec_eval_level(base_nodes@, delta_nodes@, base_b as int, env) + rem_b as nat,
                    ) + common as nat,
            Ok(MaxReduction::KeepMax) => true,
            Err(_) => true,
        },
))]
pub fn classify_max_rule(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    a: u32,
    b: u32,
    fuel: u32,
) -> Result<MaxReduction, LeanKernelLevelError> {
    if fuel == 0u32 {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    let _na = get_layered_node(base_nodes, delta_nodes, a)?;
    let _nb = get_layered_node(base_nodes, delta_nodes, b)?;
    if a == b {
        return Ok(MaxReduction::First);
    }
    if a == 0u32 {
        return Ok(MaxReduction::Second);
    }
    if b == 0u32 {
        return Ok(MaxReduction::First);
    }
    let (ba, oa) = to_offset_checked(base_nodes, delta_nodes, a, fuel)?;
    let (bb, ob) = to_offset_checked(base_nodes, delta_nodes, b, fuel)?;
    if ba == bb {
        return Ok(if oa >= ob {
            MaxReduction::First
        } else {
            MaxReduction::Second
        });
    }
    if oa > 0u32 && ob > 0u32 {
        let common = if oa <= ob { oa } else { ob };
        return Ok(MaxReduction::ShiftCommon {
            base_a: ba,
            rem_a: oa - common,
            base_b: bb,
            rem_b: ob - common,
            common,
        });
    }
    Ok(MaxReduction::KeepMax)
}

/// Verus-verified smart `IMax(a, b)` reduction classifier (`mk_imax` zero/succ/idempotence laws).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_nodes@, delta_nodes@),
    ensures
        fuel == 0u32 ==> res == Err(LeanKernelLevelError::FuelExhausted),
        match res {
            Ok(IMaxReduction::Zero) =>
                (a as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && (b as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && forall|env: spec_fn(u32) -> nat|
                    spec_imax(
                        spec_eval_level(base_nodes@, delta_nodes@, a as int, env),
                        spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
                    ) == 0nat,
            Ok(IMaxReduction::Second) =>
                (a as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && (b as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && forall|env: spec_fn(u32) -> nat|
                    spec_imax(
                        spec_eval_level(base_nodes@, delta_nodes@, a as int, env),
                        spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
                    ) == spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
            Ok(IMaxReduction::MaxOfBoth) =>
                (a as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && (b as int) < spec_layered_len(base_nodes@, delta_nodes@)
                && forall|env: spec_fn(u32) -> nat|
                    spec_imax(
                        spec_eval_level(base_nodes@, delta_nodes@, a as int, env),
                        spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
                    ) == spec_max(
                        spec_eval_level(base_nodes@, delta_nodes@, a as int, env),
                        spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
                    ),
            Ok(IMaxReduction::KeepIMax) => true,
            Err(_) => true,
        },
))]
pub fn classify_imax_rule(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    a: u32,
    b: u32,
    fuel: u32,
) -> Result<IMaxReduction, LeanKernelLevelError> {
    if fuel == 0u32 {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    let _na = get_layered_node(base_nodes, delta_nodes, a)?;
    let _nb = get_layered_node(base_nodes, delta_nodes, b)?;
    if b == 0u32 {
        return Ok(IMaxReduction::Zero);
    }
    if is_definitely_nonzero(base_nodes, delta_nodes, b, fuel)? {
        return Ok(IMaxReduction::MaxOfBoth);
    }
    if a == 0u32 || a == b {
        return Ok(IMaxReduction::Second);
    }
    Ok(IMaxReduction::KeepIMax)
}

/// Fuel-bounded semantic universe inequality `eval(a) <= eval(b) + balance` (checked `i128`
/// balance arithmetic, zero overflow, fail-closed on fuel exhaustion).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_nodes@, delta_nodes@),
    ensures
        fuel == 0u32 ==> res == Err(LeanKernelLevelError::FuelExhausted),
        res == Ok(true) ==>
            (a as int) < spec_layered_len(base_nodes@, delta_nodes@)
            && (b as int) < spec_layered_len(base_nodes@, delta_nodes@)
            && forall|env: spec_fn(u32) -> nat|
                (spec_eval_level(base_nodes@, delta_nodes@, a as int, env) as int)
                    <= (spec_eval_level(base_nodes@, delta_nodes@, b as int, env) as int)
                        + (balance as int),
    decreases fuel,
))]
pub fn level_leq(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    a: u32,
    b: u32,
    balance: i64,
    fuel: u32,
) -> Result<bool, LeanKernelLevelError> {
    if fuel == 0u32 {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    let next_fuel = fuel - 1u32;
    let _na = get_layered_node(base_nodes, delta_nodes, a)?;
    let _nb = get_layered_node(base_nodes, delta_nodes, b)?;
    if a == b && balance >= 0i64 {
        return Ok(true);
    }
    let (ba, oa) = to_offset_checked(base_nodes, delta_nodes, a, fuel)?;
    let (bb, ob) = to_offset_checked(base_nodes, delta_nodes, b, fuel)?;
    let net_i128: i128 = (balance as i128) + (ob as i128) - (oa as i128);
    if net_i128 < (i64::MIN as i128) || net_i128 > (i64::MAX as i128) {
        return Err(LeanKernelLevelError::OffsetOverflow);
    }
    let net: i64 = net_i128 as i64;
    let na = get_layered_node(base_nodes, delta_nodes, ba)?;
    let nb = get_layered_node(base_nodes, delta_nodes, bb)?;
    if matches!(na.kind, LevelNodeKind::Zero) && net >= 0i64 {
        return Ok(true);
    }
    match (na.kind, nb.kind) {
        (LevelNodeKind::Max, _) => {
            if !level_leq(base_nodes, delta_nodes, na.a, bb, net, next_fuel)? {
                return Ok(false);
            }
            level_leq(base_nodes, delta_nodes, na.b, bb, net, next_fuel)
        }
        (_, LevelNodeKind::Max) => {
            if level_leq(base_nodes, delta_nodes, ba, nb.a, net, next_fuel)? {
                return Ok(true);
            }
            level_leq(base_nodes, delta_nodes, ba, nb.b, net, next_fuel)
        }
        (LevelNodeKind::Zero, _) => Ok(net >= 0i64),
        (LevelNodeKind::Param, LevelNodeKind::Param) => Ok(na.a == nb.a && net >= 0i64),
        (LevelNodeKind::IMax, _) => {
            if na.b == 0u32 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if net >= 0i64 {
                        assert forall|env: spec_fn(u32) -> nat|
                            (spec_eval_level(base_nodes@, delta_nodes@, a as int, env) as int)
                                <= (spec_eval_level(base_nodes@, delta_nodes@, b as int, env) as int)
                                    + (balance as int) by {
                            assert(spec_eval_level(base_nodes@, delta_nodes@, 0int, env) == 0nat);
                        };
                    }
                }
                return Ok(net >= 0i64);
            }
            if !level_leq(base_nodes, delta_nodes, na.a, bb, net, next_fuel)? {
                return Ok(false);
            }
            level_leq(base_nodes, delta_nodes, na.b, bb, net, next_fuel)
        }
        (_, LevelNodeKind::IMax) => {
            if level_leq(base_nodes, delta_nodes, ba, nb.b, net, next_fuel)? {
                return Ok(true);
            }
            if is_definitely_nonzero(base_nodes, delta_nodes, nb.b, next_fuel)? {
                let r = level_leq(base_nodes, delta_nodes, ba, nb.a, net, next_fuel)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    if r {
                        assert forall|env: spec_fn(u32) -> nat|
                            (spec_eval_level(base_nodes@, delta_nodes@, a as int, env) as int)
                                <= (spec_eval_level(base_nodes@, delta_nodes@, b as int, env) as int)
                                    + (balance as int) by {
                            assert(spec_eval_level(base_nodes@, delta_nodes@, nb.b as int, env) > 0nat);
                            assert((spec_eval_level(base_nodes@, delta_nodes@, ba as int, env) as int)
                                <= (spec_eval_level(base_nodes@, delta_nodes@, nb.a as int, env) as int)
                                    + (net as int));
                        };
                    }
                }
                return Ok(r);
            }
            Ok(false)
        }
        (LevelNodeKind::Param, LevelNodeKind::Zero) => Ok(false),
        (LevelNodeKind::Succ, _) | (_, LevelNodeKind::Succ) => Ok(false),
    }
}

/// Fuel-bounded semantic universe equality `eval(a) == eval(b)` for all `env`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_nodes@, delta_nodes@),
    ensures
        fuel == 0u32 ==> res == Err(LeanKernelLevelError::FuelExhausted),
        res == Ok(true) ==>
            (a as int) < spec_layered_len(base_nodes@, delta_nodes@)
            && (b as int) < spec_layered_len(base_nodes@, delta_nodes@)
            && forall|env: spec_fn(u32) -> nat|
                spec_eval_level(base_nodes@, delta_nodes@, a as int, env)
                    == spec_eval_level(base_nodes@, delta_nodes@, b as int, env),
))]
pub fn level_eq(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    a: u32,
    b: u32,
    fuel: u32,
) -> Result<bool, LeanKernelLevelError> {
    if fuel == 0u32 {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    let _na = get_layered_node(base_nodes, delta_nodes, a)?;
    let _nb = get_layered_node(base_nodes, delta_nodes, b)?;
    if a == b {
        return Ok(true);
    }
    if !level_leq(base_nodes, delta_nodes, a, b, 0i64, fuel)? {
        return Ok(false);
    }
    level_leq(base_nodes, delta_nodes, b, a, 0i64, fuel)
}

/// Strict `Sort 0` (`Prop`) proof-irrelevance guard (`r[NKERN-SUBSYS-01]`):
/// accepts ONLY universe levels semantically equal to `0` under ALL valuations `env`,
/// and is formally proved to NEVER accept a parametric `Sort u` (`LevelNodeKind::Param`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_nodes@, delta_nodes@),
    ensures
        fuel == 0u32 ==> res == Err(LeanKernelLevelError::FuelExhausted),
        res == Ok(true) ==>
            (sort_level as int) < spec_layered_len(base_nodes@, delta_nodes@)
            && forall|env: spec_fn(u32) -> nat|
                spec_eval_level(base_nodes@, delta_nodes@, sort_level as int, env) == 0nat,
        ((sort_level as int) < spec_layered_len(base_nodes@, delta_nodes@)
            && spec_layered_get(base_nodes@, delta_nodes@, sort_level as int).kind == LevelNodeKind::Param)
            ==> res != Ok(true),
))]
pub fn is_strict_prop_sort(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    sort_level: u32,
    fuel: u32,
) -> Result<bool, LeanKernelLevelError> {
    if fuel == 0u32 {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    let node = get_layered_node(base_nodes, delta_nodes, sort_level)?;
    if matches!(node.kind, LevelNodeKind::Param) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_param_not_strict_prop(base_nodes@, delta_nodes@, sort_level as int);
        }
        return Ok(false);
    }
    level_eq(base_nodes, delta_nodes, sort_level, 0u32, fuel)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_strictly_sorted_u32(s@),
))]
fn is_strictly_sorted_u32(s: &[u32]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= s@.len(),
            forall|p: int, q: int| #![trigger s@[p], s@[q]]
                0 <= p < q < i ==> s@[p] < s@[q],
            i > 0 ==> forall|p: int| #![trigger s@[p]] 0 <= p < i - 1 ==> s@[p] < s@[i - 1],
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        if i > 0 && s[i - 1] >= s[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Validates `NLD1` delta non-shadowing & base-checkpoint commitment equality in `O(B + D)`:
/// - exact 32-byte `base_closure_hash == delta_expected_base_hash`,
/// - exact `base_decl_count == delta_expected_base_count`,
/// - strictly sorted `sorted_base_decl_ids` and `sorted_delta_decl_ids` (zero duplicate delta decls),
/// - total pairwise disjointness (zero shadowing of ANY base checkpoint declaration).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_delta_non_shadowing_valid(
            base_closure_hash@,
            delta_expected_base_hash@,
            base_decl_count,
            delta_expected_base_count,
            sorted_base_decl_ids@,
            sorted_delta_decl_ids@,
        ),
))]
pub fn validate_delta_non_shadowing(
    base_closure_hash: &[u8; 32],
    delta_expected_base_hash: &[u8; 32],
    base_decl_count: u64,
    delta_expected_base_count: u64,
    sorted_base_decl_ids: &[u32],
    sorted_delta_decl_ids: &[u32],
) -> Result<(), LeanKernelLevelError> {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= 32,
            forall|m: int| #![trigger base_closure_hash@[m], delta_expected_base_hash@[m]]
                0 <= m < k ==> base_closure_hash@[m] == delta_expected_base_hash@[m],
        decreases 32 - k,
    ))]
    while k < 32 {
        if base_closure_hash[k] != delta_expected_base_hash[k] {
            return Err(LeanKernelLevelError::DeltaBaseHashMismatch);
        }
        k = k + 1;
    }
    if base_decl_count != delta_expected_base_count {
        return Err(LeanKernelLevelError::DeltaBaseCountMismatch);
    }
    if !is_strictly_sorted_u32(sorted_base_decl_ids) {
        return Err(LeanKernelLevelError::DeltaBaseNotSorted);
    }
    if !is_strictly_sorted_u32(sorted_delta_decl_ids) {
        return Err(LeanKernelLevelError::DeltaDuplicateDecl);
    }

    let mut bi: usize = 0;
    let mut di: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_strictly_sorted_u32(sorted_base_decl_ids@),
            spec_strictly_sorted_u32(sorted_delta_decl_ids@),
            0 <= bi <= sorted_base_decl_ids@.len(),
            0 <= di <= sorted_delta_decl_ids@.len(),
            forall|p: int, q: int| #![trigger sorted_base_decl_ids@[p], sorted_delta_decl_ids@[q]]
                0 <= p < bi && 0 <= q < sorted_delta_decl_ids@.len() ==>
                    sorted_base_decl_ids@[p] != sorted_delta_decl_ids@[q],
            forall|p: int, q: int| #![trigger sorted_base_decl_ids@[p], sorted_delta_decl_ids@[q]]
                0 <= p < sorted_base_decl_ids@.len() && 0 <= q < di ==>
                    sorted_base_decl_ids@[p] != sorted_delta_decl_ids@[q],
        decreases (sorted_base_decl_ids@.len() - bi) + (sorted_delta_decl_ids@.len() - di),
    ))]
    while bi < sorted_base_decl_ids.len() && di < sorted_delta_decl_ids.len() {
        let bv = sorted_base_decl_ids[bi];
        let dv = sorted_delta_decl_ids[di];
        if bv == dv {
            return Err(LeanKernelLevelError::DeltaShadowsBaseDecl);
        } else if bv < dv {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(forall|q: int| #![trigger sorted_delta_decl_ids@[q]]
                    di <= q < sorted_delta_decl_ids@.len() ==>
                        sorted_base_decl_ids@[bi as int] < sorted_delta_decl_ids@[q]);
            }
            bi = bi + 1;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(forall|p: int| #![trigger sorted_base_decl_ids@[p]]
                    bi <= p < sorted_base_decl_ids@.len() ==>
                        sorted_delta_decl_ids@[di as int] < sorted_base_decl_ids@[p]);
            }
            di = di + 1;
        }
    }

    Ok(())
}

/// Validates strict topological acyclicity of an `NLD1` delta dependency graph against
/// per-block topological ranks (`rank[src] < rank[dst]` for every edge), guaranteeing
/// zero directed cycles of any length via [`lemma_strict_rank_implies_acyclic`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_dag_strict_rank_order(num_nodes as int, edge_src@, edge_dst@, rank@),
))]
pub fn validate_delta_dag_acyclic_with_ranks(
    num_nodes: usize,
    edge_src: &[usize],
    edge_dst: &[usize],
    rank: &[usize],
) -> Result<(), LeanKernelLevelError> {
    if edge_src.len() != edge_dst.len() || rank.len() != num_nodes {
        return Err(LeanKernelLevelError::DeltaInvalidRank);
    }
    let mut e: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            edge_src@.len() == edge_dst@.len(),
            rank@.len() == num_nodes,
            0 <= e <= edge_src@.len(),
            forall|k: int| #![trigger edge_src@[k]] #![trigger edge_dst@[k]]
                0 <= k < e ==> spec_edge_rank_ok(num_nodes as int, edge_src@, edge_dst@, rank@, k),
        decreases edge_src@.len() - e,
    ))]
    while e < edge_src.len() {
        let u = edge_src[e];
        let v = edge_dst[e];
        if u >= num_nodes || v >= num_nodes {
            #[cfg(verus_keep_ghost)]
            proof! {
                let k: int = e as int;
                assert(!spec_edge_rank_ok(num_nodes as int, edge_src@, edge_dst@, rank@, k));
            }
            return Err(LeanKernelLevelError::DeltaInvalidRank);
        }
        if rank[u] >= rank[v] {
            #[cfg(verus_keep_ghost)]
            proof! {
                let k: int = e as int;
                assert(!spec_edge_rank_ok(num_nodes as int, edge_src@, edge_dst@, rank@, k));
            }
            return Err(LeanKernelLevelError::DeltaDagCycle);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let k: int = e as int;
            assert(spec_edge_rank_ok(num_nodes as int, edge_src@, edge_dst@, rank@, k));
        }
        e = e + 1;
    }
    Ok(())
}

/// Verus-verified `Sort(u) : Sort(Succ(u))` level-index and arena-capacity bound check.
///
/// Guarantees that `level_id` addresses an existing node in the layered level arena
/// (`base_len + delta_len`) and that allocating the successor level node `Succ(level_id)`
/// stays strictly within `max_level_nodes` without `usize` overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next_delta_len) =>
                (base_len as int) + (delta_len as int) <= (usize::MAX as int)
                && (level_id as int) < (base_len as int) + (delta_len as int)
                && delta_len < max_level_nodes
                && delta_len < usize::MAX
                && next_delta_len == delta_len + 1usize,
            Err(LeanKernelLevelError::InvalidLevelId) =>
                (base_len as int) + (delta_len as int) > (usize::MAX as int)
                || (level_id as int) >= (base_len as int) + (delta_len as int),
            Err(LeanKernelLevelError::OffsetOverflow) =>
                (base_len as int) + (delta_len as int) <= (usize::MAX as int)
                && (level_id as int) < (base_len as int) + (delta_len as int)
                && (delta_len >= max_level_nodes || delta_len == usize::MAX),
            Err(_) => false,
        },
))]
pub fn check_sort_typing_level_bound(
    level_id: u32,
    base_len: usize,
    delta_len: usize,
    max_level_nodes: usize,
) -> Result<usize, LeanKernelLevelError> {
    if delta_len > usize::MAX - base_len {
        return Err(LeanKernelLevelError::InvalidLevelId);
    }
    let total_len: usize = base_len + delta_len;
    if (level_id as usize) >= total_len {
        return Err(LeanKernelLevelError::InvalidLevelId);
    }
    if delta_len >= max_level_nodes || delta_len == usize::MAX {
        return Err(LeanKernelLevelError::OffsetOverflow);
    }
    Ok(delta_len + 1usize)
}

/// Verus-verified per-declaration delta non-shadowing, non-duplication, and declaration
/// budget gate (`build_delta_overlay`).
///
/// Guarantees that a delta declaration neither shadows a base checkpoint declaration (by
/// display name or canonical ID), nor duplicates an earlier delta declaration, nor exceeds
/// `max_decls`, returning the exact next delta declaration count `current_delta_decls + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next_count) =>
                !name_in_base
                && !id_in_base
                && !already_in_delta
                && current_delta_decls < max_decls
                && current_delta_decls < usize::MAX
                && next_count == current_delta_decls + 1usize,
            Err(LeanKernelLevelError::DeltaShadowsBaseDecl) => name_in_base || id_in_base,
            Err(LeanKernelLevelError::DeltaDuplicateDecl) => !name_in_base && !id_in_base && already_in_delta,
            Err(LeanKernelLevelError::FuelExhausted) =>
                !name_in_base
                && !id_in_base
                && !already_in_delta
                && (current_delta_decls >= max_decls || current_delta_decls == usize::MAX),
            Err(_) => false,
        },
))]
pub fn check_delta_decl_no_shadowing_and_budget(
    name_in_base: bool,
    id_in_base: bool,
    already_in_delta: bool,
    current_delta_decls: usize,
    max_decls: usize,
) -> Result<usize, LeanKernelLevelError> {
    if name_in_base || id_in_base {
        return Err(LeanKernelLevelError::DeltaShadowsBaseDecl);
    }
    if already_in_delta {
        return Err(LeanKernelLevelError::DeltaDuplicateDecl);
    }
    if current_delta_decls >= max_decls || current_delta_decls == usize::MAX {
        return Err(LeanKernelLevelError::FuelExhausted);
    }
    Ok(current_delta_decls + 1usize)
}

/// Verus-verified `Pi` (`ForallE`) sort predicativity / `imax` soundness guard (`r[SL1-CIC-PI-SORT]`).
///
/// Proves exact biconditional `res.is_ok() <==> res_matches_imax && (res_is_prop <==> cod_is_prop)`:
/// `Pi` into `Prop` is impredicative in `Prop` and `Pi` into `Type` never collapses into `Prop`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_pi_sort_predicativity_sound(
            dom_is_prop,
            cod_is_prop,
            res_is_prop,
            res_matches_imax,
        ),
        res.is_err() ==> res == Err(LeanKernelLevelError::InvalidLevelId),
))]
pub const fn check_pi_sort_predicativity_sound(
    dom_is_prop: bool,
    cod_is_prop: bool,
    res_is_prop: bool,
    res_matches_imax: bool,
) -> Result<(), LeanKernelLevelError> {
    let _impredicative_prop = dom_is_prop && cod_is_prop;
    if !res_matches_imax || res_is_prop != cod_is_prop {
        return Err(LeanKernelLevelError::InvalidLevelId);
    }
    Ok(())
}

/// Verus-verified anti-Girard strict universe-rank ascent guard (`r[SL1-CIC-NO-GIRARD]`).
///
/// Proves exact biconditional `res.is_ok() <==> type_level_rank > src_level_rank`,
/// making `Sort u : Sort u` and universe cycles mathematically impossible.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_sort_no_girard_self_typing(src_level_rank, type_level_rank),
        res.is_err() ==> res == Err(LeanKernelLevelError::LevelDagCycle),
))]
pub const fn check_sort_no_girard_self_typing(
    src_level_rank: u32,
    type_level_rank: u32,
) -> Result<(), LeanKernelLevelError> {
    if type_level_rank <= src_level_rank {
        return Err(LeanKernelLevelError::LevelDagCycle);
    }
    Ok(())
}
