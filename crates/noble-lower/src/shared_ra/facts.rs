//! Value-Pinned Refinement Fact Propagation & Guard-Dominance Enforcer (`r[LOWRA-FACTS-01]`).
//!
//! Propagates first-order `.nssa` refinement/range/alignment/borrow facts (from
//! `noble_verify_core::vcgen_refine_pipeline::refinements`, bit-exact with
//! `noble_ssa_ast::refinement_types`, plus `@pre`/`@inv`/loop/branch guards) through
//! `shared_ra` MIR strictly below their dominating justifying guards (`GuardDominanceMap`).
//!
//! **Fail-Closed Soundness Rules:**
//! - No fact may float above its justifying guard (`E_LOWRA_UNGUARDED_FACT`).
//! - External/tampered facts claiming a non-dominating or non-matching guard are rejected
//!   fail-closed (`E_LOWRA_UNGUARDED_FACT` / `E_LOWRA_FORGED_FACT`).
//! - Redundant `BoundsCheck` and dead-branch elisions emit strictly **data-only** witnesses
//!   (`trust_role = "untrusted_compiler_data_only"`, `execution_admitted = false`,
//!   ZERO `Deserialize`, ZERO Lean tactics).

use std::collections::{BTreeMap, BTreeSet};

use noble_verify_core::vcgen_refine_pipeline::refinements::{
    CanonCmpOp, CanonRefineExpr, CanonRefinePred, CanonicalRefinedType, RefineArithOp,
    RefinePrimType,
};
use serde::Serialize;

use super::mir::{BlockArgEdge, BlockId, MirBinOp, MirBlock, MirFunc, MirInst, MirTerminator, VReg};
use super::SharedRaError;

/// Machine-readable fail-closed error code for out-of-dominance / unguarded fact usage.
pub const E_LOWRA_UNGUARDED_FACT: &str = "E_LOWRA_UNGUARDED_FACT";

/// Machine-readable fail-closed error code for forged / inconsistent guard-origin facts.
pub const E_LOWRA_FORGED_FACT: &str = "E_LOWRA_FORGED_FACT";

/// Schema identifier for data-only fact-elision witnesses.
pub const ELISION_WITNESS_SCHEMA: &str = "noble-lowra-elision-witness/v1";

/// Exact CFG dominator tree over reachable blocks of a `MirFunc` (Cooper-Harvey-Kennedy).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GuardDominanceMap {
    /// Reachable blocks in RPO order.
    pub rpo: Vec<BlockId>,
    /// Immediate dominator `idom[b]` (`idom[entry] == entry`).
    pub idom: BTreeMap<BlockId, BlockId>,
    /// Predecessors per reachable block.
    pub preds: BTreeMap<BlockId, Vec<BlockId>>,
    /// Successors per reachable block.
    pub succs: BTreeMap<BlockId, Vec<BlockId>>,
    /// Pairs `(pred, target)` where `pred` ends with `CondBranch` whose `then` and `else`
    /// edges both target `target` (so neither branch condition exclusively governs `target`).
    pub dup_branch_targets: BTreeSet<(BlockId, BlockId)>,
}

impl GuardDominanceMap {
    /// Compute the exact dominator tree for `func`.
    pub fn compute(func: &MirFunc) -> Self {
        let rpo = func.reachable_rpo();
        let mut rpo_idx: BTreeMap<BlockId, usize> = BTreeMap::new();
        for (i, &b) in rpo.iter().enumerate() {
            rpo_idx.insert(b, i);
        }
        let (all_succs, all_preds) = func.cfg_edges();
        let mut preds: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
        let mut succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
        let mut dup_branch_targets: BTreeSet<(BlockId, BlockId)> = BTreeSet::new();
        for &b in &rpo {
            let mut p: Vec<BlockId> = all_preds[b.index()]
                .iter()
                .copied()
                .filter(|pred| rpo_idx.contains_key(pred))
                .collect();
            p.sort();
            p.dedup();
            preds.insert(b, p);

            let mut s: Vec<BlockId> = all_succs[b.index()]
                .iter()
                .copied()
                .filter(|succ| rpo_idx.contains_key(succ))
                .collect();
            s.sort();
            s.dedup();
            succs.insert(b, s);

            if let MirTerminator::CondBranch {
                cond: _,
                then_edge,
                else_edge,
            } = &func.blocks[b.index()].terminator
            {
                if then_edge.target == else_edge.target {
                    dup_branch_targets.insert((b, then_edge.target));
                }
            }
        }

        let mut idom: BTreeMap<BlockId, BlockId> = BTreeMap::new();
        idom.insert(BlockId::ENTRY, BlockId::ENTRY);

        let intersect = |mut b1: BlockId, mut b2: BlockId, idom_map: &BTreeMap<BlockId, BlockId>| {
            while b1 != b2 {
                while rpo_idx[&b1] > rpo_idx[&b2] {
                    b1 = idom_map[&b1];
                }
                while rpo_idx[&b2] > rpo_idx[&b1] {
                    b2 = idom_map[&b2];
                }
            }
            b1
        };

        let mut changed = true;
        while changed {
            changed = false;
            for &b in rpo.iter().skip(1) {
                let b_preds = &preds[&b];
                let mut new_idom: Option<BlockId> = None;
                for &p in b_preds {
                    if idom.contains_key(&p) {
                        new_idom = Some(match new_idom {
                            None => p,
                            Some(cur) => intersect(p, cur, &idom),
                        });
                    }
                }
                if let Some(d) = new_idom {
                    if idom.get(&b).copied() != Some(d) {
                        idom.insert(b, d);
                        changed = true;
                    }
                }
            }
        }

        Self {
            rpo,
            idom,
            preds,
            succs,
            dup_branch_targets,
        }
    }

    /// True if block `a` dominates block `b` (`a dom b`, reflexive).
    pub fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        if !self.idom.contains_key(&a) || !self.idom.contains_key(&b) {
            return false;
        }
        let mut cur = b;
        loop {
            if cur == a {
                return true;
            }
            let Some(&parent) = self.idom.get(&cur) else {
                return false;
            };
            if parent == cur {
                return false;
            }
            cur = parent;
        }
    }

    /// True if block `a` strictly dominates block `b` (`a sdom b`, `a != b`).
    pub fn strictly_dominates(&self, a: BlockId, b: BlockId) -> bool {
        a != b && self.dominates(a, b)
    }

    /// True if `pred` is the SOLE reachable predecessor of `target` via a single non-duplicate
    /// edge (and `target != BlockId::ENTRY`, which always has the implicit function-entry edge).
    pub fn is_sole_predecessor(&self, pred: BlockId, target: BlockId) -> bool {
        if target == BlockId::ENTRY {
            return false;
        }
        if self.dup_branch_targets.contains(&(pred, target)) {
            return false;
        }
        match self.preds.get(&target) {
            Some(ps) => ps.len() == 1 && ps[0] == pred,
            None => false,
        }
    }
}

/// Closed enum of value-pinned refinement/range/alignment/borrow facts.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PinnedFactKind {
    /// Unsigned inclusive range `lo <= v <= hi`.
    Range { lo: u64, hi: u64 },
    /// Non-zero proof `v != 0`.
    NonZero,
    /// Relational upper bound against another SSA value (`v < limit` if `strict`, else `v <= limit`).
    UpperBoundVar { limit: VReg, strict: bool },
    /// Power-of-two alignment proof `(v & (align_pow2 - 1)) == 0`.
    Alignment { align_pow2: u64 },
    /// Borrow / buffer extent fact pinning disjoint non-overlapping length in bytes.
    BorrowExtent { region_id: u32, len_bytes: u64 },
    /// Canonical `.nssa` refinement type digest anchor (`refine_type_id`).
    CanonRefinement {
        refine_type_id: String,
        pred_summary: String,
    },
}

/// Closed enum identifying the exact guard that justifies a [`PinnedFact`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(tag = "origin", rename_all = "snake_case")]
pub enum GuardOrigin {
    /// Entry parameter refinement type (`fn f(x: u64 where ...)`).
    EntryRefinement { refine_type_id: String },
    /// Entry `@pre` / `StoreWorldEntryPre` contract precondition.
    EntryPrecondition { pre_index: usize },
    /// Dominating conditional branch guard (`if cond { then } else { else }`).
    BranchGuard {
        branch_block: BlockId,
        taken_branch: bool,
    },
    /// Dominating structured `ForLoop` header guard (`iter < count` inside loop body).
    LoopHeaderGuard {
        loop_ordinal: usize,
        header_block: BlockId,
    },
}

/// Single value-pinned fact strictly anchored to its dominating guard location.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PinnedFact {
    pub vreg: VReg,
    pub kind: PinnedFactKind,
    pub origin: GuardOrigin,
    /// Basic block where this fact first becomes valid.
    pub guard_block: BlockId,
    /// Earliest instruction index within `guard_block` where this fact may be consumed.
    pub valid_from_inst: u32,
}

/// Kind of optimization elision justified by a dominating [`PinnedFact`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ElisionKind {
    RedundantBoundsCheck,
    DeadBranchAlwaysTrue,
    DeadBranchAlwaysFalse,
}

/// Strictly data-only witness for one fact-driven elision (ZERO Lean tactics, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ElisionWitness {
    pub block: BlockId,
    pub inst_index: u32,
    pub kind: ElisionKind,
    pub subject_vreg: VReg,
    pub justifying_guard_block: BlockId,
    pub justifying_origin: GuardOrigin,
    pub justifying_fact: PinnedFactKind,
}

/// Untrusted summary report of all fact-driven elisions applied to a `MirFunc`.
///
/// Strictly data-only (`execution_admitted: false`), ZERO `Deserialize`, ZERO Lean emission.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ElisionReport {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub facts_checked: usize,
    pub bounds_checks_elided: usize,
    pub dead_branches_elided: usize,
    pub witnesses: Vec<ElisionWitness>,
    pub witness_blake3: String,
}

impl ElisionReport {
    pub fn empty() -> Self {
        let mut rep = Self {
            schema: ELISION_WITNESS_SCHEMA,
            trust_role: "untrusted_compiler_data_only",
            execution_admitted: false,
            facts_checked: 0,
            bounds_checks_elided: 0,
            dead_branches_elided: 0,
            witnesses: Vec::new(),
            witness_blake3: String::new(),
        };
        rep.witness_blake3 = compute_elision_witness_blake3(&rep);
        rep
    }
}

/// Compute a deterministic domain-separated BLAKE3 digest over every field of [`ElisionReport`]
/// (zero `..` struct wildcards).
pub fn compute_elision_witness_blake3(report: &ElisionReport) -> String {
    let ElisionReport {
        schema,
        trust_role,
        execution_admitted,
        facts_checked,
        bounds_checks_elided,
        dead_branches_elided,
        witnesses,
        witness_blake3: _,
    } = report;

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-lowra-elision-witness/v1\0");
    hasher.update(&(schema.len() as u64).to_le_bytes());
    hasher.update(schema.as_bytes());
    hasher.update(&(trust_role.len() as u64).to_le_bytes());
    hasher.update(trust_role.as_bytes());
    hasher.update(&[u8::from(*execution_admitted)]);
    hasher.update(&(*facts_checked as u64).to_le_bytes());
    hasher.update(&(*bounds_checks_elided as u64).to_le_bytes());
    hasher.update(&(*dead_branches_elided as u64).to_le_bytes());
    hasher.update(&(witnesses.len() as u64).to_le_bytes());
    for w in witnesses {
        let ElisionWitness {
            block,
            inst_index,
            kind,
            subject_vreg,
            justifying_guard_block,
            justifying_origin,
            justifying_fact,
        } = w;
        hasher.update(&block.0.to_le_bytes());
        hasher.update(&inst_index.to_le_bytes());
        let kind_tag: u8 = match kind {
            ElisionKind::RedundantBoundsCheck => 1,
            ElisionKind::DeadBranchAlwaysTrue => 2,
            ElisionKind::DeadBranchAlwaysFalse => 3,
        };
        hasher.update(&[kind_tag]);
        hasher.update(&subject_vreg.0.to_le_bytes());
        hasher.update(&justifying_guard_block.0.to_le_bytes());
        let origin_json = serde_json::to_vec(justifying_origin).unwrap_or_default();
        hasher.update(&(origin_json.len() as u64).to_le_bytes());
        hasher.update(&origin_json);
        let fact_json = serde_json::to_vec(justifying_fact).unwrap_or_default();
        hasher.update(&(fact_json.len() as u64).to_le_bytes());
        hasher.update(&fact_json);
    }
    hasher.finalize().to_hex().to_string()
}

/// Guard-dominance-enforcing fact environment for a `MirFunc`.
#[derive(Clone, Debug)]
pub struct FactEnvironment {
    pub dom_map: GuardDominanceMap,
    pub facts: Vec<PinnedFact>,
    /// Single-def constant vregs whose definition dominates every use across reachable blocks.
    pub const_vregs: BTreeMap<VReg, u64>,
    /// Exact definition site `(def_block, def_inst_idx, imm)` for every reachable single-def
    /// constant vreg, used for per-query dominance checks (`dominating_const_at`).
    pub const_def_sites: BTreeMap<VReg, (BlockId, u32, u64)>,
    /// Blocks that overwrite each vreg (via block params or instructions).
    pub written_in_blocks: BTreeMap<VReg, BTreeSet<BlockId>>,
    /// Blocks whose block-parameter list overwrites each vreg at block entry.
    pub written_params_in_blocks: BTreeMap<VReg, BTreeSet<BlockId>>,
    /// Sorted instruction indices within each `(VReg, BlockId)` that define `VReg`.
    pub write_insts_in_blocks: BTreeMap<(VReg, BlockId), Vec<u32>>,
    /// Structured loop body block sets keyed by `(loop_ordinal, header_block)`.
    pub loop_body_blocks: BTreeMap<(usize, BlockId), BTreeSet<BlockId>>,
    /// Reachable blocks that can reach `BlockId::ENTRY` via a CFG back-edge (empty if `bb0` has no preds).
    pub entry_backedge_blocks: BTreeSet<BlockId>,
}

/// Collect exact `(def_block, def_inst_idx, imm)` sites for every reachable single-def `Const`
/// vreg in `func` (excluding entry params and block params).
pub fn collect_single_def_const_sites(
    func: &MirFunc,
    dom_map: &GuardDominanceMap,
) -> BTreeMap<VReg, (BlockId, u32, u64)> {
    let mut def_counts: BTreeMap<VReg, usize> = BTreeMap::new();
    let mut const_vals: BTreeMap<VReg, (BlockId, u32, u64)> = BTreeMap::new();

    for &v in &func.entry_vregs {
        *def_counts.entry(v).or_insert(0) += 1;
    }
    for blk in &func.blocks {
        for &p in &blk.params {
            *def_counts.entry(p).or_insert(0) += 1;
        }
        let reachable = dom_map.idom.contains_key(&blk.id);
        for (inst_idx, inst) in blk.insts.iter().enumerate() {
            if let Some(d) = inst.def() {
                *def_counts.entry(d).or_insert(0) += 1;
                if reachable {
                    if let MirInst::Const { imm, .. } = inst {
                        const_vals.insert(d, (blk.id, inst_idx as u32, *imm));
                    }
                }
            }
        }
    }

    let mut sites = BTreeMap::new();
    for (v, site) in const_vals {
        if def_counts.get(&v).copied().unwrap_or(0) == 1 {
            sites.insert(v, site);
        }
    }
    sites
}

fn find_latest_live_cmp_in_block(
    blk: &MirBlock,
    cond: VReg,
) -> Option<(MirBinOp, VReg, VReg, usize)> {
    let (cmp_idx, op, lhs, rhs) = blk.insts.iter().enumerate().rev().find_map(|(idx, inst)| {
        if inst.def() == Some(cond) {
            match *inst {
                MirInst::BinOp { op, dst, lhs, rhs } if dst == cond && op.is_comparison() => {
                    // Reject self-overwriting comparisons (`dst == lhs || dst == rhs`):
                    // writing the 0/1 comparison result into `lhs` or `rhs` destroys the
                    // compared operand value immediately at `cmp_idx`.
                    if dst == lhs || dst == rhs {
                        Some(None)
                    } else {
                        Some(Some((idx, op, lhs, rhs)))
                    }
                }
                _ => Some(None),
            }
        } else {
            None
        }
    })??;
    for inst in &blk.insts[cmp_idx + 1..] {
        if let Some(d) = inst.def() {
            if d == lhs || d == rhs {
                return None;
            }
        }
    }
    Some((op, lhs, rhs, cmp_idx))
}

impl FactEnvironment {
    /// Construct an empty environment with exact dominator tree and write-site tracking.
    pub fn new(func: &MirFunc) -> Self {
        let dom_map = GuardDominanceMap::compute(func);
        let const_def_sites = collect_single_def_const_sites(func, &dom_map);
        let mut written_in_blocks: BTreeMap<VReg, BTreeSet<BlockId>> = BTreeMap::new();
        let mut written_params_in_blocks: BTreeMap<VReg, BTreeSet<BlockId>> = BTreeMap::new();
        let mut write_insts_in_blocks: BTreeMap<(VReg, BlockId), Vec<u32>> = BTreeMap::new();

        for blk in &func.blocks {
            for &p in &blk.params {
                written_in_blocks.entry(p).or_default().insert(blk.id);
                written_params_in_blocks
                    .entry(p)
                    .or_default()
                    .insert(blk.id);
            }
            for (inst_idx, inst) in blk.insts.iter().enumerate() {
                if let Some(d) = inst.def() {
                    written_in_blocks.entry(d).or_default().insert(blk.id);
                    write_insts_in_blocks
                        .entry((d, blk.id))
                        .or_default()
                        .push(inst_idx as u32);
                }
            }
        }

        // Only expose a constant in `const_vregs` if its defining instruction strictly
        // dominates EVERY reachable use (and if unused, only when defined in `BlockId::ENTRY`).
        let mut use_sites: BTreeMap<VReg, Vec<(BlockId, u32)>> = BTreeMap::new();
        let mut inst_uses = Vec::new();
        for &bid in &dom_map.rpo {
            let blk = &func.blocks[bid.index()];
            for (inst_idx, inst) in blk.insts.iter().enumerate() {
                inst_uses.clear();
                inst.uses(&mut inst_uses);
                for &u in &inst_uses {
                    if const_def_sites.contains_key(&u) {
                        use_sites.entry(u).or_default().push((bid, inst_idx as u32));
                    }
                }
            }
            inst_uses.clear();
            blk.terminator.uses(&mut inst_uses);
            let term_idx = blk.insts.len() as u32;
            for &u in &inst_uses {
                if const_def_sites.contains_key(&u) {
                    use_sites.entry(u).or_default().push((bid, term_idx));
                }
            }
        }

        let mut const_vregs = BTreeMap::new();
        for (&v, &(def_blk, def_idx, val)) in &const_def_sites {
            let all_dominated = match use_sites.get(&v) {
                None => def_blk == BlockId::ENTRY,
                Some(uses) => uses.iter().all(|&(use_blk, use_idx)| {
                    dom_map.strictly_dominates(def_blk, use_blk)
                        || (def_blk == use_blk && def_idx < use_idx)
                }),
            };
            if all_dominated {
                const_vregs.insert(v, val);
            }
        }

        let mut loop_body_blocks: BTreeMap<(usize, BlockId), BTreeSet<BlockId>> = BTreeMap::new();
        for lp in &func.loops {
            loop_body_blocks.insert((lp.ordinal, lp.header_block), lp.body_blocks.clone());
        }

        let mut entry_backedge_blocks = BTreeSet::new();
        if let Some(entry_preds) = dom_map.preds.get(&BlockId::ENTRY) {
            let mut work: Vec<BlockId> = entry_preds.clone();
            while let Some(cur) = work.pop() {
                if entry_backedge_blocks.insert(cur) {
                    if let Some(ps) = dom_map.preds.get(&cur) {
                        for &p in ps {
                            if !entry_backedge_blocks.contains(&p) {
                                work.push(p);
                            }
                        }
                    }
                }
            }
        }

        Self {
            dom_map,
            facts: Vec::new(),
            const_vregs,
            const_def_sites,
            written_in_blocks,
            written_params_in_blocks,
            write_insts_in_blocks,
            loop_body_blocks,
            entry_backedge_blocks,
        }
    }

    /// Return the constant value of `v` if `v` is a single-def constant whose definition
    /// strictly dominates `(use_block, use_inst)`.
    pub fn dominating_const_at(
        &self,
        v: VReg,
        use_block: BlockId,
        use_inst: u32,
    ) -> Option<u64> {
        let &(def_blk, def_idx, val) = self.const_def_sites.get(&v)?;
        if self.dom_map.strictly_dominates(def_blk, use_block)
            || (def_blk == use_block && def_idx < use_inst)
        {
            Some(val)
        } else {
            None
        }
    }

    fn has_param_write(&self, v: VReg, blk: BlockId) -> bool {
        self.written_params_in_blocks
            .get(&v)
            .is_some_and(|s| s.contains(&blk))
    }

    fn has_inst_write_in_range(&self, v: VReg, blk: BlockId, start_incl: u32, end_excl: u32) -> bool {
        self.write_insts_in_blocks
            .get(&(v, blk))
            .is_some_and(|ws| ws.iter().any(|&w| w >= start_incl && w < end_excl))
    }

    fn has_inst_write_from(&self, v: VReg, blk: BlockId, start_incl: u32) -> bool {
        self.write_insts_in_blocks
            .get(&(v, blk))
            .is_some_and(|ws| ws.iter().any(|&w| w >= start_incl))
    }

    fn forward_reach_avoiding(&self, start: BlockId, avoid: BlockId) -> BTreeSet<BlockId> {
        let mut visited = BTreeSet::new();
        let mut work = Vec::new();
        if let Some(succs) = self.dom_map.succs.get(&start) {
            for &s in succs {
                if s != avoid && visited.insert(s) {
                    work.push(s);
                }
            }
        }
        while let Some(cur) = work.pop() {
            if let Some(succs) = self.dom_map.succs.get(&cur) {
                for &s in succs {
                    if s != avoid && visited.insert(s) {
                        work.push(s);
                    }
                }
            }
        }
        visited
    }

    fn backward_reach_avoiding(&self, target: BlockId, avoid: BlockId) -> BTreeSet<BlockId> {
        let mut visited = BTreeSet::new();
        let mut work = Vec::new();
        if let Some(preds) = self.dom_map.preds.get(&target) {
            for &p in preds {
                if p != avoid && visited.insert(p) {
                    work.push(p);
                }
            }
        }
        while let Some(cur) = work.pop() {
            if let Some(preds) = self.dom_map.preds.get(&cur) {
                for &p in preds {
                    if p != avoid && visited.insert(p) {
                        work.push(p);
                    }
                }
            }
        }
        visited
    }

    /// Add a fact after validating that its `guard_block` is reachable and its origin is consistent.
    pub fn add_fact(&mut self, func: &MirFunc, fact: PinnedFact) -> Result<(), SharedRaError> {
        if fact.vreg.0 >= func.num_vregs {
            return Err(SharedRaError::ForgedFact {
                detail: format!("fact vreg {} out of bounds", fact.vreg),
            });
        }
        if let PinnedFactKind::UpperBoundVar { limit, strict: _ } = fact.kind {
            if limit.0 >= func.num_vregs {
                return Err(SharedRaError::ForgedFact {
                    detail: format!("fact limit vreg {limit} out of bounds"),
                });
            }
        }
        if !self.dom_map.idom.contains_key(&fact.guard_block) {
            return Err(SharedRaError::UnguardedFact {
                detail: format!(
                    "fact on {} claims unreachable guard block {}",
                    fact.vreg, fact.guard_block
                ),
            });
        }
        match &fact.origin {
            GuardOrigin::EntryRefinement { .. } | GuardOrigin::EntryPrecondition { .. } => {
                if fact.guard_block != BlockId::ENTRY {
                    return Err(SharedRaError::ForgedFact {
                        detail: format!(
                            "entry fact on {} must be pinned at bb0, got {}",
                            fact.vreg, fact.guard_block
                        ),
                    });
                }
            }
            GuardOrigin::BranchGuard {
                branch_block,
                taken_branch,
            } => {
                if branch_block.index() >= func.blocks.len() {
                    return Err(SharedRaError::ForgedFact {
                        detail: format!("branch_block {branch_block} out of range"),
                    });
                }
                let expected_target = match &func.blocks[branch_block.index()].terminator {
                    MirTerminator::CondBranch {
                        cond: _,
                        then_edge,
                        else_edge,
                    } => {
                        if then_edge.target == else_edge.target {
                            return Err(SharedRaError::UnguardedFact {
                                detail: format!(
                                    "branch guard origin {branch_block} has identical then/else target {}",
                                    then_edge.target
                                ),
                            });
                        }
                        if *taken_branch {
                            then_edge.target
                        } else {
                            else_edge.target
                        }
                    }
                    _ => {
                        return Err(SharedRaError::ForgedFact {
                            detail: format!(
                                "branch guard origin {branch_block} does not end with CondBranch"
                            ),
                        });
                    }
                };
                if fact.guard_block != expected_target {
                    return Err(SharedRaError::UnguardedFact {
                        detail: format!(
                            "branch guard from {branch_block} (taken={taken_branch}) must pin at {expected_target}, got {}",
                            fact.guard_block
                        ),
                    });
                }
                if !self
                    .dom_map
                    .is_sole_predecessor(*branch_block, fact.guard_block)
                {
                    return Err(SharedRaError::UnguardedFact {
                        detail: format!(
                            "branch target {} has multiple predecessors or is ENTRY; guard at {branch_block} does not exclusively dominate it",
                            fact.guard_block
                        ),
                    });
                }
            }
            GuardOrigin::LoopHeaderGuard {
                loop_ordinal,
                header_block,
            } => {
                let valid = func.loops.iter().any(|lp| {
                    lp.ordinal == *loop_ordinal
                        && lp.header_block == *header_block
                        && lp.body_entry_block == fact.guard_block
                });
                if !valid {
                    return Err(SharedRaError::ForgedFact {
                        detail: format!(
                            "loop header guard (ordinal={loop_ordinal}, header={header_block}) does not match MIR loop metadata"
                        ),
                    });
                }
                if !self
                    .dom_map
                    .is_sole_predecessor(*header_block, fact.guard_block)
                {
                    return Err(SharedRaError::UnguardedFact {
                        detail: format!(
                            "loop body entry {} is not exclusively dominated by header {header_block}",
                            fact.guard_block
                        ),
                    });
                }
            }
        }
        self.facts.push(fact);
        Ok(())
    }

    /// Fail-closed guard-dominance check: verifies that `fact` is strictly valid at
    /// `(use_block, use_inst)`, has NOT floated above or outside its justifying guard,
    /// and neither `fact.vreg` nor any referenced `UpperBoundVar.limit` has been mutated
    /// on any path from `(guard_block, valid_from_inst)` to `(use_block, use_inst)`.
    pub fn verify_fact_dominance(
        &self,
        fact: &PinnedFact,
        use_block: BlockId,
        use_inst: u32,
    ) -> Result<(), SharedRaError> {
        if let GuardOrigin::LoopHeaderGuard {
            loop_ordinal,
            header_block,
        } = fact.origin
        {
            let Some(body_blocks) = self.loop_body_blocks.get(&(loop_ordinal, header_block)) else {
                return Err(SharedRaError::UnguardedFact {
                    detail: format!(
                        "loop header guard (ordinal={loop_ordinal}, header={header_block}) missing loop body_blocks metadata"
                    ),
                });
            };
            if !body_blocks.contains(&use_block) {
                return Err(SharedRaError::UnguardedFact {
                    detail: format!(
                        "loop header guard (ordinal={loop_ordinal}) cannot escape loop body into {use_block}"
                    ),
                });
            }
        }

        let mut tracked: [Option<VReg>; 2] = [Some(fact.vreg), None];
        if let PinnedFactKind::UpperBoundVar { limit, strict: _ } = fact.kind {
            tracked[1] = Some(limit);
        }

        if fact.guard_block == use_block {
            if use_inst < fact.valid_from_inst {
                return Err(SharedRaError::UnguardedFact {
                    detail: format!(
                        "fact on {} pinned at {}:inst {} cannot float upward to {}:inst {}",
                        fact.vreg, fact.guard_block, fact.valid_from_inst, use_block, use_inst
                    ),
                });
            }
            for v in tracked.into_iter().flatten() {
                if fact.valid_from_inst == 0 && self.has_param_write(v, use_block) {
                    return Err(SharedRaError::UnguardedFact {
                        detail: format!(
                            "vreg {v} is overwritten by block param at {use_block}, invalidating fact pinned at {}",
                            fact.guard_block
                        ),
                    });
                }
                if self.has_inst_write_in_range(v, use_block, fact.valid_from_inst, use_inst) {
                    return Err(SharedRaError::UnguardedFact {
                        detail: format!(
                            "vreg {v} is mutated in {use_block} before inst {use_inst}, invalidating fact pinned at {}:inst {}",
                            fact.guard_block, fact.valid_from_inst
                        ),
                    });
                }
                if fact.guard_block == BlockId::ENTRY && !self.entry_backedge_blocks.is_empty() {
                    if let Some(writes) = self.written_in_blocks.get(&v) {
                        if writes.iter().any(|wb| self.entry_backedge_blocks.contains(wb)) {
                            return Err(SharedRaError::UnguardedFact {
                                detail: format!(
                                    "vreg {v} is mutated on a back-edge reaching ENTRY, invalidating entry fact"
                                ),
                            });
                        }
                    }
                }
            }
            return Ok(());
        }

        if !self.dom_map.strictly_dominates(fact.guard_block, use_block) {
            return Err(SharedRaError::UnguardedFact {
                detail: format!(
                    "guard block {} for fact on {} does not dominate use block {}",
                    fact.guard_block, fact.vreg, use_block
                ),
            });
        }

        let fwd = self.forward_reach_avoiding(fact.guard_block, fact.guard_block);
        let bwd = self.backward_reach_avoiding(use_block, fact.guard_block);
        let use_in_inner_cycle = fwd.contains(&use_block) && bwd.contains(&use_block);

        for v in tracked.into_iter().flatten() {
            // 1. Any mutation inside `guard_block` itself at/after `valid_from_inst`
            //    (or its block params when pinned at entry) invalidates facts for dominated blocks.
            if fact.valid_from_inst == 0 && self.has_param_write(v, fact.guard_block) {
                return Err(SharedRaError::UnguardedFact {
                    detail: format!(
                        "vreg {v} is overwritten by block param in guard block {}",
                        fact.guard_block
                    ),
                });
            }
            if self.has_inst_write_from(v, fact.guard_block, fact.valid_from_inst) {
                return Err(SharedRaError::UnguardedFact {
                    detail: format!(
                        "vreg {v} is reassigned in guard block {}, invalidating fact at {use_block}:inst {use_inst}",
                        fact.guard_block
                    ),
                });
            }

            // 2. Any mutation inside `use_block` before `use_inst` (or block param of `use_block`,
            //    or at/after `use_inst` if `use_block` is in an inner loop below `guard_block`).
            if self.has_param_write(v, use_block)
                || self.has_inst_write_in_range(v, use_block, 0, use_inst)
                || (use_in_inner_cycle && self.has_inst_write_from(v, use_block, use_inst))
            {
                return Err(SharedRaError::UnguardedFact {
                    detail: format!(
                        "vreg {v} is reassigned in use block {use_block}, invalidating fact pinned at {}",
                        fact.guard_block
                    ),
                });
            }

            // 3. Any mutation in an intermediate block lying on a `guard_block`-avoiding path
            //    from `guard_block` to `use_block`.
            if let Some(writes) = self.written_in_blocks.get(&v) {
                for &wb in writes {
                    if wb != use_block && fwd.contains(&wb) && bwd.contains(&wb) {
                        return Err(SharedRaError::UnguardedFact {
                            detail: format!(
                                "vreg {v} is reassigned in intervening block {wb}, invalidating fact pinned at {}",
                                fact.guard_block
                            ),
                        });
                    }
                }
            }

            // 4. Entry fact with CFG back-edge to `bb0`: reject if any block reaching `bb0` writes `v`.
            if fact.guard_block == BlockId::ENTRY && !self.entry_backedge_blocks.is_empty() {
                if let Some(writes) = self.written_in_blocks.get(&v) {
                    if writes.iter().any(|wb| self.entry_backedge_blocks.contains(wb)) {
                        return Err(SharedRaError::UnguardedFact {
                            detail: format!(
                                "vreg {v} is mutated on a back-edge reaching ENTRY, invalidating entry fact"
                            ),
                        });
                    }
                }
            }
        }
        Ok(())
    }

    /// Return all verified facts dominating `(use_block, use_inst)` for `vreg`.
    pub fn dominating_facts_for(
        &self,
        vreg: VReg,
        use_block: BlockId,
        use_inst: u32,
    ) -> Vec<&PinnedFact> {
        self.facts
            .iter()
            .filter(|f| {
                f.vreg == vreg
                    && self
                        .verify_fact_dominance(f, use_block, use_inst)
                        .is_ok()
            })
            .collect()
    }

    /// Extract facts from a `.nssa` [`CanonicalRefinedType`] on parameter `vreg` (pinned at `bb0:0`).
    pub fn ingest_canonical_refined_type(
        &mut self,
        func: &MirFunc,
        vreg: VReg,
        ty: &CanonicalRefinedType,
        named_vregs: &BTreeMap<String, VReg>,
    ) -> Result<usize, SharedRaError> {
        let type_id = ty.refine_type_id().to_hex();
        let mut added = 0usize;

        // 1. Distinguish unsigned vs signed primitive base types:
        //    - Unsigned/Bool have direct unsigned range `[0, base_hi]`.
        //    - Signed (`I8`, `I16`, `I32`, `I64`) MUST NOT feed unsigned range extraction unless
        //      the predicate ALSO proves a non-negative lower bound (`v >= 0` in signed order)!
        let (unsigned_hi, signed_max): (Option<u64>, Option<u64>) = match ty.base_prim() {
            RefinePrimType::Bool => (Some(1), None),
            RefinePrimType::U8 => (Some(u64::from(u8::MAX)), None),
            RefinePrimType::U16 => (Some(u64::from(u16::MAX)), None),
            RefinePrimType::U32 => (Some(u64::from(u32::MAX)), None),
            RefinePrimType::U64 => (Some(u64::MAX), None),
            RefinePrimType::I8 => (None, Some(i8::MAX as u64)),
            RefinePrimType::I16 => (None, Some(i16::MAX as u64)),
            RefinePrimType::I32 => (None, Some(i32::MAX as u64)),
            RefinePrimType::I64 => (None, Some(i64::MAX as u64)),
        };
        if let Some(hi) = unsigned_hi {
            self.add_fact(
                func,
                PinnedFact {
                    vreg,
                    kind: PinnedFactKind::Range { lo: 0, hi },
                    origin: GuardOrigin::EntryRefinement {
                        refine_type_id: type_id.clone(),
                    },
                    guard_block: BlockId::ENTRY,
                    valid_from_inst: 0,
                },
            )?;
            added += 1;
        }

        // 2. Canonical refinement digest anchor.
        self.add_fact(
            func,
            PinnedFact {
                vreg,
                kind: PinnedFactKind::CanonRefinement {
                    refine_type_id: type_id.clone(),
                    pred_summary: ty.canon_pred_string(),
                },
                origin: GuardOrigin::EntryRefinement {
                    refine_type_id: type_id.clone(),
                },
                guard_block: BlockId::ENTRY,
                valid_from_inst: 0,
            },
        )?;
        added += 1;

        // 3. Extract range, non-zero, upper-bound-var, and alignment facts from `canon_pred`.
        //    For signed base types (`I8`/`I16`/`I32`/`I64`), ONLY extract unsigned facts if a
        //    non-negative lower bound (`v >= 0`, `c <= signed_max`) is ALSO established!
        let extracted = match signed_max {
            None => extract_facts_from_canon_pred(ty.canon_pred(), named_vregs),
            Some(smax) => {
                if canon_pred_proves_nonneg(ty.canon_pred(), smax) {
                    let mut facts = vec![PinnedFactKind::Range { lo: 0, hi: smax }];
                    collect_canon_pred_facts_bounded(
                        ty.canon_pred(),
                        named_vregs,
                        Some(smax),
                        &mut facts,
                    );
                    facts
                } else {
                    Vec::new()
                }
            }
        };
        for kind in extracted {
            self.add_fact(
                func,
                PinnedFact {
                    vreg,
                    kind,
                    origin: GuardOrigin::EntryRefinement {
                        refine_type_id: type_id.clone(),
                    },
                    guard_block: BlockId::ENTRY,
                    valid_from_inst: 0,
                },
            )?;
            added += 1;
        }
        Ok(added)
    }

    /// Automatically harvest dominating facts from MIR conditional branches and structured loops.
    pub fn harvest_cfg_and_loop_guards(&mut self, func: &MirFunc) -> Result<usize, SharedRaError> {
        let mut added = 0usize;

        // 1. Structured loop bounds: inside `lp.body_entry_block`, `iter_vreg < count_vreg`,
        //    ONLY when `lp.header_block` actually branches on a live `Ult(iter_vreg, count_vreg)`
        //    to distinct `body_entry_block != else_target` and exclusively dominates `body_entry_block`.
        for lp in &func.loops {
            if !self
                .dom_map
                .is_sole_predecessor(lp.header_block, lp.body_entry_block)
            {
                continue;
            }
            let Some(hdr_blk) = func.blocks.get(lp.header_block.index()) else {
                continue;
            };
            let MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } = &hdr_blk.terminator
            else {
                continue;
            };
            if then_edge.target != lp.body_entry_block || then_edge.target == else_edge.target {
                continue;
            }
            let Some((op, lhs, rhs, _)) = find_latest_live_cmp_in_block(hdr_blk, *cond) else {
                continue;
            };
            if op != MirBinOp::Ult || lhs != lp.iter_vreg || rhs != lp.count_vreg {
                continue;
            }
            self.add_fact(
                func,
                PinnedFact {
                    vreg: lp.iter_vreg,
                    kind: PinnedFactKind::UpperBoundVar {
                        limit: lp.count_vreg,
                        strict: true,
                    },
                    origin: GuardOrigin::LoopHeaderGuard {
                        loop_ordinal: lp.ordinal,
                        header_block: lp.header_block,
                    },
                    guard_block: lp.body_entry_block,
                    valid_from_inst: 0,
                },
            )?;
            added += 1;
        }

        // 2. Dominating conditional branch guards (`cmp` feeding `CondBranch`).
        for &bid in &self.dom_map.rpo.clone() {
            let blk = &func.blocks[bid.index()];
            let MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } = &blk.terminator
            else {
                continue;
            };
            // Never harvest branch facts when both arms jump to the same block!
            if then_edge.target == else_edge.target {
                continue;
            }
            // Require the LATEST def of `cond` in `blk` to be a non-self-overwriting comparison
            // with NO subsequent def of `lhs` or `rhs` in `blk`.
            let Some((op, lhs, rhs, cmp_idx)) = find_latest_live_cmp_in_block(blk, *cond) else {
                continue;
            };
            let lhs_const = self.dominating_const_at(lhs, bid, cmp_idx as u32);
            let rhs_const = self.dominating_const_at(rhs, bid, cmp_idx as u32);

            // Pin facts on `then_edge.target` ONLY if `bid` is its sole predecessor (and != ENTRY).
            if self.dom_map.is_sole_predecessor(bid, then_edge.target) {
                for (v, kind) in derive_branch_facts(op, lhs, rhs, true, lhs_const, rhs_const) {
                    self.add_fact(
                        func,
                        PinnedFact {
                            vreg: v,
                            kind,
                            origin: GuardOrigin::BranchGuard {
                                branch_block: bid,
                                taken_branch: true,
                            },
                            guard_block: then_edge.target,
                            valid_from_inst: 0,
                        },
                    )?;
                    added += 1;
                }
            }

            // Pin negated facts on `else_edge.target` ONLY if `bid` is its sole predecessor (and != ENTRY).
            if self.dom_map.is_sole_predecessor(bid, else_edge.target) {
                for (v, kind) in derive_branch_facts(op, lhs, rhs, false, lhs_const, rhs_const) {
                    self.add_fact(
                        func,
                        PinnedFact {
                            vreg: v,
                            kind,
                            origin: GuardOrigin::BranchGuard {
                                branch_block: bid,
                                taken_branch: false,
                            },
                            guard_block: else_edge.target,
                            valid_from_inst: 0,
                        },
                    )?;
                    added += 1;
                }
            }
        }

        Ok(added)
    }
}

fn derive_branch_facts(
    op: MirBinOp,
    lhs: VReg,
    rhs: VReg,
    taken: bool,
    lhs_const: Option<u64>,
    rhs_const: Option<u64>,
) -> Vec<(VReg, PinnedFactKind)> {
    let mut out = Vec::new();
    match (op, taken) {
        (MirBinOp::Ult, true) => {
            out.push((
                lhs,
                PinnedFactKind::UpperBoundVar {
                    limit: rhs,
                    strict: true,
                },
            ));
            if let Some(c) = rhs_const {
                if c > 0 {
                    out.push((lhs, PinnedFactKind::Range { lo: 0, hi: c - 1 }));
                }
            }
        }
        (MirBinOp::Ule, true) => {
            out.push((
                lhs,
                PinnedFactKind::UpperBoundVar {
                    limit: rhs,
                    strict: false,
                },
            ));
            if let Some(c) = rhs_const {
                out.push((lhs, PinnedFactKind::Range { lo: 0, hi: c }));
            }
        }
        (MirBinOp::Ult, false) => {
            // !(lhs < rhs) => rhs <= lhs
            out.push((
                rhs,
                PinnedFactKind::UpperBoundVar {
                    limit: lhs,
                    strict: false,
                },
            ));
            if let Some(c) = rhs_const {
                out.push((lhs, PinnedFactKind::Range { lo: c, hi: u64::MAX }));
            }
        }
        (MirBinOp::Ule, false) => {
            // !(lhs <= rhs) => rhs < lhs
            out.push((
                rhs,
                PinnedFactKind::UpperBoundVar {
                    limit: lhs,
                    strict: true,
                },
            ));
            if let Some(c) = rhs_const {
                if let Some(lo) = c.checked_add(1) {
                    out.push((lhs, PinnedFactKind::Range { lo, hi: u64::MAX }));
                }
            }
        }
        (MirBinOp::Ne, true) | (MirBinOp::Eq, false) => {
            if rhs_const == Some(0) {
                out.push((lhs, PinnedFactKind::NonZero));
                out.push((lhs, PinnedFactKind::Range { lo: 1, hi: u64::MAX }));
            } else if lhs_const == Some(0) {
                out.push((rhs, PinnedFactKind::NonZero));
                out.push((rhs, PinnedFactKind::Range { lo: 1, hi: u64::MAX }));
            }
        }
        (MirBinOp::Eq, true) | (MirBinOp::Ne, false) => {
            if let Some(c) = rhs_const {
                out.push((lhs, PinnedFactKind::Range { lo: c, hi: c }));
            } else if let Some(c) = lhs_const {
                out.push((rhs, PinnedFactKind::Range { lo: c, hi: c }));
            }
        }
        _ => {}
    }
    out
}

/// Return `true` iff `pred` (top-level conjunction or atomic comparison) proves a signed
/// non-negative lower bound `0 <= #0` using only non-negative immediates `<= signed_max`.
fn canon_pred_proves_nonneg(pred: &CanonRefinePred, signed_max: u64) -> bool {
    match pred {
        CanonRefinePred::And(conjuncts) => conjuncts
            .iter()
            .any(|c| canon_pred_proves_nonneg(c, signed_max)),
        CanonRefinePred::Cmp { op, lhs, rhs } => match (op, lhs, rhs) {
            // `C <= #0` (canonicalized from `#0 >= C`) with non-negative `C <= signed_max`.
            (CanonCmpOp::Le, CanonRefineExpr::Imm(c), CanonRefineExpr::DeBruijn(0)) => {
                *c <= signed_max
            }
            // `C < #0` (canonicalized from `#0 > C`) with non-negative `C < signed_max`.
            (CanonCmpOp::Lt, CanonRefineExpr::Imm(c), CanonRefineExpr::DeBruijn(0)) => {
                *c < signed_max
            }
            // `#0 == C` or `C == #0` with non-negative `C <= signed_max`.
            (CanonCmpOp::Eq, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(c))
            | (CanonCmpOp::Eq, CanonRefineExpr::Imm(c), CanonRefineExpr::DeBruijn(0)) => {
                *c <= signed_max
            }
            _ => false,
        },
        CanonRefinePred::BoolLit(_) | CanonRefinePred::Not(_) | CanonRefinePred::Or(_) => false,
    }
}

/// Extract sound unsigned [`PinnedFactKind`]s from a canonical `.nssa` refinement predicate (`#0`).
///
/// Callers with signed base types (`RefinePrimType::{I8,I16,I32,I64}`) MUST establish a
/// non-negative lower bound before extracting unsigned bounds (enforced by
/// [`FactEnvironment::ingest_canonical_refined_type`]).
pub fn extract_facts_from_canon_pred(
    pred: &CanonRefinePred,
    named_vregs: &BTreeMap<String, VReg>,
) -> Vec<PinnedFactKind> {
    let mut out = Vec::new();
    collect_canon_pred_facts_bounded(pred, named_vregs, None, &mut out);
    out
}

fn collect_canon_pred_facts_bounded(
    pred: &CanonRefinePred,
    named_vregs: &BTreeMap<String, VReg>,
    signed_max: Option<u64>,
    out: &mut Vec<PinnedFactKind>,
) {
    let hi_cap = signed_max.unwrap_or(u64::MAX);
    let imm_ok = |c: u64| -> bool { signed_max.is_none_or(|smax| c <= smax) };

    match pred {
        CanonRefinePred::And(conjuncts) => {
            for c in conjuncts {
                collect_canon_pred_facts_bounded(c, named_vregs, signed_max, out);
            }
        }
        CanonRefinePred::Cmp { op, lhs, rhs } => match (op, lhs, rhs) {
            // `#0 < C`
            (CanonCmpOp::Lt, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(c)) => {
                if *c > 0 && imm_ok(*c) {
                    out.push(PinnedFactKind::Range {
                        lo: 0,
                        hi: (c - 1).min(hi_cap),
                    });
                }
            }
            // `#0 <= C`
            (CanonCmpOp::Le, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(c)) => {
                if imm_ok(*c) {
                    out.push(PinnedFactKind::Range {
                        lo: 0,
                        hi: (*c).min(hi_cap),
                    });
                }
            }
            // `C < #0` (from canonicalized `#0 > C`)
            (CanonCmpOp::Lt, CanonRefineExpr::Imm(c), CanonRefineExpr::DeBruijn(0)) => {
                if imm_ok(*c) {
                    if let Some(lo) = c.checked_add(1) {
                        if lo <= hi_cap {
                            out.push(PinnedFactKind::Range { lo, hi: hi_cap });
                            if lo >= 1 {
                                out.push(PinnedFactKind::NonZero);
                            }
                        }
                    }
                }
            }
            // `C <= #0` (from canonicalized `#0 >= C`)
            (CanonCmpOp::Le, CanonRefineExpr::Imm(c), CanonRefineExpr::DeBruijn(0)) => {
                if imm_ok(*c) && *c <= hi_cap {
                    out.push(PinnedFactKind::Range {
                        lo: *c,
                        hi: hi_cap,
                    });
                    if *c >= 1 {
                        out.push(PinnedFactKind::NonZero);
                    }
                }
            }
            // `#0 != 0` or `0 != #0`
            (CanonCmpOp::Ne, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(0))
            | (CanonCmpOp::Ne, CanonRefineExpr::Imm(0), CanonRefineExpr::DeBruijn(0)) => {
                out.push(PinnedFactKind::NonZero);
                out.push(PinnedFactKind::Range { lo: 1, hi: hi_cap });
            }
            // `#0 == C` or `C == #0`
            (CanonCmpOp::Eq, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(c))
            | (CanonCmpOp::Eq, CanonRefineExpr::Imm(c), CanonRefineExpr::DeBruijn(0)) => {
                if imm_ok(*c) {
                    out.push(PinnedFactKind::Range { lo: *c, hi: *c });
                    if *c != 0 {
                        out.push(PinnedFactKind::NonZero);
                    }
                }
            }
            // `#0 < var` / `#0 <= var`
            (CanonCmpOp::Lt, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Var(name)) => {
                if let Some(&lim) = named_vregs.get(name) {
                    out.push(PinnedFactKind::UpperBoundVar {
                        limit: lim,
                        strict: true,
                    });
                }
            }
            (CanonCmpOp::Le, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Var(name)) => {
                if let Some(&lim) = named_vregs.get(name) {
                    out.push(PinnedFactKind::UpperBoundVar {
                        limit: lim,
                        strict: false,
                    });
                }
            }
            // `(#0 & mask) == 0` where `mask + 1` is a power of 2 => alignment fact!
            (
                CanonCmpOp::Eq,
                CanonRefineExpr::BinOp {
                    op: RefineArithOp::Band,
                    lhs: bl,
                    rhs: br,
                },
                CanonRefineExpr::Imm(0),
            )
            | (
                CanonCmpOp::Eq,
                CanonRefineExpr::Imm(0),
                CanonRefineExpr::BinOp {
                    op: RefineArithOp::Band,
                    lhs: bl,
                    rhs: br,
                },
            ) => {
                let mask = match (bl.as_ref(), br.as_ref()) {
                    (CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(m))
                    | (CanonRefineExpr::Imm(m), CanonRefineExpr::DeBruijn(0)) => Some(*m),
                    _ => None,
                };
                if let Some(m) = mask {
                    if let Some(align) = m.checked_add(1) {
                        if align >= 2 && align.is_power_of_two() {
                            out.push(PinnedFactKind::Alignment { align_pow2: align });
                        }
                    }
                }
            }
            _ => {}
        },
        CanonRefinePred::BoolLit(_) | CanonRefinePred::Not(_) | CanonRefinePred::Or(_) => {}
    }
}

/// Tightest unsigned interval `[lo, hi]` entailed by all dominating facts on `vreg`.
pub(crate) fn tight_range_for(
    env: &FactEnvironment,
    vreg: VReg,
    blk: BlockId,
    inst: u32,
) -> (u64, u64, Option<&PinnedFact>) {
    if let Some(c) = env.dominating_const_at(vreg, blk, inst) {
        return (c, c, None);
    }
    let mut lo = 0u64;
    let mut hi = u64::MAX;
    let mut witness: Option<&PinnedFact> = None;
    for f in env.dominating_facts_for(vreg, blk, inst) {
        match f.kind {
            PinnedFactKind::Range { lo: flo, hi: fhi } => {
                if flo > lo {
                    lo = flo;
                    witness = Some(f);
                }
                if fhi < hi {
                    hi = fhi;
                    witness = Some(f);
                }
            }
            PinnedFactKind::NonZero => {
                if lo == 0 {
                    lo = 1;
                    witness = Some(f);
                }
            }
            _ => {}
        }
    }
    (lo, hi, witness)
}

/// Check if dominating facts prove `value < limit` (when `!inclusive`) or `value <= limit`.
fn prove_upper_bound<'a>(
    env: &'a FactEnvironment,
    value: VReg,
    limit: VReg,
    inclusive: bool,
    blk: BlockId,
    inst: u32,
) -> Option<&'a PinnedFact> {
    // 1. Direct relational fact `UpperBoundVar { limit, strict }`.
    for f in env.dominating_facts_for(value, blk, inst) {
        if let PinnedFactKind::UpperBoundVar {
            limit: f_lim,
            strict,
        } = f.kind
        {
            if f_lim == limit && (strict || inclusive) {
                return Some(f);
            }
        }
    }
    // 2. Interval comparison: `hi(value) < lo(limit)` (or `<=` when inclusive).
    let (_, val_hi, val_wit) = tight_range_for(env, value, blk, inst);
    let (lim_lo, _, lim_wit) = tight_range_for(env, limit, blk, inst);
    let proved = if inclusive {
        val_hi <= lim_lo
    } else {
        val_hi < lim_lo
    };
    if proved {
        return val_wit.or(lim_wit);
    }
    None
}

/// Check if dominating facts statically decide a comparison `op(lhs, rhs)` as always true or always false.
fn decide_comparison<'a>(
    env: &'a FactEnvironment,
    op: MirBinOp,
    lhs: VReg,
    rhs: VReg,
    blk: BlockId,
    inst: u32,
) -> Option<(bool, &'a PinnedFact)> {
    // Direct relational checks first.
    match op {
        MirBinOp::Ult => {
            if let Some(f) = prove_upper_bound(env, lhs, rhs, false, blk, inst) {
                return Some((true, f));
            }
            if let Some(f) = prove_upper_bound(env, rhs, lhs, true, blk, inst) {
                // rhs <= lhs => !(lhs < rhs)
                return Some((false, f));
            }
        }
        MirBinOp::Ule => {
            if let Some(f) = prove_upper_bound(env, lhs, rhs, true, blk, inst) {
                return Some((true, f));
            }
            if let Some(f) = prove_upper_bound(env, rhs, lhs, false, blk, inst) {
                // rhs < lhs => !(lhs <= rhs)
                return Some((false, f));
            }
        }
        MirBinOp::Ne => {
            let (l_lo, l_hi, lw) = tight_range_for(env, lhs, blk, inst);
            let (r_lo, r_hi, rw) = tight_range_for(env, rhs, blk, inst);
            if l_hi < r_lo || r_hi < l_lo {
                if let Some(w) = lw.or(rw) {
                    return Some((true, w));
                }
            }
            if l_lo == l_hi && r_lo == r_hi && l_lo == r_lo {
                if let Some(w) = lw.or(rw) {
                    return Some((false, w));
                }
            }
        }
        MirBinOp::Eq => {
            let (l_lo, l_hi, lw) = tight_range_for(env, lhs, blk, inst);
            let (r_lo, r_hi, rw) = tight_range_for(env, rhs, blk, inst);
            if l_hi < r_lo || r_hi < l_lo {
                if let Some(w) = lw.or(rw) {
                    return Some((false, w));
                }
            }
            if l_lo == l_hi && r_lo == r_hi && l_lo == r_lo {
                if let Some(w) = lw.or(rw) {
                    return Some((true, w));
                }
            }
        }
        _ => {}
    }
    None
}

/// Apply sound guard-dominated bounds-check and dead-branch elisions to `func`,
/// emitting a strictly data-only [`ElisionReport`].
pub fn apply_fact_elisions(
    func: &mut MirFunc,
    env: &FactEnvironment,
) -> Result<ElisionReport, SharedRaError> {
    let mut witnesses: Vec<ElisionWitness> = Vec::new();
    let mut bounds_checks_elided = 0usize;
    let mut dead_branches_elided = 0usize;

    for blk_idx in 0..func.blocks.len() {
        let bid = BlockId(blk_idx as u32);
        if !env.dom_map.idom.contains_key(&bid) {
            continue;
        }

        // 1. Redundant `BoundsCheck` elision.
        let num_insts = func.blocks[blk_idx].insts.len();
        for inst_idx in 0..num_insts {
            let inst = func.blocks[blk_idx].insts[inst_idx].clone();
            if let MirInst::BoundsCheck {
                value,
                limit,
                inclusive,
                site_id: _,
            } = inst
            {
                if let Some(fact) =
                    prove_upper_bound(env, value, limit, inclusive, bid, inst_idx as u32)
                {
                    // Re-verify dominance explicitly (defense-in-depth).
                    env.verify_fact_dominance(fact, bid, inst_idx as u32)?;
                    func.blocks[blk_idx].insts[inst_idx] = MirInst::Nop;
                    bounds_checks_elided = bounds_checks_elided.saturating_add(1);
                    witnesses.push(ElisionWitness {
                        block: bid,
                        inst_index: inst_idx as u32,
                        kind: ElisionKind::RedundantBoundsCheck,
                        subject_vreg: value,
                        justifying_guard_block: fact.guard_block,
                        justifying_origin: fact.origin.clone(),
                        justifying_fact: fact.kind.clone(),
                    });
                }
            }
        }

        // 2. Dead-branch elision on `CondBranch` whose condition is statically decided
        //    by dominating facts.
        let term = func.blocks[blk_idx].terminator.clone();
        if let MirTerminator::CondBranch {
            cond,
            then_edge,
            else_edge,
        } = term
        {
            let term_inst_idx = func.blocks[blk_idx].insts.len() as u32;
            // Require the LATEST def of `cond` in this block to be a live comparison with
            // NO subsequent redefinition of `lhs` or `rhs` in this block.
            let cmp_def = find_latest_live_cmp_in_block(&func.blocks[blk_idx], cond);

            let decision: Option<(bool, VReg, u32, &PinnedFact)> =
                if let Some((op, lhs, rhs, cmp_idx)) = cmp_def {
                    let cmp_pos = cmp_idx as u32;
                    decide_comparison(env, op, lhs, rhs, bid, cmp_pos)
                        .map(|(val, fact)| (val, lhs, cmp_pos, fact))
                } else {
                    // Or `cond` itself is known non-zero or zero via dominating facts.
                    let (lo, hi, wit) = tight_range_for(env, cond, bid, term_inst_idx);
                    if lo >= 1 {
                        wit.map(|f| (true, cond, term_inst_idx, f))
                    } else if hi == 0 {
                        wit.map(|f| (false, cond, term_inst_idx, f))
                    } else {
                        None
                    }
                };

            if let Some((always_true, subject_vreg, verify_pos, fact)) = decision {
                env.verify_fact_dominance(fact, bid, verify_pos)?;
                let chosen_edge: BlockArgEdge = if always_true { then_edge } else { else_edge };
                func.blocks[blk_idx].terminator = MirTerminator::Jump(chosen_edge);
                dead_branches_elided = dead_branches_elided.saturating_add(1);
                witnesses.push(ElisionWitness {
                    block: bid,
                    inst_index: term_inst_idx,
                    kind: if always_true {
                        ElisionKind::DeadBranchAlwaysTrue
                    } else {
                        ElisionKind::DeadBranchAlwaysFalse
                    },
                    subject_vreg,
                    justifying_guard_block: fact.guard_block,
                    justifying_origin: fact.origin.clone(),
                    justifying_fact: fact.kind.clone(),
                });
            }
        }
    }

    let mut report = ElisionReport {
        schema: ELISION_WITNESS_SCHEMA,
        trust_role: "untrusted_compiler_data_only",
        execution_admitted: false,
        facts_checked: env.facts.len(),
        bounds_checks_elided,
        dead_branches_elided,
        witnesses,
        witness_blake3: String::new(),
    };
    report.witness_blake3 = compute_elision_witness_blake3(&report);
    Ok(report)
}

#[cfg(test)]
mod p0_3_fact_soundness_tests {
    use super::*;
    use crate::shared_ra::mir::{MirLoopMeta, RegClass};
    use noble_verify_core::vcgen_refine_pipeline::refinements::canonicalize_refinement_type;

    fn make_func(
        name: &str,
        arity: usize,
        num_vregs: u32,
        entry_vregs: Vec<VReg>,
        ret_vreg: VReg,
        blocks: Vec<MirBlock>,
        loops: Vec<MirLoopMeta>,
    ) -> MirFunc {
        MirFunc {
            name: name.to_string(),
            ssa_blake3: "0".repeat(64),
            arity,
            num_vregs,
            vreg_classes: vec![RegClass::Gpr; num_vregs as usize],
            entry_vregs,
            ret_vreg,
            blocks,
            loops,
            source_slot_map: BTreeMap::new(),
            source_num_slots: 0,
            source_ret_slot: 0,
        }
    }

    /// Exploit (a): Same-block mutation (`guard_block == use_block`) MUST invalidate
    /// facts on `fact.vreg` (both via instruction write and via block param overwrite).
    #[test]
    fn neg_p0_3a_same_block_mutation_does_not_elide_bounds_check() {
        // bb0: cond = (v0 < v1); cond_br cond -> bb1 else bb2
        // bb1: v0 = const 999; BoundsCheck(v0 < v1); ret v0
        // bb2: ret v1
        let mut func = make_func(
            "neg_same_block_mut",
            2,
            3,
            vec![VReg(0), VReg(1)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: VReg(2),
                        lhs: VReg(0),
                        rhs: VReg(1),
                    }],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(2),
                        then_edge: BlockArgEdge::plain(BlockId(1)),
                        else_edge: BlockArgEdge::plain(BlockId(2)),
                    },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![
                        MirInst::Const {
                            dst: VReg(0),
                            imm: 999,
                        },
                        MirInst::BoundsCheck {
                            value: VReg(0),
                            limit: VReg(1),
                            inclusive: false,
                            site_id: 1,
                        },
                    ],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![],
                    terminator: MirTerminator::Return { value: VReg(1) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );

        let mut env = FactEnvironment::new(&func);
        env.harvest_cfg_and_loop_guards(&func).expect("harvest");
        let rep = apply_fact_elisions(&mut func, &env).expect("elide");
        assert_eq!(
            rep.bounds_checks_elided, 0,
            "same-block mutation of v0 MUST prevent BoundsCheck elision"
        );
        assert_eq!(func.bounds_check_count(), 1);

        // Also test block-param overwrite of `v0` at entry to `bb1`.
        let mut func_param = make_func(
            "neg_same_block_param_mut",
            2,
            4,
            vec![VReg(0), VReg(1)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![
                        MirInst::Const {
                            dst: VReg(3),
                            imm: 999,
                        },
                        MirInst::BinOp {
                            op: MirBinOp::Ult,
                            dst: VReg(2),
                            lhs: VReg(0),
                            rhs: VReg(1),
                        },
                    ],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(2),
                        then_edge: BlockArgEdge::with_args(BlockId(1), vec![VReg(3)]),
                        else_edge: BlockArgEdge::plain(BlockId(2)),
                    },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![VReg(0)],
                    insts: vec![MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(1),
                        inclusive: false,
                        site_id: 2,
                    }],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![],
                    terminator: MirTerminator::Return { value: VReg(1) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );
        let mut env_p = FactEnvironment::new(&func_param);
        env_p.harvest_cfg_and_loop_guards(&func_param).expect("harvest");
        let rep_p = apply_fact_elisions(&mut func_param, &env_p).expect("elide");
        assert_eq!(
            rep_p.bounds_checks_elided, 0,
            "block-param overwrite of v0 at bb1 MUST prevent BoundsCheck elision"
        );
        assert_eq!(func_param.bounds_check_count(), 1);
    }

    /// Exploit (b): Entry-block (`bb0`) mutation MUST invalidate entry refinements
    /// for dominated blocks (no `wb != BlockId::ENTRY` bypass!).
    #[test]
    fn neg_p0_3b_entry_block_mutation_invalidates_entry_refinement_in_dominated_blocks() {
        let canon_ty = canonicalize_refinement_type(
            RefinePrimType::U64,
            "v < 64",
            Some("v"),
            &BTreeSet::new(),
        )
        .expect("canonicalize v < 64");

        // bb0: c64 = const 64; v0 = const 1000; jump bb1
        // bb1: BoundsCheck(v0 < c64); ret v0
        let mut func = make_func(
            "neg_entry_mut",
            1,
            2,
            vec![VReg(0)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![
                        MirInst::Const {
                            dst: VReg(1),
                            imm: 64,
                        },
                        MirInst::Const {
                            dst: VReg(0),
                            imm: 1000,
                        },
                    ],
                    terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(1),
                        inclusive: false,
                        site_id: 1,
                    }],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );

        let mut env = FactEnvironment::new(&func);
        env.ingest_canonical_refined_type(&func, VReg(0), &canon_ty, &BTreeMap::new())
            .expect("ingest");
        let rep = apply_fact_elisions(&mut func, &env).expect("elide");
        assert_eq!(
            rep.bounds_checks_elided, 0,
            "mutation of v0 in bb0 MUST invalidate entry refinement in dominated bb1"
        );
        assert_eq!(func.bounds_check_count(), 1);
    }

    /// Exploit (c): Mutating `UpperBoundVar.limit` MUST invalidate `v < limit`
    /// both in the same block and across dominated blocks!
    #[test]
    fn neg_p0_3c_upper_bound_limit_mutation_invalidates_relational_fact() {
        // bb0: c = (v0 < v1); cond_br c -> bb1 else bb2
        // bb1: v1 = const 1; BoundsCheck(v0 < v1); jump bb3
        // bb2: ret v1
        // bb3: BoundsCheck(v0 < v1); ret v0
        let mut func = make_func(
            "neg_limit_mut",
            2,
            3,
            vec![VReg(0), VReg(1)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: VReg(2),
                        lhs: VReg(0),
                        rhs: VReg(1),
                    }],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(2),
                        then_edge: BlockArgEdge::plain(BlockId(1)),
                        else_edge: BlockArgEdge::plain(BlockId(2)),
                    },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![
                        MirInst::Const {
                            dst: VReg(1),
                            imm: 1,
                        },
                        MirInst::BoundsCheck {
                            value: VReg(0),
                            limit: VReg(1),
                            inclusive: false,
                            site_id: 1,
                        },
                    ],
                    terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(3))),
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![],
                    terminator: MirTerminator::Return { value: VReg(1) },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(3),
                    params: vec![],
                    insts: vec![MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(1),
                        inclusive: false,
                        site_id: 2,
                    }],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );

        let mut env = FactEnvironment::new(&func);
        env.harvest_cfg_and_loop_guards(&func).expect("harvest");
        let rep = apply_fact_elisions(&mut func, &env).expect("elide");
        assert_eq!(
            rep.bounds_checks_elided, 0,
            "mutation of UpperBoundVar.limit (v1) MUST prevent BoundsCheck elision in bb1 and bb3"
        );
        assert_eq!(func.bounds_check_count(), 2);
    }

    /// Exploit (d): `LoopHeaderGuard` MUST allow pre-increment elision inside the loop body,
    /// while REFUSING post-increment checks and break targets outside `body_blocks`!
    #[test]
    fn neg_p0_3d_loop_header_guard_rejects_post_increment_and_break_target_elision() {
        // v0 = count, v1 = iter, v2 = cmp, v3 = one, v4 = break_flag
        // bb0: v1 = const 0; jump bb1
        // bb1 (header): v2 = (v1 < v0); cond_br v2 -> bb2 else bb4
        // bb2 (body_entry & latch):
        //   inst 0: BoundsCheck(v1 < v0)  <-- PRE-increment (valid, elided!)
        //   inst 1: v3 = const 1
        //   inst 2: v1 = v1 + v3          <-- increments iter!
        //   inst 3: BoundsCheck(v1 < v0)  <-- POST-increment (MUST NOT elide!)
        //   cond_br v4 -> bb3 (break_target) else bb1 (backedge)
        // bb3 (break_target, outside body_blocks):
        //   inst 0: BoundsCheck(v1 < v0)  <-- POST-increment break target (MUST NOT elide!)
        //   ret v1
        // bb4 (exit): ret v1
        let mut body_blocks = BTreeSet::new();
        body_blocks.insert(BlockId(2));
        let loop_meta = MirLoopMeta {
            ordinal: 0,
            header_block: BlockId(1),
            body_entry_block: BlockId(2),
            latch_block: BlockId(2),
            exit_block: BlockId(4),
            iter_vreg: VReg(1),
            count_vreg: VReg(0),
            iter_slot: 1,
            count_slot: 0,
            body_blocks,
        };
        let mut func = make_func(
            "neg_loop_post_inc_and_break",
            2,
            5,
            vec![VReg(0), VReg(4)],
            VReg(1),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![MirInst::Const {
                        dst: VReg(1),
                        imm: 0,
                    }],
                    terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: VReg(2),
                        lhs: VReg(1),
                        rhs: VReg(0),
                    }],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(2),
                        then_edge: BlockArgEdge::plain(BlockId(2)),
                        else_edge: BlockArgEdge::plain(BlockId(4)),
                    },
                    loop_depth: 1,
                },
                MirBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![
                        MirInst::BoundsCheck {
                            value: VReg(1),
                            limit: VReg(0),
                            inclusive: false,
                            site_id: 1,
                        },
                        MirInst::Const {
                            dst: VReg(3),
                            imm: 1,
                        },
                        MirInst::BinOp {
                            op: MirBinOp::Add,
                            dst: VReg(1),
                            lhs: VReg(1),
                            rhs: VReg(3),
                        },
                        MirInst::BoundsCheck {
                            value: VReg(1),
                            limit: VReg(0),
                            inclusive: false,
                            site_id: 2,
                        },
                    ],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(4),
                        then_edge: BlockArgEdge::plain(BlockId(3)),
                        else_edge: BlockArgEdge::plain(BlockId(1)),
                    },
                    loop_depth: 1,
                },
                MirBlock {
                    id: BlockId(3),
                    params: vec![],
                    insts: vec![MirInst::BoundsCheck {
                        value: VReg(1),
                        limit: VReg(0),
                        inclusive: false,
                        site_id: 3,
                    }],
                    terminator: MirTerminator::Return { value: VReg(1) },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(4),
                    params: vec![],
                    insts: vec![],
                    terminator: MirTerminator::Return { value: VReg(1) },
                    loop_depth: 0,
                },
            ],
            vec![loop_meta],
        );

        let mut env = FactEnvironment::new(&func);
        env.harvest_cfg_and_loop_guards(&func).expect("harvest");
        let rep = apply_fact_elisions(&mut func, &env).expect("elide");
        assert_eq!(
            rep.bounds_checks_elided, 1,
            "ONLY pre-increment BoundsCheck (site 1) may be elided; post-increment (site 2) and break target (site 3) MUST remain live"
        );
        assert_eq!(func.bounds_check_count(), 2);
        assert!(matches!(func.blocks[2].insts[0], MirInst::Nop));
        assert!(matches!(
            func.blocks[2].insts[3],
            MirInst::BoundsCheck { site_id: 2, .. }
        ));
        assert!(matches!(
            func.blocks[3].insts[0],
            MirInst::BoundsCheck { site_id: 3, .. }
        ));
    }

    /// Exploit (e): Reject `then_edge.target == else_edge.target`, reject `target == ENTRY`
    /// in `is_sole_predecessor`, and require the LATEST def of `cond` to be the comparison
    /// with NO subsequent def of `lhs`/`rhs`!
    #[test]
    fn neg_p0_3e_dup_target_entry_self_loop_and_stale_cmp_do_not_elide() {
        // 1. Duplicate target (`then == else == bb1`) MUST NOT harvest contradictory facts.
        let mut dup_func = make_func(
            "neg_dup_target",
            2,
            3,
            vec![VReg(0), VReg(1)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: VReg(2),
                        lhs: VReg(0),
                        rhs: VReg(1),
                    }],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(2),
                        then_edge: BlockArgEdge::plain(BlockId(1)),
                        else_edge: BlockArgEdge::plain(BlockId(1)),
                    },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(1),
                        inclusive: false,
                        site_id: 1,
                    }],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );
        let mut dup_env = FactEnvironment::new(&dup_func);
        assert!(!dup_env.dom_map.is_sole_predecessor(BlockId(0), BlockId(1)));
        dup_env.harvest_cfg_and_loop_guards(&dup_func).expect("harvest");
        let rep_dup = apply_fact_elisions(&mut dup_func, &dup_env).expect("elide");
        assert_eq!(rep_dup.bounds_checks_elided, 0);
        assert_eq!(dup_func.bounds_check_count(), 1);

        // 2. Entry self-loop (`bb0 -> bb0 else bb1`): `is_sole_predecessor(bb0, bb0)` MUST be false!
        let entry_loop_func = make_func(
            "neg_entry_self_loop",
            2,
            3,
            vec![VReg(0), VReg(1)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: VReg(2),
                        lhs: VReg(0),
                        rhs: VReg(1),
                    }],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(2),
                        then_edge: BlockArgEdge::plain(BlockId(0)),
                        else_edge: BlockArgEdge::plain(BlockId(1)),
                    },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );
        let mut entry_loop_env = FactEnvironment::new(&entry_loop_func);
        assert!(!entry_loop_env
            .dom_map
            .is_sole_predecessor(BlockId(0), BlockId::ENTRY));
        entry_loop_env
            .harvest_cfg_and_loop_guards(&entry_loop_func)
            .expect("harvest");
        assert!(
            entry_loop_env
                .facts
                .iter()
                .all(|f| f.guard_block != BlockId::ENTRY),
            "bb0 self-loop MUST NOT pin BranchGuard facts on BlockId::ENTRY"
        );

        // 3. Stale `cmp`: `v2 = (v0 < v1)` followed by `v2 = const 1` (overwriting cond)
        //    AND `v2 = (v0 < v1)` followed by `v0 = const 999` (overwriting lhs).
        let mut stale_cond_func = make_func(
            "neg_stale_cond",
            2,
            3,
            vec![VReg(0), VReg(1)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![
                        MirInst::BinOp {
                            op: MirBinOp::Ult,
                            dst: VReg(2),
                            lhs: VReg(0),
                            rhs: VReg(1),
                        },
                        MirInst::Const {
                            dst: VReg(2),
                            imm: 1,
                        },
                    ],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(2),
                        then_edge: BlockArgEdge::plain(BlockId(1)),
                        else_edge: BlockArgEdge::plain(BlockId(2)),
                    },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(1),
                        inclusive: false,
                        site_id: 1,
                    }],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![],
                    terminator: MirTerminator::Return { value: VReg(1) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );
        let mut stale_env = FactEnvironment::new(&stale_cond_func);
        stale_env
            .harvest_cfg_and_loop_guards(&stale_cond_func)
            .expect("harvest");
        let rep_stale = apply_fact_elisions(&mut stale_cond_func, &stale_env).expect("elide");
        assert_eq!(rep_stale.bounds_checks_elided, 0);
        assert_eq!(rep_stale.dead_branches_elided, 0);
        assert_eq!(stale_cond_func.bounds_check_count(), 1);
        assert_eq!(stale_cond_func.cond_branch_count(), 1);

        let mut stale_lhs_func = make_func(
            "neg_stale_lhs",
            2,
            3,
            vec![VReg(0), VReg(1)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![
                        MirInst::BinOp {
                            op: MirBinOp::Ult,
                            dst: VReg(2),
                            lhs: VReg(0),
                            rhs: VReg(1),
                        },
                        MirInst::Const {
                            dst: VReg(0),
                            imm: 999,
                        },
                    ],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(2),
                        then_edge: BlockArgEdge::plain(BlockId(1)),
                        else_edge: BlockArgEdge::plain(BlockId(2)),
                    },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(1),
                        inclusive: false,
                        site_id: 1,
                    }],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![],
                    terminator: MirTerminator::Return { value: VReg(1) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );
        let mut stale_lhs_env = FactEnvironment::new(&stale_lhs_func);
        stale_lhs_env
            .harvest_cfg_and_loop_guards(&stale_lhs_func)
            .expect("harvest");
        let rep_lhs = apply_fact_elisions(&mut stale_lhs_func, &stale_lhs_env).expect("elide");
        assert_eq!(rep_lhs.bounds_checks_elided, 0);
        assert_eq!(stale_lhs_func.bounds_check_count(), 1);
    }

    /// P0-1 Counterexample: Self-overwriting comparison (`v0 = Ult(v0, v1); cond_br v0 -> bb1`)
    /// destroys the pre-comparison value of `v0` at `cmp_idx` itself (e.g. `v0=0, v1=1` sets
    /// `v0=1`, violating `v0 < v1` in `bb1`). MUST NOT harvest branch/loop facts or elide!
    #[test]
    fn neg_p0_self_overwriting_cmp_does_not_elide_bounds_check() {
        let mut func = make_func(
            "neg_self_overwrite_cmp",
            2,
            2,
            vec![VReg(0), VReg(1)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: VReg(0),
                        lhs: VReg(0),
                        rhs: VReg(1),
                    }],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(0),
                        then_edge: BlockArgEdge::plain(BlockId(1)),
                        else_edge: BlockArgEdge::plain(BlockId(2)),
                    },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(1),
                        inclusive: false,
                        site_id: 101,
                    }],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![],
                    terminator: MirTerminator::Return { value: VReg(1) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );

        let mut env = FactEnvironment::new(&func);
        env.harvest_cfg_and_loop_guards(&func).expect("harvest");
        assert!(
            env.facts.is_empty(),
            "self-overwriting comparison MUST NOT pin any branch facts, got {:?}",
            env.facts
        );
        let rep = apply_fact_elisions(&mut func, &env).expect("elide");
        assert_eq!(rep.bounds_checks_elided, 0);
        assert_eq!(func.bounds_check_count(), 1);
    }

    /// P0-2 Counterexample: Signed refinement `i64 where v < 64` (satisfied by `v = -1i64`,
    /// bit-pattern `u64::MAX`) MUST NOT pin unsigned `[0, 63]` or elide unsigned `BoundsCheck`!
    /// Only when a non-negative lower bound (`v >= 0 && v < 64`) is ALSO proved may unsigned
    /// `[0, 63]` be pinned.
    #[test]
    fn neg_p0_signed_refinement_without_nonneg_does_not_elide_unsigned_bounds_check() {
        let signed_unbounded_lo = canonicalize_refinement_type(
            RefinePrimType::I64,
            "v < 64",
            Some("v"),
            &BTreeSet::new(),
        )
        .expect("canonicalize i64 where v < 64");

        let make_bchk_func = || {
            make_func(
                "signed_bchk",
                1,
                2,
                vec![VReg(0)],
                VReg(0),
                vec![MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![
                        MirInst::Const {
                            dst: VReg(1),
                            imm: 64,
                        },
                        MirInst::BoundsCheck {
                            value: VReg(0),
                            limit: VReg(1),
                            inclusive: false,
                            site_id: 202,
                        },
                    ],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                }],
                vec![],
            )
        };

        let mut func_neg = make_bchk_func();
        let mut env_neg = FactEnvironment::new(&func_neg);
        env_neg
            .ingest_canonical_refined_type(&func_neg, VReg(0), &signed_unbounded_lo, &BTreeMap::new())
            .expect("ingest signed v < 64");
        assert!(
            env_neg
                .facts
                .iter()
                .all(|f| !matches!(f.kind, PinnedFactKind::Range { .. })),
            "signed `i64 where v < 64` MUST NOT pin any unsigned Range fact: {:?}",
            env_neg.facts
        );
        let rep_neg = apply_fact_elisions(&mut func_neg, &env_neg).expect("elide");
        assert_eq!(
            rep_neg.bounds_checks_elided, 0,
            "signed `i64 where v < 64` (v = -1i64) MUST NOT elide unsigned BoundsCheck"
        );
        assert_eq!(func_neg.bounds_check_count(), 1);

        // Positive control: `i64 where v >= 0 && v < 64` DOES establish non-negativity!
        let signed_nonneg = canonicalize_refinement_type(
            RefinePrimType::I64,
            "v >= 0 && v < 64",
            Some("v"),
            &BTreeSet::new(),
        )
        .expect("canonicalize i64 where v >= 0 && v < 64");
        let mut func_pos = make_bchk_func();
        let mut env_pos = FactEnvironment::new(&func_pos);
        env_pos
            .ingest_canonical_refined_type(&func_pos, VReg(0), &signed_nonneg, &BTreeMap::new())
            .expect("ingest signed v >= 0 && v < 64");
        let rep_pos = apply_fact_elisions(&mut func_pos, &env_pos).expect("elide");
        assert_eq!(
            rep_pos.bounds_checks_elided, 1,
            "signed `i64 where v >= 0 && v < 64` SHOULD elide unsigned BoundsCheck(v < 64)"
        );
    }

    /// P0-3 Counterexample: Non-dominating single-def constant (`bb0: cond_br flag -> bb1 else bb2;
    /// bb1: v_lim = Const 100; jmp bb2; bb2: BoundsCheck(v0 < v_lim)`) MUST NOT treat `v_lim` as
    /// globally constant `100` or elide `BoundsCheck`!
    #[test]
    fn neg_p0_non_dominating_single_def_const_does_not_elide_bounds_check() {
        // v0 = value (pinned in [0, 50]), v1 = flag, v2 = v_lim (only defined in bb1!)
        let mut func = make_func(
            "neg_nondom_const",
            2,
            3,
            vec![VReg(0), VReg(1)],
            VReg(0),
            vec![
                MirBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![],
                    terminator: MirTerminator::CondBranch {
                        cond: VReg(1),
                        then_edge: BlockArgEdge::plain(BlockId(1)),
                        else_edge: BlockArgEdge::plain(BlockId(2)),
                    },
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![MirInst::Const {
                        dst: VReg(2),
                        imm: 100,
                    }],
                    terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(2))),
                    loop_depth: 0,
                },
                MirBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(2),
                        inclusive: false,
                        site_id: 303,
                    }],
                    terminator: MirTerminator::Return { value: VReg(0) },
                    loop_depth: 0,
                },
            ],
            vec![],
        );

        let mut env = FactEnvironment::new(&func);
        assert!(
            !env.const_vregs.contains_key(&VReg(2)),
            "non-dominating single-def const v2 in bb1 MUST NOT be in global const_vregs"
        );
        assert_eq!(env.dominating_const_at(VReg(2), BlockId(2), 0), None);
        env.add_fact(
            &func,
            PinnedFact {
                vreg: VReg(0),
                kind: PinnedFactKind::Range { lo: 0, hi: 50 },
                origin: GuardOrigin::EntryPrecondition { pre_index: 0 },
                guard_block: BlockId::ENTRY,
                valid_from_inst: 0,
            },
        )
        .expect("add range fact on v0");
        let rep = apply_fact_elisions(&mut func, &env).expect("elide");
        assert_eq!(
            rep.bounds_checks_elided, 0,
            "non-dominating v_lim=100 from bb1 MUST NOT elide BoundsCheck(v0 < v_lim) in bb2"
        );
        assert_eq!(func.bounds_check_count(), 1);
    }
}
