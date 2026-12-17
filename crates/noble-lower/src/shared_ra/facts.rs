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

use super::mir::{BlockArgEdge, BlockId, MirBinOp, MirFunc, MirInst, MirTerminator, VReg};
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
}

impl GuardDominanceMap {
    /// Compute the exact dominator tree for `func`.
    pub fn compute(func: &MirFunc) -> Self {
        let rpo = func.reachable_rpo();
        let mut rpo_idx: BTreeMap<BlockId, usize> = BTreeMap::new();
        for (i, &b) in rpo.iter().enumerate() {
            rpo_idx.insert(b, i);
        }
        let (_, all_preds) = func.cfg_edges();
        let mut preds: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
        for &b in &rpo {
            let mut p: Vec<BlockId> = all_preds[b.index()]
                .iter()
                .copied()
                .filter(|pred| rpo_idx.contains_key(pred))
                .collect();
            p.sort();
            p.dedup();
            preds.insert(b, p);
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

        Self { rpo, idom, preds }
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

    /// True if `pred` is the SOLE reachable predecessor of `target` (so an edge fact from
    /// `pred -> target` holds unconditionally on entry to `target` and everywhere `target` dominates).
    pub fn is_sole_predecessor(&self, pred: BlockId, target: BlockId) -> bool {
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
    /// Single-def constant vregs (read-only constants known globally).
    pub const_vregs: BTreeMap<VReg, u64>,
    /// Redefined vregs (vregs assigned more than once; facts on a redefined vreg cannot
    /// cross blocks that overwrite it!).
    pub written_in_blocks: BTreeMap<VReg, BTreeSet<BlockId>>,
}

impl FactEnvironment {
    /// Construct an empty environment with exact dominator tree and write-site tracking.
    pub fn new(func: &MirFunc) -> Self {
        let dom_map = GuardDominanceMap::compute(func);
        let mut def_counts: BTreeMap<VReg, usize> = BTreeMap::new();
        let mut const_vals: BTreeMap<VReg, u64> = BTreeMap::new();
        let mut written_in_blocks: BTreeMap<VReg, BTreeSet<BlockId>> = BTreeMap::new();

        for &v in &func.entry_vregs {
            *def_counts.entry(v).or_insert(0) += 1;
        }
        for blk in &func.blocks {
            for &p in &blk.params {
                *def_counts.entry(p).or_insert(0) += 1;
                written_in_blocks.entry(p).or_default().insert(blk.id);
            }
            for inst in &blk.insts {
                if let Some(d) = inst.def() {
                    *def_counts.entry(d).or_insert(0) += 1;
                    written_in_blocks.entry(d).or_default().insert(blk.id);
                    if let MirInst::Const { imm, .. } = inst {
                        const_vals.insert(d, *imm);
                    }
                }
            }
        }
        let mut const_vregs = BTreeMap::new();
        for (v, val) in const_vals {
            if def_counts.get(&v).copied().unwrap_or(0) == 1 {
                const_vregs.insert(v, val);
            }
        }

        Self {
            dom_map,
            facts: Vec::new(),
            const_vregs,
            written_in_blocks,
        }
    }

    /// Add a fact after validating that its `guard_block` is reachable and its origin is consistent.
    pub fn add_fact(&mut self, func: &MirFunc, fact: PinnedFact) -> Result<(), SharedRaError> {
        if fact.vreg.0 >= func.num_vregs {
            return Err(SharedRaError::ForgedFact {
                detail: format!("fact vreg {} out of bounds", fact.vreg),
            });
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
                            "branch target {} has multiple predecessors; guard at {branch_block} does not exclusively dominate it",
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
            }
        }
        self.facts.push(fact);
        Ok(())
    }

    /// Fail-closed guard-dominance check: verifies that `fact` is strictly valid at
    /// `(use_block, use_inst)` and has NOT floated above or outside its justifying guard!
    pub fn verify_fact_dominance(
        &self,
        fact: &PinnedFact,
        use_block: BlockId,
        use_inst: u32,
    ) -> Result<(), SharedRaError> {
        if fact.guard_block == use_block {
            if use_inst < fact.valid_from_inst {
                return Err(SharedRaError::UnguardedFact {
                    detail: format!(
                        "fact on {} pinned at {}:inst {} cannot float upward to {}:inst {}",
                        fact.vreg, fact.guard_block, fact.valid_from_inst, use_block, use_inst
                    ),
                });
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
        // If `fact.vreg` is overwritten inside any block strictly dominated by `guard_block`
        // (other than the guard itself), conservatively reject stale cross-mutation facts
        // unless `fact` is a loop-header guard on the loop iterator inside the body before latch.
        if let Some(writes) = self.written_in_blocks.get(&fact.vreg) {
            let is_loop_iter_guard = matches!(fact.origin, GuardOrigin::LoopHeaderGuard { .. });
            if !is_loop_iter_guard {
                for &wb in writes {
                    if wb != BlockId::ENTRY && self.dom_map.dominates(fact.guard_block, wb) {
                        return Err(SharedRaError::UnguardedFact {
                            detail: format!(
                                "vreg {} is reassigned in block {wb}, invalidating fact pinned at {}",
                                fact.vreg, fact.guard_block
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

        // 1. Base primitive type range bound (`u8 -> [0, 255]`, `u16 -> [0, 65535]`, etc.).
        let base_hi: Option<u64> = match ty.base_prim() {
            RefinePrimType::Bool => Some(1),
            RefinePrimType::U8 => Some(u64::from(u8::MAX)),
            RefinePrimType::U16 => Some(u64::from(u16::MAX)),
            RefinePrimType::U32 => Some(u64::from(u32::MAX)),
            RefinePrimType::U64 => Some(u64::MAX),
            RefinePrimType::I8
            | RefinePrimType::I16
            | RefinePrimType::I32
            | RefinePrimType::I64 => None,
        };
        if let Some(hi) = base_hi {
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
        let extracted = extract_facts_from_canon_pred(ty.canon_pred(), named_vregs);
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

        // 1. Structured loop bounds: inside `lp.body_entry_block`, `iter_vreg < count_vreg`.
        for lp in &func.loops {
            if self
                .dom_map
                .is_sole_predecessor(lp.header_block, lp.body_entry_block)
            {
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
            // Find the latest definition of `cond` within `blk`.
            let cmp_def = blk.insts.iter().rev().find_map(|inst| match *inst {
                MirInst::BinOp { op, dst, lhs, rhs } if dst == *cond && op.is_comparison() => {
                    Some((op, lhs, rhs))
                }
                _ => None,
            });
            let Some((op, lhs, rhs)) = cmp_def else {
                continue;
            };

            // Pin facts on `then_edge.target` ONLY if `bid` is its sole predecessor.
            if self.dom_map.is_sole_predecessor(bid, then_edge.target) {
                for (v, kind) in derive_branch_facts(op, lhs, rhs, true, &self.const_vregs) {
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

            // Pin negated facts on `else_edge.target` ONLY if `bid` is its sole predecessor.
            if self.dom_map.is_sole_predecessor(bid, else_edge.target) {
                for (v, kind) in derive_branch_facts(op, lhs, rhs, false, &self.const_vregs) {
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
    consts: &BTreeMap<VReg, u64>,
) -> Vec<(VReg, PinnedFactKind)> {
    let mut out = Vec::new();
    let rhs_const = consts.get(&rhs).copied();
    let lhs_const = consts.get(&lhs).copied();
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

/// Extract sound [`PinnedFactKind`]s from a canonical `.nssa` refinement predicate (`#0`).
pub fn extract_facts_from_canon_pred(
    pred: &CanonRefinePred,
    named_vregs: &BTreeMap<String, VReg>,
) -> Vec<PinnedFactKind> {
    let mut out = Vec::new();
    collect_canon_pred_facts(pred, named_vregs, &mut out);
    out
}

fn collect_canon_pred_facts(
    pred: &CanonRefinePred,
    named_vregs: &BTreeMap<String, VReg>,
    out: &mut Vec<PinnedFactKind>,
) {
    match pred {
        CanonRefinePred::And(conjuncts) => {
            for c in conjuncts {
                collect_canon_pred_facts(c, named_vregs, out);
            }
        }
        CanonRefinePred::Cmp { op, lhs, rhs } => match (op, lhs, rhs) {
            // `#0 < C`
            (CanonCmpOp::Lt, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(c)) => {
                if *c > 0 {
                    out.push(PinnedFactKind::Range { lo: 0, hi: c - 1 });
                }
            }
            // `#0 <= C`
            (CanonCmpOp::Le, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(c)) => {
                out.push(PinnedFactKind::Range { lo: 0, hi: *c });
            }
            // `C < #0` (from canonicalized `#0 > C`)
            (CanonCmpOp::Lt, CanonRefineExpr::Imm(c), CanonRefineExpr::DeBruijn(0)) => {
                if let Some(lo) = c.checked_add(1) {
                    out.push(PinnedFactKind::Range { lo, hi: u64::MAX });
                    if lo >= 1 {
                        out.push(PinnedFactKind::NonZero);
                    }
                }
            }
            // `C <= #0` (from canonicalized `#0 >= C`)
            (CanonCmpOp::Le, CanonRefineExpr::Imm(c), CanonRefineExpr::DeBruijn(0)) => {
                out.push(PinnedFactKind::Range {
                    lo: *c,
                    hi: u64::MAX,
                });
                if *c >= 1 {
                    out.push(PinnedFactKind::NonZero);
                }
            }
            // `#0 != 0` or `0 != #0`
            (CanonCmpOp::Ne, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(0))
            | (CanonCmpOp::Ne, CanonRefineExpr::Imm(0), CanonRefineExpr::DeBruijn(0)) => {
                out.push(PinnedFactKind::NonZero);
                out.push(PinnedFactKind::Range {
                    lo: 1,
                    hi: u64::MAX,
                });
            }
            // `#0 == C` or `C == #0`
            (CanonCmpOp::Eq, CanonRefineExpr::DeBruijn(0), CanonRefineExpr::Imm(c))
            | (CanonCmpOp::Eq, CanonRefineExpr::Imm(c), CanonRefineExpr::DeBruijn(0)) => {
                out.push(PinnedFactKind::Range { lo: *c, hi: *c });
                if *c != 0 {
                    out.push(PinnedFactKind::NonZero);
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
fn tight_range_for(
    env: &FactEnvironment,
    vreg: VReg,
    blk: BlockId,
    inst: u32,
) -> (u64, u64, Option<&PinnedFact>) {
    if let Some(&c) = env.const_vregs.get(&vreg) {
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
            // Check if `cond` is a comparison defined in this block.
            let cmp_def = func.blocks[blk_idx]
                .insts
                .iter()
                .rev()
                .find_map(|inst| match *inst {
                    MirInst::BinOp { op, dst, lhs, rhs } if dst == cond && op.is_comparison() => {
                        Some((op, lhs, rhs))
                    }
                    _ => None,
                });

            let decision: Option<(bool, VReg, &PinnedFact)> = if let Some((op, lhs, rhs)) = cmp_def
            {
                decide_comparison(env, op, lhs, rhs, bid, term_inst_idx)
                    .map(|(val, fact)| (val, lhs, fact))
            } else {
                // Or `cond` itself is known non-zero or zero via dominating facts.
                let (lo, hi, wit) = tight_range_for(env, cond, bid, term_inst_idx);
                if lo >= 1 {
                    wit.map(|f| (true, cond, f))
                } else if hi == 0 {
                    wit.map(|f| (false, cond, f))
                } else {
                    None
                }
            };

            if let Some((always_true, subject_vreg, fact)) = decision {
                env.verify_fact_dominance(fact, bid, term_inst_idx)?;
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
