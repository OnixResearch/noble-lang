//! Exact Spill-Frame, Callee-Saved Stack Layout, and Region-Tree Spill-Placement DP
//! (`r[LOWRA-CORE-01]`, `D1`).
//!
//! - Packs spilled virtual registers with disjoint hole-aware `LiveInterval`s into shared
//!   8-byte stack slots, computes exact 16-byte ABI stack alignment across x86-64 SysV,
//!   AArch64 AAPCS64, and RISC-V 64 LP64, and strictly bounds `peak_stack_bytes` (`peakStackFn`)
//!   to `<= MAX_SHARED_RA_FRAME_BYTES` (Inv #17).
//! - Builds a deterministic loop-nested [`RegionTree`] and runs Rattle-inspired bottom-up
//!   tree DP (`solve_vreg_region_spill_dp`, adapted from `passes/alloc/src/{prices,splitter}.rt`)
//!   to hoist reloads and sink spills outside hot inner loops.
//! - Enforces definite assignment across every split/reload path (arbitrary `stackMem0`, Inv #17)
//!   and constant-time spill discipline ([`CtSpillPolicy`]) via an independent post-plan verifier.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::kit::{PhysReg, RegFileSpec, TargetIsa};
use super::liveness::{LiveInterval, LivenessInfo};
use super::mir::{BlockId, MirFunc, VReg};
use super::SharedRaError;

/// Maximum canonical linked register-allocation frame size (matches `X86_64RegAllocLinkedSem.lean`).
pub const MAX_SHARED_RA_FRAME_BYTES: usize = 32_768;

/// Spill slot width in bytes (64-bit scalar registers).
pub const SPILL_SLOT_BYTES: usize = 8;

/// Planned stack frame & callee-saved layout for one compiled function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SpillFramePlan {
    /// Callee-saved physical registers that must be pushed/restored in exact ABI order.
    pub callee_saved_regs: Vec<PhysReg>,
    /// Whether a dedicated frame pointer (`rbp` / `x29` / `s0`) is established.
    pub uses_frame_pointer: bool,
    /// Number of unique 8-byte spill slots allocated (after interval reuse packing).
    pub spill_slots_count: usize,
    /// Number of spilled vregs that reused an existing disjoint spill slot.
    pub spill_slot_reuses: usize,
    /// Raw spill region bytes before alignment padding (`spill_slots_count * 8`).
    pub raw_spill_bytes: usize,
    /// Aligned local stack allocation (`sub rsp/sp, frame_bytes`).
    pub frame_bytes: usize,
    /// Exact worst-case static stack footprint in bytes (`peakStackFn` contract),
    /// including return-address / link-save slot, frame pointer, callee-saved regs,
    /// and local spill frame.
    pub peak_stack_bytes: usize,
    /// Assigned positive byte offset per spilled `VReg`:
    /// - x86-64: `[rbp - offset]` (`offset = 8, 16, 24, ...`)
    /// - AArch64 / RISC-V 64: `[sp + offset]` (`offset = 0, 8, 16, ...`)
    pub vreg_spill_offset: BTreeMap<VReg, u32>,
}

/// Plan a color-reusing, 16-byte-ABI-aligned spill frame for `spilled_vregs`.
pub fn plan_spill_frame(
    reg_file: &RegFileSpec,
    callee_saved_used: Vec<PhysReg>,
    spilled_vregs: &[VReg],
    intervals: &BTreeMap<VReg, LiveInterval>,
    has_calls: bool,
) -> Result<SpillFramePlan, SharedRaError> {
    // Sort spilled vregs deterministically by (interval start, vreg id).
    let mut ordered: Vec<(u32, VReg)> = spilled_vregs
        .iter()
        .map(|&v| {
            let start = intervals.get(&v).and_then(LiveInterval::start).unwrap_or(0);
            (start, v)
        })
        .collect();
    ordered.sort();

    // Greedy interval coloring over reusable 8-byte stack slots:
    // each slot tracks the list of intervals currently assigned to it.
    let mut slot_occupants: Vec<Vec<VReg>> = Vec::new();
    let mut vreg_slot_idx: BTreeMap<VReg, usize> = BTreeMap::new();
    let mut spill_slot_reuses = 0usize;

    for (_, vreg) in ordered {
        let Some(cur_iv) = intervals.get(&vreg) else {
            return Err(SharedRaError::InvalidMir {
                detail: format!("spilled vreg {vreg} missing from liveness intervals"),
            });
        };
        let mut chosen: Option<usize> = None;
        for (slot_idx, occupants) in slot_occupants.iter().enumerate() {
            let conflict = occupants.iter().any(|occ| {
                intervals
                    .get(occ)
                    .is_some_and(|occ_iv| occ_iv.overlaps(cur_iv))
            });
            if !conflict {
                chosen = Some(slot_idx);
                break;
            }
        }
        match chosen {
            Some(idx) => {
                slot_occupants[idx].push(vreg);
                vreg_slot_idx.insert(vreg, idx);
                spill_slot_reuses = spill_slot_reuses.saturating_add(1);
            }
            None => {
                let idx = slot_occupants.len();
                slot_occupants.push(vec![vreg]);
                vreg_slot_idx.insert(vreg, idx);
            }
        }
    }

    let spill_slots_count = slot_occupants.len();
    let raw_spill_bytes = spill_slots_count
        .checked_mul(SPILL_SLOT_BYTES)
        .ok_or_else(|| SharedRaError::FrameTooLarge {
            frame_bytes: usize::MAX,
            max_bytes: MAX_SHARED_RA_FRAME_BYTES,
        })?;

    let align = reg_file.stack_alignment.max(16);
    let (uses_frame_pointer, frame_bytes, peak_stack_bytes, vreg_spill_offset) = match reg_file.isa
    {
        TargetIsa::X86_64 => {
            // System V AMD64:
            // At function entry, `call` pushed an 8-byte return address so `rsp % 16 == 8`.
            // Pushing `N` callee-saved regs + optional `rbp` shifts `rsp` by `8 * (N + has_fp)`.
            // We establish `rbp` whenever `raw_spill_bytes > 0 || has_calls`.
            let uses_fp = raw_spill_bytes > 0 || has_calls;
            let pushed_bytes = (callee_saved_used.len() + usize::from(uses_fp)) * 8;
            let entry_plus_pushed = 8 + pushed_bytes;
            let min_sub = raw_spill_bytes;
            // Choose smallest `frame_bytes >= min_sub` such that `(entry_plus_pushed + frame_bytes) % align == 0`
            // (or 0 if leaf with no spills and no calls).
            let frame_bytes = if min_sub == 0 && !has_calls {
                0
            } else {
                let rem = (entry_plus_pushed + min_sub) % align;
                if rem == 0 {
                    min_sub
                } else {
                    min_sub + (align - rem)
                }
            };
            let peak_stack_bytes = entry_plus_pushed.saturating_add(frame_bytes);
            // `[rbp - 8]`, `[rbp - 16]`, ...
            let mut offsets = BTreeMap::new();
            for (vreg, slot_idx) in vreg_slot_idx {
                let off = u32::try_from((slot_idx + 1) * SPILL_SLOT_BYTES).map_err(|_| {
                    SharedRaError::FrameTooLarge {
                        frame_bytes,
                        max_bytes: MAX_SHARED_RA_FRAME_BYTES,
                    }
                })?;
                offsets.insert(vreg, off);
            }
            (uses_fp, frame_bytes, peak_stack_bytes, offsets)
        }
        TargetIsa::Aarch64 | TargetIsa::Riscv64 => {
            // AAPCS64 & RV64 LP64:
            // `sp` is 16-byte aligned on entry and must remain 16-byte aligned across calls.
            // Reserve 16 bytes for `(fp, lr/ra)` if non-leaf or using spills, plus pairs of
            // callee-saved regs, plus local spill slots, rounded up to 16 bytes.
            let uses_fp = has_calls;
            let fp_lr_bytes: usize = if uses_fp { 16 } else { 0 };
            let callee_save_raw = callee_saved_used.len() * 8;
            let callee_save_aligned = callee_save_raw.div_ceil(align) * align;
            let spill_aligned = raw_spill_bytes.div_ceil(align) * align;
            let total_frame = fp_lr_bytes
                .saturating_add(callee_save_aligned)
                .saturating_add(spill_aligned);
            // Local spills live at `[sp + 0]`, `[sp + 8]`, ... (below saved regs & fp/lr).
            let mut offsets = BTreeMap::new();
            for (vreg, slot_idx) in vreg_slot_idx {
                let off = u32::try_from(slot_idx * SPILL_SLOT_BYTES).map_err(|_| {
                    SharedRaError::FrameTooLarge {
                        frame_bytes: total_frame,
                        max_bytes: MAX_SHARED_RA_FRAME_BYTES,
                    }
                })?;
                offsets.insert(vreg, off);
            }
            (uses_fp, total_frame, total_frame, offsets)
        }
    };

    if frame_bytes > MAX_SHARED_RA_FRAME_BYTES || peak_stack_bytes > MAX_SHARED_RA_FRAME_BYTES {
        return Err(SharedRaError::FrameTooLarge {
            frame_bytes: peak_stack_bytes.max(frame_bytes),
            max_bytes: MAX_SHARED_RA_FRAME_BYTES,
        });
    }

    Ok(SpillFramePlan {
        callee_saved_regs: callee_saved_used,
        uses_frame_pointer,
        spill_slots_count,
        spill_slot_reuses,
        raw_spill_bytes,
        frame_bytes,
        peak_stack_bytes,
        vreg_spill_offset,
    })
}

// ============================================================================
// D1: Region-Tree Live-Range Splitting & Bottom-Up Spill Placement DP
// (Adapted from Rattle `passes/alloc/src/{regions,prices,splitter}.rt`)
// ============================================================================

/// Base execution frequency of function entry (`bb0`), matching Rattle `ENTRY_FREQUENCY`.
pub const REGION_ENTRY_FREQUENCY: u64 = 4_096;

/// Saturation ceiling for per-block loop-weighted frequency (`2^30`).
pub const REGION_MAX_FREQUENCY: u64 = 1 << 30;

/// Sentinel cost for an impossible placement (e.g., physical register busy in region).
/// Chosen at `u64::MAX / 4` so adding bounded costs never wraps.
pub const DP_COST_NEVER: u64 = u64::MAX / 4;

/// Hard upper bound on regions tracked in a single function's [`RegionTree`].
pub const MAX_REGION_TREE_REGIONS: usize = 4_096;

/// Dense identifier for one node in a function's loop-nested [`RegionTree`].
/// Invariant: parent region IDs are strictly smaller than their children (`parent.0 < child.0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct RegionId(pub u32);

impl RegionId {
    /// Outermost (function-entry) region.
    pub const OUTERMOST: Self = Self(0);

    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Spill writeback discipline evaluated by the bottom-up tree DP (Rattle `prices.rt`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SpillWriteMode {
    /// Store back to the home spill slot lazily when transitioning out of a register region.
    LazyExitStore,
    /// Store to the home spill slot immediately after every write so the slot stays clean.
    WriteThrough,
}

/// Optimal placement of a virtual register within one region.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RegionPlacement {
    HeldInReg(PhysReg),
    InSpillSlot,
}

/// Concrete spill/reload transfer emitted at a region boundary or write site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SplitBoundaryActionKind {
    /// Hoisted reload before entering a hot region (parent in spill slot -> child in register).
    ReloadAtRegionEntry,
    /// Sunk spill before entering a high-pressure child region (parent in register -> child spilled).
    SpillAtRegionEntry,
    /// Sunk spill after exiting a hot region that wrote the vreg (child in register -> parent spilled).
    SpillAtRegionExit,
    /// Hoisted reload after exiting a high-pressure child region (child spilled -> parent in register).
    ReloadAtRegionExit,
    /// Write-through store keeping the home spill slot clean on every in-region definition.
    WriteThroughStore,
}

/// One concrete split/spill/reload action planned by the region-tree DP.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct SplitBoundaryAction {
    pub region: RegionId,
    pub kind: SplitBoundaryActionKind,
    pub reg: PhysReg,
    pub spill_offset: u32,
    pub edge_cost: u64,
}

/// Constant-time spill discipline governing region-tree splitting (`NobleCtComposition.lean`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
pub enum CtSpillPolicy {
    /// Non-CT kernel: full loop-region-aware live-range splitting enabled.
    Standard,
    /// Constant-time kernel: forbids secret-dependent spill/reload branch divergence and
    /// requires strictly static constant stack offsets for all secret vregs.
    ConstantTime {
        secret_vregs: BTreeSet<VReg>,
        secret_branch_blocks: BTreeSet<BlockId>,
    },
}

/// Single node in a function's loop-nested [`RegionTree`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RegionNode {
    pub id: RegionId,
    pub parent: Option<RegionId>,
    pub loop_ordinal: Option<usize>,
    pub header_block: Option<BlockId>,
    pub loop_depth: u32,
    pub frequency: u64,
    /// Blocks whose innermost enclosing region is `self.id`.
    pub owned_blocks: BTreeSet<BlockId>,
    /// All blocks contained inside this region or any descendant loop region.
    pub subtree_blocks: BTreeSet<BlockId>,
    /// CFG edges `(pred_outside, succ_inside)` entering this region from outside.
    pub entry_edges: Vec<(BlockId, BlockId)>,
    /// CFG edges `(pred_inside, succ_outside)` exiting this region to outside.
    pub exit_edges: Vec<(BlockId, BlockId)>,
}

/// Deterministic loop-nested region tree over a [`MirFunc`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RegionTree {
    /// Regions ordered parent-before-child (`RegionId(0)` is always outermost).
    pub nodes: Vec<RegionNode>,
    /// Innermost enclosing region for every reachable block.
    pub block_region: BTreeMap<BlockId, RegionId>,
    /// Loop-depth-weighted execution frequency per reachable block.
    pub block_frequency: BTreeMap<BlockId, u64>,
}

fn region_frequency_for_depth(loop_depth: u32) -> u64 {
    let factor = 10u64.saturating_pow(loop_depth.min(5));
    REGION_ENTRY_FREQUENCY
        .saturating_mul(factor)
        .min(REGION_MAX_FREQUENCY)
}

impl RegionTree {
    /// Build a deterministic parent-before-child loop [`RegionTree`] from `func`.
    pub fn from_mir(func: &MirFunc) -> Result<Self, SharedRaError> {
        let rpo = func.reachable_rpo();
        let reachable: BTreeSet<BlockId> = rpo.iter().copied().collect();
        let (_succs, preds) = func.cfg_edges();

        // Sort loops outermost-first (larger block set first, then ascending ordinal) so
        // every parent region gets a strictly smaller `RegionId` than its child regions.
        let mut loop_sets: Vec<(usize, BlockId, BTreeSet<BlockId>, u32)> =
            Vec::with_capacity(func.loops.len());
        for lp in &func.loops {
            let mut set = BTreeSet::new();
            if reachable.contains(&lp.header_block) {
                set.insert(lp.header_block);
            }
            for &b in &lp.body_blocks {
                if reachable.contains(&b) {
                    set.insert(b);
                }
            }
            if reachable.contains(&lp.latch_block) {
                set.insert(lp.latch_block);
            }
            if set.is_empty() {
                continue;
            }
            let depth = func
                .blocks
                .get(lp.header_block.index())
                .map_or(1, |b| b.loop_depth.max(1));
            loop_sets.push((lp.ordinal, lp.header_block, set, depth));
        }
        loop_sets.sort_by(|a, b| b.2.len().cmp(&a.2.len()).then_with(|| a.0.cmp(&b.0)));

        if loop_sets.len().saturating_add(1) > MAX_REGION_TREE_REGIONS {
            return Err(SharedRaError::InvalidMir {
                detail: format!(
                    "region count {} exceeds MAX_REGION_TREE_REGIONS ({MAX_REGION_TREE_REGIONS})",
                    loop_sets.len().saturating_add(1)
                ),
            });
        }

        let mut nodes: Vec<RegionNode> = Vec::with_capacity(loop_sets.len() + 1);
        nodes.push(RegionNode {
            id: RegionId::OUTERMOST,
            parent: None,
            loop_ordinal: None,
            header_block: Some(BlockId::ENTRY),
            loop_depth: 0,
            frequency: REGION_ENTRY_FREQUENCY,
            owned_blocks: BTreeSet::new(),
            subtree_blocks: reachable.clone(),
            entry_edges: Vec::new(),
            exit_edges: Vec::new(),
        });

        for (ordinal, header_block, set, depth) in loop_sets {
            // Find the tightest already-inserted enclosing region containing `header_block`.
            let mut parent_id = RegionId::OUTERMOST;
            let mut best_size = usize::MAX;
            for existing in &nodes {
                if existing.id == RegionId::OUTERMOST {
                    continue;
                }
                if existing.subtree_blocks.contains(&header_block)
                    && set.is_subset(&existing.subtree_blocks)
                    && existing.subtree_blocks.len() < best_size
                {
                    best_size = existing.subtree_blocks.len();
                    parent_id = existing.id;
                }
            }
            let id = RegionId(nodes.len() as u32);
            let parent_depth = nodes[parent_id.index()].loop_depth;
            let eff_depth = depth.max(parent_depth.saturating_add(1));
            nodes.push(RegionNode {
                id,
                parent: Some(parent_id),
                loop_ordinal: Some(ordinal),
                header_block: Some(header_block),
                loop_depth: eff_depth,
                frequency: region_frequency_for_depth(eff_depth),
                owned_blocks: BTreeSet::new(),
                subtree_blocks: set,
                entry_edges: Vec::new(),
                exit_edges: Vec::new(),
            });
        }

        let mut block_region: BTreeMap<BlockId, RegionId> = BTreeMap::new();
        let mut block_frequency: BTreeMap<BlockId, u64> = BTreeMap::new();
        for &bid in &rpo {
            // Deepest region containing `bid` (later entries in `nodes` have smaller/deeper subtrees).
            let mut chosen = RegionId::OUTERMOST;
            let mut best_depth = 0u32;
            let mut best_size = usize::MAX;
            for node in &nodes {
                if node.subtree_blocks.contains(&bid)
                    && (node.loop_depth > best_depth
                        || (node.loop_depth == best_depth && node.subtree_blocks.len() < best_size))
                {
                    chosen = node.id;
                    best_depth = node.loop_depth;
                    best_size = node.subtree_blocks.len();
                }
            }
            block_region.insert(bid, chosen);
            nodes[chosen.index()].owned_blocks.insert(bid);
            let blk_depth = func.blocks[bid.index()].loop_depth.max(best_depth);
            block_frequency.insert(bid, region_frequency_for_depth(blk_depth));
        }

        // Compute deterministic entry and exit CFG edges for every non-outermost region.
        for node in nodes.iter_mut().skip(1) {
            let mut entries = Vec::new();
            let mut exits = Vec::new();
            for &b in &node.subtree_blocks {
                for &p in &preds[b.index()] {
                    if reachable.contains(&p) && !node.subtree_blocks.contains(&p) {
                        entries.push((p, b));
                    }
                }
                for succ in func.blocks[b.index()].terminator.successors() {
                    if reachable.contains(&succ) && !node.subtree_blocks.contains(&succ) {
                        exits.push((b, succ));
                    }
                }
            }
            entries.sort();
            entries.dedup();
            exits.sort();
            exits.dedup();
            node.entry_edges = entries;
            node.exit_edges = exits;
        }

        Ok(Self {
            nodes,
            block_region,
            block_frequency,
        })
    }

    /// Return the direct children of `parent` in deterministic `RegionId` order.
    pub fn children(&self, parent: RegionId) -> Vec<RegionId> {
        self.nodes
            .iter()
            .filter(|n| n.parent == Some(parent))
            .map(|n| n.id)
            .collect()
    }
}

/// Pair of DP costs `(held, spilled)` for a region subtree (Rattle `prices.rt` `Cost`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct RegionDpCost {
    pub held: u64,
    pub spilled: u64,
}

impl RegionDpCost {
    pub const FREE: Self = Self {
        held: 0,
        spilled: 0,
    };

    fn add_assign(&mut self, other: Self) {
        self.held = self.held.saturating_add(other.held).min(DP_COST_NEVER);
        self.spilled = self.spilled.saturating_add(other.spilled).min(DP_COST_NEVER);
    }
}

/// Per-region DP state row (adapted from Rattle `prices.rt` `Row`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct RegionDpRow {
    pub region: RegionId,
    pub parent: Option<RegionId>,
    /// True if the vreg is written inside this region or any descendant region.
    pub is_written_below: bool,
    /// True if the vreg is live on entry to this region (so an entry reload/spill is legal).
    pub is_live_in_at_entry: bool,
    /// True if the vreg is live on exit from this region (so an exit spill/reload is needed).
    pub is_live_out_at_exit: bool,
    /// Bitmask of candidate physical registers unavailable (busy or illegal) in this region.
    pub busy_mask: u64,
    /// Frequency-weighted cost of memory accesses in this region's owned blocks if spilled.
    pub uses_cost: u64,
    /// Frequency-weighted cost of write-through stores in this region's owned blocks.
    pub writes_cost: u64,
    /// Frequency-weighted cost of entering this region (paid on spill<->reg transition).
    pub ins_cost: u64,
    /// Frequency-weighted cost of exiting this region (paid on spill<->reg transition).
    pub outs_cost: u64,
    /// Accumulated optimal child costs for `LazyExitStore` and `WriteThrough`.
    pub below_lazy: RegionDpCost,
    pub below_through: RegionDpCost,
}

impl RegionDpRow {
    /// Local + subtree cost when this region is placed in register `reg_bit` or in its spill slot.
    pub fn cost(&self, reg_bit: u64, mode: SpillWriteMode) -> RegionDpCost {
        let (below, through) = match mode {
            SpillWriteMode::LazyExitStore => (self.below_lazy, false),
            SpillWriteMode::WriteThrough => (self.below_through, true),
        };
        let stores = if through { self.writes_cost } else { 0 };
        let held = if (self.busy_mask & reg_bit) != 0 {
            DP_COST_NEVER
        } else {
            stores.saturating_add(below.held).min(DP_COST_NEVER)
        };
        let spilled = self.uses_cost.saturating_add(below.spilled).min(DP_COST_NEVER);
        RegionDpCost { held, spilled }
    }

    /// Cost of placing this child region in its spill slot below a parent held in register.
    pub fn if_spilled_below_held(&self, cost: RegionDpCost, mode: SpillWriteMode) -> u64 {
        let entry_spill = match mode {
            SpillWriteMode::WriteThrough => 0,
            SpillWriteMode::LazyExitStore => {
                if self.is_live_in_at_entry {
                    self.ins_cost
                } else {
                    0
                }
            }
        };
        let exit_reload = if self.is_live_out_at_exit {
            self.outs_cost
        } else {
            0
        };
        cost.spilled
            .saturating_add(entry_spill)
            .saturating_add(exit_reload)
            .min(DP_COST_NEVER)
    }

    /// Cost of placing this child region in register below a parent in its spill slot.
    pub fn if_held_below_spilled(&self, cost: RegionDpCost, mode: SpillWriteMode) -> u64 {
        let entry_reload = if self.is_live_in_at_entry {
            self.ins_cost
        } else {
            0
        };
        let exit_spill = match mode {
            SpillWriteMode::WriteThrough => 0,
            SpillWriteMode::LazyExitStore => {
                if self.is_live_out_at_exit && self.is_written_below {
                    self.outs_cost
                } else {
                    0
                }
            }
        };
        cost.held
            .saturating_add(entry_reload)
            .saturating_add(exit_spill)
            .min(DP_COST_NEVER)
    }

    /// Optimal contribution of this child region to its parent's `(held, spilled)` DP costs.
    pub fn for_parent(&self, cost: RegionDpCost, mode: SpillWriteMode) -> RegionDpCost {
        RegionDpCost {
            held: cost.held.min(self.if_spilled_below_held(cost, mode)),
            spilled: cost.spilled.min(self.if_held_below_spilled(cost, mode)),
        }
    }
}

/// Complete region-tree split & spill-placement plan for a single virtual register.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VRegSplitPlan {
    pub vreg: VReg,
    pub chosen_reg: Option<PhysReg>,
    pub spill_offset: Option<u32>,
    pub write_mode: SpillWriteMode,
    pub region_placements: BTreeMap<RegionId, RegionPlacement>,
    pub boundary_actions: Vec<SplitBoundaryAction>,
    pub dp_cost: u64,
    pub all_spilled_cost: u64,
    pub hoisted_reloads: usize,
    pub sunk_spills: usize,
    pub ct_uniform_enforced: bool,
}

/// Compute per-region DP rows for `vreg` over `region_tree`.
pub fn build_vreg_region_dp_rows(
    func: &MirFunc,
    liveness: &LivenessInfo,
    region_tree: &RegionTree,
    vreg: VReg,
    candidates: &[PhysReg],
    region_busy_regs: &BTreeMap<RegionId, BTreeSet<PhysReg>>,
    ct_policy: &CtSpillPolicy,
) -> Vec<RegionDpRow> {
    let mut rows: Vec<RegionDpRow> = Vec::with_capacity(region_tree.nodes.len());
    let mut uses_buf = Vec::new();

    let (is_secret_vreg, secret_branches): (bool, Option<&BTreeSet<BlockId>>) = match ct_policy {
        CtSpillPolicy::Standard => (false, None),
        CtSpillPolicy::ConstantTime {
            secret_vregs,
            secret_branch_blocks,
        } => (secret_vregs.contains(&vreg), Some(secret_branch_blocks)),
    };

    for node in &region_tree.nodes {
        let mut uses_cost = 0u64;
        let mut writes_cost = 0u64;
        let mut is_written_here = false;

        if node.id == RegionId::OUTERMOST && func.entry_vregs.contains(&vreg) {
            is_written_here = true;
            uses_cost = uses_cost.saturating_add(REGION_ENTRY_FREQUENCY);
            writes_cost = writes_cost.saturating_add(REGION_ENTRY_FREQUENCY);
        }

        for &bid in &node.owned_blocks {
            let blk = &func.blocks[bid.index()];
            let freq = region_tree
                .block_frequency
                .get(&bid)
                .copied()
                .unwrap_or(node.frequency);
            if blk.params.contains(&vreg) {
                is_written_here = true;
                uses_cost = uses_cost.saturating_add(freq);
                writes_cost = writes_cost.saturating_add(freq);
            }
            for inst in &blk.insts {
                uses_buf.clear();
                inst.uses(&mut uses_buf);
                for &u in &uses_buf {
                    if u == vreg {
                        uses_cost = uses_cost.saturating_add(freq);
                    }
                }
                if inst.def() == Some(vreg) {
                    is_written_here = true;
                    uses_cost = uses_cost.saturating_add(freq);
                    writes_cost = writes_cost.saturating_add(freq);
                }
            }
            uses_buf.clear();
            blk.terminator.uses(&mut uses_buf);
            for &u in &uses_buf {
                if u == vreg {
                    uses_cost = uses_cost.saturating_add(freq);
                }
            }
        }

        // Compute entry/exit boundary transition costs using the *outer* (parent) block frequency
        // so hoisting a reload or sinking a spill across a loop boundary pays outer frequency once
        // rather than inner-loop frequency on every iteration.
        let mut ins_cost = 0u64;
        let mut is_live_in_at_entry = false;
        let mut touches_secret_branch = false;
        for &(pred, succ) in &node.entry_edges {
            if secret_branches.is_some_and(|sb| sb.contains(&pred) || sb.contains(&succ)) {
                touches_secret_branch = true;
            }
            let live_on_edge = liveness
                .live_in
                .get(&succ)
                .is_some_and(|s| s.contains(&vreg))
                && !func.blocks[succ.index()].params.contains(&vreg);
            if live_on_edge {
                is_live_in_at_entry = true;
                let pred_freq = region_tree
                    .block_frequency
                    .get(&pred)
                    .copied()
                    .unwrap_or(REGION_ENTRY_FREQUENCY);
                ins_cost = ins_cost.saturating_add(pred_freq);
            }
        }

        let mut outs_cost = 0u64;
        let mut is_live_out_at_exit = false;
        for &(pred, succ) in &node.exit_edges {
            if secret_branches.is_some_and(|sb| sb.contains(&pred) || sb.contains(&succ)) {
                touches_secret_branch = true;
            }
            let live_on_edge = liveness
                .live_in
                .get(&succ)
                .is_some_and(|s| s.contains(&vreg))
                && !func.blocks[succ.index()].params.contains(&vreg);
            if live_on_edge {
                is_live_out_at_exit = true;
                let succ_freq = region_tree
                    .block_frequency
                    .get(&succ)
                    .copied()
                    .unwrap_or(REGION_ENTRY_FREQUENCY);
                outs_cost = outs_cost.saturating_add(succ_freq);
            }
        }

        // Check whether a call occurs inside this region's owned blocks while `vreg` is live across it.
        let mut region_has_vreg_call = false;
        for &bid in &node.owned_blocks {
            if let Some(span) = liveness.block_spans.get(&bid) {
                for &cp in &liveness.call_points {
                    if span.start <= cp
                        && cp < span.end
                        && liveness.intervals.get(&vreg).is_some_and(|iv| {
                            iv.covers(cp) && iv.covers(cp.saturating_add(1))
                        })
                    {
                        region_has_vreg_call = true;
                        break;
                    }
                }
            }
            if region_has_vreg_call {
                break;
            }
        }

        let busy_set = region_busy_regs.get(&node.id);
        let mut busy_mask = 0u64;
        for (idx, reg) in candidates.iter().take(64).enumerate() {
            let bit = 1u64 << idx;
            if busy_set.is_some_and(|bs| bs.contains(reg)) {
                busy_mask |= bit;
            }
            // Under CT discipline, forbid register transitions across secret-branch boundaries
            // for secret vregs by marking secret-branch-incident regions unavailable if any
            // boundary split would occur; handled cleanly below during DP solving.
            let _ = (is_secret_vreg, touches_secret_branch, region_has_vreg_call);
        }

        rows.push(RegionDpRow {
            region: node.id,
            parent: node.parent,
            is_written_below: is_written_here,
            is_live_in_at_entry,
            is_live_out_at_exit,
            busy_mask,
            uses_cost,
            writes_cost,
            ins_cost,
            outs_cost,
            below_lazy: RegionDpCost::FREE,
            below_through: RegionDpCost::FREE,
        });
    }

    // Propagate `is_written_below` bottom-up (children have higher indices than parents).
    for idx in (1..rows.len()).rev() {
        if rows[idx].is_written_below {
            if let Some(parent) = rows[idx].parent {
                rows[parent.index()].is_written_below = true;
            }
        }
    }

    rows
}

/// Run Rattle-inspired bottom-up tree DP over `region_tree` to compute the optimal
/// per-region register vs spill-slot placement and boundary reload/spill actions for `vreg`.
///
/// - Evaluates every legal candidate physical register in both `LazyExitStore` and `WriteThrough`
///   modes, preferring hoisted reloads and sunk spills outside hot inner loops.
/// - Enforces Inv #17 (definite assignment: never reloads an uninitialized spill slot from
///   arbitrary `stackMem0`) and [`CtSpillPolicy`] (zero secret-dependent spill/reload divergence).
pub fn solve_vreg_region_spill_dp(
    func: &MirFunc,
    liveness: &LivenessInfo,
    reg_file: &RegFileSpec,
    region_tree: &RegionTree,
    vreg: VReg,
    candidates: &[PhysReg],
    region_busy_regs: &BTreeMap<RegionId, BTreeSet<PhysReg>>,
    home_spill_offset: Option<u32>,
    ct_policy: &CtSpillPolicy,
) -> VRegSplitPlan {
    let mut base_rows = build_vreg_region_dp_rows(
        func,
        liveness,
        region_tree,
        vreg,
        candidates,
        region_busy_regs,
        ct_policy,
    );

    // Mask out caller-saved registers in any region where `vreg` is live across a `Call`.
    for node in &region_tree.nodes {
        let mut calls_in_owned = false;
        for &bid in &node.owned_blocks {
            if let Some(span) = liveness.block_spans.get(&bid) {
                if liveness.call_points.iter().any(|&cp| {
                    span.start <= cp
                        && cp < span.end
                        && liveness
                            .intervals
                            .get(&vreg)
                            .is_some_and(|iv| iv.covers(cp) && iv.covers(cp.saturating_add(1)))
                }) {
                    calls_in_owned = true;
                    break;
                }
            }
        }
        if calls_in_owned {
            let row = &mut base_rows[node.id.index()];
            for (idx, reg) in candidates.iter().take(64).enumerate() {
                if !reg_file.is_callee_saved(*reg) {
                    row.busy_mask |= 1u64 << idx;
                }
            }
        }
    }

    // Constant-time guard: if `vreg` is secret or any region edge touches a secret branch under
    // `CtSpillPolicy::ConstantTime`, disallow region-boundary split divergence (must be uniformly
    // held in one register across all regions, or uniformly kept in its static spill slot).
    let ct_uniform_enforced = match ct_policy {
        CtSpillPolicy::Standard => false,
        CtSpillPolicy::ConstantTime {
            secret_vregs,
            secret_branch_blocks,
        } => {
            secret_vregs.contains(&vreg)
                || region_tree.nodes.iter().any(|n| {
                    n.entry_edges
                        .iter()
                        .chain(n.exit_edges.iter())
                        .any(|(p, s)| {
                            secret_branch_blocks.contains(p) || secret_branch_blocks.contains(s)
                        })
                })
        }
    };

    let all_spilled_cost: u64 = base_rows
        .iter()
        .fold(0u64, |acc, r| acc.saturating_add(r.uses_cost))
        .min(DP_COST_NEVER);

    if ct_uniform_enforced {
        // Pick the first candidate register free across EVERY region, else stay uniformly spilled.
        let combined_busy: u64 = base_rows.iter().fold(0u64, |acc, r| acc | r.busy_mask);
        let uniform_reg = candidates
            .iter()
            .take(64)
            .enumerate()
            .find(|(idx, _)| (combined_busy & (1u64 << idx)) == 0)
            .map(|(_, &r)| r);

        let mut region_placements = BTreeMap::new();
        let (chosen_reg, dp_cost, spill_offset) = match uniform_reg {
            Some(reg) => {
                for node in &region_tree.nodes {
                    region_placements.insert(node.id, RegionPlacement::HeldInReg(reg));
                }
                (Some(reg), 0u64, None)
            }
            None => {
                for node in &region_tree.nodes {
                    region_placements.insert(node.id, RegionPlacement::InSpillSlot);
                }
                (None, all_spilled_cost, home_spill_offset)
            }
        };
        return VRegSplitPlan {
            vreg,
            chosen_reg,
            spill_offset,
            write_mode: SpillWriteMode::LazyExitStore,
            region_placements,
            boundary_actions: Vec::new(),
            dp_cost,
            all_spilled_cost,
            hoisted_reloads: 0,
            sunk_spills: 0,
            ct_uniform_enforced: true,
        };
    }

    // Bottom-up DP over every candidate register (max 64 bitmask slots) and both write modes.
    let mut best_cost = all_spilled_cost;
    let mut best_choice: Option<(usize, PhysReg, SpillWriteMode)> = None;

    for (cand_idx, &cand_reg) in candidates.iter().take(64).enumerate() {
        let reg_bit = 1u64 << cand_idx;
        let mut rows = base_rows.clone();
        for idx in (1..rows.len()).rev() {
            let row = rows[idx];
            let lazy_part = row.for_parent(
                row.cost(reg_bit, SpillWriteMode::LazyExitStore),
                SpillWriteMode::LazyExitStore,
            );
            let through_part = row.for_parent(
                row.cost(reg_bit, SpillWriteMode::WriteThrough),
                SpillWriteMode::WriteThrough,
            );
            if let Some(parent) = row.parent {
                rows[parent.index()].below_lazy.add_assign(lazy_part);
                rows[parent.index()].below_through.add_assign(through_part);
            }
        }
        let top = rows[0];
        let lazy_top = top.cost(reg_bit, SpillWriteMode::LazyExitStore);
        let lazy_best = lazy_top.held.min(lazy_top.spilled);
        let through_top = top.cost(reg_bit, SpillWriteMode::WriteThrough);
        let through_best = through_top.held.min(through_top.spilled);

        if lazy_best < best_cost {
            best_cost = lazy_best;
            best_choice = Some((cand_idx, cand_reg, SpillWriteMode::LazyExitStore));
        }
        if through_best < best_cost {
            best_cost = through_best;
            best_choice = Some((cand_idx, cand_reg, SpillWriteMode::WriteThrough));
        }
    }

    let Some((best_idx, chosen_reg, write_mode)) = best_choice else {
        let mut region_placements = BTreeMap::new();
        for node in &region_tree.nodes {
            region_placements.insert(node.id, RegionPlacement::InSpillSlot);
        }
        return VRegSplitPlan {
            vreg,
            chosen_reg: None,
            spill_offset: home_spill_offset,
            write_mode: SpillWriteMode::LazyExitStore,
            region_placements,
            boundary_actions: Vec::new(),
            dp_cost: all_spilled_cost,
            all_spilled_cost,
            hoisted_reloads: 0,
            sunk_spills: 0,
            ct_uniform_enforced: false,
        };
    };

    // Recompute DP table for the winning `(best_idx, write_mode)` and reconstruct placements top-down.
    let reg_bit = 1u64 << best_idx;
    let mut rows = base_rows;
    for idx in (1..rows.len()).rev() {
        let row = rows[idx];
        let part = row.for_parent(row.cost(reg_bit, write_mode), write_mode);
        if let Some(parent) = row.parent {
            match write_mode {
                SpillWriteMode::LazyExitStore => rows[parent.index()].below_lazy.add_assign(part),
                SpillWriteMode::WriteThrough => {
                    rows[parent.index()].below_through.add_assign(part)
                }
            }
        }
    }

    let mut region_placements: BTreeMap<RegionId, RegionPlacement> = BTreeMap::new();
    let mut boundary_actions: Vec<SplitBoundaryAction> = Vec::new();
    let spill_off = home_spill_offset.unwrap_or(0);

    // Top (outermost) region decision.
    let top_cost = rows[0].cost(reg_bit, write_mode);
    let top_place = if top_cost.held <= top_cost.spilled && top_cost.held < DP_COST_NEVER {
        RegionPlacement::HeldInReg(chosen_reg)
    } else {
        RegionPlacement::InSpillSlot
    };
    region_placements.insert(RegionId::OUTERMOST, top_place);

    // Top-down reconstruction (parents precede children in `rows`).
    let mut hoisted_reloads = 0usize;
    let mut sunk_spills = 0usize;
    for idx in 1..rows.len() {
        let row = rows[idx];
        let parent_id = row.parent.unwrap_or(RegionId::OUTERMOST);
        let parent_place = region_placements
            .get(&parent_id)
            .copied()
            .unwrap_or(RegionPlacement::InSpillSlot);
        let c = row.cost(reg_bit, write_mode);

        let child_place = match parent_place {
            RegionPlacement::HeldInReg(_) => {
                let stay_held = c.held;
                let spill_child = row.if_spilled_below_held(c, write_mode);
                if stay_held <= spill_child && stay_held < DP_COST_NEVER {
                    RegionPlacement::HeldInReg(chosen_reg)
                } else {
                    if row.is_live_in_at_entry && write_mode == SpillWriteMode::LazyExitStore {
                        boundary_actions.push(SplitBoundaryAction {
                            region: row.region,
                            kind: SplitBoundaryActionKind::SpillAtRegionEntry,
                            reg: chosen_reg,
                            spill_offset: spill_off,
                            edge_cost: row.ins_cost,
                        });
                        sunk_spills = sunk_spills.saturating_add(1);
                    }
                    if row.is_live_out_at_exit {
                        boundary_actions.push(SplitBoundaryAction {
                            region: row.region,
                            kind: SplitBoundaryActionKind::ReloadAtRegionExit,
                            reg: chosen_reg,
                            spill_offset: spill_off,
                            edge_cost: row.outs_cost,
                        });
                        hoisted_reloads = hoisted_reloads.saturating_add(1);
                    }
                    RegionPlacement::InSpillSlot
                }
            }
            RegionPlacement::InSpillSlot => {
                let stay_spilled = c.spilled;
                let hold_child = row.if_held_below_spilled(c, write_mode);
                if hold_child < stay_spilled && hold_child < DP_COST_NEVER {
                    if row.is_live_in_at_entry {
                        boundary_actions.push(SplitBoundaryAction {
                            region: row.region,
                            kind: SplitBoundaryActionKind::ReloadAtRegionEntry,
                            reg: chosen_reg,
                            spill_offset: spill_off,
                            edge_cost: row.ins_cost,
                        });
                        hoisted_reloads = hoisted_reloads.saturating_add(1);
                    }
                    if row.is_live_out_at_exit
                        && row.is_written_below
                        && write_mode == SpillWriteMode::LazyExitStore
                    {
                        boundary_actions.push(SplitBoundaryAction {
                            region: row.region,
                            kind: SplitBoundaryActionKind::SpillAtRegionExit,
                            reg: chosen_reg,
                            spill_offset: spill_off,
                            edge_cost: row.outs_cost,
                        });
                        sunk_spills = sunk_spills.saturating_add(1);
                    }
                    RegionPlacement::HeldInReg(chosen_reg)
                } else {
                    RegionPlacement::InSpillSlot
                }
            }
        };

        if write_mode == SpillWriteMode::WriteThrough
            && matches!(child_place, RegionPlacement::HeldInReg(_))
            && row.writes_cost > 0
        {
            boundary_actions.push(SplitBoundaryAction {
                region: row.region,
                kind: SplitBoundaryActionKind::WriteThroughStore,
                reg: chosen_reg,
                spill_offset: spill_off,
                edge_cost: row.writes_cost,
            });
        }
        region_placements.insert(row.region, child_place);
    }

    if write_mode == SpillWriteMode::WriteThrough
        && matches!(top_place, RegionPlacement::HeldInReg(_))
        && rows[0].writes_cost > 0
    {
        boundary_actions.push(SplitBoundaryAction {
            region: RegionId::OUTERMOST,
            kind: SplitBoundaryActionKind::WriteThroughStore,
            reg: chosen_reg,
            spill_offset: spill_off,
            edge_cost: rows[0].writes_cost,
        });
    }

    let uses_spill_slot = region_placements
        .values()
        .any(|p| matches!(p, RegionPlacement::InSpillSlot))
        || !boundary_actions.is_empty();

    VRegSplitPlan {
        vreg,
        chosen_reg: Some(chosen_reg),
        spill_offset: if uses_spill_slot {
            home_spill_offset
        } else {
            None
        },
        write_mode,
        region_placements,
        boundary_actions,
        dp_cost: best_cost,
        all_spilled_cost,
        hoisted_reloads,
        sunk_spills,
        ct_uniform_enforced: false,
    }
}

/// Independent verifier checking ALL D1 red-team invariants across a planned set of
/// region-tree splits and its [`SpillFramePlan`]:
/// 1. Concrete `peak_stack_bytes` (`peakStackFn`) strictly bounded `<= MAX_SHARED_RA_FRAME_BYTES`
///    and `>= frame_bytes` (Inv #17).
/// 2. Definite assignment preserved across every split/reload path starting from arbitrary
///    uninitialized `stackMem0` (Inv #17): NO reload from a spill slot is permitted unless every
///    path from function entry has already written that spill slot.
/// 3. Constant-time spill discipline: under `CtSpillPolicy::ConstantTime`, zero secret-dependent
///    spill/reload divergence across secret branches and strictly static constant offsets.
/// 4. Call-crossing soundness: every `HeldInReg` region containing a call across which `vreg`
///    is live MUST hold a callee-saved physical register.
pub fn verify_split_plan_definite_assignment_and_ct(
    func: &MirFunc,
    liveness: &LivenessInfo,
    reg_file: &RegFileSpec,
    region_tree: &RegionTree,
    frame: &SpillFramePlan,
    split_plans: &BTreeMap<VReg, VRegSplitPlan>,
    ct_policy: &CtSpillPolicy,
) -> Result<(), SharedRaError> {
    if frame.frame_bytes > MAX_SHARED_RA_FRAME_BYTES
        || frame.peak_stack_bytes > MAX_SHARED_RA_FRAME_BYTES
    {
        return Err(SharedRaError::FrameTooLarge {
            frame_bytes: frame.peak_stack_bytes.max(frame.frame_bytes),
            max_bytes: MAX_SHARED_RA_FRAME_BYTES,
        });
    }
    if frame.peak_stack_bytes < frame.frame_bytes {
        return Err(SharedRaError::AllocVerificationFailed {
            detail: format!(
                "SpillFramePlan peak_stack_bytes ({}) < frame_bytes ({})",
                frame.peak_stack_bytes, frame.frame_bytes
            ),
        });
    }

    let rpo = func.reachable_rpo();
    let (_succs, preds) = func.cfg_edges();

    for (&vreg, plan) in split_plans {
        if plan.vreg != vreg {
            return Err(SharedRaError::AllocVerificationFailed {
                detail: format!("split plan key {vreg} != plan.vreg {}", plan.vreg),
            });
        }

        // Verify spill offset is static, aligned, and registered in `frame` whenever spilled.
        let needs_slot = plan
            .region_placements
            .values()
            .any(|p| matches!(p, RegionPlacement::InSpillSlot))
            || !plan.boundary_actions.is_empty();
        if needs_slot {
            let Some(off) = plan.spill_offset else {
                return Err(SharedRaError::AllocVerificationFailed {
                    detail: format!("vreg {vreg} uses spill slot without concrete spill_offset"),
                });
            };
            if (off as usize) % SPILL_SLOT_BYTES != 0 {
                return Err(SharedRaError::AllocVerificationFailed {
                    detail: format!(
                        "vreg {vreg} spill_offset {off} not {SPILL_SLOT_BYTES}-byte aligned"
                    ),
                });
            }
            if reg_file.isa == TargetIsa::X86_64 && off == 0 {
                return Err(SharedRaError::AllocVerificationFailed {
                    detail: format!("x86-64 spill_offset for {vreg} must be > 0 (`[rbp - off]`)"),
                });
            }
            if frame.vreg_spill_offset.get(&vreg) != Some(&off) {
                return Err(SharedRaError::AllocVerificationFailed {
                    detail: format!(
                        "vreg {vreg} split spill_offset {off} disagrees with SpillFramePlan ({:?})",
                        frame.vreg_spill_offset.get(&vreg)
                    ),
                });
            }
            if (off as usize) > frame.frame_bytes {
                return Err(SharedRaError::AllocVerificationFailed {
                    detail: format!(
                        "vreg {vreg} spill_offset {off} exceeds frame_bytes {}",
                        frame.frame_bytes
                    ),
                });
            }
        }

        // Verify CT spill discipline: zero mixed HeldInReg/InSpillSlot divergence across secret
        // vregs or secret-branch boundaries.
        if let CtSpillPolicy::ConstantTime {
            secret_vregs,
            secret_branch_blocks,
        } = ct_policy
        {
            let is_secret = secret_vregs.contains(&vreg);
            if is_secret && !plan.boundary_actions.is_empty() {
                return Err(SharedRaError::AllocVerificationFailed {
                    detail: format!(
                        "CT violation: secret vreg {vreg} has non-empty boundary split actions"
                    ),
                });
            }
            for action in &plan.boundary_actions {
                let node = &region_tree.nodes[action.region.index()];
                let hits_secret = node.entry_edges.iter().chain(node.exit_edges.iter()).any(
                    |(p, s)| secret_branch_blocks.contains(p) || secret_branch_blocks.contains(s),
                );
                if hits_secret {
                    return Err(SharedRaError::AllocVerificationFailed {
                        detail: format!(
                            "CT violation: split action {:?} for {vreg} crosses secret branch boundary on region {}",
                            action.kind, action.region.0
                        ),
                    });
                }
            }
        }

        // Verify call-crossing callee-saved invariant per region.
        for node in &region_tree.nodes {
            if let Some(RegionPlacement::HeldInReg(reg)) = plan.region_placements.get(&node.id) {
                for &bid in &node.owned_blocks {
                    if let Some(span) = liveness.block_spans.get(&bid) {
                        for &cp in &liveness.call_points {
                            if span.start <= cp
                                && cp < span.end
                                && liveness.intervals.get(&vreg).is_some_and(|iv| {
                                    iv.covers(cp) && iv.covers(cp.saturating_add(1))
                                })
                                && !reg_file.is_callee_saved(*reg)
                            {
                                return Err(SharedRaError::AllocVerificationFailed {
                                    detail: format!(
                                        "split plan holds call-crossing {vreg} in caller-saved {} in region {}",
                                        reg.name, node.id.0
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }

        // Definite-assignment forward must-analysis for the home spill slot starting from
        // arbitrary `stackMem0` (`slot_init[bb0_in] = false` unless entry param spilled at prologue).
        let entry_writes_slot = func.entry_vregs.contains(&vreg)
            && (matches!(
                plan.region_placements.get(&RegionId::OUTERMOST),
                Some(RegionPlacement::InSpillSlot)
            ) || plan.write_mode == SpillWriteMode::WriteThrough);

        // Index boundary actions by region for fast lookup.
        let mut entry_spills: BTreeSet<RegionId> = BTreeSet::new();
        let mut entry_reloads: BTreeSet<RegionId> = BTreeSet::new();
        let mut exit_spills: BTreeSet<RegionId> = BTreeSet::new();
        let mut exit_reloads: BTreeSet<RegionId> = BTreeSet::new();
        for act in &plan.boundary_actions {
            match act.kind {
                SplitBoundaryActionKind::SpillAtRegionEntry => {
                    entry_spills.insert(act.region);
                }
                SplitBoundaryActionKind::ReloadAtRegionEntry => {
                    entry_reloads.insert(act.region);
                }
                SplitBoundaryActionKind::SpillAtRegionExit => {
                    exit_spills.insert(act.region);
                }
                SplitBoundaryActionKind::ReloadAtRegionExit => {
                    exit_reloads.insert(act.region);
                }
                SplitBoundaryActionKind::WriteThroughStore => {}
            }
        }

        // Helper: does block `bid` write `vreg` into its home spill slot?
        let block_writes_slot = |bid: BlockId| -> bool {
            let rid = region_tree
                .block_region
                .get(&bid)
                .copied()
                .unwrap_or(RegionId::OUTERMOST);
            let writes_slot_here = matches!(
                plan.region_placements.get(&rid),
                Some(RegionPlacement::InSpillSlot)
            ) || plan.write_mode == SpillWriteMode::WriteThrough;
            if !writes_slot_here {
                return false;
            }
            let blk = &func.blocks[bid.index()];
            blk.params.contains(&vreg) || blk.insts.iter().any(|i| i.def() == Some(vreg))
        };

        // Must-initialized fixed point over reachable blocks (`true` = definitely initialized on ALL paths).
        // Initialize non-entry blocks to `true` (top of meet-semilattice `&`) and `bb0` to `entry_writes_slot`.
        let mut slot_in: BTreeMap<BlockId, bool> = BTreeMap::new();
        let mut slot_out: BTreeMap<BlockId, bool> = BTreeMap::new();
        for &bid in &rpo {
            slot_in.insert(bid, bid != BlockId::ENTRY || entry_writes_slot);
            slot_out.insert(bid, true);
        }

        let mut changed = true;
        while changed {
            changed = false;
            for &bid in &rpo {
                let in_init = if bid == BlockId::ENTRY {
                    entry_writes_slot
                } else {
                    let valid_preds: Vec<BlockId> = preds[bid.index()]
                        .iter()
                        .copied()
                        .filter(|p| slot_out.contains_key(p))
                        .collect();
                    if valid_preds.is_empty() {
                        false
                    } else {
                        valid_preds.iter().all(|&p| {
                            let mut edge_init = slot_out.get(&p).copied().unwrap_or(false);
                            // Check if edge (p -> bid) crosses a region boundary that executes a spill.
                            for node in region_tree.nodes.iter().skip(1) {
                                if !node.subtree_blocks.contains(&p)
                                    && node.subtree_blocks.contains(&bid)
                                    && entry_spills.contains(&node.id)
                                {
                                    edge_init = true;
                                }
                                if node.subtree_blocks.contains(&p)
                                    && !node.subtree_blocks.contains(&bid)
                                    && exit_spills.contains(&node.id)
                                {
                                    edge_init = true;
                                }
                            }
                            edge_init
                        })
                    }
                };
                let out_init = in_init || block_writes_slot(bid);
                if slot_in.get(&bid) != Some(&in_init) {
                    slot_in.insert(bid, in_init);
                    changed = true;
                }
                if slot_out.get(&bid) != Some(&out_init) {
                    slot_out.insert(bid, out_init);
                    changed = true;
                }
            }
        }

        // Now verify EVERY reload action observes `slot_init == true` on EVERY incoming edge!
        for &rid in &entry_reloads {
            let node = &region_tree.nodes[rid.index()];
            for &(pred, _succ) in &node.entry_edges {
                let pred_init = slot_out.get(&pred).copied().unwrap_or(false);
                if !pred_init {
                    return Err(SharedRaError::AllocVerificationFailed {
                        detail: format!(
                            "definite-assignment violation (arbitrary stackMem0): ReloadAtRegionEntry for {vreg} on edge {} -> region {} reads uninitialized spill slot",
                            pred, rid.0
                        ),
                    });
                }
            }
        }
        for &rid in &exit_reloads {
            let node = &region_tree.nodes[rid.index()];
            for &(pred, _succ) in &node.exit_edges {
                let pred_init = slot_out.get(&pred).copied().unwrap_or(false);
                if !pred_init {
                    return Err(SharedRaError::AllocVerificationFailed {
                        detail: format!(
                            "definite-assignment violation (arbitrary stackMem0): ReloadAtRegionExit for {vreg} on edge {} -> exit of region {} reads uninitialized spill slot",
                            pred, rid.0
                        ),
                    });
                }
            }
        }
    }

    Ok(())
}
