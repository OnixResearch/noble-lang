//! Exact CFG Liveness & Lifetime-Hole Interval Analysis (`r[LOWRA-CORE-01]`).
//!
//! Uses dense linearized program points (`2 * slot` = use/early, `2 * slot + 1` = def/late)
//! in deterministic RPO block order to compute exact `LiveInterval`s consisting of sorted,
//! disjoint half-open `LiveRange { start, end }` spans — explicitly preserving lifetime holes
//! so the linear-scan allocator can pack short-lived values into dead holes of longer intervals.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::mir::{BlockId, MirFunc, MirInst, MirTerminator, VReg};

/// Half-open program-point range `[start, end)` (`start < end`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct LiveRange {
    pub start: u32,
    pub end: u32,
}

impl LiveRange {
    pub const fn new(start: u32, end: u32) -> Self {
        Self { start, end }
    }

    pub const fn contains(self, pos: u32) -> bool {
        self.start <= pos && pos < self.end
    }

    pub const fn overlaps(self, other: Self) -> bool {
        self.start < other.end && other.start < self.end
    }
}

/// Complete hole-preserving live interval for a single virtual register.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LiveInterval {
    pub vreg: VReg,
    /// Sorted, non-overlapping, non-adjacent half-open ranges `[start, end)`.
    pub ranges: Vec<LiveRange>,
    /// Loop-depth-weighted use/def frequency for spill-victim selection.
    pub spill_weight: u64,
    /// Whether this vreg is live across at least one `Call` instruction.
    pub crosses_call: bool,
    /// Whether this vreg is ever written (including entry params / block params).
    pub is_defined: bool,
    /// Whether this vreg is ever read.
    pub is_used: bool,
}

impl LiveInterval {
    pub fn empty(vreg: VReg) -> Self {
        Self {
            vreg,
            ranges: Vec::new(),
            spill_weight: 0,
            crosses_call: false,
            is_defined: false,
            is_used: false,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    pub fn start(&self) -> Option<u32> {
        self.ranges.first().map(|r| r.start)
    }

    pub fn end(&self) -> Option<u32> {
        self.ranges.last().map(|r| r.end)
    }

    /// Add `[start, end)` and maintain sorted, coalesced disjoint ranges.
    pub fn add_range(&mut self, start: u32, end: u32) {
        if start >= end {
            return;
        }
        self.ranges.push(LiveRange::new(start, end));
        self.normalize();
    }

    /// Truncate the start of the range containing `def_pos` (or add a minimal def point)
    /// when a definition kills any previous liveness in the current block.
    pub fn set_from(&mut self, def_pos: u32) {
        for r in &mut self.ranges {
            if r.start <= def_pos && def_pos < r.end {
                r.start = def_pos;
                self.normalize();
                return;
            }
        }
        // Dead definition still occupies its single def slot `[def_pos, def_pos + 1)`.
        self.add_range(def_pos, def_pos.saturating_add(1));
    }

    fn normalize(&mut self) {
        if self.ranges.len() <= 1 {
            return;
        }
        self.ranges.sort();
        let mut merged: Vec<LiveRange> = Vec::with_capacity(self.ranges.len());
        for r in self.ranges.drain(..) {
            if let Some(last) = merged.last_mut() {
                if r.start <= last.end {
                    if r.end > last.end {
                        last.end = r.end;
                    }
                    continue;
                }
            }
            merged.push(r);
        }
        self.ranges = merged;
    }

    /// True if `pos` falls inside any active range (returns `false` inside a lifetime hole!).
    pub fn covers(&self, pos: u32) -> bool {
        self.ranges.iter().any(|r| r.contains(pos))
    }

    /// True if `self` and `other` overlap at ANY program point (two-pointer scan).
    /// Returns `false` when one interval fits strictly inside a lifetime hole of the other!
    pub fn overlaps(&self, other: &Self) -> bool {
        let mut i = 0usize;
        let mut j = 0usize;
        while i < self.ranges.len() && j < other.ranges.len() {
            let a = self.ranges[i];
            let b = other.ranges[j];
            if a.overlaps(b) {
                return true;
            }
            if a.end <= b.start {
                i += 1;
            } else {
                j += 1;
            }
        }
        false
    }

    /// True if this interval contains at least one lifetime hole between disjoint ranges.
    pub fn has_hole(&self) -> bool {
        self.ranges.len() > 1
    }

    /// Return the explicit lifetime holes between consecutive active ranges.
    pub fn holes(&self) -> Vec<LiveRange> {
        let mut out = Vec::new();
        for pair in self.ranges.windows(2) {
            if pair[0].end < pair[1].start {
                out.push(LiveRange::new(pair[0].end, pair[1].start));
            }
        }
        out
    }
}

/// Linearized program-point span `[start, end)` for one basic block in RPO order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct BlockPointSpan {
    pub block: BlockId,
    pub start: u32,
    pub end: u32,
    pub term_point: u32,
}

/// Complete liveness & lifetime-hole analysis result for a `MirFunc`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LivenessInfo {
    /// Deterministic RPO block order used to linearize program points.
    pub block_order: Vec<BlockId>,
    /// Program-point span per reachable block.
    pub block_spans: BTreeMap<BlockId, BlockPointSpan>,
    /// Live-in sets per block (including block parameters).
    pub live_in: BTreeMap<BlockId, BTreeSet<VReg>>,
    /// Live-out sets per block.
    pub live_out: BTreeMap<BlockId, BTreeSet<VReg>>,
    /// Hole-preserving live intervals keyed by `VReg`.
    pub intervals: BTreeMap<VReg, LiveInterval>,
    /// Exact program points of `Call` instructions (use point = call_pt, def point = call_pt + 1).
    pub call_points: Vec<u32>,
    /// Virtual registers live strictly across at least one `Call` instruction.
    pub live_across_call: BTreeSet<VReg>,
    /// Read-only single-definition constant vregs eligible for immediate folding.
    pub single_def_consts: BTreeMap<VReg, u64>,
}

fn loop_weight(depth: u32) -> u64 {
    let clamped = depth.min(6);
    10u64.saturating_pow(clamped)
}

/// Compute exact backward dataflow liveness and hole-preserving `LiveInterval`s for `func`.
pub fn analyze_liveness(func: &MirFunc) -> LivenessInfo {
    let block_order = func.reachable_rpo();
    let reachable_set: BTreeSet<BlockId> = block_order.iter().copied().collect();

    // 1. Assign dense program points to every instruction and terminator in RPO order.
    let mut block_spans: BTreeMap<BlockId, BlockPointSpan> = BTreeMap::new();
    let mut call_points: Vec<u32> = Vec::new();
    // Reserve [0, 2) for function entry parameter definitions.
    let mut next_pt: u32 = 2;
    for &bid in &block_order {
        let blk = &func.blocks[bid.index()];
        let start = next_pt;
        // Reserve 2 points for block-param arrival at block header.
        next_pt = next_pt.saturating_add(2);
        for inst in &blk.insts {
            if inst.is_call() {
                call_points.push(next_pt);
            }
            next_pt = next_pt.saturating_add(2);
        }
        let term_point = next_pt;
        next_pt = next_pt.saturating_add(2);
        block_spans.insert(
            bid,
            BlockPointSpan {
                block: bid,
                start,
                end: next_pt,
                term_point,
            },
        );
    }

    // 2. Compute per-block upward-exposed uses (`ue_use`) and killed defs (`var_kill`).
    let mut ue_use: BTreeMap<BlockId, BTreeSet<VReg>> = BTreeMap::new();
    let mut var_kill: BTreeMap<BlockId, BTreeSet<VReg>> = BTreeMap::new();
    for &bid in &block_order {
        let blk = &func.blocks[bid.index()];
        let mut uses_set = BTreeSet::new();
        let mut kill_set = BTreeSet::new();
        for &p in &blk.params {
            kill_set.insert(p);
        }
        let mut op_uses = Vec::new();
        for inst in &blk.insts {
            op_uses.clear();
            inst.uses(&mut op_uses);
            record_upward_uses(&op_uses, &kill_set, &mut uses_set);
            if let Some(d) = inst.def() {
                kill_set.insert(d);
            }
        }
        op_uses.clear();
        blk.terminator.uses(&mut op_uses);
        record_upward_uses(&op_uses, &kill_set, &mut uses_set);
        ue_use.insert(bid, uses_set);
        var_kill.insert(bid, kill_set);
    }

    // 3. Backward fixed-point iteration for `live_in` / `live_out`.
    let mut live_in: BTreeMap<BlockId, BTreeSet<VReg>> = BTreeMap::new();
    let mut live_out: BTreeMap<BlockId, BTreeSet<VReg>> = BTreeMap::new();
    for &bid in &block_order {
        live_in.insert(bid, BTreeSet::new());
        live_out.insert(bid, BTreeSet::new());
    }

    let mut changed = true;
    while changed {
        changed = false;
        for &bid in block_order.iter().rev() {
            let blk = &func.blocks[bid.index()];
            let mut new_out = BTreeSet::new();
            for succ in blk.terminator.successors() {
                if !reachable_set.contains(&succ) {
                    continue;
                }
                let succ_blk = &func.blocks[succ.index()];
                let succ_params: BTreeSet<VReg> = succ_blk.params.iter().copied().collect();
                if let Some(s_in) = live_in.get(&succ) {
                    new_out.extend(s_in.iter().copied().filter(|v| !succ_params.contains(v)));
                }
            }
            let mut new_in = ue_use.get(&bid).cloned().unwrap_or_default();
            let kills = var_kill.get(&bid);
            for &v in &new_out {
                if !kills.is_some_and(|k| k.contains(&v)) {
                    new_in.insert(v);
                }
            }
            changed |= update_block_vreg_set(&mut live_out, bid, new_out);
            changed |= update_block_vreg_set(&mut live_in, bid, new_in);
        }
    }

    // 4. Build exact hole-preserving `LiveInterval`s by walking blocks in reverse RPO.
    let mut intervals: BTreeMap<VReg, LiveInterval> = BTreeMap::new();
    for idx in 0..func.num_vregs {
        intervals.insert(VReg(idx), LiveInterval::empty(VReg(idx)));
    }

    // Track single-def constants (for safe constant folding of read-only slots).
    let mut def_counts: BTreeMap<VReg, usize> = BTreeMap::new();
    let mut const_values: BTreeMap<VReg, u64> = BTreeMap::new();
    for &v in &func.entry_vregs {
        *def_counts.entry(v).or_insert(0) += 1;
        mark_defined_interval(&mut intervals, v, 1, |iv| iv.add_range(1, 2));
    }

    let mut op_uses = Vec::new();
    for &bid in block_order.iter().rev() {
        let blk = &func.blocks[bid.index()];
        let span = block_spans[&bid];
        let weight = loop_weight(blk.loop_depth);

        // Every vreg live-out of this block is live across the entire block `[span.start, span.end)`
        // until shortened by a local definition below.
        add_range_for_live_set(&mut intervals, &live_out, bid, span.start, span.end);

        // Terminator uses at `span.term_point`.
        op_uses.clear();
        blk.terminator.uses(&mut op_uses);
        record_use_intervals(
            &mut intervals,
            &op_uses,
            span.start,
            span.term_point.saturating_add(1),
            weight,
        );

        // Walk instructions in reverse order within the block.
        for (i_idx, inst) in blk.insts.iter().enumerate().rev() {
            let inst_pt = span
                .start
                .saturating_add(2)
                .saturating_add((i_idx as u32) * 2);
            let def_pt = inst_pt.saturating_add(1);

            if let Some(d) = inst.def() {
                *def_counts.entry(d).or_insert(0) += 1;
                if let MirInst::Const { imm, .. } = inst {
                    const_values.insert(d, *imm);
                }
                mark_defined_interval(&mut intervals, d, weight, |iv| iv.set_from(def_pt));
            }

            op_uses.clear();
            inst.uses(&mut op_uses);
            record_use_intervals(
                &mut intervals,
                &op_uses,
                span.start,
                inst_pt.saturating_add(1),
                weight,
            );
        }

        // Block parameters are defined at `span.start + 1`.
        for &p in &blk.params {
            *def_counts.entry(p).or_insert(0) += 1;
            mark_defined_interval(&mut intervals, p, weight, |iv| {
                iv.set_from(span.start.saturating_add(1))
            });
        }
    }

    // 5. Loop-header back-edge closure: any vreg live at a loop header must stay live
    //    throughout the entire contiguous point span covering the loop's header..=latch.
    for lp in &func.loops {
        let Some(hdr_span) = block_spans.get(&lp.header_block) else {
            continue;
        };
        let loop_end = lp
            .body_blocks
            .iter()
            .chain(std::iter::once(&lp.latch_block))
            .filter_map(|b| block_spans.get(b))
            .fold(hdr_span.end, |acc, s| acc.max(s.end));
        add_range_for_live_set(
            &mut intervals,
            &live_in,
            lp.header_block,
            hdr_span.start,
            loop_end,
        );
    }

    // Entry arguments live-in to bb0 must stay live from entry `[1, bb0.start)`.
    if let Some(entry_in) = live_in.get(&BlockId::ENTRY) {
        if let Some(entry_span) = block_spans.get(&BlockId::ENTRY) {
            for &v in &func.entry_vregs {
                if entry_in.contains(&v) {
                    if let Some(iv) = intervals.get_mut(&v) {
                        iv.add_range(1, entry_span.start);
                    }
                }
            }
        }
    }

    // 6. Identify vregs strictly live across any `Call` site (`covers(call_pt) && covers(call_pt + 1)`).
    let mut live_across_call = BTreeSet::new();
    for (&vreg, iv) in &mut intervals {
        for &cp in &call_points {
            // A vreg whose value must survive across the call is live both before the call
            // (at `cp`) and after the call returns (at `cp + 1`, unless the call itself defines it).
            if iv.covers(cp) && iv.covers(cp.saturating_add(1)) {
                iv.crosses_call = true;
                live_across_call.insert(vreg);
                break;
            }
        }
    }

    // 7. Collect single-definition constant vregs (read-only constants, not entry args, not block params).
    let mut single_def_consts = BTreeMap::new();
    for (&v, &val) in &const_values {
        if def_counts.get(&v).copied().unwrap_or(0) == 1 {
            single_def_consts.insert(v, val);
        }
    }

    // Ensure every block terminator Return vreg is marked used.
    for &bid in &block_order {
        if let MirTerminator::Return { value } = func.blocks[bid.index()].terminator {
            if let Some(iv) = intervals.get_mut(&value) {
                iv.is_used = true;
            }
        }
    }

    LivenessInfo {
        block_order,
        block_spans,
        live_in,
        live_out,
        intervals,
        call_points,
        live_across_call,
        single_def_consts,
    }
}

fn record_upward_uses(op_uses: &[VReg], kill_set: &BTreeSet<VReg>, uses_set: &mut BTreeSet<VReg>) {
    uses_set.extend(op_uses.iter().copied().filter(|u| !kill_set.contains(u)));
}

fn update_block_vreg_set(
    map: &mut BTreeMap<BlockId, BTreeSet<VReg>>,
    bid: BlockId,
    next: BTreeSet<VReg>,
) -> bool {
    if map.get(&bid) != Some(&next) {
        map.insert(bid, next);
        true
    } else {
        false
    }
}

fn mark_defined_interval(
    intervals: &mut BTreeMap<VReg, LiveInterval>,
    v: VReg,
    weight: u64,
    update_range: impl FnOnce(&mut LiveInterval),
) {
    if let Some(iv) = intervals.get_mut(&v) {
        iv.is_defined = true;
        update_range(iv);
        iv.spill_weight = iv.spill_weight.saturating_add(weight);
    }
}

fn record_use_intervals(
    intervals: &mut BTreeMap<VReg, LiveInterval>,
    uses: &[VReg],
    start: u32,
    end: u32,
    weight: u64,
) {
    for &u in uses {
        if let Some(iv) = intervals.get_mut(&u) {
            iv.is_used = true;
            iv.add_range(start, end);
            iv.spill_weight = iv.spill_weight.saturating_add(weight);
        }
    }
}

fn add_range_for_live_set(
    intervals: &mut BTreeMap<VReg, LiveInterval>,
    live_map: &BTreeMap<BlockId, BTreeSet<VReg>>,
    bid: BlockId,
    start: u32,
    end: u32,
) {
    if let Some(live_set) = live_map.get(&bid) {
        for &v in live_set {
            if let Some(iv) = intervals.get_mut(&v) {
                iv.add_range(start, end);
            }
        }
    }
}
