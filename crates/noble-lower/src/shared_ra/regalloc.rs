//! Target-Independent Hole-Aware Linear-Scan Register Allocator & `locations/v2` Report Builder
//! (`r[LOWRA-CORE-01]`).
//!
//! Implements deterministic Wimmer-Franz hole-aware linear-scan allocation:
//! - Maintains `active` and `inactive` interval sets so short-lived values pack cleanly
//!   into lifetime holes of longer intervals (`hole_reuses`).
//! - Prefers caller-saved registers for non-call-crossing intervals to minimize callee-saved
//!   prologue pushes; enforces callee-saved or spill placement for `live_across_call` vregs.
//! - Runs an independent post-allocation soundness verifier checking zero overlapping
//!   physical-register or spill-slot collisions and call-preservation invariants.
//! - Builds `noble-store-world-locations/v2` [`LocationReport`]s directly compatible with
//!   `native_refine_bridge::analyze_program_for_native_refine_ext` and `ValidatedImageBinding`.

use std::collections::{BTreeMap, BTreeSet};

use noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram;
use serde::Serialize;

use crate::store_world_locations::{
    location_report, no_fold, EmittedLoop, ImageFacts, LocationReport, SlotLocation,
};

use super::kit::{EmittedLoopOffset, PhysReg, RegFileSpec};
use super::liveness::LivenessInfo;
use super::mir::{MirFunc, MirInst, MirTerminator, VReg};
use super::spill::{
    build_vreg_region_dp_rows, plan_spill_frame, solve_vreg_region_spill_dp,
    verify_split_plan_definite_assignment_and_ct, CtSpillPolicy, RegionId, RegionPlacement,
    RegionTree, SpillFramePlan, SplitBoundaryActionKind, VRegSplitPlan,
};
use super::SharedRaError;

/// Closed enum controlling allocator trade-offs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RegAllocPolicy {
    /// Fold read-only single-def constants and prefer caller-saved regs first.
    OptimizedLeaf,
    /// Canonical linked PCC mode: keep constants materialized in slots unless dead,
    /// strict call-preservation and canonical spill offsets.
    CanonicalLinkedPcc,
}

/// Assigned storage location for a single MIR virtual register.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AssignedLoc {
    Reg(PhysReg),
    Spill(u32),
    Const(u64),
    Dead,
}

/// Complete deterministic register-allocation & spill-frame result.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RegAllocResult {
    pub policy: RegAllocPolicy,
    pub assignments: BTreeMap<VReg, AssignedLoc>,
    pub frame: SpillFramePlan,
    pub regs_allocated: usize,
    pub spilled_vregs: usize,
    pub const_folded_vregs: usize,
    pub dead_vregs: usize,
    pub hole_reuses: usize,
}

#[derive(Clone, Copy, Debug)]
struct ActiveEntry {
    vreg: VReg,
    reg: PhysReg,
    end: u32,
}

/// Run deterministic hole-aware linear-scan register allocation for `func`.
pub fn allocate_registers(
    func: &MirFunc,
    liveness: &LivenessInfo,
    reg_file: &RegFileSpec,
    policy: RegAllocPolicy,
) -> Result<RegAllocResult, SharedRaError> {
    reg_file.validate()?;

    let mut assignments: BTreeMap<VReg, AssignedLoc> = BTreeMap::new();
    let mut unhandled: Vec<(u32, u32, VReg)> = Vec::new();
    let mut hoistable_imm64_consts: BTreeMap<VReg, u64> = BTreeMap::new();
    let mut const_folded_vregs = 0usize;
    let mut dead_vregs = 0usize;

    let entry_set: BTreeSet<VReg> = func.entry_vregs.iter().copied().collect();

    for idx in 0..func.num_vregs {
        let vreg = VReg(idx);
        let Some(iv) = liveness.intervals.get(&vreg) else {
            assignments.insert(vreg, AssignedLoc::Dead);
            dead_vregs += 1;
            continue;
        };

        // Never fold entry args or return slot in CanonicalLinkedPcc; fold read-only constants in OptimizedLeaf.
        // Exception: hot loop-used 64-bit constants that do not fit in `i32` (`movabs` on x86-64)
        // compete for a physical register and gracefully fall back to `AssignedLoc::Const(val)` if evicted.
        if policy == RegAllocPolicy::OptimizedLeaf && !entry_set.contains(&vreg) {
            if let Some(&val) = liveness.single_def_consts.get(&vreg) {
                if i32::try_from(val as i64).is_err() && iv.spill_weight >= 16 && !iv.is_empty() {
                    hoistable_imm64_consts.insert(vreg, val);
                } else {
                    assignments.insert(vreg, AssignedLoc::Const(val));
                    const_folded_vregs += 1;
                    continue;
                }
            }
        }

        if iv.is_empty() || (!iv.is_used && !entry_set.contains(&vreg) && vreg != func.ret_vreg) {
            assignments.insert(vreg, AssignedLoc::Dead);
            dead_vregs += 1;
            continue;
        }

        let start = iv.start().unwrap_or(0);
        let end = iv.end().unwrap_or(start + 1);
        unhandled.push((start, end, vreg));
    }

    // Deterministic Wimmer-Franz order: ascending start point, then ascending end, then VReg id.
    unhandled.sort();

    let mut active: Vec<ActiveEntry> = Vec::new();
    let mut inactive: Vec<ActiveEntry> = Vec::new();
    let mut reg_assigned: BTreeMap<VReg, PhysReg> = BTreeMap::new();
    let mut spilled: Vec<VReg> = Vec::new();
    let mut hole_reuses = 0usize;

    let has_calls = !liveness.call_points.is_empty();

    for (cur_start, cur_end, cur_vreg) in unhandled {
        let cur_iv = &liveness.intervals[&cur_vreg];

        // 1. Expire old active intervals, and move intervals entering a lifetime hole to `inactive`.
        let mut next_active = Vec::with_capacity(active.len());
        for entry in active.drain(..) {
            if entry.end <= cur_start {
                continue;
            }
            let e_iv = &liveness.intervals[&entry.vreg];
            if e_iv.covers(cur_start) {
                next_active.push(entry);
            } else {
                inactive.push(entry);
            }
        }
        active = next_active;

        // 2. Expire old inactive intervals, and reactivate intervals whose hole ended at `cur_start`.
        let mut next_inactive = Vec::with_capacity(inactive.len());
        for entry in inactive.drain(..) {
            if entry.end <= cur_start {
                continue;
            }
            let e_iv = &liveness.intervals[&entry.vreg];
            if e_iv.covers(cur_start) {
                active.push(entry);
            } else {
                next_inactive.push(entry);
            }
        }
        inactive = next_inactive;

        // 3. Build candidate register list:
        //    - If `cur_iv.crosses_call`, ONLY callee-saved registers are legal.
        //    - Otherwise prefer caller-saved first (0 save/restore cost), then callee-saved.
        let mut candidates: Vec<PhysReg> = Vec::new();
        if !cur_iv.crosses_call {
            candidates.extend(reg_file.caller_saved_pool.iter().copied());
        }
        candidates.extend(reg_file.callee_saved_pool.iter().copied());

        // 4. Mark blocked registers:
        //    - Every `active` interval blocks its register.
        //    - An `inactive` interval blocks its register ONLY if it overlaps `cur_iv`!
        //      If it does NOT overlap `cur_iv`, `cur_iv` fits strictly inside its lifetime hole!
        let mut blocked: BTreeSet<PhysReg> = BTreeSet::new();
        let mut hole_available: BTreeSet<PhysReg> = BTreeSet::new();
        for entry in &active {
            blocked.insert(entry.reg);
        }
        for entry in &inactive {
            let e_iv = &liveness.intervals[&entry.vreg];
            if e_iv.overlaps(cur_iv) {
                blocked.insert(entry.reg);
            } else {
                hole_available.insert(entry.reg);
            }
        }

        // Prefer a register sitting in an inactive interval's hole ONLY when it is free
        // and no completely unused caller-saved register is needed, OR count hole reuse when picked.
        let free_reg = candidates.iter().copied().find(|r| !blocked.contains(r));

        if let Some(reg) = free_reg {
            if hole_available.contains(&reg) {
                hole_reuses = hole_reuses.saturating_add(1);
            }
            reg_assigned.insert(cur_vreg, reg);
            active.push(ActiveEntry {
                vreg: cur_vreg,
                reg,
                end: cur_end,
            });
            continue;
        }

        // 5. No free register: spill the lowest-weight candidate among `active` intervals
        //    whose register is legal for `cur_vreg` (and does not overlap any inactive occupant
        //    of that register), or spill `cur_vreg` itself.
        let legal_set: BTreeSet<PhysReg> = candidates.iter().copied().collect();
        let best_victim_idx = active
            .iter()
            .enumerate()
            .filter(|(_, e)| {
                if !legal_set.contains(&e.reg) {
                    return false;
                }
                // Ensure evicting `e` actually makes `e.reg` free against all `inactive` intervals.
                !inactive.iter().any(|inact| {
                    inact.reg == e.reg && liveness.intervals[&inact.vreg].overlaps(cur_iv)
                })
            })
            .min_by_key(|(_, e)| {
                let w = liveness.intervals[&e.vreg].spill_weight;
                (w, std::cmp::Reverse(e.end), e.vreg)
            })
            .map(|(i, _)| i);

        let mut evicted = false;
        let cur_is_hoist_const = hoistable_imm64_consts.contains_key(&cur_vreg);
        if let Some(v_idx) = best_victim_idx {
            let victim = active[v_idx];
            let victim_weight = liveness.intervals[&victim.vreg].spill_weight;
            let victim_is_hoist_const = hoistable_imm64_consts.contains_key(&victim.vreg);
            // Never let a hoisted 64-bit constant evict a real variable unless the constant is
            // strictly hotter by >= 2x (prevents increasing spill frame pressure on real slots).
            let allow_evict = if cur_is_hoist_const && !victim_is_hoist_const {
                cur_iv.spill_weight >= victim_weight.saturating_mul(2) && cur_iv.spill_weight >= 64
            } else {
                victim_weight < cur_iv.spill_weight
                    || (victim_weight == cur_iv.spill_weight && victim.end > cur_end)
            };
            if allow_evict {
                active.swap_remove(v_idx);
                reg_assigned.remove(&victim.vreg);
                if let Some(&cval) = hoistable_imm64_consts.get(&victim.vreg) {
                    assignments.insert(victim.vreg, AssignedLoc::Const(cval));
                    const_folded_vregs += 1;
                } else {
                    spilled.push(victim.vreg);
                }

                reg_assigned.insert(cur_vreg, victim.reg);
                active.push(ActiveEntry {
                    vreg: cur_vreg,
                    reg: victim.reg,
                    end: cur_end,
                });
                evicted = true;
            }
        }
        if !evicted {
            if let Some(&cval) = hoistable_imm64_consts.get(&cur_vreg) {
                assignments.insert(cur_vreg, AssignedLoc::Const(cval));
                const_folded_vregs += 1;
            } else {
                spilled.push(cur_vreg);
            }
        }
    }

    // Collect callee-saved registers actually used in exact ABI pool order.
    let used_regs: BTreeSet<PhysReg> = reg_assigned.values().copied().collect();
    let callee_saved_used: Vec<PhysReg> = reg_file
        .callee_saved_pool
        .iter()
        .copied()
        .filter(|r| used_regs.contains(r))
        .collect();

    // Plan color-reusing spill frame with exact ABI 16-byte stack alignment.
    let frame = plan_spill_frame(
        reg_file,
        callee_saved_used,
        &spilled,
        &liveness.intervals,
        has_calls,
    )?;

    for (vreg, reg) in &reg_assigned {
        assignments.insert(*vreg, AssignedLoc::Reg(*reg));
    }
    for (&vreg, &off) in &frame.vreg_spill_offset {
        assignments.insert(vreg, AssignedLoc::Spill(off));
    }

    let result = RegAllocResult {
        policy,
        assignments,
        frame,
        regs_allocated: reg_assigned.len(),
        spilled_vregs: spilled.len(),
        const_folded_vregs,
        dead_vregs,
        hole_reuses,
    };

    verify_allocation_soundness(func, liveness, reg_file, &result)?;
    Ok(result)
}

/// Independent post-allocation verifier proving zero overlapping register or spill-slot
/// interference and zero caller-saved clobbers across calls.
pub fn verify_allocation_soundness(
    func: &MirFunc,
    liveness: &LivenessInfo,
    reg_file: &RegFileSpec,
    result: &RegAllocResult,
) -> Result<(), SharedRaError> {
    let mut by_reg: BTreeMap<PhysReg, Vec<VReg>> = BTreeMap::new();
    let mut by_spill: BTreeMap<u32, Vec<VReg>> = BTreeMap::new();

    for idx in 0..func.num_vregs {
        let vreg = VReg(idx);
        let Some(&loc) = result.assignments.get(&vreg) else {
            return Err(SharedRaError::AllocVerificationFailed {
                detail: format!("vreg {vreg} missing from RegAllocResult::assignments"),
            });
        };
        match loc {
            AssignedLoc::Reg(r) => {
                if liveness.live_across_call.contains(&vreg) && !reg_file.is_callee_saved(r) {
                    return Err(SharedRaError::AllocVerificationFailed {
                        detail: format!(
                            "call-crossing vreg {vreg} assigned caller-saved register {}",
                            r.name
                        ),
                    });
                }
                by_reg.entry(r).or_default().push(vreg);
            }
            AssignedLoc::Spill(off) => {
                by_spill.entry(off).or_default().push(vreg);
            }
            AssignedLoc::Const(_) | AssignedLoc::Dead => {}
        }
    }

    for (reg, vregs) in &by_reg {
        for i in 0..vregs.len() {
            for j in (i + 1)..vregs.len() {
                let iv_a = &liveness.intervals[&vregs[i]];
                let iv_b = &liveness.intervals[&vregs[j]];
                if iv_a.overlaps(iv_b) {
                    return Err(SharedRaError::AllocVerificationFailed {
                        detail: format!(
                            "overlapping vregs {} and {} both assigned physical register {}",
                            vregs[i], vregs[j], reg.name
                        ),
                    });
                }
            }
        }
    }

    for (off, vregs) in &by_spill {
        for i in 0..vregs.len() {
            for j in (i + 1)..vregs.len() {
                let iv_a = &liveness.intervals[&vregs[i]];
                let iv_b = &liveness.intervals[&vregs[j]];
                if iv_a.overlaps(iv_b) {
                    return Err(SharedRaError::AllocVerificationFailed {
                        detail: format!(
                            "overlapping vregs {} and {} both assigned spill offset {off}",
                            vregs[i], vregs[j]
                        ),
                    });
                }
            }
        }
    }

    Ok(())
}

/// Build a canonical `noble-store-world-locations/v2` [`LocationReport`] from `shared_ra`
/// allocation & emission metadata, directly consumable by `native_refine_bridge` and
/// `noble_verify_core::pilot_binding::ValidatedImageBinding`.
pub fn build_locations_v2_report(
    prog: &StoreWorldSsaProgram,
    func: &MirFunc,
    alloc: &RegAllocResult,
    text_bytes: &[u8],
    epilogue_offset: usize,
    loop_offsets: &[EmittedLoopOffset],
) -> Result<LocationReport, SharedRaError> {
    let mut slots = Vec::with_capacity(prog.num_slots());
    for slot_idx in 0..prog.num_slots() {
        let loc = func
            .source_slot_map
            .get(&slot_idx)
            .and_then(|v| alloc.assignments.get(v))
            .copied()
            .unwrap_or(AssignedLoc::Dead);
        let slot_loc = match loc {
            AssignedLoc::Reg(r) => SlotLocation::Reg {
                reg: r.name.to_string(),
            },
            AssignedLoc::Spill(off) => SlotLocation::Stack { rbp_offset: off },
            AssignedLoc::Const(value) => SlotLocation::Const { value },
            AssignedLoc::Dead => SlotLocation::Dead,
        };
        slots.push(slot_loc);
    }

    let emitted_loops: Vec<EmittedLoop> = loop_offsets
        .iter()
        .map(|lp| EmittedLoop {
            ordinal: lp.ordinal,
            head_offset: lp.head_offset,
            exit_offset: lp.exit_offset,
            iter_slot: lp.iter_slot,
            count_slot: lp.count_slot,
        })
        .collect();

    let raw_text_blake3 = blake3::hash(text_bytes).to_hex().to_string();
    let image = ImageFacts {
        lowering: "regalloc",
        raw_text_blake3,
        text_bytes: text_bytes.len(),
        saved_callee_regs: alloc
            .frame
            .callee_saved_regs
            .iter()
            .map(|r| r.name.to_string())
            .collect(),
        frame_bytes: alloc.frame.frame_bytes,
        epilogue_offset,
    };

    location_report(prog, image, slots, &emitted_loops, &no_fold).map_err(|e| {
        SharedRaError::LocationsReportFailed {
            detail: format!("{}: {}", e.code, e.message),
        }
    })
}

// ============================================================================
// D1: Region-Tree-Aware Register Allocation & Loop-Boundary Split Materializer
// ============================================================================

/// Complete result of region-tree-aware allocation combining hole-aware linear scan
/// with Rattle-inspired bottom-up spill/reload placement DP (`D1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RegionAwareAllocResult {
    pub alloc: RegAllocResult,
    pub region_tree: RegionTree,
    pub split_plans: BTreeMap<VReg, VRegSplitPlan>,
    pub ct_policy: CtSpillPolicy,
    /// Frequency-weighted spill cost under naive whole-interval linear-scan spilling.
    pub naive_linear_scan_spill_cost: u64,
    /// Frequency-weighted spill + boundary-move cost after region-tree DP splitting.
    pub region_dp_spill_cost: u64,
    /// Total hoisted reloads placed outside inner loops.
    pub hoisted_reloads: usize,
    /// Total sunk spills placed outside inner loops.
    pub sunk_spills: usize,
}

/// Compute the frequency-weighted cost of spilling `vreg` everywhere across `region_tree`.
pub fn compute_vreg_region_spill_cost(
    func: &MirFunc,
    liveness: &LivenessInfo,
    region_tree: &RegionTree,
    vreg: VReg,
) -> u64 {
    let empty_busy: BTreeMap<RegionId, BTreeSet<PhysReg>> = BTreeMap::new();
    let rows = build_vreg_region_dp_rows(
        func,
        liveness,
        region_tree,
        vreg,
        &[],
        &empty_busy,
        &CtSpillPolicy::Standard,
    );
    rows.iter()
        .fold(0u64, |acc, r| acc.saturating_add(r.uses_cost))
}

/// Run hole-aware linear scan followed by loop-region-aware bottom-up spill placement DP (`D1`):
/// - Computes exact per-region physical register occupancy from the linear-scan assignment.
/// - For each spilled virtual register (ordered hottest-first by region-weighted cost), runs
///   `solve_vreg_region_spill_dp` to hoist reloads before inner loops and sink spills after exits.
/// - Re-plans [`SpillFramePlan`] whenever split plans touch additional callee-saved registers so
///   `peak_stack_bytes` (`peakStackFn`) stays exact and strictly `<= MAX_SHARED_RA_FRAME_BYTES`.
/// - Runs [`verify_split_plan_definite_assignment_and_ct`] fail-closed before returning.
pub fn allocate_registers_with_region_dp(
    func: &MirFunc,
    liveness: &LivenessInfo,
    reg_file: &RegFileSpec,
    policy: RegAllocPolicy,
    ct_policy: CtSpillPolicy,
) -> Result<RegionAwareAllocResult, SharedRaError> {
    let region_tree = RegionTree::from_mir(func)?;
    let mut alloc = allocate_registers(func, liveness, reg_file, policy)?;

    // Build per-region register occupancy (mapping `(region, reg) -> occupying vregs`)
    // from whole-interval linear-scan assignments.
    let mut region_busy_regs: BTreeMap<RegionId, BTreeSet<PhysReg>> = BTreeMap::new();
    let mut region_reg_owners: BTreeMap<(RegionId, PhysReg), Vec<VReg>> = BTreeMap::new();
    for node in &region_tree.nodes {
        region_busy_regs.insert(node.id, BTreeSet::new());
    }
    for (&vreg, &loc) in &alloc.assignments {
        let AssignedLoc::Reg(reg) = loc else {
            continue;
        };
        let Some(iv) = liveness.intervals.get(&vreg) else {
            continue;
        };
        for node in &region_tree.nodes {
            let live_in_region = node.owned_blocks.iter().any(|bid| {
                liveness.block_spans.get(bid).is_some_and(|span| {
                    iv.ranges
                        .iter()
                        .any(|r| r.start < span.end && span.start < r.end)
                })
            });
            if live_in_region {
                if let Some(set) = region_busy_regs.get_mut(&node.id) {
                    set.insert(reg);
                }
                region_reg_owners
                    .entry((node.id, reg))
                    .or_default()
                    .push(vreg);
            }
        }
    }

    // Collect candidate physical registers in deterministic ABI preference order.
    let mut all_candidates: Vec<PhysReg> = Vec::new();
    all_candidates.extend(reg_file.caller_saved_pool.iter().copied());
    all_candidates.extend(reg_file.callee_saved_pool.iter().copied());

    // Collect spilled vregs sorted deterministically: highest all-spilled cost first, then VReg id.
    let mut spilled_ranked: Vec<(u64, VReg, u32)> = Vec::new();
    for (&vreg, &loc) in &alloc.assignments {
        if let AssignedLoc::Spill(off) = loc {
            let naive_cost = compute_vreg_region_spill_cost(func, liveness, &region_tree, vreg);
            spilled_ranked.push((naive_cost, vreg, off));
        }
    }
    spilled_ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    let mut split_plans: BTreeMap<VReg, VRegSplitPlan> = BTreeMap::new();
    let mut extra_slot_vregs: BTreeSet<VReg> = BTreeSet::new();
    let mut naive_linear_scan_spill_cost = 0u64;
    let mut region_dp_spill_cost = 0u64;
    let mut hoisted_reloads = 0usize;
    let mut sunk_spills = 0usize;
    let mut extra_callee_saved: BTreeSet<PhysReg> = BTreeSet::new();

    let is_ct_protected = |v: VReg, rid: RegionId| -> bool {
        match &ct_policy {
            CtSpillPolicy::Standard => false,
            CtSpillPolicy::ConstantTime {
                secret_vregs,
                secret_branch_blocks,
            } => {
                if secret_vregs.contains(&v) {
                    return true;
                }
                let node = &region_tree.nodes[rid.index()];
                node.entry_edges
                    .iter()
                    .chain(node.exit_edges.iter())
                    .any(|(p, s)| {
                        secret_branch_blocks.contains(p) || secret_branch_blocks.contains(s)
                    })
            }
        }
    };

    for (naive_cost, vreg, spill_off) in spilled_ranked {
        naive_linear_scan_spill_cost = naive_linear_scan_spill_cost.saturating_add(naive_cost);
        let mut plan = solve_vreg_region_spill_dp(
            func,
            liveness,
            reg_file,
            &region_tree,
            vreg,
            &all_candidates,
            &region_busy_regs,
            Some(spill_off),
            &ct_policy,
        );

        // If `vreg` stayed completely spilled because every register inside a hot child loop `R`
        // is occupied by a cold live-through outer vreg `v_cold` (zero uses/writes inside `R`),
        // evaluate evicting `v_cold` around `R` (spill at `R` entry, reload at `R` exit) so `vreg`
        // can be hoisted into `v_cold`'s register inside the hot loop!
        if plan.dp_cost == plan.all_spilled_cost && !plan.ct_uniform_enforced {
            let empty_busy: BTreeMap<RegionId, BTreeSet<PhysReg>> = BTreeMap::new();
            let hot_rows = build_vreg_region_dp_rows(
                func,
                liveness,
                &region_tree,
                vreg,
                &all_candidates,
                &empty_busy,
                &ct_policy,
            );
            let mut best_eviction: Option<(u64, RegionId, PhysReg, VReg)> = None;
            for node in region_tree.nodes.iter().skip(1) {
                let hot_row = &hot_rows[node.id.index()];
                if hot_row.uses_cost == 0 || is_ct_protected(vreg, node.id) {
                    continue;
                }
                for &cand_reg in &all_candidates {
                    let Some(owners) = region_reg_owners.get(&(node.id, cand_reg)) else {
                        continue;
                    };
                    if owners.len() != 1 {
                        continue;
                    }
                    let v_cold = owners[0];
                    if split_plans.contains_key(&v_cold)
                        || extra_slot_vregs.contains(&v_cold)
                        || is_ct_protected(v_cold, node.id)
                    {
                        continue;
                    }
                    // Verify `v_cold` is purely live-through `node.id` (zero accesses in `node.id`,
                    // live-in at entry so SpillAtRegionEntry definitely initializes its spill slot).
                    let cold_rows = build_vreg_region_dp_rows(
                        func,
                        liveness,
                        &region_tree,
                        v_cold,
                        &[cand_reg],
                        &empty_busy,
                        &ct_policy,
                    );
                    let cold_row = &cold_rows[node.id.index()];
                    if cold_row.uses_cost != 0
                        || cold_row.is_written_below
                        || !cold_row.is_live_in_at_entry
                    {
                        continue;
                    }
                    let cold_boundary = cold_row.ins_cost.saturating_add(if cold_row.is_live_out_at_exit {
                        cold_row.outs_cost
                    } else {
                        0
                    });
                    let hot_boundary = (if hot_row.is_live_in_at_entry {
                        hot_row.ins_cost
                    } else {
                        0
                    })
                    .saturating_add(if hot_row.is_live_out_at_exit && hot_row.is_written_below {
                        hot_row.outs_cost
                    } else {
                        0
                    });
                    let combined_boundary = cold_boundary.saturating_add(hot_boundary);
                    if combined_boundary < hot_row.uses_cost {
                        let net_saving = hot_row.uses_cost.saturating_sub(combined_boundary);
                        if best_eviction.is_none_or(|(best_sav, _, _, _)| net_saving > best_sav) {
                            best_eviction = Some((net_saving, node.id, cand_reg, v_cold));
                        }
                    }
                }
            }

            if let Some((_saving, evict_rid, evict_reg, v_cold)) = best_eviction {
                // Free `evict_reg` inside `evict_rid` (and mark it busy for `v_cold` inside `evict_rid`
                // so `solve_vreg_region_spill_dp` plans `v_cold`'s SpillAtRegionEntry + ReloadAtRegionExit).
                if let Some(set) = region_busy_regs.get_mut(&evict_rid) {
                    set.remove(&evict_reg);
                }
                region_reg_owners.remove(&(evict_rid, evict_reg));

                let mut cold_busy: BTreeMap<RegionId, BTreeSet<PhysReg>> = BTreeMap::new();
                for n in &region_tree.nodes {
                    cold_busy.insert(n.id, BTreeSet::new());
                }
                if let Some(s) = cold_busy.get_mut(&evict_rid) {
                    s.insert(evict_reg);
                }
                // Placeholder offset `8` is updated cleanly below when `SpillFramePlan` is re-planned.
                let cold_plan = solve_vreg_region_spill_dp(
                    func,
                    liveness,
                    reg_file,
                    &region_tree,
                    v_cold,
                    &[evict_reg],
                    &cold_busy,
                    Some(8),
                    &ct_policy,
                );
                let new_hot_plan = solve_vreg_region_spill_dp(
                    func,
                    liveness,
                    reg_file,
                    &region_tree,
                    vreg,
                    &all_candidates,
                    &region_busy_regs,
                    Some(spill_off),
                    &ct_policy,
                );

                if new_hot_plan.dp_cost.saturating_add(cold_plan.dp_cost) < plan.all_spilled_cost {
                    extra_slot_vregs.insert(v_cold);
                    region_dp_spill_cost = region_dp_spill_cost.saturating_add(cold_plan.dp_cost);
                    hoisted_reloads = hoisted_reloads.saturating_add(cold_plan.hoisted_reloads);
                    sunk_spills = sunk_spills.saturating_add(cold_plan.sunk_spills);
                    split_plans.insert(v_cold, cold_plan);
                    plan = new_hot_plan;
                } else {
                    // Roll back occupancy change if combined DP didn't strictly improve cost.
                    if let Some(set) = region_busy_regs.get_mut(&evict_rid) {
                        set.insert(evict_reg);
                    }
                    region_reg_owners
                        .entry((evict_rid, evict_reg))
                        .or_default()
                        .push(v_cold);
                }
            }
        }

        // Reserve the chosen register in every region where this vreg is held so later
        // spilled vregs cannot collide with it.
        if let Some(reg) = plan.chosen_reg {
            for (&rid, &place) in &plan.region_placements {
                if place == RegionPlacement::HeldInReg(reg) {
                    if let Some(set) = region_busy_regs.get_mut(&rid) {
                        set.insert(reg);
                    }
                    if reg_file.is_callee_saved(reg) {
                        extra_callee_saved.insert(reg);
                    }
                }
            }
        }

        region_dp_spill_cost = region_dp_spill_cost.saturating_add(plan.dp_cost);
        hoisted_reloads = hoisted_reloads.saturating_add(plan.hoisted_reloads);
        sunk_spills = sunk_spills.saturating_add(plan.sunk_spills);
        split_plans.insert(vreg, plan);
    }

    // If any split plan used a callee-saved register not already saved in the prologue OR
    // evicted a cold live-through vreg into a new spill slot, re-plan the SpillFramePlan so
    // `peak_stack_bytes` (`peakStackFn`) and all spill offsets are 100% exact and bounded.
    let mut merged_callee_saved_set: BTreeSet<PhysReg> =
        alloc.frame.callee_saved_regs.iter().copied().collect();
    let before_len = merged_callee_saved_set.len();
    merged_callee_saved_set.extend(extra_callee_saved);
    if merged_callee_saved_set.len() > before_len || !extra_slot_vregs.is_empty() {
        let callee_saved_ordered: Vec<PhysReg> = reg_file
            .callee_saved_pool
            .iter()
            .copied()
            .filter(|r| merged_callee_saved_set.contains(r))
            .collect();
        let mut spilled_vregs: BTreeSet<VReg> = alloc
            .assignments
            .iter()
            .filter_map(|(&v, loc)| matches!(loc, AssignedLoc::Spill(_)).then_some(v))
            .collect();
        spilled_vregs.extend(extra_slot_vregs.iter().copied());
        let spilled_vec: Vec<VReg> = spilled_vregs.into_iter().collect();
        let has_calls = !liveness.call_points.is_empty();
        let updated_frame = plan_spill_frame(
            reg_file,
            callee_saved_ordered,
            &spilled_vec,
            &liveness.intervals,
            has_calls,
        )?;
        for (&vreg, &off) in &updated_frame.vreg_spill_offset {
            if !extra_slot_vregs.contains(&vreg) {
                alloc.assignments.insert(vreg, AssignedLoc::Spill(off));
            }
            if let Some(plan) = split_plans.get_mut(&vreg) {
                if plan.spill_offset.is_some() {
                    plan.spill_offset = Some(off);
                }
                for act in &mut plan.boundary_actions {
                    act.spill_offset = off;
                }
            }
        }
        alloc.frame = updated_frame;
    }

    verify_split_plan_definite_assignment_and_ct(
        func,
        liveness,
        reg_file,
        &region_tree,
        &alloc.frame,
        &split_plans,
        &ct_policy,
    )?;

    Ok(RegionAwareAllocResult {
        alloc,
        region_tree,
        split_plans,
        ct_policy,
        naive_linear_scan_spill_cost,
        region_dp_spill_cost,
        hoisted_reloads,
        sunk_spills,
    })
}

/// Rewrite single-entry / single-exit loop-hoisted split plans from `region_alloc` into
/// explicit loop-local `VReg`s with preheader reload `Copy` and exit store `Copy`, preserving
/// exact `eval_mir_func` semantics and enabling native backend kits to allocate the inner loop
/// live range cleanly in a physical register.
pub fn materialize_loop_hoisted_splits(
    func: &MirFunc,
    region_alloc: &RegionAwareAllocResult,
) -> Result<MirFunc, SharedRaError> {
    let mut out = func.clone();

    for (&vreg, plan) in &region_alloc.split_plans {
        if plan.chosen_reg.is_none() || plan.boundary_actions.is_empty() {
            continue;
        }
        for node in region_alloc.region_tree.nodes.iter().skip(1) {
            if !matches!(
                plan.region_placements.get(&node.id),
                Some(RegionPlacement::HeldInReg(_))
            ) {
                continue;
            }
            let has_entry_reload = plan.boundary_actions.iter().any(|a| {
                a.region == node.id && a.kind == SplitBoundaryActionKind::ReloadAtRegionEntry
            });
            if !has_entry_reload {
                continue;
            }
            // Only rewrite clean single-entry / single-exit loop regions with a dedicated
            // unconditional preheader jump so we never alter CFG semantics or duplicate exits.
            if node.entry_edges.len() != 1 || node.exit_edges.len() != 1 {
                continue;
            }
            let (preheader, header) = node.entry_edges[0];
            let (_exit_src, exit_dst) = node.exit_edges[0];
            if !matches!(
                &out.blocks[preheader.index()].terminator,
                MirTerminator::Jump(edge) if edge.target == header && edge.args.is_empty()
            ) {
                continue;
            }
            if !out.blocks[exit_dst.index()].params.is_empty() {
                continue;
            }
            // Skip if `vreg` is the loop iterator or count metadata register directly.
            if out
                .loops
                .iter()
                .any(|lp| lp.iter_vreg == vreg || lp.count_vreg == vreg)
            {
                continue;
            }
            // Check if any block in the loop uses or defines `vreg`.
            let touched_in_loop = node.subtree_blocks.iter().any(|&bid| {
                let blk = &out.blocks[bid.index()];
                let mut uses = Vec::new();
                for inst in &blk.insts {
                    if inst.def() == Some(vreg) {
                        return true;
                    }
                    uses.clear();
                    inst.uses(&mut uses);
                    if uses.contains(&vreg) {
                        return true;
                    }
                }
                uses.clear();
                blk.terminator.uses(&mut uses);
                uses.contains(&vreg)
            });
            if !touched_in_loop {
                continue;
            }

            let new_id = out.num_vregs;
            let class = out.vreg_classes[vreg.index()];
            out.vreg_classes.push(class);
            out.num_vregs = out.num_vregs.saturating_add(1);
            let local_v = VReg(new_id);

            // Hoist reload into preheader right before entering `header`.
            out.blocks[preheader.index()].insts.push(MirInst::Copy {
                dst: local_v,
                src: vreg,
            });

            // Rewrite all references to `vreg` inside `node.subtree_blocks` to `local_v`.
            for &bid in &node.subtree_blocks {
                let blk = &mut out.blocks[bid.index()];
                for p in &mut blk.params {
                    if *p == vreg {
                        *p = local_v;
                    }
                }
                for inst in &mut blk.insts {
                    rewrite_inst_vreg(inst, vreg, local_v);
                }
                rewrite_term_vreg(&mut blk.terminator, vreg, local_v);
            }

            // Sink spill store at loop exit if the loop writes `vreg`.
            let needs_exit_store = plan.boundary_actions.iter().any(|a| {
                a.region == node.id && a.kind == SplitBoundaryActionKind::SpillAtRegionExit
            });
            if needs_exit_store {
                out.blocks[exit_dst.index()].insts.insert(
                    0,
                    MirInst::Copy {
                        dst: vreg,
                        src: local_v,
                    },
                );
            }
        }
    }

    out.validate()?;
    Ok(out)
}

fn rewrite_inst_vreg(inst: &mut MirInst, from: VReg, to: VReg) {
    let swap = |v: &mut VReg| {
        if *v == from {
            *v = to;
        }
    };
    match inst {
        MirInst::Nop => {}
        MirInst::Const { dst, imm: _ } => swap(dst),
        MirInst::Copy { dst, src } => {
            swap(dst);
            swap(src);
        }
        MirInst::UnaryOp { op: _, dst, src } => {
            swap(dst);
            swap(src);
        }
        MirInst::BinOp {
            op: _,
            dst,
            lhs,
            rhs,
        } => {
            swap(dst);
            swap(lhs);
            swap(rhs);
        }
        MirInst::Load {
            region: _,
            width: _,
            endian: _,
            dst,
            base,
            idx,
        } => {
            swap(dst);
            swap(base);
            swap(idx);
        }
        MirInst::Store {
            region: _,
            width: _,
            endian: _,
            base,
            idx,
            val,
        } => {
            swap(base);
            swap(idx);
            swap(val);
        }
        MirInst::BoundsCheck {
            value,
            limit,
            inclusive: _,
            site_id: _,
        } => {
            swap(value);
            swap(limit);
        }
        MirInst::Call {
            dst,
            callee_idx: _,
            callee_hash: _,
            is_store_world: _,
            args,
        } => {
            swap(dst);
            for a in args {
                swap(a);
            }
        }
    }
}

fn rewrite_term_vreg(term: &mut MirTerminator, from: VReg, to: VReg) {
    let swap = |v: &mut VReg| {
        if *v == from {
            *v = to;
        }
    };
    match term {
        MirTerminator::Jump(edge) => {
            for a in &mut edge.args {
                swap(a);
            }
        }
        MirTerminator::CondBranch {
            cond,
            then_edge,
            else_edge,
        } => {
            swap(cond);
            for a in &mut then_edge.args {
                swap(a);
            }
            for a in &mut else_edge.args {
                swap(a);
            }
        }
        MirTerminator::Return { value } => swap(value),
        MirTerminator::Trap { code: _ } => {}
    }
}
