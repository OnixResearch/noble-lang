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
use super::mir::{MirFunc, VReg};
use super::spill::{plan_spill_frame, SpillFramePlan};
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
        if policy == RegAllocPolicy::OptimizedLeaf && !entry_set.contains(&vreg) {
            if let Some(&val) = liveness.single_def_consts.get(&vreg) {
                assignments.insert(vreg, AssignedLoc::Const(val));
                const_folded_vregs += 1;
                continue;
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
        if let Some(v_idx) = best_victim_idx {
            let victim = active[v_idx];
            let victim_weight = liveness.intervals[&victim.vreg].spill_weight;
            if victim_weight < cur_iv.spill_weight
                || (victim_weight == cur_iv.spill_weight && victim.end > cur_end)
            {
                active.swap_remove(v_idx);
                reg_assigned.remove(&victim.vreg);
                spilled.push(victim.vreg);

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
            spilled.push(cur_vreg);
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
