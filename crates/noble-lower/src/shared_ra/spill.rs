//! Exact Spill-Frame & Callee-Saved Stack Layout Planner (`r[LOWRA-CORE-01]`).
//!
//! Packs spilled virtual registers with disjoint hole-aware `LiveInterval`s into shared
//! 8-byte stack slots, computes exact 16-byte ABI stack alignment across x86-64 SysV,
//! AArch64 AAPCS64, and RISC-V 64 LP64, and reports `peak_stack_bytes` (`peakStackFn`).

use std::collections::BTreeMap;

use serde::Serialize;

use super::kit::{PhysReg, RegFileSpec, TargetIsa};
use super::liveness::LiveInterval;
use super::mir::VReg;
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

    if frame_bytes > MAX_SHARED_RA_FRAME_BYTES {
        return Err(SharedRaError::FrameTooLarge {
            frame_bytes,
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
