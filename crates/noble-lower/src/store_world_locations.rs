#![forbid(unsafe_code)]
//! Data-only value-location reports for the leaf `StoreWorld` lowerings.
//!
//! A report states, for the exact text image a lowering produced, the parsed
//! source program, where each SSA slot is stored and which slots are live at each
//! emitted scalar loop head and exit. It is untrusted compiler output with ZERO
//! Lean code and ZERO verification claims: `verification/superopt/Generate.lean`
//! turns it into the Lean source term and invariant skeletons, and proofs or the
//! native validator over the decoded image must still establish every fact.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use noble_ssa::nssa_call_ir::CallError;
use noble_ssa::nssa_store_world_ir::{StoreWorldSsaProgram, StoreWorldStmt};

/// Data-only schema identifier for value-location reports.
pub const LOCATIONS_SCHEMA: &str = "noble-store-world-locations/v2";

/// Where one SSA slot is stored for the whole function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SlotLocation {
    /// A general-purpose register.
    Reg { reg: String },
    /// The stack qword at `rbp - rbp_offset`.
    Stack { rbp_offset: u32 },
    /// Folded into immediates; never stored.
    Const { value: u64 },
    /// Consumed inside a fused instruction sequence or address mode; never stored.
    Folded,
    /// Never read.
    Dead,
}

/// One entry of [`LocationReport::slots`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlotLocationEntry {
    pub slot: usize,
    #[serde(flatten)]
    pub location: SlotLocation,
}

/// An emitted scalar `ForLoop` head, where a loop invariant is stated.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoopHeadReport {
    /// Position among the emitted loops in program order.
    pub ordinal: usize,
    /// Byte offset of the head: the `iter < count` test, reached from the loop
    /// entry and from the back edge.
    pub head_offset: usize,
    /// Byte offset of the first instruction after the loop.
    pub exit_offset: usize,
    pub iter_slot: usize,
    pub count_slot: usize,
    /// Slots whose values at the head may still be read.
    pub live_slots: Vec<usize>,
    /// Slots whose values at the exit may still be read.
    pub exit_live_slots: Vec<usize>,
    /// Slots the loop may write, `iter_slot` included.
    pub written_slots: Vec<usize>,
}

/// Untrusted value-location report for one lowered leaf function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LocationReport {
    pub schema: String,
    pub trust_role: String,
    /// `superopt` or `regalloc`.
    pub lowering: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_bytes: usize,
    /// Callee-saved registers in push order.
    pub saved_callee_regs: Vec<String>,
    /// Whether `rbp` is pushed after them and set to `rsp` (a nonempty frame).
    pub frame_pointer: bool,
    pub frame_bytes: usize,
    pub arity: usize,
    pub num_slots: usize,
    pub ret_slot: usize,
    /// Byte offset where the epilogue loads `ret_slot` into `rax`.
    pub epilogue_offset: usize,
    pub slots: Vec<SlotLocationEntry>,
    pub loops: Vec<LoopHeadReport>,
    /// The parsed source body the image was lowered from.
    pub body: StoreWorldStmt,
}

impl Default for LocationReport {
    fn default() -> Self {
        Self {
            schema: String::new(),
            trust_role: String::new(),
            lowering: String::new(),
            fn_name: String::new(),
            ssa_blake3: String::new(),
            raw_text_blake3: String::new(),
            text_bytes: 0,
            saved_callee_regs: Vec::new(),
            frame_pointer: false,
            frame_bytes: 0,
            arity: 0,
            num_slots: 0,
            ret_slot: 0,
            epilogue_offset: 0,
            slots: Vec::new(),
            loops: Vec::new(),
            body: StoreWorldStmt::Nop,
        }
    }
}

/// A scalar loop as a lowering emitted it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct EmittedLoop {
    pub ordinal: usize,
    pub head_offset: usize,
    pub exit_offset: usize,
    pub iter_slot: usize,
    pub count_slot: usize,
}

/// Facts about the finished image that the report repeats.
pub(crate) struct ImageFacts {
    pub lowering: &'static str,
    pub raw_text_blake3: String,
    pub text_bytes: usize,
    pub saved_callee_regs: Vec<String>,
    pub frame_bytes: usize,
    pub epilogue_offset: usize,
}

/// The constant a lowering folded a slot to, if any. Both lowerings emit only
/// the taken branch of an `IfNz` on such a slot.
pub(crate) type ConstFold<'a> = &'a dyn Fn(usize) -> Option<u64>;

/// Never folds: the plain statement-tree view.
pub(crate) fn no_fold(_slot: usize) -> Option<u64> {
    None
}

/// The only branch a lowering emits for `IfNz { cond, .. }`, if it folded `cond`.
fn emitted_branch<'s>(
    cond: usize,
    then_body: &'s StoreWorldStmt,
    else_body: &'s StoreWorldStmt,
    fold: ConstFold<'_>,
) -> Option<&'s StoreWorldStmt> {
    fold(cond).map(|value| if value != 0 { then_body } else { else_body })
}

/// Number of loops a lowering emits for `stmt`.
fn emitted_loops(stmt: &StoreWorldStmt, fold: ConstFold<'_>) -> usize {
    match stmt {
        StoreWorldStmt::ForLoop { body, .. } => emitted_loops(body, fold).saturating_add(1),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => match emitted_branch(*cond, then_body, else_body, fold) {
            Some(taken) => emitted_loops(taken, fold),
            None => emitted_loops(then_body, fold).saturating_add(emitted_loops(else_body, fold)),
        },
        StoreWorldStmt::Pair(a, b) => emitted_loops(a, fold).saturating_add(emitted_loops(b, fold)),
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { .. }
        | StoreWorldStmt::Copy { .. }
        | StoreWorldStmt::BinOp { .. }
        | StoreWorldStmt::Load { .. }
        | StoreWorldStmt::LoadBE { .. }
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::Call { .. }
        | StoreWorldStmt::CallSW { .. }
        | StoreWorldStmt::BreakIf { .. } => 0,
    }
}

/// Slots live at the head of `ForLoop { count_slot, iter_slot, body }` given
/// those live after the loop: the least fixed point over the back edge.
fn loop_head_live(
    body: &StoreWorldStmt,
    count_slot: usize,
    iter_slot: usize,
    live_after: &BTreeSet<usize>,
    fold: ConstFold<'_>,
) -> BTreeSet<usize> {
    let mut head = live_after.clone();
    head.insert(count_slot);
    head.insert(iter_slot);
    loop {
        let body_in = live_before(body, &head, Some(live_after), fold);
        let mut next = head.clone();
        next.extend(body_in);
        if next == head {
            return head;
        }
        head = next;
    }
}

fn live_transfer(
    live_after: &BTreeSet<usize>,
    def: Option<usize>,
    uses: &[usize],
) -> BTreeSet<usize> {
    let mut out = live_after.clone();
    if let Some(d) = def {
        out.remove(&d);
    }
    out.extend(uses.iter().copied());
    out
}

fn stmt_direct_def(stmt: &StoreWorldStmt) -> Option<usize> {
    match stmt {
        StoreWorldStmt::SetConst { dst, .. }
        | StoreWorldStmt::Copy { dst, .. }
        | StoreWorldStmt::BinOp { dst, .. }
        | StoreWorldStmt::Load { dst, .. }
        | StoreWorldStmt::LoadBE { dst, .. }
        | StoreWorldStmt::Call { dst, .. }
        | StoreWorldStmt::CallSW { dst, .. } => Some(*dst),
        StoreWorldStmt::Nop
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::IfNz { .. }
        | StoreWorldStmt::ForLoop { .. }
        | StoreWorldStmt::BreakIf { .. }
        | StoreWorldStmt::Pair(_, _) => None,
    }
}

/// Slots live before `stmt` given those live after it and, inside a loop, those
/// live at the innermost loop's exit (the target of `BreakIf`).
pub(crate) fn live_before(
    stmt: &StoreWorldStmt,
    live_after: &BTreeSet<usize>,
    loop_exit_live: Option<&BTreeSet<usize>>,
    fold: ConstFold<'_>,
) -> BTreeSet<usize> {
    match stmt {
        StoreWorldStmt::Nop => live_after.clone(),
        StoreWorldStmt::SetConst { dst, imm: _ } => live_transfer(live_after, Some(*dst), &[]),
        StoreWorldStmt::Copy { dst, src } => live_transfer(live_after, Some(*dst), &[*src]),
        StoreWorldStmt::BinOp {
            op: _,
            dst,
            lhs,
            rhs,
        } => live_transfer(live_after, Some(*dst), &[*lhs, *rhs]),
        StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst,
            base,
            idx,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst,
            base,
            idx,
        } => live_transfer(live_after, Some(*dst), &[*base, *idx]),
        StoreWorldStmt::Store {
            rc: _,
            width: _,
            base,
            idx,
            val,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base,
            idx,
            val,
        } => live_transfer(live_after, None, &[*base, *idx, *val]),
        StoreWorldStmt::Call {
            dst,
            callee_idx: _,
            callee_hash: _,
            args,
        }
        | StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash: _,
            args,
        } => live_transfer(live_after, Some(*dst), args),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => match emitted_branch(*cond, then_body, else_body, fold) {
            Some(taken) => live_before(taken, live_after, loop_exit_live, fold),
            None => {
                let mut out = live_before(then_body, live_after, loop_exit_live, fold);
                out.extend(live_before(else_body, live_after, loop_exit_live, fold));
                out.insert(*cond);
                out
            }
        },
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            // Before the head, `iter_slot` is set to 0 while `count_slot` is read.
            let mut out = loop_head_live(body, *count_slot, *iter_slot, live_after, fold);
            out.remove(iter_slot);
            out.insert(*count_slot);
            out
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            let mut out = live_after.clone();
            if let Some(exit_live) = loop_exit_live {
                out.extend(exit_live.iter().copied());
            }
            out.insert(*cond_slot);
            out
        }
        StoreWorldStmt::Pair(a, b) => {
            let mid = live_before(b, live_after, loop_exit_live, fold);
            live_before(a, &mid, loop_exit_live, fold)
        }
    }
}

/// Slots `stmt` may write as a lowering emits it.
fn written_slots(stmt: &StoreWorldStmt, fold: ConstFold<'_>, out: &mut BTreeSet<usize>) {
    let mut stack = vec![stmt];
    while let Some(cur) = stack.pop() {
        if let Some(dst) = stmt_direct_def(cur) {
            out.insert(dst);
            continue;
        }
        match cur {
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => match emitted_branch(*cond, then_body, else_body, fold) {
                Some(taken) => stack.push(taken),
                None => {
                    stack.push(else_body);
                    stack.push(then_body);
                }
            },
            StoreWorldStmt::ForLoop {
                iter_slot, body, ..
            } => {
                out.insert(*iter_slot);
                stack.push(body);
            }
            StoreWorldStmt::Pair(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            StoreWorldStmt::Nop
            | StoreWorldStmt::SetConst { .. }
            | StoreWorldStmt::Copy { .. }
            | StoreWorldStmt::BinOp { .. }
            | StoreWorldStmt::Load { .. }
            | StoreWorldStmt::LoadBE { .. }
            | StoreWorldStmt::Store { .. }
            | StoreWorldStmt::StoreBE { .. }
            | StoreWorldStmt::Call { .. }
            | StoreWorldStmt::CallSW { .. }
            | StoreWorldStmt::BreakIf { .. } => {}
        }
    }
}

/// Liveness at one emitted loop head.
#[derive(Clone, Debug, PartialEq, Eq)]
struct HeadLiveness {
    iter_slot: usize,
    count_slot: usize,
    live: BTreeSet<usize>,
    exit_live: BTreeSet<usize>,
    written: BTreeSet<usize>,
}

/// `live_before`, recording each emitted loop's head liveness under its ordinal;
/// `ordinal` is that of the first loop emitted for `stmt`.
fn record_heads(
    stmt: &StoreWorldStmt,
    live_after: &BTreeSet<usize>,
    loop_exit_live: Option<&BTreeSet<usize>>,
    fold: ConstFold<'_>,
    ordinal: usize,
    heads: &mut BTreeMap<usize, HeadLiveness>,
) -> BTreeSet<usize> {
    match stmt {
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => match emitted_branch(*cond, then_body, else_body, fold) {
            Some(taken) => record_heads(taken, live_after, loop_exit_live, fold, ordinal, heads),
            None => {
                let else_ordinal = ordinal.saturating_add(emitted_loops(then_body, fold));
                let mut out =
                    record_heads(then_body, live_after, loop_exit_live, fold, ordinal, heads);
                out.extend(record_heads(
                    else_body,
                    live_after,
                    loop_exit_live,
                    fold,
                    else_ordinal,
                    heads,
                ));
                out.insert(*cond);
                out
            }
        },
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let head = loop_head_live(body, *count_slot, *iter_slot, live_after, fold);
            let _body_in = record_heads(
                body,
                &head,
                Some(live_after),
                fold,
                ordinal.saturating_add(1),
                heads,
            );
            let mut written = BTreeSet::new();
            written.insert(*iter_slot);
            written_slots(body, fold, &mut written);
            heads.insert(
                ordinal,
                HeadLiveness {
                    iter_slot: *iter_slot,
                    count_slot: *count_slot,
                    live: head.clone(),
                    exit_live: live_after.clone(),
                    written,
                },
            );
            let mut out = head;
            out.remove(iter_slot);
            out.insert(*count_slot);
            out
        }
        StoreWorldStmt::Pair(a, b) => {
            let b_ordinal = ordinal.saturating_add(emitted_loops(a, fold));
            let mid = record_heads(b, live_after, loop_exit_live, fold, b_ordinal, heads);
            record_heads(a, &mid, loop_exit_live, fold, ordinal, heads)
        }
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { .. }
        | StoreWorldStmt::Copy { .. }
        | StoreWorldStmt::BinOp { .. }
        | StoreWorldStmt::Load { .. }
        | StoreWorldStmt::LoadBE { .. }
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::Call { .. }
        | StoreWorldStmt::CallSW { .. }
        | StoreWorldStmt::BreakIf { .. } => live_before(stmt, live_after, loop_exit_live, fold),
    }
}

/// Head liveness of every emitted loop of `body`, by ordinal. `ret_slot` is
/// read after the body.
fn head_liveness(
    body: &StoreWorldStmt,
    ret_slot: usize,
    fold: ConstFold<'_>,
) -> BTreeMap<usize, HeadLiveness> {
    let mut exit_live = BTreeSet::new();
    exit_live.insert(ret_slot);
    let mut heads = BTreeMap::new();
    let _entry_live = record_heads(body, &exit_live, None, fold, 0, &mut heads);
    heads
}

/// Build the report for `prog` from a lowering's slot locations and emitted loops.
pub(crate) fn location_report(
    prog: &StoreWorldSsaProgram,
    image: ImageFacts,
    slots: Vec<SlotLocation>,
    loops: &[EmittedLoop],
    fold: ConstFold<'_>,
) -> Result<LocationReport, CallError> {
    let heads = head_liveness(prog.body(), prog.ret_slot(), fold);
    let mut reported = Vec::with_capacity(loops.len());
    for lp in loops {
        let head = heads
            .get(&lp.ordinal)
            .filter(|h| h.iter_slot == lp.iter_slot && h.count_slot == lp.count_slot)
            .ok_or_else(|| {
                CallError::new(
                    "E_LOCATIONS_LOOP_ORDER",
                    format!(
                        "emitted loop {} (iter {}, count {}) does not match the statement tree",
                        lp.ordinal, lp.iter_slot, lp.count_slot
                    ),
                )
            })?;
        reported.push(LoopHeadReport {
            ordinal: lp.ordinal,
            head_offset: lp.head_offset,
            exit_offset: lp.exit_offset,
            iter_slot: lp.iter_slot,
            count_slot: lp.count_slot,
            live_slots: head.live.iter().copied().collect(),
            exit_live_slots: head.exit_live.iter().copied().collect(),
            written_slots: head.written.iter().copied().collect(),
        });
    }
    reported.sort_by_key(|l| l.ordinal);
    Ok(LocationReport {
        schema: LOCATIONS_SCHEMA.to_string(),
        trust_role: "untrusted_compiler_zero_lean_emission".to_string(),
        lowering: image.lowering.to_string(),
        fn_name: prog.fn_name().to_string(),
        ssa_blake3: prog.ssa_blake3().to_string(),
        raw_text_blake3: image.raw_text_blake3,
        text_bytes: image.text_bytes,
        saved_callee_regs: image.saved_callee_regs,
        frame_pointer: image.frame_bytes > 0,
        frame_bytes: image.frame_bytes,
        arity: prog.arity(),
        num_slots: prog.num_slots(),
        ret_slot: prog.ret_slot(),
        epilogue_offset: image.epilogue_offset,
        slots: slots
            .into_iter()
            .enumerate()
            .map(|(slot, location)| SlotLocationEntry { slot, location })
            .collect(),
        loops: reported,
        body: prog.body().clone(),
    })
}
