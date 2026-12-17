//! AAPCS64 AArch64 (`ARMv8-A`) Backend Kit over `shared_ra` (`r[LOWRA-KITS-01]`).
//!
//! Trait-complete AAPCS64 backend kit ready for Wave-5 Track Q8 (`aarch64-general-regalloc-and-silicon-gate`):
//! - Uses strictly constructor-audited [`A64Inst`] from `noble_isa_lap::aarch64_typed`
//!   (ZERO raw machine bytes, 100% covered by `lap-constructor-audit`).
//! - 16-byte aligned AAPCS64 prologue/epilogue saving/restoring allocated callee-saved
//!   registers (`x19..=x28`) in pairs.
//! - Cycle-safe entry-arg and CFG block-parameter parallel-copy lowering.
//! - Symbolic branch resolution (`B`, `BCond`, `Cbz`, `Cbnz`) and mandatory bidirectional
//!   `decode_stream` + `encode_stream` LAP roundtrip self-check.

use std::collections::BTreeMap;

use noble_isa_lap::aarch64_typed::{
    decode_stream, encode_stream, A64Cond, A64Inst, A64PairMode, A64Reg,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::shared_ra::facts::ElisionReport;
use crate::shared_ra::kit::{
    EmittedLoopOffset, FixedRegOperandRole, FixedRegRequirement, LoweredMachineCode, PhysReg,
    RegFileSpec, TargetBackendKit, TargetIsa,
};
use crate::shared_ra::mir::{
    BlockArgEdge, BlockId, MirBinOp, MirEndian, MirFunc, MirInst, MirMemRegion, MirTerminator,
    MirWidth, VReg,
};
use crate::shared_ra::parallel_copy::{
    resolve_parallel_copies, CopyLoc, ParallelMove, ResolvedMove,
};
use crate::shared_ra::regalloc::{AssignedLoc, RegAllocResult};
use crate::shared_ra::SharedRaError;

/// AAPCS64 AArch64 backend kit for `shared_ra`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Aarch64BackendKit;

const SCRATCH_A: A64Reg = A64Reg::X13;
const SCRATCH_B: A64Reg = A64Reg::X14;
const SCRATCH_C: A64Reg = A64Reg::X15;

const fn phys_from_a64(r: A64Reg) -> PhysReg {
    PhysReg::gpr(r.enc(), r.name_zr())
}

fn a64_from_phys(r: PhysReg) -> Result<A64Reg, SharedRaError> {
    A64Reg::from_enc(r.encoding).map_err(|e| SharedRaError::EncodeFailed {
        isa: TargetIsa::Aarch64,
        detail: format!("invalid AArch64 register encoding {}: {e}", r.encoding),
    })
}

#[derive(Clone, Copy, Debug)]
enum A64SymItem {
    Inst(A64Inst),
    Label(u32),
    Branch(u32),
    BranchCond { cond: A64Cond, target: u32 },
    Cbz { rt: A64Reg, target: u32 },
    Cbnz { rt: A64Reg, target: u32 },
}

struct A64AsmBuilder {
    items: Vec<A64SymItem>,
    next_label: u32,
}

impl A64AsmBuilder {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            next_label: 0,
        }
    }

    fn new_label(&mut self) -> u32 {
        let id = self.next_label;
        self.next_label = self.next_label.saturating_add(1);
        id
    }

    fn bind_label(&mut self, lbl: u32) {
        self.items.push(A64SymItem::Label(lbl));
    }

    fn push(&mut self, inst: A64Inst) {
        self.items.push(A64SymItem::Inst(inst));
    }

    fn branch(&mut self, target: u32) {
        self.items.push(A64SymItem::Branch(target));
    }

    fn bcond(&mut self, cond: A64Cond, target: u32) {
        self.items.push(A64SymItem::BranchCond { cond, target });
    }

    fn cbz(&mut self, rt: A64Reg, target: u32) {
        self.items.push(A64SymItem::Cbz { rt, target });
    }

    fn cbnz(&mut self, rt: A64Reg, target: u32) {
        self.items.push(A64SymItem::Cbnz { rt, target });
    }

    fn finalize(self) -> Result<(Vec<A64Inst>, BTreeMap<u32, usize>), SharedRaError> {
        let mut label_offsets: BTreeMap<u32, usize> = BTreeMap::new();
        let mut byte_pc = 0usize;
        for item in &self.items {
            match *item {
                A64SymItem::Label(lbl) => {
                    if label_offsets.insert(lbl, byte_pc).is_some() {
                        return Err(SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: format!("duplicate AArch64 label {lbl}"),
                        });
                    }
                }
                A64SymItem::Inst(_)
                | A64SymItem::Branch(_)
                | A64SymItem::BranchCond { .. }
                | A64SymItem::Cbz { .. }
                | A64SymItem::Cbnz { .. } => {
                    byte_pc = byte_pc.saturating_add(4);
                }
            }
        }

        let mut insts = Vec::with_capacity(byte_pc / 4);
        let mut pc = 0usize;
        for item in &self.items {
            match *item {
                A64SymItem::Label(_) => {}
                A64SymItem::Inst(inst) => {
                    insts.push(inst);
                    pc += 4;
                }
                A64SymItem::Branch(target) => {
                    let dst = *label_offsets.get(&target).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: format!("undefined AArch64 label {target}"),
                        }
                    })?;
                    let off = i32::try_from(dst as i64 - pc as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: "AArch64 branch offset overflow".to_string(),
                        }
                    })?;
                    insts.push(A64Inst::B { byte_offset: off });
                    pc += 4;
                }
                A64SymItem::BranchCond { cond, target } => {
                    let dst = *label_offsets.get(&target).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: format!("undefined AArch64 label {target}"),
                        }
                    })?;
                    let off = i32::try_from(dst as i64 - pc as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: "AArch64 bcond offset overflow".to_string(),
                        }
                    })?;
                    insts.push(A64Inst::BCond {
                        cond,
                        byte_offset: off,
                    });
                    pc += 4;
                }
                A64SymItem::Cbz { rt, target } => {
                    let dst = *label_offsets.get(&target).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: format!("undefined AArch64 label {target}"),
                        }
                    })?;
                    let off = i32::try_from(dst as i64 - pc as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: "AArch64 cbz offset overflow".to_string(),
                        }
                    })?;
                    insts.push(A64Inst::Cbz {
                        rt,
                        byte_offset: off,
                    });
                    pc += 4;
                }
                A64SymItem::Cbnz { rt, target } => {
                    let dst = *label_offsets.get(&target).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: format!("undefined AArch64 label {target}"),
                        }
                    })?;
                    let off = i32::try_from(dst as i64 - pc as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: "AArch64 cbnz offset overflow".to_string(),
                        }
                    })?;
                    insts.push(A64Inst::Cbnz {
                        rt,
                        byte_offset: off,
                    });
                    pc += 4;
                }
            }
        }
        Ok((insts, label_offsets))
    }
}

fn emit_a64_mov_reg(asm: &mut A64AsmBuilder, dst: A64Reg, src: A64Reg) {
    if dst != src {
        asm.push(A64Inst::OrrReg {
            rd: dst,
            rn: A64Reg::XZR,
            rm: src,
        });
    }
}

fn emit_a64_mov_imm64(asm: &mut A64AsmBuilder, dst: A64Reg, imm: u64) {
    let lo = (imm & 0xffff) as u16;
    asm.push(A64Inst::Movz {
        rd: dst,
        imm16: lo,
        hw: 0,
    });
    for hw in 1u8..4 {
        let chunk = ((imm >> (u32::from(hw) * 16)) & 0xffff) as u16;
        if chunk != 0 {
            asm.push(A64Inst::Movk {
                rd: dst,
                imm16: chunk,
                hw,
            });
        }
    }
}

fn emit_a64_load_loc(
    asm: &mut A64AsmBuilder,
    dst: A64Reg,
    loc: AssignedLoc,
) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            emit_a64_mov_reg(asm, dst, a64_from_phys(p)?);
            Ok(())
        }
        AssignedLoc::Spill(off) => {
            let off16 = u16::try_from(off).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: off as usize,
                max_bytes: 32_760,
            })?;
            asm.push(A64Inst::LdrU64 {
                rt: dst,
                rn: A64Reg::SP,
                byte_offset: off16,
            });
            Ok(())
        }
        AssignedLoc::Const(val) => {
            emit_a64_mov_imm64(asm, dst, val);
            Ok(())
        }
        AssignedLoc::Dead => {
            asm.push(A64Inst::Movz {
                rd: dst,
                imm16: 0,
                hw: 0,
            });
            Ok(())
        }
    }
}

fn emit_a64_store_loc(
    asm: &mut A64AsmBuilder,
    src: A64Reg,
    loc: AssignedLoc,
) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            emit_a64_mov_reg(asm, a64_from_phys(p)?, src);
            Ok(())
        }
        AssignedLoc::Spill(off) => {
            let off16 = u16::try_from(off).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: off as usize,
                max_bytes: 32_760,
            })?;
            asm.push(A64Inst::StrU64 {
                rt: src,
                rn: A64Reg::SP,
                byte_offset: off16,
            });
            Ok(())
        }
        AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
    }
}

fn emit_a64_copy_move(
    asm: &mut A64AsmBuilder,
    dst: CopyLoc,
    src: CopyLoc,
) -> Result<(), SharedRaError> {
    if dst == src {
        return Ok(());
    }
    match (dst, src) {
        (CopyLoc::Reg(d), CopyLoc::Reg(s)) => {
            emit_a64_mov_reg(asm, a64_from_phys(d)?, a64_from_phys(s)?);
            Ok(())
        }
        (CopyLoc::Reg(d), CopyLoc::Spill(off)) => {
            emit_a64_load_loc(asm, a64_from_phys(d)?, AssignedLoc::Spill(off))
        }
        (CopyLoc::Reg(d), CopyLoc::Const(val)) => {
            emit_a64_mov_imm64(asm, a64_from_phys(d)?, val);
            Ok(())
        }
        (CopyLoc::Spill(off), CopyLoc::Reg(s)) => {
            emit_a64_store_loc(asm, a64_from_phys(s)?, AssignedLoc::Spill(off))
        }
        (CopyLoc::Spill(dst_off), CopyLoc::Spill(src_off)) => {
            emit_a64_load_loc(asm, SCRATCH_C, AssignedLoc::Spill(src_off))?;
            emit_a64_store_loc(asm, SCRATCH_C, AssignedLoc::Spill(dst_off))
        }
        (CopyLoc::Spill(dst_off), CopyLoc::Const(val)) => {
            emit_a64_mov_imm64(asm, SCRATCH_C, val);
            emit_a64_store_loc(asm, SCRATCH_C, AssignedLoc::Spill(dst_off))
        }
        (CopyLoc::Const(_), _) => Err(SharedRaError::ParallelCopyInvalid {
            code: "E_LOWRA_PARCOPY_CONST_DST",
            detail: "cannot emit AArch64 move into constant location".to_string(),
        }),
    }
}

fn emit_a64_edge_copies(
    asm: &mut A64AsmBuilder,
    func: &MirFunc,
    alloc: &RegAllocResult,
    edge: &BlockArgEdge,
) -> Result<(), SharedRaError> {
    let target_blk = &func.blocks[edge.target.index()];
    if target_blk.params.is_empty() {
        return Ok(());
    }
    let mut moves = Vec::with_capacity(target_blk.params.len());
    for (&param, &arg) in target_blk.params.iter().zip(edge.args.iter()) {
        let dst = match alloc.assignments.get(&param).copied().unwrap_or(AssignedLoc::Dead) {
            AssignedLoc::Reg(p) => CopyLoc::Reg(p),
            AssignedLoc::Spill(off) => CopyLoc::Spill(off),
            AssignedLoc::Const(_) | AssignedLoc::Dead => continue,
        };
        let src = match alloc.assignments.get(&arg).copied().unwrap_or(AssignedLoc::Dead) {
            AssignedLoc::Reg(p) => CopyLoc::Reg(p),
            AssignedLoc::Spill(off) => CopyLoc::Spill(off),
            AssignedLoc::Const(c) => CopyLoc::Const(c),
            AssignedLoc::Dead => CopyLoc::Const(0),
        };
        moves.push(ParallelMove { dst, src });
    }
    let resolved = resolve_parallel_copies(&moves, phys_from_a64(SCRATCH_A))?;
    for step in resolved {
        match step {
            ResolvedMove::Copy { dst, src } => emit_a64_copy_move(asm, dst, src)?,
        }
    }
    Ok(())
}

impl TargetBackendKit for Aarch64BackendKit {
    fn isa(&self) -> TargetIsa {
        TargetIsa::Aarch64
    }

    fn reg_file(&self) -> RegFileSpec {
        RegFileSpec {
            isa: TargetIsa::Aarch64,
            abi_name: "aapcs64",
            pointer_bytes: 8,
            stack_alignment: 16,
            arg_regs: vec![
                phys_from_a64(A64Reg::X0),
                phys_from_a64(A64Reg::X1),
                phys_from_a64(A64Reg::X2),
                phys_from_a64(A64Reg::X3),
                phys_from_a64(A64Reg::X4),
                phys_from_a64(A64Reg::X5),
                phys_from_a64(A64Reg::X6),
                phys_from_a64(A64Reg::X7),
            ],
            ret_reg: phys_from_a64(A64Reg::X0),
            caller_saved_pool: vec![
                phys_from_a64(A64Reg::X0),
                phys_from_a64(A64Reg::X1),
                phys_from_a64(A64Reg::X2),
                phys_from_a64(A64Reg::X3),
                phys_from_a64(A64Reg::X4),
                phys_from_a64(A64Reg::X5),
                phys_from_a64(A64Reg::X6),
                phys_from_a64(A64Reg::X7),
                phys_from_a64(A64Reg::X9),
                phys_from_a64(A64Reg::X10),
                phys_from_a64(A64Reg::X11),
                phys_from_a64(A64Reg::X12),
            ],
            callee_saved_pool: vec![
                phys_from_a64(A64Reg::X19),
                phys_from_a64(A64Reg::X20),
                phys_from_a64(A64Reg::X21),
                phys_from_a64(A64Reg::X22),
                phys_from_a64(A64Reg::X23),
                phys_from_a64(A64Reg::X24),
                phys_from_a64(A64Reg::X25),
                phys_from_a64(A64Reg::X26),
                phys_from_a64(A64Reg::X27),
                phys_from_a64(A64Reg::X28),
            ],
            scratch_regs: vec![
                phys_from_a64(SCRATCH_A),
                phys_from_a64(SCRATCH_B),
                phys_from_a64(SCRATCH_C),
            ],
            frame_pointer: Some(phys_from_a64(A64Reg::FP)),
            stack_pointer: PhysReg::gpr(A64Reg::SP.enc(), "sp"),
            fixed_shift_count_reg: None,
        }
    }

    fn fixed_reg_constraints(&self, inst: &MirInst) -> Vec<FixedRegRequirement> {
        match inst {
            MirInst::Call {
                dst,
                callee_idx: _,
                callee_hash: _,
                is_store_world: _,
                args,
            } => {
                let arg_regs = [
                    A64Reg::X0,
                    A64Reg::X1,
                    A64Reg::X2,
                    A64Reg::X3,
                    A64Reg::X4,
                    A64Reg::X5,
                    A64Reg::X6,
                    A64Reg::X7,
                ];
                let mut reqs = Vec::with_capacity(args.len() + 1);
                for (i, &arg) in args.iter().enumerate() {
                    if let Some(&r) = arg_regs.get(i) {
                        reqs.push(FixedRegRequirement {
                            vreg: arg,
                            role: FixedRegOperandRole::CallArg(i as u8),
                            required_reg: phys_from_a64(r),
                        });
                    }
                }
                reqs.push(FixedRegRequirement {
                    vreg: *dst,
                    role: FixedRegOperandRole::CallRet,
                    required_reg: phys_from_a64(A64Reg::X0),
                });
                reqs
            }
            _ => Vec::new(),
        }
    }

    fn emit_lowered(
        &self,
        func: &MirFunc,
        alloc: &RegAllocResult,
        elision: ElisionReport,
    ) -> Result<LoweredMachineCode, SharedRaError> {
        let reg_file = self.reg_file();
        if func.arity > reg_file.arg_regs.len() {
            return Err(SharedRaError::UnsupportedOp {
                op: "arity",
                detail: format!(
                    "AAPCS64 supports at most {} scalar register args, got {}",
                    reg_file.arg_regs.len(),
                    func.arity
                ),
            });
        }
        if alloc.frame.frame_bytes > 4080 {
            return Err(SharedRaError::FrameTooLarge {
                frame_bytes: alloc.frame.frame_bytes,
                max_bytes: 4080,
            });
        }

        let mut asm = A64AsmBuilder::new();
        let emit_order = func.reachable_rpo();
        let mut block_labels: BTreeMap<BlockId, u32> = BTreeMap::new();
        for &bid in &emit_order {
            block_labels.insert(bid, asm.new_label());
        }
        let epilogue_label = asm.new_label();

        // --- Prologue ---
        if alloc.frame.frame_bytes > 0 {
            asm.push(A64Inst::SubImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12: alloc.frame.frame_bytes as u16,
            });
        }
        let spill_aligned = alloc.frame.raw_spill_bytes.div_ceil(16) * 16;
        let mut save_off = spill_aligned;
        for pair in alloc.frame.callee_saved_regs.chunks(2) {
            let r1 = a64_from_phys(pair[0])?;
            let r2 = if pair.len() == 2 {
                a64_from_phys(pair[1])?
            } else {
                A64Reg::XZR
            };
            asm.push(A64Inst::Stp {
                rt1: r1,
                rt2: r2,
                rn: A64Reg::SP,
                byte_offset: save_off as i16,
                mode: A64PairMode::SignedOffset,
            });
            save_off += 16;
        }
        if alloc.frame.uses_frame_pointer {
            asm.push(A64Inst::Stp {
                rt1: A64Reg::FP,
                rt2: A64Reg::LR,
                rn: A64Reg::SP,
                byte_offset: save_off as i16,
                mode: A64PairMode::SignedOffset,
            });
        }

        // --- Entry parameter parallel-copy (`x0..x7` -> allocated homes) ---
        let mut entry_moves = Vec::with_capacity(func.entry_vregs.len());
        for (idx, &vreg) in func.entry_vregs.iter().enumerate() {
            let dst = match alloc.assignments.get(&vreg).copied().unwrap_or(AssignedLoc::Dead) {
                AssignedLoc::Reg(p) => CopyLoc::Reg(p),
                AssignedLoc::Spill(off) => CopyLoc::Spill(off),
                AssignedLoc::Const(_) | AssignedLoc::Dead => continue,
            };
            entry_moves.push(ParallelMove {
                dst,
                src: CopyLoc::Reg(reg_file.arg_regs[idx]),
            });
        }
        let resolved_entry = resolve_parallel_copies(&entry_moves, phys_from_a64(SCRATCH_A))?;
        for step in resolved_entry {
            match step {
                ResolvedMove::Copy { dst, src } => emit_a64_copy_move(&mut asm, dst, src)?,
            }
        }

        let single_ret_vreg = emit_order.iter().all(|b| {
            !matches!(
                func.blocks[b.index()].terminator,
                MirTerminator::Return { value } if value != func.ret_vreg
            )
        });

        // --- Emit blocks ---
        for (pos_idx, &bid) in emit_order.iter().enumerate() {
            let blk = &func.blocks[bid.index()];
            let next_block = emit_order.get(pos_idx + 1).copied();
            asm.bind_label(block_labels[&bid]);

            for inst in &blk.insts {
                self.emit_inst(&mut asm, alloc, inst)?;
            }

            match &blk.terminator {
                MirTerminator::Jump(edge) => {
                    emit_a64_edge_copies(&mut asm, func, alloc, edge)?;
                    if next_block != Some(edge.target) {
                        asm.branch(block_labels[&edge.target]);
                    }
                }
                MirTerminator::CondBranch {
                    cond,
                    then_edge,
                    else_edge,
                } => {
                    let cond_loc = alloc.assignments.get(cond).copied().unwrap_or(AssignedLoc::Dead);
                    let cond_reg = match cond_loc {
                        AssignedLoc::Reg(p) => a64_from_phys(p)?,
                        other => {
                            emit_a64_load_loc(&mut asm, SCRATCH_A, other)?;
                            SCRATCH_A
                        }
                    };
                    let then_has_copies = !func.blocks[then_edge.target.index()].params.is_empty();
                    let else_has_copies = !func.blocks[else_edge.target.index()].params.is_empty();
                    if !then_has_copies && !else_has_copies {
                        if next_block == Some(then_edge.target) {
                            asm.cbz(cond_reg, block_labels[&else_edge.target]);
                        } else if next_block == Some(else_edge.target) {
                            asm.cbnz(cond_reg, block_labels[&then_edge.target]);
                        } else {
                            asm.cbnz(cond_reg, block_labels[&then_edge.target]);
                            asm.branch(block_labels[&else_edge.target]);
                        }
                    } else {
                        let else_tramp = asm.new_label();
                        asm.cbz(cond_reg, else_tramp);
                        emit_a64_edge_copies(&mut asm, func, alloc, then_edge)?;
                        asm.branch(block_labels[&then_edge.target]);
                        asm.bind_label(else_tramp);
                        emit_a64_edge_copies(&mut asm, func, alloc, else_edge)?;
                        if next_block != Some(else_edge.target) {
                            asm.branch(block_labels[&else_edge.target]);
                        }
                    }
                }
                MirTerminator::Return { value } => {
                    if !single_ret_vreg {
                        let loc = alloc.assignments.get(value).copied().unwrap_or(AssignedLoc::Dead);
                        emit_a64_load_loc(&mut asm, A64Reg::X0, loc)?;
                    }
                    if next_block.is_some() {
                        asm.branch(epilogue_label);
                    }
                }
                MirTerminator::Trap { code } => {
                    asm.push(A64Inst::Brk {
                        imm16: (*code & 0xffff) as u16,
                    });
                }
            }
        }

        // --- Epilogue ---
        asm.bind_label(epilogue_label);
        if single_ret_vreg {
            let ret_loc = alloc
                .assignments
                .get(&func.ret_vreg)
                .copied()
                .unwrap_or(AssignedLoc::Dead);
            emit_a64_load_loc(&mut asm, A64Reg::X0, ret_loc)?;
        }
        if alloc.frame.uses_frame_pointer {
            asm.push(A64Inst::Ldp {
                rt1: A64Reg::FP,
                rt2: A64Reg::LR,
                rn: A64Reg::SP,
                byte_offset: save_off as i16,
                mode: A64PairMode::SignedOffset,
            });
        }
        let mut restore_off = spill_aligned;
        for pair in alloc.frame.callee_saved_regs.chunks(2) {
            let r1 = a64_from_phys(pair[0])?;
            let r2 = if pair.len() == 2 {
                a64_from_phys(pair[1])?
            } else {
                A64Reg::XZR
            };
            asm.push(A64Inst::Ldp {
                rt1: r1,
                rt2: r2,
                rn: A64Reg::SP,
                byte_offset: restore_off as i16,
                mode: A64PairMode::SignedOffset,
            });
            restore_off += 16;
        }
        if alloc.frame.frame_bytes > 0 {
            asm.push(A64Inst::AddImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12: alloc.frame.frame_bytes as u16,
            });
        }
        asm.push(A64Inst::Ret { rn: A64Reg::LR });

        let (insts, label_offsets) = asm.finalize()?;
        let text_bytes = encode_stream(&insts).map_err(|e| SharedRaError::EncodeFailed {
            isa: TargetIsa::Aarch64,
            detail: format!("AArch64 encode_stream failed: {e}"),
        })?;
        let inst_count = self.verify_encoded_roundtrip(&text_bytes)?;

        let epilogue_offset = label_offsets.get(&epilogue_label).copied().unwrap_or(0);
        let mut loop_offsets = Vec::with_capacity(func.loops.len());
        for lp in &func.loops {
            let head_offset = block_labels
                .get(&lp.header_block)
                .and_then(|l| label_offsets.get(l))
                .copied()
                .unwrap_or(0);
            let exit_offset = block_labels
                .get(&lp.exit_block)
                .and_then(|l| label_offsets.get(l))
                .copied()
                .unwrap_or(0);
            loop_offsets.push(EmittedLoopOffset {
                ordinal: lp.ordinal,
                head_offset,
                exit_offset,
                iter_slot: lp.iter_slot,
                count_slot: lp.count_slot,
            });
        }

        Ok(LoweredMachineCode {
            isa: TargetIsa::Aarch64,
            abi_name: reg_file.abi_name,
            trust_role: "untrusted_compiler_zero_lean_emission",
            execution_admitted: false,
            fn_name: func.name.clone(),
            ssa_blake3: func.ssa_blake3.clone(),
            text_blake3: hash_pcc_text_bytes(&text_bytes),
            text_bytes,
            inst_count,
            epilogue_offset,
            loop_offsets,
            frame_bytes: alloc.frame.frame_bytes,
            peak_stack_bytes: alloc.frame.peak_stack_bytes,
            saved_callee_regs: alloc
                .frame
                .callee_saved_regs
                .iter()
                .map(|r| r.name.to_string())
                .collect(),
            lap_roundtrip_verified: true,
            elision_report: elision,
            alloc_result: alloc.clone(),
        })
    }

    fn verify_encoded_roundtrip(&self, bytes: &[u8]) -> Result<usize, SharedRaError> {
        let decoded = decode_stream(bytes).map_err(|e| SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::Aarch64,
            detail: format!("AArch64 decode_stream failed: {e}"),
        })?;
        let reencoded = encode_stream(&decoded).map_err(|e| SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::Aarch64,
            detail: format!("AArch64 re-encode failed: {e}"),
        })?;
        if reencoded != bytes {
            return Err(SharedRaError::LapRoundtripFailed {
                isa: TargetIsa::Aarch64,
                detail: "AArch64 re-encoded bytes differ from emitted bytes".to_string(),
            });
        }
        Ok(decoded.len())
    }
}

impl Aarch64BackendKit {
    fn emit_inst(
        &self,
        asm: &mut A64AsmBuilder,
        alloc: &RegAllocResult,
        inst: &MirInst,
    ) -> Result<(), SharedRaError> {
        let loc_of = |v: VReg| -> AssignedLoc {
            alloc.assignments.get(&v).copied().unwrap_or(AssignedLoc::Dead)
        };
        match inst {
            MirInst::Nop => Ok(()),
            MirInst::Const { dst, imm } => {
                let dloc = loc_of(*dst);
                match dloc {
                    AssignedLoc::Reg(p) => {
                        emit_a64_mov_imm64(asm, a64_from_phys(p)?, *imm);
                        Ok(())
                    }
                    AssignedLoc::Spill(off) => {
                        emit_a64_mov_imm64(asm, SCRATCH_A, *imm);
                        emit_a64_store_loc(asm, SCRATCH_A, AssignedLoc::Spill(off))
                    }
                    AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
                }
            }
            MirInst::Copy { dst, src } => {
                let dloc = loc_of(*dst);
                let sloc = loc_of(*src);
                match dloc {
                    AssignedLoc::Reg(p) => emit_a64_load_loc(asm, a64_from_phys(p)?, sloc),
                    AssignedLoc::Spill(off) => {
                        emit_a64_load_loc(asm, SCRATCH_A, sloc)?;
                        emit_a64_store_loc(asm, SCRATCH_A, AssignedLoc::Spill(off))
                    }
                    AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
                }
            }
            MirInst::BinOp { op, dst, lhs, rhs } => {
                let dloc = loc_of(*dst);
                if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                    return Ok(());
                }
                emit_a64_load_loc(asm, SCRATCH_A, loc_of(*lhs))?;
                emit_a64_load_loc(asm, SCRATCH_B, loc_of(*rhs))?;
                match op {
                    MirBinOp::Add => asm.push(A64Inst::AddReg {
                        rd: SCRATCH_A,
                        rn: SCRATCH_A,
                        rm: SCRATCH_B,
                    }),
                    MirBinOp::Sub => asm.push(A64Inst::SubReg {
                        rd: SCRATCH_A,
                        rn: SCRATCH_A,
                        rm: SCRATCH_B,
                    }),
                    MirBinOp::Mul => asm.push(A64Inst::Mul {
                        rd: SCRATCH_A,
                        rn: SCRATCH_A,
                        rm: SCRATCH_B,
                    }),
                    MirBinOp::Band => asm.push(A64Inst::AndReg {
                        rd: SCRATCH_A,
                        rn: SCRATCH_A,
                        rm: SCRATCH_B,
                    }),
                    MirBinOp::Bor => asm.push(A64Inst::OrrReg {
                        rd: SCRATCH_A,
                        rn: SCRATCH_A,
                        rm: SCRATCH_B,
                    }),
                    MirBinOp::Bxor => asm.push(A64Inst::EorReg {
                        rd: SCRATCH_A,
                        rn: SCRATCH_A,
                        rm: SCRATCH_B,
                    }),
                    MirBinOp::Shl => asm.push(A64Inst::LslReg {
                        rd: SCRATCH_A,
                        rn: SCRATCH_A,
                        rm: SCRATCH_B,
                    }),
                    MirBinOp::Shr => asm.push(A64Inst::LsrReg {
                        rd: SCRATCH_A,
                        rn: SCRATCH_A,
                        rm: SCRATCH_B,
                    }),
                    MirBinOp::Eq
                    | MirBinOp::Ne
                    | MirBinOp::Ult
                    | MirBinOp::Ule
                    | MirBinOp::Slt
                    | MirBinOp::Sle => {
                        let cond = match op {
                            MirBinOp::Eq => A64Cond::Eq,
                            MirBinOp::Ne => A64Cond::Ne,
                            MirBinOp::Ult => A64Cond::Lo,
                            MirBinOp::Ule => A64Cond::Ls,
                            MirBinOp::Slt => A64Cond::Lt,
                            MirBinOp::Sle => A64Cond::Le,
                            _ => unreachable!(),
                        };
                        let inv = cond.invert().map_err(|e| SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: format!("invert cond failed: {e}"),
                        })?;
                        asm.push(A64Inst::SubsReg {
                            rd: A64Reg::XZR,
                            rn: SCRATCH_A,
                            rm: SCRATCH_B,
                        });
                        asm.push(A64Inst::Csinc {
                            rd: SCRATCH_A,
                            rn: A64Reg::XZR,
                            rm: A64Reg::XZR,
                            cond: inv,
                        });
                    }
                }
                emit_a64_store_loc(asm, SCRATCH_A, dloc)
            }
            MirInst::Load {
                region,
                width,
                endian,
                dst,
                base,
                idx,
            } => {
                if *region != MirMemRegion::Ram || *endian != MirEndian::Little {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "Load",
                        detail: "AArch64 kit hook supports little-endian Ram loads".to_string(),
                    });
                }
                let dloc = loc_of(*dst);
                if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                    return Ok(());
                }
                emit_a64_load_loc(asm, SCRATCH_A, loc_of(*base))?;
                emit_a64_load_loc(asm, SCRATCH_B, loc_of(*idx))?;
                asm.push(A64Inst::AddReg {
                    rd: SCRATCH_A,
                    rn: SCRATCH_A,
                    rm: SCRATCH_B,
                });
                match width {
                    MirWidth::U8 => asm.push(A64Inst::LdrU8 {
                        rt: SCRATCH_A,
                        rn: SCRATCH_A,
                        byte_offset: 0,
                    }),
                    MirWidth::U16 => asm.push(A64Inst::LdrU16 {
                        rt: SCRATCH_A,
                        rn: SCRATCH_A,
                        byte_offset: 0,
                    }),
                    MirWidth::U32 => asm.push(A64Inst::LdrU32 {
                        rt: SCRATCH_A,
                        rn: SCRATCH_A,
                        byte_offset: 0,
                    }),
                    MirWidth::U64 => asm.push(A64Inst::LdrU64 {
                        rt: SCRATCH_A,
                        rn: SCRATCH_A,
                        byte_offset: 0,
                    }),
                }
                emit_a64_store_loc(asm, SCRATCH_A, dloc)
            }
            MirInst::Store {
                region,
                width,
                endian,
                base,
                idx,
                val,
            } => {
                if *region != MirMemRegion::Ram || *endian != MirEndian::Little {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "Store",
                        detail: "AArch64 kit hook supports little-endian Ram stores".to_string(),
                    });
                }
                emit_a64_load_loc(asm, SCRATCH_A, loc_of(*base))?;
                emit_a64_load_loc(asm, SCRATCH_B, loc_of(*idx))?;
                emit_a64_load_loc(asm, SCRATCH_C, loc_of(*val))?;
                asm.push(A64Inst::AddReg {
                    rd: SCRATCH_A,
                    rn: SCRATCH_A,
                    rm: SCRATCH_B,
                });
                match width {
                    MirWidth::U8 => asm.push(A64Inst::StrU8 {
                        rt: SCRATCH_C,
                        rn: SCRATCH_A,
                        byte_offset: 0,
                    }),
                    MirWidth::U16 => asm.push(A64Inst::StrU16 {
                        rt: SCRATCH_C,
                        rn: SCRATCH_A,
                        byte_offset: 0,
                    }),
                    MirWidth::U32 => asm.push(A64Inst::StrU32 {
                        rt: SCRATCH_C,
                        rn: SCRATCH_A,
                        byte_offset: 0,
                    }),
                    MirWidth::U64 => asm.push(A64Inst::StrU64 {
                        rt: SCRATCH_C,
                        rn: SCRATCH_A,
                        byte_offset: 0,
                    }),
                }
                Ok(())
            }
            MirInst::BoundsCheck {
                value,
                limit,
                inclusive,
                site_id,
            } => {
                emit_a64_load_loc(asm, SCRATCH_A, loc_of(*value))?;
                emit_a64_load_loc(asm, SCRATCH_B, loc_of(*limit))?;
                asm.push(A64Inst::SubsReg {
                    rd: A64Reg::XZR,
                    rn: SCRATCH_A,
                    rm: SCRATCH_B,
                });
                let ok_lbl = asm.new_label();
                asm.bcond(if *inclusive { A64Cond::Ls } else { A64Cond::Lo }, ok_lbl);
                asm.push(A64Inst::Brk {
                    imm16: (*site_id & 0xffff) as u16,
                });
                asm.bind_label(ok_lbl);
                Ok(())
            }
            MirInst::Call { .. } => Err(SharedRaError::UnsupportedOp {
                op: "Call",
                detail: "leaf AArch64 shared_ra kit hook requires linked callee table".to_string(),
            }),
        }
    }
}
