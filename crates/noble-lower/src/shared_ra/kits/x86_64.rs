//! System V AMD64 Backend Kit over `shared_ra` (`r[LOWRA-KITS-01]`).
//!
//! Emits strictly typed [`RegAllocInst`] instructions through `noble_isa_lap::x86_typed::AsmProgram`
//! (ZERO raw machine bytes, 100% covered by `lap-constructor-audit`), enforces System V AMD64
//! 16-byte stack alignment & callee-saved preservation (`rbx, r12..=r15`), resolves entry-arg
//! and CFG block-parameter parallel copies cycle-safely, and runs bidirectional LAP
//! `decode_stream_regalloc` + `encode_stream` roundtrip verification on every emitted function.

use std::collections::{BTreeMap, BTreeSet};

use noble_isa_lap::x86_typed::{
    decode_stream_regalloc, encode_stream, AluOp, AsmProgram, BranchRelaxPolicy, CondCode,
    DispKind, Gpr, LabelId, MemWidth, RegAllocInst, ShiftOp, SpillDisp, TypedAsmItem,
    TypedAsmProgram, TypedX86Inst,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::shared_ra::facts::ElisionReport;
use crate::shared_ra::kit::{
    apply_resolved_moves, call_fixed_reg_constraints, decode_phys_reg, EmittedLoopOffset,
    FixedRegOperandRole, FixedRegRequirement, LoweredMachineCode, PhysReg, RegFileSpec,
    TargetBackendKit, TargetIsa,
};
use crate::shared_ra::mir::{
    BlockArgEdge, BlockId, MirBinOp, MirBlock, MirEndian, MirFunc, MirInst, MirLoopMeta,
    MirMemRegion, MirTerminator, MirUnaryOp, MirWidth, VReg,
};
use crate::shared_ra::parallel_copy::{
    resolve_parallel_copies, CopyLoc, ParallelMove, ResolvedMove,
};
use crate::shared_ra::regalloc::{AssignedLoc, RegAllocResult};
use crate::shared_ra::spill::MAX_SHARED_RA_FRAME_BYTES;
use crate::shared_ra::SharedRaError;
use crate::store_world_regalloc::{
    emit_mem_load_indexed, emit_mem_store_indexed, emit_mov_imm as sw_emit_mov_imm,
};

/// System V AMD64 x86-64 backend kit for `shared_ra`.
#[derive(Clone, Copy, Debug, Default)]
pub struct X86_64BackendKit;

const SCRATCH_A: Gpr = Gpr::Rax;
const SCRATCH_B: Gpr = Gpr::Rcx;
const SCRATCH_C: Gpr = Gpr::Rdx;

pub(crate) const fn phys_from_gpr(g: Gpr) -> PhysReg {
    PhysReg::gpr(g.enc(), g.name())
}

pub(crate) fn gpr_from_phys(r: PhysReg) -> Result<Gpr, SharedRaError> {
    decode_phys_reg(TargetIsa::X86_64, "x86-64 GPR", r, Gpr::from_enc)
}

pub(crate) fn emit_mov_rr<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    dst: Gpr,
    src: Gpr,
) {
    if dst != src {
        asm.push(I::from(RegAllocInst::MovRR { dst, src }));
    }
}

pub(crate) fn emit_mov_imm<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    dst: Gpr,
    imm: u64,
) {
    let inst = match (imm, u32::try_from(imm), i32::try_from(imm as i64)) {
        (0, _, _) => RegAllocInst::XorSelf32 { dst },
        (_, Ok(imm), _) => RegAllocInst::MovImm32Z { dst, imm },
        (_, _, Ok(imm)) => RegAllocInst::MovImm32S { dst, imm },
        _ => RegAllocInst::MovImm64 { dst, imm },
    };
    asm.push(I::from(inst));
}

fn emit_alu_ri_opt_inc<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    op: AluOp,
    dst: Gpr,
    imm: i32,
    use_inc_reg: bool,
) {
    let inst = if use_inc_reg && op == AluOp::Add && imm == 1 {
        RegAllocInst::IncReg(dst)
    } else if let Ok(imm8) = i8::try_from(imm) {
        RegAllocInst::AluRI8 { op, dst, imm8 }
    } else {
        RegAllocInst::AluRI32 {
            op,
            dst,
            imm32: imm,
        }
    };
    asm.push(I::from(inst));
}

pub(crate) fn emit_cmp_ri<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    lhs: Gpr,
    imm: i32,
) {
    let inst = match i8::try_from(imm) {
        Ok(imm8) => RegAllocInst::CmpRI8 { lhs, imm8 },
        Err(_) => RegAllocInst::CmpRI32 { lhs, imm32: imm },
    };
    asm.push(I::from(inst));
}

fn emit_spill_access<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    off: u32,
    op_label: &str,
    inst_res: Result<RegAllocInst, noble_isa_lap::x86_typed::X86EncodeError>,
) -> Result<(), SharedRaError> {
    let inst = inst_res.map_err(|e| SharedRaError::EncodeFailed {
        isa: TargetIsa::X86_64,
        detail: format!("{op_label} spill offset {off}: {e}"),
    })?;
    asm.push(I::from(inst));
    Ok(())
}

pub(crate) fn emit_load_loc<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    dst: Gpr,
    loc: AssignedLoc,
) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            emit_mov_rr(asm, dst, gpr_from_phys(p)?);
            Ok(())
        }
        AssignedLoc::Spill(off) => emit_spill_access(
            asm,
            off,
            "load",
            RegAllocInst::load_spill_for_offset(dst, off),
        ),
        AssignedLoc::Const(val) => {
            emit_mov_imm(asm, dst, val);
            Ok(())
        }
        AssignedLoc::Dead => {
            asm.push(I::from(RegAllocInst::XorSelf32 { dst }));
            Ok(())
        }
    }
}

pub(crate) fn emit_store_loc<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    src: Gpr,
    loc: AssignedLoc,
) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            emit_mov_rr(asm, gpr_from_phys(p)?, src);
            Ok(())
        }
        AssignedLoc::Spill(off) => emit_spill_access(
            asm,
            off,
            "store",
            RegAllocInst::store_spill_for_offset(off, src),
        ),
        AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
    }
}

pub(crate) fn emit_copy_loc_move<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    dst: CopyLoc,
    src: CopyLoc,
) -> Result<(), SharedRaError> {
    if dst == src {
        return Ok(());
    }
    match (dst, src) {
        (CopyLoc::Reg(d), CopyLoc::Reg(s)) => {
            emit_mov_rr(asm, gpr_from_phys(d)?, gpr_from_phys(s)?);
            Ok(())
        }
        (CopyLoc::Reg(d), CopyLoc::Spill(off)) => {
            let gd = gpr_from_phys(d)?;
            emit_load_loc(asm, gd, AssignedLoc::Spill(off))
        }
        (CopyLoc::Reg(d), CopyLoc::Const(val)) => {
            let gd = gpr_from_phys(d)?;
            emit_mov_imm(asm, gd, val);
            Ok(())
        }
        (CopyLoc::Spill(off), CopyLoc::Reg(s)) => {
            let gs = gpr_from_phys(s)?;
            emit_store_loc(asm, gs, AssignedLoc::Spill(off))
        }
        (CopyLoc::Spill(dst_off), CopyLoc::Spill(src_off)) => {
            // Use SCRATCH_C (`rdx`) for spill-to-spill transfer (parallel-copy cycle breaker uses SCRATCH_A `rax`).
            emit_load_loc(asm, SCRATCH_C, AssignedLoc::Spill(src_off))?;
            emit_store_loc(asm, SCRATCH_C, AssignedLoc::Spill(dst_off))
        }
        (CopyLoc::Spill(dst_off), CopyLoc::Const(val)) => {
            emit_mov_imm(asm, SCRATCH_C, val);
            emit_store_loc(asm, SCRATCH_C, AssignedLoc::Spill(dst_off))
        }
        (CopyLoc::Const(_), _) => Err(SharedRaError::ParallelCopyInvalid {
            code: "E_LOWRA_PARCOPY_CONST_DST",
            detail: "cannot emit move into constant location".to_string(),
        }),
    }
}

pub(super) fn verify_lap_roundtrip<Inst, E1: std::fmt::Display, E2: std::fmt::Display>(
    isa: TargetIsa,
    bytes: &[u8],
    decode_label: &str,
    encode_label: &str,
    mismatch_detail: impl FnOnce(usize, usize) -> String,
    decode: impl FnOnce(&[u8]) -> Result<Vec<Inst>, E1>,
    encode: impl FnOnce(&[Inst]) -> Result<Vec<u8>, E2>,
) -> Result<usize, SharedRaError> {
    let decoded = decode(bytes).map_err(|e| SharedRaError::LapRoundtripFailed {
        isa,
        detail: format!("{decode_label} failed: {e}"),
    })?;
    let reencoded = encode(&decoded).map_err(|e| SharedRaError::LapRoundtripFailed {
        isa,
        detail: format!("{encode_label} failed: {e}"),
    })?;
    if reencoded != bytes {
        return Err(SharedRaError::LapRoundtripFailed {
            isa,
            detail: mismatch_detail(reencoded.len(), bytes.len()),
        });
    }
    Ok(decoded.len())
}

fn assigned_to_dst_copy_loc(loc: AssignedLoc) -> Option<CopyLoc> {
    match loc {
        AssignedLoc::Reg(p) => Some(CopyLoc::Reg(p)),
        AssignedLoc::Spill(off) => Some(CopyLoc::Spill(off)),
        AssignedLoc::Const(_) | AssignedLoc::Dead => None,
    }
}

pub(super) fn assigned_to_src_copy_loc(loc: AssignedLoc) -> CopyLoc {
    match loc {
        AssignedLoc::Reg(p) => CopyLoc::Reg(p),
        AssignedLoc::Spill(off) => CopyLoc::Spill(off),
        AssignedLoc::Const(c) => CopyLoc::Const(c),
        AssignedLoc::Dead => CopyLoc::Const(0),
    }
}

pub(crate) fn emit_resolved_moves<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    moves: Vec<ResolvedMove>,
) -> Result<(), SharedRaError> {
    apply_resolved_moves(moves, |dst, src| emit_copy_loc_move(asm, dst, src))
}

pub(crate) fn emit_jmp_if_not_fallthrough<I: TypedX86Inst>(
    asm: &mut TypedAsmProgram<I>,
    next_block: Option<BlockId>,
    target: BlockId,
    block_labels: &BTreeMap<BlockId, LabelId>,
) {
    if next_block != Some(target) {
        asm.jmp(block_labels[&target]);
    }
}

pub(super) fn resolve_edge_parallel_copies(
    func: &MirFunc,
    alloc: &RegAllocResult,
    edge: &BlockArgEdge,
    scratch: PhysReg,
) -> Result<Vec<ResolvedMove>, SharedRaError> {
    let target_blk = &func.blocks[edge.target.index()];
    if target_blk.params.is_empty() {
        return Ok(Vec::new());
    }
    let lookup = |v: VReg| {
        alloc
            .assignments
            .get(&v)
            .copied()
            .unwrap_or(AssignedLoc::Dead)
    };
    let moves: Vec<ParallelMove> = target_blk
        .params
        .iter()
        .zip(edge.args.iter())
        .filter_map(|(&param, &arg)| {
            let dst = assigned_to_dst_copy_loc(lookup(param))?;
            Some(ParallelMove {
                dst,
                src: assigned_to_src_copy_loc(lookup(arg)),
            })
        })
        .collect();
    resolve_parallel_copies(&moves, scratch)
}

pub(crate) fn emit_edge_parallel_copies<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    func: &MirFunc,
    alloc: &RegAllocResult,
    edge: &BlockArgEdge,
) -> Result<(), SharedRaError> {
    let resolved = resolve_edge_parallel_copies(func, alloc, edge, phys_from_gpr(SCRATCH_A))?;
    emit_resolved_moves(asm, resolved)
}

pub(super) fn unsupported_op(op: &'static str, detail: impl Into<String>) -> SharedRaError {
    SharedRaError::UnsupportedOp {
        op,
        detail: detail.into(),
    }
}

pub(super) fn check_abi_arity(
    func: &MirFunc,
    max_args: usize,
    abi_desc: &str,
) -> Result<(), SharedRaError> {
    if func.arity > max_args {
        return Err(unsupported_op(
            "arity",
            format!(
                "{abi_desc} supports at most {max_args} scalar args, got {}",
                func.arity
            ),
        ));
    }
    Ok(())
}

pub(super) const fn is_non_writable_loc(loc: AssignedLoc) -> bool {
    matches!(loc, AssignedLoc::Dead | AssignedLoc::Const(_))
}

pub(crate) fn build_entry_arg_moves(
    func: &MirFunc,
    alloc: &RegAllocResult,
    arg_regs: &[PhysReg],
) -> Vec<ParallelMove> {
    func.entry_vregs
        .iter()
        .enumerate()
        .filter_map(|(idx, &vreg)| {
            let loc = alloc
                .assignments
                .get(&vreg)
                .copied()
                .unwrap_or(AssignedLoc::Dead);
            let dst = assigned_to_dst_copy_loc(loc)?;
            Some(ParallelMove {
                dst,
                src: CopyLoc::Reg(arg_regs[idx]),
            })
        })
        .collect()
}

pub(super) fn has_single_ret_vreg(func: &MirFunc, emit_order: &[BlockId]) -> bool {
    emit_order.iter().all(|b| {
        !matches!(
            func.blocks[b.index()].terminator,
            MirTerminator::Return { value } if value != func.ret_vreg
        )
    })
}

pub(super) fn collect_loop_offsets<L: Ord>(
    loops: &[MirLoopMeta],
    block_labels: &BTreeMap<BlockId, L>,
    label_offsets: &BTreeMap<L, usize>,
) -> Vec<EmittedLoopOffset> {
    loops
        .iter()
        .map(|lp| {
            let resolve = |bid: BlockId| {
                block_labels
                    .get(&bid)
                    .and_then(|l| label_offsets.get(l))
                    .copied()
                    .unwrap_or(0)
            };
            EmittedLoopOffset {
                ordinal: lp.ordinal,
                head_offset: resolve(lp.header_block),
                exit_offset: resolve(lp.exit_block),
                iter_slot: lp.iter_slot,
                count_slot: lp.count_slot,
            }
        })
        .collect()
}

pub(crate) fn target_reg_or_scratch(dloc: AssignedLoc) -> Result<Gpr, SharedRaError> {
    match dloc {
        AssignedLoc::Reg(p) => gpr_from_phys(p),
        _ => Ok(SCRATCH_A),
    }
}

fn ensure_ram_region(
    region: MirMemRegion,
    op: &'static str,
    detail: &'static str,
) -> Result<(), SharedRaError> {
    if region == MirMemRegion::Ram {
        Ok(())
    } else {
        Err(unsupported_op(op, detail))
    }
}

pub(crate) fn try_emit_alu_const_imm<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    op: MirBinOp,
    alu: AluOp,
    dst: Gpr,
    other_loc: AssignedLoc,
    imm_loc: AssignedLoc,
) -> Result<bool, SharedRaError> {
    try_emit_alu_const_imm_opt_inc(asm, op, alu, dst, other_loc, imm_loc, false)
}

pub(crate) fn try_emit_alu_const_imm_opt_inc<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    op: MirBinOp,
    alu: AluOp,
    dst: Gpr,
    other_loc: AssignedLoc,
    imm_loc: AssignedLoc,
    use_inc_reg: bool,
) -> Result<bool, SharedRaError> {
    if let AssignedLoc::Const(c) = imm_loc {
        if let Ok(imm32) = i32::try_from(c as i64) {
            emit_load_loc(asm, dst, other_loc)?;
            if imm32 != 0 || op == MirBinOp::Band {
                emit_alu_ri_opt_inc(asm, alu, dst, imm32, use_inc_reg);
            }
            return Ok(true);
        }
    }
    Ok(false)
}

pub(crate) fn alu_op_and_commutative(op: MirBinOp) -> (AluOp, bool) {
    match op {
        MirBinOp::Add => (AluOp::Add, true),
        MirBinOp::Sub => (AluOp::Sub, false),
        MirBinOp::Band => (AluOp::Band, true),
        MirBinOp::Bor => (AluOp::Bor, true),
        MirBinOp::Bxor => (AluOp::Bxor, true),
        _ => unreachable!(),
    }
}

pub(crate) fn find_fused_tail_cmp(
    blk: &MirBlock,
    vreg_defs: &BTreeMap<VReg, usize>,
    vreg_uses: &BTreeMap<VReg, usize>,
) -> Option<(usize, MirBinOp, VReg, VReg)> {
    match &blk.terminator {
        MirTerminator::CondBranch { cond, .. }
            if vreg_defs.get(cond).copied().unwrap_or(0) == 1
                && vreg_uses.get(cond).copied().unwrap_or(0) == 1 =>
        {
            blk.insts
                .iter()
                .enumerate()
                .rev()
                .find(|(_, inst)| !matches!(inst, MirInst::Nop))
                .and_then(|(idx, inst)| match *inst {
                    MirInst::BinOp { op, dst, lhs, rhs } if dst == *cond && op.is_comparison() => {
                        Some((idx, op, lhs, rhs))
                    }
                    _ => None,
                })
        }
        _ => None,
    }
}

pub(crate) struct CondBranchEmit<'a> {
    pub(crate) then_edge: &'a BlockArgEdge,
    pub(crate) else_edge: &'a BlockArgEdge,
    pub(crate) cc_true: CondCode,
    pub(crate) cc_false: CondCode,
    pub(crate) next_block: Option<BlockId>,
}

pub(crate) fn emit_cond_branch_edges<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    func: &MirFunc,
    alloc: &RegAllocResult,
    branch: CondBranchEmit<'_>,
    block_labels: &BTreeMap<BlockId, LabelId>,
) -> Result<(), SharedRaError> {
    let CondBranchEmit {
        then_edge,
        else_edge,
        cc_true,
        cc_false,
        next_block,
    } = branch;
    let then_has_copies = !func.blocks[then_edge.target.index()].params.is_empty();
    let else_has_copies = !func.blocks[else_edge.target.index()].params.is_empty();
    if !then_has_copies && !else_has_copies {
        if next_block == Some(then_edge.target) {
            asm.jcc(cc_false, block_labels[&else_edge.target]);
        } else if next_block == Some(else_edge.target) {
            asm.jcc(cc_true, block_labels[&then_edge.target]);
        } else {
            asm.jcc(cc_true, block_labels[&then_edge.target]);
            asm.jmp(block_labels[&else_edge.target]);
        }
    } else {
        let else_tramp = asm.new_label();
        asm.jcc(cc_false, else_tramp);
        emit_edge_parallel_copies(asm, func, alloc, then_edge)?;
        asm.jmp(block_labels[&then_edge.target]);
        asm.bind_label(else_tramp);
        emit_edge_parallel_copies(asm, func, alloc, else_edge)?;
        emit_jmp_if_not_fallthrough(asm, next_block, else_edge.target, block_labels);
    }
    Ok(())
}

pub(crate) fn count_vreg_defs_and_uses(
    func: &MirFunc,
) -> (BTreeMap<VReg, usize>, BTreeMap<VReg, usize>) {
    fn bump(map: &mut BTreeMap<VReg, usize>, vregs: &[VReg]) {
        vregs.iter().for_each(|&v| *map.entry(v).or_insert(0) += 1);
    }
    let mut defs = BTreeMap::new();
    let mut uses = BTreeMap::new();
    bump(&mut defs, &func.entry_vregs);
    bump(&mut uses, &[func.ret_vreg]);
    let mut scratch = Vec::new();
    func.blocks.iter().for_each(|blk| {
        bump(&mut defs, &blk.params);
        blk.insts.iter().for_each(|inst| {
            if let Some(d) = inst.def() {
                bump(&mut defs, &[d]);
            }
            scratch.clear();
            inst.uses(&mut scratch);
            bump(&mut uses, &scratch);
        });
        scratch.clear();
        blk.terminator.uses(&mut scratch);
        bump(&mut uses, &scratch);
    });
    (defs, uses)
}

pub(crate) fn try_emit_ram_load_disp<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    width: MirWidth,
    endian: MirEndian,
    target: Gpr,
    br: Gpr,
    idx_loc: AssignedLoc,
    dloc: AssignedLoc,
) -> Result<bool, SharedRaError> {
    if let AssignedLoc::Const(c) = idx_loc {
        if let Ok(disp) = i32::try_from(c as i64) {
            asm.push(I::from(RegAllocInst::LoadMemDisp {
                width: mir_width_to_mem_width(width),
                dst: target,
                base: br,
                disp: DispKind::shortest_for_base(br, disp),
            }));
            if endian == MirEndian::Big {
                emit_bswap(asm, width, target);
            }
            emit_store_loc(asm, target, dloc)?;
            return Ok(true);
        }
    }
    Ok(false)
}

pub(crate) fn try_emit_ram_store_disp<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    width: MirWidth,
    br: Gpr,
    vr: Gpr,
    idx_loc: AssignedLoc,
) -> bool {
    if let AssignedLoc::Const(c) = idx_loc {
        if let Ok(disp) = i32::try_from(c as i64) {
            asm.push(I::from(RegAllocInst::StoreMemDisp {
                width: mir_width_to_mem_width(width),
                base: br,
                disp: DispKind::shortest_for_base(br, disp),
                src: vr,
            }));
            return true;
        }
    }
    false
}

pub(crate) fn emit_bswap<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    width: MirWidth,
    reg: Gpr,
) {
    match width {
        MirWidth::U8 => {}
        MirWidth::U16 => asm.push(I::from(RegAllocInst::Bswap16Reg(reg))),
        MirWidth::U32 => asm.push(I::from(RegAllocInst::Bswap32Reg(reg))),
        MirWidth::U64 => asm.push(I::from(RegAllocInst::Bswap64Reg(reg))),
    }
}

fn emit_cmp_spill_imm_compact<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    off: u32,
    imm: i32,
) -> Result<(), SharedRaError> {
    let disp = SpillDisp::from_offset(off).map_err(|e| SharedRaError::EncodeFailed {
        isa: TargetIsa::X86_64,
        detail: format!("cmp spill offset {off}: {e}"),
    })?;
    let inst = match i8::try_from(imm) {
        Ok(imm8) => RegAllocInst::CmpSpillImm8 { disp, imm8 },
        Err(_) => RegAllocInst::CmpSpillImm32 { disp, imm32: imm },
    };
    asm.push(I::from(inst));
    Ok(())
}

pub(crate) fn materialize_loc<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    loc: AssignedLoc,
    scratch: Gpr,
) -> Result<Gpr, SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => gpr_from_phys(p),
        other => {
            emit_load_loc(asm, scratch, other)?;
            Ok(scratch)
        }
    }
}

pub(crate) fn mir_width_to_mem_width(w: MirWidth) -> MemWidth {
    match w {
        MirWidth::U8 => MemWidth::U8,
        MirWidth::U16 => MemWidth::U16,
        MirWidth::U32 => MemWidth::U32,
        MirWidth::U64 => MemWidth::U64,
    }
}

pub(crate) fn cmp_cc_swapped(op: MirBinOp, swapped: bool) -> CondCode {
    match (op, swapped) {
        (MirBinOp::Eq, _) => CondCode::Eq,
        (MirBinOp::Ne, _) => CondCode::Ne,
        (MirBinOp::Ult, false) => CondCode::Ult,
        (MirBinOp::Ult, true) => CondCode::Ugt,
        (MirBinOp::Ule, false) => CondCode::Ule,
        (MirBinOp::Ule, true) => CondCode::Uge,
        (MirBinOp::Slt, false) => CondCode::Slt,
        (MirBinOp::Slt, true) => CondCode::Sgt,
        (MirBinOp::Sle, false) => CondCode::Sle,
        (MirBinOp::Sle, true) => CondCode::Sge,
        _ => unreachable!(),
    }
}

pub(crate) fn invert_cc(cc: CondCode) -> CondCode {
    match cc {
        CondCode::Eq => CondCode::Ne,
        CondCode::Ne => CondCode::Eq,
        CondCode::Ult => CondCode::Uge,
        CondCode::Uge => CondCode::Ult,
        CondCode::Ule => CondCode::Ugt,
        CondCode::Ugt => CondCode::Ule,
        CondCode::Slt => CondCode::Sge,
        CondCode::Sge => CondCode::Slt,
        CondCode::Sle => CondCode::Sgt,
        CondCode::Sgt => CondCode::Sle,
    }
}

pub(crate) fn emit_cmp_locs_maybe_swap<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    lloc: AssignedLoc,
    rloc: AssignedLoc,
) -> Result<bool, SharedRaError> {
    let reg_imm_pair = match (lloc, rloc) {
        (AssignedLoc::Reg(p), AssignedLoc::Const(c)) => Some((p, c, false)),
        (AssignedLoc::Const(c), AssignedLoc::Reg(p)) => Some((p, c, true)),
        _ => None,
    };
    if let Some((p, c, swapped)) = reg_imm_pair {
        if let Ok(imm) = i32::try_from(c as i64) {
            emit_cmp_ri(asm, gpr_from_phys(p)?, imm);
            return Ok(swapped);
        }
    }
    match (lloc, rloc) {
        (AssignedLoc::Spill(off), AssignedLoc::Const(c)) if i32::try_from(c as i64).is_ok() => {
            emit_cmp_spill_imm_compact(asm, off, (c as i64) as i32)?;
            Ok(false)
        }
        (AssignedLoc::Const(c), AssignedLoc::Spill(off)) if i32::try_from(c as i64).is_ok() => {
            emit_cmp_spill_imm_compact(asm, off, (c as i64) as i32)?;
            Ok(true)
        }
        _ => {
            let lr = materialize_loc(asm, lloc, SCRATCH_A)?;
            match rloc {
                AssignedLoc::Const(c) if i32::try_from(c as i64).is_ok() => {
                    emit_cmp_ri(asm, lr, (c as i64) as i32);
                }
                _ => {
                    let rr = materialize_loc(asm, rloc, SCRATCH_B)?;
                    asm.push(I::from(RegAllocInst::CmpRR { lhs: lr, rhs: rr }));
                }
            }
            Ok(false)
        }
    }
}

fn spill_disp_offset(disp: SpillDisp) -> u32 {
    match disp {
        SpillDisp::Disp8(off) => u32::from(off),
        SpillDisp::Disp32(off) => off,
    }
}

fn load_spill_info(inst: RegAllocInst) -> Option<(Gpr, u32)> {
    match inst {
        RegAllocInst::LoadSpill { dst, disp8 } => Some((dst, u32::from(disp8))),
        RegAllocInst::LoadSpillNeg128 { dst } => Some((dst, 128)),
        RegAllocInst::LoadSpill32 { dst, disp32 } => Some((dst, disp32)),
        _ => None,
    }
}

fn store_spill_info(inst: RegAllocInst) -> Option<(u32, Gpr)> {
    match inst {
        RegAllocInst::StoreSpill { disp8, src } => Some((u32::from(disp8), src)),
        RegAllocInst::StoreSpillNeg128 { src } => Some((128, src)),
        RegAllocInst::StoreSpill32 { disp32, src } => Some((disp32, src)),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct RaInstEffect {
    pub(crate) uses_mask: u16,
    pub(crate) defs_mask: u16,
    pub(crate) reads_flags: bool,
    pub(crate) writes_all_flags: bool,
    pub(crate) pure_elim_ok: bool,
    pub(crate) barrier: bool,
    pub(crate) read_spill: Option<u32>,
    pub(crate) write_spill: Option<u32>,
}

const fn rbit(g: Gpr) -> u16 {
    1u16 << g.enc()
}

pub(crate) fn remap_disp_for_base(base: Gpr, disp: DispKind, base_changed: bool) -> DispKind {
    if base_changed {
        DispKind::shortest_for_base(base, disp_kind_to_i32(disp))
    } else {
        disp
    }
}

pub(crate) fn regalloc_inst_effect(inst: RegAllocInst) -> RaInstEffect {
    let mk = |uses_mask: u16,
              defs_mask: u16,
              reads_flags: bool,
              writes_all_flags: bool,
              pure_elim_ok: bool,
              barrier: bool,
              read_spill: Option<u32>,
              write_spill: Option<u32>| RaInstEffect {
        uses_mask,
        defs_mask,
        reads_flags,
        writes_all_flags,
        pure_elim_ok,
        barrier,
        read_spill,
        write_spill,
    };
    let mk_dst = |uses_mask: u16, dst: Gpr, writes_all_flags: bool| {
        let barrier = dst == Gpr::Rsp || dst == Gpr::Rbp;
        mk(
            uses_mask,
            rbit(dst),
            false,
            writes_all_flags,
            !barrier,
            barrier,
            None,
            None,
        )
    };

    match inst {
        RegAllocInst::PushReg(r) => mk(
            rbit(r) | rbit(Gpr::Rsp),
            rbit(Gpr::Rsp),
            false,
            false,
            false,
            true,
            None,
            None,
        ),
        RegAllocInst::PopReg(r) => mk(
            rbit(Gpr::Rsp),
            rbit(r) | rbit(Gpr::Rsp),
            false,
            false,
            false,
            true,
            None,
            None,
        ),
        RegAllocInst::MovRR { dst, src } => mk_dst(rbit(src), dst, false),
        RegAllocInst::MovImm64 { dst, .. }
        | RegAllocInst::MovImm32Z { dst, .. }
        | RegAllocInst::MovImm32S { dst, .. } => mk_dst(0, dst, false),
        RegAllocInst::XorSelf32 { dst } => mk_dst(0, dst, true),
        RegAllocInst::AluRR { op: _, dst, src } => mk_dst(rbit(dst) | rbit(src), dst, true),
        RegAllocInst::AluRI8 { op: _, dst, .. } | RegAllocInst::AluRI32 { op: _, dst, .. } => {
            mk_dst(rbit(dst), dst, true)
        }
        RegAllocInst::ImulRR { dst, src } => mk(
            rbit(dst) | rbit(src),
            rbit(dst),
            false,
            false,
            true,
            false,
            None,
            None,
        ),
        RegAllocInst::ShiftCl { op: _, dst } => mk(
            rbit(dst) | rbit(Gpr::Rcx),
            rbit(dst),
            false,
            false,
            true,
            false,
            None,
            None,
        ),
        RegAllocInst::ShiftImm8 { op: _, dst, .. }
        | RegAllocInst::ShiftOne { op: _, dst }
        | RegAllocInst::IncReg(dst)
        | RegAllocInst::Bswap16Reg(dst)
        | RegAllocInst::Bswap32Reg(dst)
        | RegAllocInst::Bswap64Reg(dst) => {
            mk(rbit(dst), rbit(dst), false, false, true, false, None, None)
        }
        RegAllocInst::CmpRR { lhs, rhs } => mk(
            rbit(lhs) | rbit(rhs),
            0,
            false,
            true,
            true,
            false,
            None,
            None,
        ),
        RegAllocInst::CmpRI8 { lhs, .. } | RegAllocInst::CmpRI32 { lhs, .. } => {
            mk(rbit(lhs), 0, false, true, true, false, None, None)
        }
        RegAllocInst::TestSelf(r) => mk(rbit(r), 0, false, true, true, false, None, None),
        RegAllocInst::SetccAl(_) => mk(
            rbit(Gpr::Rax),
            rbit(Gpr::Rax),
            true,
            false,
            false,
            false,
            None,
            None,
        ),
        RegAllocInst::MovzxAl { dst } => mk(
            rbit(Gpr::Rax),
            rbit(dst),
            false,
            false,
            true,
            false,
            None,
            None,
        ),
        RegAllocInst::LoadSpill { dst, disp8 } => mk(
            rbit(Gpr::Rbp),
            rbit(dst),
            false,
            false,
            true,
            false,
            Some(u32::from(disp8)),
            None,
        ),
        RegAllocInst::LoadSpillNeg128 { dst } => mk(
            rbit(Gpr::Rbp),
            rbit(dst),
            false,
            false,
            true,
            false,
            Some(128),
            None,
        ),
        RegAllocInst::LoadSpill32 { dst, disp32 } => mk(
            rbit(Gpr::Rbp),
            rbit(dst),
            false,
            false,
            true,
            false,
            Some(disp32),
            None,
        ),
        RegAllocInst::StoreSpill { disp8, src } => mk(
            rbit(Gpr::Rbp) | rbit(src),
            0,
            false,
            false,
            false,
            false,
            None,
            Some(u32::from(disp8)),
        ),
        RegAllocInst::StoreSpillNeg128 { src } => mk(
            rbit(Gpr::Rbp) | rbit(src),
            0,
            false,
            false,
            false,
            false,
            None,
            Some(128),
        ),
        RegAllocInst::StoreSpill32 { disp32, src } => mk(
            rbit(Gpr::Rbp) | rbit(src),
            0,
            false,
            false,
            false,
            false,
            None,
            Some(disp32),
        ),
        RegAllocInst::CmpSpillImm8 { disp, .. } | RegAllocInst::CmpSpillImm32 { disp, .. } => mk(
            rbit(Gpr::Rbp),
            0,
            false,
            true,
            false,
            false,
            Some(spill_disp_offset(disp)),
            None,
        ),
        RegAllocInst::LoadMemIdx { dst, base, idx }
        | RegAllocInst::LoadMemIdxSubForcedRex { dst, base, idx, .. }
        | RegAllocInst::LoadMemIdxSubCompact { dst, base, idx, .. } => mk(
            rbit(base) | rbit(idx),
            rbit(dst),
            false,
            false,
            false,
            false,
            None,
            None,
        ),
        RegAllocInst::LoadMemDisp { dst, base, .. } => mk(
            rbit(base),
            rbit(dst),
            false,
            false,
            false,
            false,
            None,
            None,
        ),
        RegAllocInst::StoreMemIdx { base, idx, src }
        | RegAllocInst::StoreMemIdxSubForcedRex { base, idx, src, .. }
        | RegAllocInst::StoreMemIdxSubCompact { base, idx, src, .. } => mk(
            rbit(base) | rbit(idx) | rbit(src),
            0,
            false,
            false,
            false,
            false,
            None,
            None,
        ),
        RegAllocInst::StoreMemDisp { base, src, .. } => mk(
            rbit(base) | rbit(src),
            0,
            false,
            false,
            false,
            false,
            None,
            None,
        ),
        RegAllocInst::JccRel32 { .. }
        | RegAllocInst::JccRel8 { .. }
        | RegAllocInst::JmpRel32 { .. }
        | RegAllocInst::JmpRel8 { .. }
        | RegAllocInst::CallRel32 { .. }
        | RegAllocInst::Ret
        | RegAllocInst::Int3 => mk(0xFFFF, 0xFFFF, true, false, false, true, None, None),
    }
}

fn disp_kind_to_i32(d: DispKind) -> i32 {
    match d {
        DispKind::Zero => 0,
        DispKind::Disp8(v) => i32::from(v),
        DispKind::Disp32(v) => v,
    }
}

pub(crate) fn forward_copy_gpr(
    r: Gpr,
    reg_vn: &[u32; 16],
    reg_copy_src: &[Option<Gpr>; 16],
) -> (Gpr, bool) {
    if let Some(orig) = reg_copy_src[usize::from(r.enc())] {
        if orig != r
            && orig != Gpr::Rsp
            && orig != Gpr::Rbp
            && reg_vn[usize::from(orig.enc())] == reg_vn[usize::from(r.enc())]
        {
            return (orig, true);
        }
    }
    (r, false)
}

pub(crate) fn forward_regalloc_read_operands(
    mut inst: RegAllocInst,
    reg_vn: &[u32; 16],
    reg_copy_src: &[Option<Gpr>; 16],
) -> (RegAllocInst, bool) {
    let fwd = |r: Gpr| forward_copy_gpr(r, reg_vn, reg_copy_src);
    match &mut inst {
        RegAllocInst::AluRR { src: r, .. }
        | RegAllocInst::ImulRR { src: r, .. }
        | RegAllocInst::CmpRI8 { lhs: r, .. }
        | RegAllocInst::CmpRI32 { lhs: r, .. }
        | RegAllocInst::TestSelf(r)
        | RegAllocInst::StoreSpill { src: r, .. }
        | RegAllocInst::StoreSpillNeg128 { src: r }
        | RegAllocInst::StoreSpill32 { src: r, .. } => {
            let (nr, c) = fwd(*r);
            *r = nr;
            (inst, c)
        }
        RegAllocInst::CmpRR { lhs, rhs } => {
            let (nl, c1) = fwd(*lhs);
            let (nr, c2) = fwd(*rhs);
            *lhs = nl;
            *rhs = nr;
            (inst, c1 || c2)
        }
        RegAllocInst::LoadMemDisp { base, disp, .. } => {
            let (nb, c) = fwd(*base);
            *base = nb;
            *disp = remap_disp_for_base(nb, *disp, c);
            (inst, c)
        }
        RegAllocInst::StoreMemDisp {
            base, disp, src, ..
        } => {
            let (nb, c1) = fwd(*base);
            let (ns, c2) = fwd(*src);
            *base = nb;
            *disp = remap_disp_for_base(nb, *disp, c1);
            *src = ns;
            (inst, c1 || c2)
        }
        _ => (inst, false),
    }
}

/// Shared instruction interface for basic-block value numbering and backward dead-def elimination.
pub(crate) trait PeepholeInst: Copy + TypedX86Inst {
    fn as_base_regalloc(self) -> Option<RegAllocInst>;
    fn from_base_regalloc(inst: RegAllocInst) -> Self;
    fn inst_effect(self) -> RaInstEffect;
    fn forward_read_operands(
        self,
        reg_vn: &[u32; 16],
        reg_copy_src: &[Option<Gpr>; 16],
    ) -> (Self, bool);
}

impl PeepholeInst for RegAllocInst {
    fn as_base_regalloc(self) -> Option<RegAllocInst> {
        Some(self)
    }

    fn from_base_regalloc(inst: RegAllocInst) -> Self {
        inst
    }

    fn inst_effect(self) -> RaInstEffect {
        regalloc_inst_effect(self)
    }

    fn forward_read_operands(
        self,
        reg_vn: &[u32; 16],
        reg_copy_src: &[Option<Gpr>; 16],
    ) -> (Self, bool) {
        let out = forward_regalloc_read_operands(self, reg_vn, reg_copy_src);
        out
    }
}

/// Result of the forward basic-block value-numbering and forwarding pass.
pub(crate) struct ForwardVnResult<I: TypedX86Inst> {
    pub(crate) items: Vec<TypedAsmItem<I>>,
    pub(crate) spills_elided: usize,
    pub(crate) moves_elided: usize,
    pub(crate) changed: bool,
}

/// Forward basic-block value-numbering and spill/const/move forwarding pass shared by
/// `optimize_regalloc_asm` and `store_world_superopt::optimize_superopt_asm`.
pub(crate) fn forward_bb_value_numbering<I: PeepholeInst>(
    items: &[TypedAsmItem<I>],
    pref_gprs: &[Gpr; 14],
) -> ForwardVnResult<I> {
    let mut out: Vec<TypedAsmItem<I>> = Vec::with_capacity(items.len());
    let mut reg_vn: [u32; 16] = [0; 16];
    let mut reg_copy_src: [Option<Gpr>; 16] = [None; 16];
    let mut next_vn: u32 = 0;
    let mut const_vn: BTreeMap<u64, u32> = BTreeMap::new();
    let mut vn_const: BTreeMap<u32, u64> = BTreeMap::new();
    let mut spill_vn: BTreeMap<u32, u32> = BTreeMap::new();
    let mut spills_elided = 0usize;
    let mut moves_elided = 0usize;
    let mut changed = false;

    let reset_bb = |reg_vn: &mut [u32; 16],
                    reg_copy_src: &mut [Option<Gpr>; 16],
                    next_vn: &mut u32,
                    const_vn: &mut BTreeMap<u64, u32>,
                    vn_const: &mut BTreeMap<u32, u64>,
                    spill_vn: &mut BTreeMap<u32, u32>| {
        for (idx, slot) in reg_vn.iter_mut().enumerate() {
            *slot = idx as u32;
        }
        *reg_copy_src = [None; 16];
        *next_vn = 16;
        const_vn.clear();
        vn_const.clear();
        spill_vn.clear();
    };
    reset_bb(
        &mut reg_vn,
        &mut reg_copy_src,
        &mut next_vn,
        &mut const_vn,
        &mut vn_const,
        &mut spill_vn,
    );

    let kill_copy_src = |reg_copy_src: &mut [Option<Gpr>; 16], dst: Gpr| {
        reg_copy_src[usize::from(dst.enc())] = None;
        for slot in reg_copy_src.iter_mut() {
            if *slot == Some(dst) {
                *slot = None;
            }
        }
    };

    let find_reg_with_vn = |reg_vn: &[u32; 16], target_vn: u32| -> Option<Gpr> {
        pref_gprs
            .iter()
            .copied()
            .find(|&g| reg_vn[usize::from(g.enc())] == target_vn)
    };

    for idx in 0..items.len() {
        let item = items[idx];
        match item {
            TypedAsmItem::Label(_)
            | TypedAsmItem::JccLabel { .. }
            | TypedAsmItem::JmpLabel { .. }
            | TypedAsmItem::CallSite { .. } => {
                reset_bb(
                    &mut reg_vn,
                    &mut reg_copy_src,
                    &mut next_vn,
                    &mut const_vn,
                    &mut vn_const,
                    &mut spill_vn,
                );
                out.push(item);
            }
            TypedAsmItem::Inst(raw_inst) => {
                let raw_eff = raw_inst.inst_effect();
                if raw_eff.barrier {
                    reset_bb(
                        &mut reg_vn,
                        &mut reg_copy_src,
                        &mut next_vn,
                        &mut const_vn,
                        &mut vn_const,
                        &mut spill_vn,
                    );
                    out.push(item);
                    continue;
                }

                // 1. Redundant MovRR elimination & alias propagation.
                if let Some(RegAllocInst::MovRR { dst, src }) = raw_inst.as_base_regalloc() {
                    let actual_src = match reg_copy_src[usize::from(src.enc())] {
                        Some(orig)
                            if orig != Gpr::Rsp
                                && orig != Gpr::Rbp
                                && reg_vn[usize::from(orig.enc())]
                                    == reg_vn[usize::from(src.enc())] =>
                        {
                            orig
                        }
                        _ => src,
                    };
                    let s_vn = reg_vn[usize::from(actual_src.enc())];
                    if elide_same_vn(&reg_vn, dst, s_vn, &mut moves_elided, &mut changed) {
                        continue;
                    }
                    if actual_src != src {
                        changed = true;
                    }
                    kill_copy_src(&mut reg_copy_src, dst);
                    reg_vn[usize::from(dst.enc())] = s_vn;
                    reg_copy_src[usize::from(dst.enc())] = Some(actual_src);
                    out.push(TypedAsmItem::Inst(I::from_base_regalloc(
                        RegAllocInst::MovRR {
                            dst,
                            src: actual_src,
                        },
                    )));
                    continue;
                }

                // 2. Redundant constant materialization elimination / 10B movabs -> 3B mov r, r.
                let const_def = match raw_inst.as_base_regalloc() {
                    Some(RegAllocInst::XorSelf32 { dst }) => {
                        let next_reads_flags = items.get(idx + 1).is_some_and(|ni| {
                            matches!(ni, TypedAsmItem::JccLabel { .. })
                                || matches!(
                                    ni,
                                    TypedAsmItem::Inst(i) if i.inst_effect().reads_flags
                                )
                        });
                        Some((dst, 0u64, false, !next_reads_flags))
                    }
                    Some(RegAllocInst::MovImm32Z { dst, imm }) => {
                        Some((dst, u64::from(imm), false, true))
                    }
                    Some(RegAllocInst::MovImm32S { dst, imm }) => {
                        Some((dst, (imm as i64) as u64, false, true))
                    }
                    Some(RegAllocInst::MovImm64 { dst, imm }) => Some((dst, imm, true, true)),
                    _ => None,
                };
                if let Some((dst, cval, is_mov64, can_elide)) = const_def {
                    let cur_vn = reg_vn[usize::from(dst.enc())];
                    if can_elide && vn_const.get(&cur_vn).copied() == Some(cval) {
                        moves_elided += 1;
                        changed = true;
                        continue;
                    }
                    let c_vn = *const_vn.entry(cval).or_insert_with(|| {
                        let v = next_vn;
                        next_vn += 1;
                        vn_const.insert(v, cval);
                        v
                    });
                    if is_mov64 {
                        if let Some(holder) = find_reg_with_vn(&reg_vn, c_vn) {
                            if holder != dst {
                                kill_copy_src(&mut reg_copy_src, dst);
                                reg_vn[usize::from(dst.enc())] = c_vn;
                                reg_copy_src[usize::from(dst.enc())] = Some(holder);
                                out.push(TypedAsmItem::Inst(I::from_base_regalloc(
                                    RegAllocInst::MovRR { dst, src: holder },
                                )));
                                moves_elided += 1;
                                changed = true;
                                continue;
                            }
                        }
                    }
                    kill_copy_src(&mut reg_copy_src, dst);
                    reg_vn[usize::from(dst.enc())] = c_vn;
                    out.push(item);
                    continue;
                }

                // Forward copy-source operands into read-only slots before processing.
                let (inst, fwd_changed) = raw_inst.forward_read_operands(&reg_vn, &reg_copy_src);
                if fwd_changed {
                    changed = true;
                }
                let eff = inst.inst_effect();

                // 3. Redundant StoreSpill elimination & spill value recording.
                if let Some((off, src)) = inst.as_base_regalloc().and_then(store_spill_info) {
                    let s_vn = reg_vn[usize::from(src.enc())];
                    if spill_vn.get(&off).copied() == Some(s_vn) {
                        spills_elided += 1;
                        changed = true;
                        continue;
                    }
                    spill_vn.insert(off, s_vn);
                    out.push(TypedAsmItem::Inst(inst));
                    continue;
                }

                // 4. Store-to-reload & duplicate-reload forwarding (`LoadSpill` -> nop or `MovRR`).
                if let Some((dst, off)) = inst.as_base_regalloc().and_then(load_spill_info) {
                    if let Some(&s_vn) = spill_vn.get(&off) {
                        if elide_same_vn(&reg_vn, dst, s_vn, &mut spills_elided, &mut changed) {
                            continue;
                        }
                        if let Some(holder) = find_reg_with_vn(&reg_vn, s_vn) {
                            kill_copy_src(&mut reg_copy_src, dst);
                            reg_vn[usize::from(dst.enc())] = s_vn;
                            reg_copy_src[usize::from(dst.enc())] = Some(holder);
                            out.push(TypedAsmItem::Inst(I::from_base_regalloc(
                                RegAllocInst::MovRR { dst, src: holder },
                            )));
                            spills_elided += 1;
                            changed = true;
                            continue;
                        }
                        kill_copy_src(&mut reg_copy_src, dst);
                        reg_vn[usize::from(dst.enc())] = s_vn;
                        out.push(TypedAsmItem::Inst(inst));
                        continue;
                    }
                    let fresh = next_vn;
                    next_vn += 1;
                    kill_copy_src(&mut reg_copy_src, dst);
                    reg_vn[usize::from(dst.enc())] = fresh;
                    spill_vn.insert(off, fresh);
                    out.push(TypedAsmItem::Inst(inst));
                    continue;
                }

                // 5. General instruction: assign fresh value numbers to every defined GPR.
                if eff.defs_mask != 0 {
                    for enc in 0..16u8 {
                        if (eff.defs_mask & (1u16 << enc)) != 0 {
                            if let Ok(g) = Gpr::from_enc(enc) {
                                kill_copy_src(&mut reg_copy_src, g);
                            }
                            reg_vn[usize::from(enc)] = next_vn;
                            next_vn += 1;
                        }
                    }
                }
                out.push(TypedAsmItem::Inst(inst));
            }
        }
    }

    ForwardVnResult {
        items: out,
        spills_elided,
        moves_elided,
        changed,
    }
}

/// Result of the backward basic-block dead-def, dead-spill-store, and flag-liveness pass.
pub(crate) struct BackwardDeadElimResult {
    pub(crate) flags_live_after: Vec<bool>,
    pub(crate) keep: Vec<bool>,
    pub(crate) spills_elided: usize,
    pub(crate) moves_elided: usize,
}

/// Backward basic-block dead-def, dead-spill-store, and flag-liveness pass shared by
/// `optimize_regalloc_asm` and `store_world_superopt::optimize_superopt_asm`.
pub(crate) fn backward_dead_def_elim<I: PeepholeInst>(
    items: &[TypedAsmItem<I>],
) -> BackwardDeadElimResult {
    let mut flags_live_after = vec![true; items.len()];
    let mut keep = vec![true; items.len()];
    let mut spills_elided = 0usize;
    let mut moves_elided = 0usize;
    let mut live_regs: u16 = 0xFFFF;
    let mut flags_live = true;
    let mut dead_spills: BTreeSet<u32> = BTreeSet::new();

    for idx in (0..items.len()).rev() {
        match items[idx] {
            TypedAsmItem::Label(_) | TypedAsmItem::JccLabel { .. } => {
                live_regs = 0xFFFF;
                flags_live = true;
                dead_spills.clear();
            }
            TypedAsmItem::JmpLabel { .. } | TypedAsmItem::CallSite { .. } => {
                live_regs = 0xFFFF;
                flags_live = false;
                dead_spills.clear();
            }
            TypedAsmItem::Inst(inst) => {
                flags_live_after[idx] = flags_live;
                let eff = inst.inst_effect();
                if matches!(inst.as_base_regalloc(), Some(RegAllocInst::Ret)) {
                    // SysV AMD64 return: rax + callee-saved regs + rbp/rsp live; scratch rcx/rdx dead.
                    live_regs = rbit(Gpr::Rax)
                        | rbit(Gpr::Rbx)
                        | rbit(Gpr::Rbp)
                        | rbit(Gpr::Rsp)
                        | rbit(Gpr::R12)
                        | rbit(Gpr::R13)
                        | rbit(Gpr::R14)
                        | rbit(Gpr::R15);
                    flags_live = false;
                    dead_spills.clear();
                    continue;
                }
                if eff.barrier {
                    live_regs = 0xFFFF;
                    flags_live = true;
                    dead_spills.clear();
                    continue;
                }
                if let Some(w_off) = eff.write_spill {
                    if dead_spills.contains(&w_off) {
                        keep[idx] = false;
                        spills_elided += 1;
                        continue;
                    }
                    dead_spills.insert(w_off);
                    live_regs |= eff.uses_mask;
                    continue;
                }
                let defs_dead = (eff.defs_mask & live_regs) == 0;
                let flags_dead = !eff.writes_all_flags || !flags_live;
                if eff.pure_elim_ok && defs_dead && flags_dead {
                    keep[idx] = false;
                    if eff.read_spill.is_some() {
                        spills_elided += 1;
                    } else {
                        moves_elided += 1;
                    }
                    continue;
                }
                if let Some(r_off) = eff.read_spill {
                    dead_spills.remove(&r_off);
                }
                if !matches!(inst.as_base_regalloc(), Some(RegAllocInst::SetccAl(_))) {
                    live_regs &= !eff.defs_mask;
                }
                live_regs |= eff.uses_mask;
                if eff.writes_all_flags {
                    flags_live = false;
                }
                if eff.reads_flags {
                    flags_live = true;
                }
            }
        }
    }

    BackwardDeadElimResult {
        flags_live_after,
        keep,
        spills_elided,
        moves_elided,
    }
}

/// Basic-block value-numbering, store-to-reload forwarding, dead-store/dead-move elimination,
/// `add r, 1 -> inc r`, redundant `test` elision, and fallthrough `jmp` elimination on `AsmProgram`.
fn optimize_regalloc_asm(asm: AsmProgram) -> AsmProgram {
    const REGALLOC_PREF_GPRS: [Gpr; 14] = [
        Gpr::R8,
        Gpr::R9,
        Gpr::R10,
        Gpr::R11,
        Gpr::Rbx,
        Gpr::R12,
        Gpr::R13,
        Gpr::R14,
        Gpr::R15,
        Gpr::Rdi,
        Gpr::Rsi,
        Gpr::Rax,
        Gpr::Rcx,
        Gpr::Rdx,
    ];
    let mut items: Vec<TypedAsmItem<RegAllocInst>> = asm.items().to_vec();

    for _round in 0..3 {
        let mut changed = false;

        // Sub-pass 1: Forward basic-block value numbering & spill/const/move forwarding.
        let forward = forward_bb_value_numbering(&items, &REGALLOC_PREF_GPRS);
        if forward.changed {
            changed = true;
        }
        items = forward.items;

        // Sub-pass 2: Backward dead-def / dead-spill-store / flag-liveness.
        let backward = backward_dead_def_elim(&items);
        if backward.spills_elided > 0 || backward.moves_elided > 0 {
            changed = true;
        }
        let flags_live_after = backward.flags_live_after;
        let keep = backward.keep;

        // Sub-pass 3: Compact `add r, 1 -> inc r`, redundant `test`, and fallthrough `jmp` elision.
        {
            let (compact_items, compact_flags) =
                compact_kept_items(items, &keep, &flags_live_after);
            let mut out: Vec<TypedAsmItem<RegAllocInst>> = Vec::with_capacity(compact_items.len());
            let mut i = 0usize;
            while i < compact_items.len() {
                if is_fallthrough_jmp(&compact_items, i) {
                    changed = true;
                    i += 1;
                    continue;
                }
                if i + 2 < compact_items.len() {
                    if let (
                        TypedAsmItem::Inst(
                            RegAllocInst::AluRR { dst, .. }
                            | RegAllocInst::AluRI8 { dst, .. }
                            | RegAllocInst::AluRI32 { dst, .. },
                        ),
                        TypedAsmItem::Inst(RegAllocInst::TestSelf(tr)),
                        TypedAsmItem::JccLabel {
                            cc: CondCode::Eq | CondCode::Ne,
                            ..
                        },
                    ) = (compact_items[i], compact_items[i + 1], compact_items[i + 2])
                    {
                        if dst == tr {
                            out.push(compact_items[i]);
                            out.push(compact_items[i + 2]);
                            changed = true;
                            i += 3;
                            continue;
                        }
                    }
                }
                if let Some(inc) = try_compact_add1_to_inc(compact_items[i], compact_flags[i]) {
                    out.push(TypedAsmItem::Inst(inc));
                    changed = true;
                    i += 1;
                    continue;
                }
                out.push(compact_items[i]);
                i += 1;
            }
            items = out;
        }

        if !changed {
            break;
        }
    }

    rebuild_typed_asm_program(items)
}

fn elide_same_vn(
    reg_vn: &[u32; 16],
    dst: Gpr,
    s_vn: u32,
    counter: &mut usize,
    changed: &mut bool,
) -> bool {
    if reg_vn[usize::from(dst.enc())] == s_vn {
        *counter += 1;
        *changed = true;
        true
    } else {
        false
    }
}

pub(crate) fn compact_kept_items<I: TypedX86Inst>(
    items: Vec<TypedAsmItem<I>>,
    keep: &[bool],
    flags_live_after: &[bool],
) -> (Vec<TypedAsmItem<I>>, Vec<bool>) {
    let mut compact_items = Vec::with_capacity(items.len());
    let mut compact_flags = Vec::with_capacity(items.len());
    for (i, item) in items.into_iter().enumerate() {
        if keep[i] {
            compact_items.push(item);
            compact_flags.push(flags_live_after[i]);
        }
    }
    (compact_items, compact_flags)
}

pub(crate) fn is_fallthrough_jmp<I: TypedX86Inst + Copy>(
    items: &[TypedAsmItem<I>],
    i: usize,
) -> bool {
    i + 1 < items.len()
        && matches!(
            (items[i], items[i + 1]),
            (TypedAsmItem::JmpLabel { target }, TypedAsmItem::Label(lbl)) if target == lbl
        )
}

pub(crate) fn try_compact_add1_to_inc<I: PeepholeInst>(
    item: TypedAsmItem<I>,
    flags_live: bool,
) -> Option<I> {
    if flags_live {
        return None;
    }
    let TypedAsmItem::Inst(inst) = item else {
        return None;
    };
    let Some(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst,
        imm8: 1,
    }) = inst.as_base_regalloc()
    else {
        return None;
    };
    if dst == Gpr::Rsp || dst == Gpr::Rbp {
        return None;
    }
    Some(I::from_base_regalloc(RegAllocInst::IncReg(dst)))
}

pub(crate) fn rebuild_typed_asm_program<I: TypedX86Inst>(
    items: Vec<TypedAsmItem<I>>,
) -> TypedAsmProgram<I> {
    let mut rebuilt = TypedAsmProgram::new();
    for item in items {
        match item {
            TypedAsmItem::Inst(inst) => rebuilt.push(inst),
            TypedAsmItem::Label(lbl) => rebuilt.bind_label(lbl),
            TypedAsmItem::JccLabel { cc, target } => rebuilt.jcc(cc, target),
            TypedAsmItem::JmpLabel { target } => rebuilt.jmp(target),
            TypedAsmItem::CallSite { .. } => {
                let _ = rebuilt.call_site();
            }
        }
    }
    rebuilt
}

pub(crate) fn emit_stack_adjust<I: TypedX86Inst + From<RegAllocInst>>(
    asm: &mut TypedAsmProgram<I>,
    op: AluOp,
    bytes: usize,
) -> Result<(), SharedRaError> {
    if bytes == 0 {
        return Ok(());
    }
    let inst = if let Ok(imm8) = i8::try_from(bytes) {
        RegAllocInst::AluRI8 {
            op,
            dst: Gpr::Rsp,
            imm8,
        }
    } else if let Ok(imm32) = i32::try_from(bytes) {
        RegAllocInst::AluRI32 {
            op,
            dst: Gpr::Rsp,
            imm32,
        }
    } else {
        return Err(SharedRaError::FrameTooLarge {
            frame_bytes: bytes,
            max_bytes: MAX_SHARED_RA_FRAME_BYTES,
        });
    };
    asm.push(I::from(inst));
    Ok(())
}

impl TargetBackendKit for X86_64BackendKit {
    fn isa(&self) -> TargetIsa {
        TargetIsa::X86_64
    }

    fn reg_file(&self) -> RegFileSpec {
        // Matches `X86_64RegAllocSem.lean` / `store_world_regalloc.rs`:
        // - Arg regs: SysV `rdi, rsi, rdx, rcx` (4-arg StoreWorld ABI) plus `r8, r9` for 5-6 arg MIR
        // - Allocatable caller-saved: `r8, r9, r10, r11`
        // - Allocatable callee-saved: `rbx, r12, r13, r14, r15`
        // - Scratches (disjoint from allocatable pool): `rax, rcx, rdx`
        RegFileSpec {
            isa: TargetIsa::X86_64,
            abi_name: "sysv_amd64",
            pointer_bytes: 8,
            stack_alignment: 16,
            arg_regs: vec![
                phys_from_gpr(Gpr::Rdi),
                phys_from_gpr(Gpr::Rsi),
                phys_from_gpr(Gpr::Rdx),
                phys_from_gpr(Gpr::Rcx),
                phys_from_gpr(Gpr::R8),
                phys_from_gpr(Gpr::R9),
            ],
            ret_reg: phys_from_gpr(Gpr::Rax),
            caller_saved_pool: vec![
                phys_from_gpr(Gpr::R8),
                phys_from_gpr(Gpr::R9),
                phys_from_gpr(Gpr::R10),
                phys_from_gpr(Gpr::R11),
            ],
            callee_saved_pool: vec![
                phys_from_gpr(Gpr::Rbx),
                phys_from_gpr(Gpr::R12),
                phys_from_gpr(Gpr::R13),
                phys_from_gpr(Gpr::R14),
                phys_from_gpr(Gpr::R15),
            ],
            scratch_regs: vec![
                phys_from_gpr(SCRATCH_A),
                phys_from_gpr(SCRATCH_B),
                phys_from_gpr(SCRATCH_C),
            ],
            frame_pointer: Some(phys_from_gpr(Gpr::Rbp)),
            stack_pointer: phys_from_gpr(Gpr::Rsp),
            fixed_shift_count_reg: Some(phys_from_gpr(Gpr::Rcx)),
        }
    }

    fn fixed_reg_constraints(&self, inst: &MirInst) -> Vec<FixedRegRequirement> {
        match inst {
            MirInst::BinOp {
                op: MirBinOp::Shl | MirBinOp::Shr,
                dst: _,
                lhs: _,
                rhs,
            } => vec![FixedRegRequirement {
                vreg: *rhs,
                role: FixedRegOperandRole::ShiftCount,
                required_reg: phys_from_gpr(Gpr::Rcx),
            }],
            MirInst::Call {
                dst,
                callee_idx: _,
                callee_hash: _,
                is_store_world: _,
                args,
            } => {
                let arg_regs = [
                    phys_from_gpr(Gpr::Rdi),
                    phys_from_gpr(Gpr::Rsi),
                    phys_from_gpr(Gpr::Rdx),
                    phys_from_gpr(Gpr::Rcx),
                    phys_from_gpr(Gpr::R8),
                    phys_from_gpr(Gpr::R9),
                ];
                call_fixed_reg_constraints(args, *dst, &arg_regs, phys_from_gpr(Gpr::Rax))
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
        check_abi_arity(func, reg_file.arg_regs.len(), "x86-64 System V AMD64 ABI")?;

        let mut asm = AsmProgram::new();
        let mut block_labels: BTreeMap<BlockId, LabelId> = BTreeMap::new();
        let emit_order = func.reachable_rpo();
        for &bid in &emit_order {
            block_labels.insert(bid, asm.new_label());
        }
        let epilogue_label = asm.new_label();

        // --- Prologue ---
        for &p in &alloc.frame.callee_saved_regs {
            asm.push(RegAllocInst::PushReg(gpr_from_phys(p)?));
        }
        if alloc.frame.uses_frame_pointer {
            asm.push(RegAllocInst::PushReg(Gpr::Rbp));
            asm.push(RegAllocInst::MovRR {
                dst: Gpr::Rbp,
                src: Gpr::Rsp,
            });
        }
        emit_stack_adjust(&mut asm, AluOp::Sub, alloc.frame.frame_bytes)?;

        // --- Entry parameter marshalling (`rdi, rsi, rdx, rcx, r8, r9` -> assigned homes) ---
        // `r8, r9` overlap `caller_saved_pool`, while `SCRATCH_A` (`rax`) is disjoint from all
        // arg and allocatable registers, so parallel-copy resolution breaks any cycle cleanly.
        let entry_moves = build_entry_arg_moves(func, alloc, &reg_file.arg_regs);
        // Entry moves may read `rdx` (arg2) and `rcx` (arg3), while writing to spill slots
        // via `SCRATCH_A` (`rax`). Handle spill writes directly using `gs` (no scratch needed
        // for `Spill <- Reg`!) and resolve with `SCRATCH_A` (`rax`).
        let resolved_entry = resolve_parallel_copies(&entry_moves, phys_from_gpr(SCRATCH_A))?;
        emit_resolved_moves(&mut asm, resolved_entry)?;

        let single_ret_vreg = has_single_ret_vreg(func, &emit_order);

        // Count exact per-VReg defs and uses across `func` to safely fuse single-def/single-use
        // block-tail `Cmp` directly into `CondBranch` (eliminating `setcc + movzx + test`).
        let (vreg_defs, vreg_uses) = count_vreg_defs_and_uses(func);

        // --- Emit blocks in deterministic RPO layout ---
        for (pos_idx, &bid) in emit_order.iter().enumerate() {
            let blk = &func.blocks[bid.index()];
            let next_block = emit_order.get(pos_idx + 1).copied();
            asm.bind_label(block_labels[&bid]);

            // Check if the last non-Nop instruction is a single-def/single-use compare feeding `CondBranch`.
            let fused_tail_cmp = find_fused_tail_cmp(blk, &vreg_defs, &vreg_uses);

            let skip_idx = fused_tail_cmp.map(|(i, _, _, _)| i);
            for (inst_idx, inst) in blk.insts.iter().enumerate() {
                if skip_idx == Some(inst_idx) {
                    continue;
                }
                self.emit_inst(&mut asm, alloc, inst)?;
            }

            match &blk.terminator {
                MirTerminator::Jump(edge) => {
                    emit_edge_parallel_copies(&mut asm, func, alloc, edge)?;
                    emit_jmp_if_not_fallthrough(&mut asm, next_block, edge.target, &block_labels);
                }
                MirTerminator::CondBranch {
                    cond,
                    then_edge,
                    else_edge,
                } => {
                    let (cc_true, cc_false) = if let Some((_, cmp_op, lhs, rhs)) = fused_tail_cmp {
                        let lloc = alloc
                            .assignments
                            .get(&lhs)
                            .copied()
                            .unwrap_or(AssignedLoc::Dead);
                        let rloc = alloc
                            .assignments
                            .get(&rhs)
                            .copied()
                            .unwrap_or(AssignedLoc::Dead);
                        let swapped = emit_cmp_locs_maybe_swap(&mut asm, lloc, rloc)?;
                        let t = cmp_cc_swapped(cmp_op, swapped);
                        (t, invert_cc(t))
                    } else {
                        let cond_loc = alloc
                            .assignments
                            .get(cond)
                            .copied()
                            .unwrap_or(AssignedLoc::Dead);
                        match cond_loc {
                            AssignedLoc::Reg(p) => {
                                asm.push(RegAllocInst::TestSelf(gpr_from_phys(p)?));
                            }
                            other => {
                                emit_load_loc(&mut asm, SCRATCH_A, other)?;
                                asm.push(RegAllocInst::TestSelf(SCRATCH_A));
                            }
                        }
                        (CondCode::Ne, CondCode::Eq)
                    };

                    emit_cond_branch_edges(
                        &mut asm,
                        func,
                        alloc,
                        CondBranchEmit {
                            then_edge,
                            else_edge,
                            cc_true,
                            cc_false,
                            next_block,
                        },
                        &block_labels,
                    )?;
                }
                MirTerminator::Return { value } => {
                    if !single_ret_vreg {
                        let loc = alloc
                            .assignments
                            .get(value)
                            .copied()
                            .unwrap_or(AssignedLoc::Dead);
                        emit_load_loc(&mut asm, Gpr::Rax, loc)?;
                    }
                    if next_block.is_some() {
                        asm.jmp(epilogue_label);
                    }
                }
                MirTerminator::Trap { code: _ } => {
                    asm.push(RegAllocInst::Int3);
                }
            }
        }

        // --- Shared Epilogue ---
        asm.bind_label(epilogue_label);
        if single_ret_vreg {
            let ret_loc = alloc
                .assignments
                .get(&func.ret_vreg)
                .copied()
                .unwrap_or(AssignedLoc::Dead);
            emit_load_loc(&mut asm, Gpr::Rax, ret_loc)?;
        }
        emit_stack_adjust(&mut asm, AluOp::Add, alloc.frame.frame_bytes)?;
        if alloc.frame.uses_frame_pointer {
            asm.push(RegAllocInst::PopReg(Gpr::Rbp));
        }
        for &p in alloc.frame.callee_saved_regs.iter().rev() {
            asm.push(RegAllocInst::PopReg(gpr_from_phys(p)?));
        }
        asm.push(RegAllocInst::Ret);

        // --- Basic-block peephole & spill/move optimization ---
        let asm = optimize_regalloc_asm(asm);

        // --- Layout & Encode via single LAP encoder ---
        let layout = asm
            .compute_layout(BranchRelaxPolicy::RelaxShort)
            .map_err(|e| SharedRaError::EncodeFailed {
                isa: TargetIsa::X86_64,
                detail: format!("layout failed: {e}"),
            })?;
        let encoded = asm
            .encode_with_layout(&layout, &BTreeMap::new())
            .map_err(|e| SharedRaError::EncodeFailed {
                isa: TargetIsa::X86_64,
                detail: format!("encode failed: {e}"),
            })?;

        // --- Mandatory Bidirectional LAP Roundtrip Self-Check ---
        let inst_count = self.verify_encoded_roundtrip(&encoded.bytes)?;

        let epilogue_offset = layout
            .label_offsets
            .get(&epilogue_label)
            .copied()
            .unwrap_or(0);

        let loop_offsets = collect_loop_offsets(&func.loops, &block_labels, &layout.label_offsets);

        let text_blake3 = hash_pcc_text_bytes(&encoded.bytes);
        let saved_callee_regs = alloc
            .frame
            .callee_saved_regs
            .iter()
            .map(|r| r.name.to_string())
            .collect();

        Ok(LoweredMachineCode {
            isa: TargetIsa::X86_64,
            abi_name: reg_file.abi_name,
            trust_role: "untrusted_compiler_zero_lean_emission",
            execution_admitted: false,
            fn_name: func.name.clone(),
            ssa_blake3: func.ssa_blake3.clone(),
            text_bytes: encoded.bytes,
            text_blake3,
            inst_count,
            epilogue_offset,
            loop_offsets,
            frame_bytes: alloc.frame.frame_bytes,
            peak_stack_bytes: alloc.frame.peak_stack_bytes,
            saved_callee_regs,
            lap_roundtrip_verified: true,
            elision_report: elision,
            alloc_result: alloc.clone(),
        })
    }

    fn verify_encoded_roundtrip(&self, bytes: &[u8]) -> Result<usize, SharedRaError> {
        verify_lap_roundtrip(
            TargetIsa::X86_64,
            bytes,
            "decode_stream_regalloc",
            "encode_stream",
            |got, orig| format!("re-encoded byte length {got} != original {orig}"),
            decode_stream_regalloc,
            |insts| encode_stream(insts),
        )
    }
}

impl X86_64BackendKit {
    fn emit_inst(
        &self,
        asm: &mut AsmProgram,
        alloc: &RegAllocResult,
        inst: &MirInst,
    ) -> Result<(), SharedRaError> {
        let loc_of = |v: VReg| -> AssignedLoc {
            alloc
                .assignments
                .get(&v)
                .copied()
                .unwrap_or(AssignedLoc::Dead)
        };

        match inst {
            MirInst::Nop => Ok(()),
            MirInst::Const { dst, imm } => {
                let dloc = loc_of(*dst);
                match dloc {
                    AssignedLoc::Reg(p) => {
                        sw_emit_mov_imm(asm, gpr_from_phys(p)?, *imm);
                        Ok(())
                    }
                    AssignedLoc::Spill(off) => {
                        emit_mov_imm(asm, SCRATCH_A, *imm);
                        emit_store_loc(asm, SCRATCH_A, AssignedLoc::Spill(off))
                    }
                    AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
                }
            }
            MirInst::Copy { dst, src } => {
                let dloc = loc_of(*dst);
                let sloc = loc_of(*src);
                if dloc == sloc {
                    return Ok(());
                }
                match dloc {
                    AssignedLoc::Reg(p) => emit_load_loc(asm, gpr_from_phys(p)?, sloc),
                    AssignedLoc::Spill(off) => match sloc {
                        AssignedLoc::Reg(sp) => {
                            emit_store_loc(asm, gpr_from_phys(sp)?, AssignedLoc::Spill(off))
                        }
                        other => {
                            emit_load_loc(asm, SCRATCH_A, other)?;
                            emit_store_loc(asm, SCRATCH_A, AssignedLoc::Spill(off))
                        }
                    },
                    AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
                }
            }
            MirInst::UnaryOp { op, dst, src } => {
                let dloc = loc_of(*dst);
                if is_non_writable_loc(dloc) {
                    return Ok(());
                }
                let sloc = loc_of(*src);
                let target = target_reg_or_scratch(dloc)?;
                match op {
                    MirUnaryOp::Neg => {
                        let sr = materialize_loc(asm, sloc, SCRATCH_B)?;
                        if sr == target {
                            asm.push(RegAllocInst::MovRR {
                                dst: SCRATCH_B,
                                src: sr,
                            });
                            asm.push(RegAllocInst::XorSelf32 { dst: target });
                            asm.push(RegAllocInst::AluRR {
                                op: AluOp::Sub,
                                dst: target,
                                src: SCRATCH_B,
                            });
                        } else {
                            asm.push(RegAllocInst::XorSelf32 { dst: target });
                            asm.push(RegAllocInst::AluRR {
                                op: AluOp::Sub,
                                dst: target,
                                src: sr,
                            });
                        }
                        emit_store_loc(asm, target, dloc)
                    }
                    MirUnaryOp::BitNot => {
                        emit_load_loc(asm, target, sloc)?;
                        asm.push(RegAllocInst::AluRI8 {
                            op: AluOp::Bxor,
                            dst: target,
                            imm8: -1,
                        });
                        emit_store_loc(asm, target, dloc)
                    }
                    MirUnaryOp::Bswap32 | MirUnaryOp::Bswap64 => {
                        emit_load_loc(asm, target, sloc)?;
                        let inst = if matches!(op, MirUnaryOp::Bswap32) {
                            RegAllocInst::Bswap32Reg(target)
                        } else {
                            RegAllocInst::Bswap64Reg(target)
                        };
                        asm.push(inst);
                        emit_store_loc(asm, target, dloc)
                    }
                }
            }
            MirInst::BinOp { op, dst, lhs, rhs } => {
                let dloc = loc_of(*dst);
                if is_non_writable_loc(dloc) {
                    return Ok(());
                }
                let lloc = loc_of(*lhs);
                let rloc = loc_of(*rhs);

                match op {
                    MirBinOp::Add
                    | MirBinOp::Sub
                    | MirBinOp::Band
                    | MirBinOp::Bor
                    | MirBinOp::Bxor => {
                        let (alu, commutative) = alu_op_and_commutative(*op);

                        // Direct-to-destination emission when `dloc` is a physical register!
                        if let AssignedLoc::Reg(dp) = dloc {
                            let dr = gpr_from_phys(dp)?;
                            if try_emit_alu_const_imm(asm, *op, alu, dr, lloc, rloc)? {
                                return Ok(());
                            }
                            if commutative
                                && try_emit_alu_const_imm(asm, *op, alu, dr, rloc, lloc)?
                            {
                                return Ok(());
                            }
                            if let AssignedLoc::Reg(rp) = rloc {
                                let rr = gpr_from_phys(rp)?;
                                if dr != rr {
                                    emit_load_loc(asm, dr, lloc)?;
                                    asm.push(RegAllocInst::AluRR {
                                        op: alu,
                                        dst: dr,
                                        src: rr,
                                    });
                                    return Ok(());
                                } else if commutative {
                                    let lr = materialize_loc(asm, lloc, SCRATCH_A)?;
                                    asm.push(RegAllocInst::AluRR {
                                        op: alu,
                                        dst: dr,
                                        src: lr,
                                    });
                                    return Ok(());
                                }
                            }
                            if lloc == AssignedLoc::Reg(dp) {
                                let rr = materialize_loc(asm, rloc, SCRATCH_B)?;
                                asm.push(RegAllocInst::AluRR {
                                    op: alu,
                                    dst: dr,
                                    src: rr,
                                });
                                return Ok(());
                            }
                        }

                        if commutative
                            && try_emit_alu_const_imm(asm, *op, alu, SCRATCH_A, rloc, lloc)?
                        {
                            return emit_store_loc(asm, SCRATCH_A, dloc);
                        }

                        if try_emit_alu_const_imm(asm, *op, alu, SCRATCH_A, lloc, rloc)? {
                            return emit_store_loc(asm, SCRATCH_A, dloc);
                        }
                        emit_load_loc(asm, SCRATCH_A, lloc)?;
                        let rr = materialize_loc(asm, rloc, SCRATCH_B)?;
                        asm.push(RegAllocInst::AluRR {
                            op: alu,
                            dst: SCRATCH_A,
                            src: rr,
                        });
                        emit_store_loc(asm, SCRATCH_A, dloc)
                    }
                    MirBinOp::Mul => {
                        if let AssignedLoc::Reg(dp) = dloc {
                            let dr = gpr_from_phys(dp)?;
                            if rloc != AssignedLoc::Reg(dp) {
                                emit_load_loc(asm, dr, lloc)?;
                                let rr = materialize_loc(asm, rloc, SCRATCH_B)?;
                                asm.push(RegAllocInst::ImulRR { dst: dr, src: rr });
                                return Ok(());
                            } else if lloc != AssignedLoc::Reg(dp) {
                                let lr = materialize_loc(asm, lloc, SCRATCH_A)?;
                                asm.push(RegAllocInst::ImulRR { dst: dr, src: lr });
                                return Ok(());
                            } else {
                                asm.push(RegAllocInst::ImulRR { dst: dr, src: dr });
                                return Ok(());
                            }
                        }
                        emit_load_loc(asm, SCRATCH_A, lloc)?;
                        let rr = materialize_loc(asm, rloc, SCRATCH_B)?;
                        asm.push(RegAllocInst::ImulRR {
                            dst: SCRATCH_A,
                            src: rr,
                        });
                        emit_store_loc(asm, SCRATCH_A, dloc)
                    }
                    MirBinOp::Shl | MirBinOp::Shr => {
                        let sop = if *op == MirBinOp::Shl {
                            ShiftOp::Shl
                        } else {
                            ShiftOp::Shr
                        };
                        let target = target_reg_or_scratch(dloc)?;
                        match rloc {
                            AssignedLoc::Const(c) => {
                                emit_load_loc(asm, target, lloc)?;
                                let shamt = (c & 63) as u8;
                                if shamt == 1 {
                                    asm.push(RegAllocInst::ShiftOne {
                                        op: sop,
                                        dst: target,
                                    });
                                } else if shamt != 0 {
                                    asm.push(RegAllocInst::ShiftImm8 {
                                        op: sop,
                                        dst: target,
                                        shamt,
                                    });
                                }
                            }
                            other => {
                                // Load shift count into `rcx` first (disjoint from allocatable pool).
                                emit_load_loc(asm, Gpr::Rcx, other)?;
                                emit_load_loc(asm, target, lloc)?;
                                asm.push(RegAllocInst::ShiftCl {
                                    op: sop,
                                    dst: target,
                                });
                            }
                        }
                        emit_store_loc(asm, target, dloc)
                    }
                    MirBinOp::Rol => {
                        // Portable RegAllocInst lowering: `(x << (k & 63)) | (x >> ((-k) & 63))`.
                        emit_load_loc(asm, SCRATCH_A, lloc)?;
                        match rloc {
                            AssignedLoc::Const(c) => {
                                let k = (c & 63) as u8;
                                if k != 0 {
                                    asm.push(RegAllocInst::MovRR {
                                        dst: SCRATCH_C,
                                        src: SCRATCH_A,
                                    });
                                    asm.push(RegAllocInst::ShiftImm8 {
                                        op: ShiftOp::Shl,
                                        dst: SCRATCH_A,
                                        shamt: k,
                                    });
                                    asm.push(RegAllocInst::ShiftImm8 {
                                        op: ShiftOp::Shr,
                                        dst: SCRATCH_C,
                                        shamt: 64 - k,
                                    });
                                    asm.push(RegAllocInst::AluRR {
                                        op: AluOp::Bor,
                                        dst: SCRATCH_A,
                                        src: SCRATCH_C,
                                    });
                                }
                                emit_store_loc(asm, SCRATCH_A, dloc)
                            }
                            other => {
                                emit_load_loc(asm, Gpr::Rcx, other)?;
                                asm.push(RegAllocInst::MovRR {
                                    dst: SCRATCH_C,
                                    src: SCRATCH_A,
                                });
                                asm.push(RegAllocInst::ShiftCl {
                                    op: ShiftOp::Shl,
                                    dst: SCRATCH_A,
                                });
                                asm.push(RegAllocInst::AluRI8 {
                                    op: AluOp::Band,
                                    dst: Gpr::Rcx,
                                    imm8: 63,
                                });
                                asm.push(RegAllocInst::AluRI8 {
                                    op: AluOp::Bxor,
                                    dst: Gpr::Rcx,
                                    imm8: -1,
                                });
                                asm.push(RegAllocInst::AluRI8 {
                                    op: AluOp::Add,
                                    dst: Gpr::Rcx,
                                    imm8: 1,
                                });
                                asm.push(RegAllocInst::ShiftCl {
                                    op: ShiftOp::Shr,
                                    dst: SCRATCH_C,
                                });
                                asm.push(RegAllocInst::AluRR {
                                    op: AluOp::Bor,
                                    dst: SCRATCH_A,
                                    src: SCRATCH_C,
                                });
                                emit_store_loc(asm, SCRATCH_A, dloc)
                            }
                        }
                    }
                    MirBinOp::Udiv | MirBinOp::Urem => Err(SharedRaError::UnsupportedOp {
                        op: if *op == MirBinOp::Udiv { "Udiv" } else { "Urem" },
                        detail: "non-power-of-two Udiv/Urem requires superopt strength reduction or div lowering".to_string(),
                    }),
                    MirBinOp::Eq
                    | MirBinOp::Ne
                    | MirBinOp::Ult
                    | MirBinOp::Ule
                    | MirBinOp::Slt
                    | MirBinOp::Sle => {
                        let swapped = emit_cmp_locs_maybe_swap(asm, lloc, rloc)?;
                        let cc = cmp_cc_swapped(*op, swapped);
                        let target = target_reg_or_scratch(dloc)?;
                        asm.push(RegAllocInst::SetccAl(cc));
                        asm.push(RegAllocInst::MovzxAl { dst: target });
                        emit_store_loc(asm, target, dloc)
                    }
                }
            }
            MirInst::Load {
                region,
                width,
                endian,
                dst,
                base,
                idx,
            } => {
                ensure_ram_region(
                    *region,
                    "Load(MmioVolatile)",
                    "shared_ra x86-64 kit supports Ram loads only",
                )?;
                let dloc = loc_of(*dst);
                if is_non_writable_loc(dloc) {
                    return Ok(());
                }
                let target = target_reg_or_scratch(dloc)?;
                let br = materialize_loc(asm, loc_of(*base), SCRATCH_C)?;
                let idx_loc = loc_of(*idx);
                if try_emit_ram_load_disp(asm, *width, *endian, target, br, idx_loc, dloc)? {
                    return Ok(());
                }
                let ir = materialize_loc(asm, idx_loc, SCRATCH_B)?;
                emit_mem_load_indexed(asm, mir_width_to_mem_width(*width), target, br, ir);
                if *endian == MirEndian::Big {
                    emit_bswap(asm, *width, target);
                }
                emit_store_loc(asm, target, dloc)
            }
            MirInst::Store {
                region,
                width,
                endian,
                base,
                idx,
                val,
            } => {
                ensure_ram_region(
                    *region,
                    "Store(MmioVolatile)",
                    "shared_ra x86-64 kit supports Ram stores only",
                )?;
                let br = materialize_loc(asm, loc_of(*base), SCRATCH_C)?;
                let vr = if *endian == MirEndian::Big && *width != MirWidth::U8 {
                    emit_load_loc(asm, SCRATCH_A, loc_of(*val))?;
                    emit_bswap(asm, *width, SCRATCH_A);
                    SCRATCH_A
                } else {
                    materialize_loc(asm, loc_of(*val), SCRATCH_A)?
                };
                let idx_loc = loc_of(*idx);
                if try_emit_ram_store_disp(asm, *width, br, vr, idx_loc) {
                    return Ok(());
                }
                let ir = materialize_loc(asm, idx_loc, SCRATCH_B)?;
                emit_mem_store_indexed(asm, mir_width_to_mem_width(*width), vr, br, ir);
                Ok(())
            }
            MirInst::BoundsCheck {
                value,
                limit,
                inclusive,
                site_id: _,
            } => {
                // Runtime trap check: if !(value < limit) [or !(value <= limit)] -> `int3`.
                emit_load_loc(asm, SCRATCH_A, loc_of(*value))?;
                emit_load_loc(asm, SCRATCH_B, loc_of(*limit))?;
                asm.push(RegAllocInst::CmpRR {
                    lhs: SCRATCH_A,
                    rhs: SCRATCH_B,
                });
                let ok_lbl = asm.new_label();
                let cc = if *inclusive {
                    CondCode::Ule
                } else {
                    CondCode::Ult
                };
                asm.jcc(cc, ok_lbl);
                asm.push(RegAllocInst::Int3);
                asm.bind_label(ok_lbl);
                Ok(())
            }
            MirInst::Call { .. } => Err(SharedRaError::UnsupportedOp {
                op: "Call",
                detail: "leaf x86-64 shared_ra kit requires external callee table for Call/CallSW"
                    .to_string(),
            }),
        }
    }
}
