//! System V AMD64 Backend Kit over `shared_ra` (`r[LOWRA-KITS-01]`).
//!
//! Emits strictly typed [`RegAllocInst`] instructions through `noble_isa_lap::x86_typed::AsmProgram`
//! (ZERO raw machine bytes, 100% covered by `lap-constructor-audit`), enforces System V AMD64
//! 16-byte stack alignment & callee-saved preservation (`rbx, r12..=r15`), resolves entry-arg
//! and CFG block-parameter parallel copies cycle-safely, and runs bidirectional LAP
//! `decode_stream_regalloc` + `encode_stream` roundtrip verification on every emitted function.

use std::collections::BTreeMap;

use noble_isa_lap::x86_typed::{
    decode_stream_regalloc, encode_stream, AluOp, AsmProgram, BranchRelaxPolicy, CondCode, Gpr,
    LabelId, RegAllocInst, ShiftOp, SubWidth,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::shared_ra::facts::ElisionReport;
use crate::shared_ra::kit::{
    EmittedLoopOffset, FixedRegOperandRole, FixedRegRequirement, LoweredMachineCode, PhysReg,
    RegFileSpec, TargetBackendKit, TargetIsa,
};
use crate::shared_ra::mir::{
    BlockArgEdge, BlockId, MirBinOp, MirEndian, MirFunc, MirInst, MirMemRegion, MirTerminator,
    MirUnaryOp, MirWidth, VReg,
};
use crate::shared_ra::parallel_copy::{
    resolve_parallel_copies, CopyLoc, ParallelMove, ResolvedMove,
};
use crate::shared_ra::regalloc::{AssignedLoc, RegAllocResult};
use crate::shared_ra::spill::MAX_SHARED_RA_FRAME_BYTES;
use crate::shared_ra::SharedRaError;

/// System V AMD64 x86-64 backend kit for `shared_ra`.
#[derive(Clone, Copy, Debug, Default)]
pub struct X86_64BackendKit;

const SCRATCH_A: Gpr = Gpr::Rax;
const SCRATCH_B: Gpr = Gpr::Rcx;
const SCRATCH_C: Gpr = Gpr::Rdx;

const fn phys_from_gpr(g: Gpr) -> PhysReg {
    PhysReg::gpr(g.enc(), g.name())
}

fn gpr_from_phys(r: PhysReg) -> Result<Gpr, SharedRaError> {
    Gpr::from_enc(r.encoding).map_err(|e| SharedRaError::EncodeFailed {
        isa: TargetIsa::X86_64,
        detail: format!("invalid x86-64 GPR encoding {}: {e}", r.encoding),
    })
}

fn emit_mov_imm(asm: &mut AsmProgram, dst: Gpr, imm: u64) {
    if imm == 0 {
        asm.push(RegAllocInst::XorSelf32 { dst });
    } else if let Ok(imm32) = u32::try_from(imm) {
        asm.push(RegAllocInst::MovImm32Z { dst, imm: imm32 });
    } else if let Ok(simm32) = i32::try_from(imm as i64) {
        asm.push(RegAllocInst::MovImm32S { dst, imm: simm32 });
    } else {
        asm.push(RegAllocInst::MovImm64 { dst, imm });
    }
}

fn emit_load_loc(asm: &mut AsmProgram, dst: Gpr, loc: AssignedLoc) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            let src = gpr_from_phys(p)?;
            if dst != src {
                asm.push(RegAllocInst::MovRR { dst, src });
            }
            Ok(())
        }
        AssignedLoc::Spill(off) => {
            let inst = RegAllocInst::load_spill_for_offset(dst, off).map_err(|e| {
                SharedRaError::EncodeFailed {
                    isa: TargetIsa::X86_64,
                    detail: format!("load spill offset {off}: {e}"),
                }
            })?;
            asm.push(inst);
            Ok(())
        }
        AssignedLoc::Const(val) => {
            emit_mov_imm(asm, dst, val);
            Ok(())
        }
        AssignedLoc::Dead => {
            asm.push(RegAllocInst::XorSelf32 { dst });
            Ok(())
        }
    }
}

fn emit_store_loc(asm: &mut AsmProgram, src: Gpr, loc: AssignedLoc) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            let dst = gpr_from_phys(p)?;
            if dst != src {
                asm.push(RegAllocInst::MovRR { dst, src });
            }
            Ok(())
        }
        AssignedLoc::Spill(off) => {
            let inst = RegAllocInst::store_spill_for_offset(off, src).map_err(|e| {
                SharedRaError::EncodeFailed {
                    isa: TargetIsa::X86_64,
                    detail: format!("store spill offset {off}: {e}"),
                }
            })?;
            asm.push(inst);
            Ok(())
        }
        AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
    }
}

fn emit_copy_loc_move(
    asm: &mut AsmProgram,
    dst: CopyLoc,
    src: CopyLoc,
) -> Result<(), SharedRaError> {
    if dst == src {
        return Ok(());
    }
    match (dst, src) {
        (CopyLoc::Reg(d), CopyLoc::Reg(s)) => {
            let gd = gpr_from_phys(d)?;
            let gs = gpr_from_phys(s)?;
            if gd != gs {
                asm.push(RegAllocInst::MovRR { dst: gd, src: gs });
            }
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

fn emit_edge_parallel_copies(
    asm: &mut AsmProgram,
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
        let dst_loc = alloc.assignments.get(&param).copied().unwrap_or(AssignedLoc::Dead);
        let src_loc = alloc.assignments.get(&arg).copied().unwrap_or(AssignedLoc::Dead);
        let dst = match dst_loc {
            AssignedLoc::Reg(p) => CopyLoc::Reg(p),
            AssignedLoc::Spill(off) => CopyLoc::Spill(off),
            AssignedLoc::Const(_) | AssignedLoc::Dead => continue,
        };
        let src = match src_loc {
            AssignedLoc::Reg(p) => CopyLoc::Reg(p),
            AssignedLoc::Spill(off) => CopyLoc::Spill(off),
            AssignedLoc::Const(c) => CopyLoc::Const(c),
            AssignedLoc::Dead => CopyLoc::Const(0),
        };
        moves.push(ParallelMove { dst, src });
    }
    let resolved = resolve_parallel_copies(&moves, phys_from_gpr(SCRATCH_A))?;
    for step in resolved {
        match step {
            ResolvedMove::Copy { dst, src } => emit_copy_loc_move(asm, dst, src)?,
        }
    }
    Ok(())
}

fn emit_bswap(asm: &mut AsmProgram, width: MirWidth, reg: Gpr) {
    match width {
        MirWidth::U8 => {}
        MirWidth::U16 => asm.push(RegAllocInst::Bswap16Reg(reg)),
        MirWidth::U32 => asm.push(RegAllocInst::Bswap32Reg(reg)),
        MirWidth::U64 => asm.push(RegAllocInst::Bswap64Reg(reg)),
    }
}

fn emit_stack_adjust(asm: &mut AsmProgram, op: AluOp, bytes: usize) -> Result<(), SharedRaError> {
    if bytes == 0 {
        return Ok(());
    }
    if let Ok(imm8) = i8::try_from(bytes) {
        asm.push(RegAllocInst::AluRI8 {
            op,
            dst: Gpr::Rsp,
            imm8,
        });
    } else if let Ok(imm32) = i32::try_from(bytes) {
        asm.push(RegAllocInst::AluRI32 {
            op,
            dst: Gpr::Rsp,
            imm32,
        });
    } else {
        return Err(SharedRaError::FrameTooLarge {
            frame_bytes: bytes,
            max_bytes: MAX_SHARED_RA_FRAME_BYTES,
        });
    }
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
                let arg_regs = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx];
                let mut reqs = Vec::with_capacity(args.len() + 1);
                for (i, &arg) in args.iter().enumerate() {
                    if let Some(&g) = arg_regs.get(i) {
                        reqs.push(FixedRegRequirement {
                            vreg: arg,
                            role: FixedRegOperandRole::CallArg(i as u8),
                            required_reg: phys_from_gpr(g),
                        });
                    }
                }
                reqs.push(FixedRegRequirement {
                    vreg: *dst,
                    role: FixedRegOperandRole::CallRet,
                    required_reg: phys_from_gpr(Gpr::Rax),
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
                    "x86-64 StoreWorld ABI supports at most {} scalar args, got {}",
                    reg_file.arg_regs.len(),
                    func.arity
                ),
            });
        }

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

        // --- Entry parameter marshalling (`rdi, rsi, rdx, rcx` -> assigned homes) ---
        // Note: `rdi, rsi, rdx, rcx` are disjoint from allocatable pool (`r8..r11, rbx, r12..r15`)
        // and from `SCRATCH_A` (`rax`), so parallel-copy resolution handles any combination cleanly.
        let mut entry_moves = Vec::with_capacity(func.entry_vregs.len());
        for (idx, &vreg) in func.entry_vregs.iter().enumerate() {
            let dst_loc = alloc.assignments.get(&vreg).copied().unwrap_or(AssignedLoc::Dead);
            let dst = match dst_loc {
                AssignedLoc::Reg(p) => CopyLoc::Reg(p),
                AssignedLoc::Spill(off) => CopyLoc::Spill(off),
                AssignedLoc::Const(_) | AssignedLoc::Dead => continue,
            };
            entry_moves.push(ParallelMove {
                dst,
                src: CopyLoc::Reg(reg_file.arg_regs[idx]),
            });
        }
        // Entry moves may read `rdx` (arg2) and `rcx` (arg3), while writing to spill slots
        // via `SCRATCH_A` (`rax`). Handle spill writes directly using `gs` (no scratch needed
        // for `Spill <- Reg`!) and resolve with `SCRATCH_A` (`rax`).
        let resolved_entry = resolve_parallel_copies(&entry_moves, phys_from_gpr(SCRATCH_A))?;
        for step in resolved_entry {
            match step {
                ResolvedMove::Copy { dst, src } => emit_copy_loc_move(&mut asm, dst, src)?,
            }
        }

        let single_ret_vreg = emit_order.iter().all(|b| {
            !matches!(
                func.blocks[b.index()].terminator,
                MirTerminator::Return { value } if value != func.ret_vreg
            )
        });

        // --- Emit blocks in deterministic RPO layout ---
        for (pos_idx, &bid) in emit_order.iter().enumerate() {
            let blk = &func.blocks[bid.index()];
            let next_block = emit_order.get(pos_idx + 1).copied();
            asm.bind_label(block_labels[&bid]);

            for inst in &blk.insts {
                self.emit_inst(&mut asm, alloc, inst)?;
            }

            match &blk.terminator {
                MirTerminator::Jump(edge) => {
                    emit_edge_parallel_copies(&mut asm, func, alloc, edge)?;
                    if next_block != Some(edge.target) {
                        asm.jmp(block_labels[&edge.target]);
                    }
                }
                MirTerminator::CondBranch {
                    cond,
                    then_edge,
                    else_edge,
                } => {
                    let cond_loc = alloc.assignments.get(cond).copied().unwrap_or(AssignedLoc::Dead);
                    let then_has_copies = !func.blocks[then_edge.target.index()].params.is_empty();
                    let else_has_copies = !func.blocks[else_edge.target.index()].params.is_empty();

                    match cond_loc {
                        AssignedLoc::Reg(p) => {
                            asm.push(RegAllocInst::TestSelf(gpr_from_phys(p)?));
                        }
                        other => {
                            emit_load_loc(&mut asm, SCRATCH_A, other)?;
                            asm.push(RegAllocInst::TestSelf(SCRATCH_A));
                        }
                    }

                    if !then_has_copies && !else_has_copies {
                        if next_block == Some(then_edge.target) {
                            asm.jcc(CondCode::Eq, block_labels[&else_edge.target]);
                        } else if next_block == Some(else_edge.target) {
                            asm.jcc(CondCode::Ne, block_labels[&then_edge.target]);
                        } else {
                            asm.jcc(CondCode::Ne, block_labels[&then_edge.target]);
                            asm.jmp(block_labels[&else_edge.target]);
                        }
                    } else {
                        // Critical-edge-safe trampolines for parameterized edges.
                        let else_tramp = asm.new_label();
                        asm.jcc(CondCode::Eq, else_tramp);
                        emit_edge_parallel_copies(&mut asm, func, alloc, then_edge)?;
                        asm.jmp(block_labels[&then_edge.target]);
                        asm.bind_label(else_tramp);
                        emit_edge_parallel_copies(&mut asm, func, alloc, else_edge)?;
                        if next_block != Some(else_edge.target) {
                            asm.jmp(block_labels[&else_edge.target]);
                        }
                    }
                }
                MirTerminator::Return { value } => {
                    if !single_ret_vreg {
                        let loc = alloc.assignments.get(value).copied().unwrap_or(AssignedLoc::Dead);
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

        let mut loop_offsets = Vec::with_capacity(func.loops.len());
        for lp in &func.loops {
            let head_offset = block_labels
                .get(&lp.header_block)
                .and_then(|l| layout.label_offsets.get(l))
                .copied()
                .unwrap_or(0);
            let exit_offset = block_labels
                .get(&lp.exit_block)
                .and_then(|l| layout.label_offsets.get(l))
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
        let decoded = decode_stream_regalloc(bytes).map_err(|e| SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::X86_64,
            detail: format!("decode_stream_regalloc failed: {e}"),
        })?;
        let reencoded = encode_stream(&decoded).map_err(|e| SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::X86_64,
            detail: format!("encode_stream failed: {e}"),
        })?;
        if reencoded != bytes {
            return Err(SharedRaError::LapRoundtripFailed {
                isa: TargetIsa::X86_64,
                detail: format!(
                    "re-encoded byte length {} != original {}",
                    reencoded.len(),
                    bytes.len()
                ),
            });
        }
        Ok(decoded.len())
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
            alloc.assignments.get(&v).copied().unwrap_or(AssignedLoc::Dead)
        };

        match inst {
            MirInst::Nop => Ok(()),
            MirInst::Const { dst, imm } => {
                let dloc = loc_of(*dst);
                match dloc {
                    AssignedLoc::Reg(p) => {
                        emit_mov_imm(asm, gpr_from_phys(p)?, *imm);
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
                match dloc {
                    AssignedLoc::Reg(p) => emit_load_loc(asm, gpr_from_phys(p)?, sloc),
                    AssignedLoc::Spill(off) => {
                        emit_load_loc(asm, SCRATCH_A, sloc)?;
                        emit_store_loc(asm, SCRATCH_A, AssignedLoc::Spill(off))
                    }
                    AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
                }
            }
            MirInst::UnaryOp { op, dst, src } => {
                let dloc = loc_of(*dst);
                if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                    return Ok(());
                }
                let sloc = loc_of(*src);
                match op {
                    MirUnaryOp::Neg => {
                        emit_load_loc(asm, SCRATCH_B, sloc)?;
                        asm.push(RegAllocInst::XorSelf32 { dst: SCRATCH_A });
                        asm.push(RegAllocInst::AluRR {
                            op: AluOp::Sub,
                            dst: SCRATCH_A,
                            src: SCRATCH_B,
                        });
                        emit_store_loc(asm, SCRATCH_A, dloc)
                    }
                    MirUnaryOp::BitNot => {
                        emit_load_loc(asm, SCRATCH_A, sloc)?;
                        asm.push(RegAllocInst::AluRI8 {
                            op: AluOp::Bxor,
                            dst: SCRATCH_A,
                            imm8: -1,
                        });
                        emit_store_loc(asm, SCRATCH_A, dloc)
                    }
                    MirUnaryOp::Bswap32 => {
                        emit_load_loc(asm, SCRATCH_A, sloc)?;
                        asm.push(RegAllocInst::Bswap32Reg(SCRATCH_A));
                        emit_store_loc(asm, SCRATCH_A, dloc)
                    }
                    MirUnaryOp::Bswap64 => {
                        emit_load_loc(asm, SCRATCH_A, sloc)?;
                        asm.push(RegAllocInst::Bswap64Reg(SCRATCH_A));
                        emit_store_loc(asm, SCRATCH_A, dloc)
                    }
                }
            }
            MirInst::BinOp { op, dst, lhs, rhs } => {
                let dloc = loc_of(*dst);
                if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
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
                        let alu = match op {
                            MirBinOp::Add => AluOp::Add,
                            MirBinOp::Sub => AluOp::Sub,
                            MirBinOp::Band => AluOp::Band,
                            MirBinOp::Bor => AluOp::Bor,
                            MirBinOp::Bxor => AluOp::Bxor,
                            _ => unreachable!(),
                        };
                        emit_load_loc(asm, SCRATCH_A, lloc)?;
                        match rloc {
                            AssignedLoc::Const(c) => {
                                if let Ok(i8v) = i8::try_from(c as i64) {
                                    asm.push(RegAllocInst::AluRI8 {
                                        op: alu,
                                        dst: SCRATCH_A,
                                        imm8: i8v,
                                    });
                                } else if let Ok(i32v) = i32::try_from(c as i64) {
                                    asm.push(RegAllocInst::AluRI32 {
                                        op: alu,
                                        dst: SCRATCH_A,
                                        imm32: i32v,
                                    });
                                } else {
                                    emit_mov_imm(asm, SCRATCH_B, c);
                                    asm.push(RegAllocInst::AluRR {
                                        op: alu,
                                        dst: SCRATCH_A,
                                        src: SCRATCH_B,
                                    });
                                }
                            }
                            AssignedLoc::Reg(rp) => {
                                asm.push(RegAllocInst::AluRR {
                                    op: alu,
                                    dst: SCRATCH_A,
                                    src: gpr_from_phys(rp)?,
                                });
                            }
                            other => {
                                emit_load_loc(asm, SCRATCH_B, other)?;
                                asm.push(RegAllocInst::AluRR {
                                    op: alu,
                                    dst: SCRATCH_A,
                                    src: SCRATCH_B,
                                });
                            }
                        }
                        emit_store_loc(asm, SCRATCH_A, dloc)
                    }
                    MirBinOp::Mul => {
                        emit_load_loc(asm, SCRATCH_A, lloc)?;
                        match rloc {
                            AssignedLoc::Reg(rp) => {
                                asm.push(RegAllocInst::ImulRR {
                                    dst: SCRATCH_A,
                                    src: gpr_from_phys(rp)?,
                                });
                            }
                            other => {
                                emit_load_loc(asm, SCRATCH_B, other)?;
                                asm.push(RegAllocInst::ImulRR {
                                    dst: SCRATCH_A,
                                    src: SCRATCH_B,
                                });
                            }
                        }
                        emit_store_loc(asm, SCRATCH_A, dloc)
                    }
                    MirBinOp::Shl | MirBinOp::Shr => {
                        let sop = if *op == MirBinOp::Shl {
                            ShiftOp::Shl
                        } else {
                            ShiftOp::Shr
                        };
                        emit_load_loc(asm, SCRATCH_A, lloc)?;
                        match rloc {
                            AssignedLoc::Const(c) => {
                                let shamt = (c & 63) as u8;
                                if shamt == 1 {
                                    asm.push(RegAllocInst::ShiftOne {
                                        op: sop,
                                        dst: SCRATCH_A,
                                    });
                                } else if shamt != 0 {
                                    asm.push(RegAllocInst::ShiftImm8 {
                                        op: sop,
                                        dst: SCRATCH_A,
                                        shamt,
                                    });
                                }
                            }
                            other => {
                                // Fixed-register constraint: `rcx` (`SCRATCH_B`) holds shift count!
                                emit_load_loc(asm, Gpr::Rcx, other)?;
                                asm.push(RegAllocInst::ShiftCl {
                                    op: sop,
                                    dst: SCRATCH_A,
                                });
                            }
                        }
                        emit_store_loc(asm, SCRATCH_A, dloc)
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
                                // Compute `64 - (rcx & 63)`: negate rcx; note for `rcx & 63 == 0`,
                                // x86 `shr` by `0` gives `x`, and `x | x == x`, which is exact!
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
                        let cc = match op {
                            MirBinOp::Eq => CondCode::Eq,
                            MirBinOp::Ne => CondCode::Ne,
                            MirBinOp::Ult => CondCode::Ult,
                            MirBinOp::Ule => CondCode::Ule,
                            MirBinOp::Slt => CondCode::Slt,
                            MirBinOp::Sle => CondCode::Sle,
                            _ => unreachable!(),
                        };
                        emit_load_loc(asm, SCRATCH_A, lloc)?;
                        match rloc {
                            AssignedLoc::Const(c) => {
                                if let Ok(i8v) = i8::try_from(c as i64) {
                                    asm.push(RegAllocInst::CmpRI8 {
                                        lhs: SCRATCH_A,
                                        imm8: i8v,
                                    });
                                } else if let Ok(i32v) = i32::try_from(c as i64) {
                                    asm.push(RegAllocInst::CmpRI32 {
                                        lhs: SCRATCH_A,
                                        imm32: i32v,
                                    });
                                } else {
                                    emit_mov_imm(asm, SCRATCH_B, c);
                                    asm.push(RegAllocInst::CmpRR {
                                        lhs: SCRATCH_A,
                                        rhs: SCRATCH_B,
                                    });
                                }
                            }
                            AssignedLoc::Reg(rp) => {
                                asm.push(RegAllocInst::CmpRR {
                                    lhs: SCRATCH_A,
                                    rhs: gpr_from_phys(rp)?,
                                });
                            }
                            other => {
                                emit_load_loc(asm, SCRATCH_B, other)?;
                                asm.push(RegAllocInst::CmpRR {
                                    lhs: SCRATCH_A,
                                    rhs: SCRATCH_B,
                                });
                            }
                        }
                        asm.push(RegAllocInst::SetccAl(cc));
                        asm.push(RegAllocInst::MovzxAl { dst: SCRATCH_A });
                        emit_store_loc(asm, SCRATCH_A, dloc)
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
                if *region != MirMemRegion::Ram {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "Load(MmioVolatile)",
                        detail: "shared_ra x86-64 kit supports Ram loads only".to_string(),
                    });
                }
                let dloc = loc_of(*dst);
                if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                    return Ok(());
                }
                emit_load_loc(asm, SCRATCH_A, loc_of(*base))?;
                emit_load_loc(asm, SCRATCH_B, loc_of(*idx))?;
                match width {
                    MirWidth::U8 => asm.push(RegAllocInst::LoadMemIdxSubCompact {
                        width: SubWidth::U8,
                        dst: SCRATCH_A,
                        base: SCRATCH_A,
                        idx: SCRATCH_B,
                    }),
                    MirWidth::U16 => asm.push(RegAllocInst::LoadMemIdxSubCompact {
                        width: SubWidth::U16,
                        dst: SCRATCH_A,
                        base: SCRATCH_A,
                        idx: SCRATCH_B,
                    }),
                    MirWidth::U32 => asm.push(RegAllocInst::LoadMemIdxSubCompact {
                        width: SubWidth::U32,
                        dst: SCRATCH_A,
                        base: SCRATCH_A,
                        idx: SCRATCH_B,
                    }),
                    MirWidth::U64 => asm.push(RegAllocInst::LoadMemIdx {
                        dst: SCRATCH_A,
                        base: SCRATCH_A,
                        idx: SCRATCH_B,
                    }),
                }
                if *endian == MirEndian::Big {
                    emit_bswap(asm, *width, SCRATCH_A);
                }
                emit_store_loc(asm, SCRATCH_A, dloc)
            }
            MirInst::Store {
                region,
                width,
                endian,
                base,
                idx,
                val,
            } => {
                if *region != MirMemRegion::Ram {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "Store(MmioVolatile)",
                        detail: "shared_ra x86-64 kit supports Ram stores only".to_string(),
                    });
                }
                emit_load_loc(asm, SCRATCH_A, loc_of(*base))?;
                emit_load_loc(asm, SCRATCH_B, loc_of(*idx))?;
                emit_load_loc(asm, SCRATCH_C, loc_of(*val))?;
                if *endian == MirEndian::Big {
                    emit_bswap(asm, *width, SCRATCH_C);
                }
                match width {
                    MirWidth::U8 => asm.push(RegAllocInst::StoreMemIdxSubCompact {
                        width: SubWidth::U8,
                        base: SCRATCH_A,
                        idx: SCRATCH_B,
                        src: SCRATCH_C,
                    }),
                    MirWidth::U16 => asm.push(RegAllocInst::StoreMemIdxSubCompact {
                        width: SubWidth::U16,
                        base: SCRATCH_A,
                        idx: SCRATCH_B,
                        src: SCRATCH_C,
                    }),
                    MirWidth::U32 => asm.push(RegAllocInst::StoreMemIdxSubCompact {
                        width: SubWidth::U32,
                        base: SCRATCH_A,
                        idx: SCRATCH_B,
                        src: SCRATCH_C,
                    }),
                    MirWidth::U64 => asm.push(RegAllocInst::StoreMemIdx {
                        base: SCRATCH_A,
                        idx: SCRATCH_B,
                        src: SCRATCH_C,
                    }),
                }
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
