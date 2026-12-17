//! General-Purpose AAPCS64 AArch64 (`ARMv8-A`) Backend Kit over `shared_ra`
//! (`r[LOWRA-KITS-01]`, `r[A64GEN-REGALLOC-01]`).
//!
//! Full general-purpose AAPCS64 register-allocating backend for arbitrary `.nssa` `StoreWorld`
//! programs (bounded loops, stack spills, big-endian/MMIO memory ops, linked `call_sw`, and
//! `noble-store-world-locations/v2` reports):
//! - Uses strictly constructor-audited [`A64Inst`] from `noble_isa_lap::aarch64_typed`
//!   (ZERO raw machine bytes, 100% covered by `lap-constructor-audit`, `#![forbid(unsafe_code)]`,
//!   ZERO `#[allow]`, ZERO `HashMap`, ZERO `Deserialize` on untrusted witnesses).
//! - 16-byte aligned AAPCS64 prologue/epilogue saving/restoring allocated callee-saved
//!   registers (`x19..=x28`) and frame-record `(x29/fp, x30/lr)`, with automatic `StrU64`/`LdrU64`
//!   encoding for odd trailing registers or spill offsets `> 504 B`.
//! - Cycle-safe entry-arg, `call_sw` argument, and CFG block-parameter parallel-copy lowering.
//! - Symbolic branch & linked `BL` callee resolution with 16-byte `Nop` alignment padding and
//!   mandatory bidirectional `decode_stream` + `encode_stream` LAP roundtrip self-check.

use std::collections::BTreeMap;

use noble_isa_lap::aarch64_typed::{
    decode_stream, encode_stream, A64BarrierOpt, A64Cond, A64Inst, A64PairMode, A64Reg,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{parse_store_world_ssa, StoreWorldSsaProgram};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;
use serde::Serialize;

use crate::shared_ra::facts::{apply_fact_elisions, ElisionReport, FactEnvironment};
use crate::shared_ra::kit::{
    EmittedLoopOffset, FixedRegOperandRole, FixedRegRequirement, LoweredMachineCode, PhysReg,
    RegFileSpec, TargetBackendKit, TargetIsa,
};
use crate::shared_ra::liveness::analyze_liveness;
use crate::shared_ra::mir::{
    BlockArgEdge, BlockId, MirBinOp, MirEndian, MirFunc, MirInst, MirMemRegion, MirTerminator,
    MirWidth, VReg,
};
use crate::shared_ra::parallel_copy::{
    resolve_parallel_copies, CopyLoc, ParallelMove, ResolvedMove,
};
use crate::shared_ra::regalloc::{
    allocate_registers, build_locations_v2_report, AssignedLoc, RegAllocPolicy, RegAllocResult,
};
use crate::shared_ra::SharedRaError;
use crate::store_world_locations::LocationReport;

/// Maximum AAPCS64 single-instruction `SUB/ADD SP, SP, #imm12` 16-byte aligned frame size.
pub const MAX_AARCH64_FRAME_BYTES: usize = 4080;

/// Maximum signed-7-bit scaled offset encodable in `STP`/`LDP [sp, #off]`.
const MAX_STP_LDP_OFFSET: usize = 504;

/// AAPCS64 AArch64 backend kit for `shared_ra`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Aarch64BackendKit;

/// Pre-compiled AArch64 callee slice supplied to the linked `call_sw` emitter.
///
/// Untrusted compiler input; validated for 4-byte alignment, LAP bidirectional roundtrip,
/// and exact `callee_hash` match before linking.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Aarch64LinkedCallee {
    pub callee_idx: usize,
    pub name: String,
    pub callee_hash: String,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub text_bytes: Vec<u8>,
}

/// Data-only placement descriptor for one linked AArch64 callee appended after the caller.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Aarch64LinkedCalleePlacement {
    pub callee_idx: usize,
    pub name: String,
    pub callee_hash: String,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub text_blake3: String,
}

/// Data-only `BL` call-site record inside a linked AArch64 image.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Aarch64CallSite {
    pub call_offset: usize,
    pub callee_idx: usize,
    pub callee_hash: String,
    pub target_offset: usize,
    pub bl_byte_offset: i32,
}

/// AAPCS64 stack-frame & callee-saved summary for an emitted AArch64 function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Aarch64FrameSummary {
    pub abi: &'static str,
    pub frame_bytes: usize,
    pub sp_16_aligned: bool,
    pub uses_frame_pointer: bool,
    pub saved_callee_regs: Vec<String>,
    pub spill_slots_count: usize,
    pub spill_slot_reuses: usize,
    pub peak_stack_bytes: usize,
}

/// Complete untrusted compiled AArch64 `StoreWorld` artifact (`execution_admitted: false`,
/// ZERO Lean emission, ZERO `Deserialize`), carrying exact machine bytes, `locations/v2`
/// report, AAPCS64 frame accounting, and optional linked `call_sw` placement metadata.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Aarch64StoreWorldArtifact {
    pub lowered: LoweredMachineCode,
    pub locations: LocationReport,
    pub aarch64_abi_frame: Aarch64FrameSummary,
    pub call_sites: Vec<Aarch64CallSite>,
    pub callee_placements: Vec<Aarch64LinkedCalleePlacement>,
    pub static_stack_bound_bytes: usize,
}

/// Complete untrusted compiled AArch64 MIR artifact (supporting linked `call_sw` callees).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Aarch64LinkedMirArtifact {
    pub lowered: LoweredMachineCode,
    pub aarch64_abi_frame: Aarch64FrameSummary,
    pub call_sites: Vec<Aarch64CallSite>,
    pub callee_placements: Vec<Aarch64LinkedCalleePlacement>,
    pub static_stack_bound_bytes: usize,
}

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

#[derive(Clone, Debug)]
enum A64SymItem {
    Inst(A64Inst),
    Label(u32),
    Branch(u32),
    BranchCond { cond: A64Cond, target: u32 },
    Cbz { rt: A64Reg, target: u32 },
    Cbnz { rt: A64Reg, target: u32 },
    Call { callee_idx: usize, callee_hash: String },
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

    fn call(&mut self, callee_idx: usize, callee_hash: String) {
        self.items.push(A64SymItem::Call {
            callee_idx,
            callee_hash,
        });
    }

    fn finalize_with_callees(
        self,
        callee_offsets: &BTreeMap<usize, usize>,
    ) -> Result<(Vec<A64Inst>, BTreeMap<u32, usize>, Vec<Aarch64CallSite>), SharedRaError> {
        let mut label_offsets: BTreeMap<u32, usize> = BTreeMap::new();
        let mut byte_pc = 0usize;
        for item in &self.items {
            match item {
                A64SymItem::Label(lbl) => {
                    if label_offsets.insert(*lbl, byte_pc).is_some() {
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
                | A64SymItem::Cbnz { .. }
                | A64SymItem::Call { .. } => {
                    byte_pc = byte_pc.saturating_add(4);
                }
            }
        }

        let mut insts = Vec::with_capacity(byte_pc / 4);
        let mut call_sites = Vec::new();
        let mut pc = 0usize;
        for item in &self.items {
            match item {
                A64SymItem::Label(_) => {}
                A64SymItem::Inst(inst) => {
                    insts.push(*inst);
                    pc += 4;
                }
                A64SymItem::Branch(target) => {
                    let dst = *label_offsets.get(target).ok_or_else(|| {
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
                    let dst = *label_offsets.get(target).ok_or_else(|| {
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
                        cond: *cond,
                        byte_offset: off,
                    });
                    pc += 4;
                }
                A64SymItem::Cbz { rt, target } => {
                    let dst = *label_offsets.get(target).ok_or_else(|| {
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
                        rt: *rt,
                        byte_offset: off,
                    });
                    pc += 4;
                }
                A64SymItem::Cbnz { rt, target } => {
                    let dst = *label_offsets.get(target).ok_or_else(|| {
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
                        rt: *rt,
                        byte_offset: off,
                    });
                    pc += 4;
                }
                A64SymItem::Call {
                    callee_idx,
                    callee_hash,
                } => {
                    let target_offset = *callee_offsets.get(callee_idx).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: format!("missing placed offset for callee_idx {callee_idx}"),
                        }
                    })?;
                    let off = i32::try_from(target_offset as i64 - pc as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Aarch64,
                            detail: "AArch64 BL branch offset overflow".to_string(),
                        }
                    })?;
                    insts.push(A64Inst::Bl { byte_offset: off });
                    call_sites.push(Aarch64CallSite {
                        call_offset: pc,
                        callee_idx: *callee_idx,
                        callee_hash: callee_hash.clone(),
                        target_offset,
                        bl_byte_offset: off,
                    });
                    pc += 4;
                }
            }
        }
        Ok((insts, label_offsets, call_sites))
    }

    fn caller_byte_len(&self) -> usize {
        let mut byte_pc = 0usize;
        for item in &self.items {
            if !matches!(item, A64SymItem::Label(_)) {
                byte_pc = byte_pc.saturating_add(4);
            }
        }
        byte_pc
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

fn emit_a64_save_reg_pair(
    asm: &mut A64AsmBuilder,
    r1: A64Reg,
    r2: Option<A64Reg>,
    sp_offset: usize,
) -> Result<(), SharedRaError> {
    match r2 {
        Some(reg2) if sp_offset <= MAX_STP_LDP_OFFSET => {
            asm.push(A64Inst::Stp {
                rt1: r1,
                rt2: reg2,
                rn: A64Reg::SP,
                byte_offset: sp_offset as i16,
                mode: A64PairMode::SignedOffset,
            });
            Ok(())
        }
        Some(reg2) => {
            let off1 = u16::try_from(sp_offset).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: sp_offset,
                max_bytes: MAX_AARCH64_FRAME_BYTES,
            })?;
            let off2 = u16::try_from(sp_offset + 8).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: sp_offset + 8,
                max_bytes: MAX_AARCH64_FRAME_BYTES,
            })?;
            asm.push(A64Inst::StrU64 {
                rt: r1,
                rn: A64Reg::SP,
                byte_offset: off1,
            });
            asm.push(A64Inst::StrU64 {
                rt: reg2,
                rn: A64Reg::SP,
                byte_offset: off2,
            });
            Ok(())
        }
        None => {
            let off1 = u16::try_from(sp_offset).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: sp_offset,
                max_bytes: MAX_AARCH64_FRAME_BYTES,
            })?;
            asm.push(A64Inst::StrU64 {
                rt: r1,
                rn: A64Reg::SP,
                byte_offset: off1,
            });
            Ok(())
        }
    }
}

fn emit_a64_restore_reg_pair(
    asm: &mut A64AsmBuilder,
    r1: A64Reg,
    r2: Option<A64Reg>,
    sp_offset: usize,
) -> Result<(), SharedRaError> {
    match r2 {
        Some(reg2) if sp_offset <= MAX_STP_LDP_OFFSET => {
            asm.push(A64Inst::Ldp {
                rt1: r1,
                rt2: reg2,
                rn: A64Reg::SP,
                byte_offset: sp_offset as i16,
                mode: A64PairMode::SignedOffset,
            });
            Ok(())
        }
        Some(reg2) => {
            let off1 = u16::try_from(sp_offset).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: sp_offset,
                max_bytes: MAX_AARCH64_FRAME_BYTES,
            })?;
            let off2 = u16::try_from(sp_offset + 8).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: sp_offset + 8,
                max_bytes: MAX_AARCH64_FRAME_BYTES,
            })?;
            asm.push(A64Inst::LdrU64 {
                rt: r1,
                rn: A64Reg::SP,
                byte_offset: off1,
            });
            asm.push(A64Inst::LdrU64 {
                rt: reg2,
                rn: A64Reg::SP,
                byte_offset: off2,
            });
            Ok(())
        }
        None => {
            let off1 = u16::try_from(sp_offset).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: sp_offset,
                max_bytes: MAX_AARCH64_FRAME_BYTES,
            })?;
            asm.push(A64Inst::LdrU64 {
                rt: r1,
                rn: A64Reg::SP,
                byte_offset: off1,
            });
            Ok(())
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

fn build_frame_summary(alloc: &RegAllocResult) -> Aarch64FrameSummary {
    let mut saved: Vec<String> = alloc
        .frame
        .callee_saved_regs
        .iter()
        .map(|r| r.name.to_string())
        .collect();
    if alloc.frame.uses_frame_pointer {
        saved.push("x29".to_string());
        saved.push("x30".to_string());
    }
    Aarch64FrameSummary {
        abi: "aapcs64",
        frame_bytes: alloc.frame.frame_bytes,
        sp_16_aligned: alloc.frame.frame_bytes % 16 == 0,
        uses_frame_pointer: alloc.frame.uses_frame_pointer,
        saved_callee_regs: saved,
        spill_slots_count: alloc.frame.spill_slots_count,
        spill_slot_reuses: alloc.frame.spill_slot_reuses,
        peak_stack_bytes: alloc.frame.peak_stack_bytes,
    }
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
        let linked = self.emit_lowered_with_callees(func, alloc, elision, None)?;
        Ok(linked.lowered)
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
    /// Lower `func` with optional linked AArch64 `call_sw` / `call` callees appended on
    /// 16-byte `Nop`-padded boundaries, resolving every `BL` call site and verifying the
    /// complete linked image through bidirectional `decode_stream`/`encode_stream`.
    pub fn emit_lowered_with_callees(
        &self,
        func: &MirFunc,
        alloc: &RegAllocResult,
        elision: ElisionReport,
        callees: Option<&[Aarch64LinkedCallee]>,
    ) -> Result<Aarch64LinkedMirArtifact, SharedRaError> {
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
        if alloc.frame.frame_bytes > MAX_AARCH64_FRAME_BYTES {
            return Err(SharedRaError::FrameTooLarge {
                frame_bytes: alloc.frame.frame_bytes,
                max_bytes: MAX_AARCH64_FRAME_BYTES,
            });
        }
        if alloc.frame.frame_bytes % 16 != 0 {
            return Err(SharedRaError::AllocVerificationFailed {
                detail: format!(
                    "AAPCS64 frame_bytes {} is not 16-byte aligned",
                    alloc.frame.frame_bytes
                ),
            });
        }

        // Index and validate linked callees before emitting caller instructions.
        let mut callee_map: BTreeMap<usize, &Aarch64LinkedCallee> = BTreeMap::new();
        if let Some(list) = callees {
            for c in list {
                if c.text_bytes.is_empty() || c.text_bytes.len() % 4 != 0 {
                    return Err(SharedRaError::InvalidMir {
                        detail: format!(
                            "linked AArch64 callee `{}` (idx {}) has invalid text length {}",
                            c.name,
                            c.callee_idx,
                            c.text_bytes.len()
                        ),
                    });
                }
                if c.arity > reg_file.arg_regs.len() {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "callee_arity",
                        detail: format!(
                            "linked AArch64 callee `{}` arity {} exceeds AAPCS64 limit {}",
                            c.name,
                            c.arity,
                            reg_file.arg_regs.len()
                        ),
                    });
                }
                let _ = self.verify_encoded_roundtrip(&c.text_bytes)?;
                if callee_map.insert(c.callee_idx, c).is_some() {
                    return Err(SharedRaError::InvalidMir {
                        detail: format!("duplicate linked AArch64 callee_idx {}", c.callee_idx),
                    });
                }
            }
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
                Some(a64_from_phys(pair[1])?)
            } else {
                None
            };
            emit_a64_save_reg_pair(&mut asm, r1, r2, save_off)?;
            save_off += 16;
        }
        let fp_save_off = save_off;
        if alloc.frame.uses_frame_pointer {
            emit_a64_save_reg_pair(&mut asm, A64Reg::FP, Some(A64Reg::LR), fp_save_off)?;
            asm.push(A64Inst::AddImm {
                rd: A64Reg::FP,
                rn: A64Reg::SP,
                imm12: fp_save_off as u16,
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

        let callee_lookup = if callees.is_some() {
            Some(&callee_map)
        } else {
            None
        };

        // --- Emit blocks ---
        for (pos_idx, &bid) in emit_order.iter().enumerate() {
            let blk = &func.blocks[bid.index()];
            let next_block = emit_order.get(pos_idx + 1).copied();
            asm.bind_label(block_labels[&bid]);

            for inst in &blk.insts {
                self.emit_inst(&mut asm, &reg_file, alloc, inst, callee_lookup)?;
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
            emit_a64_restore_reg_pair(&mut asm, A64Reg::FP, Some(A64Reg::LR), fp_save_off)?;
        }
        let mut restore_off = spill_aligned;
        for pair in alloc.frame.callee_saved_regs.chunks(2) {
            let r1 = a64_from_phys(pair[0])?;
            let r2 = if pair.len() == 2 {
                Some(a64_from_phys(pair[1])?)
            } else {
                None
            };
            emit_a64_restore_reg_pair(&mut asm, r1, r2, restore_off)?;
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

        // Compute deterministic 16-byte aligned placement offsets for linked callees.
        let caller_raw_len = asm.caller_byte_len();
        let mut callee_offsets: BTreeMap<usize, usize> = BTreeMap::new();
        let mut callee_placements: Vec<Aarch64LinkedCalleePlacement> = Vec::new();
        let mut max_child_stack = 0usize;

        if !callee_map.is_empty() {
            let pad_bytes = (16 - (caller_raw_len % 16)) % 16;
            for _ in 0..(pad_bytes / 4) {
                asm.push(A64Inst::Nop);
            }
            let mut cursor = caller_raw_len + pad_bytes;
            for (&idx, c) in &callee_map {
                callee_offsets.insert(idx, cursor);
                callee_placements.push(Aarch64LinkedCalleePlacement {
                    callee_idx: idx,
                    name: c.name.clone(),
                    callee_hash: c.callee_hash.clone(),
                    target_offset: cursor,
                    byte_len: c.text_bytes.len(),
                    arity: c.arity,
                    static_stack_bytes: c.static_stack_bytes,
                    text_blake3: hash_pcc_text_bytes(&c.text_bytes),
                });
                max_child_stack = max_child_stack.max(c.static_stack_bytes);
                let aligned_len = c.text_bytes.len().div_ceil(16) * 16;
                cursor = cursor.saturating_add(aligned_len);
            }
        }

        let (insts, label_offsets, call_sites) = asm.finalize_with_callees(&callee_offsets)?;
        let mut text_bytes = encode_stream(&insts).map_err(|e| SharedRaError::EncodeFailed {
            isa: TargetIsa::Aarch64,
            detail: format!("AArch64 encode_stream failed: {e}"),
        })?;

        // Append linked callee bodies with 16-byte `Nop` alignment padding.
        if !callee_map.is_empty() {
            let nop_bytes = encode_stream(&[A64Inst::Nop]).map_err(|e| {
                SharedRaError::EncodeFailed {
                    isa: TargetIsa::Aarch64,
                    detail: format!("AArch64 Nop encode failed: {e}"),
                }
            })?;
            for c in callee_map.values() {
                text_bytes.extend_from_slice(&c.text_bytes);
                let pad = (16 - (c.text_bytes.len() % 16)) % 16;
                for _ in 0..(pad / 4) {
                    text_bytes.extend_from_slice(&nop_bytes);
                }
            }
        }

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

        let frame_summary = build_frame_summary(alloc);
        let static_stack_bound_bytes = alloc.frame.peak_stack_bytes.saturating_add(max_child_stack);

        let lowered = LoweredMachineCode {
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
            saved_callee_regs: frame_summary.saved_callee_regs.clone(),
            lap_roundtrip_verified: true,
            elision_report: elision,
            alloc_result: alloc.clone(),
        };

        Ok(Aarch64LinkedMirArtifact {
            lowered,
            aarch64_abi_frame: frame_summary,
            call_sites,
            callee_placements,
            static_stack_bound_bytes,
        })
    }

    fn emit_inst(
        &self,
        asm: &mut A64AsmBuilder,
        reg_file: &RegFileSpec,
        alloc: &RegAllocResult,
        inst: &MirInst,
        callees: Option<&BTreeMap<usize, &Aarch64LinkedCallee>>,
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
            MirInst::UnaryOp { op, dst: _, src: _ } => Err(SharedRaError::UnsupportedOp {
                op: "UnaryOp",
                detail: format!("AArch64 leaf kit does not lower unary op {op:?}"),
            }),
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
                    MirBinOp::Udiv | MirBinOp::Urem | MirBinOp::Rol => {
                        return Err(SharedRaError::UnsupportedOp {
                            op: "BinOp(Udiv/Urem/Rol)",
                            detail: format!("AArch64 leaf kit requires superopt/x86 SIMD kit for {op:?}"),
                        });
                    }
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
                let result_reg = match endian {
                    MirEndian::Little => {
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
                        SCRATCH_A
                    }
                    MirEndian::Big => {
                        let byte_len = width.byte_len();
                        asm.push(A64Inst::LdrU8 {
                            rt: SCRATCH_B,
                            rn: SCRATCH_A,
                            byte_offset: 0,
                        });
                        for off in 1..byte_len {
                            asm.push(A64Inst::LslImm {
                                rd: SCRATCH_B,
                                rn: SCRATCH_B,
                                shamt: 8,
                            });
                            asm.push(A64Inst::LdrU8 {
                                rt: SCRATCH_C,
                                rn: SCRATCH_A,
                                byte_offset: off as u16,
                            });
                            asm.push(A64Inst::OrrReg {
                                rd: SCRATCH_B,
                                rn: SCRATCH_B,
                                rm: SCRATCH_C,
                            });
                        }
                        SCRATCH_B
                    }
                };
                if *region == MirMemRegion::MmioVolatile {
                    asm.push(A64Inst::Dmb(A64BarrierOpt::Ld));
                }
                emit_a64_store_loc(asm, result_reg, dloc)
            }
            MirInst::Store {
                region,
                width,
                endian,
                base,
                idx,
                val,
            } => {
                emit_a64_load_loc(asm, SCRATCH_A, loc_of(*base))?;
                emit_a64_load_loc(asm, SCRATCH_B, loc_of(*idx))?;
                emit_a64_load_loc(asm, SCRATCH_C, loc_of(*val))?;
                asm.push(A64Inst::AddReg {
                    rd: SCRATCH_A,
                    rn: SCRATCH_A,
                    rm: SCRATCH_B,
                });
                if *region == MirMemRegion::MmioVolatile {
                    asm.push(A64Inst::Dmb(A64BarrierOpt::St));
                }
                match endian {
                    MirEndian::Little => match width {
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
                    },
                    MirEndian::Big => {
                        let byte_len = width.byte_len();
                        for k in 0..byte_len {
                            let shift = ((byte_len - 1 - k) * 8) as u8;
                            if shift == 0 {
                                asm.push(A64Inst::StrU8 {
                                    rt: SCRATCH_C,
                                    rn: SCRATCH_A,
                                    byte_offset: k as u16,
                                });
                            } else {
                                asm.push(A64Inst::LsrImm {
                                    rd: SCRATCH_B,
                                    rn: SCRATCH_C,
                                    shamt: shift,
                                });
                                asm.push(A64Inst::StrU8 {
                                    rt: SCRATCH_B,
                                    rn: SCRATCH_A,
                                    byte_offset: k as u16,
                                });
                            }
                        }
                    }
                }
                if *region == MirMemRegion::MmioVolatile {
                    asm.push(A64Inst::Dmb(A64BarrierOpt::Sy));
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
            MirInst::Call {
                dst,
                callee_idx,
                callee_hash,
                is_store_world: _,
                args,
            } => {
                let Some(table) = callees else {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "Call",
                        detail: "leaf AArch64 shared_ra kit requires linked callee table"
                            .to_string(),
                    });
                };
                let callee = table.get(callee_idx).ok_or_else(|| {
                    SharedRaError::InvalidMir {
                        detail: format!(
                            "AArch64 call site references unknown callee_idx {callee_idx}"
                        ),
                    }
                })?;
                if callee.callee_hash != *callee_hash {
                    return Err(SharedRaError::InvalidMir {
                        detail: format!(
                            "AArch64 callee `{}` (idx {callee_idx}) hash mismatch: expected `{callee_hash}`, got `{}`",
                            callee.name, callee.callee_hash
                        ),
                    });
                }
                if args.len() != callee.arity || args.len() > reg_file.arg_regs.len() {
                    return Err(SharedRaError::InvalidMir {
                        detail: format!(
                            "AArch64 call to `{}` passes {} args, callee expects {}",
                            callee.name,
                            args.len(),
                            callee.arity
                        ),
                    });
                }
                let mut arg_moves = Vec::with_capacity(args.len());
                for (i, &arg) in args.iter().enumerate() {
                    let src = match loc_of(arg) {
                        AssignedLoc::Reg(p) => CopyLoc::Reg(p),
                        AssignedLoc::Spill(off) => CopyLoc::Spill(off),
                        AssignedLoc::Const(c) => CopyLoc::Const(c),
                        AssignedLoc::Dead => CopyLoc::Const(0),
                    };
                    arg_moves.push(ParallelMove {
                        dst: CopyLoc::Reg(reg_file.arg_regs[i]),
                        src,
                    });
                }
                let resolved = resolve_parallel_copies(&arg_moves, phys_from_a64(SCRATCH_A))?;
                for step in resolved {
                    match step {
                        ResolvedMove::Copy { dst, src } => emit_a64_copy_move(asm, dst, src)?,
                    }
                }
                asm.call(*callee_idx, callee_hash.clone());
                emit_a64_store_loc(asm, A64Reg::X0, loc_of(*dst))
            }
        }
    }
}

/// Compile a `MirFunc` (with optional linked `call_sw` callees and fact environment)
/// directly to AAPCS64 machine bytes using `shared_ra` + [`Aarch64BackendKit`].
pub fn compile_linked_mir_to_aarch64(
    func: &MirFunc,
    callees: &[Aarch64LinkedCallee],
    policy: RegAllocPolicy,
    facts_env: Option<&FactEnvironment>,
) -> Result<Aarch64LinkedMirArtifact, SharedRaError> {
    func.validate()?;
    let mut lowered_mir = func.clone();
    let elision = match facts_env {
        Some(env) => apply_fact_elisions(&mut lowered_mir, env)?,
        None => ElisionReport::empty(),
    };
    let liveness = analyze_liveness(&lowered_mir);
    let kit = Aarch64BackendKit;
    let reg_file = kit.reg_file();
    let alloc = allocate_registers(&lowered_mir, &liveness, &reg_file, policy)?;
    let callee_opt = if callees.is_empty() {
        None
    } else {
        Some(callees)
    };
    kit.emit_lowered_with_callees(&lowered_mir, &alloc, elision, callee_opt)
}

/// Compile a parsed leaf [`StoreWorldSsaProgram`] via `shared_ra` + [`Aarch64BackendKit`],
/// producing AAPCS64 machine bytes, `noble-store-world-locations/v2` [`LocationReport`], and
/// explicit AAPCS64 frame/callee-saved accounting.
pub fn compile_store_world_to_aarch64(
    prog: &StoreWorldSsaProgram,
    policy: RegAllocPolicy,
) -> Result<Aarch64StoreWorldArtifact, SharedRaError> {
    compile_linked_store_world_to_aarch64(prog, &[], policy)
}

/// Compile a parsed [`StoreWorldSsaProgram`] (including linked `call_sw` / `call` callees)
/// via `shared_ra` + [`Aarch64BackendKit`], producing a self-contained linked PIC AArch64
/// image, `noble-store-world-locations/v2` [`LocationReport`], call-site descriptors, and
/// closed static stack bound.
pub fn compile_linked_store_world_to_aarch64(
    prog: &StoreWorldSsaProgram,
    callees: &[Aarch64LinkedCallee],
    policy: RegAllocPolicy,
) -> Result<Aarch64StoreWorldArtifact, SharedRaError> {
    let mir = MirFunc::from_store_world_program(prog)?;
    let linked = compile_linked_mir_to_aarch64(&mir, callees, policy, None)?;
    let locations = build_locations_v2_report(
        prog,
        &mir,
        &linked.lowered.alloc_result,
        &linked.lowered.text_bytes,
        linked.lowered.epilogue_offset,
        &linked.lowered.loop_offsets,
    )?;
    Ok(Aarch64StoreWorldArtifact {
        lowered: linked.lowered,
        locations,
        aarch64_abi_frame: linked.aarch64_abi_frame,
        call_sites: linked.call_sites,
        callee_placements: linked.callee_placements,
        static_stack_bound_bytes: linked.static_stack_bound_bytes,
    })
}

/// Parse and compile a leaf `.nssa` `StoreWorld` source string via `shared_ra` +
/// [`Aarch64BackendKit`], producing AAPCS64 bytes and a `locations/v2` report.
pub fn compile_store_world_ssa_to_aarch64_ra(
    source: &str,
    policy: RegAllocPolicy,
) -> Result<Aarch64StoreWorldArtifact, SharedRaError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(source, &reg).map_err(|e| SharedRaError::ParseFailed {
        detail: format!("{}: {}", e.code, e.message),
    })?;
    compile_store_world_to_aarch64(&prog, policy)
}
