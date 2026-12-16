#![forbid(unsafe_code)]
//! Single-Source Exhaustive ISA Property Tables for x86-64 ([`X86Inst`] / [`RegAllocInst`])
//! and AArch64 ([`A64Inst`]).
//!
//! **Strict Structural Invariants:**
//! - `#![forbid(unsafe_code)]` and ZERO `#[allow(...)]` lint suppressions.
//! - ZERO `_ =>` catch-all wildcard arms on [`X86Inst`], [`AluOp`], [`CondCode`], or [`A64Inst`]:
//!   adding ANY new instruction variant is a **compile error** until its exact architectural flag,
//!   `SP`-vs-`XZR`, PC-relative anchor, immediate-width, control-flow, and constant-time timing
//!   hazard properties are classified in this single authoritative table.
//! - Derived predicates such as [`X86InstSpec::kills_all_cond_flags`] and
//!   [`X86InstSpec::may_modify_cond_flags`] are computed strictly from the exact flag bitmasks
//!   (`flags_written`, `flags_preserved`, `flags_undef`) — NEVER hand-duplicated across passes.

use crate::aarch64_typed::{A64Inst, A64PairMode, A64Reg};
use crate::x86_typed::{AluOp, CondCode, Gpr, RegAllocInst};

/// Canonical alias for the typed x86-64 LAP instruction enum classified by [`x86_inst_spec`].
pub type X86Inst = RegAllocInst;

/// Exact architectural x86-64 RFLAGS arithmetic/condition-code bitmask (`{CF, ZF, SF, OF, PF, AF}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FlagMask(u8);

impl FlagMask {
    /// Empty flag set (`0`).
    pub const EMPTY: Self = Self(0);
    /// Carry Flag (`RFLAGS` bit 0).
    pub const CF: Self = Self(1 << 0);
    /// Zero Flag (`RFLAGS` bit 6).
    pub const ZF: Self = Self(1 << 1);
    /// Sign Flag (`RFLAGS` bit 7).
    pub const SF: Self = Self(1 << 2);
    /// Overflow Flag (`RFLAGS` bit 11).
    pub const OF: Self = Self(1 << 3);
    /// Parity Flag (`RFLAGS` bit 2).
    pub const PF: Self = Self(1 << 4);
    /// Auxiliary Carry Flag (`RFLAGS` bit 4 — not tested by `Jcc`/`Setcc`/`Cmovcc`).
    pub const AF: Self = Self(1 << 5);

    /// All five architectural condition-code flags (`CF | ZF | SF | OF | PF`).
    pub const ALL_COND_FLAGS: Self =
        Self(Self::CF.0 | Self::ZF.0 | Self::SF.0 | Self::OF.0 | Self::PF.0);

    /// All six architectural arithmetic status flags (`CF | ZF | SF | OF | PF | AF`).
    pub const ALL_ARITH_FLAGS: Self = Self(Self::ALL_COND_FLAGS.0 | Self::AF.0);

    /// Raw bit representation.
    pub const fn bits(self) -> u8 {
        self.0
    }

    /// Returns `true` iff no flag bits are set.
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Bitwise union (`self | other`).
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Bitwise intersection (`self & other`).
    pub const fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Bitwise set difference (`self & !other`).
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    /// Returns `true` iff every bit in `other` is set in `self`.
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    /// Returns `true` iff `self` and `other` share at least one flag bit.
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    /// Restrict this bitmask to the five condition-code flags (`ALL_COND_FLAGS`).
    pub const fn cond_flags_only(self) -> Self {
        self.intersect(Self::ALL_COND_FLAGS)
    }
}

/// Immediate operand width & extension contract for an x86-64 instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ImmWidthContract {
    /// Instruction carries no user immediate operand (or only memory displacements).
    None,
    /// 8-bit immediate (`imm8` / `rel8` / shift count `0..=63`).
    Imm8,
    /// 32-bit unsigned immediate zero-extended to 64 bits (`mov r32, imm32`).
    Zext32,
    /// 32-bit signed immediate sign-extended to 64 bits (`imm32` / `rel32`).
    Sext32,
    /// Full 64-bit immediate (`movabs r64, imm64`).
    Imm64,
}

/// Control-flow transfer class of an ISA instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ControlFlowKind {
    /// Straight-line execution continues at the next instruction.
    Fallthrough,
    /// Conditional branch (either falls through or branches to target).
    ConditionalBranch,
    /// Unconditional branch (direct or indirect; never falls through).
    UnconditionalBranch,
    /// Function call (transfers control to callee and returns to next instruction).
    Call,
    /// Function return (exits current function; dead-ends intra-procedural flag liveness).
    Return,
    /// Architectural trap / exception / breakpoint (`int3`, `svc`, `hvc`, `brk`).
    Trap,
}

/// Constant-time microarchitectural timing/side-channel hazard category.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CtHazardKind {
    /// No secret-dependent control-flow, memory-address, or variable-time operand hazard.
    None,
    /// Conditional branch whose decision depends on CPU flags (`Jcc`, `B.cond`).
    BranchOnFlags,
    /// Conditional branch whose decision depends on a register value (`CBZ`, `CBNZ`).
    BranchOnReg,
    /// Indirect branch/call/return whose target PC comes from a register (`BR`, `BLR`, `RET`).
    IndirectBranchReg,
    /// Memory load/store whose effective address depends on base/index registers.
    MemAddr,
    /// Variable-latency division instruction (`UDIV`, `SDIV`).
    VariableTimeDiv,
}

/// Complete single-source architectural property record for an x86-64 [`X86Inst`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct X86InstSpec {
    /// Exact bitmask of condition flags read by this instruction.
    pub flags_read: FlagMask,
    /// Flags unconditionally written to architecturally defined values by this instruction.
    pub flags_written: FlagMask,
    /// Flags unconditionally or conditionally preserved across this instruction.
    pub flags_preserved: FlagMask,
    /// Flags left architecturally undefined (or conditionally undefined) by this instruction.
    pub flags_undef: FlagMask,
    /// `true` iff this instruction encodes an unremappable PC-relative address anchor
    /// (e.g., RIP-relative data addressing) that forbids length-changing rewrites.
    pub is_pc_relative_anchor: bool,
    /// `true` iff this instruction is a constant-time timing hazard when fed secret data
    /// (secret-dependent branch, secret memory address, indirect branch, or variable-time op).
    pub is_secret_timing_hazard_op: bool,
    /// Immediate operand width & sign/zero-extension contract.
    pub imm_width_contract: ImmWidthContract,
    /// Intra-procedural control-flow transfer class.
    pub control_flow: ControlFlowKind,
    /// Specific constant-time hazard kind (synchronized with `is_secret_timing_hazard_op`).
    pub ct_hazard_kind: CtHazardKind,
}

impl X86InstSpec {
    /// Returns `true` iff this instruction unconditionally overwrites ALL condition-code flags
    /// (`CF`, `ZF`, `SF`, `OF`, `PF`) with defined values, preserving NONE and leaving NONE
    /// undefined.
    ///
    /// Derived strictly from `(flags_written, flags_preserved, flags_undef)` — NEVER duplicated.
    pub const fn kills_all_cond_flags(&self) -> bool {
        self.flags_written.cond_flags_only().bits() == FlagMask::ALL_COND_FLAGS.bits()
            && self.flags_preserved.cond_flags_only().is_empty()
            && self.flags_undef.cond_flags_only().is_empty()
    }

    /// Returns `true` iff this instruction may write or clobber at least one condition-code flag.
    pub const fn may_modify_cond_flags(&self) -> bool {
        !self.flags_written.cond_flags_only().is_empty()
            || !self.flags_undef.cond_flags_only().is_empty()
    }

    /// Returns `true` iff this instruction reads any condition-code flag.
    pub const fn reads_cond_flags(&self) -> bool {
        !self.flags_read.is_empty()
    }
}

/// Exact bitmask of x86-64 RFLAGS read by a [`CondCode`] (exhaustive, zero `_ =>`).
pub const fn cond_code_flags_read(cc: CondCode) -> FlagMask {
    match cc {
        CondCode::Eq | CondCode::Ne => FlagMask::ZF,
        CondCode::Ult | CondCode::Uge => FlagMask::CF,
        CondCode::Ule | CondCode::Ugt => FlagMask::CF.union(FlagMask::ZF),
        CondCode::Slt | CondCode::Sge => FlagMask::SF.union(FlagMask::OF),
        CondCode::Sle | CondCode::Sgt => FlagMask::ZF.union(FlagMask::SF).union(FlagMask::OF),
    }
}

const fn alu_op_flag_masks(op: AluOp) -> (FlagMask, FlagMask) {
    match op {
        AluOp::Add | AluOp::Sub => (FlagMask::ALL_ARITH_FLAGS, FlagMask::EMPTY),
        // Intel SDM Vol. 2: AND/OR/XOR set SF, ZF, PF from result, clear OF=0 & CF=0,
        // and leave AF undefined.
        AluOp::Band | AluOp::Bor | AluOp::Bxor => (FlagMask::ALL_COND_FLAGS, FlagMask::AF),
    }
}

const fn x86_flag_preserving_spec(
    imm_width_contract: ImmWidthContract,
    control_flow: ControlFlowKind,
    ct_hazard_kind: CtHazardKind,
) -> X86InstSpec {
    X86InstSpec {
        flags_read: FlagMask::EMPTY,
        flags_written: FlagMask::EMPTY,
        flags_preserved: FlagMask::ALL_ARITH_FLAGS,
        flags_undef: FlagMask::EMPTY,
        is_pc_relative_anchor: false,
        is_secret_timing_hazard_op: !matches!(ct_hazard_kind, CtHazardKind::None),
        imm_width_contract,
        control_flow,
        ct_hazard_kind,
    }
}

/// Authoritative single-source architectural property lookup for every [`X86Inst`] variant.
///
/// Exhaustive match (ZERO `_ =>` catch-all): adding any new [`X86Inst`] variant forces an
/// explicit architectural classification here at compile time.
pub const fn x86_inst_spec(inst: &X86Inst) -> X86InstSpec {
    match *inst {
        X86Inst::PushReg(_) | X86Inst::PopReg(_) | X86Inst::MovRR { dst: _, src: _ } => {
            x86_flag_preserving_spec(
                ImmWidthContract::None,
                ControlFlowKind::Fallthrough,
                CtHazardKind::None,
            )
        }
        X86Inst::MovImm64 { dst: _, imm: _ } => x86_flag_preserving_spec(
            ImmWidthContract::Imm64,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),
        X86Inst::MovImm32Z { dst: _, imm: _ } => x86_flag_preserving_spec(
            ImmWidthContract::Zext32,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),
        X86Inst::MovImm32S { dst: _, imm: _ } => x86_flag_preserving_spec(
            ImmWidthContract::Sext32,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),
        X86Inst::XorSelf32 { dst: _ } => X86InstSpec {
            flags_read: FlagMask::EMPTY,
            flags_written: FlagMask::ALL_COND_FLAGS,
            flags_preserved: FlagMask::EMPTY,
            flags_undef: FlagMask::AF,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::None,
            control_flow: ControlFlowKind::Fallthrough,
            ct_hazard_kind: CtHazardKind::None,
        },
        X86Inst::AluRR { op, dst: _, src: _ } => {
            let (flags_written, flags_undef) = alu_op_flag_masks(op);
            X86InstSpec {
                flags_read: FlagMask::EMPTY,
                flags_written,
                flags_preserved: FlagMask::EMPTY,
                flags_undef,
                is_pc_relative_anchor: false,
                is_secret_timing_hazard_op: false,
                imm_width_contract: ImmWidthContract::None,
                control_flow: ControlFlowKind::Fallthrough,
                ct_hazard_kind: CtHazardKind::None,
            }
        }
        X86Inst::AluRI8 {
            op,
            dst: _,
            imm8: _,
        } => {
            let (flags_written, flags_undef) = alu_op_flag_masks(op);
            X86InstSpec {
                flags_read: FlagMask::EMPTY,
                flags_written,
                flags_preserved: FlagMask::EMPTY,
                flags_undef,
                is_pc_relative_anchor: false,
                is_secret_timing_hazard_op: false,
                imm_width_contract: ImmWidthContract::Imm8,
                control_flow: ControlFlowKind::Fallthrough,
                ct_hazard_kind: CtHazardKind::None,
            }
        }
        X86Inst::AluRI32 {
            op,
            dst: _,
            imm32: _,
        } => {
            let (flags_written, flags_undef) = alu_op_flag_masks(op);
            X86InstSpec {
                flags_read: FlagMask::EMPTY,
                flags_written,
                flags_preserved: FlagMask::EMPTY,
                flags_undef,
                is_pc_relative_anchor: false,
                is_secret_timing_hazard_op: false,
                imm_width_contract: ImmWidthContract::Sext32,
                control_flow: ControlFlowKind::Fallthrough,
                ct_hazard_kind: CtHazardKind::None,
            }
        }
        // Intel SDM Vol. 2: `IMUL r64, r64` writes CF & OF; SF, ZF, PF, AF are UNDEFINED.
        X86Inst::ImulRR { dst: _, src: _ } => X86InstSpec {
            flags_read: FlagMask::EMPTY,
            flags_written: FlagMask::CF.union(FlagMask::OF),
            flags_preserved: FlagMask::EMPTY,
            flags_undef: FlagMask::SF
                .union(FlagMask::ZF)
                .union(FlagMask::PF)
                .union(FlagMask::AF),
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::None,
            control_flow: ControlFlowKind::Fallthrough,
            ct_hazard_kind: CtHazardKind::None,
        },
        // Intel SDM Vol. 2: `SHL`/`SHR r64, CL` preserves ALL flags when `(CL & 63) == 0`,
        // writes CF/SF/ZF/PF when `> 0`, writes OF when `== 1`, and leaves OF/AF undef when `> 1`.
        X86Inst::ShiftCl { op: _, dst: _ } => X86InstSpec {
            flags_read: FlagMask::EMPTY,
            flags_written: FlagMask::EMPTY,
            flags_preserved: FlagMask::ALL_ARITH_FLAGS,
            flags_undef: FlagMask::OF.union(FlagMask::AF),
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::None,
            control_flow: ControlFlowKind::Fallthrough,
            ct_hazard_kind: CtHazardKind::None,
        },
        // Intel SDM Vol. 2: `SHL`/`SHR r64, 1` (`REX.W D1 /4|/5`) unconditionally sets
        // CF, OF, SF, ZF, PF and leaves only AF undefined.
        X86Inst::ShiftOne { op: _, dst: _ } => X86InstSpec {
            flags_read: FlagMask::EMPTY,
            flags_written: FlagMask::ALL_COND_FLAGS,
            flags_preserved: FlagMask::EMPTY,
            flags_undef: FlagMask::AF,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::None,
            control_flow: ControlFlowKind::Fallthrough,
            ct_hazard_kind: CtHazardKind::None,
        },
        // Intel SDM Vol. 2: `SHL`/`SHR r64, imm8`:
        // - count == 0 (or out-of-range > 63 treated fail-closed): preserves ALL flags.
        // - count == 1: writes CF, OF, SF, ZF, PF; AF undefined.
        // - count in 2..=63: writes CF, SF, ZF, PF; OF and AF undefined.
        X86Inst::ShiftImm8 {
            op: _,
            dst: _,
            shamt,
        } => {
            if shamt == 0 || shamt > 63 {
                X86InstSpec {
                    flags_read: FlagMask::EMPTY,
                    flags_written: FlagMask::EMPTY,
                    flags_preserved: FlagMask::ALL_ARITH_FLAGS,
                    flags_undef: FlagMask::EMPTY,
                    is_pc_relative_anchor: false,
                    is_secret_timing_hazard_op: false,
                    imm_width_contract: ImmWidthContract::Imm8,
                    control_flow: ControlFlowKind::Fallthrough,
                    ct_hazard_kind: CtHazardKind::None,
                }
            } else if shamt == 1 {
                X86InstSpec {
                    flags_read: FlagMask::EMPTY,
                    flags_written: FlagMask::ALL_COND_FLAGS,
                    flags_preserved: FlagMask::EMPTY,
                    flags_undef: FlagMask::AF,
                    is_pc_relative_anchor: false,
                    is_secret_timing_hazard_op: false,
                    imm_width_contract: ImmWidthContract::Imm8,
                    control_flow: ControlFlowKind::Fallthrough,
                    ct_hazard_kind: CtHazardKind::None,
                }
            } else {
                X86InstSpec {
                    flags_read: FlagMask::EMPTY,
                    flags_written: FlagMask::CF
                        .union(FlagMask::ZF)
                        .union(FlagMask::SF)
                        .union(FlagMask::PF),
                    flags_preserved: FlagMask::EMPTY,
                    flags_undef: FlagMask::OF.union(FlagMask::AF),
                    is_pc_relative_anchor: false,
                    is_secret_timing_hazard_op: false,
                    imm_width_contract: ImmWidthContract::Imm8,
                    control_flow: ControlFlowKind::Fallthrough,
                    ct_hazard_kind: CtHazardKind::None,
                }
            }
        }
        X86Inst::CmpRR { lhs: _, rhs: _ } => X86InstSpec {
            flags_read: FlagMask::EMPTY,
            flags_written: FlagMask::ALL_ARITH_FLAGS,
            flags_preserved: FlagMask::EMPTY,
            flags_undef: FlagMask::EMPTY,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::None,
            control_flow: ControlFlowKind::Fallthrough,
            ct_hazard_kind: CtHazardKind::None,
        },
        X86Inst::CmpRI8 { lhs: _, imm8: _ } | X86Inst::CmpSpillImm8 { disp: _, imm8: _ } => {
            X86InstSpec {
                flags_read: FlagMask::EMPTY,
                flags_written: FlagMask::ALL_ARITH_FLAGS,
                flags_preserved: FlagMask::EMPTY,
                flags_undef: FlagMask::EMPTY,
                is_pc_relative_anchor: false,
                is_secret_timing_hazard_op: false,
                imm_width_contract: ImmWidthContract::Imm8,
                control_flow: ControlFlowKind::Fallthrough,
                ct_hazard_kind: CtHazardKind::None,
            }
        }
        X86Inst::CmpRI32 { lhs: _, imm32: _ } | X86Inst::CmpSpillImm32 { disp: _, imm32: _ } => {
            X86InstSpec {
                flags_read: FlagMask::EMPTY,
                flags_written: FlagMask::ALL_ARITH_FLAGS,
                flags_preserved: FlagMask::EMPTY,
                flags_undef: FlagMask::EMPTY,
                is_pc_relative_anchor: false,
                is_secret_timing_hazard_op: false,
                imm_width_contract: ImmWidthContract::Sext32,
                control_flow: ControlFlowKind::Fallthrough,
                ct_hazard_kind: CtHazardKind::None,
            }
        }
        X86Inst::TestSelf(_) => X86InstSpec {
            flags_read: FlagMask::EMPTY,
            flags_written: FlagMask::ALL_COND_FLAGS,
            flags_preserved: FlagMask::EMPTY,
            flags_undef: FlagMask::AF,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::None,
            control_flow: ControlFlowKind::Fallthrough,
            ct_hazard_kind: CtHazardKind::None,
        },
        // Intel SDM Vol. 2: `INC r64` writes OF, SF, ZF, AF, PF and **preserves CF**.
        X86Inst::IncReg(_) => X86InstSpec {
            flags_read: FlagMask::EMPTY,
            flags_written: FlagMask::ZF
                .union(FlagMask::SF)
                .union(FlagMask::OF)
                .union(FlagMask::PF)
                .union(FlagMask::AF),
            flags_preserved: FlagMask::CF,
            flags_undef: FlagMask::EMPTY,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::None,
            control_flow: ControlFlowKind::Fallthrough,
            ct_hazard_kind: CtHazardKind::None,
        },
        X86Inst::SetccAl(cc) => X86InstSpec {
            flags_read: cond_code_flags_read(cc),
            flags_written: FlagMask::EMPTY,
            flags_preserved: FlagMask::ALL_ARITH_FLAGS,
            flags_undef: FlagMask::EMPTY,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::None,
            control_flow: ControlFlowKind::Fallthrough,
            ct_hazard_kind: CtHazardKind::None,
        },
        X86Inst::MovzxAl { dst: _ }
        | X86Inst::LoadSpill { dst: _, disp8: _ }
        | X86Inst::StoreSpill { disp8: _, src: _ }
        | X86Inst::LoadSpillNeg128 { dst: _ }
        | X86Inst::StoreSpillNeg128 { src: _ }
        | X86Inst::LoadSpill32 { dst: _, disp32: _ }
        | X86Inst::StoreSpill32 { disp32: _, src: _ }
        | X86Inst::Bswap32Reg(_)
        | X86Inst::Bswap64Reg(_) => x86_flag_preserving_spec(
            ImmWidthContract::None,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),
        // `Bswap16Reg` encodes `ROL r16, 8` (`66 C1 /0 08`): writes CF, leaves OF undefined
        // (count == 8 > 1), and preserves ZF, SF, PF, AF.
        X86Inst::Bswap16Reg(_) => X86InstSpec {
            flags_read: FlagMask::EMPTY,
            flags_written: FlagMask::CF,
            flags_preserved: FlagMask::ZF
                .union(FlagMask::SF)
                .union(FlagMask::PF)
                .union(FlagMask::AF),
            flags_undef: FlagMask::OF,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::None,
            control_flow: ControlFlowKind::Fallthrough,
            ct_hazard_kind: CtHazardKind::None,
        },
        X86Inst::LoadMemIdx {
            dst: _,
            base: _,
            idx: _,
        }
        | X86Inst::StoreMemIdx {
            base: _,
            idx: _,
            src: _,
        }
        | X86Inst::LoadMemIdxSubForcedRex {
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | X86Inst::StoreMemIdxSubForcedRex {
            width: _,
            base: _,
            idx: _,
            src: _,
        }
        | X86Inst::LoadMemIdxSubCompact {
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | X86Inst::StoreMemIdxSubCompact {
            width: _,
            base: _,
            idx: _,
            src: _,
        }
        | X86Inst::LoadMemDisp {
            width: _,
            dst: _,
            base: _,
            disp: _,
        }
        | X86Inst::StoreMemDisp {
            width: _,
            base: _,
            disp: _,
            src: _,
        } => x86_flag_preserving_spec(
            ImmWidthContract::None,
            ControlFlowKind::Fallthrough,
            CtHazardKind::MemAddr,
        ),
        X86Inst::JccRel32 { cc, rel32: _ } => X86InstSpec {
            flags_read: cond_code_flags_read(cc),
            flags_written: FlagMask::EMPTY,
            flags_preserved: FlagMask::ALL_ARITH_FLAGS,
            flags_undef: FlagMask::EMPTY,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: true,
            imm_width_contract: ImmWidthContract::Sext32,
            control_flow: ControlFlowKind::ConditionalBranch,
            ct_hazard_kind: CtHazardKind::BranchOnFlags,
        },
        X86Inst::JccRel8 { cc, rel8: _ } => X86InstSpec {
            flags_read: cond_code_flags_read(cc),
            flags_written: FlagMask::EMPTY,
            flags_preserved: FlagMask::ALL_ARITH_FLAGS,
            flags_undef: FlagMask::EMPTY,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: true,
            imm_width_contract: ImmWidthContract::Imm8,
            control_flow: ControlFlowKind::ConditionalBranch,
            ct_hazard_kind: CtHazardKind::BranchOnFlags,
        },
        X86Inst::JmpRel32 { rel32: _ } => x86_flag_preserving_spec(
            ImmWidthContract::Sext32,
            ControlFlowKind::UnconditionalBranch,
            CtHazardKind::None,
        ),
        X86Inst::JmpRel8 { rel8: _ } => x86_flag_preserving_spec(
            ImmWidthContract::Imm8,
            ControlFlowKind::UnconditionalBranch,
            CtHazardKind::None,
        ),
        // Callee may either preserve or clobber any RFLAGS bit; conservative fail-closed summary.
        X86Inst::CallRel32 { rel32: _ } => X86InstSpec {
            flags_read: FlagMask::EMPTY,
            flags_written: FlagMask::EMPTY,
            flags_preserved: FlagMask::ALL_ARITH_FLAGS,
            flags_undef: FlagMask::ALL_ARITH_FLAGS,
            is_pc_relative_anchor: false,
            is_secret_timing_hazard_op: false,
            imm_width_contract: ImmWidthContract::Sext32,
            control_flow: ControlFlowKind::Call,
            ct_hazard_kind: CtHazardKind::None,
        },
        X86Inst::Ret => x86_flag_preserving_spec(
            ImmWidthContract::None,
            ControlFlowKind::Return,
            CtHazardKind::None,
        ),
        X86Inst::Int3 => x86_flag_preserving_spec(
            ImmWidthContract::None,
            ControlFlowKind::Trap,
            CtHazardKind::None,
        ),
    }
}

// ============================================================================
// AArch64 (`ARMv8-A`) Exhaustive Single-Source Property Table
// ============================================================================

/// How ARMv8-A interprets 5-bit register encoding `31` (`A64Reg::SpZr`) in a given operand slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum A64Reg31Kind {
    /// Operand slot is not present on this instruction.
    Unused,
    /// Encoding `31` denotes `XZR` (reads constant public `0`; discards writes).
    Xzr,
    /// Encoding `31` denotes architectural stack pointer `SP`.
    Sp,
}

/// Per-operand `SP`-vs-`XZR` classification for an [`A64Inst`] per ARMv8-A encoding rules.
///
/// Mapping of fields to instruction operands:
/// - `rd`: destination register `rd` (or data target `rt` / `rt1` on loads, stores, `CBZ`, `CBNZ`)
/// - `rn`: first source / base-address / indirect-branch register `rn`
/// - `rm`: second source register `rm` (or second data register `rt2` on `LDP` / `STP`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct A64SpZrClass {
    pub rd: A64Reg31Kind,
    pub rn: A64Reg31Kind,
    pub rm: A64Reg31Kind,
}

impl A64SpZrClass {
    pub const NONE: Self = Self {
        rd: A64Reg31Kind::Unused,
        rn: A64Reg31Kind::Unused,
        rm: A64Reg31Kind::Unused,
    };

    pub const RD_XZR_RN_XZR_RM_XZR: Self = Self {
        rd: A64Reg31Kind::Xzr,
        rn: A64Reg31Kind::Xzr,
        rm: A64Reg31Kind::Xzr,
    };

    pub const RD_SP_RN_SP: Self = Self {
        rd: A64Reg31Kind::Sp,
        rn: A64Reg31Kind::Sp,
        rm: A64Reg31Kind::Unused,
    };

    pub const RD_XZR_RN_SP: Self = Self {
        rd: A64Reg31Kind::Xzr,
        rn: A64Reg31Kind::Sp,
        rm: A64Reg31Kind::Unused,
    };

    pub const RD_SP_RN_XZR: Self = Self {
        rd: A64Reg31Kind::Sp,
        rn: A64Reg31Kind::Xzr,
        rm: A64Reg31Kind::Unused,
    };

    pub const RD_XZR_RN_XZR: Self = Self {
        rd: A64Reg31Kind::Xzr,
        rn: A64Reg31Kind::Xzr,
        rm: A64Reg31Kind::Unused,
    };

    pub const RD_XZR_ONLY: Self = Self {
        rd: A64Reg31Kind::Xzr,
        rn: A64Reg31Kind::Unused,
        rm: A64Reg31Kind::Unused,
    };

    pub const RN_XZR_ONLY: Self = Self {
        rd: A64Reg31Kind::Unused,
        rn: A64Reg31Kind::Xzr,
        rm: A64Reg31Kind::Unused,
    };

    pub const PAIR_RT_XZR_RN_SP: Self = Self {
        rd: A64Reg31Kind::Xzr,
        rn: A64Reg31Kind::Sp,
        rm: A64Reg31Kind::Xzr,
    };
}

/// Complete single-source architectural property record for an AArch64 [`A64Inst`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct A64InstSpec {
    /// Exact ARMv8-A `SP`-vs-`XZR` interpretation for `Rd`/`Rt`, `Rn`, and `Rm`/`Rt2`.
    pub sp_operand_positions: A64SpZrClass,
    /// `true` iff this instruction unconditionally sets the architectural `NZCV` condition flags.
    pub sets_nzcv: bool,
    /// `true` iff this instruction reads the architectural `NZCV` condition flags.
    pub reads_nzcv: bool,
    /// `true` iff this instruction encodes a PC-relative address anchor (`ADR`, `ADRP`) whose
    /// byte offset would be corrupted by length-changing rewrites.
    pub is_pc_relative_anchor: bool,
    /// `true` iff this instruction is a constant-time timing hazard when fed secret operands
    /// (`UDIV`/`SDIV`, `B.cond`, `CBZ`/`CBNZ`, `BR`/`BLR`/`RET`, or load/store base address).
    pub is_secret_timing_hazard_op: bool,
    /// Intra-procedural control-flow transfer class.
    pub control_flow: ControlFlowKind,
    /// Specific constant-time hazard kind (synchronized with `is_secret_timing_hazard_op`).
    pub ct_hazard_kind: CtHazardKind,
}

const fn a64_spec(
    sp_operand_positions: A64SpZrClass,
    sets_nzcv: bool,
    reads_nzcv: bool,
    is_pc_relative_anchor: bool,
    control_flow: ControlFlowKind,
    ct_hazard_kind: CtHazardKind,
) -> A64InstSpec {
    A64InstSpec {
        sp_operand_positions,
        sets_nzcv,
        reads_nzcv,
        is_pc_relative_anchor,
        is_secret_timing_hazard_op: !matches!(ct_hazard_kind, CtHazardKind::None),
        control_flow,
        ct_hazard_kind,
    }
}

/// Authoritative single-source architectural property lookup for every [`A64Inst`] variant.
///
/// Exhaustive match (ZERO `_ =>` catch-all): adding any new [`A64Inst`] variant forces an
/// explicit ARMv8-A `SP`/`XZR`, `NZCV`, PC-relative anchor, and CT-hazard classification here
/// at compile time.
pub const fn a64_inst_spec(inst: &A64Inst) -> A64InstSpec {
    match *inst {
        // --- Group A: Shifted-register ALU (`Rd=XZR, Rn=XZR, Rm=XZR`) ---
        A64Inst::AddReg {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::SubReg {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::AndReg {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::OrrReg {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::EorReg {
            rd: _,
            rn: _,
            rm: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_RN_XZR_RM_XZR,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),
        A64Inst::AddsReg {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::SubsReg {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::AndsReg {
            rd: _,
            rn: _,
            rm: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_RN_XZR_RM_XZR,
            true,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),

        // --- Group B: Add/Sub immediate (`AddImm`/`SubImm`: `Rd=SP, Rn=SP`; `AddsImm`/`SubsImm`: `Rd=XZR, Rn=SP`) ---
        A64Inst::AddImm {
            rd: _,
            rn: _,
            imm12: _,
        }
        | A64Inst::SubImm {
            rd: _,
            rn: _,
            imm12: _,
        } => a64_spec(
            A64SpZrClass::RD_SP_RN_SP,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),
        A64Inst::AddsImm {
            rd: _,
            rn: _,
            imm12: _,
        }
        | A64Inst::SubsImm {
            rd: _,
            rn: _,
            imm12: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_RN_SP,
            true,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),

        // --- Group C: Logical immediate (`AndImm`/`OrrImm`/`EorImm`: `Rd=SP, Rn=XZR`; `AndsImm`: `Rd=XZR, Rn=XZR`) ---
        A64Inst::AndImm {
            rd: _,
            rn: _,
            imm: _,
        }
        | A64Inst::OrrImm {
            rd: _,
            rn: _,
            imm: _,
        }
        | A64Inst::EorImm {
            rd: _,
            rn: _,
            imm: _,
        } => a64_spec(
            A64SpZrClass::RD_SP_RN_XZR,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),
        A64Inst::AndsImm {
            rd: _,
            rn: _,
            imm: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_RN_XZR,
            true,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),

        // --- Group D: 2-source DP & Multiply (`Rd=XZR, Rn=XZR, Rm=XZR`) ---
        A64Inst::LslReg {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::LsrReg {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::AsrReg {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::Mul {
            rd: _,
            rn: _,
            rm: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_RN_XZR_RM_XZR,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),
        A64Inst::Udiv {
            rd: _,
            rn: _,
            rm: _,
        }
        | A64Inst::Sdiv {
            rd: _,
            rn: _,
            rm: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_RN_XZR_RM_XZR,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::VariableTimeDiv,
        ),

        // --- Group E: Immediate shifts (`Rd=XZR, Rn=XZR`) ---
        A64Inst::LslImm {
            rd: _,
            rn: _,
            shamt: _,
        }
        | A64Inst::LsrImm {
            rd: _,
            rn: _,
            shamt: _,
        }
        | A64Inst::AsrImm {
            rd: _,
            rn: _,
            shamt: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_RN_XZR,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),

        // --- Group F: Move wide (`Rd=XZR`) ---
        A64Inst::Movz {
            rd: _,
            imm16: _,
            hw: _,
        }
        | A64Inst::Movn {
            rd: _,
            imm16: _,
            hw: _,
        }
        | A64Inst::Movk {
            rd: _,
            imm16: _,
            hw: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_ONLY,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),

        // --- Group G: Conditional select (`Rd=XZR, Rn=XZR, Rm=XZR`, reads NZCV, CT-safe) ---
        A64Inst::Csinc {
            rd: _,
            rn: _,
            rm: _,
            cond: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_RN_XZR_RM_XZR,
            false,
            true,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),

        // --- Group H: Branches & Compare-and-Branch ---
        A64Inst::B { byte_offset: _ } => a64_spec(
            A64SpZrClass::NONE,
            false,
            false,
            false,
            ControlFlowKind::UnconditionalBranch,
            CtHazardKind::None,
        ),
        A64Inst::Bl { byte_offset: _ } => a64_spec(
            A64SpZrClass::NONE,
            false,
            false,
            false,
            ControlFlowKind::Call,
            CtHazardKind::None,
        ),
        A64Inst::BCond {
            cond: _,
            byte_offset: _,
        } => a64_spec(
            A64SpZrClass::NONE,
            false,
            true,
            false,
            ControlFlowKind::ConditionalBranch,
            CtHazardKind::BranchOnFlags,
        ),
        A64Inst::Cbz {
            rt: _,
            byte_offset: _,
        }
        | A64Inst::Cbnz {
            rt: _,
            byte_offset: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_ONLY,
            false,
            false,
            false,
            ControlFlowKind::ConditionalBranch,
            CtHazardKind::BranchOnReg,
        ),
        A64Inst::Br { rn: _ } => a64_spec(
            A64SpZrClass::RN_XZR_ONLY,
            false,
            false,
            false,
            ControlFlowKind::UnconditionalBranch,
            CtHazardKind::IndirectBranchReg,
        ),
        A64Inst::Blr { rn: _ } => a64_spec(
            A64SpZrClass::RN_XZR_ONLY,
            false,
            false,
            false,
            ControlFlowKind::Call,
            CtHazardKind::IndirectBranchReg,
        ),
        A64Inst::Ret { rn: _ } => a64_spec(
            A64SpZrClass::RN_XZR_ONLY,
            false,
            false,
            false,
            ControlFlowKind::Return,
            CtHazardKind::IndirectBranchReg,
        ),

        // --- Group I: Unsigned-offset loads & stores (`Rt=XZR`, base `Rn=SP`) ---
        A64Inst::LdrU8 {
            rt: _,
            rn: _,
            byte_offset: _,
        }
        | A64Inst::LdrU16 {
            rt: _,
            rn: _,
            byte_offset: _,
        }
        | A64Inst::LdrU32 {
            rt: _,
            rn: _,
            byte_offset: _,
        }
        | A64Inst::LdrU64 {
            rt: _,
            rn: _,
            byte_offset: _,
        }
        | A64Inst::StrU8 {
            rt: _,
            rn: _,
            byte_offset: _,
        }
        | A64Inst::StrU16 {
            rt: _,
            rn: _,
            byte_offset: _,
        }
        | A64Inst::StrU32 {
            rt: _,
            rn: _,
            byte_offset: _,
        }
        | A64Inst::StrU64 {
            rt: _,
            rn: _,
            byte_offset: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_RN_SP,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::MemAddr,
        ),

        // --- Group J: Load/Store Pair (`Rt1=XZR`, `Rt2=XZR`, base `Rn=SP`) ---
        A64Inst::Ldp {
            rt1: _,
            rt2: _,
            rn: _,
            byte_offset: _,
            mode: _,
        }
        | A64Inst::Stp {
            rt1: _,
            rt2: _,
            rn: _,
            byte_offset: _,
            mode: _,
        } => a64_spec(
            A64SpZrClass::PAIR_RT_XZR_RN_SP,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::MemAddr,
        ),

        // --- Group K: PC-relative addressing (`ADR` / `ADRP`, `Rd=XZR`, fixed PC anchor) ---
        A64Inst::Adr {
            rd: _,
            byte_offset: _,
        }
        | A64Inst::Adrp {
            rd: _,
            page_offset: _,
        } => a64_spec(
            A64SpZrClass::RD_XZR_ONLY,
            false,
            false,
            true,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),

        // --- Group L: Exceptions, Hints & Barriers ---
        A64Inst::Svc { imm16: _ } | A64Inst::Hvc { imm16: _ } | A64Inst::Brk { imm16: _ } => {
            a64_spec(
                A64SpZrClass::NONE,
                false,
                false,
                false,
                ControlFlowKind::Trap,
                CtHazardKind::None,
            )
        }
        A64Inst::Nop
        | A64Inst::Wfe
        | A64Inst::Wfi
        | A64Inst::Dmb(_)
        | A64Inst::Dsb(_)
        | A64Inst::Isb(_) => a64_spec(
            A64SpZrClass::NONE,
            false,
            false,
            false,
            ControlFlowKind::Fallthrough,
            CtHazardKind::None,
        ),
    }
}

// ============================================================================
// Exhaustive Single-Source Register & Spill Access Tables (x86-64 & AArch64)
// ============================================================================

/// 16-bit architectural x86-64 GPR bitmask (`bit i = Gpr::from_enc(i)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct X86RegMask(u16);

impl X86RegMask {
    pub const EMPTY: Self = Self(0);

    pub const fn of(r: Gpr) -> Self {
        Self(1u16 << (r.enc() as u32))
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains(self, r: Gpr) -> bool {
        (self.0 & (1u16 << (r.enc() as u32))) != 0
    }

    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn bits(self) -> u16 {
        self.0
    }
}

/// Complete architectural register/memory read-write summary for an [`X86Inst`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct X86RegAccess {
    /// Exact set of GPRs read by this instruction.
    pub reads: X86RegMask,
    /// Exact set of GPRs written (full or partial) by this instruction.
    pub writes: X86RegMask,
    /// Exact set of GPRs whose ALL 64 bits are unconditionally overwritten by this instruction.
    pub full_writes: X86RegMask,
    /// `Some(dst)` iff this instruction is a pure (non-memory, non-control-flow, non-SP/RBP)
    /// register instruction whose sole register side-effect is writing `dst`.
    /// Eliminating it when `dst` is dead (and flags are dead if `may_modify_cond_flags()`) is
    /// unconditionally sound and cannot suppress a fault.
    pub pure_eliminable_def: Option<Gpr>,
    /// `true` iff this instruction reads memory (stack spill or arbitrary memory).
    pub reads_mem: bool,
    /// `true` iff this instruction writes memory (stack spill or arbitrary memory).
    pub writes_mem: bool,
}

/// Classification of an [`X86Inst`] accessing the `[rbp - off]` regalloc spill frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum X86SpillAccess {
    Load { dst: Gpr, off: u32 },
    Store { off: u32, src: Gpr },
    Cmp { off: u32 },
}

const X86_SYSV_CALL_READS: X86RegMask = X86RegMask::of(Gpr::Rdi)
    .union(X86RegMask::of(Gpr::Rsi))
    .union(X86RegMask::of(Gpr::Rdx))
    .union(X86RegMask::of(Gpr::Rcx))
    .union(X86RegMask::of(Gpr::R8))
    .union(X86RegMask::of(Gpr::R9))
    .union(X86RegMask::of(Gpr::Rsp));

const X86_SYSV_CALL_CLOBBERS: X86RegMask = X86RegMask::of(Gpr::Rax)
    .union(X86RegMask::of(Gpr::Rcx))
    .union(X86RegMask::of(Gpr::Rdx))
    .union(X86RegMask::of(Gpr::Rsi))
    .union(X86RegMask::of(Gpr::Rdi))
    .union(X86RegMask::of(Gpr::R8))
    .union(X86RegMask::of(Gpr::R9))
    .union(X86RegMask::of(Gpr::R10))
    .union(X86RegMask::of(Gpr::R11));

const X86_RET_READS: X86RegMask = X86RegMask::of(Gpr::Rax)
    .union(X86RegMask::of(Gpr::Rsp))
    .union(X86RegMask::of(Gpr::Rbx))
    .union(X86RegMask::of(Gpr::Rbp))
    .union(X86RegMask::of(Gpr::R12))
    .union(X86RegMask::of(Gpr::R13))
    .union(X86RegMask::of(Gpr::R14))
    .union(X86RegMask::of(Gpr::R15));

const fn x86_is_non_frame_gpr(r: Gpr) -> bool {
    !matches!(r, Gpr::Rsp | Gpr::Rbp)
}

/// Authoritative exhaustive register/memory access summary for every [`X86Inst`] (ZERO `_ =>`).
pub const fn x86_reg_access(inst: &X86Inst) -> X86RegAccess {
    match *inst {
        X86Inst::PushReg(r) => X86RegAccess {
            reads: X86RegMask::of(r).union(X86RegMask::of(Gpr::Rsp)),
            writes: X86RegMask::of(Gpr::Rsp),
            full_writes: X86RegMask::of(Gpr::Rsp),
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: true,
        },
        X86Inst::PopReg(r) => X86RegAccess {
            reads: X86RegMask::of(Gpr::Rsp),
            writes: X86RegMask::of(r).union(X86RegMask::of(Gpr::Rsp)),
            full_writes: X86RegMask::of(r).union(X86RegMask::of(Gpr::Rsp)),
            pure_eliminable_def: None,
            reads_mem: true,
            writes_mem: false,
        },
        X86Inst::MovRR { dst, src } => X86RegAccess {
            reads: X86RegMask::of(src),
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::of(dst),
            pure_eliminable_def: if x86_is_non_frame_gpr(dst) {
                Some(dst)
            } else {
                None
            },
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::MovImm64 { dst, imm: _ }
        | X86Inst::MovImm32Z { dst, imm: _ }
        | X86Inst::MovImm32S { dst, imm: _ }
        | X86Inst::XorSelf32 { dst } => X86RegAccess {
            reads: X86RegMask::EMPTY,
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::of(dst),
            pure_eliminable_def: if x86_is_non_frame_gpr(dst) {
                Some(dst)
            } else {
                None
            },
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::AluRR { op: _, dst, src } | X86Inst::ImulRR { dst, src } => X86RegAccess {
            reads: X86RegMask::of(dst).union(X86RegMask::of(src)),
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::of(dst),
            pure_eliminable_def: if x86_is_non_frame_gpr(dst) {
                Some(dst)
            } else {
                None
            },
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::AluRI8 {
            op: _,
            dst,
            imm8: _,
        }
        | X86Inst::AluRI32 {
            op: _,
            dst,
            imm32: _,
        }
        | X86Inst::ShiftImm8 {
            op: _,
            dst,
            shamt: _,
        }
        | X86Inst::ShiftOne { op: _, dst }
        | X86Inst::IncReg(dst)
        | X86Inst::Bswap32Reg(dst)
        | X86Inst::Bswap64Reg(dst) => X86RegAccess {
            reads: X86RegMask::of(dst),
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::of(dst),
            pure_eliminable_def: if x86_is_non_frame_gpr(dst) {
                Some(dst)
            } else {
                None
            },
            reads_mem: false,
            writes_mem: false,
        },
        // `Bswap16Reg` (`ROL r16, 8`) only modifies low 16 bits, preserving upper 48 bits.
        X86Inst::Bswap16Reg(dst) => X86RegAccess {
            reads: X86RegMask::of(dst),
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: if x86_is_non_frame_gpr(dst) {
                Some(dst)
            } else {
                None
            },
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::ShiftCl { op: _, dst } => X86RegAccess {
            reads: X86RegMask::of(dst).union(X86RegMask::of(Gpr::Rcx)),
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::of(dst),
            pure_eliminable_def: if x86_is_non_frame_gpr(dst) {
                Some(dst)
            } else {
                None
            },
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::CmpRR { lhs, rhs } => X86RegAccess {
            reads: X86RegMask::of(lhs).union(X86RegMask::of(rhs)),
            writes: X86RegMask::EMPTY,
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::CmpRI8 { lhs, imm8: _ }
        | X86Inst::CmpRI32 { lhs, imm32: _ }
        | X86Inst::TestSelf(lhs) => X86RegAccess {
            reads: X86RegMask::of(lhs),
            writes: X86RegMask::EMPTY,
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::CmpSpillImm8 { disp: _, imm8: _ }
        | X86Inst::CmpSpillImm32 { disp: _, imm32: _ } => X86RegAccess {
            reads: X86RegMask::of(Gpr::Rbp),
            writes: X86RegMask::EMPTY,
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: true,
            writes_mem: false,
        },
        // `SETcc AL` only writes low 8 bits of `RAX`, preserving bits 8..63.
        X86Inst::SetccAl(_) => X86RegAccess {
            reads: X86RegMask::of(Gpr::Rax),
            writes: X86RegMask::of(Gpr::Rax),
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: Some(Gpr::Rax),
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::MovzxAl { dst } => X86RegAccess {
            reads: X86RegMask::of(Gpr::Rax),
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::of(dst),
            pure_eliminable_def: if x86_is_non_frame_gpr(dst) {
                Some(dst)
            } else {
                None
            },
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::LoadSpill { dst, disp8: _ }
        | X86Inst::LoadSpillNeg128 { dst }
        | X86Inst::LoadSpill32 { dst, disp32: _ } => X86RegAccess {
            reads: X86RegMask::of(Gpr::Rbp),
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::of(dst),
            pure_eliminable_def: None,
            reads_mem: true,
            writes_mem: false,
        },
        X86Inst::StoreSpill { disp8: _, src }
        | X86Inst::StoreSpillNeg128 { src }
        | X86Inst::StoreSpill32 { disp32: _, src } => X86RegAccess {
            reads: X86RegMask::of(Gpr::Rbp).union(X86RegMask::of(src)),
            writes: X86RegMask::EMPTY,
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: true,
        },
        X86Inst::LoadMemIdx { dst, base, idx }
        | X86Inst::LoadMemIdxSubForcedRex {
            width: _,
            dst,
            base,
            idx,
        }
        | X86Inst::LoadMemIdxSubCompact {
            width: _,
            dst,
            base,
            idx,
        } => X86RegAccess {
            reads: X86RegMask::of(base).union(X86RegMask::of(idx)),
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::of(dst),
            pure_eliminable_def: None,
            reads_mem: true,
            writes_mem: false,
        },
        X86Inst::StoreMemIdx { base, idx, src }
        | X86Inst::StoreMemIdxSubForcedRex {
            width: _,
            base,
            idx,
            src,
        }
        | X86Inst::StoreMemIdxSubCompact {
            width: _,
            base,
            idx,
            src,
        } => X86RegAccess {
            reads: X86RegMask::of(base)
                .union(X86RegMask::of(idx))
                .union(X86RegMask::of(src)),
            writes: X86RegMask::EMPTY,
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: true,
        },
        X86Inst::LoadMemDisp {
            width: _,
            dst,
            base,
            disp: _,
        } => X86RegAccess {
            reads: X86RegMask::of(base),
            writes: X86RegMask::of(dst),
            full_writes: X86RegMask::of(dst),
            pure_eliminable_def: None,
            reads_mem: true,
            writes_mem: false,
        },
        X86Inst::StoreMemDisp {
            width: _,
            base,
            disp: _,
            src,
        } => X86RegAccess {
            reads: X86RegMask::of(base).union(X86RegMask::of(src)),
            writes: X86RegMask::EMPTY,
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: true,
        },
        X86Inst::JccRel32 { cc: _, rel32: _ }
        | X86Inst::JccRel8 { cc: _, rel8: _ }
        | X86Inst::JmpRel32 { rel32: _ }
        | X86Inst::JmpRel8 { rel8: _ }
        | X86Inst::Int3 => X86RegAccess {
            reads: X86RegMask::EMPTY,
            writes: X86RegMask::EMPTY,
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: false,
        },
        X86Inst::CallRel32 { rel32: _ } => X86RegAccess {
            reads: X86_SYSV_CALL_READS,
            writes: X86_SYSV_CALL_CLOBBERS,
            full_writes: X86RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: true,
            writes_mem: true,
        },
        X86Inst::Ret => X86RegAccess {
            reads: X86_RET_READS,
            writes: X86RegMask::of(Gpr::Rsp),
            full_writes: X86RegMask::of(Gpr::Rsp),
            pure_eliminable_def: None,
            reads_mem: true,
            writes_mem: false,
        },
    }
}

/// Authoritative exhaustive `[rbp - off]` spill-frame access lookup for [`X86Inst`] (ZERO `_ =>`).
pub const fn x86_spill_access(inst: &X86Inst) -> Option<X86SpillAccess> {
    match *inst {
        X86Inst::LoadSpill { dst, disp8 } => Some(X86SpillAccess::Load {
            dst,
            off: disp8 as u32,
        }),
        X86Inst::LoadSpillNeg128 { dst } => Some(X86SpillAccess::Load { dst, off: 128 }),
        X86Inst::LoadSpill32 { dst, disp32 } => Some(X86SpillAccess::Load { dst, off: disp32 }),
        X86Inst::StoreSpill { disp8, src } => Some(X86SpillAccess::Store {
            off: disp8 as u32,
            src,
        }),
        X86Inst::StoreSpillNeg128 { src } => Some(X86SpillAccess::Store { off: 128, src }),
        X86Inst::StoreSpill32 { disp32, src } => Some(X86SpillAccess::Store { off: disp32, src }),
        X86Inst::CmpSpillImm8 { disp, imm8: _ } | X86Inst::CmpSpillImm32 { disp, imm32: _ } => {
            let off = match disp {
                crate::x86_typed::SpillDisp::Disp8(d) => d as u32,
                crate::x86_typed::SpillDisp::Disp32(d) => d,
            };
            Some(X86SpillAccess::Cmp { off })
        }
        X86Inst::PushReg(_)
        | X86Inst::PopReg(_)
        | X86Inst::MovRR { dst: _, src: _ }
        | X86Inst::MovImm64 { dst: _, imm: _ }
        | X86Inst::MovImm32Z { dst: _, imm: _ }
        | X86Inst::MovImm32S { dst: _, imm: _ }
        | X86Inst::XorSelf32 { dst: _ }
        | X86Inst::AluRR {
            op: _,
            dst: _,
            src: _,
        }
        | X86Inst::AluRI8 {
            op: _,
            dst: _,
            imm8: _,
        }
        | X86Inst::AluRI32 {
            op: _,
            dst: _,
            imm32: _,
        }
        | X86Inst::ImulRR { dst: _, src: _ }
        | X86Inst::ShiftCl { op: _, dst: _ }
        | X86Inst::ShiftImm8 {
            op: _,
            dst: _,
            shamt: _,
        }
        | X86Inst::ShiftOne { op: _, dst: _ }
        | X86Inst::CmpRR { lhs: _, rhs: _ }
        | X86Inst::CmpRI8 { lhs: _, imm8: _ }
        | X86Inst::CmpRI32 { lhs: _, imm32: _ }
        | X86Inst::TestSelf(_)
        | X86Inst::IncReg(_)
        | X86Inst::SetccAl(_)
        | X86Inst::MovzxAl { dst: _ }
        | X86Inst::LoadMemIdx {
            dst: _,
            base: _,
            idx: _,
        }
        | X86Inst::StoreMemIdx {
            base: _,
            idx: _,
            src: _,
        }
        | X86Inst::LoadMemIdxSubForcedRex {
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | X86Inst::StoreMemIdxSubForcedRex {
            width: _,
            base: _,
            idx: _,
            src: _,
        }
        | X86Inst::LoadMemIdxSubCompact {
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | X86Inst::StoreMemIdxSubCompact {
            width: _,
            base: _,
            idx: _,
            src: _,
        }
        | X86Inst::LoadMemDisp {
            width: _,
            dst: _,
            base: _,
            disp: _,
        }
        | X86Inst::StoreMemDisp {
            width: _,
            base: _,
            disp: _,
            src: _,
        }
        | X86Inst::Bswap16Reg(_)
        | X86Inst::Bswap32Reg(_)
        | X86Inst::Bswap64Reg(_)
        | X86Inst::JccRel32 { cc: _, rel32: _ }
        | X86Inst::JccRel8 { cc: _, rel8: _ }
        | X86Inst::JmpRel32 { rel32: _ }
        | X86Inst::JmpRel8 { rel8: _ }
        | X86Inst::CallRel32 { rel32: _ }
        | X86Inst::Ret
        | X86Inst::Int3 => None,
    }
}

/// 32-bit architectural AArch64 register bitmask:
/// - bits `0..=30`: `X0..=X30`
/// - bit `31`: architectural `SP` (NEVER `XZR`; `XZR` sets NO bit in any mask!)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct A64RegMask(u32);

impl A64RegMask {
    pub const EMPTY: Self = Self(0);
    pub const SP_BIT: Self = Self(1u32 << 31);

    /// Bitmask for `reg` interpreted in an operand slot classified by [`A64Reg31Kind`].
    /// `XZR` returns [`Self::EMPTY`] because reads are constant 0 and writes are discarded.
    pub const fn of_slot(reg: A64Reg, kind: A64Reg31Kind) -> Self {
        match kind {
            A64Reg31Kind::Unused => Self::EMPTY,
            A64Reg31Kind::Xzr => {
                if reg.enc() == 31 {
                    Self::EMPTY
                } else {
                    Self(1u32 << (reg.enc() as u32))
                }
            }
            A64Reg31Kind::Sp => Self(1u32 << (reg.enc() as u32)),
        }
    }

    /// Bitmask for a general-purpose register `X0..=X30` (`SpZr` returns `EMPTY`).
    pub const fn of_gpr(reg: A64Reg) -> Self {
        Self::of_slot(reg, A64Reg31Kind::Xzr)
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains_gpr(self, reg: A64Reg) -> bool {
        if reg.enc() == 31 {
            false
        } else {
            (self.0 & (1u32 << (reg.enc() as u32))) != 0
        }
    }

    pub const fn contains_sp(self) -> bool {
        (self.0 & (1u32 << 31)) != 0
    }

    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn bits(self) -> u32 {
        self.0
    }
}

/// Complete architectural register/memory read-write summary for an [`A64Inst`],
/// derived strictly from [`a64_inst_spec`]'s `sp_operand_positions`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct A64RegAccess {
    /// Exact set of registers (`X0..=X30` and/or `SP`, NEVER `XZR`) read by this instruction.
    pub reads: A64RegMask,
    /// Exact set of registers written (full or partial) by this instruction.
    pub writes: A64RegMask,
    /// Exact set of registers whose ALL 64 bits are unconditionally overwritten by this instruction.
    pub full_writes: A64RegMask,
    /// `Some(rd)` (`X0..=X30`) iff this instruction is a pure (non-memory, non-control-flow,
    /// non-anchor, non-SP, non-XZR) register op whose elimination when `rd` (and NZCV if
    /// `sets_nzcv`) is dead cannot suppress a fault or alter observable state.
    pub pure_eliminable_def: Option<A64Reg>,
    /// `true` iff this instruction reads memory.
    pub reads_mem: bool,
    /// `true` iff this instruction writes memory.
    pub writes_mem: bool,
}

const fn a64_eliminable_gpr(rd: A64Reg, kind: A64Reg31Kind) -> Option<A64Reg> {
    match kind {
        A64Reg31Kind::Unused => None,
        A64Reg31Kind::Sp | A64Reg31Kind::Xzr => {
            if rd.enc() < 31 {
                Some(rd)
            } else {
                None
            }
        }
    }
}

const A64_CALL_READS: A64RegMask = A64RegMask(0x0000_00ff | (1u32 << 31)); // X0..=X7 | SP
const A64_CALL_CLOBBERS: A64RegMask = A64RegMask(0x0007_ffff | (1u32 << 30)); // X0..=X18 | LR
const A64_RET_READS: A64RegMask = A64RegMask(0x7ff8_0001 | (1u32 << 31)); // X0 | X19..=X30 | SP

/// Authoritative exhaustive register/memory access summary for every [`A64Inst`] (ZERO `_ =>`),
/// strictly driven by [`a64_inst_spec`]'s `SP`-vs-`XZR` operand classifications.
pub const fn a64_reg_access(inst: &A64Inst) -> A64RegAccess {
    let sp = a64_inst_spec(inst).sp_operand_positions;
    match *inst {
        A64Inst::AddReg { rd, rn, rm }
        | A64Inst::AddsReg { rd, rn, rm }
        | A64Inst::SubReg { rd, rn, rm }
        | A64Inst::SubsReg { rd, rn, rm }
        | A64Inst::AndReg { rd, rn, rm }
        | A64Inst::OrrReg { rd, rn, rm }
        | A64Inst::EorReg { rd, rn, rm }
        | A64Inst::AndsReg { rd, rn, rm }
        | A64Inst::LslReg { rd, rn, rm }
        | A64Inst::LsrReg { rd, rn, rm }
        | A64Inst::AsrReg { rd, rn, rm }
        | A64Inst::Mul { rd, rn, rm }
        | A64Inst::Csinc {
            rd,
            rn,
            rm,
            cond: _,
        } => {
            let w = A64RegMask::of_slot(rd, sp.rd);
            A64RegAccess {
                reads: A64RegMask::of_slot(rn, sp.rn).union(A64RegMask::of_slot(rm, sp.rm)),
                writes: w,
                full_writes: w,
                pure_eliminable_def: a64_eliminable_gpr(rd, sp.rd),
                reads_mem: false,
                writes_mem: false,
            }
        }
        A64Inst::Udiv { rd, rn, rm } | A64Inst::Sdiv { rd, rn, rm } => {
            let w = A64RegMask::of_slot(rd, sp.rd);
            A64RegAccess {
                reads: A64RegMask::of_slot(rn, sp.rn).union(A64RegMask::of_slot(rm, sp.rm)),
                writes: w,
                full_writes: w,
                pure_eliminable_def: None,
                reads_mem: false,
                writes_mem: false,
            }
        }
        A64Inst::AddImm { rd, rn, imm12: _ }
        | A64Inst::AddsImm { rd, rn, imm12: _ }
        | A64Inst::SubImm { rd, rn, imm12: _ }
        | A64Inst::SubsImm { rd, rn, imm12: _ }
        | A64Inst::AndImm { rd, rn, imm: _ }
        | A64Inst::OrrImm { rd, rn, imm: _ }
        | A64Inst::EorImm { rd, rn, imm: _ }
        | A64Inst::AndsImm { rd, rn, imm: _ }
        | A64Inst::LslImm { rd, rn, shamt: _ }
        | A64Inst::LsrImm { rd, rn, shamt: _ }
        | A64Inst::AsrImm { rd, rn, shamt: _ } => {
            let w = A64RegMask::of_slot(rd, sp.rd);
            A64RegAccess {
                reads: A64RegMask::of_slot(rn, sp.rn),
                writes: w,
                full_writes: w,
                pure_eliminable_def: a64_eliminable_gpr(rd, sp.rd),
                reads_mem: false,
                writes_mem: false,
            }
        }
        A64Inst::Movz {
            rd,
            imm16: _,
            hw: _,
        }
        | A64Inst::Movn {
            rd,
            imm16: _,
            hw: _,
        } => {
            let w = A64RegMask::of_slot(rd, sp.rd);
            A64RegAccess {
                reads: A64RegMask::EMPTY,
                writes: w,
                full_writes: w,
                pure_eliminable_def: a64_eliminable_gpr(rd, sp.rd),
                reads_mem: false,
                writes_mem: false,
            }
        }
        // `MOVK` preserves the other 48 bits of `rd` -> reads `rd`, NOT a full 64-bit overwrite!
        A64Inst::Movk {
            rd,
            imm16: _,
            hw: _,
        } => {
            let rw = A64RegMask::of_slot(rd, sp.rd);
            A64RegAccess {
                reads: rw,
                writes: rw,
                full_writes: A64RegMask::EMPTY,
                pure_eliminable_def: a64_eliminable_gpr(rd, sp.rd),
                reads_mem: false,
                writes_mem: false,
            }
        }
        A64Inst::Adr {
            rd,
            byte_offset: _,
        }
        | A64Inst::Adrp {
            rd,
            page_offset: _,
        } => {
            let w = A64RegMask::of_slot(rd, sp.rd);
            A64RegAccess {
                reads: A64RegMask::EMPTY,
                writes: w,
                full_writes: w,
                pure_eliminable_def: None,
                reads_mem: false,
                writes_mem: false,
            }
        }
        A64Inst::LdrU8 {
            rt,
            rn,
            byte_offset: _,
        }
        | A64Inst::LdrU16 {
            rt,
            rn,
            byte_offset: _,
        }
        | A64Inst::LdrU32 {
            rt,
            rn,
            byte_offset: _,
        }
        | A64Inst::LdrU64 {
            rt,
            rn,
            byte_offset: _,
        } => {
            let w = A64RegMask::of_slot(rt, sp.rd);
            A64RegAccess {
                reads: A64RegMask::of_slot(rn, sp.rn),
                writes: w,
                full_writes: w,
                pure_eliminable_def: None,
                reads_mem: true,
                writes_mem: false,
            }
        }
        A64Inst::StrU8 {
            rt,
            rn,
            byte_offset: _,
        }
        | A64Inst::StrU16 {
            rt,
            rn,
            byte_offset: _,
        }
        | A64Inst::StrU32 {
            rt,
            rn,
            byte_offset: _,
        }
        | A64Inst::StrU64 {
            rt,
            rn,
            byte_offset: _,
        } => A64RegAccess {
            reads: A64RegMask::of_slot(rt, sp.rd).union(A64RegMask::of_slot(rn, sp.rn)),
            writes: A64RegMask::EMPTY,
            full_writes: A64RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: true,
        },
        A64Inst::Ldp {
            rt1,
            rt2,
            rn,
            byte_offset: _,
            mode,
        } => {
            let base = A64RegMask::of_slot(rn, sp.rn);
            let wb = match mode {
                A64PairMode::SignedOffset => A64RegMask::EMPTY,
                A64PairMode::PreIndex | A64PairMode::PostIndex => base,
            };
            let w = A64RegMask::of_slot(rt1, sp.rd)
                .union(A64RegMask::of_slot(rt2, sp.rm))
                .union(wb);
            A64RegAccess {
                reads: base,
                writes: w,
                full_writes: w,
                pure_eliminable_def: None,
                reads_mem: true,
                writes_mem: false,
            }
        }
        A64Inst::Stp {
            rt1,
            rt2,
            rn,
            byte_offset: _,
            mode,
        } => {
            let base = A64RegMask::of_slot(rn, sp.rn);
            let wb = match mode {
                A64PairMode::SignedOffset => A64RegMask::EMPTY,
                A64PairMode::PreIndex | A64PairMode::PostIndex => base,
            };
            A64RegAccess {
                reads: A64RegMask::of_slot(rt1, sp.rd)
                    .union(A64RegMask::of_slot(rt2, sp.rm))
                    .union(base),
                writes: wb,
                full_writes: wb,
                pure_eliminable_def: None,
                reads_mem: false,
                writes_mem: true,
            }
        }
        A64Inst::Cbz { rt, byte_offset: _ } | A64Inst::Cbnz { rt, byte_offset: _ } => A64RegAccess {
            reads: A64RegMask::of_slot(rt, sp.rd),
            writes: A64RegMask::EMPTY,
            full_writes: A64RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: false,
        },
        A64Inst::Br { rn } => A64RegAccess {
            reads: A64RegMask::of_slot(rn, sp.rn),
            writes: A64RegMask::EMPTY,
            full_writes: A64RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: false,
        },
        A64Inst::Blr { rn } => A64RegAccess {
            reads: A64_CALL_READS.union(A64RegMask::of_slot(rn, sp.rn)),
            writes: A64_CALL_CLOBBERS,
            full_writes: A64RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: true,
            writes_mem: true,
        },
        A64Inst::Bl { byte_offset: _ } => A64RegAccess {
            reads: A64_CALL_READS,
            writes: A64_CALL_CLOBBERS,
            full_writes: A64RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: true,
            writes_mem: true,
        },
        A64Inst::Ret { rn } => A64RegAccess {
            reads: A64_RET_READS.union(A64RegMask::of_slot(rn, sp.rn)),
            writes: A64RegMask::EMPTY,
            full_writes: A64RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: false,
        },
        A64Inst::B { byte_offset: _ }
        | A64Inst::BCond {
            cond: _,
            byte_offset: _,
        }
        | A64Inst::Svc { imm16: _ }
        | A64Inst::Hvc { imm16: _ }
        | A64Inst::Brk { imm16: _ }
        | A64Inst::Nop
        | A64Inst::Wfe
        | A64Inst::Wfi
        | A64Inst::Dmb(_)
        | A64Inst::Dsb(_)
        | A64Inst::Isb(_) => A64RegAccess {
            reads: A64RegMask::EMPTY,
            writes: A64RegMask::EMPTY,
            full_writes: A64RegMask::EMPTY,
            pure_eliminable_def: None,
            reads_mem: false,
            writes_mem: false,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aarch64_typed::{A64BarrierOpt, A64Cond, A64PairMode, A64Reg};
    use crate::x86_typed::{DispKind, Gpr, MemWidth, ShiftOp, SpillDisp, SubWidth};

    #[test]
    fn x86_exact_hardware_flag_semantics_verified() {
        // 1. `IncReg` preserves CF, writes ZF/SF/OF/PF/AF, undef EMPTY, does NOT kill all cond flags.
        let inc_spec = x86_inst_spec(&X86Inst::IncReg(Gpr::Rax));
        assert_eq!(inc_spec.flags_preserved, FlagMask::CF);
        assert_eq!(
            inc_spec.flags_written,
            FlagMask::ZF
                .union(FlagMask::SF)
                .union(FlagMask::OF)
                .union(FlagMask::PF)
                .union(FlagMask::AF)
        );
        assert_eq!(inc_spec.flags_undef, FlagMask::EMPTY);
        assert!(!inc_spec.kills_all_cond_flags());
        assert!(inc_spec.may_modify_cond_flags());

        // 2. `ShiftImm8 { shamt: 0 }` preserves ALL flags and does NOT modify or kill cond flags.
        for op in ShiftOp::ALL {
            let sh0 = x86_inst_spec(&X86Inst::ShiftImm8 {
                op,
                dst: Gpr::Rdi,
                shamt: 0,
            });
            assert_eq!(sh0.flags_written, FlagMask::EMPTY);
            assert!(sh0.flags_preserved.contains(FlagMask::ALL_COND_FLAGS));
            assert_eq!(sh0.flags_undef, FlagMask::EMPTY);
            assert!(!sh0.kills_all_cond_flags());
            assert!(!sh0.may_modify_cond_flags());
            assert_eq!(sh0.imm_width_contract, ImmWidthContract::Imm8);
        }

        // 3. `ShiftImm8 { shamt: 1 }` and `ShiftOne` write all 5 cond flags (AF undef).
        for op in ShiftOp::ALL {
            let sh1 = x86_inst_spec(&X86Inst::ShiftImm8 {
                op,
                dst: Gpr::Rdi,
                shamt: 1,
            });
            let shone = x86_inst_spec(&X86Inst::ShiftOne { op, dst: Gpr::Rdi });
            assert_eq!(sh1.flags_written, FlagMask::ALL_COND_FLAGS);
            assert_eq!(sh1.flags_preserved, FlagMask::EMPTY);
            assert_eq!(sh1.flags_undef, FlagMask::AF);
            assert!(sh1.kills_all_cond_flags());
            assert_eq!(shone.flags_written, sh1.flags_written);
            assert_eq!(shone.flags_preserved, sh1.flags_preserved);
            assert_eq!(shone.flags_undef, sh1.flags_undef);
            assert!(shone.kills_all_cond_flags());
            assert_eq!(shone.imm_width_contract, ImmWidthContract::None);
        }

        // 4. `ShiftImm8 { shamt >= 2 }` leaves OF/AF undef -> does NOT kill all cond flags.
        for shamt in [2u8, 7, 31, 63] {
            let shn = x86_inst_spec(&X86Inst::ShiftImm8 {
                op: ShiftOp::Shl,
                dst: Gpr::Rdi,
                shamt,
            });
            assert!(shn.flags_undef.contains(FlagMask::OF));
            assert!(!shn.kills_all_cond_flags());
            assert!(shn.may_modify_cond_flags());
        }

        // 5. `ShiftCl` conditionally preserves ALL flags (when CL & 63 == 0) and undefs OF/AF.
        for op in ShiftOp::ALL {
            let shcl = x86_inst_spec(&X86Inst::ShiftCl { op, dst: Gpr::Rax });
            assert_eq!(shcl.flags_written, FlagMask::EMPTY);
            assert!(shcl.flags_preserved.contains(FlagMask::ALL_COND_FLAGS));
            assert!(shcl.flags_undef.contains(FlagMask::OF));
            assert!(!shcl.kills_all_cond_flags());
            assert!(shcl.may_modify_cond_flags());
        }

        // 6. `ImulRR` writes CF/OF and leaves SF/ZF/PF/AF undefined -> does NOT kill all cond flags.
        let imul = x86_inst_spec(&X86Inst::ImulRR {
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        });
        assert_eq!(imul.flags_written, FlagMask::CF.union(FlagMask::OF));
        assert_eq!(
            imul.flags_undef,
            FlagMask::SF
                .union(FlagMask::ZF)
                .union(FlagMask::PF)
                .union(FlagMask::AF)
        );
        assert!(!imul.kills_all_cond_flags());
        assert!(imul.may_modify_cond_flags());

        // 7. `AluRR`, `AluRI8`, `AluRI32`, `CmpRR`, `CmpRI8`, `CmpRI32`, `CmpSpill*`,
        //    `XorSelf32`, and `TestSelf` ALL kill all condition flags.
        for op in AluOp::ALL {
            assert!(x86_inst_spec(&X86Inst::AluRR {
                op,
                dst: Gpr::Rax,
                src: Gpr::Rdx,
            })
            .kills_all_cond_flags());
            let ri8 = x86_inst_spec(&X86Inst::AluRI8 {
                op,
                dst: Gpr::Rax,
                imm8: 5,
            });
            assert!(ri8.kills_all_cond_flags());
            assert_eq!(ri8.imm_width_contract, ImmWidthContract::Imm8);

            let ri32 = x86_inst_spec(&X86Inst::AluRI32 {
                op,
                dst: Gpr::Rax,
                imm32: 1024,
            });
            assert!(ri32.kills_all_cond_flags());
            assert_eq!(ri32.imm_width_contract, ImmWidthContract::Sext32);
        }
        assert!(x86_inst_spec(&X86Inst::CmpRR {
            lhs: Gpr::Rdi,
            rhs: Gpr::Rsi,
        })
        .kills_all_cond_flags());
        assert!(x86_inst_spec(&X86Inst::CmpRI8 {
            lhs: Gpr::Rdi,
            imm8: 0,
        })
        .kills_all_cond_flags());
        assert!(x86_inst_spec(&X86Inst::CmpRI32 {
            lhs: Gpr::Rdi,
            imm32: 1000,
        })
        .kills_all_cond_flags());
        assert!(x86_inst_spec(&X86Inst::CmpSpillImm8 {
            disp: SpillDisp::Disp8(8),
            imm8: 0,
        })
        .kills_all_cond_flags());
        assert!(x86_inst_spec(&X86Inst::CmpSpillImm32 {
            disp: SpillDisp::Disp32(256),
            imm32: 0,
        })
        .kills_all_cond_flags());
        assert!(x86_inst_spec(&X86Inst::XorSelf32 { dst: Gpr::Rax }).kills_all_cond_flags());
        assert!(x86_inst_spec(&X86Inst::TestSelf(Gpr::Rax)).kills_all_cond_flags());

        // 8. `Bswap16Reg` (`ROL r16, 8`) writes CF, undefs OF, preserves ZF/SF/PF/AF;
        //    `Bswap32Reg` / `Bswap64Reg` preserve all flags.
        let bs16 = x86_inst_spec(&X86Inst::Bswap16Reg(Gpr::Rax));
        assert_eq!(bs16.flags_written, FlagMask::CF);
        assert_eq!(bs16.flags_undef, FlagMask::OF);
        assert!(!bs16.kills_all_cond_flags());
        assert!(bs16.may_modify_cond_flags());
        assert!(!x86_inst_spec(&X86Inst::Bswap32Reg(Gpr::Rax)).may_modify_cond_flags());
        assert!(!x86_inst_spec(&X86Inst::Bswap64Reg(Gpr::Rax)).may_modify_cond_flags());

        // 9. Exact `CondCode` flag reads + `Jcc` / `Setcc` timing hazard distinction.
        for cc in CondCode::ALL {
            let expected_read = cond_code_flags_read(cc);
            assert!(!expected_read.is_empty());
            assert!(FlagMask::ALL_COND_FLAGS.contains(expected_read));

            let jcc32 = x86_inst_spec(&X86Inst::JccRel32 { cc, rel32: 0 });
            assert_eq!(jcc32.flags_read, expected_read);
            assert!(jcc32.is_secret_timing_hazard_op);
            assert_eq!(jcc32.ct_hazard_kind, CtHazardKind::BranchOnFlags);
            assert_eq!(jcc32.imm_width_contract, ImmWidthContract::Sext32);

            let jcc8 = x86_inst_spec(&X86Inst::JccRel8 { cc, rel8: 0 });
            assert_eq!(jcc8.flags_read, expected_read);
            assert!(jcc8.is_secret_timing_hazard_op);
            assert_eq!(jcc8.imm_width_contract, ImmWidthContract::Imm8);

            let setcc = x86_inst_spec(&X86Inst::SetccAl(cc));
            assert_eq!(setcc.flags_read, expected_read);
            assert!(!setcc.is_secret_timing_hazard_op);
        }

        // 10. Immediate width contracts across MOV variants.
        assert_eq!(
            x86_inst_spec(&X86Inst::MovImm64 {
                dst: Gpr::Rax,
                imm: 1
            })
            .imm_width_contract,
            ImmWidthContract::Imm64
        );
        assert_eq!(
            x86_inst_spec(&X86Inst::MovImm32Z {
                dst: Gpr::Rax,
                imm: 1
            })
            .imm_width_contract,
            ImmWidthContract::Zext32
        );
        assert_eq!(
            x86_inst_spec(&X86Inst::MovImm32S {
                dst: Gpr::Rax,
                imm: -1
            })
            .imm_width_contract,
            ImmWidthContract::Sext32
        );

        // 11. Indexed/displaced memory ops are secret-address timing hazards; fixed spills are not.
        for mem_op in [
            X86Inst::LoadMemIdx {
                dst: Gpr::Rax,
                base: Gpr::Rdi,
                idx: Gpr::Rsi,
            },
            X86Inst::StoreMemIdx {
                base: Gpr::Rdi,
                idx: Gpr::Rsi,
                src: Gpr::Rax,
            },
            X86Inst::LoadMemIdxSubForcedRex {
                width: SubWidth::U8,
                dst: Gpr::Rax,
                base: Gpr::Rdi,
                idx: Gpr::Rsi,
            },
            X86Inst::StoreMemIdxSubCompact {
                width: SubWidth::U16,
                base: Gpr::Rdi,
                idx: Gpr::Rsi,
                src: Gpr::Rax,
            },
            X86Inst::LoadMemDisp {
                width: MemWidth::U64,
                dst: Gpr::Rax,
                base: Gpr::Rdi,
                disp: DispKind::Zero,
            },
            X86Inst::StoreMemDisp {
                width: MemWidth::U32,
                base: Gpr::Rdi,
                disp: DispKind::Disp8(4),
                src: Gpr::Rax,
            },
        ] {
            let s = x86_inst_spec(&mem_op);
            assert!(s.is_secret_timing_hazard_op);
            assert_eq!(s.ct_hazard_kind, CtHazardKind::MemAddr);
        }
        assert!(
            !x86_inst_spec(&X86Inst::LoadSpill {
                dst: Gpr::Rax,
                disp8: 8
            })
            .is_secret_timing_hazard_op
        );
    }

    #[test]
    fn a64_exact_sp_vs_xzr_nzcv_anchor_and_hazard_semantics_verified() {
        // 1. `AddImm`/`SubImm` use SP on BOTH `Rd` and `Rn`; `AddsImm`/`SubsImm` use `Rd=XZR, Rn=SP`.
        for ins in [
            A64Inst::AddImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12: 16,
            },
            A64Inst::SubImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12: 16,
            },
        ] {
            let s = a64_inst_spec(&ins);
            assert_eq!(s.sp_operand_positions.rd, A64Reg31Kind::Sp);
            assert_eq!(s.sp_operand_positions.rn, A64Reg31Kind::Sp);
            assert!(!s.sets_nzcv);
        }
        for ins in [
            A64Inst::AddsImm {
                rd: A64Reg::XZR,
                rn: A64Reg::SP,
                imm12: 0,
            },
            A64Inst::SubsImm {
                rd: A64Reg::XZR,
                rn: A64Reg::SP,
                imm12: 0,
            },
        ] {
            let s = a64_inst_spec(&ins);
            assert_eq!(s.sp_operand_positions.rd, A64Reg31Kind::Xzr);
            assert_eq!(s.sp_operand_positions.rn, A64Reg31Kind::Sp);
            assert!(s.sets_nzcv);
        }

        // 2. Logical immediate: `AndImm`/`OrrImm`/`EorImm` have `Rd=SP, Rn=XZR`; `AndsImm` has `Rd=XZR, Rn=XZR`.
        for ins in [
            A64Inst::AndImm {
                rd: A64Reg::SP,
                rn: A64Reg::X0,
                imm: 0xff,
            },
            A64Inst::OrrImm {
                rd: A64Reg::SP,
                rn: A64Reg::X0,
                imm: 0xff,
            },
            A64Inst::EorImm {
                rd: A64Reg::SP,
                rn: A64Reg::X0,
                imm: 0xff,
            },
        ] {
            let s = a64_inst_spec(&ins);
            assert_eq!(s.sp_operand_positions.rd, A64Reg31Kind::Sp);
            assert_eq!(s.sp_operand_positions.rn, A64Reg31Kind::Xzr);
            assert!(!s.sets_nzcv);
        }
        let ands_imm = a64_inst_spec(&A64Inst::AndsImm {
            rd: A64Reg::XZR,
            rn: A64Reg::X0,
            imm: 0xff,
        });
        assert_eq!(ands_imm.sp_operand_positions.rd, A64Reg31Kind::Xzr);
        assert_eq!(ands_imm.sp_operand_positions.rn, A64Reg31Kind::Xzr);
        assert!(ands_imm.sets_nzcv);

        // 3. `AddReg`/`EorReg` use `XZR` on ALL three slots (`Rd`, `Rn`, `Rm`).
        for ins in [
            A64Inst::AddReg {
                rd: A64Reg::X0,
                rn: A64Reg::XZR,
                rm: A64Reg::XZR,
            },
            A64Inst::EorReg {
                rd: A64Reg::X0,
                rn: A64Reg::XZR,
                rm: A64Reg::XZR,
            },
        ] {
            let s = a64_inst_spec(&ins);
            assert_eq!(s.sp_operand_positions, A64SpZrClass::RD_XZR_RN_XZR_RM_XZR);
            assert!(!s.sets_nzcv);
            assert!(!s.reads_nzcv);
            assert!(!s.is_pc_relative_anchor);
            assert!(!s.is_secret_timing_hazard_op);
        }

        // 4. `Ldr*` / `Str*` / `Ldp` / `Stp` use `SP` on base `Rn` and `XZR` on data `Rt*`.
        for ins in [
            A64Inst::LdrU8 {
                rt: A64Reg::X0,
                rn: A64Reg::SP,
                byte_offset: 0,
            },
            A64Inst::LdrU64 {
                rt: A64Reg::X0,
                rn: A64Reg::SP,
                byte_offset: 0,
            },
            A64Inst::StrU64 {
                rt: A64Reg::X0,
                rn: A64Reg::SP,
                byte_offset: 0,
            },
            A64Inst::Ldp {
                rt1: A64Reg::X0,
                rt2: A64Reg::X1,
                rn: A64Reg::SP,
                byte_offset: 0,
                mode: A64PairMode::SignedOffset,
            },
            A64Inst::Stp {
                rt1: A64Reg::X0,
                rt2: A64Reg::X1,
                rn: A64Reg::SP,
                byte_offset: -16,
                mode: A64PairMode::PreIndex,
            },
        ] {
            let s = a64_inst_spec(&ins);
            assert_eq!(s.sp_operand_positions.rn, A64Reg31Kind::Sp);
            assert_eq!(s.sp_operand_positions.rd, A64Reg31Kind::Xzr);
            assert!(s.is_secret_timing_hazard_op);
            assert_eq!(s.ct_hazard_kind, CtHazardKind::MemAddr);
        }

        // 5. `Adr` & `Adrp` set `is_pc_relative_anchor = true`; non-anchors set `false`.
        assert!(
            a64_inst_spec(&A64Inst::Adr {
                rd: A64Reg::X0,
                byte_offset: 4,
            })
            .is_pc_relative_anchor
        );
        assert!(
            a64_inst_spec(&A64Inst::Adrp {
                rd: A64Reg::X0,
                page_offset: 1,
            })
            .is_pc_relative_anchor
        );
        assert!(!a64_inst_spec(&A64Inst::Nop).is_pc_relative_anchor);
        assert!(!a64_inst_spec(&A64Inst::Dmb(A64BarrierOpt::Sy)).is_pc_relative_anchor);

        // 6. Variable-time divs & conditional/indirect branches set `is_secret_timing_hazard_op`.
        for ins in [
            A64Inst::Udiv {
                rd: A64Reg::X0,
                rn: A64Reg::X1,
                rm: A64Reg::X2,
            },
            A64Inst::Sdiv {
                rd: A64Reg::X0,
                rn: A64Reg::X1,
                rm: A64Reg::X2,
            },
        ] {
            let s = a64_inst_spec(&ins);
            assert!(s.is_secret_timing_hazard_op);
            assert_eq!(s.ct_hazard_kind, CtHazardKind::VariableTimeDiv);
        }

        let bcond = a64_inst_spec(&A64Inst::BCond {
            cond: A64Cond::Eq,
            byte_offset: 4,
        });
        assert!(bcond.reads_nzcv);
        assert!(bcond.is_secret_timing_hazard_op);
        assert_eq!(bcond.ct_hazard_kind, CtHazardKind::BranchOnFlags);

        let csinc = a64_inst_spec(&A64Inst::Csinc {
            rd: A64Reg::X0,
            rn: A64Reg::X1,
            rm: A64Reg::X2,
            cond: A64Cond::Ne,
        });
        assert!(csinc.reads_nzcv);
        assert!(!csinc.is_secret_timing_hazard_op);

        for ins in [
            A64Inst::Cbz {
                rt: A64Reg::X0,
                byte_offset: 4,
            },
            A64Inst::Cbnz {
                rt: A64Reg::X0,
                byte_offset: 4,
            },
        ] {
            let s = a64_inst_spec(&ins);
            assert!(s.is_secret_timing_hazard_op);
            assert_eq!(s.ct_hazard_kind, CtHazardKind::BranchOnReg);
        }

        for ins in [
            A64Inst::Br { rn: A64Reg::X0 },
            A64Inst::Blr { rn: A64Reg::X0 },
            A64Inst::Ret { rn: A64Reg::LR },
        ] {
            let s = a64_inst_spec(&ins);
            assert!(s.is_secret_timing_hazard_op);
            assert_eq!(s.ct_hazard_kind, CtHazardKind::IndirectBranchReg);
        }
    }

    #[test]
    fn x86_and_a64_reg_access_distinguish_partial_writes_and_sp_vs_xzr() {
        // x86 partial writes (`SetccAl`, `Bswap16Reg`) MUST NOT claim `full_writes`.
        let setcc = x86_reg_access(&X86Inst::SetccAl(CondCode::Eq));
        assert!(setcc.reads.contains(Gpr::Rax));
        assert!(setcc.writes.contains(Gpr::Rax));
        assert!(setcc.full_writes.is_empty());

        let bs16 = x86_reg_access(&X86Inst::Bswap16Reg(Gpr::R8));
        assert!(bs16.reads.contains(Gpr::R8));
        assert!(bs16.writes.contains(Gpr::R8));
        assert!(bs16.full_writes.is_empty());

        // Frame pointers (`Rsp`, `Rbp`) are NEVER `pure_eliminable_def`.
        assert_eq!(
            x86_reg_access(&X86Inst::MovRR {
                dst: Gpr::Rsp,
                src: Gpr::Rbp,
            })
            .pure_eliminable_def,
            None
        );
        assert_eq!(
            x86_reg_access(&X86Inst::MovRR {
                dst: Gpr::Rax,
                src: Gpr::Rdi,
            })
            .pure_eliminable_def,
            Some(Gpr::Rax)
        );
        assert_eq!(
            x86_spill_access(&X86Inst::StoreSpillNeg128 { src: Gpr::Rax }),
            Some(X86SpillAccess::Store {
                off: 128,
                src: Gpr::Rax
            })
        );

        // AArch64: `Movk` is a partial write (`reads` includes `rd`, `full_writes` empty).
        let movk = a64_reg_access(&A64Inst::Movk {
            rd: A64Reg::X3,
            imm16: 0x1234,
            hw: 1,
        });
        assert!(movk.reads.contains_gpr(A64Reg::X3));
        assert!(movk.writes.contains_gpr(A64Reg::X3));
        assert!(movk.full_writes.is_empty());

        // AArch64: `SP` vs `XZR` in `AddImm` vs `AddReg` vs `StrU64`.
        let add_sp = a64_reg_access(&A64Inst::AddImm {
            rd: A64Reg::SP,
            rn: A64Reg::SP,
            imm12: 16,
        });
        assert!(add_sp.reads.contains_sp());
        assert!(add_sp.writes.contains_sp());
        assert_eq!(add_sp.pure_eliminable_def, None);

        let add_xzr = a64_reg_access(&A64Inst::AddReg {
            rd: A64Reg::XZR,
            rn: A64Reg::XZR,
            rm: A64Reg::X0,
        });
        assert!(!add_xzr.reads.contains_sp());
        assert!(add_xzr.reads.contains_gpr(A64Reg::X0));
        assert!(add_xzr.writes.is_empty());
        assert_eq!(add_xzr.pure_eliminable_def, None);

        let str_sp = a64_reg_access(&A64Inst::StrU64 {
            rt: A64Reg::XZR,
            rn: A64Reg::SP,
            byte_offset: 8,
        });
        assert!(str_sp.reads.contains_sp());
        assert!(!str_sp.reads.contains_gpr(A64Reg::X0));
        assert!(str_sp.writes_mem);
    }
}
