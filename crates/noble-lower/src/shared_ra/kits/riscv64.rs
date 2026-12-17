//! RISC-V 64 (`RV64IM` LP64) Backend Kit over `shared_ra` (`r[LOWRA-KITS-01]`, `r[RV64-EMIT-01]`).
//!
//! Full LP64 RISC-V 64 lowering backend:
//! - Closed, zero-`Raw` 34-constructor typed [`Rv64Inst`] enum (strict superset of all 23
//!   `Riscv64InOrderSem.RvInstr` constructors + `sll`/`slt`/`sltu`/`lhu`/`lwu`/`ld`/`sb`/`sh`/
//!   `sw`/`sd`/`ebreak`) with single-specification bidirectional 32-bit LE encoder & fail-closed
//!   decoder (`encode_rv64_word` / `decode_rv64_word`).
//! - LP64 ABI register file (`a0..=a7`, caller-saved `t3..=t6`, callee-saved `s0..=s11`,
//!   dedicated scratches `t0, t1, t2`), 16-byte aligned prologue/epilogue saving/restoring
//!   allocated `s0..=s11` and `ra`, cycle-safe parallel-copy edge & call-argument lowering,
//!   immediate ALU folding, little- & big-endian RAM loads/stores, bounded loops, stack spills,
//!   linked `call` / `call_sw` dispatch with pinned callee-hash checks and concrete `peakStackFn`
//!   accounting, automatic long-branch relaxation, `locations/v2` reports, and a deterministic
//!   decoder-driven RV64IM execution evaluator for differential parity verification.
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - Untrusted compiler output ONLY (`trust_role = "untrusted_compiler_zero_lean_emission"`,
//!   `execution_admitted = false`).
//! - ZERO `unsafe`, ZERO `#[allow]`, ZERO `HashMap`, ZERO `Deserialize` on witnesses/reports.

use std::collections::BTreeMap;

use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{parse_store_world_ssa, StoreWorldSsaProgram};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;
use serde::Serialize;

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
use crate::shared_ra::regalloc::{
    build_locations_v2_report, AssignedLoc, RegAllocPolicy, RegAllocResult,
};
use crate::shared_ra::{compile_mir_with_kit, SharedRaError, SharedRaStoreWorldArtifact};

/// 5-bit RISC-V 64 architectural integer register (`x0..=x31`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Rv64Reg {
    Zero = 0,
    Ra = 1,
    Sp = 2,
    Gp = 3,
    Tp = 4,
    T0 = 5,
    T1 = 6,
    T2 = 7,
    S0 = 8,
    S1 = 9,
    A0 = 10,
    A1 = 11,
    A2 = 12,
    A3 = 13,
    A4 = 14,
    A5 = 15,
    A6 = 16,
    A7 = 17,
    S2 = 18,
    S3 = 19,
    S4 = 20,
    S5 = 21,
    S6 = 22,
    S7 = 23,
    S8 = 24,
    S9 = 25,
    S10 = 26,
    S11 = 27,
    T3 = 28,
    T4 = 29,
    T5 = 30,
    T6 = 31,
}

impl Rv64Reg {
    /// All 32 RV64 architectural integer registers in encoding order (`x0..=x31`).
    pub const ALL: [Self; 32] = [
        Self::Zero,
        Self::Ra,
        Self::Sp,
        Self::Gp,
        Self::Tp,
        Self::T0,
        Self::T1,
        Self::T2,
        Self::S0,
        Self::S1,
        Self::A0,
        Self::A1,
        Self::A2,
        Self::A3,
        Self::A4,
        Self::A5,
        Self::A6,
        Self::A7,
        Self::S2,
        Self::S3,
        Self::S4,
        Self::S5,
        Self::S6,
        Self::S7,
        Self::S8,
        Self::S9,
        Self::S10,
        Self::S11,
        Self::T3,
        Self::T4,
        Self::T5,
        Self::T6,
    ];

    /// All 12 LP64 callee-saved `s0..=s11` registers.
    pub const CALLEE_SAVED_S: [Self; 12] = [
        Self::S0,
        Self::S1,
        Self::S2,
        Self::S3,
        Self::S4,
        Self::S5,
        Self::S6,
        Self::S7,
        Self::S8,
        Self::S9,
        Self::S10,
        Self::S11,
    ];

    /// LP64 argument registers `a0..=a7`.
    pub const ARG_REGS: [Self; 8] = [
        Self::A0,
        Self::A1,
        Self::A2,
        Self::A3,
        Self::A4,
        Self::A5,
        Self::A6,
        Self::A7,
    ];

    pub const fn enc(self) -> u8 {
        self as u8
    }

    pub const fn from_enc(enc: u8) -> Option<Self> {
        match enc {
            0 => Some(Self::Zero),
            1 => Some(Self::Ra),
            2 => Some(Self::Sp),
            3 => Some(Self::Gp),
            4 => Some(Self::Tp),
            5 => Some(Self::T0),
            6 => Some(Self::T1),
            7 => Some(Self::T2),
            8 => Some(Self::S0),
            9 => Some(Self::S1),
            10 => Some(Self::A0),
            11 => Some(Self::A1),
            12 => Some(Self::A2),
            13 => Some(Self::A3),
            14 => Some(Self::A4),
            15 => Some(Self::A5),
            16 => Some(Self::A6),
            17 => Some(Self::A7),
            18 => Some(Self::S2),
            19 => Some(Self::S3),
            20 => Some(Self::S4),
            21 => Some(Self::S5),
            22 => Some(Self::S6),
            23 => Some(Self::S7),
            24 => Some(Self::S8),
            25 => Some(Self::S9),
            26 => Some(Self::S10),
            27 => Some(Self::S11),
            28 => Some(Self::T3),
            29 => Some(Self::T4),
            30 => Some(Self::T5),
            31 => Some(Self::T6),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Zero => "zero",
            Self::Ra => "ra",
            Self::Sp => "sp",
            Self::Gp => "gp",
            Self::Tp => "tp",
            Self::T0 => "t0",
            Self::T1 => "t1",
            Self::T2 => "t2",
            Self::S0 => "s0",
            Self::S1 => "s1",
            Self::A0 => "a0",
            Self::A1 => "a1",
            Self::A2 => "a2",
            Self::A3 => "a3",
            Self::A4 => "a4",
            Self::A5 => "a5",
            Self::A6 => "a6",
            Self::A7 => "a7",
            Self::S2 => "s2",
            Self::S3 => "s3",
            Self::S4 => "s4",
            Self::S5 => "s5",
            Self::S6 => "s6",
            Self::S7 => "s7",
            Self::S8 => "s8",
            Self::S9 => "s9",
            Self::S10 => "s10",
            Self::S11 => "s11",
            Self::T3 => "t3",
            Self::T4 => "t4",
            Self::T5 => "t5",
            Self::T6 => "t6",
        }
    }
}

/// Strictly typed 34-constructor RV64IM instruction enum (ZERO `Raw` constructors).
///
/// Strict superset of all 23 `Riscv64InOrderSem.RvInstr` constructors plus the 11
/// extended RV64IM memory/shift/comparison/trap instructions (`sll`, `slt`, `sltu`,
/// `lhu`, `lwu`, `ld`, `sb`, `sh`, `sw`, `sd`, `ebreak`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rv64Inst {
    Add { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    Sub { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    Mul { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    And { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    Or { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    Xor { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    Sll { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    Srl { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    Slt { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    Sltu { rd: Rv64Reg, rs1: Rv64Reg, rs2: Rv64Reg },
    Addi { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Xori { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Ori { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Andi { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Sltiu { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Slli { rd: Rv64Reg, rs1: Rv64Reg, shamt: u8 },
    Srli { rd: Rv64Reg, rs1: Rv64Reg, shamt: u8 },
    Lui { rd: Rv64Reg, imm20: u32 },
    Auipc { rd: Rv64Reg, imm20: u32 },
    Lbu { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Lhu { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Lwu { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Ld { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Sb { rs1: Rv64Reg, rs2: Rv64Reg, imm12: i16 },
    Sh { rs1: Rv64Reg, rs2: Rv64Reg, imm12: i16 },
    Sw { rs1: Rv64Reg, rs2: Rv64Reg, imm12: i16 },
    Sd { rs1: Rv64Reg, rs2: Rv64Reg, imm12: i16 },
    Beq { rs1: Rv64Reg, rs2: Rv64Reg, byte_offset: i16 },
    Bne { rs1: Rv64Reg, rs2: Rv64Reg, byte_offset: i16 },
    Bltu { rs1: Rv64Reg, rs2: Rv64Reg, byte_offset: i16 },
    Bgeu { rs1: Rv64Reg, rs2: Rv64Reg, byte_offset: i16 },
    Jal { rd: Rv64Reg, byte_offset: i32 },
    Jalr { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Ebreak,
}

impl Rv64Inst {
    /// Total number of closed `Rv64Inst` constructors (matches `Riscv64EncodingDiff.lean`).
    pub const CONSTRUCTOR_COUNT: usize = 34;

    /// Canonical lowercase mnemonic tag matching `Riscv64EncodingDiff.lean` and `llvm-mc`.
    pub const fn mnemonic(self) -> &'static str {
        match self {
            Self::Add { .. } => "add",
            Self::Sub { .. } => "sub",
            Self::Mul { .. } => "mul",
            Self::And { .. } => "and",
            Self::Or { .. } => "or",
            Self::Xor { .. } => "xor",
            Self::Sll { .. } => "sll",
            Self::Srl { .. } => "srl",
            Self::Slt { .. } => "slt",
            Self::Sltu { .. } => "sltu",
            Self::Addi { .. } => "addi",
            Self::Xori { .. } => "xori",
            Self::Ori { .. } => "ori",
            Self::Andi { .. } => "andi",
            Self::Sltiu { .. } => "sltiu",
            Self::Slli { .. } => "slli",
            Self::Srli { .. } => "srli",
            Self::Lui { .. } => "lui",
            Self::Auipc { .. } => "auipc",
            Self::Lbu { .. } => "lbu",
            Self::Lhu { .. } => "lhu",
            Self::Lwu { .. } => "lwu",
            Self::Ld { .. } => "ld",
            Self::Sb { .. } => "sb",
            Self::Sh { .. } => "sh",
            Self::Sw { .. } => "sw",
            Self::Sd { .. } => "sd",
            Self::Beq { .. } => "beq",
            Self::Bne { .. } => "bne",
            Self::Bltu { .. } => "bltu",
            Self::Bgeu { .. } => "bgeu",
            Self::Jal { .. } => "jal",
            Self::Jalr { .. } => "jalr",
            Self::Ebreak => "ebreak",
        }
    }

    /// Deterministic single-issue in-order cycle cost matching `Riscv64InOrderSem.execInstrCycles`.
    pub const fn in_order_cycles(self, branch_taken: bool) -> usize {
        match self {
            Self::Mul { .. } => 3,
            Self::Lbu { .. }
            | Self::Lhu { .. }
            | Self::Lwu { .. }
            | Self::Ld { .. }
            | Self::Sb { .. }
            | Self::Sh { .. }
            | Self::Sw { .. }
            | Self::Sd { .. }
            | Self::Jal { .. }
            | Self::Jalr { .. } => 2,
            Self::Beq { .. } | Self::Bne { .. } | Self::Bltu { .. } | Self::Bgeu { .. } => {
                if branch_taken {
                    2
                } else {
                    1
                }
            }
            Self::Add { .. }
            | Self::Sub { .. }
            | Self::And { .. }
            | Self::Or { .. }
            | Self::Xor { .. }
            | Self::Sll { .. }
            | Self::Srl { .. }
            | Self::Slt { .. }
            | Self::Sltu { .. }
            | Self::Addi { .. }
            | Self::Xori { .. }
            | Self::Ori { .. }
            | Self::Andi { .. }
            | Self::Sltiu { .. }
            | Self::Slli { .. }
            | Self::Srli { .. }
            | Self::Lui { .. }
            | Self::Auipc { .. }
            | Self::Ebreak => 1,
        }
    }
}

fn check_imm12(imm12: i16, op: &'static str) -> Result<u32, SharedRaError> {
    if !(-2048..=2047).contains(&imm12) {
        return Err(SharedRaError::EncodeFailed {
            isa: TargetIsa::Riscv64,
            detail: format!("{op} imm12 {imm12} outside -2048..=2047"),
        });
    }
    Ok((i32::from(imm12) as u32) & 0xfff)
}

fn check_shamt6(shamt: u8, op: &'static str) -> Result<u32, SharedRaError> {
    if shamt > 63 {
        return Err(SharedRaError::EncodeFailed {
            isa: TargetIsa::Riscv64,
            detail: format!("{op} shamt {shamt} > 63"),
        });
    }
    Ok(u32::from(shamt))
}

fn check_imm20(imm20: u32, op: &'static str) -> Result<u32, SharedRaError> {
    if imm20 >= (1 << 20) {
        return Err(SharedRaError::EncodeFailed {
            isa: TargetIsa::Riscv64,
            detail: format!("{op} imm20 0x{imm20:x} >= 2^20"),
        });
    }
    Ok(imm20)
}

fn enc_r(opcode: u32, rd: Rv64Reg, funct3: u32, rs1: Rv64Reg, rs2: Rv64Reg, funct7: u32) -> u32 {
    (funct7 << 25)
        | (u32::from(rs2.enc()) << 20)
        | (u32::from(rs1.enc()) << 15)
        | (funct3 << 12)
        | (u32::from(rd.enc()) << 7)
        | opcode
}

fn enc_i(opcode: u32, rd: Rv64Reg, funct3: u32, rs1: Rv64Reg, imm12_u: u32) -> u32 {
    (imm12_u << 20)
        | (u32::from(rs1.enc()) << 15)
        | (funct3 << 12)
        | (u32::from(rd.enc()) << 7)
        | opcode
}

fn enc_s(opcode: u32, funct3: u32, rs1: Rv64Reg, rs2: Rv64Reg, imm12_u: u32) -> u32 {
    let hi = (imm12_u >> 5) & 0x7f;
    let lo = imm12_u & 0x1f;
    (hi << 25)
        | (u32::from(rs2.enc()) << 20)
        | (u32::from(rs1.enc()) << 15)
        | (funct3 << 12)
        | (lo << 7)
        | opcode
}

fn enc_b(funct3: u32, rs1: Rv64Reg, rs2: Rv64Reg, byte_offset: i16) -> Result<u32, SharedRaError> {
    if byte_offset & 1 != 0 || !(-4096..=4094).contains(&byte_offset) {
        return Err(SharedRaError::EncodeFailed {
            isa: TargetIsa::Riscv64,
            detail: format!("RV64 B-type offset {byte_offset} unaligned or out of range"),
        });
    }
    let u = i32::from(byte_offset) as u32;
    let bit12 = (u >> 12) & 1;
    let bits10_5 = (u >> 5) & 0x3f;
    let bits4_1 = (u >> 1) & 0xf;
    let bit11 = (u >> 11) & 1;
    Ok((bit12 << 31)
        | (bits10_5 << 25)
        | (u32::from(rs2.enc()) << 20)
        | (u32::from(rs1.enc()) << 15)
        | (funct3 << 12)
        | (bits4_1 << 8)
        | (bit11 << 7)
        | 0x63)
}

fn enc_j(rd: Rv64Reg, byte_offset: i32) -> Result<u32, SharedRaError> {
    if byte_offset & 1 != 0 || !(-1_048_576..=1_048_574).contains(&byte_offset) {
        return Err(SharedRaError::EncodeFailed {
            isa: TargetIsa::Riscv64,
            detail: format!("RV64 J-type offset {byte_offset} unaligned or out of range"),
        });
    }
    let u = byte_offset as u32;
    let bit20 = (u >> 20) & 1;
    let bits10_1 = (u >> 1) & 0x3ff;
    let bit11 = (u >> 11) & 1;
    let bits19_12 = (u >> 12) & 0xff;
    Ok((bit20 << 31)
        | (bits10_1 << 21)
        | (bit11 << 20)
        | (bits19_12 << 12)
        | (u32::from(rd.enc()) << 7)
        | 0x6f)
}

fn sign_extend(val: u32, bits: u32) -> i32 {
    let shift = 32 - bits;
    ((val << shift) as i32) >> shift
}

/// Encode one [`Rv64Inst`] into its exact 32-bit little-endian RV64IM machine word.
pub fn encode_rv64_word(inst: Rv64Inst) -> Result<u32, SharedRaError> {
    match inst {
        Rv64Inst::Add { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x0, rs1, rs2, 0x00)),
        Rv64Inst::Sub { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x0, rs1, rs2, 0x20)),
        Rv64Inst::Mul { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x0, rs1, rs2, 0x01)),
        Rv64Inst::And { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x7, rs1, rs2, 0x00)),
        Rv64Inst::Or { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x6, rs1, rs2, 0x00)),
        Rv64Inst::Xor { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x4, rs1, rs2, 0x00)),
        Rv64Inst::Sll { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x1, rs1, rs2, 0x00)),
        Rv64Inst::Srl { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x5, rs1, rs2, 0x00)),
        Rv64Inst::Slt { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x2, rs1, rs2, 0x00)),
        Rv64Inst::Sltu { rd, rs1, rs2 } => Ok(enc_r(0x33, rd, 0x3, rs1, rs2, 0x00)),
        Rv64Inst::Addi { rd, rs1, imm12 } => {
            Ok(enc_i(0x13, rd, 0x0, rs1, check_imm12(imm12, "addi")?))
        }
        Rv64Inst::Xori { rd, rs1, imm12 } => {
            Ok(enc_i(0x13, rd, 0x4, rs1, check_imm12(imm12, "xori")?))
        }
        Rv64Inst::Ori { rd, rs1, imm12 } => {
            Ok(enc_i(0x13, rd, 0x6, rs1, check_imm12(imm12, "ori")?))
        }
        Rv64Inst::Andi { rd, rs1, imm12 } => {
            Ok(enc_i(0x13, rd, 0x7, rs1, check_imm12(imm12, "andi")?))
        }
        Rv64Inst::Sltiu { rd, rs1, imm12 } => {
            Ok(enc_i(0x13, rd, 0x3, rs1, check_imm12(imm12, "sltiu")?))
        }
        Rv64Inst::Slli { rd, rs1, shamt } => {
            Ok(enc_i(0x13, rd, 0x1, rs1, check_shamt6(shamt, "slli")?))
        }
        Rv64Inst::Srli { rd, rs1, shamt } => {
            Ok(enc_i(0x13, rd, 0x5, rs1, check_shamt6(shamt, "srli")?))
        }
        Rv64Inst::Lui { rd, imm20 } => {
            let u = check_imm20(imm20, "lui")?;
            Ok((u << 12) | (u32::from(rd.enc()) << 7) | 0x37)
        }
        Rv64Inst::Auipc { rd, imm20 } => {
            let u = check_imm20(imm20, "auipc")?;
            Ok((u << 12) | (u32::from(rd.enc()) << 7) | 0x17)
        }
        Rv64Inst::Lbu { rd, rs1, imm12 } => {
            Ok(enc_i(0x03, rd, 0x4, rs1, check_imm12(imm12, "lbu")?))
        }
        Rv64Inst::Lhu { rd, rs1, imm12 } => {
            Ok(enc_i(0x03, rd, 0x5, rs1, check_imm12(imm12, "lhu")?))
        }
        Rv64Inst::Lwu { rd, rs1, imm12 } => {
            Ok(enc_i(0x03, rd, 0x6, rs1, check_imm12(imm12, "lwu")?))
        }
        Rv64Inst::Ld { rd, rs1, imm12 } => Ok(enc_i(0x03, rd, 0x3, rs1, check_imm12(imm12, "ld")?)),
        Rv64Inst::Sb { rs1, rs2, imm12 } => {
            Ok(enc_s(0x23, 0x0, rs1, rs2, check_imm12(imm12, "sb")?))
        }
        Rv64Inst::Sh { rs1, rs2, imm12 } => {
            Ok(enc_s(0x23, 0x1, rs1, rs2, check_imm12(imm12, "sh")?))
        }
        Rv64Inst::Sw { rs1, rs2, imm12 } => {
            Ok(enc_s(0x23, 0x2, rs1, rs2, check_imm12(imm12, "sw")?))
        }
        Rv64Inst::Sd { rs1, rs2, imm12 } => {
            Ok(enc_s(0x23, 0x3, rs1, rs2, check_imm12(imm12, "sd")?))
        }
        Rv64Inst::Beq {
            rs1,
            rs2,
            byte_offset,
        } => enc_b(0x0, rs1, rs2, byte_offset),
        Rv64Inst::Bne {
            rs1,
            rs2,
            byte_offset,
        } => enc_b(0x1, rs1, rs2, byte_offset),
        Rv64Inst::Bltu {
            rs1,
            rs2,
            byte_offset,
        } => enc_b(0x6, rs1, rs2, byte_offset),
        Rv64Inst::Bgeu {
            rs1,
            rs2,
            byte_offset,
        } => enc_b(0x7, rs1, rs2, byte_offset),
        Rv64Inst::Jal { rd, byte_offset } => enc_j(rd, byte_offset),
        Rv64Inst::Jalr { rd, rs1, imm12 } => {
            Ok(enc_i(0x67, rd, 0x0, rs1, check_imm12(imm12, "jalr")?))
        }
        Rv64Inst::Ebreak => Ok(0x0010_0073),
    }
}

/// Fail-closed decoder inverting [`encode_rv64_word`] 1-to-1 across all 34 constructors.
pub fn decode_rv64_word(word: u32) -> Result<Rv64Inst, SharedRaError> {
    if word == 0x0010_0073 {
        return Ok(Rv64Inst::Ebreak);
    }
    let opcode = word & 0x7f;
    let rd = Rv64Reg::from_enc(((word >> 7) & 0x1f) as u8).ok_or_else(|| {
        SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::Riscv64,
            detail: "invalid rd".to_string(),
        }
    })?;
    let funct3 = (word >> 12) & 0x7;
    let rs1 = Rv64Reg::from_enc(((word >> 15) & 0x1f) as u8).ok_or_else(|| {
        SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::Riscv64,
            detail: "invalid rs1".to_string(),
        }
    })?;
    let rs2 = Rv64Reg::from_enc(((word >> 20) & 0x1f) as u8).ok_or_else(|| {
        SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::Riscv64,
            detail: "invalid rs2".to_string(),
        }
    })?;
    let funct7 = (word >> 25) & 0x7f;
    let imm12_i = sign_extend((word >> 20) & 0xfff, 12) as i16;

    match opcode {
        0x33 => match (funct3, funct7) {
            (0x0, 0x00) => Ok(Rv64Inst::Add { rd, rs1, rs2 }),
            (0x0, 0x20) => Ok(Rv64Inst::Sub { rd, rs1, rs2 }),
            (0x0, 0x01) => Ok(Rv64Inst::Mul { rd, rs1, rs2 }),
            (0x7, 0x00) => Ok(Rv64Inst::And { rd, rs1, rs2 }),
            (0x6, 0x00) => Ok(Rv64Inst::Or { rd, rs1, rs2 }),
            (0x4, 0x00) => Ok(Rv64Inst::Xor { rd, rs1, rs2 }),
            (0x1, 0x00) => Ok(Rv64Inst::Sll { rd, rs1, rs2 }),
            (0x5, 0x00) => Ok(Rv64Inst::Srl { rd, rs1, rs2 }),
            (0x2, 0x00) => Ok(Rv64Inst::Slt { rd, rs1, rs2 }),
            (0x3, 0x00) => Ok(Rv64Inst::Sltu { rd, rs1, rs2 }),
            _ => Err(SharedRaError::LapRoundtripFailed {
                isa: TargetIsa::Riscv64,
                detail: format!("unknown R-type word 0x{word:08x}"),
            }),
        },
        0x13 => match funct3 {
            0x0 => Ok(Rv64Inst::Addi {
                rd,
                rs1,
                imm12: imm12_i,
            }),
            0x4 => Ok(Rv64Inst::Xori {
                rd,
                rs1,
                imm12: imm12_i,
            }),
            0x6 => Ok(Rv64Inst::Ori {
                rd,
                rs1,
                imm12: imm12_i,
            }),
            0x7 => Ok(Rv64Inst::Andi {
                rd,
                rs1,
                imm12: imm12_i,
            }),
            0x3 => Ok(Rv64Inst::Sltiu {
                rd,
                rs1,
                imm12: imm12_i,
            }),
            0x1 if (word >> 26) == 0 => Ok(Rv64Inst::Slli {
                rd,
                rs1,
                shamt: ((word >> 20) & 0x3f) as u8,
            }),
            0x5 if (word >> 26) == 0 => Ok(Rv64Inst::Srli {
                rd,
                rs1,
                shamt: ((word >> 20) & 0x3f) as u8,
            }),
            _ => Err(SharedRaError::LapRoundtripFailed {
                isa: TargetIsa::Riscv64,
                detail: format!("unknown I-type ALU word 0x{word:08x}"),
            }),
        },
        0x37 => Ok(Rv64Inst::Lui {
            rd,
            imm20: (word >> 12) & 0xf_ffff,
        }),
        0x17 => Ok(Rv64Inst::Auipc {
            rd,
            imm20: (word >> 12) & 0xf_ffff,
        }),
        0x03 => match funct3 {
            0x4 => Ok(Rv64Inst::Lbu {
                rd,
                rs1,
                imm12: imm12_i,
            }),
            0x5 => Ok(Rv64Inst::Lhu {
                rd,
                rs1,
                imm12: imm12_i,
            }),
            0x6 => Ok(Rv64Inst::Lwu {
                rd,
                rs1,
                imm12: imm12_i,
            }),
            0x3 => Ok(Rv64Inst::Ld {
                rd,
                rs1,
                imm12: imm12_i,
            }),
            _ => Err(SharedRaError::LapRoundtripFailed {
                isa: TargetIsa::Riscv64,
                detail: format!("unknown load word 0x{word:08x}"),
            }),
        },
        0x23 => {
            let imm_u = (((word >> 25) & 0x7f) << 5) | ((word >> 7) & 0x1f);
            let imm12 = sign_extend(imm_u, 12) as i16;
            match funct3 {
                0x0 => Ok(Rv64Inst::Sb { rs1, rs2, imm12 }),
                0x1 => Ok(Rv64Inst::Sh { rs1, rs2, imm12 }),
                0x2 => Ok(Rv64Inst::Sw { rs1, rs2, imm12 }),
                0x3 => Ok(Rv64Inst::Sd { rs1, rs2, imm12 }),
                _ => Err(SharedRaError::LapRoundtripFailed {
                    isa: TargetIsa::Riscv64,
                    detail: format!("unknown store word 0x{word:08x}"),
                }),
            }
        }
        0x63 => {
            let bit12 = (word >> 31) & 1;
            let bits10_5 = (word >> 25) & 0x3f;
            let bits4_1 = (word >> 8) & 0xf;
            let bit11 = (word >> 7) & 1;
            let raw = (bit12 << 12) | (bit11 << 11) | (bits10_5 << 5) | (bits4_1 << 1);
            let byte_offset = sign_extend(raw, 13) as i16;
            match funct3 {
                0x0 => Ok(Rv64Inst::Beq {
                    rs1,
                    rs2,
                    byte_offset,
                }),
                0x1 => Ok(Rv64Inst::Bne {
                    rs1,
                    rs2,
                    byte_offset,
                }),
                0x6 => Ok(Rv64Inst::Bltu {
                    rs1,
                    rs2,
                    byte_offset,
                }),
                0x7 => Ok(Rv64Inst::Bgeu {
                    rs1,
                    rs2,
                    byte_offset,
                }),
                _ => Err(SharedRaError::LapRoundtripFailed {
                    isa: TargetIsa::Riscv64,
                    detail: format!("unknown branch word 0x{word:08x}"),
                }),
            }
        }
        0x6f => {
            let bit20 = (word >> 31) & 1;
            let bits10_1 = (word >> 21) & 0x3ff;
            let bit11 = (word >> 20) & 1;
            let bits19_12 = (word >> 12) & 0xff;
            let raw = (bit20 << 20) | (bits19_12 << 12) | (bit11 << 11) | (bits10_1 << 1);
            let byte_offset = sign_extend(raw, 21);
            Ok(Rv64Inst::Jal { rd, byte_offset })
        }
        0x67 if funct3 == 0x0 => Ok(Rv64Inst::Jalr {
            rd,
            rs1,
            imm12: imm12_i,
        }),
        _ => Err(SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::Riscv64,
            detail: format!("unsupported RV64 word 0x{word:08x}"),
        }),
    }
}

pub fn encode_rv64_stream(insts: &[Rv64Inst]) -> Result<Vec<u8>, SharedRaError> {
    let mut out = Vec::with_capacity(insts.len() * 4);
    for &inst in insts {
        out.extend_from_slice(&encode_rv64_word(inst)?.to_le_bytes());
    }
    Ok(out)
}

pub fn decode_rv64_stream(bytes: &[u8]) -> Result<Vec<Rv64Inst>, SharedRaError> {
    if bytes.len() % 4 != 0 {
        return Err(SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::Riscv64,
            detail: format!("RV64 stream length {} is not a multiple of 4", bytes.len()),
        });
    }
    let mut out = Vec::with_capacity(bytes.len() / 4);
    for chunk in bytes.chunks_exact(4) {
        let w = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        out.push(decode_rv64_word(w)?);
    }
    Ok(out)
}

/// Pinned callee dispatch entry for linked RV64 LP64 `call` / `call_sw` lowering.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Riscv64CalleeTarget {
    pub callee_idx: usize,
    pub callee_hash: String,
    /// Signed 4-byte-aligned byte offset from caller entry (`offset 0` of caller `.text`)
    /// to callee entry.
    pub text_offset_from_caller_base: i64,
    /// Concrete worst-case static stack footprint of the callee (`peakStackFn` contract).
    pub callee_peak_stack_bytes: usize,
}

/// Pinned callee dispatch table for [`Riscv64LinkedBackendKit`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct Riscv64CalleeTable {
    pub entries: BTreeMap<usize, Riscv64CalleeTarget>,
}

impl Riscv64CalleeTable {
    pub fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }

    pub fn insert(&mut self, target: Riscv64CalleeTarget) {
        self.entries.insert(target.callee_idx, target);
    }
}

/// Leaf RISC-V 64 LP64 backend kit for `shared_ra`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Riscv64BackendKit;

/// Linked RISC-V 64 LP64 backend kit supporting `call` and `call_sw` against a pinned
/// [`Riscv64CalleeTable`] with exact `ra` save/restore and concrete `peakStackFn` accounting.
#[derive(Clone, Debug, Default)]
pub struct Riscv64LinkedBackendKit {
    pub callees: Riscv64CalleeTable,
}

impl Riscv64LinkedBackendKit {
    pub fn new(callees: Riscv64CalleeTable) -> Self {
        Self { callees }
    }
}

const SCRATCH_A: Rv64Reg = Rv64Reg::T0;
const SCRATCH_B: Rv64Reg = Rv64Reg::T1;
const SCRATCH_C: Rv64Reg = Rv64Reg::T2;

const fn phys_from_rv64(r: Rv64Reg) -> PhysReg {
    PhysReg::gpr(r.enc(), r.name())
}

fn rv64_from_phys(r: PhysReg) -> Result<Rv64Reg, SharedRaError> {
    Rv64Reg::from_enc(r.encoding).ok_or_else(|| SharedRaError::EncodeFailed {
        isa: TargetIsa::Riscv64,
        detail: format!("invalid RV64 register encoding {}", r.encoding),
    })
}

fn rv64_reg_file_spec() -> RegFileSpec {
    RegFileSpec {
        isa: TargetIsa::Riscv64,
        abi_name: "rv64_lp64",
        pointer_bytes: 8,
        stack_alignment: 16,
        arg_regs: vec![
            phys_from_rv64(Rv64Reg::A0),
            phys_from_rv64(Rv64Reg::A1),
            phys_from_rv64(Rv64Reg::A2),
            phys_from_rv64(Rv64Reg::A3),
            phys_from_rv64(Rv64Reg::A4),
            phys_from_rv64(Rv64Reg::A5),
            phys_from_rv64(Rv64Reg::A6),
            phys_from_rv64(Rv64Reg::A7),
        ],
        ret_reg: phys_from_rv64(Rv64Reg::A0),
        caller_saved_pool: vec![
            phys_from_rv64(Rv64Reg::A0),
            phys_from_rv64(Rv64Reg::A1),
            phys_from_rv64(Rv64Reg::A2),
            phys_from_rv64(Rv64Reg::A3),
            phys_from_rv64(Rv64Reg::A4),
            phys_from_rv64(Rv64Reg::A5),
            phys_from_rv64(Rv64Reg::A6),
            phys_from_rv64(Rv64Reg::A7),
            phys_from_rv64(Rv64Reg::T3),
            phys_from_rv64(Rv64Reg::T4),
            phys_from_rv64(Rv64Reg::T5),
            phys_from_rv64(Rv64Reg::T6),
        ],
        callee_saved_pool: vec![
            phys_from_rv64(Rv64Reg::S0),
            phys_from_rv64(Rv64Reg::S1),
            phys_from_rv64(Rv64Reg::S2),
            phys_from_rv64(Rv64Reg::S3),
            phys_from_rv64(Rv64Reg::S4),
            phys_from_rv64(Rv64Reg::S5),
            phys_from_rv64(Rv64Reg::S6),
            phys_from_rv64(Rv64Reg::S7),
            phys_from_rv64(Rv64Reg::S8),
            phys_from_rv64(Rv64Reg::S9),
            phys_from_rv64(Rv64Reg::S10),
            phys_from_rv64(Rv64Reg::S11),
        ],
        scratch_regs: vec![
            phys_from_rv64(SCRATCH_A),
            phys_from_rv64(SCRATCH_B),
            phys_from_rv64(SCRATCH_C),
        ],
        frame_pointer: Some(phys_from_rv64(Rv64Reg::S0)),
        stack_pointer: phys_from_rv64(Rv64Reg::Sp),
        fixed_shift_count_reg: None,
    }
}

fn rv64_fixed_reg_constraints(inst: &MirInst) -> Vec<FixedRegRequirement> {
    match inst {
        MirInst::Call {
            dst,
            callee_idx: _,
            callee_hash: _,
            is_store_world: _,
            args,
        } => {
            let mut reqs = Vec::with_capacity(args.len() + 1);
            for (i, &arg) in args.iter().enumerate() {
                if let Some(&r) = Rv64Reg::ARG_REGS.get(i) {
                    reqs.push(FixedRegRequirement {
                        vreg: arg,
                        role: FixedRegOperandRole::CallArg(i as u8),
                        required_reg: phys_from_rv64(r),
                    });
                }
            }
            reqs.push(FixedRegRequirement {
                vreg: *dst,
                role: FixedRegOperandRole::CallRet,
                required_reg: phys_from_rv64(Rv64Reg::A0),
            });
            reqs
        }
        _ => Vec::new(),
    }
}

fn verify_rv64_encoded_roundtrip(bytes: &[u8]) -> Result<usize, SharedRaError> {
    let decoded = decode_rv64_stream(bytes)?;
    let reencoded = encode_rv64_stream(&decoded)?;
    if reencoded != bytes {
        return Err(SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::Riscv64,
            detail: "RV64 re-encoded bytes differ from emitted bytes".to_string(),
        });
    }
    Ok(decoded.len())
}

#[derive(Clone, Copy, Debug)]
enum Rv64SymItem {
    Inst(Rv64Inst),
    Label(u32),
    Jump(u32),
    BeqZero { rs1: Rv64Reg, target: u32 },
    BneZero { rs1: Rv64Reg, target: u32 },
    Bltu { rs1: Rv64Reg, rs2: Rv64Reg, target: u32 },
    Bgeu { rs1: Rv64Reg, rs2: Rv64Reg, target: u32 },
    CallRel { target_from_caller_base: i64 },
}

struct Rv64AsmBuilder {
    items: Vec<Rv64SymItem>,
    next_label: u32,
}

impl Rv64AsmBuilder {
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
        self.items.push(Rv64SymItem::Label(lbl));
    }

    fn push(&mut self, inst: Rv64Inst) {
        self.items.push(Rv64SymItem::Inst(inst));
    }

    fn jump(&mut self, target: u32) {
        self.items.push(Rv64SymItem::Jump(target));
    }

    fn call_rel(&mut self, target_from_caller_base: i64) {
        self.items.push(Rv64SymItem::CallRel {
            target_from_caller_base,
        });
    }

    /// Resolve all symbolic labels and branches to exact typed [`Rv64Inst`] words.
    /// Automatically relaxes any conditional branch exceeding B-type ±4 KiB range into
    /// a 2-word inverted short branch + 21-bit `jal` (±1 MiB) via monotone fixed-point layout.
    fn finalize(self) -> Result<(Vec<Rv64Inst>, BTreeMap<u32, usize>), SharedRaError> {
        let mut relaxed = vec![false; self.items.len()];
        let mut label_offsets: BTreeMap<u32, usize>;

        loop {
            label_offsets = BTreeMap::new();
            let mut pc = 0usize;
            for (idx, item) in self.items.iter().enumerate() {
                match *item {
                    Rv64SymItem::Label(lbl) => {
                        if label_offsets.insert(lbl, pc).is_some() {
                            return Err(SharedRaError::EncodeFailed {
                                isa: TargetIsa::Riscv64,
                                detail: format!("duplicate RV64 label {lbl}"),
                            });
                        }
                    }
                    Rv64SymItem::BeqZero { .. }
                    | Rv64SymItem::BneZero { .. }
                    | Rv64SymItem::Bltu { .. }
                    | Rv64SymItem::Bgeu { .. } => {
                        pc = pc.saturating_add(if relaxed[idx] { 8 } else { 4 });
                    }
                    Rv64SymItem::Inst(_) | Rv64SymItem::Jump(_) | Rv64SymItem::CallRel { .. } => {
                        pc = pc.saturating_add(4);
                    }
                }
            }

            let mut changed = false;
            let mut cur = 0usize;
            for (idx, item) in self.items.iter().enumerate() {
                match *item {
                    Rv64SymItem::Label(_) => {}
                    Rv64SymItem::BeqZero { target, .. }
                    | Rv64SymItem::BneZero { target, .. }
                    | Rv64SymItem::Bltu { target, .. }
                    | Rv64SymItem::Bgeu { target, .. } => {
                        let dst = *label_offsets.get(&target).ok_or_else(|| {
                            SharedRaError::EncodeFailed {
                                isa: TargetIsa::Riscv64,
                                detail: format!("undefined RV64 label {target}"),
                            }
                        })?;
                        let diff = (dst as i64) - (cur as i64);
                        if !relaxed[idx] && !(-4096..=4094).contains(&diff) {
                            relaxed[idx] = true;
                            changed = true;
                        }
                        cur = cur.saturating_add(if relaxed[idx] { 8 } else { 4 });
                    }
                    Rv64SymItem::Inst(_) | Rv64SymItem::Jump(_) | Rv64SymItem::CallRel { .. } => {
                        cur = cur.saturating_add(4);
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let total_words: usize = self
            .items
            .iter()
            .enumerate()
            .map(|(idx, item)| match *item {
                Rv64SymItem::Label(_) => 0,
                Rv64SymItem::BeqZero { .. }
                | Rv64SymItem::BneZero { .. }
                | Rv64SymItem::Bltu { .. }
                | Rv64SymItem::Bgeu { .. } => {
                    if relaxed[idx] {
                        2
                    } else {
                        1
                    }
                }
                Rv64SymItem::Inst(_) | Rv64SymItem::Jump(_) | Rv64SymItem::CallRel { .. } => 1,
            })
            .sum();

        let mut insts = Vec::with_capacity(total_words);
        let mut cur = 0usize;
        for (idx, item) in self.items.iter().enumerate() {
            match *item {
                Rv64SymItem::Label(_) => {}
                Rv64SymItem::Inst(i) => {
                    insts.push(i);
                    cur += 4;
                }
                Rv64SymItem::Jump(target) => {
                    let dst = *label_offsets.get(&target).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: format!("undefined RV64 label {target}"),
                        }
                    })?;
                    let off = i32::try_from(dst as i64 - cur as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: "RV64 jal offset overflow".to_string(),
                        }
                    })?;
                    insts.push(Rv64Inst::Jal {
                        rd: Rv64Reg::Zero,
                        byte_offset: off,
                    });
                    cur += 4;
                }
                Rv64SymItem::CallRel {
                    target_from_caller_base,
                } => {
                    let rel = target_from_caller_base - (cur as i64);
                    if rel & 3 != 0 || !(-1_048_576..=1_048_574).contains(&rel) {
                        return Err(SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: format!(
                                "RV64 call_rel offset {rel} unaligned or exceeds JAL +-1 MiB range"
                            ),
                        });
                    }
                    insts.push(Rv64Inst::Jal {
                        rd: Rv64Reg::Ra,
                        byte_offset: rel as i32,
                    });
                    cur += 4;
                }
                Rv64SymItem::BeqZero { rs1, target } => {
                    let dst = label_offsets[&target];
                    if relaxed[idx] {
                        insts.push(Rv64Inst::Bne {
                            rs1,
                            rs2: Rv64Reg::Zero,
                            byte_offset: 8,
                        });
                        let off = i32::try_from(dst as i64 - (cur + 4) as i64).map_err(|_| {
                            SharedRaError::EncodeFailed {
                                isa: TargetIsa::Riscv64,
                                detail: "RV64 relaxed beq jal offset overflow".to_string(),
                            }
                        })?;
                        insts.push(Rv64Inst::Jal {
                            rd: Rv64Reg::Zero,
                            byte_offset: off,
                        });
                        cur += 8;
                    } else {
                        let off = (dst as i64 - cur as i64) as i16;
                        insts.push(Rv64Inst::Beq {
                            rs1,
                            rs2: Rv64Reg::Zero,
                            byte_offset: off,
                        });
                        cur += 4;
                    }
                }
                Rv64SymItem::BneZero { rs1, target } => {
                    let dst = label_offsets[&target];
                    if relaxed[idx] {
                        insts.push(Rv64Inst::Beq {
                            rs1,
                            rs2: Rv64Reg::Zero,
                            byte_offset: 8,
                        });
                        let off = i32::try_from(dst as i64 - (cur + 4) as i64).map_err(|_| {
                            SharedRaError::EncodeFailed {
                                isa: TargetIsa::Riscv64,
                                detail: "RV64 relaxed bne jal offset overflow".to_string(),
                            }
                        })?;
                        insts.push(Rv64Inst::Jal {
                            rd: Rv64Reg::Zero,
                            byte_offset: off,
                        });
                        cur += 8;
                    } else {
                        let off = (dst as i64 - cur as i64) as i16;
                        insts.push(Rv64Inst::Bne {
                            rs1,
                            rs2: Rv64Reg::Zero,
                            byte_offset: off,
                        });
                        cur += 4;
                    }
                }
                Rv64SymItem::Bltu { rs1, rs2, target } => {
                    let dst = label_offsets[&target];
                    if relaxed[idx] {
                        insts.push(Rv64Inst::Bgeu {
                            rs1,
                            rs2,
                            byte_offset: 8,
                        });
                        let off = i32::try_from(dst as i64 - (cur + 4) as i64).map_err(|_| {
                            SharedRaError::EncodeFailed {
                                isa: TargetIsa::Riscv64,
                                detail: "RV64 relaxed bltu jal offset overflow".to_string(),
                            }
                        })?;
                        insts.push(Rv64Inst::Jal {
                            rd: Rv64Reg::Zero,
                            byte_offset: off,
                        });
                        cur += 8;
                    } else {
                        let off = (dst as i64 - cur as i64) as i16;
                        insts.push(Rv64Inst::Bltu {
                            rs1,
                            rs2,
                            byte_offset: off,
                        });
                        cur += 4;
                    }
                }
                Rv64SymItem::Bgeu { rs1, rs2, target } => {
                    let dst = label_offsets[&target];
                    if relaxed[idx] {
                        insts.push(Rv64Inst::Bltu {
                            rs1,
                            rs2,
                            byte_offset: 8,
                        });
                        let off = i32::try_from(dst as i64 - (cur + 4) as i64).map_err(|_| {
                            SharedRaError::EncodeFailed {
                                isa: TargetIsa::Riscv64,
                                detail: "RV64 relaxed bgeu jal offset overflow".to_string(),
                            }
                        })?;
                        insts.push(Rv64Inst::Jal {
                            rd: Rv64Reg::Zero,
                            byte_offset: off,
                        });
                        cur += 8;
                    } else {
                        let off = (dst as i64 - cur as i64) as i16;
                        insts.push(Rv64Inst::Bgeu {
                            rs1,
                            rs2,
                            byte_offset: off,
                        });
                        cur += 4;
                    }
                }
            }
        }
        Ok((insts, label_offsets))
    }
}

fn emit_rv64_mov_reg(asm: &mut Rv64AsmBuilder, dst: Rv64Reg, src: Rv64Reg) {
    if dst != src {
        asm.push(Rv64Inst::Addi {
            rd: dst,
            rs1: src,
            imm12: 0,
        });
    }
}

/// Materialize any exact 64-bit constant into `dst` using strictly typed
/// `Addi`, `Lui`, and `Slli` instructions.
///
/// - 1 instruction (`addi`) for signed 12-bit `[-2048, 2047]`.
/// - 1 or 2 instructions (`lui` + optional `addi`) for `[-2^31, 2^31 - 2049]`.
/// - Exact 11-bit top-down shift/add ladder (`shifts = [55, 44, 33, 22, 11, 0]`,
///   each chunk in `0..=2047`, top 9-bit chunk in `0..=511`) for all other 64-bit values.
fn emit_rv64_mov_imm64(asm: &mut Rv64AsmBuilder, dst: Rv64Reg, imm: u64) {
    let signed = imm as i64;
    if (-2048..=2047).contains(&signed) {
        asm.push(Rv64Inst::Addi {
            rd: dst,
            rs1: Rv64Reg::Zero,
            imm12: signed as i16,
        });
        return;
    }
    if (-0x8000_0000i64..=0x7fff_f7ffi64).contains(&signed) {
        let lo = ((signed as i32) << 20) >> 20;
        let hi_signed = signed - i64::from(lo);
        let imm20 = ((hi_signed >> 12) as u32) & 0xf_ffff;
        asm.push(Rv64Inst::Lui { rd: dst, imm20 });
        if lo != 0 {
            asm.push(Rv64Inst::Addi {
                rd: dst,
                rs1: dst,
                imm12: lo as i16,
            });
        }
        return;
    }
    let mut started = false;
    for shift in [55u32, 44, 33, 22, 11, 0] {
        let chunk = ((imm >> shift) & 0x7ff) as i16;
        if started {
            asm.push(Rv64Inst::Slli {
                rd: dst,
                rs1: dst,
                shamt: 11,
            });
            if chunk != 0 {
                asm.push(Rv64Inst::Addi {
                    rd: dst,
                    rs1: dst,
                    imm12: chunk,
                });
            }
        } else if chunk != 0 {
            asm.push(Rv64Inst::Addi {
                rd: dst,
                rs1: Rv64Reg::Zero,
                imm12: chunk,
            });
            started = true;
        }
    }
}

fn emit_rv64_load_loc(
    asm: &mut Rv64AsmBuilder,
    dst: Rv64Reg,
    loc: AssignedLoc,
) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            emit_rv64_mov_reg(asm, dst, rv64_from_phys(p)?);
            Ok(())
        }
        AssignedLoc::Spill(off) => {
            let imm12 = i16::try_from(off).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: off as usize,
                max_bytes: 2032,
            })?;
            if !(0..=2040).contains(&imm12) || (imm12 & 7) != 0 {
                return Err(SharedRaError::FrameTooLarge {
                    frame_bytes: off as usize,
                    max_bytes: 2032,
                });
            }
            asm.push(Rv64Inst::Ld {
                rd: dst,
                rs1: Rv64Reg::Sp,
                imm12,
            });
            Ok(())
        }
        AssignedLoc::Const(val) => {
            emit_rv64_mov_imm64(asm, dst, val);
            Ok(())
        }
        AssignedLoc::Dead => {
            asm.push(Rv64Inst::Addi {
                rd: dst,
                rs1: Rv64Reg::Zero,
                imm12: 0,
            });
            Ok(())
        }
    }
}

fn emit_rv64_store_loc(
    asm: &mut Rv64AsmBuilder,
    src: Rv64Reg,
    loc: AssignedLoc,
) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            emit_rv64_mov_reg(asm, rv64_from_phys(p)?, src);
            Ok(())
        }
        AssignedLoc::Spill(off) => {
            let imm12 = i16::try_from(off).map_err(|_| SharedRaError::FrameTooLarge {
                frame_bytes: off as usize,
                max_bytes: 2032,
            })?;
            if !(0..=2040).contains(&imm12) || (imm12 & 7) != 0 {
                return Err(SharedRaError::FrameTooLarge {
                    frame_bytes: off as usize,
                    max_bytes: 2032,
                });
            }
            asm.push(Rv64Inst::Sd {
                rs1: Rv64Reg::Sp,
                rs2: src,
                imm12,
            });
            Ok(())
        }
        AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
    }
}

fn emit_rv64_copy_move(
    asm: &mut Rv64AsmBuilder,
    dst: CopyLoc,
    src: CopyLoc,
) -> Result<(), SharedRaError> {
    if dst == src {
        return Ok(());
    }
    match (dst, src) {
        (CopyLoc::Reg(d), CopyLoc::Reg(s)) => {
            emit_rv64_mov_reg(asm, rv64_from_phys(d)?, rv64_from_phys(s)?);
            Ok(())
        }
        (CopyLoc::Reg(d), CopyLoc::Spill(off)) => {
            emit_rv64_load_loc(asm, rv64_from_phys(d)?, AssignedLoc::Spill(off))
        }
        (CopyLoc::Reg(d), CopyLoc::Const(val)) => {
            emit_rv64_mov_imm64(asm, rv64_from_phys(d)?, val);
            Ok(())
        }
        (CopyLoc::Spill(off), CopyLoc::Reg(s)) => {
            emit_rv64_store_loc(asm, rv64_from_phys(s)?, AssignedLoc::Spill(off))
        }
        (CopyLoc::Spill(dst_off), CopyLoc::Spill(src_off)) => {
            emit_rv64_load_loc(asm, SCRATCH_C, AssignedLoc::Spill(src_off))?;
            emit_rv64_store_loc(asm, SCRATCH_C, AssignedLoc::Spill(dst_off))
        }
        (CopyLoc::Spill(dst_off), CopyLoc::Const(val)) => {
            emit_rv64_mov_imm64(asm, SCRATCH_C, val);
            emit_rv64_store_loc(asm, SCRATCH_C, AssignedLoc::Spill(dst_off))
        }
        (CopyLoc::Const(_), _) => Err(SharedRaError::ParallelCopyInvalid {
            code: "E_LOWRA_PARCOPY_CONST_DST",
            detail: "cannot emit RV64 move into constant location".to_string(),
        }),
    }
}

fn emit_rv64_edge_copies(
    asm: &mut Rv64AsmBuilder,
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
    let resolved = resolve_parallel_copies(&moves, phys_from_rv64(SCRATCH_A))?;
    for step in resolved {
        match step {
            ResolvedMove::Copy { dst, src } => emit_rv64_copy_move(asm, dst, src)?,
        }
    }
    Ok(())
}

fn emit_rv64_load_be(asm: &mut Rv64AsmBuilder, width: MirWidth) {
    match width {
        MirWidth::U8 => asm.push(Rv64Inst::Lbu {
            rd: SCRATCH_A,
            rs1: SCRATCH_A,
            imm12: 0,
        }),
        MirWidth::U16 | MirWidth::U32 | MirWidth::U64 => {
            let n = width.byte_len();
            asm.push(Rv64Inst::Lbu {
                rd: SCRATCH_B,
                rs1: SCRATCH_A,
                imm12: 0,
            });
            for k in 1..n {
                asm.push(Rv64Inst::Slli {
                    rd: SCRATCH_B,
                    rs1: SCRATCH_B,
                    shamt: 8,
                });
                asm.push(Rv64Inst::Lbu {
                    rd: SCRATCH_C,
                    rs1: SCRATCH_A,
                    imm12: k as i16,
                });
                asm.push(Rv64Inst::Or {
                    rd: SCRATCH_B,
                    rs1: SCRATCH_B,
                    rs2: SCRATCH_C,
                });
            }
            emit_rv64_mov_reg(asm, SCRATCH_A, SCRATCH_B);
        }
    }
}

fn emit_rv64_store_be(asm: &mut Rv64AsmBuilder, width: MirWidth) {
    let n = width.byte_len();
    for k in 0..n {
        let shift = ((n - 1 - k) * 8) as u8;
        let val_reg = if shift == 0 {
            SCRATCH_C
        } else {
            asm.push(Rv64Inst::Srli {
                rd: SCRATCH_B,
                rs1: SCRATCH_C,
                shamt: shift,
            });
            SCRATCH_B
        };
        asm.push(Rv64Inst::Sb {
            rs1: SCRATCH_A,
            rs2: val_reg,
            imm12: k as i16,
        });
    }
}

fn emit_rv64_inst(
    asm: &mut Rv64AsmBuilder,
    reg_file: &RegFileSpec,
    alloc: &RegAllocResult,
    callees: Option<&Riscv64CalleeTable>,
    max_callee_peak_stack: &mut usize,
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
                    emit_rv64_mov_imm64(asm, rv64_from_phys(p)?, *imm);
                    Ok(())
                }
                AssignedLoc::Spill(off) => {
                    emit_rv64_mov_imm64(asm, SCRATCH_A, *imm);
                    emit_rv64_store_loc(asm, SCRATCH_A, AssignedLoc::Spill(off))
                }
                AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
            }
        }
        MirInst::Copy { dst, src } => {
            let dloc = loc_of(*dst);
            let sloc = loc_of(*src);
            match dloc {
                AssignedLoc::Reg(p) => emit_rv64_load_loc(asm, rv64_from_phys(p)?, sloc),
                AssignedLoc::Spill(off) => {
                    emit_rv64_load_loc(asm, SCRATCH_A, sloc)?;
                    emit_rv64_store_loc(asm, SCRATCH_A, AssignedLoc::Spill(off))
                }
                AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
            }
        }
        MirInst::UnaryOp { op, dst: _, src: _ } => Err(SharedRaError::UnsupportedOp {
            op: "UnaryOp",
            detail: format!("RV64 leaf kit does not lower unary op {op:?}"),
        }),
        MirInst::BinOp { op, dst, lhs, rhs } => {
            let dloc = loc_of(*dst);
            if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                return Ok(());
            }
            let rloc = loc_of(*rhs);
            emit_rv64_load_loc(asm, SCRATCH_A, loc_of(*lhs))?;

            // Direct I-type immediate folding for constant RHS when representable.
            if let AssignedLoc::Const(c) = rloc {
                let c_signed = c as i64;
                let folded = match op {
                    MirBinOp::Add if (-2048..=2047).contains(&c_signed) => {
                        asm.push(Rv64Inst::Addi {
                            rd: SCRATCH_A,
                            rs1: SCRATCH_A,
                            imm12: c_signed as i16,
                        });
                        true
                    }
                    MirBinOp::Sub if (-2047..=2048).contains(&c_signed) => {
                        asm.push(Rv64Inst::Addi {
                            rd: SCRATCH_A,
                            rs1: SCRATCH_A,
                            imm12: (-c_signed) as i16,
                        });
                        true
                    }
                    MirBinOp::Band if (-2048..=2047).contains(&c_signed) => {
                        asm.push(Rv64Inst::Andi {
                            rd: SCRATCH_A,
                            rs1: SCRATCH_A,
                            imm12: c_signed as i16,
                        });
                        true
                    }
                    MirBinOp::Bor if (-2048..=2047).contains(&c_signed) => {
                        asm.push(Rv64Inst::Ori {
                            rd: SCRATCH_A,
                            rs1: SCRATCH_A,
                            imm12: c_signed as i16,
                        });
                        true
                    }
                    MirBinOp::Bxor if (-2048..=2047).contains(&c_signed) => {
                        asm.push(Rv64Inst::Xori {
                            rd: SCRATCH_A,
                            rs1: SCRATCH_A,
                            imm12: c_signed as i16,
                        });
                        true
                    }
                    MirBinOp::Shl => {
                        let shamt = (c & 63) as u8;
                        if shamt != 0 {
                            asm.push(Rv64Inst::Slli {
                                rd: SCRATCH_A,
                                rs1: SCRATCH_A,
                                shamt,
                            });
                        }
                        true
                    }
                    MirBinOp::Shr => {
                        let shamt = (c & 63) as u8;
                        if shamt != 0 {
                            asm.push(Rv64Inst::Srli {
                                rd: SCRATCH_A,
                                rs1: SCRATCH_A,
                                shamt,
                            });
                        }
                        true
                    }
                    MirBinOp::Ult if c <= 2047 => {
                        asm.push(Rv64Inst::Sltiu {
                            rd: SCRATCH_A,
                            rs1: SCRATCH_A,
                            imm12: c as i16,
                        });
                        true
                    }
                    _ => false,
                };
                if folded {
                    return emit_rv64_store_loc(asm, SCRATCH_A, dloc);
                }
            }

            emit_rv64_load_loc(asm, SCRATCH_B, rloc)?;
            match op {
                MirBinOp::Add => asm.push(Rv64Inst::Add {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Sub => asm.push(Rv64Inst::Sub {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Mul => asm.push(Rv64Inst::Mul {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Band => asm.push(Rv64Inst::And {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Bor => asm.push(Rv64Inst::Or {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Bxor => asm.push(Rv64Inst::Xor {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Shl => asm.push(Rv64Inst::Sll {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Shr => asm.push(Rv64Inst::Srl {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Udiv | MirBinOp::Urem | MirBinOp::Rol => {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "BinOp(Udiv/Urem/Rol)",
                        detail: format!("RV64 leaf kit requires superopt/x86 SIMD kit for {op:?}"),
                    });
                }
                MirBinOp::Eq => {
                    asm.push(Rv64Inst::Xor {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_A,
                        rs2: SCRATCH_B,
                    });
                    asm.push(Rv64Inst::Sltiu {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_A,
                        imm12: 1,
                    });
                }
                MirBinOp::Ne => {
                    asm.push(Rv64Inst::Xor {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_A,
                        rs2: SCRATCH_B,
                    });
                    asm.push(Rv64Inst::Sltu {
                        rd: SCRATCH_A,
                        rs1: Rv64Reg::Zero,
                        rs2: SCRATCH_A,
                    });
                }
                MirBinOp::Ult => asm.push(Rv64Inst::Sltu {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Ule => {
                    asm.push(Rv64Inst::Sltu {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_B,
                        rs2: SCRATCH_A,
                    });
                    asm.push(Rv64Inst::Xori {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_A,
                        imm12: 1,
                    });
                }
                MirBinOp::Slt => asm.push(Rv64Inst::Slt {
                    rd: SCRATCH_A,
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                }),
                MirBinOp::Sle => {
                    asm.push(Rv64Inst::Slt {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_B,
                        rs2: SCRATCH_A,
                    });
                    asm.push(Rv64Inst::Xori {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_A,
                        imm12: 1,
                    });
                }
            }
            emit_rv64_store_loc(asm, SCRATCH_A, dloc)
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
                    detail: "RV64 shared_ra kit supports Ram loads only".to_string(),
                });
            }
            let dloc = loc_of(*dst);
            if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                return Ok(());
            }
            emit_rv64_load_loc(asm, SCRATCH_A, loc_of(*base))?;
            emit_rv64_load_loc(asm, SCRATCH_B, loc_of(*idx))?;
            asm.push(Rv64Inst::Add {
                rd: SCRATCH_A,
                rs1: SCRATCH_A,
                rs2: SCRATCH_B,
            });
            match endian {
                MirEndian::Little => match width {
                    MirWidth::U8 => asm.push(Rv64Inst::Lbu {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_A,
                        imm12: 0,
                    }),
                    MirWidth::U16 => asm.push(Rv64Inst::Lhu {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_A,
                        imm12: 0,
                    }),
                    MirWidth::U32 => asm.push(Rv64Inst::Lwu {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_A,
                        imm12: 0,
                    }),
                    MirWidth::U64 => asm.push(Rv64Inst::Ld {
                        rd: SCRATCH_A,
                        rs1: SCRATCH_A,
                        imm12: 0,
                    }),
                },
                MirEndian::Big => emit_rv64_load_be(asm, *width),
            }
            emit_rv64_store_loc(asm, SCRATCH_A, dloc)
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
                    detail: "RV64 shared_ra kit supports Ram stores only".to_string(),
                });
            }
            emit_rv64_load_loc(asm, SCRATCH_A, loc_of(*base))?;
            emit_rv64_load_loc(asm, SCRATCH_B, loc_of(*idx))?;
            emit_rv64_load_loc(asm, SCRATCH_C, loc_of(*val))?;
            asm.push(Rv64Inst::Add {
                rd: SCRATCH_A,
                rs1: SCRATCH_A,
                rs2: SCRATCH_B,
            });
            match endian {
                MirEndian::Little => match width {
                    MirWidth::U8 => asm.push(Rv64Inst::Sb {
                        rs1: SCRATCH_A,
                        rs2: SCRATCH_C,
                        imm12: 0,
                    }),
                    MirWidth::U16 => asm.push(Rv64Inst::Sh {
                        rs1: SCRATCH_A,
                        rs2: SCRATCH_C,
                        imm12: 0,
                    }),
                    MirWidth::U32 => asm.push(Rv64Inst::Sw {
                        rs1: SCRATCH_A,
                        rs2: SCRATCH_C,
                        imm12: 0,
                    }),
                    MirWidth::U64 => asm.push(Rv64Inst::Sd {
                        rs1: SCRATCH_A,
                        rs2: SCRATCH_C,
                        imm12: 0,
                    }),
                },
                MirEndian::Big => emit_rv64_store_be(asm, *width),
            }
            Ok(())
        }
        MirInst::BoundsCheck {
            value,
            limit,
            inclusive,
            site_id: _,
        } => {
            emit_rv64_load_loc(asm, SCRATCH_A, loc_of(*value))?;
            emit_rv64_load_loc(asm, SCRATCH_B, loc_of(*limit))?;
            let ok_lbl = asm.new_label();
            if *inclusive {
                asm.items.push(Rv64SymItem::Bgeu {
                    rs1: SCRATCH_B,
                    rs2: SCRATCH_A,
                    target: ok_lbl,
                });
            } else {
                asm.items.push(Rv64SymItem::Bltu {
                    rs1: SCRATCH_A,
                    rs2: SCRATCH_B,
                    target: ok_lbl,
                });
            }
            asm.push(Rv64Inst::Ebreak);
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
                    detail: "leaf RV64 shared_ra kit requires Riscv64LinkedBackendKit with pinned callee table".to_string(),
                });
            };
            let Some(target) = table.entries.get(callee_idx) else {
                return Err(SharedRaError::UnsupportedOp {
                    op: "Call",
                    detail: format!("unpinned RV64 callee_idx {callee_idx} not in callee table"),
                });
            };
            if target.callee_hash != *callee_hash {
                return Err(SharedRaError::AllocVerificationFailed {
                    detail: format!(
                        "RV64 callee_idx {callee_idx} hash mismatch: table={} vs mir={callee_hash}",
                        target.callee_hash
                    ),
                });
            }
            if args.len() > reg_file.arg_regs.len() {
                return Err(SharedRaError::UnsupportedOp {
                    op: "Call",
                    detail: format!(
                        "RV64 LP64 call supports at most {} scalar args, got {}",
                        reg_file.arg_regs.len(),
                        args.len()
                    ),
                });
            }
            if !alloc.frame.uses_frame_pointer || alloc.frame.frame_bytes < 16 {
                return Err(SharedRaError::AllocVerificationFailed {
                    detail: "non-leaf RV64 function with Call must allocate ra save frame (>= 16 B)"
                        .to_string(),
                });
            }
            *max_callee_peak_stack = (*max_callee_peak_stack).max(target.callee_peak_stack_bytes);

            let mut arg_moves = Vec::with_capacity(args.len());
            for (idx, &arg) in args.iter().enumerate() {
                let src = match loc_of(arg) {
                    AssignedLoc::Reg(p) => CopyLoc::Reg(p),
                    AssignedLoc::Spill(off) => CopyLoc::Spill(off),
                    AssignedLoc::Const(c) => CopyLoc::Const(c),
                    AssignedLoc::Dead => CopyLoc::Const(0),
                };
                arg_moves.push(ParallelMove {
                    dst: CopyLoc::Reg(reg_file.arg_regs[idx]),
                    src,
                });
            }
            let resolved_args = resolve_parallel_copies(&arg_moves, phys_from_rv64(SCRATCH_A))?;
            for step in resolved_args {
                match step {
                    ResolvedMove::Copy { dst, src } => emit_rv64_copy_move(asm, dst, src)?,
                }
            }
            asm.call_rel(target.text_offset_from_caller_base);
            emit_rv64_store_loc(asm, Rv64Reg::A0, loc_of(*dst))
        }
    }
}

fn emit_rv64_lowered_impl(
    func: &MirFunc,
    alloc: &RegAllocResult,
    elision: ElisionReport,
    callees: Option<&Riscv64CalleeTable>,
) -> Result<LoweredMachineCode, SharedRaError> {
    let reg_file = rv64_reg_file_spec();
    if func.arity > reg_file.arg_regs.len() {
        return Err(SharedRaError::UnsupportedOp {
            op: "arity",
            detail: format!(
                "RV64 LP64 supports at most {} scalar args, got {}",
                reg_file.arg_regs.len(),
                func.arity
            ),
        });
    }
    if alloc.frame.frame_bytes > 2032 {
        return Err(SharedRaError::FrameTooLarge {
            frame_bytes: alloc.frame.frame_bytes,
            max_bytes: 2032,
        });
    }
    if alloc.frame.frame_bytes % 16 != 0 {
        return Err(SharedRaError::AllocVerificationFailed {
            detail: format!(
                "RV64 LP64 frame_bytes {} is not 16-byte aligned",
                alloc.frame.frame_bytes
            ),
        });
    }

    let spill_aligned = alloc.frame.raw_spill_bytes.div_ceil(16) * 16;
    let callee_save_end = spill_aligned.saturating_add(alloc.frame.callee_saved_regs.len() * 8);
    if alloc.frame.uses_frame_pointer {
        if alloc.frame.frame_bytes < 16 || alloc.frame.frame_bytes - 8 < callee_save_end {
            return Err(SharedRaError::AllocVerificationFailed {
                detail: format!(
                    "RV64 ra save slot overlaps callee-saved/spill region (frame={}, callee_end={callee_save_end})",
                    alloc.frame.frame_bytes
                ),
            });
        }
    } else if alloc.frame.frame_bytes < callee_save_end {
        return Err(SharedRaError::AllocVerificationFailed {
            detail: format!(
                "RV64 frame_bytes {} < callee_save_end {callee_save_end}",
                alloc.frame.frame_bytes
            ),
        });
    }

    for &loc in alloc.assignments.values() {
        if let AssignedLoc::Spill(off) = loc {
            if (off as usize) + 8 > spill_aligned {
                return Err(SharedRaError::AllocVerificationFailed {
                    detail: format!(
                        "RV64 spill offset {off} exceeds spill_aligned {spill_aligned}"
                    ),
                });
            }
        }
    }

    let mut asm = Rv64AsmBuilder::new();
    let emit_order = func.reachable_rpo();
    let mut block_labels: BTreeMap<BlockId, u32> = BTreeMap::new();
    for &bid in &emit_order {
        block_labels.insert(bid, asm.new_label());
    }
    let epilogue_label = asm.new_label();

    // --- Prologue (16-byte aligned SP, callee-saved s0..s11, non-leaf ra) ---
    if alloc.frame.frame_bytes > 0 {
        asm.push(Rv64Inst::Addi {
            rd: Rv64Reg::Sp,
            rs1: Rv64Reg::Sp,
            imm12: -(alloc.frame.frame_bytes as i16),
        });
    }
    let mut save_off = spill_aligned;
    for &p in &alloc.frame.callee_saved_regs {
        asm.push(Rv64Inst::Sd {
            rs1: Rv64Reg::Sp,
            rs2: rv64_from_phys(p)?,
            imm12: save_off as i16,
        });
        save_off += 8;
    }
    if alloc.frame.uses_frame_pointer {
        let ra_off = alloc.frame.frame_bytes - 8;
        asm.push(Rv64Inst::Sd {
            rs1: Rv64Reg::Sp,
            rs2: Rv64Reg::Ra,
            imm12: ra_off as i16,
        });
    }

    // --- Entry parameter parallel copy (`a0..a7` -> allocated homes) ---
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
    let resolved_entry = resolve_parallel_copies(&entry_moves, phys_from_rv64(SCRATCH_A))?;
    for step in resolved_entry {
        match step {
            ResolvedMove::Copy { dst, src } => emit_rv64_copy_move(&mut asm, dst, src)?,
        }
    }

    let single_ret_vreg = emit_order.iter().all(|b| {
        !matches!(
            func.blocks[b.index()].terminator,
            MirTerminator::Return { value } if value != func.ret_vreg
        )
    });

    let mut max_callee_peak_stack = 0usize;

    for (pos_idx, &bid) in emit_order.iter().enumerate() {
        let blk = &func.blocks[bid.index()];
        let next_block = emit_order.get(pos_idx + 1).copied();
        asm.bind_label(block_labels[&bid]);

        for inst in &blk.insts {
            emit_rv64_inst(
                &mut asm,
                &reg_file,
                alloc,
                callees,
                &mut max_callee_peak_stack,
                inst,
            )?;
        }

        match &blk.terminator {
            MirTerminator::Jump(edge) => {
                emit_rv64_edge_copies(&mut asm, func, alloc, edge)?;
                if next_block != Some(edge.target) {
                    asm.jump(block_labels[&edge.target]);
                }
            }
            MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } => {
                let cond_loc = alloc.assignments.get(cond).copied().unwrap_or(AssignedLoc::Dead);
                let cond_reg = match cond_loc {
                    AssignedLoc::Reg(p) => rv64_from_phys(p)?,
                    other => {
                        emit_rv64_load_loc(&mut asm, SCRATCH_A, other)?;
                        SCRATCH_A
                    }
                };
                let then_has_copies = !func.blocks[then_edge.target.index()].params.is_empty();
                let else_has_copies = !func.blocks[else_edge.target.index()].params.is_empty();
                if !then_has_copies && !else_has_copies {
                    if next_block == Some(then_edge.target) {
                        asm.items.push(Rv64SymItem::BeqZero {
                            rs1: cond_reg,
                            target: block_labels[&else_edge.target],
                        });
                    } else if next_block == Some(else_edge.target) {
                        asm.items.push(Rv64SymItem::BneZero {
                            rs1: cond_reg,
                            target: block_labels[&then_edge.target],
                        });
                    } else {
                        asm.items.push(Rv64SymItem::BneZero {
                            rs1: cond_reg,
                            target: block_labels[&then_edge.target],
                        });
                        asm.jump(block_labels[&else_edge.target]);
                    }
                } else {
                    let else_tramp = asm.new_label();
                    asm.items.push(Rv64SymItem::BeqZero {
                        rs1: cond_reg,
                        target: else_tramp,
                    });
                    emit_rv64_edge_copies(&mut asm, func, alloc, then_edge)?;
                    asm.jump(block_labels[&then_edge.target]);
                    asm.bind_label(else_tramp);
                    emit_rv64_edge_copies(&mut asm, func, alloc, else_edge)?;
                    if next_block != Some(else_edge.target) {
                        asm.jump(block_labels[&else_edge.target]);
                    }
                }
            }
            MirTerminator::Return { value } => {
                if !single_ret_vreg {
                    let loc = alloc.assignments.get(value).copied().unwrap_or(AssignedLoc::Dead);
                    emit_rv64_load_loc(&mut asm, Rv64Reg::A0, loc)?;
                }
                if next_block.is_some() {
                    asm.jump(epilogue_label);
                }
            }
            MirTerminator::Trap { code: _ } => {
                asm.push(Rv64Inst::Ebreak);
            }
        }
    }

    // --- Epilogue (load a0 BEFORE restoring s0..s11/ra/sp, then ret) ---
    asm.bind_label(epilogue_label);
    if single_ret_vreg {
        let ret_loc = alloc
            .assignments
            .get(&func.ret_vreg)
            .copied()
            .unwrap_or(AssignedLoc::Dead);
        emit_rv64_load_loc(&mut asm, Rv64Reg::A0, ret_loc)?;
    }
    if alloc.frame.uses_frame_pointer {
        let ra_off = alloc.frame.frame_bytes - 8;
        asm.push(Rv64Inst::Ld {
            rd: Rv64Reg::Ra,
            rs1: Rv64Reg::Sp,
            imm12: ra_off as i16,
        });
    }
    let mut restore_off = spill_aligned;
    for &p in &alloc.frame.callee_saved_regs {
        asm.push(Rv64Inst::Ld {
            rd: rv64_from_phys(p)?,
            rs1: Rv64Reg::Sp,
            imm12: restore_off as i16,
        });
        restore_off += 8;
    }
    if alloc.frame.frame_bytes > 0 {
        asm.push(Rv64Inst::Addi {
            rd: Rv64Reg::Sp,
            rs1: Rv64Reg::Sp,
            imm12: alloc.frame.frame_bytes as i16,
        });
    }
    asm.push(Rv64Inst::Jalr {
        rd: Rv64Reg::Zero,
        rs1: Rv64Reg::Ra,
        imm12: 0,
    });

    let (insts, label_offsets) = asm.finalize()?;
    let text_bytes = encode_rv64_stream(&insts)?;
    let inst_count = verify_rv64_encoded_roundtrip(&text_bytes)?;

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

    let total_peak_stack = alloc
        .frame
        .peak_stack_bytes
        .saturating_add(max_callee_peak_stack);

    Ok(LoweredMachineCode {
        isa: TargetIsa::Riscv64,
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
        peak_stack_bytes: total_peak_stack,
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

impl TargetBackendKit for Riscv64BackendKit {
    fn isa(&self) -> TargetIsa {
        TargetIsa::Riscv64
    }

    fn reg_file(&self) -> RegFileSpec {
        rv64_reg_file_spec()
    }

    fn fixed_reg_constraints(&self, inst: &MirInst) -> Vec<FixedRegRequirement> {
        rv64_fixed_reg_constraints(inst)
    }

    fn emit_lowered(
        &self,
        func: &MirFunc,
        alloc: &RegAllocResult,
        elision: ElisionReport,
    ) -> Result<LoweredMachineCode, SharedRaError> {
        emit_rv64_lowered_impl(func, alloc, elision, None)
    }

    fn verify_encoded_roundtrip(&self, bytes: &[u8]) -> Result<usize, SharedRaError> {
        verify_rv64_encoded_roundtrip(bytes)
    }
}

impl TargetBackendKit for Riscv64LinkedBackendKit {
    fn isa(&self) -> TargetIsa {
        TargetIsa::Riscv64
    }

    fn reg_file(&self) -> RegFileSpec {
        rv64_reg_file_spec()
    }

    fn fixed_reg_constraints(&self, inst: &MirInst) -> Vec<FixedRegRequirement> {
        rv64_fixed_reg_constraints(inst)
    }

    fn emit_lowered(
        &self,
        func: &MirFunc,
        alloc: &RegAllocResult,
        elision: ElisionReport,
    ) -> Result<LoweredMachineCode, SharedRaError> {
        emit_rv64_lowered_impl(func, alloc, elision, Some(&self.callees))
    }

    fn verify_encoded_roundtrip(&self, bytes: &[u8]) -> Result<usize, SharedRaError> {
        verify_rv64_encoded_roundtrip(bytes)
    }
}

/// Compile a parsed leaf `StoreWorldSsaProgram` via `shared_ra` + `Riscv64BackendKit`,
/// producing native RV64IM bytes AND a `noble-store-world-locations/v2` report.
pub fn compile_store_world_to_riscv64(
    prog: &StoreWorldSsaProgram,
    policy: RegAllocPolicy,
) -> Result<SharedRaStoreWorldArtifact, SharedRaError> {
    let mir = MirFunc::from_store_world_program(prog)?;
    let kit = Riscv64BackendKit;
    let lowered = compile_mir_with_kit(&mir, &kit, policy, None)?;
    let locations = build_locations_v2_report(
        prog,
        &mir,
        &lowered.alloc_result,
        &lowered.text_bytes,
        lowered.epilogue_offset,
        &lowered.loop_offsets,
    )?;
    Ok(SharedRaStoreWorldArtifact { lowered, locations })
}

/// Parse and compile a `.nssa` `StoreWorld` source string via `shared_ra` + `Riscv64BackendKit`.
pub fn compile_store_world_ssa_to_riscv64(
    source: &str,
    policy: RegAllocPolicy,
) -> Result<SharedRaStoreWorldArtifact, SharedRaError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(source, &reg).map_err(|e| SharedRaError::ParseFailed {
        detail: format!("{}: {}", e.code, e.message),
    })?;
    compile_store_world_to_riscv64(&prog, policy)
}

/// Compile a parsed non-leaf `StoreWorldSsaProgram` (`call` / `call_sw`) via `shared_ra` +
/// [`Riscv64LinkedBackendKit`] against a pinned [`Riscv64CalleeTable`], producing native
/// RV64IM bytes AND a `noble-store-world-locations/v2` report.
pub fn compile_store_world_linked_to_riscv64(
    prog: &StoreWorldSsaProgram,
    callees: &Riscv64CalleeTable,
    policy: RegAllocPolicy,
) -> Result<SharedRaStoreWorldArtifact, SharedRaError> {
    let mir = MirFunc::from_store_world_program(prog)?;
    let kit = Riscv64LinkedBackendKit::new(callees.clone());
    let lowered = compile_mir_with_kit(&mir, &kit, policy, None)?;
    let locations = build_locations_v2_report(
        prog,
        &mir,
        &lowered.alloc_result,
        &lowered.text_bytes,
        lowered.epilogue_offset,
        &lowered.loop_offsets,
    )?;
    Ok(SharedRaStoreWorldArtifact { lowered, locations })
}

/// Self-contained linked RV64IM `.text` image combining compiled leaf callees followed
/// by a caller using `call` / `call_sw` (`jal ra, rel`).
///
/// Strictly untrusted (`execution_admitted: false`), ZERO `Deserialize`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Riscv64LinkedImage {
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub combined_text_bytes: Vec<u8>,
    pub combined_text_blake3: String,
    pub caller_entry_offset: usize,
    pub callee_offsets: Vec<usize>,
    pub callee_artifacts: Vec<SharedRaStoreWorldArtifact>,
    pub caller_artifact: SharedRaStoreWorldArtifact,
    pub total_peak_stack_bytes: usize,
}

/// Compile a list of leaf `.nssa` callees (indexed `0..callees.len()`) and a caller
/// invoking them via `call` / `call_sw` into a single position-independent RV64IM image.
pub fn compile_linked_module_to_riscv64(
    callees: &[&StoreWorldSsaProgram],
    caller: &StoreWorldSsaProgram,
    policy: RegAllocPolicy,
) -> Result<Riscv64LinkedImage, SharedRaError> {
    let mut combined_text_bytes = Vec::new();
    let mut callee_offsets = Vec::with_capacity(callees.len());
    let mut callee_artifacts = Vec::with_capacity(callees.len());

    for callee in callees {
        let art = compile_store_world_to_riscv64(callee, policy)?;
        callee_offsets.push(combined_text_bytes.len());
        combined_text_bytes.extend_from_slice(&art.lowered.text_bytes);
        callee_artifacts.push(art);
    }

    let caller_entry_offset = combined_text_bytes.len();
    let mut table = Riscv64CalleeTable::new();
    for (idx, art) in callee_artifacts.iter().enumerate() {
        let raw_text_blake3 = blake3::hash(&art.lowered.text_bytes).to_hex().to_string();
        table.insert(Riscv64CalleeTarget {
            callee_idx: idx,
            callee_hash: raw_text_blake3,
            text_offset_from_caller_base: (callee_offsets[idx] as i64)
                - (caller_entry_offset as i64),
            callee_peak_stack_bytes: art.lowered.peak_stack_bytes,
        });
    }

    let caller_artifact = compile_store_world_linked_to_riscv64(caller, &table, policy)?;
    combined_text_bytes.extend_from_slice(&caller_artifact.lowered.text_bytes);
    let _ = verify_rv64_encoded_roundtrip(&combined_text_bytes)?;
    let combined_text_blake3 = hash_pcc_text_bytes(&combined_text_bytes);
    let total_peak_stack_bytes = caller_artifact.lowered.peak_stack_bytes;

    Ok(Riscv64LinkedImage {
        trust_role: "untrusted_compiler_zero_lean_emission",
        execution_admitted: false,
        combined_text_bytes,
        combined_text_blake3,
        caller_entry_offset,
        callee_offsets,
        callee_artifacts,
        caller_artifact,
        total_peak_stack_bytes,
    })
}

/// Configuration for deterministic decoder-driven RV64IM execution (`eval_rv64_bytes`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rv64EvalConfig {
    pub entry_offset: usize,
    pub base_pc: u64,
    pub init_sp: u64,
    pub ret_addr: u64,
    pub init_callee_saved: [u64; 12],
    pub step_budget: usize,
}

impl Default for Rv64EvalConfig {
    fn default() -> Self {
        Self {
            entry_offset: 0,
            base_pc: 0x0000_0000_1000_0000,
            init_sp: 0x0000_7FFF_F000_1000,
            ret_addr: 0xDEAD_BEEF_CAFE_1000,
            init_callee_saved: [
                0x5000_0000_0000_0000,
                0x5100_0000_0000_0001,
                0x5200_0000_0000_0002,
                0x5300_0000_0000_0003,
                0x5400_0000_0000_0004,
                0x5500_0000_0000_0005,
                0x5600_0000_0000_0006,
                0x5700_0000_0000_0007,
                0x5800_0000_0000_0008,
                0x5900_0000_0000_0009,
                0x5A00_0000_0000_000A,
                0x5B00_0000_0000_000B,
            ],
            step_budget: 250_000,
        }
    }
}

/// Outcome of executing RV64IM machine bytes through [`eval_rv64_bytes`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rv64EvalOutcome {
    Returned(u64),
    TrappedEbreak { pc_offset: usize },
    Fault(String),
}

/// Complete architectural trace summary returned by [`eval_rv64_bytes`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rv64EvalResult {
    pub outcome: Rv64EvalOutcome,
    pub regs: [u64; 32],
    pub steps: usize,
    pub in_order_cycles: usize,
    pub min_sp_seen: u64,
    pub peak_stack_used: usize,
    pub all_calls_sp_16_aligned: bool,
    pub callee_saved_preserved: bool,
    pub sp_restored: bool,
    pub ra_restored: bool,
}

/// Verify LP64 callee-saved register preservation (`sp`, `ra`, `s0..=s11`).
pub fn audit_rv64_lp64_callee_saved(
    init_regs: &[u64; 32],
    post_regs: &[u64; 32],
) -> Result<(), SharedRaError> {
    if post_regs[Rv64Reg::Sp.enc() as usize] != init_regs[Rv64Reg::Sp.enc() as usize] {
        return Err(SharedRaError::AllocVerificationFailed {
            detail: format!(
                "RV64 LP64 sp mismatch: init=0x{:016x} post=0x{:016x}",
                init_regs[Rv64Reg::Sp.enc() as usize],
                post_regs[Rv64Reg::Sp.enc() as usize]
            ),
        });
    }
    if post_regs[Rv64Reg::Ra.enc() as usize] != init_regs[Rv64Reg::Ra.enc() as usize] {
        return Err(SharedRaError::AllocVerificationFailed {
            detail: format!(
                "RV64 LP64 ra mismatch: init=0x{:016x} post=0x{:016x}",
                init_regs[Rv64Reg::Ra.enc() as usize],
                post_regs[Rv64Reg::Ra.enc() as usize]
            ),
        });
    }
    for r in Rv64Reg::CALLEE_SAVED_S {
        let idx = r.enc() as usize;
        if post_regs[idx] != init_regs[idx] {
            return Err(SharedRaError::AllocVerificationFailed {
                detail: format!(
                    "RV64 LP64 callee-saved {} clobbered: init=0x{:016x} post=0x{:016x}",
                    r.name(),
                    init_regs[idx],
                    post_regs[idx]
                ),
            });
        }
    }
    Ok(())
}

fn rv64_write_reg(regs: &mut [u64; 32], rd: Rv64Reg, val: u64) {
    if rd != Rv64Reg::Zero {
        regs[rd.enc() as usize] = val;
    }
}

fn rv64_read_mem_le(mem: &BTreeMap<u64, u8>, addr: u64, n: usize) -> u64 {
    let mut acc = 0u64;
    for k in 0..n {
        let b = *mem.get(&addr.wrapping_add(k as u64)).unwrap_or(&0);
        acc |= u64::from(b) << (k * 8);
    }
    acc
}

fn rv64_write_mem_le(mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64, n: usize) {
    for k in 0..n {
        mem.insert(addr.wrapping_add(k as u64), ((val >> (k * 8)) & 0xff) as u8);
    }
}

/// Deterministic decoder-driven RV64IM machine-code evaluator matching
/// `Riscv64InOrderSem` semantics, LP64 `sp` alignment, stack memory, and cycle accounting.
pub fn eval_rv64_bytes(
    text_bytes: &[u8],
    args: &[u64],
    mem: &mut BTreeMap<u64, u8>,
    cfg: &Rv64EvalConfig,
) -> Rv64EvalResult {
    let mut regs = [0u64; 32];
    regs[Rv64Reg::Ra.enc() as usize] = cfg.ret_addr;
    regs[Rv64Reg::Sp.enc() as usize] = cfg.init_sp;
    for (idx, r) in Rv64Reg::CALLEE_SAVED_S.iter().enumerate() {
        regs[r.enc() as usize] = cfg.init_callee_saved[idx];
    }
    for (idx, &val) in args.iter().take(Rv64Reg::ARG_REGS.len()).enumerate() {
        regs[Rv64Reg::ARG_REGS[idx].enc() as usize] = val;
    }
    let init_regs = regs;

    let mut pc = cfg.base_pc.wrapping_add(cfg.entry_offset as u64);
    let mut steps = 0usize;
    let mut in_order_cycles = 0usize;
    let mut min_sp_seen = cfg.init_sp;
    let mut all_calls_sp_16_aligned = cfg.init_sp % 16 == 0;

    let outcome = loop {
        if steps >= cfg.step_budget {
            break Rv64EvalOutcome::Fault(format!(
                "RV64 evaluation exceeded step_budget ({})",
                cfg.step_budget
            ));
        }
        if pc < cfg.base_pc {
            break Rv64EvalOutcome::Fault(format!(
                "RV64 pc 0x{pc:016x} below base_pc 0x{:016x}",
                cfg.base_pc
            ));
        }
        let rel = (pc - cfg.base_pc) as usize;
        if rel % 4 != 0 || rel + 4 > text_bytes.len() {
            break Rv64EvalOutcome::Fault(format!(
                "RV64 pc offset {rel} unaligned or out of text bounds ({})",
                text_bytes.len()
            ));
        }
        let word = u32::from_le_bytes([
            text_bytes[rel],
            text_bytes[rel + 1],
            text_bytes[rel + 2],
            text_bytes[rel + 3],
        ]);
        let inst = match decode_rv64_word(word) {
            Ok(i) => i,
            Err(e) => break Rv64EvalOutcome::Fault(format!("decode fault at +{rel}: {e}")),
        };
        steps = steps.saturating_add(1);

        let mut next_pc = pc.wrapping_add(4);
        let mut branch_taken = false;

        match inst {
            Rv64Inst::Add { rd, rs1, rs2 } => {
                let v = regs[rs1.enc() as usize].wrapping_add(regs[rs2.enc() as usize]);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Sub { rd, rs1, rs2 } => {
                let v = regs[rs1.enc() as usize].wrapping_sub(regs[rs2.enc() as usize]);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Mul { rd, rs1, rs2 } => {
                let v = regs[rs1.enc() as usize].wrapping_mul(regs[rs2.enc() as usize]);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::And { rd, rs1, rs2 } => {
                let v = regs[rs1.enc() as usize] & regs[rs2.enc() as usize];
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Or { rd, rs1, rs2 } => {
                let v = regs[rs1.enc() as usize] | regs[rs2.enc() as usize];
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Xor { rd, rs1, rs2 } => {
                let v = regs[rs1.enc() as usize] ^ regs[rs2.enc() as usize];
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Sll { rd, rs1, rs2 } => {
                let sh = (regs[rs2.enc() as usize] & 63) as u32;
                let v = regs[rs1.enc() as usize].wrapping_shl(sh);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Srl { rd, rs1, rs2 } => {
                let sh = (regs[rs2.enc() as usize] & 63) as u32;
                let v = regs[rs1.enc() as usize].wrapping_shr(sh);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Slt { rd, rs1, rs2 } => {
                let v = u64::from((regs[rs1.enc() as usize] as i64) < (regs[rs2.enc() as usize] as i64));
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Sltu { rd, rs1, rs2 } => {
                let v = u64::from(regs[rs1.enc() as usize] < regs[rs2.enc() as usize]);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Addi { rd, rs1, imm12 } => {
                let v = regs[rs1.enc() as usize].wrapping_add(i64::from(imm12) as u64);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Xori { rd, rs1, imm12 } => {
                let v = regs[rs1.enc() as usize] ^ (i64::from(imm12) as u64);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Ori { rd, rs1, imm12 } => {
                let v = regs[rs1.enc() as usize] | (i64::from(imm12) as u64);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Andi { rd, rs1, imm12 } => {
                let v = regs[rs1.enc() as usize] & (i64::from(imm12) as u64);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Sltiu { rd, rs1, imm12 } => {
                let v = u64::from(regs[rs1.enc() as usize] < (i64::from(imm12) as u64));
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Slli { rd, rs1, shamt } => {
                let v = regs[rs1.enc() as usize].wrapping_shl(u32::from(shamt & 63));
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Srli { rd, rs1, shamt } => {
                let v = regs[rs1.enc() as usize].wrapping_shr(u32::from(shamt & 63));
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Lui { rd, imm20 } => {
                let v = i64::from((imm20 << 12) as i32) as u64;
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Auipc { rd, imm20 } => {
                let v = pc.wrapping_add(i64::from((imm20 << 12) as i32) as u64);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Lbu { rd, rs1, imm12 } => {
                let addr = regs[rs1.enc() as usize].wrapping_add(i64::from(imm12) as u64);
                let v = rv64_read_mem_le(mem, addr, 1);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Lhu { rd, rs1, imm12 } => {
                let addr = regs[rs1.enc() as usize].wrapping_add(i64::from(imm12) as u64);
                let v = rv64_read_mem_le(mem, addr, 2);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Lwu { rd, rs1, imm12 } => {
                let addr = regs[rs1.enc() as usize].wrapping_add(i64::from(imm12) as u64);
                let v = rv64_read_mem_le(mem, addr, 4);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Ld { rd, rs1, imm12 } => {
                let addr = regs[rs1.enc() as usize].wrapping_add(i64::from(imm12) as u64);
                let v = rv64_read_mem_le(mem, addr, 8);
                rv64_write_reg(&mut regs, rd, v);
            }
            Rv64Inst::Sb { rs1, rs2, imm12 } => {
                let addr = regs[rs1.enc() as usize].wrapping_add(i64::from(imm12) as u64);
                rv64_write_mem_le(mem, addr, regs[rs2.enc() as usize], 1);
            }
            Rv64Inst::Sh { rs1, rs2, imm12 } => {
                let addr = regs[rs1.enc() as usize].wrapping_add(i64::from(imm12) as u64);
                rv64_write_mem_le(mem, addr, regs[rs2.enc() as usize], 2);
            }
            Rv64Inst::Sw { rs1, rs2, imm12 } => {
                let addr = regs[rs1.enc() as usize].wrapping_add(i64::from(imm12) as u64);
                rv64_write_mem_le(mem, addr, regs[rs2.enc() as usize], 4);
            }
            Rv64Inst::Sd { rs1, rs2, imm12 } => {
                let addr = regs[rs1.enc() as usize].wrapping_add(i64::from(imm12) as u64);
                rv64_write_mem_le(mem, addr, regs[rs2.enc() as usize], 8);
            }
            Rv64Inst::Beq {
                rs1,
                rs2,
                byte_offset,
            } => {
                if regs[rs1.enc() as usize] == regs[rs2.enc() as usize] {
                    branch_taken = true;
                    next_pc = pc.wrapping_add(i64::from(byte_offset) as u64);
                }
            }
            Rv64Inst::Bne {
                rs1,
                rs2,
                byte_offset,
            } => {
                if regs[rs1.enc() as usize] != regs[rs2.enc() as usize] {
                    branch_taken = true;
                    next_pc = pc.wrapping_add(i64::from(byte_offset) as u64);
                }
            }
            Rv64Inst::Bltu {
                rs1,
                rs2,
                byte_offset,
            } => {
                if regs[rs1.enc() as usize] < regs[rs2.enc() as usize] {
                    branch_taken = true;
                    next_pc = pc.wrapping_add(i64::from(byte_offset) as u64);
                }
            }
            Rv64Inst::Bgeu {
                rs1,
                rs2,
                byte_offset,
            } => {
                if regs[rs1.enc() as usize] >= regs[rs2.enc() as usize] {
                    branch_taken = true;
                    next_pc = pc.wrapping_add(i64::from(byte_offset) as u64);
                }
            }
            Rv64Inst::Jal { rd, byte_offset } => {
                branch_taken = true;
                if rd == Rv64Reg::Ra && (regs[Rv64Reg::Sp.enc() as usize] % 16 != 0) {
                    all_calls_sp_16_aligned = false;
                }
                let link = pc.wrapping_add(4);
                rv64_write_reg(&mut regs, rd, link);
                next_pc = pc.wrapping_add(i64::from(byte_offset) as u64);
            }
            Rv64Inst::Jalr { rd, rs1, imm12 } => {
                let link = pc.wrapping_add(4);
                let target = regs[rs1.enc() as usize]
                    .wrapping_add(i64::from(imm12) as u64)
                    & !1u64;
                rv64_write_reg(&mut regs, rd, link);
                in_order_cycles = in_order_cycles.saturating_add(inst.in_order_cycles(true));
                if target == (cfg.ret_addr & !1u64) {
                    if regs[Rv64Reg::Sp.enc() as usize] % 16 != 0 {
                        all_calls_sp_16_aligned = false;
                    }
                    break Rv64EvalOutcome::Returned(regs[Rv64Reg::A0.enc() as usize]);
                }
                next_pc = target;
                pc = next_pc;
                continue;
            }
            Rv64Inst::Ebreak => {
                in_order_cycles = in_order_cycles.saturating_add(1);
                break Rv64EvalOutcome::TrappedEbreak { pc_offset: rel };
            }
        }

        in_order_cycles = in_order_cycles.saturating_add(inst.in_order_cycles(branch_taken));
        let cur_sp = regs[Rv64Reg::Sp.enc() as usize];
        if cur_sp < min_sp_seen {
            min_sp_seen = cur_sp;
        }
        pc = next_pc;
    };

    let callee_saved_preserved = audit_rv64_lp64_callee_saved(&init_regs, &regs).is_ok();
    let sp_restored = regs[Rv64Reg::Sp.enc() as usize] == cfg.init_sp;
    let ra_restored = regs[Rv64Reg::Ra.enc() as usize] == cfg.ret_addr;
    let peak_stack_used = cfg.init_sp.saturating_sub(min_sp_seen) as usize;

    Rv64EvalResult {
        outcome,
        regs,
        steps,
        in_order_cycles,
        min_sp_seen,
        peak_stack_used,
        all_calls_sp_16_aligned,
        callee_saved_preserved,
        sp_restored,
        ra_restored,
    }
}
