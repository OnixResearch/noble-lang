//! RISC-V 64 (`RV64IM` LP64) Backend Kit over `shared_ra` (`r[LOWRA-KITS-01]`).
//!
//! Trait-complete LP64 RISC-V 64 backend kit ready for Wave-5 Track Q9
//! (`riscv64-lower-backend-and-npkg-slice`):
//! - Closed, zero-`Raw` typed [`Rv64Inst`] enum with single-specification bidirectional
//!   32-bit LE encoder & fail-closed decoder (`encode_rv64_word` / `decode_rv64_word`).
//! - LP64 ABI register file (`a0..=a7`, caller-saved `t3..=t6`, callee-saved `s0..=s11`,
//!   dedicated scratches `t0, t1, t2`), 16-byte aligned prologue/epilogue, cycle-safe
//!   parallel-copy edge lowering, symbolic branch resolution, and bidirectional roundtrip check.

use std::collections::BTreeMap;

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

/// Strictly typed RV64IM instruction enum (ZERO `Raw` constructors).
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
    Sltiu { rd: Rv64Reg, rs1: Rv64Reg, imm12: i16 },
    Slli { rd: Rv64Reg, rs1: Rv64Reg, shamt: u8 },
    Lui { rd: Rv64Reg, imm20: u32 },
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

fn check_imm12(imm12: i16, op: &'static str) -> Result<u32, SharedRaError> {
    if !(-2048..=2047).contains(&imm12) {
        return Err(SharedRaError::EncodeFailed {
            isa: TargetIsa::Riscv64,
            detail: format!("{op} imm12 {imm12} outside -2048..=2047"),
        });
    }
    Ok((imm12 as i32 as u32) & 0xfff)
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
    let u = (byte_offset as i32) as u32;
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
        Rv64Inst::Addi { rd, rs1, imm12 } => Ok(enc_i(0x13, rd, 0x0, rs1, check_imm12(imm12, "addi")?)),
        Rv64Inst::Xori { rd, rs1, imm12 } => Ok(enc_i(0x13, rd, 0x4, rs1, check_imm12(imm12, "xori")?)),
        Rv64Inst::Sltiu { rd, rs1, imm12 } => Ok(enc_i(0x13, rd, 0x3, rs1, check_imm12(imm12, "sltiu")?)),
        Rv64Inst::Slli { rd, rs1, shamt } => {
            if shamt > 63 {
                return Err(SharedRaError::EncodeFailed {
                    isa: TargetIsa::Riscv64,
                    detail: format!("slli shamt {shamt} > 63"),
                });
            }
            Ok(enc_i(0x13, rd, 0x1, rs1, u32::from(shamt)))
        }
        Rv64Inst::Lui { rd, imm20 } => {
            if imm20 >= (1 << 20) {
                return Err(SharedRaError::EncodeFailed {
                    isa: TargetIsa::Riscv64,
                    detail: format!("lui imm20 0x{imm20:x} >= 2^20"),
                });
            }
            Ok((imm20 << 12) | (u32::from(rd.enc()) << 7) | 0x37)
        }
        Rv64Inst::Lbu { rd, rs1, imm12 } => Ok(enc_i(0x03, rd, 0x4, rs1, check_imm12(imm12, "lbu")?)),
        Rv64Inst::Lhu { rd, rs1, imm12 } => Ok(enc_i(0x03, rd, 0x5, rs1, check_imm12(imm12, "lhu")?)),
        Rv64Inst::Lwu { rd, rs1, imm12 } => Ok(enc_i(0x03, rd, 0x6, rs1, check_imm12(imm12, "lwu")?)),
        Rv64Inst::Ld { rd, rs1, imm12 } => Ok(enc_i(0x03, rd, 0x3, rs1, check_imm12(imm12, "ld")?)),
        Rv64Inst::Sb { rs1, rs2, imm12 } => Ok(enc_s(0x23, 0x0, rs1, rs2, check_imm12(imm12, "sb")?)),
        Rv64Inst::Sh { rs1, rs2, imm12 } => Ok(enc_s(0x23, 0x1, rs1, rs2, check_imm12(imm12, "sh")?)),
        Rv64Inst::Sw { rs1, rs2, imm12 } => Ok(enc_s(0x23, 0x2, rs1, rs2, check_imm12(imm12, "sw")?)),
        Rv64Inst::Sd { rs1, rs2, imm12 } => Ok(enc_s(0x23, 0x3, rs1, rs2, check_imm12(imm12, "sd")?)),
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
        Rv64Inst::Jalr { rd, rs1, imm12 } => Ok(enc_i(0x67, rd, 0x0, rs1, check_imm12(imm12, "jalr")?)),
        Rv64Inst::Ebreak => Ok(0x0010_0073),
    }
}

/// Fail-closed decoder inverting [`encode_rv64_word`] 1-to-1.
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
            _ => Err(SharedRaError::LapRoundtripFailed {
                isa: TargetIsa::Riscv64,
                detail: format!("unknown I-type ALU word 0x{word:08x}"),
            }),
        },
        0x37 => Ok(Rv64Inst::Lui {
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

/// RISC-V 64 LP64 backend kit for `shared_ra`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Riscv64BackendKit;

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

#[derive(Clone, Copy, Debug)]
enum Rv64SymItem {
    Inst(Rv64Inst),
    Label(u32),
    Jump(u32),
    BeqZero { rs1: Rv64Reg, target: u32 },
    BneZero { rs1: Rv64Reg, target: u32 },
    Bltu { rs1: Rv64Reg, rs2: Rv64Reg, target: u32 },
    Bgeu { rs1: Rv64Reg, rs2: Rv64Reg, target: u32 },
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

    fn finalize(self) -> Result<(Vec<Rv64Inst>, BTreeMap<u32, usize>), SharedRaError> {
        let mut label_offsets: BTreeMap<u32, usize> = BTreeMap::new();
        let mut pc = 0usize;
        for item in &self.items {
            match *item {
                Rv64SymItem::Label(lbl) => {
                    if label_offsets.insert(lbl, pc).is_some() {
                        return Err(SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: format!("duplicate RV64 label {lbl}"),
                        });
                    }
                }
                _ => pc += 4,
            }
        }
        let mut insts = Vec::with_capacity(pc / 4);
        let mut cur = 0usize;
        for item in &self.items {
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
                Rv64SymItem::BeqZero { rs1, target } => {
                    let dst = *label_offsets.get(&target).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: format!("undefined RV64 label {target}"),
                        }
                    })?;
                    let off = i16::try_from(dst as i64 - cur as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: "RV64 beq offset overflow".to_string(),
                        }
                    })?;
                    insts.push(Rv64Inst::Beq {
                        rs1,
                        rs2: Rv64Reg::Zero,
                        byte_offset: off,
                    });
                    cur += 4;
                }
                Rv64SymItem::BneZero { rs1, target } => {
                    let dst = *label_offsets.get(&target).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: format!("undefined RV64 label {target}"),
                        }
                    })?;
                    let off = i16::try_from(dst as i64 - cur as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: "RV64 bne offset overflow".to_string(),
                        }
                    })?;
                    insts.push(Rv64Inst::Bne {
                        rs1,
                        rs2: Rv64Reg::Zero,
                        byte_offset: off,
                    });
                    cur += 4;
                }
                Rv64SymItem::Bltu { rs1, rs2, target } => {
                    let dst = *label_offsets.get(&target).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: format!("undefined RV64 label {target}"),
                        }
                    })?;
                    let off = i16::try_from(dst as i64 - cur as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: "RV64 bltu offset overflow".to_string(),
                        }
                    })?;
                    insts.push(Rv64Inst::Bltu {
                        rs1,
                        rs2,
                        byte_offset: off,
                    });
                    cur += 4;
                }
                Rv64SymItem::Bgeu { rs1, rs2, target } => {
                    let dst = *label_offsets.get(&target).ok_or_else(|| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: format!("undefined RV64 label {target}"),
                        }
                    })?;
                    let off = i16::try_from(dst as i64 - cur as i64).map_err(|_| {
                        SharedRaError::EncodeFailed {
                            isa: TargetIsa::Riscv64,
                            detail: "RV64 bgeu offset overflow".to_string(),
                        }
                    })?;
                    insts.push(Rv64Inst::Bgeu {
                        rs1,
                        rs2,
                        byte_offset: off,
                    });
                    cur += 4;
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

/// Materialize any 64-bit constant into `dst` using typed `Addi`/`Lui`/`Slli` instructions.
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
    // Build 64-bit value in 11-bit positive chunks from top down (strictly fits signed imm12!).
    asm.push(Rv64Inst::Addi {
        rd: dst,
        rs1: Rv64Reg::Zero,
        imm12: 0,
    });
    let mut started = false;
    for shift in (0..=55).rev().step_by(11) {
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
    let top_bits = (imm >> 60) as i16;
    if top_bits != 0 {
        // Fallback exact top-down 6-step shift for values with bits >= 60:
        asm.push(Rv64Inst::Addi {
            rd: dst,
            rs1: Rv64Reg::Zero,
            imm12: ((imm >> 54) & 0x3ff) as i16,
        });
        for s in [44u32, 33, 22, 11, 0] {
            asm.push(Rv64Inst::Slli {
                rd: dst,
                rs1: dst,
                shamt: 11,
            });
            let c = ((imm >> s) & 0x7ff) as i16;
            if c != 0 {
                asm.push(Rv64Inst::Addi {
                    rd: dst,
                    rs1: dst,
                    imm12: c,
                });
            }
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

impl TargetBackendKit for Riscv64BackendKit {
    fn isa(&self) -> TargetIsa {
        TargetIsa::Riscv64
    }

    fn reg_file(&self) -> RegFileSpec {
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
                    Rv64Reg::A0,
                    Rv64Reg::A1,
                    Rv64Reg::A2,
                    Rv64Reg::A3,
                    Rv64Reg::A4,
                    Rv64Reg::A5,
                    Rv64Reg::A6,
                    Rv64Reg::A7,
                ];
                let mut reqs = Vec::with_capacity(args.len() + 1);
                for (i, &arg) in args.iter().enumerate() {
                    if let Some(&r) = arg_regs.get(i) {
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

        let mut asm = Rv64AsmBuilder::new();
        let emit_order = func.reachable_rpo();
        let mut block_labels: BTreeMap<BlockId, u32> = BTreeMap::new();
        for &bid in &emit_order {
            block_labels.insert(bid, asm.new_label());
        }
        let epilogue_label = asm.new_label();

        // --- Prologue ---
        if alloc.frame.frame_bytes > 0 {
            asm.push(Rv64Inst::Addi {
                rd: Rv64Reg::Sp,
                rs1: Rv64Reg::Sp,
                imm12: -(alloc.frame.frame_bytes as i16),
            });
        }
        let spill_aligned = alloc.frame.raw_spill_bytes.div_ceil(16) * 16;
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

        // --- Entry parameter parallel copy ---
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

        for (pos_idx, &bid) in emit_order.iter().enumerate() {
            let blk = &func.blocks[bid.index()];
            let next_block = emit_order.get(pos_idx + 1).copied();
            asm.bind_label(block_labels[&bid]);

            for inst in &blk.insts {
                self.emit_inst(&mut asm, alloc, inst)?;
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

        // --- Epilogue ---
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
}

impl Riscv64BackendKit {
    fn emit_inst(
        &self,
        asm: &mut Rv64AsmBuilder,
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
            MirInst::BinOp { op, dst, lhs, rhs } => {
                let dloc = loc_of(*dst);
                if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                    return Ok(());
                }
                emit_rv64_load_loc(asm, SCRATCH_A, loc_of(*lhs))?;
                emit_rv64_load_loc(asm, SCRATCH_B, loc_of(*rhs))?;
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
                        // lhs <= rhs  <==>  !(rhs < lhs)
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
                if *region != MirMemRegion::Ram || *endian != MirEndian::Little {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "Load",
                        detail: "RV64 kit hook supports little-endian Ram loads".to_string(),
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
                match width {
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
                if *region != MirMemRegion::Ram || *endian != MirEndian::Little {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "Store",
                        detail: "RV64 kit hook supports little-endian Ram stores".to_string(),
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
                match width {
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
                    // value <= limit  <==>  limit >= value  <==>  bgeu limit, value, ok
                    asm.items.push(Rv64SymItem::Bgeu {
                        rs1: SCRATCH_B,
                        rs2: SCRATCH_A,
                        target: ok_lbl,
                    });
                } else {
                    // value < limit  <==>  bltu value, limit, ok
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
            MirInst::Call { .. } => Err(SharedRaError::UnsupportedOp {
                op: "Call",
                detail: "leaf RV64 shared_ra kit hook requires linked callee table".to_string(),
            }),
        }
    }
}
