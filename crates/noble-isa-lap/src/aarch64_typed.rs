#![forbid(unsafe_code)]
//! Adapted LAP (Lisp Assembly Program) Bidirectional Single-Specification AArch64 (`ARMv8-A`)
//! Encoder, Decoder & Symbolic Assembler for Noble Emitters.
//!
//! **Strict Structural Invariants:**
//! - [`A64Inst`] has **NO `Raw(u32)` / `Raw(Vec<u8>)` constructor** and **ZERO `#[allow(...)]`**
//!   lint suppressions. Emitting unvalidated raw AArch64 machine words is unrepresentable at
//!   compile time.
//! - Single shared table-driven bidirectional specifications (`COND_SPECS`, `BARRIER_OPT_SPECS`,
//!   `DP_REG_SPECS`, `ADD_SUB_IMM_SPECS`, `LOGICAL_IMM_SPECS`, `DP2SRC_SPECS`, `MOV_WIDE_SPECS`,
//!   `UNSIGNED_LS_SPECS`, `PAIR_LS_SPECS`, `UNCOND_BRANCH_IMM_SPECS`, `CB_SPECS`,
//!   `UNCOND_BRANCH_REG_SPECS`, `PC_REL_SPECS`, `EXC_SPECS`, `HINT_SPECS`, `BARRIER_SPECS`)
//!   drive BOTH [`encode_word`]/[`encode`] AND fail-closed [`decode_word`]/[`decode_stream`],
//!   guaranteeing `decode_word(encode_word(inst)) == Ok(inst)` and
//!   `encode_word(decode_word(w)) == Ok(w)`.
//! - Mirrors all 25 constructors of `Aarch64PureSem.A64Instr` and all 15 constructors of
//!   `Aarch64PureSem.A64Cond` in `verification/gpu-lower/proofs/Aarch64PureSem.lean` bit-for-bit,
//!   plus extended ARMv8-A arithmetic, load/store, pair, branch, PC-relative, barrier, hint, and
//!   exception instructions required by bare-metal multi-ISA codegen (`noble-multi-isa`).

use std::collections::BTreeMap;
use std::fmt;

use noble_ssa::nssa_call_ir::{CalleeRegistry, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};

/// 5-bit ARMv8-A AArch64 register encoding (`0..=30` = `x0..=x30`, `31` = `sp` or `xzr` by context).
///
/// Mirrors `Aarch64PureSem.A64Reg5` (`Fin 32`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum A64Reg {
    X0 = 0,
    X1 = 1,
    X2 = 2,
    X3 = 3,
    X4 = 4,
    X5 = 5,
    X6 = 6,
    X7 = 7,
    X8 = 8,
    X9 = 9,
    X10 = 10,
    X11 = 11,
    X12 = 12,
    X13 = 13,
    X14 = 14,
    X15 = 15,
    X16 = 16,
    X17 = 17,
    X18 = 18,
    X19 = 19,
    X20 = 20,
    X21 = 21,
    X22 = 22,
    X23 = 23,
    X24 = 24,
    X25 = 25,
    X26 = 26,
    X27 = 27,
    X28 = 28,
    X29 = 29,
    X30 = 30,
    SpZr = 31,
}

impl A64Reg {
    /// AAPCS64 frame pointer alias (`x29`).
    pub const FP: Self = Self::X29;
    /// AAPCS64 link register alias (`x30`).
    pub const LR: Self = Self::X30;
    /// Stack pointer context alias for 5-bit encoding `31`.
    pub const SP: Self = Self::SpZr;
    /// Zero register context alias for 5-bit encoding `31`.
    pub const XZR: Self = Self::SpZr;

    /// All 32 5-bit AArch64 register encodings in hardware order `0..=31`.
    pub const ALL: [Self; 32] = [
        Self::X0,
        Self::X1,
        Self::X2,
        Self::X3,
        Self::X4,
        Self::X5,
        Self::X6,
        Self::X7,
        Self::X8,
        Self::X9,
        Self::X10,
        Self::X11,
        Self::X12,
        Self::X13,
        Self::X14,
        Self::X15,
        Self::X16,
        Self::X17,
        Self::X18,
        Self::X19,
        Self::X20,
        Self::X21,
        Self::X22,
        Self::X23,
        Self::X24,
        Self::X25,
        Self::X26,
        Self::X27,
        Self::X28,
        Self::X29,
        Self::X30,
        Self::SpZr,
    ];

    /// Decode a 5-bit hardware register encoding (`0..=31`), failing closed on `>= 32`.
    pub const fn from_enc(enc: u8) -> Result<Self, A64EncodeError> {
        match enc {
            0 => Ok(Self::X0),
            1 => Ok(Self::X1),
            2 => Ok(Self::X2),
            3 => Ok(Self::X3),
            4 => Ok(Self::X4),
            5 => Ok(Self::X5),
            6 => Ok(Self::X6),
            7 => Ok(Self::X7),
            8 => Ok(Self::X8),
            9 => Ok(Self::X9),
            10 => Ok(Self::X10),
            11 => Ok(Self::X11),
            12 => Ok(Self::X12),
            13 => Ok(Self::X13),
            14 => Ok(Self::X14),
            15 => Ok(Self::X15),
            16 => Ok(Self::X16),
            17 => Ok(Self::X17),
            18 => Ok(Self::X18),
            19 => Ok(Self::X19),
            20 => Ok(Self::X20),
            21 => Ok(Self::X21),
            22 => Ok(Self::X22),
            23 => Ok(Self::X23),
            24 => Ok(Self::X24),
            25 => Ok(Self::X25),
            26 => Ok(Self::X26),
            27 => Ok(Self::X27),
            28 => Ok(Self::X28),
            29 => Ok(Self::X29),
            30 => Ok(Self::X30),
            31 => Ok(Self::SpZr),
            _ => Err(A64EncodeError::InvalidRegisterEncoding { enc }),
        }
    }

    /// Decode a 5-bit field already masked to `0..=31`.
    const fn from_u32_field(field: u32) -> Self {
        Self::ALL[(field & 31) as usize]
    }

    /// 5-bit hardware register encoding (`0..=31`).
    pub const fn enc(self) -> u8 {
        self as u8
    }

    /// 5-bit hardware register encoding widened to `u32`.
    pub const fn enc_u32(self) -> u32 {
        self as u32
    }

    /// Whether this register is AAPCS64 callee-saved (`x19..=x30`).
    pub const fn is_callee_saved(self) -> bool {
        let e = self as u8;
        e >= 19 && e <= 30
    }

    /// Canonical lowercase assembly name when `31` denotes `xzr`.
    pub const fn name_zr(self) -> &'static str {
        match self {
            Self::X0 => "x0",
            Self::X1 => "x1",
            Self::X2 => "x2",
            Self::X3 => "x3",
            Self::X4 => "x4",
            Self::X5 => "x5",
            Self::X6 => "x6",
            Self::X7 => "x7",
            Self::X8 => "x8",
            Self::X9 => "x9",
            Self::X10 => "x10",
            Self::X11 => "x11",
            Self::X12 => "x12",
            Self::X13 => "x13",
            Self::X14 => "x14",
            Self::X15 => "x15",
            Self::X16 => "x16",
            Self::X17 => "x17",
            Self::X18 => "x18",
            Self::X19 => "x19",
            Self::X20 => "x20",
            Self::X21 => "x21",
            Self::X22 => "x22",
            Self::X23 => "x23",
            Self::X24 => "x24",
            Self::X25 => "x25",
            Self::X26 => "x26",
            Self::X27 => "x27",
            Self::X28 => "x28",
            Self::X29 => "x29",
            Self::X30 => "x30",
            Self::SpZr => "xzr",
        }
    }

    /// Canonical lowercase assembly name when `31` denotes `sp`.
    pub const fn name_sp(self) -> &'static str {
        match self {
            Self::SpZr => "sp",
            other => other.name_zr(),
        }
    }
}

/// ARMv8-A 4-bit condition codes (`0x0..=0xe`, rejecting `0xf` fail-closed).
///
/// Mirrors `Aarch64PureSem.A64Cond` 1-to-1.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum A64Cond {
    Eq,
    Ne,
    Hs,
    Lo,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
    Al,
}

/// Single-specification bidirectional table for `A64Cond`: `(cond, enc4, mnemonic)`.
const COND_SPECS: [(A64Cond, u8, &str); 15] = [
    (A64Cond::Eq, 0x0, "eq"),
    (A64Cond::Ne, 0x1, "ne"),
    (A64Cond::Hs, 0x2, "hs"),
    (A64Cond::Lo, 0x3, "lo"),
    (A64Cond::Mi, 0x4, "mi"),
    (A64Cond::Pl, 0x5, "pl"),
    (A64Cond::Vs, 0x6, "vs"),
    (A64Cond::Vc, 0x7, "vc"),
    (A64Cond::Hi, 0x8, "hi"),
    (A64Cond::Ls, 0x9, "ls"),
    (A64Cond::Ge, 0xa, "ge"),
    (A64Cond::Lt, 0xb, "lt"),
    (A64Cond::Gt, 0xc, "gt"),
    (A64Cond::Le, 0xd, "le"),
    (A64Cond::Al, 0xe, "al"),
];

impl A64Cond {
    /// All 15 valid ARM64 condition codes (`eq..=al`).
    pub const ALL: [Self; 15] = [
        Self::Eq,
        Self::Ne,
        Self::Hs,
        Self::Lo,
        Self::Mi,
        Self::Pl,
        Self::Vs,
        Self::Vc,
        Self::Hi,
        Self::Ls,
        Self::Ge,
        Self::Lt,
        Self::Gt,
        Self::Le,
        Self::Al,
    ];

    /// 4-bit hardware condition encoding (`0x0..=0xe`).
    pub const fn enc(self) -> u8 {
        let mut i = 0;
        while i < COND_SPECS.len() {
            if COND_SPECS[i].0 as u8 == self as u8 {
                return COND_SPECS[i].1;
            }
            i += 1;
        }
        unreachable!()
    }

    /// Decode a 4-bit hardware condition encoding (`0x0..=0xe`), rejecting `0xf` and `>= 16`.
    pub const fn from_enc(enc: u8) -> Option<Self> {
        let mut i = 0;
        while i < COND_SPECS.len() {
            if COND_SPECS[i].1 == enc {
                return Some(COND_SPECS[i].0);
            }
            i += 1;
        }
        None
    }

    /// Lowercase ARM64 condition mnemonic matching `Aarch64PureSem.A64Cond`.
    pub const fn name(self) -> &'static str {
        let mut i = 0;
        while i < COND_SPECS.len() {
            if COND_SPECS[i].0 as u8 == self as u8 {
                return COND_SPECS[i].2;
            }
            i += 1;
        }
        unreachable!()
    }

    /// Invert condition code (`cond ^ 1`, used by `CSET` -> `CSINC rd, xzr, xzr, inv(cond)`).
    /// Fails closed on `A64Cond::Al` (whose bitwise inverse `0xf` is invalid in `A64Cond`).
    pub const fn invert(self) -> Result<Self, A64EncodeError> {
        let inv = self.enc() ^ 1;
        match Self::from_enc(inv) {
            Some(c) => Ok(c),
            None => Err(A64EncodeError::NonInvertibleCondition { cond: self }),
        }
    }
}

/// ARMv8-A 4-bit `CRm` memory-barrier domain option for `DMB`, `DSB`, and `ISB`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum A64BarrierOpt {
    Oshld,
    Oshst,
    Osh,
    Nshld,
    Nshst,
    Nsh,
    Ishld,
    Ishst,
    Ish,
    Ld,
    St,
    Sy,
}

/// Single-specification bidirectional table for barrier domain options: `(opt, crm4, name)`.
const BARRIER_OPT_SPECS: [(A64BarrierOpt, u8, &str); 12] = [
    (A64BarrierOpt::Oshld, 0x1, "oshld"),
    (A64BarrierOpt::Oshst, 0x2, "oshst"),
    (A64BarrierOpt::Osh, 0x3, "osh"),
    (A64BarrierOpt::Nshld, 0x5, "nshld"),
    (A64BarrierOpt::Nshst, 0x6, "nshst"),
    (A64BarrierOpt::Nsh, 0x7, "nsh"),
    (A64BarrierOpt::Ishld, 0x9, "ishld"),
    (A64BarrierOpt::Ishst, 0xa, "ishst"),
    (A64BarrierOpt::Ish, 0xb, "ish"),
    (A64BarrierOpt::Ld, 0xd, "ld"),
    (A64BarrierOpt::St, 0xe, "st"),
    (A64BarrierOpt::Sy, 0xf, "sy"),
];

impl A64BarrierOpt {
    /// All 12 architecturally defined ARMv8-A barrier domain options.
    pub const ALL: [Self; 12] = [
        Self::Oshld,
        Self::Oshst,
        Self::Osh,
        Self::Nshld,
        Self::Nshst,
        Self::Nsh,
        Self::Ishld,
        Self::Ishst,
        Self::Ish,
        Self::Ld,
        Self::St,
        Self::Sy,
    ];

    /// 4-bit `CRm` encoding.
    pub const fn enc(self) -> u8 {
        let mut i = 0;
        while i < BARRIER_OPT_SPECS.len() {
            if BARRIER_OPT_SPECS[i].0 as u8 == self as u8 {
                return BARRIER_OPT_SPECS[i].1;
            }
            i += 1;
        }
        unreachable!()
    }

    /// Decode a 4-bit `CRm` barrier option, rejecting reserved encodings (`0, 4, 8, 12`).
    pub const fn from_enc(enc: u8) -> Option<Self> {
        let mut i = 0;
        while i < BARRIER_OPT_SPECS.len() {
            if BARRIER_OPT_SPECS[i].1 == enc {
                return Some(BARRIER_OPT_SPECS[i].0);
            }
            i += 1;
        }
        None
    }

    /// Lowercase ARMv8-A barrier option mnemonic.
    pub const fn name(self) -> &'static str {
        let mut i = 0;
        while i < BARRIER_OPT_SPECS.len() {
            if BARRIER_OPT_SPECS[i].0 as u8 == self as u8 {
                return BARRIER_OPT_SPECS[i].2;
            }
            i += 1;
        }
        unreachable!()
    }
}

/// Addressing mode for 64-bit load/store pair (`LDP` / `STP`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum A64PairMode {
    /// Signed offset: `[Xn, #imm]`
    SignedOffset,
    /// Pre-indexed writeback: `[Xn, #imm]!`
    PreIndex,
    /// Post-indexed writeback: `[Xn], #imm`
    PostIndex,
}

impl A64PairMode {
    /// All 3 load/store pair addressing modes.
    pub const ALL: [Self; 3] = [Self::SignedOffset, Self::PreIndex, Self::PostIndex];
}

/// Fail-closed encoding error for [`A64Inst`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum A64EncodeError {
    InvalidRegisterEncoding {
        enc: u8,
    },
    NonInvertibleCondition {
        cond: A64Cond,
    },
    Imm12OutOfRange {
        op: &'static str,
        imm12: u16,
    },
    InvalidLogicalBitmask {
        op: &'static str,
        imm: u64,
    },
    ShiftOutOfRange {
        op: &'static str,
        shamt: u8,
        min: u8,
        max: u8,
    },
    HwOutOfRange {
        op: &'static str,
        hw: u8,
    },
    UnalignedBranchOffset {
        op: &'static str,
        byte_offset: i32,
    },
    BranchOffsetOutOfRange {
        op: &'static str,
        byte_offset: i32,
        min: i32,
        max: i32,
    },
    UnalignedMemOffset {
        op: &'static str,
        byte_offset: i32,
        align: u16,
    },
    MemOffsetOutOfRange {
        op: &'static str,
        byte_offset: i32,
        min: i32,
        max: i32,
    },
    PcRelOffsetOutOfRange {
        op: &'static str,
        offset: i32,
        min: i32,
        max: i32,
    },
}

impl fmt::Display for A64EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidRegisterEncoding { enc } => {
                write!(f, "E_A64_INVALID_REG: register encoding {enc} >= 32")
            }
            Self::NonInvertibleCondition { cond } => {
                write!(
                    f,
                    "E_A64_NON_INVERTIBLE_COND: condition `{}` cannot be inverted",
                    cond.name()
                )
            }
            Self::Imm12OutOfRange { op, imm12 } => {
                write!(
                    f,
                    "E_A64_IMM12_OOB: {op} immediate {imm12} exceeds 12-bit unsigned max 4095"
                )
            }
            Self::InvalidLogicalBitmask { op, imm } => {
                write!(
                    f,
                    "E_A64_INVALID_BITMASK: {op} immediate 0x{imm:016x} is not an N=1 64-bit cyclic run bitmask"
                )
            }
            Self::ShiftOutOfRange {
                op,
                shamt,
                min,
                max,
            } => {
                write!(
                    f,
                    "E_A64_SHIFT_OOB: {op} shift amount {shamt} outside {min}..={max}"
                )
            }
            Self::HwOutOfRange { op, hw } => {
                write!(f, "E_A64_HW_OOB: {op} halfword shift lane {hw} > 3")
            }
            Self::UnalignedBranchOffset { op, byte_offset } => {
                write!(
                    f,
                    "E_A64_BRANCH_UNALIGNED: {op} byte offset {byte_offset} is not 4-byte aligned"
                )
            }
            Self::BranchOffsetOutOfRange {
                op,
                byte_offset,
                min,
                max,
            } => {
                write!(
                    f,
                    "E_A64_BRANCH_OOB: {op} byte offset {byte_offset} outside {min}..={max}"
                )
            }
            Self::UnalignedMemOffset {
                op,
                byte_offset,
                align,
            } => {
                write!(
                    f,
                    "E_A64_MEM_UNALIGNED: {op} byte offset {byte_offset} is not {align}-byte aligned"
                )
            }
            Self::MemOffsetOutOfRange {
                op,
                byte_offset,
                min,
                max,
            } => {
                write!(
                    f,
                    "E_A64_MEM_OOB: {op} byte offset {byte_offset} outside {min}..={max}"
                )
            }
            Self::PcRelOffsetOutOfRange {
                op,
                offset,
                min,
                max,
            } => {
                write!(
                    f,
                    "E_A64_PCREL_OOB: {op} signed 21-bit offset {offset} outside {min}..={max}"
                )
            }
        }
    }
}

impl std::error::Error for A64EncodeError {}

/// Fail-closed decoding error for 32-bit AArch64 machine words and byte streams.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum A64DecodeError {
    UnalignedStreamLength { len: usize },
    UnknownOrInvalidWord { byte_offset: usize, word: u32 },
}

impl fmt::Display for A64DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnalignedStreamLength { len } => {
                write!(
                    f,
                    "E_A64_DECODE_UNALIGNED_STREAM: byte stream length {len} is not a multiple of 4"
                )
            }
            Self::UnknownOrInvalidWord { byte_offset, word } => {
                write!(
                    f,
                    "E_A64_DECODE_INVALID_WORD: unrecognized or invalid AArch64 word 0x{word:08x} at byte offset {byte_offset}"
                )
            }
        }
    }
}

impl std::error::Error for A64DecodeError {}

/// Closed, typed AArch64 (`ARMv8-A`) instruction AST (58 constructors, ZERO `Raw` variant).
///
/// Encompasses all 25 constructors of `Aarch64PureSem.A64Instr` bit-for-bit plus 33 extended
/// ARMv8-A instructions (multiply, divide, arithmetic right shift, flag-setting add/and,
/// sub-64-bit loads/stores, pair loads/stores, `MOVK`, `B`/`BL`/`BR`/`BLR`, `ADR`/`ADRP`,
/// exceptions `SVC`/`HVC`/`BRK`, hints `NOP`/`WFE`/`WFI`, and barriers `DMB`/`DSB`/`ISB`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum A64Inst {
    // --- Group A: Data-processing shifted register (64-bit, shift=0, imm6=0) ---
    AddReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    AddsReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    SubReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    SubsReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    AndReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    OrrReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    EorReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    AndsReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },

    // --- Group B: Add / Sub immediate (64-bit, sh=0, imm12 in 0..=4095) ---
    AddImm {
        rd: A64Reg,
        rn: A64Reg,
        imm12: u16,
    },
    AddsImm {
        rd: A64Reg,
        rn: A64Reg,
        imm12: u16,
    },
    SubImm {
        rd: A64Reg,
        rn: A64Reg,
        imm12: u16,
    },
    SubsImm {
        rd: A64Reg,
        rn: A64Reg,
        imm12: u16,
    },

    // --- Group C: Logical immediate (64-bit, N=1 single cyclic run bitmask) ---
    AndImm {
        rd: A64Reg,
        rn: A64Reg,
        imm: u64,
    },
    OrrImm {
        rd: A64Reg,
        rn: A64Reg,
        imm: u64,
    },
    EorImm {
        rd: A64Reg,
        rn: A64Reg,
        imm: u64,
    },
    AndsImm {
        rd: A64Reg,
        rn: A64Reg,
        imm: u64,
    },

    // --- Group D: Data-processing 2-source (variable shifts & divide) + Multiply ---
    LslReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    LsrReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    AsrReg {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    Udiv {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    Sdiv {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },
    Mul {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
    },

    // --- Group E: Immediate shifts (`UBFM` / `SBFM`, 64-bit) ---
    /// Logical shift left immediate (`shamt` in `1..=63`).
    LslImm {
        rd: A64Reg,
        rn: A64Reg,
        shamt: u8,
    },
    /// Logical shift right immediate (`shamt` in `0..=63`).
    LsrImm {
        rd: A64Reg,
        rn: A64Reg,
        shamt: u8,
    },
    /// Arithmetic shift right immediate (`shamt` in `0..=63`).
    AsrImm {
        rd: A64Reg,
        rn: A64Reg,
        shamt: u8,
    },

    // --- Group F: Move wide immediate (64-bit, `hw` in `0..=3`) ---
    Movz {
        rd: A64Reg,
        imm16: u16,
        hw: u8,
    },
    Movn {
        rd: A64Reg,
        imm16: u16,
        hw: u8,
    },
    Movk {
        rd: A64Reg,
        imm16: u16,
        hw: u8,
    },

    // --- Group G: Conditional select ---
    Csinc {
        rd: A64Reg,
        rn: A64Reg,
        rm: A64Reg,
        cond: A64Cond,
    },

    // --- Group H: Branches & Compare-and-Branch ---
    /// Unconditional PC-relative branch (`byte_offset` 4-byte aligned, `-134_217_728..=134_217_724`).
    B {
        byte_offset: i32,
    },
    /// Branch with link (`byte_offset` 4-byte aligned, `-134_217_728..=134_217_724`).
    Bl {
        byte_offset: i32,
    },
    /// Conditional branch (`byte_offset` 4-byte aligned, `-1_048_576..=1_048_572`).
    BCond {
        cond: A64Cond,
        byte_offset: i32,
    },
    /// Compare and branch on zero (`byte_offset` 4-byte aligned, `-1_048_576..=1_048_572`).
    Cbz {
        rt: A64Reg,
        byte_offset: i32,
    },
    /// Compare and branch on non-zero (`byte_offset` 4-byte aligned, `-1_048_576..=1_048_572`).
    Cbnz {
        rt: A64Reg,
        byte_offset: i32,
    },
    /// Unconditional branch to register.
    Br {
        rn: A64Reg,
    },
    /// Branch with link to register.
    Blr {
        rn: A64Reg,
    },
    /// Return from subroutine (`RET Xn`, standard `RET` = `Ret { rn: A64Reg::LR }`).
    Ret {
        rn: A64Reg,
    },

    // --- Group I: Unsigned-offset Loads & Stores (8/16/32/64-bit) ---
    LdrU8 {
        rt: A64Reg,
        rn: A64Reg,
        byte_offset: u16,
    },
    LdrU16 {
        rt: A64Reg,
        rn: A64Reg,
        byte_offset: u16,
    },
    LdrU32 {
        rt: A64Reg,
        rn: A64Reg,
        byte_offset: u16,
    },
    LdrU64 {
        rt: A64Reg,
        rn: A64Reg,
        byte_offset: u16,
    },
    StrU8 {
        rt: A64Reg,
        rn: A64Reg,
        byte_offset: u16,
    },
    StrU16 {
        rt: A64Reg,
        rn: A64Reg,
        byte_offset: u16,
    },
    StrU32 {
        rt: A64Reg,
        rn: A64Reg,
        byte_offset: u16,
    },
    StrU64 {
        rt: A64Reg,
        rn: A64Reg,
        byte_offset: u16,
    },

    // --- Group J: Load / Store Pair (64-bit, signed 8-byte-aligned offset `-512..=504`) ---
    Ldp {
        rt1: A64Reg,
        rt2: A64Reg,
        rn: A64Reg,
        byte_offset: i16,
        mode: A64PairMode,
    },
    Stp {
        rt1: A64Reg,
        rt2: A64Reg,
        rn: A64Reg,
        byte_offset: i16,
        mode: A64PairMode,
    },

    // --- Group K: PC-relative addressing (`ADR` / `ADRP`, signed 21-bit offset) ---
    Adr {
        rd: A64Reg,
        byte_offset: i32,
    },
    Adrp {
        rd: A64Reg,
        page_offset: i32,
    },

    // --- Group L: Exceptions, Hints & Barriers ---
    Svc {
        imm16: u16,
    },
    Hvc {
        imm16: u16,
    },
    Brk {
        imm16: u16,
    },
    Nop,
    Wfe,
    Wfi,
    Dmb(A64BarrierOpt),
    Dsb(A64BarrierOpt),
    Isb(A64BarrierOpt),
}

impl A64Inst {
    /// Total number of constructors in [`A64Inst`] (25 `Aarch64PureSem` + 33 extended ARMv8-A).
    pub const CONSTRUCTOR_COUNT: usize = 58;

    /// Number of constructors directly mirrored from `Aarch64PureSem.A64Instr`.
    pub const LEAN_MIRRORED_CONSTRUCTOR_COUNT: usize = 25;

    /// Canonical alias `CMP Xn, Xm` = `SUBS XZR, Xn, Xm`.
    pub const fn cmp_reg(rn: A64Reg, rm: A64Reg) -> Self {
        Self::SubsReg {
            rd: A64Reg::XZR,
            rn,
            rm,
        }
    }

    /// Canonical alias `CMP Xn, #imm12` = `SUBS XZR, Xn, #imm12`.
    pub const fn cmp_imm(rn: A64Reg, imm12: u16) -> Self {
        Self::SubsImm {
            rd: A64Reg::XZR,
            rn,
            imm12,
        }
    }

    /// Canonical alias `CMN Xn, Xm` = `ADDS XZR, Xn, Xm`.
    pub const fn cmn_reg(rn: A64Reg, rm: A64Reg) -> Self {
        Self::AddsReg {
            rd: A64Reg::XZR,
            rn,
            rm,
        }
    }

    /// Canonical alias `CMN Xn, #imm12` = `ADDS XZR, Xn, #imm12`.
    pub const fn cmn_imm(rn: A64Reg, imm12: u16) -> Self {
        Self::AddsImm {
            rd: A64Reg::XZR,
            rn,
            imm12,
        }
    }

    /// Canonical alias `TST Xn, Xm` = `ANDS XZR, Xn, Xm`.
    pub const fn tst_reg(rn: A64Reg, rm: A64Reg) -> Self {
        Self::AndsReg {
            rd: A64Reg::XZR,
            rn,
            rm,
        }
    }

    /// Canonical alias `TST Xn, #imm` = `ANDS XZR, Xn, #imm`.
    pub const fn tst_imm(rn: A64Reg, imm: u64) -> Self {
        Self::AndsImm {
            rd: A64Reg::XZR,
            rn,
            imm,
        }
    }

    /// Canonical alias `MOV Xd, Xm` = `ORR Xd, XZR, Xm`.
    pub const fn mov_reg(rd: A64Reg, rm: A64Reg) -> Self {
        Self::OrrReg {
            rd,
            rn: A64Reg::XZR,
            rm,
        }
    }

    /// Canonical alias `MOV SP, Xn` = `ADD SP, Xn, #0`.
    pub const fn mov_sp_from(rn: A64Reg) -> Self {
        Self::AddImm {
            rd: A64Reg::SP,
            rn,
            imm12: 0,
        }
    }

    /// Canonical alias `CSET Xd, cond` = `CSINC Xd, XZR, XZR, invert(cond)`.
    pub const fn cset(rd: A64Reg, cond: A64Cond) -> Result<Self, A64EncodeError> {
        match cond.invert() {
            Ok(inv) => Ok(Self::Csinc {
                rd,
                rn: A64Reg::XZR,
                rm: A64Reg::XZR,
                cond: inv,
            }),
            Err(e) => Err(e),
        }
    }

    /// Canonical alias `RET` = `RET X30`.
    pub const fn ret_lr() -> Self {
        Self::Ret { rn: A64Reg::LR }
    }
}

// ============================================================================
// Single-Specification Bidirectional Encoding / Decoding Tables
// ============================================================================

#[derive(Clone, Copy)]
enum DpRegKind {
    Add,
    Adds,
    Sub,
    Subs,
    And,
    Orr,
    Eor,
    Ands,
}

/// `(kind, base_word)` for 64-bit shifted-register ALU ops (`shift=0, imm6=0`).
const DP_REG_SPECS: [(DpRegKind, u32); 8] = [
    (DpRegKind::Add, 0x8B00_0000),
    (DpRegKind::Adds, 0xAB00_0000),
    (DpRegKind::Sub, 0xCB00_0000),
    (DpRegKind::Subs, 0xEB00_0000),
    (DpRegKind::And, 0x8A00_0000),
    (DpRegKind::Orr, 0xAA00_0000),
    (DpRegKind::Eor, 0xCA00_0000),
    (DpRegKind::Ands, 0xEA00_0000),
];
const DP_REG_MASK: u32 = 0xFFE0_FC00;

#[derive(Clone, Copy)]
enum AddSubImmKind {
    Add,
    Adds,
    Sub,
    Subs,
}

/// `(kind, base_word, op_name)` for 64-bit add/sub immediate (`sh=0`).
const ADD_SUB_IMM_SPECS: [(AddSubImmKind, u32, &str); 4] = [
    (AddSubImmKind::Add, 0x9100_0000, "add_imm"),
    (AddSubImmKind::Adds, 0xB100_0000, "adds_imm"),
    (AddSubImmKind::Sub, 0xD100_0000, "sub_imm"),
    (AddSubImmKind::Subs, 0xF100_0000, "subs_imm"),
];
const ADD_SUB_IMM_MASK: u32 = 0xFFC0_0000;

#[derive(Clone, Copy)]
enum LogicalImmKind {
    And,
    Orr,
    Eor,
    Ands,
}

/// `(kind, base_word_with_n1, op_name)` for 64-bit logical immediate (`N=1`).
const LOGICAL_IMM_SPECS: [(LogicalImmKind, u32, &str); 4] = [
    (LogicalImmKind::And, 0x9240_0000, "and_imm"),
    (LogicalImmKind::Orr, 0xB240_0000, "orr_imm"),
    (LogicalImmKind::Eor, 0xD240_0000, "eor_imm"),
    (LogicalImmKind::Ands, 0xF240_0000, "ands_imm"),
];
const LOGICAL_IMM_MASK: u32 = 0xFFC0_0000;

#[derive(Clone, Copy)]
enum Dp2SrcKind {
    Lsl,
    Lsr,
    Asr,
    Udiv,
    Sdiv,
    Mul,
}

/// `(kind, base_word)` for 64-bit 2-source data-processing + `MUL` (`MADD Xd, Xn, Xm, XZR`).
const DP2SRC_SPECS: [(Dp2SrcKind, u32); 6] = [
    (Dp2SrcKind::Lsl, 0x9AC0_2000),
    (Dp2SrcKind::Lsr, 0x9AC0_2400),
    (Dp2SrcKind::Asr, 0x9AC0_2800),
    (Dp2SrcKind::Udiv, 0x9AC0_0800),
    (Dp2SrcKind::Sdiv, 0x9AC0_0C00),
    (Dp2SrcKind::Mul, 0x9B00_7C00),
];
const DP2SRC_MASK: u32 = 0xFFE0_FC00;

#[derive(Clone, Copy)]
enum MovWideKind {
    Movz,
    Movn,
    Movk,
}

/// `(kind, base_word, op_name)` for 64-bit move-wide immediate.
const MOV_WIDE_SPECS: [(MovWideKind, u32, &str); 3] = [
    (MovWideKind::Movz, 0xD280_0000, "movz"),
    (MovWideKind::Movn, 0x9280_0000, "movn"),
    (MovWideKind::Movk, 0xF280_0000, "movk"),
];
const MOV_WIDE_MASK: u32 = 0xFF80_0000;

#[derive(Clone, Copy)]
enum UnsignedLsKind {
    LdrU8,
    LdrU16,
    LdrU32,
    LdrU64,
    StrU8,
    StrU16,
    StrU32,
    StrU64,
}

/// `(kind, base_word, scale_shift, op_name)` for unsigned-offset loads/stores.
const UNSIGNED_LS_SPECS: [(UnsignedLsKind, u32, u8, &str); 8] = [
    (UnsignedLsKind::LdrU8, 0x3940_0000, 0, "ldr_u8"),
    (UnsignedLsKind::LdrU16, 0x7940_0000, 1, "ldr_u16"),
    (UnsignedLsKind::LdrU32, 0xB940_0000, 2, "ldr_u32"),
    (UnsignedLsKind::LdrU64, 0xF940_0000, 3, "ldr_u64"),
    (UnsignedLsKind::StrU8, 0x3900_0000, 0, "str_u8"),
    (UnsignedLsKind::StrU16, 0x7900_0000, 1, "str_u16"),
    (UnsignedLsKind::StrU32, 0xB900_0000, 2, "str_u32"),
    (UnsignedLsKind::StrU64, 0xF900_0000, 3, "str_u64"),
];
const UNSIGNED_LS_MASK: u32 = 0xFFC0_0000;

/// `(is_load, mode, base_word, op_name)` for 64-bit `LDP`/`STP`.
const PAIR_LS_SPECS: [(bool, A64PairMode, u32, &str); 6] = [
    (false, A64PairMode::SignedOffset, 0xA900_0000, "stp"),
    (true, A64PairMode::SignedOffset, 0xA940_0000, "ldp"),
    (false, A64PairMode::PreIndex, 0xA980_0000, "stp_pre"),
    (true, A64PairMode::PreIndex, 0xA9C0_0000, "ldp_pre"),
    (false, A64PairMode::PostIndex, 0xA880_0000, "stp_post"),
    (true, A64PairMode::PostIndex, 0xA8C0_0000, "ldp_post"),
];
const PAIR_LS_MASK: u32 = 0xFFC0_0000;

/// `(is_bl, base_word, op_name)` for 26-bit PC-relative unconditional branch.
const UNCOND_BRANCH_IMM_SPECS: [(bool, u32, &str); 2] =
    [(false, 0x1400_0000, "b"), (true, 0x9400_0000, "bl")];
const UNCOND_BRANCH_IMM_MASK: u32 = 0xFC00_0000;

/// `(is_cbnz, base_word, op_name)` for 64-bit `CBZ` / `CBNZ`.
const CB_SPECS: [(bool, u32, &str); 2] = [(false, 0xB400_0000, "cbz"), (true, 0xB500_0000, "cbnz")];
const CB_MASK: u32 = 0xFF00_0000;

#[derive(Clone, Copy)]
enum BranchRegKind {
    Br,
    Blr,
    Ret,
}

/// `(kind, base_word)` for unconditional branch-to-register (`BR`, `BLR`, `RET`).
const UNCOND_BRANCH_REG_SPECS: [(BranchRegKind, u32); 3] = [
    (BranchRegKind::Br, 0xD61F_0000),
    (BranchRegKind::Blr, 0xD63F_0000),
    (BranchRegKind::Ret, 0xD65F_0000),
];
const UNCOND_BRANCH_REG_MASK: u32 = 0xFFFF_FC1F;

/// `(is_adrp, base_word, op_name)` for `ADR` / `ADRP`.
const PC_REL_SPECS: [(bool, u32, &str); 2] =
    [(false, 0x1000_0000, "adr"), (true, 0x9000_0000, "adrp")];
const PC_REL_MASK: u32 = 0x9F00_0000;

#[derive(Clone, Copy)]
enum ExcKind {
    Svc,
    Hvc,
    Brk,
}

/// `(kind, base_word)` for exception generation (`SVC`, `HVC`, `BRK`).
const EXC_SPECS: [(ExcKind, u32); 3] = [
    (ExcKind::Svc, 0xD400_0001),
    (ExcKind::Hvc, 0xD400_0002),
    (ExcKind::Brk, 0xD420_0000),
];
const EXC_MASK: u32 = 0xFFE0_001F;

#[derive(Clone, Copy)]
enum HintKind {
    Nop,
    Wfe,
    Wfi,
}

/// `(kind, exact_word)` for exact-word architectural hints.
const HINT_SPECS: [(HintKind, u32); 3] = [
    (HintKind::Nop, 0xD503_201F),
    (HintKind::Wfe, 0xD503_205F),
    (HintKind::Wfi, 0xD503_207F),
];

#[derive(Clone, Copy)]
enum BarrierKind {
    Dsb,
    Dmb,
    Isb,
}

/// `(kind, base_word)` for memory/instruction barriers (`CRm` in bits `[11:8]`).
const BARRIER_SPECS: [(BarrierKind, u32); 3] = [
    (BarrierKind::Dsb, 0xD503_309F),
    (BarrierKind::Dmb, 0xD503_30BF),
    (BarrierKind::Isb, 0xD503_30DF),
];
const BARRIER_MASK: u32 = 0xFFFF_F0FF;

// Bitfield / conditional constants shared by encoder & decoder
const UBFM_64_BASE: u32 = 0xD340_0000;
const SBFM_64_BASE: u32 = 0x9340_0000;
const BFM_64_MASK: u32 = 0xFFC0_0000;
const CSINC_64_BASE: u32 = 0x9A80_0400;
const CSINC_64_MASK: u32 = 0xFFE0_0C00;
const BCOND_BASE: u32 = 0x5400_0000;
const BCOND_MASK: u32 = 0xFF00_0010;

// ============================================================================
// Shared Bitmask & Signed-Immediate Bidirectional Helpers
// ============================================================================

/// Encode a 64-bit single-cyclic-run logical bitmask immediate (`N = 1`, matching
/// `Aarch64PureSem.decodeBitMask64`) into `(immr: 0..=63, imms: 0..=62)`.
pub const fn encode_bitmask64(imm: u64) -> Option<(u8, u8)> {
    if imm == 0 || imm == u64::MAX {
        return None;
    }
    let ones_count = imm.count_ones();
    if ones_count == 0 || ones_count >= 64 {
        return None;
    }
    let ones_mask = (1u64 << ones_count) - 1;
    // Locate the unique 0->1 cyclic transition (bit `start` = 1, bit `(start+63)%64` = 0).
    let transitions = imm & !(imm.rotate_left(1));
    if transitions.count_ones() != 1 {
        return None;
    }
    let start = transitions.trailing_zeros();
    if imm.rotate_right(start) != ones_mask {
        return None;
    }
    let immr = ((64 - start) % 64) as u8;
    let imms = (ones_count - 1) as u8;
    Some((immr, imms))
}

/// Decode a 64-bit `N = 1` logical bitmask immediate from `(immr, imms)`,
/// mirroring `Aarch64PureSem.decodeBitMask64` identically.
pub const fn decode_bitmask64(immr: u8, imms: u8) -> Option<u64> {
    if imms >= 63 || immr >= 64 {
        return None;
    }
    let ones = (1u64 << (imms as u32 + 1)) - 1;
    Some(ones.rotate_right(immr as u32))
}

const fn sign_extend_i32(raw: u32, bits: u32) -> i32 {
    let shift = 32 - bits;
    ((raw << shift) as i32) >> shift
}

const fn validate_branch_offset(
    op: &'static str,
    byte_offset: i32,
    imm_bits: u32,
) -> Result<u32, A64EncodeError> {
    if (byte_offset & 3) != 0 {
        return Err(A64EncodeError::UnalignedBranchOffset { op, byte_offset });
    }
    let min = -(1i32 << (imm_bits + 1));
    let max = (1i32 << (imm_bits + 1)) - 4;
    if byte_offset < min || byte_offset > max {
        return Err(A64EncodeError::BranchOffsetOutOfRange {
            op,
            byte_offset,
            min,
            max,
        });
    }
    let mask = (1u32 << imm_bits) - 1;
    Ok(((byte_offset >> 2) as u32) & mask)
}

const fn validate_imm12(op: &'static str, imm12: u16) -> Result<u32, A64EncodeError> {
    if imm12 > 0x0FFF {
        return Err(A64EncodeError::Imm12OutOfRange { op, imm12 });
    }
    Ok(imm12 as u32)
}

const fn validate_hw(op: &'static str, hw: u8) -> Result<u32, A64EncodeError> {
    if hw > 3 {
        return Err(A64EncodeError::HwOutOfRange { op, hw });
    }
    Ok(hw as u32)
}

const fn encode_dp_reg(kind: DpRegKind, rd: A64Reg, rn: A64Reg, rm: A64Reg) -> u32 {
    let mut i = 0;
    while i < DP_REG_SPECS.len() {
        if DP_REG_SPECS[i].0 as u8 == kind as u8 {
            return DP_REG_SPECS[i].1 | (rm.enc_u32() << 16) | (rn.enc_u32() << 5) | rd.enc_u32();
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_add_sub_imm(
    kind: AddSubImmKind,
    rd: A64Reg,
    rn: A64Reg,
    imm12: u16,
) -> Result<u32, A64EncodeError> {
    let mut i = 0;
    while i < ADD_SUB_IMM_SPECS.len() {
        if ADD_SUB_IMM_SPECS[i].0 as u8 == kind as u8 {
            let base = ADD_SUB_IMM_SPECS[i].1;
            let op = ADD_SUB_IMM_SPECS[i].2;
            let imm = match validate_imm12(op, imm12) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            return Ok(base | (imm << 10) | (rn.enc_u32() << 5) | rd.enc_u32());
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_logical_imm(
    kind: LogicalImmKind,
    rd: A64Reg,
    rn: A64Reg,
    imm: u64,
) -> Result<u32, A64EncodeError> {
    let mut i = 0;
    while i < LOGICAL_IMM_SPECS.len() {
        if LOGICAL_IMM_SPECS[i].0 as u8 == kind as u8 {
            let base = LOGICAL_IMM_SPECS[i].1;
            let op = LOGICAL_IMM_SPECS[i].2;
            let (immr, imms) = match encode_bitmask64(imm) {
                Some(pair) => pair,
                None => return Err(A64EncodeError::InvalidLogicalBitmask { op, imm }),
            };
            return Ok(base
                | ((immr as u32) << 16)
                | ((imms as u32) << 10)
                | (rn.enc_u32() << 5)
                | rd.enc_u32());
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_dp2src(kind: Dp2SrcKind, rd: A64Reg, rn: A64Reg, rm: A64Reg) -> u32 {
    let mut i = 0;
    while i < DP2SRC_SPECS.len() {
        if DP2SRC_SPECS[i].0 as u8 == kind as u8 {
            return DP2SRC_SPECS[i].1 | (rm.enc_u32() << 16) | (rn.enc_u32() << 5) | rd.enc_u32();
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_mov_wide(
    kind: MovWideKind,
    rd: A64Reg,
    imm16: u16,
    hw: u8,
) -> Result<u32, A64EncodeError> {
    let mut i = 0;
    while i < MOV_WIDE_SPECS.len() {
        if MOV_WIDE_SPECS[i].0 as u8 == kind as u8 {
            let base = MOV_WIDE_SPECS[i].1;
            let op = MOV_WIDE_SPECS[i].2;
            let hw_u = match validate_hw(op, hw) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            return Ok(base | (hw_u << 21) | ((imm16 as u32) << 5) | rd.enc_u32());
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_unsigned_ls(
    kind: UnsignedLsKind,
    rt: A64Reg,
    rn: A64Reg,
    byte_offset: u16,
) -> Result<u32, A64EncodeError> {
    let mut i = 0;
    while i < UNSIGNED_LS_SPECS.len() {
        if UNSIGNED_LS_SPECS[i].0 as u8 == kind as u8 {
            let base = UNSIGNED_LS_SPECS[i].1;
            let shift = UNSIGNED_LS_SPECS[i].2;
            let op = UNSIGNED_LS_SPECS[i].3;
            let align = 1u16 << shift;
            if (byte_offset & (align - 1)) != 0 {
                return Err(A64EncodeError::UnalignedMemOffset {
                    op,
                    byte_offset: byte_offset as i32,
                    align,
                });
            }
            let scaled = byte_offset >> shift;
            if scaled > 0x0FFF {
                return Err(A64EncodeError::MemOffsetOutOfRange {
                    op,
                    byte_offset: byte_offset as i32,
                    min: 0,
                    max: (0x0FFF_i32) << shift,
                });
            }
            return Ok(base | ((scaled as u32) << 10) | (rn.enc_u32() << 5) | rt.enc_u32());
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_pair_ls(
    is_load: bool,
    mode: A64PairMode,
    rt1: A64Reg,
    rt2: A64Reg,
    rn: A64Reg,
    byte_offset: i16,
) -> Result<u32, A64EncodeError> {
    let mut i = 0;
    while i < PAIR_LS_SPECS.len() {
        if PAIR_LS_SPECS[i].0 == is_load && PAIR_LS_SPECS[i].1 as u8 == mode as u8 {
            let base = PAIR_LS_SPECS[i].2;
            let op = PAIR_LS_SPECS[i].3;
            if (byte_offset & 7) != 0 {
                return Err(A64EncodeError::UnalignedMemOffset {
                    op,
                    byte_offset: byte_offset as i32,
                    align: 8,
                });
            }
            if byte_offset < -512 || byte_offset > 504 {
                return Err(A64EncodeError::MemOffsetOutOfRange {
                    op,
                    byte_offset: byte_offset as i32,
                    min: -512,
                    max: 504,
                });
            }
            let simm7 = ((byte_offset >> 3) as u32) & 0x7F;
            return Ok(base
                | (simm7 << 15)
                | (rt2.enc_u32() << 10)
                | (rn.enc_u32() << 5)
                | rt1.enc_u32());
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_pc_rel(is_adrp: bool, rd: A64Reg, offset: i32) -> Result<u32, A64EncodeError> {
    let mut i = 0;
    while i < PC_REL_SPECS.len() {
        if PC_REL_SPECS[i].0 == is_adrp {
            let base = PC_REL_SPECS[i].1;
            let op = PC_REL_SPECS[i].2;
            let min = -(1i32 << 20);
            let max = (1i32 << 20) - 1;
            if offset < min || offset > max {
                return Err(A64EncodeError::PcRelOffsetOutOfRange {
                    op,
                    offset,
                    min,
                    max,
                });
            }
            let u = (offset as u32) & 0x001F_FFFF;
            let immlo = u & 3;
            let immhi = (u >> 2) & 0x0007_FFFF;
            return Ok(base | (immlo << 29) | (immhi << 5) | rd.enc_u32());
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_branch_reg(kind: BranchRegKind, rn: A64Reg) -> u32 {
    let mut i = 0;
    while i < UNCOND_BRANCH_REG_SPECS.len() {
        if UNCOND_BRANCH_REG_SPECS[i].0 as u8 == kind as u8 {
            return UNCOND_BRANCH_REG_SPECS[i].1 | (rn.enc_u32() << 5);
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_exc(kind: ExcKind, imm16: u16) -> u32 {
    let mut i = 0;
    while i < EXC_SPECS.len() {
        if EXC_SPECS[i].0 as u8 == kind as u8 {
            return EXC_SPECS[i].1 | ((imm16 as u32) << 5);
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_hint(kind: HintKind) -> u32 {
    let mut i = 0;
    while i < HINT_SPECS.len() {
        if HINT_SPECS[i].0 as u8 == kind as u8 {
            return HINT_SPECS[i].1;
        }
        i += 1;
    }
    unreachable!()
}

const fn encode_barrier(kind: BarrierKind, opt: A64BarrierOpt) -> u32 {
    let mut i = 0;
    while i < BARRIER_SPECS.len() {
        if BARRIER_SPECS[i].0 as u8 == kind as u8 {
            return BARRIER_SPECS[i].1 | ((opt.enc() as u32) << 8);
        }
        i += 1;
    }
    unreachable!()
}

// ============================================================================
// Public Bidirectional Encoder & Decoder API
// ============================================================================

/// Encode one typed [`A64Inst`] into its exact 32-bit ARMv8-A machine word (fail-closed).
pub const fn encode_word(inst: &A64Inst) -> Result<u32, A64EncodeError> {
    match *inst {
        A64Inst::AddReg { rd, rn, rm } => Ok(encode_dp_reg(DpRegKind::Add, rd, rn, rm)),
        A64Inst::AddsReg { rd, rn, rm } => Ok(encode_dp_reg(DpRegKind::Adds, rd, rn, rm)),
        A64Inst::SubReg { rd, rn, rm } => Ok(encode_dp_reg(DpRegKind::Sub, rd, rn, rm)),
        A64Inst::SubsReg { rd, rn, rm } => Ok(encode_dp_reg(DpRegKind::Subs, rd, rn, rm)),
        A64Inst::AndReg { rd, rn, rm } => Ok(encode_dp_reg(DpRegKind::And, rd, rn, rm)),
        A64Inst::OrrReg { rd, rn, rm } => Ok(encode_dp_reg(DpRegKind::Orr, rd, rn, rm)),
        A64Inst::EorReg { rd, rn, rm } => Ok(encode_dp_reg(DpRegKind::Eor, rd, rn, rm)),
        A64Inst::AndsReg { rd, rn, rm } => Ok(encode_dp_reg(DpRegKind::Ands, rd, rn, rm)),

        A64Inst::AddImm { rd, rn, imm12 } => encode_add_sub_imm(AddSubImmKind::Add, rd, rn, imm12),
        A64Inst::AddsImm { rd, rn, imm12 } => {
            encode_add_sub_imm(AddSubImmKind::Adds, rd, rn, imm12)
        }
        A64Inst::SubImm { rd, rn, imm12 } => encode_add_sub_imm(AddSubImmKind::Sub, rd, rn, imm12),
        A64Inst::SubsImm { rd, rn, imm12 } => {
            encode_add_sub_imm(AddSubImmKind::Subs, rd, rn, imm12)
        }

        A64Inst::AndImm { rd, rn, imm } => encode_logical_imm(LogicalImmKind::And, rd, rn, imm),
        A64Inst::OrrImm { rd, rn, imm } => encode_logical_imm(LogicalImmKind::Orr, rd, rn, imm),
        A64Inst::EorImm { rd, rn, imm } => encode_logical_imm(LogicalImmKind::Eor, rd, rn, imm),
        A64Inst::AndsImm { rd, rn, imm } => encode_logical_imm(LogicalImmKind::Ands, rd, rn, imm),

        A64Inst::LslReg { rd, rn, rm } => Ok(encode_dp2src(Dp2SrcKind::Lsl, rd, rn, rm)),
        A64Inst::LsrReg { rd, rn, rm } => Ok(encode_dp2src(Dp2SrcKind::Lsr, rd, rn, rm)),
        A64Inst::AsrReg { rd, rn, rm } => Ok(encode_dp2src(Dp2SrcKind::Asr, rd, rn, rm)),
        A64Inst::Udiv { rd, rn, rm } => Ok(encode_dp2src(Dp2SrcKind::Udiv, rd, rn, rm)),
        A64Inst::Sdiv { rd, rn, rm } => Ok(encode_dp2src(Dp2SrcKind::Sdiv, rd, rn, rm)),
        A64Inst::Mul { rd, rn, rm } => Ok(encode_dp2src(Dp2SrcKind::Mul, rd, rn, rm)),

        A64Inst::LslImm { rd, rn, shamt } => {
            if shamt == 0 || shamt >= 64 {
                return Err(A64EncodeError::ShiftOutOfRange {
                    op: "lsl_imm",
                    shamt,
                    min: 1,
                    max: 63,
                });
            }
            let immr = (64 - shamt) as u32;
            let imms = (63 - shamt) as u32;
            Ok(UBFM_64_BASE | (immr << 16) | (imms << 10) | (rn.enc_u32() << 5) | rd.enc_u32())
        }
        A64Inst::LsrImm { rd, rn, shamt } => {
            if shamt >= 64 {
                return Err(A64EncodeError::ShiftOutOfRange {
                    op: "lsr_imm",
                    shamt,
                    min: 0,
                    max: 63,
                });
            }
            Ok(UBFM_64_BASE
                | ((shamt as u32) << 16)
                | (63u32 << 10)
                | (rn.enc_u32() << 5)
                | rd.enc_u32())
        }
        A64Inst::AsrImm { rd, rn, shamt } => {
            if shamt >= 64 {
                return Err(A64EncodeError::ShiftOutOfRange {
                    op: "asr_imm",
                    shamt,
                    min: 0,
                    max: 63,
                });
            }
            Ok(SBFM_64_BASE
                | ((shamt as u32) << 16)
                | (63u32 << 10)
                | (rn.enc_u32() << 5)
                | rd.enc_u32())
        }

        A64Inst::Movz { rd, imm16, hw } => encode_mov_wide(MovWideKind::Movz, rd, imm16, hw),
        A64Inst::Movn { rd, imm16, hw } => encode_mov_wide(MovWideKind::Movn, rd, imm16, hw),
        A64Inst::Movk { rd, imm16, hw } => encode_mov_wide(MovWideKind::Movk, rd, imm16, hw),

        A64Inst::Csinc { rd, rn, rm, cond } => Ok(CSINC_64_BASE
            | (rm.enc_u32() << 16)
            | ((cond.enc() as u32) << 12)
            | (rn.enc_u32() << 5)
            | rd.enc_u32()),

        A64Inst::B { byte_offset } => {
            let imm26 = match validate_branch_offset("b", byte_offset, 26) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok(UNCOND_BRANCH_IMM_SPECS[0].1 | imm26)
        }
        A64Inst::Bl { byte_offset } => {
            let imm26 = match validate_branch_offset("bl", byte_offset, 26) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok(UNCOND_BRANCH_IMM_SPECS[1].1 | imm26)
        }
        A64Inst::BCond { cond, byte_offset } => {
            let imm19 = match validate_branch_offset("b.cond", byte_offset, 19) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok(BCOND_BASE | (imm19 << 5) | (cond.enc() as u32))
        }
        A64Inst::Cbz { rt, byte_offset } => {
            let imm19 = match validate_branch_offset("cbz", byte_offset, 19) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok(CB_SPECS[0].1 | (imm19 << 5) | rt.enc_u32())
        }
        A64Inst::Cbnz { rt, byte_offset } => {
            let imm19 = match validate_branch_offset("cbnz", byte_offset, 19) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok(CB_SPECS[1].1 | (imm19 << 5) | rt.enc_u32())
        }
        A64Inst::Br { rn } => Ok(encode_branch_reg(BranchRegKind::Br, rn)),
        A64Inst::Blr { rn } => Ok(encode_branch_reg(BranchRegKind::Blr, rn)),
        A64Inst::Ret { rn } => Ok(encode_branch_reg(BranchRegKind::Ret, rn)),

        A64Inst::LdrU8 {
            rt,
            rn,
            byte_offset,
        } => encode_unsigned_ls(UnsignedLsKind::LdrU8, rt, rn, byte_offset),
        A64Inst::LdrU16 {
            rt,
            rn,
            byte_offset,
        } => encode_unsigned_ls(UnsignedLsKind::LdrU16, rt, rn, byte_offset),
        A64Inst::LdrU32 {
            rt,
            rn,
            byte_offset,
        } => encode_unsigned_ls(UnsignedLsKind::LdrU32, rt, rn, byte_offset),
        A64Inst::LdrU64 {
            rt,
            rn,
            byte_offset,
        } => encode_unsigned_ls(UnsignedLsKind::LdrU64, rt, rn, byte_offset),
        A64Inst::StrU8 {
            rt,
            rn,
            byte_offset,
        } => encode_unsigned_ls(UnsignedLsKind::StrU8, rt, rn, byte_offset),
        A64Inst::StrU16 {
            rt,
            rn,
            byte_offset,
        } => encode_unsigned_ls(UnsignedLsKind::StrU16, rt, rn, byte_offset),
        A64Inst::StrU32 {
            rt,
            rn,
            byte_offset,
        } => encode_unsigned_ls(UnsignedLsKind::StrU32, rt, rn, byte_offset),
        A64Inst::StrU64 {
            rt,
            rn,
            byte_offset,
        } => encode_unsigned_ls(UnsignedLsKind::StrU64, rt, rn, byte_offset),

        A64Inst::Ldp {
            rt1,
            rt2,
            rn,
            byte_offset,
            mode,
        } => encode_pair_ls(true, mode, rt1, rt2, rn, byte_offset),
        A64Inst::Stp {
            rt1,
            rt2,
            rn,
            byte_offset,
            mode,
        } => encode_pair_ls(false, mode, rt1, rt2, rn, byte_offset),

        A64Inst::Adr { rd, byte_offset } => encode_pc_rel(false, rd, byte_offset),
        A64Inst::Adrp { rd, page_offset } => encode_pc_rel(true, rd, page_offset),

        A64Inst::Svc { imm16 } => Ok(encode_exc(ExcKind::Svc, imm16)),
        A64Inst::Hvc { imm16 } => Ok(encode_exc(ExcKind::Hvc, imm16)),
        A64Inst::Brk { imm16 } => Ok(encode_exc(ExcKind::Brk, imm16)),

        A64Inst::Nop => Ok(encode_hint(HintKind::Nop)),
        A64Inst::Wfe => Ok(encode_hint(HintKind::Wfe)),
        A64Inst::Wfi => Ok(encode_hint(HintKind::Wfi)),

        A64Inst::Dmb(opt) => Ok(encode_barrier(BarrierKind::Dmb, opt)),
        A64Inst::Dsb(opt) => Ok(encode_barrier(BarrierKind::Dsb, opt)),
        A64Inst::Isb(opt) => Ok(encode_barrier(BarrierKind::Isb, opt)),
    }
}

/// Encode one typed [`A64Inst`] into its 4 little-endian machine bytes.
pub const fn encode(inst: &A64Inst) -> Result<[u8; 4], A64EncodeError> {
    match encode_word(inst) {
        Ok(w) => Ok(w.to_le_bytes()),
        Err(e) => Err(e),
    }
}

/// Encode a slice of typed [`A64Inst`] instructions into exact little-endian AArch64 bytes.
pub fn encode_stream(insts: &[A64Inst]) -> Result<Vec<u8>, A64EncodeError> {
    let mut out = Vec::with_capacity(insts.len().saturating_mul(4));
    for inst in insts {
        out.extend_from_slice(&encode(inst)?);
    }
    Ok(out)
}

/// Decode one 32-bit ARMv8-A machine word into its unique typed [`A64Inst`] (fail-closed).
pub const fn decode_word(word: u32) -> Result<A64Inst, A64DecodeError> {
    let rd = A64Reg::from_u32_field(word);
    let rn = A64Reg::from_u32_field(word >> 5);
    let rm = A64Reg::from_u32_field(word >> 16);
    let imm12 = ((word >> 10) & 0x0FFF) as u16;
    let imm16 = ((word >> 5) & 0xFFFF) as u16;
    let hw = ((word >> 21) & 3) as u8;

    // 1. Exact-word hints (NOP, WFE, WFI)
    let mut i = 0;
    while i < HINT_SPECS.len() {
        if word == HINT_SPECS[i].1 {
            return Ok(match HINT_SPECS[i].0 {
                HintKind::Nop => A64Inst::Nop,
                HintKind::Wfe => A64Inst::Wfe,
                HintKind::Wfi => A64Inst::Wfi,
            });
        }
        i += 1;
    }

    // 2. Barriers (DSB, DMB, ISB)
    let mut i = 0;
    while i < BARRIER_SPECS.len() {
        if (word & BARRIER_MASK) == BARRIER_SPECS[i].1 {
            let crm = ((word >> 8) & 0xF) as u8;
            if let Some(opt) = A64BarrierOpt::from_enc(crm) {
                return Ok(match BARRIER_SPECS[i].0 {
                    BarrierKind::Dsb => A64Inst::Dsb(opt),
                    BarrierKind::Dmb => A64Inst::Dmb(opt),
                    BarrierKind::Isb => A64Inst::Isb(opt),
                });
            }
            return Err(A64DecodeError::UnknownOrInvalidWord {
                byte_offset: 0,
                word,
            });
        }
        i += 1;
    }

    // 3. Exceptions (SVC, HVC, BRK)
    let mut i = 0;
    while i < EXC_SPECS.len() {
        if (word & EXC_MASK) == EXC_SPECS[i].1 {
            return Ok(match EXC_SPECS[i].0 {
                ExcKind::Svc => A64Inst::Svc { imm16 },
                ExcKind::Hvc => A64Inst::Hvc { imm16 },
                ExcKind::Brk => A64Inst::Brk { imm16 },
            });
        }
        i += 1;
    }

    // 4. Unconditional branch to register (BR, BLR, RET)
    let mut i = 0;
    while i < UNCOND_BRANCH_REG_SPECS.len() {
        if (word & UNCOND_BRANCH_REG_MASK) == UNCOND_BRANCH_REG_SPECS[i].1 {
            return Ok(match UNCOND_BRANCH_REG_SPECS[i].0 {
                BranchRegKind::Br => A64Inst::Br { rn },
                BranchRegKind::Blr => A64Inst::Blr { rn },
                BranchRegKind::Ret => A64Inst::Ret { rn },
            });
        }
        i += 1;
    }

    // 5. Data-processing shifted register (64-bit, shift=0, imm6=0)
    let mut i = 0;
    while i < DP_REG_SPECS.len() {
        if (word & DP_REG_MASK) == DP_REG_SPECS[i].1 {
            return Ok(match DP_REG_SPECS[i].0 {
                DpRegKind::Add => A64Inst::AddReg { rd, rn, rm },
                DpRegKind::Adds => A64Inst::AddsReg { rd, rn, rm },
                DpRegKind::Sub => A64Inst::SubReg { rd, rn, rm },
                DpRegKind::Subs => A64Inst::SubsReg { rd, rn, rm },
                DpRegKind::And => A64Inst::AndReg { rd, rn, rm },
                DpRegKind::Orr => A64Inst::OrrReg { rd, rn, rm },
                DpRegKind::Eor => A64Inst::EorReg { rd, rn, rm },
                DpRegKind::Ands => A64Inst::AndsReg { rd, rn, rm },
            });
        }
        i += 1;
    }

    // 6. Add / Sub immediate (64-bit, sh=0)
    let mut i = 0;
    while i < ADD_SUB_IMM_SPECS.len() {
        if (word & ADD_SUB_IMM_MASK) == ADD_SUB_IMM_SPECS[i].1 {
            return Ok(match ADD_SUB_IMM_SPECS[i].0 {
                AddSubImmKind::Add => A64Inst::AddImm { rd, rn, imm12 },
                AddSubImmKind::Adds => A64Inst::AddsImm { rd, rn, imm12 },
                AddSubImmKind::Sub => A64Inst::SubImm { rd, rn, imm12 },
                AddSubImmKind::Subs => A64Inst::SubsImm { rd, rn, imm12 },
            });
        }
        i += 1;
    }

    // 7. Logical immediate (64-bit, N=1)
    let mut i = 0;
    while i < LOGICAL_IMM_SPECS.len() {
        if (word & LOGICAL_IMM_MASK) == LOGICAL_IMM_SPECS[i].1 {
            let immr = ((word >> 16) & 0x3F) as u8;
            let imms = ((word >> 10) & 0x3F) as u8;
            if let Some(imm) = decode_bitmask64(immr, imms) {
                return Ok(match LOGICAL_IMM_SPECS[i].0 {
                    LogicalImmKind::And => A64Inst::AndImm { rd, rn, imm },
                    LogicalImmKind::Orr => A64Inst::OrrImm { rd, rn, imm },
                    LogicalImmKind::Eor => A64Inst::EorImm { rd, rn, imm },
                    LogicalImmKind::Ands => A64Inst::AndsImm { rd, rn, imm },
                });
            }
            return Err(A64DecodeError::UnknownOrInvalidWord {
                byte_offset: 0,
                word,
            });
        }
        i += 1;
    }

    // 8. Data-processing 2-source (variable shifts, UDIV, SDIV) + MUL
    let mut i = 0;
    while i < DP2SRC_SPECS.len() {
        if (word & DP2SRC_MASK) == DP2SRC_SPECS[i].1 {
            return Ok(match DP2SRC_SPECS[i].0 {
                Dp2SrcKind::Lsl => A64Inst::LslReg { rd, rn, rm },
                Dp2SrcKind::Lsr => A64Inst::LsrReg { rd, rn, rm },
                Dp2SrcKind::Asr => A64Inst::AsrReg { rd, rn, rm },
                Dp2SrcKind::Udiv => A64Inst::Udiv { rd, rn, rm },
                Dp2SrcKind::Sdiv => A64Inst::Sdiv { rd, rn, rm },
                Dp2SrcKind::Mul => A64Inst::Mul { rd, rn, rm },
            });
        }
        i += 1;
    }

    // 9. Immediate shifts (`UBFM` -> LSR/LSL, `SBFM` -> ASR)
    if (word & BFM_64_MASK) == UBFM_64_BASE {
        let immr = ((word >> 16) & 0x3F) as u8;
        let imms = ((word >> 10) & 0x3F) as u8;
        if imms == 63 {
            return Ok(A64Inst::LsrImm {
                rd,
                rn,
                shamt: immr,
            });
        }
        if imms + 1 == immr && immr > 0 {
            return Ok(A64Inst::LslImm {
                rd,
                rn,
                shamt: 64 - immr,
            });
        }
        return Err(A64DecodeError::UnknownOrInvalidWord {
            byte_offset: 0,
            word,
        });
    }
    if (word & BFM_64_MASK) == SBFM_64_BASE {
        let immr = ((word >> 16) & 0x3F) as u8;
        let imms = ((word >> 10) & 0x3F) as u8;
        if imms == 63 {
            return Ok(A64Inst::AsrImm {
                rd,
                rn,
                shamt: immr,
            });
        }
        return Err(A64DecodeError::UnknownOrInvalidWord {
            byte_offset: 0,
            word,
        });
    }

    // 10. Move wide immediate (MOVZ, MOVN, MOVK)
    let mut i = 0;
    while i < MOV_WIDE_SPECS.len() {
        if (word & MOV_WIDE_MASK) == MOV_WIDE_SPECS[i].1 {
            return Ok(match MOV_WIDE_SPECS[i].0 {
                MovWideKind::Movz => A64Inst::Movz { rd, imm16, hw },
                MovWideKind::Movn => A64Inst::Movn { rd, imm16, hw },
                MovWideKind::Movk => A64Inst::Movk { rd, imm16, hw },
            });
        }
        i += 1;
    }

    // 11. CSINC (64-bit)
    if (word & CSINC_64_MASK) == CSINC_64_BASE {
        let cond_bits = ((word >> 12) & 0xF) as u8;
        if let Some(cond) = A64Cond::from_enc(cond_bits) {
            return Ok(A64Inst::Csinc { rd, rn, rm, cond });
        }
        return Err(A64DecodeError::UnknownOrInvalidWord {
            byte_offset: 0,
            word,
        });
    }

    // 12. B.cond
    if (word & BCOND_MASK) == BCOND_BASE {
        let cond_bits = (word & 0xF) as u8;
        if let Some(cond) = A64Cond::from_enc(cond_bits) {
            let imm19 = sign_extend_i32((word >> 5) & 0x0007_FFFF, 19);
            return Ok(A64Inst::BCond {
                cond,
                byte_offset: imm19 << 2,
            });
        }
        return Err(A64DecodeError::UnknownOrInvalidWord {
            byte_offset: 0,
            word,
        });
    }

    // 13. CBZ / CBNZ (64-bit)
    let mut i = 0;
    while i < CB_SPECS.len() {
        if (word & CB_MASK) == CB_SPECS[i].1 {
            let imm19 = sign_extend_i32((word >> 5) & 0x0007_FFFF, 19);
            let byte_offset = imm19 << 2;
            return Ok(if CB_SPECS[i].0 {
                A64Inst::Cbnz {
                    rt: rd,
                    byte_offset,
                }
            } else {
                A64Inst::Cbz {
                    rt: rd,
                    byte_offset,
                }
            });
        }
        i += 1;
    }

    // 14. B / BL
    let mut i = 0;
    while i < UNCOND_BRANCH_IMM_SPECS.len() {
        if (word & UNCOND_BRANCH_IMM_MASK) == UNCOND_BRANCH_IMM_SPECS[i].1 {
            let imm26 = sign_extend_i32(word & 0x03FF_FFFF, 26);
            let byte_offset = imm26 << 2;
            return Ok(if UNCOND_BRANCH_IMM_SPECS[i].0 {
                A64Inst::Bl { byte_offset }
            } else {
                A64Inst::B { byte_offset }
            });
        }
        i += 1;
    }

    // 15. Unsigned-offset Loads / Stores (8/16/32/64-bit)
    let mut i = 0;
    while i < UNSIGNED_LS_SPECS.len() {
        if (word & UNSIGNED_LS_MASK) == UNSIGNED_LS_SPECS[i].1 {
            let byte_offset = imm12 << UNSIGNED_LS_SPECS[i].2;
            return Ok(match UNSIGNED_LS_SPECS[i].0 {
                UnsignedLsKind::LdrU8 => A64Inst::LdrU8 {
                    rt: rd,
                    rn,
                    byte_offset,
                },
                UnsignedLsKind::LdrU16 => A64Inst::LdrU16 {
                    rt: rd,
                    rn,
                    byte_offset,
                },
                UnsignedLsKind::LdrU32 => A64Inst::LdrU32 {
                    rt: rd,
                    rn,
                    byte_offset,
                },
                UnsignedLsKind::LdrU64 => A64Inst::LdrU64 {
                    rt: rd,
                    rn,
                    byte_offset,
                },
                UnsignedLsKind::StrU8 => A64Inst::StrU8 {
                    rt: rd,
                    rn,
                    byte_offset,
                },
                UnsignedLsKind::StrU16 => A64Inst::StrU16 {
                    rt: rd,
                    rn,
                    byte_offset,
                },
                UnsignedLsKind::StrU32 => A64Inst::StrU32 {
                    rt: rd,
                    rn,
                    byte_offset,
                },
                UnsignedLsKind::StrU64 => A64Inst::StrU64 {
                    rt: rd,
                    rn,
                    byte_offset,
                },
            });
        }
        i += 1;
    }

    // 16. Load / Store Pair (64-bit)
    let mut i = 0;
    while i < PAIR_LS_SPECS.len() {
        if (word & PAIR_LS_MASK) == PAIR_LS_SPECS[i].2 {
            let rt2 = A64Reg::from_u32_field(word >> 10);
            let simm7 = sign_extend_i32((word >> 15) & 0x7F, 7);
            let byte_offset = (simm7 << 3) as i16;
            let mode = PAIR_LS_SPECS[i].1;
            return Ok(if PAIR_LS_SPECS[i].0 {
                A64Inst::Ldp {
                    rt1: rd,
                    rt2,
                    rn,
                    byte_offset,
                    mode,
                }
            } else {
                A64Inst::Stp {
                    rt1: rd,
                    rt2,
                    rn,
                    byte_offset,
                    mode,
                }
            });
        }
        i += 1;
    }

    // 17. PC-relative addressing (ADR / ADRP)
    let mut i = 0;
    while i < PC_REL_SPECS.len() {
        if (word & PC_REL_MASK) == PC_REL_SPECS[i].1 {
            let immlo = (word >> 29) & 3;
            let immhi = (word >> 5) & 0x0007_FFFF;
            let simm21 = sign_extend_i32((immhi << 2) | immlo, 21);
            return Ok(if PC_REL_SPECS[i].0 {
                A64Inst::Adrp {
                    rd,
                    page_offset: simm21,
                }
            } else {
                A64Inst::Adr {
                    rd,
                    byte_offset: simm21,
                }
            });
        }
        i += 1;
    }

    Err(A64DecodeError::UnknownOrInvalidWord {
        byte_offset: 0,
        word,
    })
}

/// Decode a little-endian AArch64 machine-code byte stream into typed [`A64Inst`]s (fail-closed).
pub fn decode_stream(bytes: &[u8]) -> Result<Vec<A64Inst>, A64DecodeError> {
    if !bytes.len().is_multiple_of(4) {
        return Err(A64DecodeError::UnalignedStreamLength { len: bytes.len() });
    }
    let mut out = Vec::with_capacity(bytes.len() / 4);
    for (idx, chunk) in bytes.chunks_exact(4).enumerate() {
        let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        match decode_word(word) {
            Ok(inst) => out.push(inst),
            Err(A64DecodeError::UnknownOrInvalidWord { word, .. }) => {
                return Err(A64DecodeError::UnknownOrInvalidWord {
                    byte_offset: idx * 4,
                    word,
                });
            }
            Err(other) => return Err(other),
        }
    }
    Ok(out)
}

// ============================================================================
// Typed Symbolic AArch64 Assembler & Leaf StoreWorld Compiler
// ============================================================================

/// Symbolic AArch64 assembler backed strictly by [`A64Inst`] and [`encode`] (zero raw opcodes).
#[derive(Default)]
pub struct A64Assembler {
    code: Vec<u8>,
    labels: BTreeMap<String, usize>,
    b_fixups: Vec<(usize, bool, String)>,
    cb_fixups: Vec<(usize, bool, A64Reg, String)>,
    bcond_fixups: Vec<(usize, A64Cond, String)>,
    rodata: Vec<u8>,
    rodata_fixups: Vec<(usize, A64Reg, usize)>,
    first_error: Option<String>,
}

fn align_up(val: usize, align: usize) -> usize {
    (val + (align - 1)) & !(align - 1)
}

impl A64Assembler {
    /// Current byte position inside the executable code section.
    pub fn pos(&self) -> usize {
        self.code.len()
    }

    /// Emit one typed [`A64Inst`] via [`encode`]. Records any operand validation error fail-closed.
    pub fn emit(&mut self, inst: A64Inst) {
        match encode(&inst) {
            Ok(bytes) => self.code.extend_from_slice(&bytes),
            Err(err) => {
                if self.first_error.is_none() {
                    self.first_error =
                        Some(format!("aarch64 encode error at {}: {err}", self.pos()));
                }
            }
        }
    }

    /// Define a symbolic label at the current code offset.
    pub fn label(&mut self, name: &str) {
        self.labels.insert(name.to_string(), self.pos());
    }

    /// Append raw immutable data to `.rodata` and return its offset relative to `.rodata` start.
    pub fn add_rodata(&mut self, bytes: &[u8]) -> usize {
        let off = self.rodata.len();
        self.rodata.extend_from_slice(bytes);
        off
    }

    /// Append 8-byte aligned immutable data to `.rodata`.
    pub fn add_rodata_aligned8(&mut self, bytes: &[u8]) -> usize {
        let aligned = align_up(self.rodata.len(), 8);
        self.rodata.resize(aligned, 0);
        self.add_rodata(bytes)
    }

    /// Append a NUL-terminated UTF-8 string to `.rodata`.
    pub fn add_cstr(&mut self, s: &str) -> usize {
        let mut v = s.as_bytes().to_vec();
        v.push(0);
        self.add_rodata(&v)
    }

    /// Materialize an arbitrary 64-bit immediate into `rd` using minimal `MOVZ` / `MOVK` chunks.
    pub fn mov_imm(&mut self, rd: A64Reg, val: u64) {
        let mut first = true;
        for hw in 0..4u8 {
            let chunk = ((val >> (u32::from(hw) * 16)) & 0xFFFF) as u16;
            if chunk != 0 {
                if first {
                    self.emit(A64Inst::Movz {
                        rd,
                        imm16: chunk,
                        hw,
                    });
                    first = false;
                } else {
                    self.emit(A64Inst::Movk {
                        rd,
                        imm16: chunk,
                        hw,
                    });
                }
            }
        }
        if first {
            self.emit(A64Inst::Movz {
                rd,
                imm16: 0,
                hw: 0,
            });
        }
    }

    /// Emit a 4-instruction fixed-width `MOVZ`/`MOVK` placeholder patched to `rx_base + rodata_addr`.
    pub fn mov_rodata(&mut self, rd: A64Reg, ro_off: usize) {
        let p = self.pos();
        for _ in 0..4 {
            self.emit(A64Inst::Nop);
        }
        self.rodata_fixups.push((p, rd, ro_off));
    }

    /// Emit `CSET rd, cond` (`CSINC rd, xzr, xzr, invert(cond)`).
    pub fn cset(&mut self, rd: A64Reg, cond: A64Cond) {
        match A64Inst::cset(rd, cond) {
            Ok(inst) => self.emit(inst),
            Err(err) => {
                if self.first_error.is_none() {
                    self.first_error = Some(format!("aarch64 cset error at {}: {err}", self.pos()));
                }
            }
        }
    }

    /// Emit a symbolic unconditional branch `B label`.
    pub fn b(&mut self, label: &str) {
        let p = self.pos();
        self.emit(A64Inst::Nop);
        self.b_fixups.push((p, false, label.to_string()));
    }

    /// Emit a symbolic branch-with-link `BL label`.
    pub fn bl(&mut self, label: &str) {
        let p = self.pos();
        self.emit(A64Inst::Nop);
        self.b_fixups.push((p, true, label.to_string()));
    }

    /// Emit a symbolic `CBZ rt, label`.
    pub fn cbz(&mut self, rt: A64Reg, label: &str) {
        let p = self.pos();
        self.emit(A64Inst::Nop);
        self.cb_fixups.push((p, false, rt, label.to_string()));
    }

    /// Emit a symbolic `CBNZ rt, label`.
    pub fn cbnz(&mut self, rt: A64Reg, label: &str) {
        let p = self.pos();
        self.emit(A64Inst::Nop);
        self.cb_fixups.push((p, true, rt, label.to_string()));
    }

    /// Emit a symbolic conditional branch `B.<cond> label`.
    pub fn bcond(&mut self, cond: A64Cond, label: &str) {
        let p = self.pos();
        self.emit(A64Inst::Nop);
        self.bcond_fixups.push((p, cond, label.to_string()));
    }

    /// Long-range `if rt == 0 goto label` (`CBNZ rt, +8; B label`, works across +/- 128 MiB).
    pub fn cbz_far(&mut self, rt: A64Reg, label: &str) {
        self.emit(A64Inst::Cbnz { rt, byte_offset: 8 });
        self.b(label);
    }

    /// Resolve all symbolic branches and rodata addresses, returning `(full_rx_bytes, code_only_len)`.
    pub fn finalize_with_code_len(mut self, rx_base: u64) -> Result<(Vec<u8>, usize), String> {
        if let Some(err) = self.first_error {
            return Err(err);
        }
        let code_len = self.code.len();
        let rodata_start = align_up(code_len, 16);
        if !self.rodata.is_empty() {
            self.code.resize(rodata_start, 0);
        }

        for (pos, is_bl, label) in self.b_fixups {
            let target = *self
                .labels
                .get(&label)
                .ok_or_else(|| format!("aarch64 undefined b/bl label `{label}`"))?;
            let byte_offset = i32::try_from((target as isize) - (pos as isize))
                .map_err(|_| format!("aarch64 b/bl offset overflow for `{label}`"))?;
            let inst = if is_bl {
                A64Inst::Bl { byte_offset }
            } else {
                A64Inst::B { byte_offset }
            };
            let bytes = encode(&inst).map_err(|e| format!("aarch64 b/bl `{label}`: {e}"))?;
            self.code[pos..pos + 4].copy_from_slice(&bytes);
        }

        for (pos, is_cbnz, rt, label) in self.cb_fixups {
            let target = *self
                .labels
                .get(&label)
                .ok_or_else(|| format!("aarch64 undefined cbz label `{label}`"))?;
            let byte_offset = i32::try_from((target as isize) - (pos as isize))
                .map_err(|_| format!("aarch64 cbz/cbnz offset overflow for `{label}`"))?;
            let inst = if is_cbnz {
                A64Inst::Cbnz { rt, byte_offset }
            } else {
                A64Inst::Cbz { rt, byte_offset }
            };
            let bytes = encode(&inst).map_err(|e| format!("aarch64 cbz/cbnz `{label}`: {e}"))?;
            self.code[pos..pos + 4].copy_from_slice(&bytes);
        }

        for (pos, cond, label) in self.bcond_fixups {
            let target = *self
                .labels
                .get(&label)
                .ok_or_else(|| format!("aarch64 undefined b.cond label `{label}`"))?;
            let byte_offset = i32::try_from((target as isize) - (pos as isize))
                .map_err(|_| format!("aarch64 b.cond offset overflow for `{label}`"))?;
            let inst = A64Inst::BCond { cond, byte_offset };
            let bytes = encode(&inst).map_err(|e| format!("aarch64 b.cond `{label}`: {e}"))?;
            self.code[pos..pos + 4].copy_from_slice(&bytes);
        }

        for (pos, rd, ro_off) in self.rodata_fixups {
            let addr = rx_base + (rodata_start + ro_off) as u64;
            for hw in 0..4u8 {
                let chunk = ((addr >> (u32::from(hw) * 16)) & 0xFFFF) as u16;
                let inst = if hw == 0 {
                    A64Inst::Movz {
                        rd,
                        imm16: chunk,
                        hw,
                    }
                } else {
                    A64Inst::Movk {
                        rd,
                        imm16: chunk,
                        hw,
                    }
                };
                let bytes = encode(&inst).map_err(|e| format!("aarch64 rodata fixup: {e}"))?;
                let off = pos + (hw as usize) * 4;
                self.code[off..off + 4].copy_from_slice(&bytes);
            }
        }

        if !self.rodata.is_empty() {
            self.code.extend_from_slice(&self.rodata);
        }
        Ok((self.code, code_len))
    }

    /// Resolve all symbolic branches and rodata addresses (always aligning `.rodata` to 16 B).
    pub fn finalize(self, rx_base: u64) -> Result<Vec<u8>, String> {
        let has_rodata = !self.rodata.is_empty();
        let (mut bytes, code_len) = self.finalize_with_code_len(rx_base)?;
        if !has_rodata {
            let aligned = align_up(code_len, 16);
            bytes.resize(aligned, 0);
        }
        Ok(bytes)
    }
}

/// Maximum AAPCS64 integer argument registers (`x0..=x7`) supported by [`emit_store_world_fn_aarch64`].
pub const MAX_AARCH64_AAPCS64_ARG_REGS: usize = 8;

/// Returns `true` iff `stmt` never writes to SSA `slot` (matching `store_world_regalloc::sw_slot_not_written`).
fn sw_slot_not_written(slot: usize, stmt: &StoreWorldStmt) -> bool {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => true,
        StoreWorldStmt::SetConst { dst, imm: _ }
        | StoreWorldStmt::Copy { dst, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Call {
            dst,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => *dst != slot,
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => sw_slot_not_written(slot, then_body) && sw_slot_not_written(slot, else_body),
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot,
            body,
        } => *iter_slot != slot && sw_slot_not_written(slot, body),
        StoreWorldStmt::Pair(a, b) => sw_slot_not_written(slot, a) && sw_slot_not_written(slot, b),
    }
}

fn checked_slot_byte_offset(slot: usize, num_slots: usize, role: &str) -> Result<u16, String> {
    if slot >= num_slots {
        return Err(format!(
            "E_A64_TYPED_SLOT_OOB: aarch64 emitter {role} slot {slot} >= num_slots {num_slots}"
        ));
    }
    let off = slot.checked_mul(8).ok_or_else(|| {
        format!("E_A64_TYPED_SLOT_OOB: aarch64 emitter {role} slot {slot} byte offset overflow")
    })?;
    u16::try_from(off).map_err(|_| {
        format!("E_A64_TYPED_SLOT_OOB: aarch64 emitter {role} slot offset {off} exceeds u16")
    })
}

/// Maximum number of 8-byte SSA stack slots supported in a single `SubImm sp, sp, #imm12` frame
/// (`510 * 8 == 4080`, 16-byte aligned).
pub const MAX_AARCH64_TYPED_SLOTS: usize = 510;

fn emit_store_world_parts_aarch64(
    asm: &mut A64Assembler,
    fn_label: &str,
    fn_name: &str,
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    body: &StoreWorldStmt,
) -> Result<u32, String> {
    if arity > MAX_AARCH64_AAPCS64_ARG_REGS {
        return Err(format!(
            "E_A64_TYPED_ARITY_EXCEEDED: aarch64 emitter supports at most {MAX_AARCH64_AAPCS64_ARG_REGS} AAPCS64 register arguments, got {arity} in `{fn_name}`"
        ));
    }
    if arity > num_slots {
        return Err(format!(
            "E_A64_TYPED_SLOT_OOB: aarch64 emitter arity {arity} exceeds num_slots {num_slots} in `{fn_name}`"
        ));
    }
    if num_slots > MAX_AARCH64_TYPED_SLOTS {
        return Err(format!(
            "E_A64_TYPED_FRAME_TOO_LARGE: aarch64 slot count {num_slots} exceeds max {MAX_AARCH64_TYPED_SLOTS} in `{fn_name}`"
        ));
    }
    let ret_off = checked_slot_byte_offset(ret_slot, num_slots, "ret_slot")?;

    let slot_bytes = num_slots
        .checked_mul(8)
        .and_then(|b| b.checked_add(15))
        .map(|b| b & !15)
        .ok_or_else(|| {
            format!("E_A64_TYPED_FRAME_TOO_LARGE: slot frame overflow in `{fn_name}`")
        })?;
    if slot_bytes > 4080 {
        return Err(format!(
            "E_A64_TYPED_FRAME_TOO_LARGE: aarch64 slot frame too large: {slot_bytes}"
        ));
    }

    asm.label(fn_label);
    asm.emit(A64Inst::Stp {
        rt1: A64Reg::FP,
        rt2: A64Reg::LR,
        rn: A64Reg::SP,
        byte_offset: -16,
        mode: A64PairMode::PreIndex,
    });
    if slot_bytes > 0 {
        asm.emit(A64Inst::SubImm {
            rd: A64Reg::SP,
            rn: A64Reg::SP,
            imm12: slot_bytes as u16,
        });
    }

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
    for (idx, &reg) in arg_regs.iter().take(arity).enumerate() {
        asm.emit(A64Inst::StrU64 {
            rt: reg,
            rn: A64Reg::SP,
            byte_offset: (idx * 8) as u16,
        });
    }
    // Zero-initialize every non-argument SSA slot so unwritten slots deterministically
    // equal `0` (matching `eval_store_world_ssa` and preventing stack information leaks).
    for idx in arity..num_slots {
        asm.emit(A64Inst::StrU64 {
            rt: A64Reg::XZR,
            rn: A64Reg::SP,
            byte_offset: (idx * 8) as u16,
        });
    }

    let mut lbl_counter: usize = 0;
    emit_sw_stmt_aarch64(asm, fn_label, body, num_slots, &mut lbl_counter)?;

    asm.emit(A64Inst::LdrU64 {
        rt: A64Reg::X0,
        rn: A64Reg::SP,
        byte_offset: ret_off,
    });
    if slot_bytes > 0 {
        asm.emit(A64Inst::AddImm {
            rd: A64Reg::SP,
            rn: A64Reg::SP,
            imm12: slot_bytes as u16,
        });
    }
    asm.emit(A64Inst::Ldp {
        rt1: A64Reg::FP,
        rt2: A64Reg::LR,
        rn: A64Reg::SP,
        byte_offset: 16,
        mode: A64PairMode::PostIndex,
    });
    asm.emit(A64Inst::ret_lr());

    Ok((slot_bytes + 16) as u32)
}

/// Emit a complete native AArch64 function for any leaf [`StoreWorldSsaProgram`] onto `asm`.
pub fn emit_store_world_fn_aarch64(
    asm: &mut A64Assembler,
    fn_label: &str,
    prog: &StoreWorldSsaProgram,
) -> Result<u32, String> {
    if !prog.callees().is_empty() || !prog.sw_callees().is_empty() {
        return Err(format!(
            "aarch64 emitter expects leaf StoreWorld kernel, got callees in `{}`",
            prog.fn_name()
        ));
    }
    emit_store_world_parts_aarch64(
        asm,
        fn_label,
        prog.fn_name(),
        prog.arity(),
        prog.num_slots(),
        prog.ret_slot(),
        prog.body(),
    )
}

fn emit_sw_stmt_aarch64(
    asm: &mut A64Assembler,
    prefix: &str,
    stmt: &StoreWorldStmt,
    num_slots: usize,
    lbl_counter: &mut usize,
) -> Result<(), String> {
    match stmt {
        StoreWorldStmt::Nop => {}
        StoreWorldStmt::SetConst { dst, imm } => {
            let dst_off = checked_slot_byte_offset(*dst, num_slots, "set_const.dst")?;
            asm.mov_imm(A64Reg::X9, *imm);
            asm.emit(A64Inst::StrU64 {
                rt: A64Reg::X9,
                rn: A64Reg::SP,
                byte_offset: dst_off,
            });
        }
        StoreWorldStmt::Copy { dst, src } => {
            let src_off = checked_slot_byte_offset(*src, num_slots, "copy.src")?;
            let dst_off = checked_slot_byte_offset(*dst, num_slots, "copy.dst")?;
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X9,
                rn: A64Reg::SP,
                byte_offset: src_off,
            });
            asm.emit(A64Inst::StrU64 {
                rt: A64Reg::X9,
                rn: A64Reg::SP,
                byte_offset: dst_off,
            });
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let lhs_off = checked_slot_byte_offset(*lhs, num_slots, "binop.lhs")?;
            let rhs_off = checked_slot_byte_offset(*rhs, num_slots, "binop.rhs")?;
            let dst_off = checked_slot_byte_offset(*dst, num_slots, "binop.dst")?;
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X10,
                rn: A64Reg::SP,
                byte_offset: lhs_off,
            });
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X11,
                rn: A64Reg::SP,
                byte_offset: rhs_off,
            });
            match op {
                ScalarBinOp::Add => asm.emit(A64Inst::AddReg {
                    rd: A64Reg::X9,
                    rn: A64Reg::X10,
                    rm: A64Reg::X11,
                }),
                ScalarBinOp::Sub => asm.emit(A64Inst::SubReg {
                    rd: A64Reg::X9,
                    rn: A64Reg::X10,
                    rm: A64Reg::X11,
                }),
                ScalarBinOp::Mul => asm.emit(A64Inst::Mul {
                    rd: A64Reg::X9,
                    rn: A64Reg::X10,
                    rm: A64Reg::X11,
                }),
                ScalarBinOp::Band => asm.emit(A64Inst::AndReg {
                    rd: A64Reg::X9,
                    rn: A64Reg::X10,
                    rm: A64Reg::X11,
                }),
                ScalarBinOp::Bor => asm.emit(A64Inst::OrrReg {
                    rd: A64Reg::X9,
                    rn: A64Reg::X10,
                    rm: A64Reg::X11,
                }),
                ScalarBinOp::Bxor => asm.emit(A64Inst::EorReg {
                    rd: A64Reg::X9,
                    rn: A64Reg::X10,
                    rm: A64Reg::X11,
                }),
                ScalarBinOp::Shl => asm.emit(A64Inst::LslReg {
                    rd: A64Reg::X9,
                    rn: A64Reg::X10,
                    rm: A64Reg::X11,
                }),
                ScalarBinOp::Shr => asm.emit(A64Inst::LsrReg {
                    rd: A64Reg::X9,
                    rn: A64Reg::X10,
                    rm: A64Reg::X11,
                }),
                ScalarBinOp::Eq => {
                    asm.emit(A64Inst::cmp_reg(A64Reg::X10, A64Reg::X11));
                    asm.cset(A64Reg::X9, A64Cond::Eq);
                }
                ScalarBinOp::Ne => {
                    asm.emit(A64Inst::cmp_reg(A64Reg::X10, A64Reg::X11));
                    asm.cset(A64Reg::X9, A64Cond::Ne);
                }
                ScalarBinOp::Ult => {
                    asm.emit(A64Inst::cmp_reg(A64Reg::X10, A64Reg::X11));
                    asm.cset(A64Reg::X9, A64Cond::Lo);
                }
                ScalarBinOp::Ule => {
                    asm.emit(A64Inst::cmp_reg(A64Reg::X10, A64Reg::X11));
                    asm.cset(A64Reg::X9, A64Cond::Ls);
                }
                ScalarBinOp::Slt => {
                    asm.emit(A64Inst::cmp_reg(A64Reg::X10, A64Reg::X11));
                    asm.cset(A64Reg::X9, A64Cond::Lt);
                }
                ScalarBinOp::Sle => {
                    asm.emit(A64Inst::cmp_reg(A64Reg::X10, A64Reg::X11));
                    asm.cset(A64Reg::X9, A64Cond::Le);
                }
            }
            asm.emit(A64Inst::StrU64 {
                rt: A64Reg::X9,
                rn: A64Reg::SP,
                byte_offset: dst_off,
            });
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let base_off = checked_slot_byte_offset(*base, num_slots, "load.base")?;
            let idx_off = checked_slot_byte_offset(*idx, num_slots, "load.idx")?;
            let dst_off = checked_slot_byte_offset(*dst, num_slots, "load.dst")?;
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X10,
                rn: A64Reg::SP,
                byte_offset: base_off,
            });
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X11,
                rn: A64Reg::SP,
                byte_offset: idx_off,
            });
            asm.emit(A64Inst::AddReg {
                rd: A64Reg::X10,
                rn: A64Reg::X10,
                rm: A64Reg::X11,
            });
            match width {
                LoadWidth::U8 => asm.emit(A64Inst::LdrU8 {
                    rt: A64Reg::X9,
                    rn: A64Reg::X10,
                    byte_offset: 0,
                }),
                LoadWidth::U16 => asm.emit(A64Inst::LdrU16 {
                    rt: A64Reg::X9,
                    rn: A64Reg::X10,
                    byte_offset: 0,
                }),
                LoadWidth::U32 => asm.emit(A64Inst::LdrU32 {
                    rt: A64Reg::X9,
                    rn: A64Reg::X10,
                    byte_offset: 0,
                }),
                LoadWidth::U64 => asm.emit(A64Inst::LdrU64 {
                    rt: A64Reg::X9,
                    rn: A64Reg::X10,
                    byte_offset: 0,
                }),
            }
            asm.emit(A64Inst::StrU64 {
                rt: A64Reg::X9,
                rn: A64Reg::SP,
                byte_offset: dst_off,
            });
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let base_off = checked_slot_byte_offset(*base, num_slots, "store.base")?;
            let idx_off = checked_slot_byte_offset(*idx, num_slots, "store.idx")?;
            let val_off = checked_slot_byte_offset(*val, num_slots, "store.val")?;
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X10,
                rn: A64Reg::SP,
                byte_offset: base_off,
            });
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X11,
                rn: A64Reg::SP,
                byte_offset: idx_off,
            });
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X9,
                rn: A64Reg::SP,
                byte_offset: val_off,
            });
            asm.emit(A64Inst::AddReg {
                rd: A64Reg::X10,
                rn: A64Reg::X10,
                rm: A64Reg::X11,
            });
            match width {
                StoreWidth::U8 => asm.emit(A64Inst::StrU8 {
                    rt: A64Reg::X9,
                    rn: A64Reg::X10,
                    byte_offset: 0,
                }),
                StoreWidth::U16 => asm.emit(A64Inst::StrU16 {
                    rt: A64Reg::X9,
                    rn: A64Reg::X10,
                    byte_offset: 0,
                }),
                StoreWidth::U32 => asm.emit(A64Inst::StrU32 {
                    rt: A64Reg::X9,
                    rn: A64Reg::X10,
                    byte_offset: 0,
                }),
                StoreWidth::U64 => asm.emit(A64Inst::StrU64 {
                    rt: A64Reg::X9,
                    rn: A64Reg::X10,
                    byte_offset: 0,
                }),
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let cond_off = checked_slot_byte_offset(*cond, num_slots, "if_nz.cond")?;
            let id = *lbl_counter;
            *lbl_counter += 1;
            let else_lbl = format!("{prefix}_if_else_{id}");
            let end_lbl = format!("{prefix}_if_end_{id}");
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X9,
                rn: A64Reg::SP,
                byte_offset: cond_off,
            });
            asm.cbz_far(A64Reg::X9, &else_lbl);
            emit_sw_stmt_aarch64(asm, prefix, then_body, num_slots, lbl_counter)?;
            asm.b(&end_lbl);
            asm.label(&else_lbl);
            emit_sw_stmt_aarch64(asm, prefix, else_body, num_slots, lbl_counter)?;
            asm.label(&end_lbl);
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let count_off = checked_slot_byte_offset(*count_slot, num_slots, "for_loop.count")?;
            let iter_off = checked_slot_byte_offset(*iter_slot, num_slots, "for_loop.iter")?;
            if iter_slot == count_slot
                || !sw_slot_not_written(*count_slot, body)
                || !sw_slot_not_written(*iter_slot, body)
            {
                return Err(format!(
                    "E_A64_TYPED_FOR_LOOP_INVARIANT: forLoop requires distinct unwritten count ({count_slot}) and iter ({iter_slot})"
                ));
            }
            let id = *lbl_counter;
            *lbl_counter += 1;
            let head_lbl = format!("{prefix}_for_head_{id}");
            let done_lbl = format!("{prefix}_for_done_{id}");
            asm.emit(A64Inst::Movz {
                rd: A64Reg::X9,
                imm16: 0,
                hw: 0,
            });
            asm.emit(A64Inst::StrU64 {
                rt: A64Reg::X9,
                rn: A64Reg::SP,
                byte_offset: iter_off,
            });
            asm.label(&head_lbl);
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X10,
                rn: A64Reg::SP,
                byte_offset: iter_off,
            });
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X11,
                rn: A64Reg::SP,
                byte_offset: count_off,
            });
            asm.emit(A64Inst::cmp_reg(A64Reg::X10, A64Reg::X11));
            asm.cset(A64Reg::X9, A64Cond::Lo);
            asm.cbz_far(A64Reg::X9, &done_lbl);
            emit_sw_stmt_aarch64(asm, prefix, body, num_slots, lbl_counter)?;
            asm.emit(A64Inst::LdrU64 {
                rt: A64Reg::X10,
                rn: A64Reg::SP,
                byte_offset: iter_off,
            });
            asm.emit(A64Inst::AddImm {
                rd: A64Reg::X10,
                rn: A64Reg::X10,
                imm12: 1,
            });
            asm.emit(A64Inst::StrU64 {
                rt: A64Reg::X10,
                rn: A64Reg::SP,
                byte_offset: iter_off,
            });
            asm.b(&head_lbl);
            asm.label(&done_lbl);
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            return Err(format!(
                "E_MULTI_ISA_UNSUPPORTED_BREAK_IF: aarch64 backend does not support break_if (cond_slot={cond_slot})"
            ));
        }
        StoreWorldStmt::Pair(a, b) => {
            emit_sw_stmt_aarch64(asm, prefix, a, num_slots, lbl_counter)?;
            emit_sw_stmt_aarch64(asm, prefix, b, num_slots, lbl_counter)?;
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => {
            return Err(
                "aarch64 emitter: unsupported LoadBE/StoreBE/Call in leaf kernel".to_string(),
            );
        }
    }
    Ok(())
}

/// Compiled native AArch64 artifact emitted directly from a canonical StoreWorld `.nssa` source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct A64StoreWorldArtifact {
    pub fn_name: String,
    pub text_bytes: Vec<u8>,
    pub stack_bound_bytes: u32,
}

/// Compile a leaf StoreWorld `.nssa` kernel directly to native AArch64 bytes via [`A64Inst`].
pub fn compile_store_world_ssa_to_aarch64(ssa_src: &str) -> Result<A64StoreWorldArtifact, String> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(ssa_src, &reg)
        .map_err(|e| format!("parse StoreWorld .nssa failed: {e}"))?;
    let mut asm = A64Assembler::default();
    let stack_bound_bytes = emit_store_world_fn_aarch64(&mut asm, prog.fn_name(), &prog)?;
    let (text_bytes, code_len) = asm.finalize_with_code_len(0)?;
    debug_assert_eq!(text_bytes.len(), code_len);
    Ok(A64StoreWorldArtifact {
        fn_name: prog.fn_name().to_string(),
        text_bytes,
        stack_bound_bytes,
    })
}

#[cfg(test)]
mod l1_c2_aarch64_typed_tests {
    use super::*;
    use noble_ssa::nssa_store_world_ir::eval_store_world_ssa_args;

    #[derive(Clone, Copy, Default)]
    struct TestFlags {
        n: bool,
        z: bool,
        c: bool,
        v: bool,
    }

    fn sub_flags(a: u64, b: u64) -> TestFlags {
        let res = a.wrapping_sub(b);
        let a_msb = (a >> 63) != 0;
        let b_msb = (b >> 63) != 0;
        let r_msb = (res >> 63) != 0;
        TestFlags {
            n: r_msb,
            z: res == 0,
            c: a >= b,
            v: (a_msb != b_msb) && (r_msb != a_msb),
        }
    }

    fn cond_holds(f: TestFlags, c: A64Cond) -> bool {
        match c {
            A64Cond::Eq => f.z,
            A64Cond::Ne => !f.z,
            A64Cond::Hs => f.c,
            A64Cond::Lo => !f.c,
            A64Cond::Mi => f.n,
            A64Cond::Pl => !f.n,
            A64Cond::Vs => f.v,
            A64Cond::Vc => !f.v,
            A64Cond::Hi => f.c && !f.z,
            A64Cond::Ls => !f.c || f.z,
            A64Cond::Ge => f.n == f.v,
            A64Cond::Lt => f.n != f.v,
            A64Cond::Gt => !f.z && (f.n == f.v),
            A64Cond::Le => f.z || (f.n != f.v),
            A64Cond::Al => true,
        }
    }

    /// Minimal self-contained AArch64 architectural interpreter over decoded [`A64Inst`]s
    /// with poisoned initial stack memory to validate `aarch64_typed` prologue zero-init,
    /// full 8-arg `x0..=x7` preservation, and FP/LR/SP balance.
    fn eval_decoded_a64_with_poisoned_stack(
        bytes: &[u8],
        args: &[u64],
        poison_byte: u8,
        fuel: usize,
    ) -> u64 {
        const INIT_SP: u64 = 0x0008_0000;
        const INIT_FP: u64 = 0xCAFE_BABE_1111_2222;
        const RET_ADDR: u64 = 0xDEAD_BEEF_0000_0000;

        let insts = decode_stream(bytes).expect("decode_stream must succeed");
        let mut regs = [0u64; 31];
        for (i, &v) in args.iter().take(8).enumerate() {
            regs[i] = v;
        }
        regs[29] = INIT_FP;
        regs[30] = RET_ADDR;
        let mut sp = INIT_SP;
        let mut pc = 0u64;
        let mut flags = TestFlags::default();
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
        // Poison 4 KiB below SP so any uninitialized stack slot read returns poison!
        for off in 1..=4096u64 {
            mem.insert(INIT_SP - off, poison_byte);
        }

        let read_z = |regs: &[u64; 31], r: A64Reg| -> u64 {
            let e = r.enc() as usize;
            if e < 31 {
                regs[e]
            } else {
                0
            }
        };
        let read_sp = |regs: &[u64; 31], sp: u64, r: A64Reg| -> u64 {
            let e = r.enc() as usize;
            if e < 31 {
                regs[e]
            } else {
                sp
            }
        };
        let write_z = |regs: &mut [u64; 31], r: A64Reg, v: u64| {
            let e = r.enc() as usize;
            if e < 31 {
                regs[e] = v;
            }
        };
        let write_sp = |regs: &mut [u64; 31], sp: &mut u64, r: A64Reg, v: u64| {
            let e = r.enc() as usize;
            if e < 31 {
                regs[e] = v;
            } else {
                *sp = v;
            }
        };
        let read_mem = |mem: &BTreeMap<u64, u8>, addr: u64, n: usize| -> u64 {
            let mut acc = 0u64;
            for i in 0..n {
                let b = *mem.get(&addr.wrapping_add(i as u64)).unwrap_or(&0);
                acc |= u64::from(b) << (i * 8);
            }
            acc
        };
        let write_mem = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64, n: usize| {
            for i in 0..n {
                mem.insert(addr.wrapping_add(i as u64), ((val >> (i * 8)) & 0xff) as u8);
            }
        };

        for _ in 0..fuel {
            assert_eq!(pc & 3, 0, "unaligned pc");
            let idx = (pc / 4) as usize;
            let inst = insts[idx];
            let mut next_pc = pc + 4;
            match inst {
                A64Inst::Stp {
                    rt1,
                    rt2,
                    rn,
                    byte_offset,
                    mode,
                } => {
                    let base = read_sp(&regs, sp, rn);
                    let eff = match mode {
                        A64PairMode::SignedOffset | A64PairMode::PreIndex => {
                            base.wrapping_add_signed(i64::from(byte_offset))
                        }
                        A64PairMode::PostIndex => base,
                    };
                    write_mem(&mut mem, eff, read_z(&regs, rt1), 8);
                    write_mem(&mut mem, eff.wrapping_add(8), read_z(&regs, rt2), 8);
                    match mode {
                        A64PairMode::SignedOffset => {}
                        A64PairMode::PreIndex => write_sp(&mut regs, &mut sp, rn, eff),
                        A64PairMode::PostIndex => write_sp(
                            &mut regs,
                            &mut sp,
                            rn,
                            base.wrapping_add_signed(i64::from(byte_offset)),
                        ),
                    }
                }
                A64Inst::Ldp {
                    rt1,
                    rt2,
                    rn,
                    byte_offset,
                    mode,
                } => {
                    let base = read_sp(&regs, sp, rn);
                    let eff = match mode {
                        A64PairMode::SignedOffset | A64PairMode::PreIndex => {
                            base.wrapping_add_signed(i64::from(byte_offset))
                        }
                        A64PairMode::PostIndex => base,
                    };
                    let v1 = read_mem(&mem, eff, 8);
                    let v2 = read_mem(&mem, eff.wrapping_add(8), 8);
                    write_z(&mut regs, rt1, v1);
                    write_z(&mut regs, rt2, v2);
                    match mode {
                        A64PairMode::SignedOffset => {}
                        A64PairMode::PreIndex => write_sp(&mut regs, &mut sp, rn, eff),
                        A64PairMode::PostIndex => write_sp(
                            &mut regs,
                            &mut sp,
                            rn,
                            base.wrapping_add_signed(i64::from(byte_offset)),
                        ),
                    }
                }
                A64Inst::AddImm { rd, rn, imm12 } => {
                    let v = read_sp(&regs, sp, rn).wrapping_add(u64::from(imm12));
                    write_sp(&mut regs, &mut sp, rd, v);
                }
                A64Inst::SubImm { rd, rn, imm12 } => {
                    let v = read_sp(&regs, sp, rn).wrapping_sub(u64::from(imm12));
                    write_sp(&mut regs, &mut sp, rd, v);
                }
                A64Inst::AddReg { rd, rn, rm } => {
                    let v = read_z(&regs, rn).wrapping_add(read_z(&regs, rm));
                    write_z(&mut regs, rd, v);
                }
                A64Inst::SubReg { rd, rn, rm } => {
                    let v = read_z(&regs, rn).wrapping_sub(read_z(&regs, rm));
                    write_z(&mut regs, rd, v);
                }
                A64Inst::SubsReg { rd, rn, rm } => {
                    let a = read_z(&regs, rn);
                    let b = read_z(&regs, rm);
                    write_z(&mut regs, rd, a.wrapping_sub(b));
                    flags = sub_flags(a, b);
                }
                A64Inst::Mul { rd, rn, rm } => {
                    let v = read_z(&regs, rn).wrapping_mul(read_z(&regs, rm));
                    write_z(&mut regs, rd, v);
                }
                A64Inst::AndReg { rd, rn, rm } => {
                    let v = read_z(&regs, rn) & read_z(&regs, rm);
                    write_z(&mut regs, rd, v);
                }
                A64Inst::OrrReg { rd, rn, rm } => {
                    let v = read_z(&regs, rn) | read_z(&regs, rm);
                    write_z(&mut regs, rd, v);
                }
                A64Inst::EorReg { rd, rn, rm } => {
                    let v = read_z(&regs, rn) ^ read_z(&regs, rm);
                    write_z(&mut regs, rd, v);
                }
                A64Inst::LslReg { rd, rn, rm } => {
                    let v = read_z(&regs, rn) << ((read_z(&regs, rm) & 63) as u32);
                    write_z(&mut regs, rd, v);
                }
                A64Inst::LsrReg { rd, rn, rm } => {
                    let v = read_z(&regs, rn) >> ((read_z(&regs, rm) & 63) as u32);
                    write_z(&mut regs, rd, v);
                }
                A64Inst::Movz { rd, imm16, hw } => {
                    write_z(&mut regs, rd, u64::from(imm16) << (u32::from(hw) * 16));
                }
                A64Inst::Movn { rd, imm16, hw } => {
                    write_z(&mut regs, rd, !(u64::from(imm16) << (u32::from(hw) * 16)));
                }
                A64Inst::Movk { rd, imm16, hw } => {
                    let sh = u32::from(hw) * 16;
                    let cur = read_z(&regs, rd);
                    write_z(
                        &mut regs,
                        rd,
                        (cur & !(0xFFFFu64 << sh)) | (u64::from(imm16) << sh),
                    );
                }
                A64Inst::Csinc { rd, rn, rm, cond } => {
                    let v = if cond_holds(flags, cond) {
                        read_z(&regs, rn)
                    } else {
                        read_z(&regs, rm).wrapping_add(1)
                    };
                    write_z(&mut regs, rd, v);
                }
                A64Inst::StrU64 {
                    rt,
                    rn,
                    byte_offset,
                } => {
                    let addr = read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                    write_mem(&mut mem, addr, read_z(&regs, rt), 8);
                }
                A64Inst::LdrU64 {
                    rt,
                    rn,
                    byte_offset,
                } => {
                    let addr = read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                    write_z(&mut regs, rt, read_mem(&mem, addr, 8));
                }
                A64Inst::B { byte_offset } => {
                    next_pc = pc.wrapping_add_signed(i64::from(byte_offset));
                }
                A64Inst::Cbz { rt, byte_offset } => {
                    if read_z(&regs, rt) == 0 {
                        next_pc = pc.wrapping_add_signed(i64::from(byte_offset));
                    }
                }
                A64Inst::Cbnz { rt, byte_offset } => {
                    if read_z(&regs, rt) != 0 {
                        next_pc = pc.wrapping_add_signed(i64::from(byte_offset));
                    }
                }
                A64Inst::Ret { rn } => {
                    assert_eq!(read_z(&regs, rn), RET_ADDR, "LR must match return address");
                    assert_eq!(sp, INIT_SP, "SP must be restored on RET");
                    assert_eq!(regs[29], INIT_FP, "FP must be preserved on RET");
                    return regs[0];
                }
                other => panic!("unexpected instruction in leaf test eval: {other:?}"),
            }
            pc = next_pc;
        }
        panic!("test eval exhausted fuel");
    }

    #[test]
    fn l1_c2_seven_and_eight_arg_kernels_preserve_x6_x7_with_exact_parity() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // 0. 6-arg `.nssa` parsed & compiled end-to-end vs `eval_store_world_ssa_args`.
        let src6 = r#"
fn mix6(%a0: i64, %a1: i64, %a2: i64, %a3: i64, %a4: i64, %a5: i64) -> i64 {
  %c11 = const 11
  %p0 = i64.add %a0, %a1
  %p1 = i64.xor %a2, %a3
  %p2 = i64.mul %a4, %c11
  %q0 = i64.add %p0, %p1
  %q1 = i64.xor %p2, %a5
  %out = i64.add %q0, %q1
  ret %out
}
"#;
        let prog6 = parse_store_world_ssa(src6, &reg).expect("parse 6-arg kernel");
        let art6 = compile_store_world_ssa_to_aarch64(src6).expect("compile 6-arg kernel");
        for args in [
            [0u64, 0, 0, 0, 0, 0xCAFE_BABE_0000_0001],
            [1, 2, 3, 4, 5, 6],
            [u64::MAX, 0x8000_0000_0000_0000, 1, 2, 3, 0xDEAD_BEEF],
        ] {
            let mut mem = BTreeMap::new();
            let expected =
                eval_store_world_ssa_args(&prog6, &args, &mut mem).expect("eval 6-arg IR");
            let got = eval_decoded_a64_with_poisoned_stack(&art6.text_bytes, &args, 0xA5, 4096);
            assert_eq!(got, expected, "6-arg parity mismatch for args={args:?}");
        }

        // Helper to chain `StoreWorldStmt`s cleanly.
        let seq = |stmts: Vec<StoreWorldStmt>| -> StoreWorldStmt {
            stmts
                .into_iter()
                .reduce(|acc, s| StoreWorldStmt::Pair(Box::new(acc), Box::new(s)))
                .unwrap_or(StoreWorldStmt::Nop)
        };

        // 1. 7-arg kernel exercising `x6` (slot 6) with non-commutative weighted mixing:
        //    slots 0..=6 = args a0..=a6; slot 7 = const 7; slots 8..=13 = temps; ret = slot 13.
        let body7 = seq(vec![
            StoreWorldStmt::SetConst { dst: 7, imm: 7 },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 8,
                lhs: 0,
                rhs: 1,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Bxor,
                dst: 9,
                lhs: 2,
                rhs: 3,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 10,
                lhs: 4,
                rhs: 5,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Mul,
                dst: 11,
                lhs: 6,
                rhs: 7,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 12,
                lhs: 8,
                rhs: 9,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Bxor,
                dst: 10,
                lhs: 10,
                rhs: 11,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 13,
                lhs: 12,
                rhs: 10,
            },
        ]);
        let mut asm7 = A64Assembler::default();
        emit_store_world_parts_aarch64(&mut asm7, "mix7", "mix7", 7, 14, 13, &body7)
            .expect("emit 7-arg kernel");
        let (bytes7, _) = asm7.finalize_with_code_len(0).expect("finalize 7-arg");
        let decoded7 = decode_stream(&bytes7).expect("decode 7-arg");
        assert!(
            decoded7.contains(&A64Inst::StrU64 {
                rt: A64Reg::X6,
                rn: A64Reg::SP,
                byte_offset: 48,
            }),
            "7-arg prologue MUST save x6 to [sp, #48]"
        );
        let cases7: [[u64; 7]; 4] = [
            [0, 0, 0, 0, 0, 0, 0x1234_5678_9ABC_DEF0],
            [1, 2, 3, 4, 5, 6, 7],
            [u64::MAX, 0x8000_0000_0000_0000, 1, 2, 3, 4, 0xDEAD_BEEF],
            [10, 20, 30, 40, 50, 60, 0],
        ];
        for args in cases7 {
            let expected = (args[0].wrapping_add(args[1]))
                .wrapping_add(args[2] ^ args[3])
                .wrapping_add((args[4].wrapping_add(args[5])) ^ args[6].wrapping_mul(7));
            let got = eval_decoded_a64_with_poisoned_stack(&bytes7, &args, 0xA5, 4096);
            assert_eq!(got, expected, "7-arg x6 parity mismatch for args={args:?}");
        }

        // 2. 8-arg kernel exercising BOTH `x6` (slot 6) AND `x7` (slot 7):
        //    slots 0..=7 = args a0..=a7; slot 8 = 13; slot 9 = 29; slots 10..=17 = temps; ret = 17.
        let body8 = seq(vec![
            StoreWorldStmt::SetConst { dst: 8, imm: 13 },
            StoreWorldStmt::SetConst { dst: 9, imm: 29 },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 10,
                lhs: 0,
                rhs: 1,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Bxor,
                dst: 11,
                lhs: 2,
                rhs: 3,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 12,
                lhs: 4,
                rhs: 5,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Mul,
                dst: 13,
                lhs: 6,
                rhs: 8,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Mul,
                dst: 14,
                lhs: 7,
                rhs: 9,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 15,
                lhs: 10,
                rhs: 11,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Bxor,
                dst: 16,
                lhs: 12,
                rhs: 13,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 15,
                lhs: 15,
                rhs: 16,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Bxor,
                dst: 17,
                lhs: 15,
                rhs: 14,
            },
        ]);
        let mut asm8 = A64Assembler::default();
        emit_store_world_parts_aarch64(&mut asm8, "mix8", "mix8", 8, 18, 17, &body8)
            .expect("emit 8-arg kernel");
        let (bytes8, _) = asm8.finalize_with_code_len(0).expect("finalize 8-arg");
        let decoded8 = decode_stream(&bytes8).expect("decode 8-arg");
        assert!(
            decoded8.contains(&A64Inst::StrU64 {
                rt: A64Reg::X6,
                rn: A64Reg::SP,
                byte_offset: 48,
            }) && decoded8.contains(&A64Inst::StrU64 {
                rt: A64Reg::X7,
                rn: A64Reg::SP,
                byte_offset: 56,
            }),
            "8-arg prologue MUST save BOTH x6 ([sp, #48]) and x7 ([sp, #56])"
        );
        let cases8: [[u64; 8]; 4] = [
            [0, 0, 0, 0, 0, 0, 0, 0xFEDC_BA98_7654_3210],
            [
                0,
                0,
                0,
                0,
                0,
                0,
                0x1111_2222_3333_4444,
                0x5555_6666_7777_8888,
            ],
            [1, 2, 3, 4, 5, 6, 7, 8],
            [
                u64::MAX,
                1,
                0x8000_0000_0000_0000,
                0x7FFF_FFFF_FFFF_FFFF,
                42,
                99,
                0xAAAA_5555,
                0xFFFF_FFFF_FFFF_FFFE,
            ],
        ];
        for args in cases8 {
            let expected = (args[0].wrapping_add(args[1]))
                .wrapping_add(args[2] ^ args[3])
                .wrapping_add((args[4].wrapping_add(args[5])) ^ args[6].wrapping_mul(13))
                ^ args[7].wrapping_mul(29);
            let got = eval_decoded_a64_with_poisoned_stack(&bytes8, &args, 0xCC, 4096);
            assert_eq!(
                got, expected,
                "8-arg x6/x7 parity mismatch for args={args:?}"
            );
        }
    }

    #[test]
    fn l1_c2_nine_arg_kernel_fails_closed() {
        let mut asm = A64Assembler::default();
        let err = emit_store_world_parts_aarch64(
            &mut asm,
            "nine_arg",
            "nine_arg",
            9,
            10,
            0,
            &StoreWorldStmt::Nop,
        )
        .expect_err("9-arg kernel MUST fail closed");
        assert!(
            err.contains("E_A64_TYPED_ARITY_EXCEEDED"),
            "expected E_A64_TYPED_ARITY_EXCEEDED, got: {err}"
        );
    }

    #[test]
    fn l1_c2_unwritten_non_arg_slot_is_deterministically_zero_under_poisoned_stack() {
        // Construct a leaf function with 1 arg (slot 0), 3 total slots (slots 1, 2 unwritten),
        // returning slot 2 directly without ever writing slot 2 in the body.
        let mut asm = A64Assembler::default();
        emit_store_world_parts_aarch64(
            &mut asm,
            "read_unwritten_slot",
            "read_unwritten_slot",
            1,
            3,
            2,
            &StoreWorldStmt::Nop,
        )
        .expect("emit function returning unwritten non-arg slot");
        let (bytes, _) = asm.finalize_with_code_len(0).expect("finalize");
        // Poison stack with 0xEE; prologue `str xzr, [sp, #slot_off]` MUST zero slot 2!
        let got = eval_decoded_a64_with_poisoned_stack(&bytes, &[0x1234_5678], 0xEE, 1024);
        assert_eq!(
            got, 0,
            "unwritten non-arg slot MUST deterministically return 0 even with poisoned stack"
        );
    }

    #[test]
    fn l1_c2_oob_ret_slot_and_for_loop_invariants_fail_closed() {
        // 1. OOB ret_slot (`ret_slot == num_slots`) MUST fail closed.
        {
            let mut asm = A64Assembler::default();
            let err = emit_store_world_parts_aarch64(
                &mut asm,
                "oob_ret",
                "oob_ret",
                1,
                2,
                2,
                &StoreWorldStmt::Nop,
            )
            .expect_err("OOB ret_slot MUST fail closed");
            assert!(
                err.contains("E_A64_TYPED_SLOT_OOB"),
                "expected E_A64_TYPED_SLOT_OOB, got: {err}"
            );
        }

        // 2. `iter_slot == count_slot` MUST fail closed.
        {
            let mut asm = A64Assembler::default();
            let body = StoreWorldStmt::ForLoop {
                count_slot: 0,
                iter_slot: 0,
                body: Box::new(StoreWorldStmt::Nop),
            };
            let err = emit_store_world_parts_aarch64(
                &mut asm,
                "same_iter_count",
                "same_iter_count",
                1,
                2,
                0,
                &body,
            )
            .expect_err("iter_slot == count_slot MUST fail closed");
            assert!(
                err.contains("E_A64_TYPED_FOR_LOOP_INVARIANT"),
                "expected E_A64_TYPED_FOR_LOOP_INVARIANT, got: {err}"
            );
        }

        // 3. Mutated loop bound (`count_slot` written inside loop body) MUST fail closed.
        {
            let mut asm = A64Assembler::default();
            let body = StoreWorldStmt::ForLoop {
                count_slot: 0,
                iter_slot: 1,
                body: Box::new(StoreWorldStmt::SetConst { dst: 0, imm: 999 }),
            };
            let err = emit_store_world_parts_aarch64(
                &mut asm,
                "mutated_count",
                "mutated_count",
                1,
                3,
                0,
                &body,
            )
            .expect_err("mutated count_slot MUST fail closed");
            assert!(
                err.contains("E_A64_TYPED_FOR_LOOP_INVARIANT"),
                "expected E_A64_TYPED_FOR_LOOP_INVARIANT, got: {err}"
            );
        }

        // 4. Mutated loop iterator (`iter_slot` written inside loop body) MUST fail closed.
        {
            let mut asm = A64Assembler::default();
            let body = StoreWorldStmt::ForLoop {
                count_slot: 0,
                iter_slot: 1,
                body: Box::new(StoreWorldStmt::SetConst { dst: 1, imm: 0 }),
            };
            let err = emit_store_world_parts_aarch64(
                &mut asm,
                "mutated_iter",
                "mutated_iter",
                1,
                3,
                0,
                &body,
            )
            .expect_err("mutated iter_slot MUST fail closed");
            assert!(
                err.contains("E_A64_TYPED_FOR_LOOP_INVARIANT"),
                "expected E_A64_TYPED_FOR_LOOP_INVARIANT, got: {err}"
            );
        }

        // 5. Extreme `num_slots` (> 510 and `usize::MAX`) MUST fail closed without wrapping `align_up`!
        for bad_slots in [MAX_AARCH64_TYPED_SLOTS + 1, usize::MAX] {
            let mut asm = A64Assembler::default();
            let err = emit_store_world_parts_aarch64(
                &mut asm,
                "huge_slots",
                "huge_slots",
                1,
                bad_slots,
                0,
                &StoreWorldStmt::Nop,
            )
            .expect_err("excessive num_slots MUST fail closed");
            assert!(
                err.contains("E_A64_TYPED_FRAME_TOO_LARGE"),
                "expected E_A64_TYPED_FRAME_TOO_LARGE for num_slots={bad_slots}, got: {err}"
            );
        }
    }
}
