#![forbid(unsafe_code)]
//! Adapted LAP (Lisp Assembly Program) Bidirectional Single-Specification AArch64 (`ARMv8-A`)
//! Encoder, Decoder & Symbolic Assembler for Noble Emitters.
//!
//! **Strict Structural Invariants:**
//! - [`A64Inst`] has **NO `Raw(u32)` / `Raw(Vec<u8>)` constructor** and **ZERO `#[allow(...)]`**
//!   lint suppressions. Emitting unvalidated raw AArch64 machine words is unrepresentable at
//!   compile time.
//! - Single shared table-driven bidirectional specifications (`COND_SPECS`, `BARRIER_OPT_SPECS`,
//!   `THREE_REG_SPECS`, `ADD_SUB_IMM_SPECS`, `LOGICAL_IMM_SPECS`, `MOV_WIDE_SPECS`,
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

const REG_NAMES_ZR: [&str; 32] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27",
    "x28", "x29", "x30", "xzr",
];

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
        let idx = enc as usize;
        if idx < Self::ALL.len() {
            Ok(Self::ALL[idx])
        } else {
            Err(A64EncodeError::InvalidRegisterEncoding { enc })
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
        REG_NAMES_ZR[self as usize]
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
        COND_SPECS[self as usize].1
    }

    /// Decode a 4-bit hardware condition encoding (`0x0..=0xe`), rejecting `0xf` and `>= 16`.
    pub const fn from_enc(enc: u8) -> Option<Self> {
        let idx = enc as usize;
        if idx < COND_SPECS.len() && COND_SPECS[idx].1 == enc {
            Some(COND_SPECS[idx].0)
        } else {
            None
        }
    }

    /// Lowercase ARM64 condition mnemonic matching `Aarch64PureSem.A64Cond`.
    pub const fn name(self) -> &'static str {
        COND_SPECS[self as usize].2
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
        BARRIER_OPT_SPECS[self as usize].1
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
        BARRIER_OPT_SPECS[self as usize].2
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

fn fmt_range_or_align(err: &A64EncodeError, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match *err {
        A64EncodeError::ShiftOutOfRange {
            op,
            shamt,
            min,
            max,
        } => write!(
            f,
            "E_A64_SHIFT_OOB: {op} shift amount {shamt} outside {min}..={max}"
        ),
        A64EncodeError::UnalignedBranchOffset { op, byte_offset } => write!(
            f,
            "E_A64_BRANCH_UNALIGNED: {op} byte offset {byte_offset} is not 4-byte aligned"
        ),
        A64EncodeError::BranchOffsetOutOfRange {
            op,
            byte_offset,
            min,
            max,
        } => write!(
            f,
            "E_A64_BRANCH_OOB: {op} byte offset {byte_offset} outside {min}..={max}"
        ),
        A64EncodeError::UnalignedMemOffset {
            op,
            byte_offset,
            align,
        } => write!(
            f,
            "E_A64_MEM_UNALIGNED: {op} byte offset {byte_offset} is not {align}-byte aligned"
        ),
        A64EncodeError::MemOffsetOutOfRange {
            op,
            byte_offset,
            min,
            max,
        } => write!(
            f,
            "E_A64_MEM_OOB: {op} byte offset {byte_offset} outside {min}..={max}"
        ),
        A64EncodeError::PcRelOffsetOutOfRange {
            op,
            offset,
            min,
            max,
        } => write!(
            f,
            "E_A64_PCREL_OOB: {op} signed 21-bit offset {offset} outside {min}..={max}"
        ),
        A64EncodeError::InvalidRegisterEncoding { enc: _ }
        | A64EncodeError::NonInvertibleCondition { cond: _ }
        | A64EncodeError::Imm12OutOfRange { op: _, imm12: _ }
        | A64EncodeError::InvalidLogicalBitmask { op: _, imm: _ }
        | A64EncodeError::HwOutOfRange { op: _, hw: _ } => Ok(()),
    }
}

impl fmt::Display for A64EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidRegisterEncoding { enc } => {
                write!(f, "E_A64_INVALID_REG: register encoding {enc} >= 32")
            }
            Self::NonInvertibleCondition { cond } => {
                let name = cond.name();
                write!(
                    f,
                    "E_A64_NON_INVERTIBLE_COND: condition `{name}` cannot be inverted"
                )
            }
            Self::Imm12OutOfRange { op, imm12 } => write!(
                f,
                "E_A64_IMM12_OOB: {op} immediate {imm12} exceeds 12-bit unsigned max 4095"
            ),
            Self::InvalidLogicalBitmask { op, imm } => write!(
                f,
                "E_A64_INVALID_BITMASK: {op} immediate 0x{imm:016x} is not an N=1 64-bit cyclic run bitmask"
            ),
            Self::HwOutOfRange { op, hw } => {
                write!(f, "E_A64_HW_OOB: {op} halfword shift lane {hw} > 3")
            }
            Self::ShiftOutOfRange {
                op: _,
                shamt: _,
                min: _,
                max: _,
            }
            | Self::UnalignedBranchOffset {
                op: _,
                byte_offset: _,
            }
            | Self::BranchOffsetOutOfRange {
                op: _,
                byte_offset: _,
                min: _,
                max: _,
            }
            | Self::UnalignedMemOffset {
                op: _,
                byte_offset: _,
                align: _,
            }
            | Self::MemOffsetOutOfRange {
                op: _,
                byte_offset: _,
                min: _,
                max: _,
            }
            | Self::PcRelOffsetOutOfRange {
                op: _,
                offset: _,
                min: _,
                max: _,
            } => fmt_range_or_align(self, f),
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
            Self::UnalignedStreamLength { len } => write!(
                f,
                "E_A64_DECODE_UNALIGNED_STREAM: byte stream length {len} is not a multiple of 4"
            ),
            Self::UnknownOrInvalidWord { byte_offset, word } => write!(
                f,
                "E_A64_DECODE_INVALID_WORD: unrecognized or invalid AArch64 word 0x{word:08x} at byte offset {byte_offset}"
            ),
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

#[derive(Clone, Copy)]
enum ZzrRegOp {
    Cmp,
    Cmn,
    Tst,
}

impl A64Inst {
    /// Total number of constructors in [`A64Inst`] (25 `Aarch64PureSem` + 33 extended ARMv8-A).
    pub const CONSTRUCTOR_COUNT: usize = 58;

    /// Number of constructors directly mirrored from `Aarch64PureSem.A64Instr`.
    pub const LEAN_MIRRORED_CONSTRUCTOR_COUNT: usize = 25;

    const fn zzr_reg_op(op: ZzrRegOp, rn: A64Reg, rm: A64Reg) -> Self {
        let rd = A64Reg::XZR;
        match op {
            ZzrRegOp::Cmp => Self::SubsReg { rd, rn, rm },
            ZzrRegOp::Cmn => Self::AddsReg { rd, rn, rm },
            ZzrRegOp::Tst => Self::AndsReg { rd, rn, rm },
        }
    }

    const fn zzr_imm12_op(is_add: bool, rn: A64Reg, imm12: u16) -> Self {
        let rd = A64Reg::XZR;
        if is_add {
            Self::AddsImm { rd, rn, imm12 }
        } else {
            Self::SubsImm { rd, rn, imm12 }
        }
    }

    /// Canonical alias `CMP Xn, Xm` = `SUBS XZR, Xn, Xm`.
    pub const fn cmp_reg(rn: A64Reg, rm: A64Reg) -> Self {
        Self::zzr_reg_op(ZzrRegOp::Cmp, rn, rm)
    }

    /// Canonical alias `CMP Xn, #imm12` = `SUBS XZR, Xn, #imm12`.
    pub const fn cmp_imm(rn: A64Reg, imm12: u16) -> Self {
        Self::zzr_imm12_op(false, rn, imm12)
    }

    /// Canonical alias `CMN Xn, Xm` = `ADDS XZR, Xn, Xm`.
    pub const fn cmn_reg(rn: A64Reg, rm: A64Reg) -> Self {
        Self::zzr_reg_op(ZzrRegOp::Cmn, rn, rm)
    }

    /// Canonical alias `CMN Xn, #imm12` = `ADDS XZR, Xn, #imm12`.
    pub const fn cmn_imm(rn: A64Reg, imm12: u16) -> Self {
        Self::zzr_imm12_op(true, rn, imm12)
    }

    /// Canonical alias `TST Xn, Xm` = `ANDS XZR, Xn, Xm`.
    pub const fn tst_reg(rn: A64Reg, rm: A64Reg) -> Self {
        Self::zzr_reg_op(ZzrRegOp::Tst, rn, rm)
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
struct Spec<T: Copy> {
    base: u32,
    data: T,
}

impl<T: Copy> Spec<T> {
    const fn new(base: u32, data: T) -> Self {
        Self { base, data }
    }
}

const fn find_spec<T: Copy>(word: u32, mask: u32, specs: &[Spec<T>]) -> Option<T> {
    let masked = word & mask;
    let mut i = 0;
    while i < specs.len() {
        if specs[i].base == masked {
            return Some(specs[i].data);
        }
        i += 1;
    }
    None
}

#[derive(Clone, Copy)]
enum ThreeRegKind {
    Add,
    Adds,
    Sub,
    Subs,
    And,
    Orr,
    Eor,
    Ands,
    Lsl,
    Lsr,
    Asr,
    Udiv,
    Sdiv,
    Mul,
}

/// 64-bit 3-register ops sharing mask `0xFFE0_FC00` (shifted-reg ALU + 2-source + `MUL`).
const THREE_REG_SPECS: [Spec<ThreeRegKind>; 14] = [
    Spec::new(0x8B00_0000, ThreeRegKind::Add),
    Spec::new(0xAB00_0000, ThreeRegKind::Adds),
    Spec::new(0xCB00_0000, ThreeRegKind::Sub),
    Spec::new(0xEB00_0000, ThreeRegKind::Subs),
    Spec::new(0x8A00_0000, ThreeRegKind::And),
    Spec::new(0xAA00_0000, ThreeRegKind::Orr),
    Spec::new(0xCA00_0000, ThreeRegKind::Eor),
    Spec::new(0xEA00_0000, ThreeRegKind::Ands),
    Spec::new(0x9AC0_2000, ThreeRegKind::Lsl),
    Spec::new(0x9AC0_2400, ThreeRegKind::Lsr),
    Spec::new(0x9AC0_2800, ThreeRegKind::Asr),
    Spec::new(0x9AC0_0800, ThreeRegKind::Udiv),
    Spec::new(0x9AC0_0C00, ThreeRegKind::Sdiv),
    Spec::new(0x9B00_7C00, ThreeRegKind::Mul),
];
const THREE_REG_MASK: u32 = 0xFFE0_FC00;

#[derive(Clone, Copy)]
enum AddSubImmKind {
    Add,
    Adds,
    Sub,
    Subs,
}

/// 64-bit add/sub immediate (`sh=0`).
const ADD_SUB_IMM_SPECS: [Spec<(AddSubImmKind, &str)>; 4] = [
    Spec::new(0x9100_0000, (AddSubImmKind::Add, "add_imm")),
    Spec::new(0xB100_0000, (AddSubImmKind::Adds, "adds_imm")),
    Spec::new(0xD100_0000, (AddSubImmKind::Sub, "sub_imm")),
    Spec::new(0xF100_0000, (AddSubImmKind::Subs, "subs_imm")),
];
const ADD_SUB_IMM_MASK: u32 = 0xFFC0_0000;

#[derive(Clone, Copy)]
enum LogicalImmKind {
    And,
    Orr,
    Eor,
    Ands,
}

/// 64-bit logical immediate (`N=1`).
const LOGICAL_IMM_SPECS: [Spec<(LogicalImmKind, &str)>; 4] = [
    Spec::new(0x9240_0000, (LogicalImmKind::And, "and_imm")),
    Spec::new(0xB240_0000, (LogicalImmKind::Orr, "orr_imm")),
    Spec::new(0xD240_0000, (LogicalImmKind::Eor, "eor_imm")),
    Spec::new(0xF240_0000, (LogicalImmKind::Ands, "ands_imm")),
];
const LOGICAL_IMM_MASK: u32 = 0xFFC0_0000;

#[derive(Clone, Copy)]
enum ShiftImmKind {
    Lsl,
    Lsr,
    Asr,
}

#[derive(Clone, Copy)]
enum MovWideKind {
    Movz,
    Movn,
    Movk,
}

/// 64-bit move-wide immediate (`hw` in `0..=3`).
const MOV_WIDE_SPECS: [Spec<(MovWideKind, &str)>; 3] = [
    Spec::new(0xD280_0000, (MovWideKind::Movz, "movz")),
    Spec::new(0x9280_0000, (MovWideKind::Movn, "movn")),
    Spec::new(0xF280_0000, (MovWideKind::Movk, "movk")),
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

/// Unsigned-offset loads/stores: `(kind, scale_shift, op_name)`.
const UNSIGNED_LS_SPECS: [Spec<(UnsignedLsKind, u8, &str)>; 8] = [
    Spec::new(0x3940_0000, (UnsignedLsKind::LdrU8, 0, "ldr_u8")),
    Spec::new(0x7940_0000, (UnsignedLsKind::LdrU16, 1, "ldr_u16")),
    Spec::new(0xB940_0000, (UnsignedLsKind::LdrU32, 2, "ldr_u32")),
    Spec::new(0xF940_0000, (UnsignedLsKind::LdrU64, 3, "ldr_u64")),
    Spec::new(0x3900_0000, (UnsignedLsKind::StrU8, 0, "str_u8")),
    Spec::new(0x7900_0000, (UnsignedLsKind::StrU16, 1, "str_u16")),
    Spec::new(0xB900_0000, (UnsignedLsKind::StrU32, 2, "str_u32")),
    Spec::new(0xF900_0000, (UnsignedLsKind::StrU64, 3, "str_u64")),
];
const UNSIGNED_LS_MASK: u32 = 0xFFC0_0000;

/// 64-bit `LDP`/`STP` indexed by `(mode as usize) * 2 + (is_load as usize)`.
const PAIR_LS_SPECS: [Spec<(bool, A64PairMode, &str)>; 6] = [
    Spec::new(0xA900_0000, (false, A64PairMode::SignedOffset, "stp")),
    Spec::new(0xA940_0000, (true, A64PairMode::SignedOffset, "ldp")),
    Spec::new(0xA980_0000, (false, A64PairMode::PreIndex, "stp_pre")),
    Spec::new(0xA9C0_0000, (true, A64PairMode::PreIndex, "ldp_pre")),
    Spec::new(0xA880_0000, (false, A64PairMode::PostIndex, "stp_post")),
    Spec::new(0xA8C0_0000, (true, A64PairMode::PostIndex, "ldp_post")),
];
const PAIR_LS_MASK: u32 = 0xFFC0_0000;

/// 26-bit PC-relative unconditional branch (`B` / `BL`).
const UNCOND_BRANCH_IMM_SPECS: [Spec<(bool, &str)>; 2] = [
    Spec::new(0x1400_0000, (false, "b")),
    Spec::new(0x9400_0000, (true, "bl")),
];
const UNCOND_BRANCH_IMM_MASK: u32 = 0xFC00_0000;

/// 64-bit `CBZ` / `CBNZ`.
const CB_SPECS: [Spec<(bool, &str)>; 2] = [
    Spec::new(0xB400_0000, (false, "cbz")),
    Spec::new(0xB500_0000, (true, "cbnz")),
];
const CB_MASK: u32 = 0xFF00_0000;

#[derive(Clone, Copy)]
enum BranchRegKind {
    Br,
    Blr,
    Ret,
}

/// Unconditional branch-to-register (`BR`, `BLR`, `RET`).
const UNCOND_BRANCH_REG_SPECS: [Spec<BranchRegKind>; 3] = [
    Spec::new(0xD61F_0000, BranchRegKind::Br),
    Spec::new(0xD63F_0000, BranchRegKind::Blr),
    Spec::new(0xD65F_0000, BranchRegKind::Ret),
];
const UNCOND_BRANCH_REG_MASK: u32 = 0xFFFF_FC1F;

/// PC-relative addressing (`ADR` / `ADRP`).
const PC_REL_SPECS: [Spec<(bool, &str)>; 2] = [
    Spec::new(0x1000_0000, (false, "adr")),
    Spec::new(0x9000_0000, (true, "adrp")),
];
const PC_REL_MASK: u32 = 0x9F00_0000;

#[derive(Clone, Copy)]
enum ExcKind {
    Svc,
    Hvc,
    Brk,
}

/// Exception generation (`SVC`, `HVC`, `BRK`).
const EXC_SPECS: [Spec<ExcKind>; 3] = [
    Spec::new(0xD400_0001, ExcKind::Svc),
    Spec::new(0xD400_0002, ExcKind::Hvc),
    Spec::new(0xD420_0000, ExcKind::Brk),
];
const EXC_MASK: u32 = 0xFFE0_001F;

#[derive(Clone, Copy)]
enum HintKind {
    Nop,
    Wfe,
    Wfi,
}

/// Exact-word architectural hints (`NOP`, `WFE`, `WFI`).
const HINT_SPECS: [Spec<HintKind>; 3] = [
    Spec::new(0xD503_201F, HintKind::Nop),
    Spec::new(0xD503_205F, HintKind::Wfe),
    Spec::new(0xD503_207F, HintKind::Wfi),
];

#[derive(Clone, Copy)]
enum BarrierKind {
    Dsb,
    Dmb,
    Isb,
}

/// Memory/instruction barriers (`CRm` in bits `[11:8]`).
const BARRIER_SPECS: [Spec<BarrierKind>; 3] = [
    Spec::new(0xD503_309F, BarrierKind::Dsb),
    Spec::new(0xD503_30BF, BarrierKind::Dmb),
    Spec::new(0xD503_30DF, BarrierKind::Isb),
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

const fn encode_signed_imm(val: i32, bits: u32) -> Option<u32> {
    let min = -(1i32 << (bits - 1));
    let max = (1i32 << (bits - 1)) - 1;
    if val < min || val > max {
        None
    } else {
        Some((val as u32) & ((1u32 << bits) - 1))
    }
}

const fn pack_rn_rd(base: u32, rn: A64Reg, rd: A64Reg) -> u32 {
    base | (rn.enc_u32() << 5) | rd.enc_u32()
}

const fn enc_3r(
    kind: ThreeRegKind,
    rd: A64Reg,
    rn: A64Reg,
    rm: A64Reg,
) -> Result<u32, A64EncodeError> {
    Ok(pack_rn_rd(
        THREE_REG_SPECS[kind as usize].base | (rm.enc_u32() << 16),
        rn,
        rd,
    ))
}

const fn enc_add_imm(
    kind: AddSubImmKind,
    rd: A64Reg,
    rn: A64Reg,
    imm12: u16,
) -> Result<u32, A64EncodeError> {
    let spec = ADD_SUB_IMM_SPECS[kind as usize];
    if imm12 > 0x0FFF {
        return Err(A64EncodeError::Imm12OutOfRange {
            op: spec.data.1,
            imm12,
        });
    }
    Ok(pack_rn_rd(spec.base | ((imm12 as u32) << 10), rn, rd))
}

const fn enc_log_imm(
    kind: LogicalImmKind,
    rd: A64Reg,
    rn: A64Reg,
    imm: u64,
) -> Result<u32, A64EncodeError> {
    let spec = LOGICAL_IMM_SPECS[kind as usize];
    let Some((immr, imms)) = encode_bitmask64(imm) else {
        return Err(A64EncodeError::InvalidLogicalBitmask {
            op: spec.data.1,
            imm,
        });
    };
    Ok(pack_rn_rd(
        spec.base | ((immr as u32) << 16) | ((imms as u32) << 10),
        rn,
        rd,
    ))
}

const fn enc_sh(
    kind: ShiftImmKind,
    rd: A64Reg,
    rn: A64Reg,
    shamt: u8,
) -> Result<u32, A64EncodeError> {
    let (base, op, min) = match kind {
        ShiftImmKind::Lsl => (UBFM_64_BASE, "lsl_imm", 1u8),
        ShiftImmKind::Lsr => (UBFM_64_BASE, "lsr_imm", 0u8),
        ShiftImmKind::Asr => (SBFM_64_BASE, "asr_imm", 0u8),
    };
    if shamt < min || shamt >= 64 {
        return Err(A64EncodeError::ShiftOutOfRange {
            op,
            shamt,
            min,
            max: 63,
        });
    }
    let (immr, imms) = match kind {
        ShiftImmKind::Lsl => (64 - shamt, 63 - shamt),
        ShiftImmKind::Lsr | ShiftImmKind::Asr => (shamt, 63),
    };
    Ok(pack_rn_rd(
        base | ((immr as u32) << 16) | ((imms as u32) << 10),
        rn,
        rd,
    ))
}

const fn enc_mov(kind: MovWideKind, rd: A64Reg, imm16: u16, hw: u8) -> Result<u32, A64EncodeError> {
    let spec = MOV_WIDE_SPECS[kind as usize];
    if hw > 3 {
        return Err(A64EncodeError::HwOutOfRange {
            op: spec.data.1,
            hw,
        });
    }
    Ok(spec.base | ((hw as u32) << 21) | ((imm16 as u32) << 5) | rd.enc_u32())
}

const fn enc_br_imm(
    op: &'static str,
    base: u32,
    byte_offset: i32,
    imm_bits: u32,
    imm_shift: u32,
    low_bits: u32,
) -> Result<u32, A64EncodeError> {
    if (byte_offset & 3) != 0 {
        return Err(A64EncodeError::UnalignedBranchOffset { op, byte_offset });
    }
    match encode_signed_imm(byte_offset >> 2, imm_bits) {
        Some(imm) => Ok(base | (imm << imm_shift) | low_bits),
        None => Err(A64EncodeError::BranchOffsetOutOfRange {
            op,
            byte_offset,
            min: -(1i32 << (imm_bits + 1)),
            max: (1i32 << (imm_bits + 1)) - 4,
        }),
    }
}

const fn enc_ls(
    kind: UnsignedLsKind,
    rt: A64Reg,
    rn: A64Reg,
    byte_offset: u16,
) -> Result<u32, A64EncodeError> {
    let spec = UNSIGNED_LS_SPECS[kind as usize];
    let (_, shift, op) = spec.data;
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
    Ok(pack_rn_rd(spec.base | ((scaled as u32) << 10), rn, rt))
}

const fn enc_pair(
    is_load: bool,
    mode: A64PairMode,
    rt1: A64Reg,
    rt2: A64Reg,
    rn: A64Reg,
    byte_offset: i16,
) -> Result<u32, A64EncodeError> {
    let spec = PAIR_LS_SPECS[(mode as usize) * 2 + (is_load as usize)];
    let op = spec.data.2;
    if (byte_offset & 7) != 0 {
        return Err(A64EncodeError::UnalignedMemOffset {
            op,
            byte_offset: byte_offset as i32,
            align: 8,
        });
    }
    let Some(simm7) = encode_signed_imm((byte_offset >> 3) as i32, 7) else {
        return Err(A64EncodeError::MemOffsetOutOfRange {
            op,
            byte_offset: byte_offset as i32,
            min: -512,
            max: 504,
        });
    };
    Ok(pack_rn_rd(
        spec.base | (simm7 << 15) | (rt2.enc_u32() << 10),
        rn,
        rt1,
    ))
}

const fn enc_pcrel(is_adrp: bool, rd: A64Reg, offset: i32) -> Result<u32, A64EncodeError> {
    let spec = PC_REL_SPECS[is_adrp as usize];
    let Some(u) = encode_signed_imm(offset, 21) else {
        return Err(A64EncodeError::PcRelOffsetOutOfRange {
            op: spec.data.1,
            offset,
            min: -(1i32 << 20),
            max: (1i32 << 20) - 1,
        });
    };
    let immlo = u & 3;
    let immhi = (u >> 2) & 0x0007_FFFF;
    Ok(spec.base | (immlo << 29) | (immhi << 5) | rd.enc_u32())
}

const fn enc_csinc(
    rd: A64Reg,
    rn: A64Reg,
    rm: A64Reg,
    cond: A64Cond,
) -> Result<u32, A64EncodeError> {
    let hi = CSINC_64_BASE | (rm.enc_u32() << 16) | ((cond.enc() as u32) << 12);
    Ok(pack_rn_rd(hi, rn, rd))
}

const fn enc_cb(is_cbnz: bool, rt: A64Reg, byte_offset: i32) -> Result<u32, A64EncodeError> {
    let spec = CB_SPECS[is_cbnz as usize];
    enc_br_imm(spec.data.1, spec.base, byte_offset, 19, 5, rt.enc_u32())
}

const fn enc_br_reg(kind: BranchRegKind, rn: A64Reg) -> Result<u32, A64EncodeError> {
    Ok(UNCOND_BRANCH_REG_SPECS[kind as usize].base | (rn.enc_u32() << 5))
}

const fn enc_exc(kind: ExcKind, imm16: u16) -> Result<u32, A64EncodeError> {
    Ok(EXC_SPECS[kind as usize].base | ((imm16 as u32) << 5))
}

const fn enc_barrier(kind: BarrierKind, opt: A64BarrierOpt) -> Result<u32, A64EncodeError> {
    Ok(BARRIER_SPECS[kind as usize].base | ((opt.enc() as u32) << 8))
}

// ============================================================================
// Public Bidirectional Encoder & Decoder API
// ============================================================================

/// Encode one typed [`A64Inst`] into its exact 32-bit ARMv8-A machine word (fail-closed).
pub const fn encode_word(inst: &A64Inst) -> Result<u32, A64EncodeError> {
    use A64Inst as I;
    use AddSubImmKind as A;
    use BarrierKind as B;
    use BranchRegKind as Br;
    use ExcKind as E;
    use HintKind as H;
    use LogicalImmKind as L;
    use MovWideKind as M;
    use ShiftImmKind as S;
    use ThreeRegKind as T;
    use UnsignedLsKind as U;
    match *inst {
        I::AddReg { rd, rn, rm } => enc_3r(T::Add, rd, rn, rm),
        I::AddsReg { rd, rn, rm } => enc_3r(T::Adds, rd, rn, rm),
        I::SubReg { rd, rn, rm } => enc_3r(T::Sub, rd, rn, rm),
        I::SubsReg { rd, rn, rm } => enc_3r(T::Subs, rd, rn, rm),
        I::AndReg { rd, rn, rm } => enc_3r(T::And, rd, rn, rm),
        I::OrrReg { rd, rn, rm } => enc_3r(T::Orr, rd, rn, rm),
        I::EorReg { rd, rn, rm } => enc_3r(T::Eor, rd, rn, rm),
        I::AndsReg { rd, rn, rm } => enc_3r(T::Ands, rd, rn, rm),
        I::AddImm { rd, rn, imm12 } => enc_add_imm(A::Add, rd, rn, imm12),
        I::AddsImm { rd, rn, imm12 } => enc_add_imm(A::Adds, rd, rn, imm12),
        I::SubImm { rd, rn, imm12 } => enc_add_imm(A::Sub, rd, rn, imm12),
        I::SubsImm { rd, rn, imm12 } => enc_add_imm(A::Subs, rd, rn, imm12),
        I::AndImm { rd, rn, imm } => enc_log_imm(L::And, rd, rn, imm),
        I::OrrImm { rd, rn, imm } => enc_log_imm(L::Orr, rd, rn, imm),
        I::EorImm { rd, rn, imm } => enc_log_imm(L::Eor, rd, rn, imm),
        I::AndsImm { rd, rn, imm } => enc_log_imm(L::Ands, rd, rn, imm),
        I::LslReg { rd, rn, rm } => enc_3r(T::Lsl, rd, rn, rm),
        I::LsrReg { rd, rn, rm } => enc_3r(T::Lsr, rd, rn, rm),
        I::AsrReg { rd, rn, rm } => enc_3r(T::Asr, rd, rn, rm),
        I::Udiv { rd, rn, rm } => enc_3r(T::Udiv, rd, rn, rm),
        I::Sdiv { rd, rn, rm } => enc_3r(T::Sdiv, rd, rn, rm),
        I::Mul { rd, rn, rm } => enc_3r(T::Mul, rd, rn, rm),
        I::LslImm { rd, rn, shamt } => enc_sh(S::Lsl, rd, rn, shamt),
        I::LsrImm { rd, rn, shamt } => enc_sh(S::Lsr, rd, rn, shamt),
        I::AsrImm { rd, rn, shamt } => enc_sh(S::Asr, rd, rn, shamt),
        I::Movz { rd, imm16, hw } => enc_mov(M::Movz, rd, imm16, hw),
        I::Movn { rd, imm16, hw } => enc_mov(M::Movn, rd, imm16, hw),
        I::Movk { rd, imm16, hw } => enc_mov(M::Movk, rd, imm16, hw),
        I::Csinc { rd, rn, rm, cond } => enc_csinc(rd, rn, rm, cond),
        I::B { byte_offset: o } => enc_br_imm("b", UNCOND_BRANCH_IMM_SPECS[0].base, o, 26, 0, 0),
        I::Bl { byte_offset: o } => enc_br_imm("bl", UNCOND_BRANCH_IMM_SPECS[1].base, o, 26, 0, 0),
        I::BCond {
            cond,
            byte_offset: o,
        } => enc_br_imm("b.cond", BCOND_BASE, o, 19, 5, cond.enc() as u32),
        I::Cbz { rt, byte_offset: o } => enc_cb(false, rt, o),
        I::Cbnz { rt, byte_offset: o } => enc_cb(true, rt, o),
        I::Br { rn } => enc_br_reg(Br::Br, rn),
        I::Blr { rn } => enc_br_reg(Br::Blr, rn),
        I::Ret { rn } => enc_br_reg(Br::Ret, rn),
        I::LdrU8 {
            rt,
            rn,
            byte_offset: o,
        } => enc_ls(U::LdrU8, rt, rn, o),
        I::LdrU16 {
            rt,
            rn,
            byte_offset: o,
        } => enc_ls(U::LdrU16, rt, rn, o),
        I::LdrU32 {
            rt,
            rn,
            byte_offset: o,
        } => enc_ls(U::LdrU32, rt, rn, o),
        I::LdrU64 {
            rt,
            rn,
            byte_offset: o,
        } => enc_ls(U::LdrU64, rt, rn, o),
        I::StrU8 {
            rt,
            rn,
            byte_offset: o,
        } => enc_ls(U::StrU8, rt, rn, o),
        I::StrU16 {
            rt,
            rn,
            byte_offset: o,
        } => enc_ls(U::StrU16, rt, rn, o),
        I::StrU32 {
            rt,
            rn,
            byte_offset: o,
        } => enc_ls(U::StrU32, rt, rn, o),
        I::StrU64 {
            rt,
            rn,
            byte_offset: o,
        } => enc_ls(U::StrU64, rt, rn, o),
        I::Ldp {
            rt1,
            rt2,
            rn,
            byte_offset: o,
            mode,
        } => enc_pair(true, mode, rt1, rt2, rn, o),
        I::Stp {
            rt1,
            rt2,
            rn,
            byte_offset: o,
            mode,
        } => enc_pair(false, mode, rt1, rt2, rn, o),
        I::Adr { rd, byte_offset } => enc_pcrel(false, rd, byte_offset),
        I::Adrp { rd, page_offset } => enc_pcrel(true, rd, page_offset),
        I::Svc { imm16 } => enc_exc(E::Svc, imm16),
        I::Hvc { imm16 } => enc_exc(E::Hvc, imm16),
        I::Brk { imm16 } => enc_exc(E::Brk, imm16),
        I::Nop => Ok(HINT_SPECS[H::Nop as usize].base),
        I::Wfe => Ok(HINT_SPECS[H::Wfe as usize].base),
        I::Wfi => Ok(HINT_SPECS[H::Wfi as usize].base),
        I::Dmb(opt) => enc_barrier(B::Dmb, opt),
        I::Dsb(opt) => enc_barrier(B::Dsb, opt),
        I::Isb(opt) => enc_barrier(B::Isb, opt),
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

#[derive(Clone, Copy)]
enum DecodeStep {
    Matched(A64Inst),
    Invalid,
    Next,
}

const fn decode_sys_or_branch_reg(word: u32, rn: A64Reg, imm16: u16) -> DecodeStep {
    if let Some(kind) = find_spec(word, u32::MAX, &HINT_SPECS) {
        return DecodeStep::Matched(match kind {
            HintKind::Nop => A64Inst::Nop,
            HintKind::Wfe => A64Inst::Wfe,
            HintKind::Wfi => A64Inst::Wfi,
        });
    }
    if let Some(kind) = find_spec(word, BARRIER_MASK, &BARRIER_SPECS) {
        let crm = ((word >> 8) & 0xF) as u8;
        let Some(opt) = A64BarrierOpt::from_enc(crm) else {
            return DecodeStep::Invalid;
        };
        return DecodeStep::Matched(match kind {
            BarrierKind::Dsb => A64Inst::Dsb(opt),
            BarrierKind::Dmb => A64Inst::Dmb(opt),
            BarrierKind::Isb => A64Inst::Isb(opt),
        });
    }
    if let Some(kind) = find_spec(word, EXC_MASK, &EXC_SPECS) {
        return DecodeStep::Matched(match kind {
            ExcKind::Svc => A64Inst::Svc { imm16 },
            ExcKind::Hvc => A64Inst::Hvc { imm16 },
            ExcKind::Brk => A64Inst::Brk { imm16 },
        });
    }
    if let Some(kind) = find_spec(word, UNCOND_BRANCH_REG_MASK, &UNCOND_BRANCH_REG_SPECS) {
        return DecodeStep::Matched(match kind {
            BranchRegKind::Br => A64Inst::Br { rn },
            BranchRegKind::Blr => A64Inst::Blr { rn },
            BranchRegKind::Ret => A64Inst::Ret { rn },
        });
    }
    DecodeStep::Next
}

const fn decode_three_reg(kind: ThreeRegKind, rd: A64Reg, rn: A64Reg, rm: A64Reg) -> A64Inst {
    match kind {
        ThreeRegKind::Add => A64Inst::AddReg { rd, rn, rm },
        ThreeRegKind::Adds => A64Inst::AddsReg { rd, rn, rm },
        ThreeRegKind::Sub => A64Inst::SubReg { rd, rn, rm },
        ThreeRegKind::Subs => A64Inst::SubsReg { rd, rn, rm },
        ThreeRegKind::And => A64Inst::AndReg { rd, rn, rm },
        ThreeRegKind::Orr => A64Inst::OrrReg { rd, rn, rm },
        ThreeRegKind::Eor => A64Inst::EorReg { rd, rn, rm },
        ThreeRegKind::Ands => A64Inst::AndsReg { rd, rn, rm },
        ThreeRegKind::Lsl => A64Inst::LslReg { rd, rn, rm },
        ThreeRegKind::Lsr => A64Inst::LsrReg { rd, rn, rm },
        ThreeRegKind::Asr => A64Inst::AsrReg { rd, rn, rm },
        ThreeRegKind::Udiv => A64Inst::Udiv { rd, rn, rm },
        ThreeRegKind::Sdiv => A64Inst::Sdiv { rd, rn, rm },
        ThreeRegKind::Mul => A64Inst::Mul { rd, rn, rm },
    }
}

const fn decode_bfm_shift(word: u32, rd: A64Reg, rn: A64Reg) -> DecodeStep {
    let masked = word & BFM_64_MASK;
    if masked != UBFM_64_BASE && masked != SBFM_64_BASE {
        return DecodeStep::Next;
    }
    let immr = ((word >> 16) & 0x3F) as u8;
    let imms = ((word >> 10) & 0x3F) as u8;
    if imms == 63 {
        let inst = if masked == UBFM_64_BASE {
            A64Inst::LsrImm {
                rd,
                rn,
                shamt: immr,
            }
        } else {
            A64Inst::AsrImm {
                rd,
                rn,
                shamt: immr,
            }
        };
        return DecodeStep::Matched(inst);
    }
    if masked == UBFM_64_BASE && imms + 1 == immr && immr > 0 {
        return DecodeStep::Matched(A64Inst::LslImm {
            rd,
            rn,
            shamt: 64 - immr,
        });
    }
    DecodeStep::Invalid
}

const fn decode_alu_or_shift(
    word: u32,
    rd: A64Reg,
    rn: A64Reg,
    rm: A64Reg,
    imm12: u16,
) -> DecodeStep {
    if let Some(kind) = find_spec(word, THREE_REG_MASK, &THREE_REG_SPECS) {
        return DecodeStep::Matched(decode_three_reg(kind, rd, rn, rm));
    }
    if let Some((kind, _)) = find_spec(word, ADD_SUB_IMM_MASK, &ADD_SUB_IMM_SPECS) {
        return DecodeStep::Matched(match kind {
            AddSubImmKind::Add => A64Inst::AddImm { rd, rn, imm12 },
            AddSubImmKind::Adds => A64Inst::AddsImm { rd, rn, imm12 },
            AddSubImmKind::Sub => A64Inst::SubImm { rd, rn, imm12 },
            AddSubImmKind::Subs => A64Inst::SubsImm { rd, rn, imm12 },
        });
    }
    if let Some((kind, _)) = find_spec(word, LOGICAL_IMM_MASK, &LOGICAL_IMM_SPECS) {
        let immr = ((word >> 16) & 0x3F) as u8;
        let imms = ((word >> 10) & 0x3F) as u8;
        let Some(imm) = decode_bitmask64(immr, imms) else {
            return DecodeStep::Invalid;
        };
        return DecodeStep::Matched(match kind {
            LogicalImmKind::And => A64Inst::AndImm { rd, rn, imm },
            LogicalImmKind::Orr => A64Inst::OrrImm { rd, rn, imm },
            LogicalImmKind::Eor => A64Inst::EorImm { rd, rn, imm },
            LogicalImmKind::Ands => A64Inst::AndsImm { rd, rn, imm },
        });
    }
    decode_bfm_shift(word, rd, rn)
}

const fn decode_mov_or_branch(
    word: u32,
    rd: A64Reg,
    rn: A64Reg,
    rm: A64Reg,
    imm16: u16,
) -> DecodeStep {
    if let Some((kind, _)) = find_spec(word, MOV_WIDE_MASK, &MOV_WIDE_SPECS) {
        let hw = ((word >> 21) & 3) as u8;
        return DecodeStep::Matched(match kind {
            MovWideKind::Movz => A64Inst::Movz { rd, imm16, hw },
            MovWideKind::Movn => A64Inst::Movn { rd, imm16, hw },
            MovWideKind::Movk => A64Inst::Movk { rd, imm16, hw },
        });
    }
    if (word & CSINC_64_MASK) == CSINC_64_BASE {
        let Some(cond) = A64Cond::from_enc(((word >> 12) & 0xF) as u8) else {
            return DecodeStep::Invalid;
        };
        return DecodeStep::Matched(A64Inst::Csinc { rd, rn, rm, cond });
    }
    if (word & BCOND_MASK) == BCOND_BASE {
        let Some(cond) = A64Cond::from_enc((word & 0xF) as u8) else {
            return DecodeStep::Invalid;
        };
        let byte_offset = sign_extend_i32((word >> 5) & 0x0007_FFFF, 19) << 2;
        return DecodeStep::Matched(A64Inst::BCond { cond, byte_offset });
    }
    if let Some((is_cbnz, _)) = find_spec(word, CB_MASK, &CB_SPECS) {
        let byte_offset = sign_extend_i32((word >> 5) & 0x0007_FFFF, 19) << 2;
        return DecodeStep::Matched(if is_cbnz {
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
    if let Some((is_bl, _)) = find_spec(word, UNCOND_BRANCH_IMM_MASK, &UNCOND_BRANCH_IMM_SPECS) {
        let byte_offset = sign_extend_i32(word & 0x03FF_FFFF, 26) << 2;
        return DecodeStep::Matched(if is_bl {
            A64Inst::Bl { byte_offset }
        } else {
            A64Inst::B { byte_offset }
        });
    }
    DecodeStep::Next
}

const fn decode_unsigned_ls(
    kind: UnsignedLsKind,
    rt: A64Reg,
    rn: A64Reg,
    byte_offset: u16,
) -> A64Inst {
    match kind {
        UnsignedLsKind::LdrU8 => A64Inst::LdrU8 {
            rt,
            rn,
            byte_offset,
        },
        UnsignedLsKind::LdrU16 => A64Inst::LdrU16 {
            rt,
            rn,
            byte_offset,
        },
        UnsignedLsKind::LdrU32 => A64Inst::LdrU32 {
            rt,
            rn,
            byte_offset,
        },
        UnsignedLsKind::LdrU64 => A64Inst::LdrU64 {
            rt,
            rn,
            byte_offset,
        },
        UnsignedLsKind::StrU8 => A64Inst::StrU8 {
            rt,
            rn,
            byte_offset,
        },
        UnsignedLsKind::StrU16 => A64Inst::StrU16 {
            rt,
            rn,
            byte_offset,
        },
        UnsignedLsKind::StrU32 => A64Inst::StrU32 {
            rt,
            rn,
            byte_offset,
        },
        UnsignedLsKind::StrU64 => A64Inst::StrU64 {
            rt,
            rn,
            byte_offset,
        },
    }
}

const fn decode_mem_or_pcrel(word: u32, rd: A64Reg, rn: A64Reg, imm12: u16) -> DecodeStep {
    if let Some((kind, shift, _)) = find_spec(word, UNSIGNED_LS_MASK, &UNSIGNED_LS_SPECS) {
        return DecodeStep::Matched(decode_unsigned_ls(kind, rd, rn, imm12 << shift));
    }
    if let Some((is_load, mode, _)) = find_spec(word, PAIR_LS_MASK, &PAIR_LS_SPECS) {
        let rt2 = A64Reg::from_u32_field(word >> 10);
        let byte_offset = (sign_extend_i32((word >> 15) & 0x7F, 7) << 3) as i16;
        return DecodeStep::Matched(if is_load {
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
    if let Some((is_adrp, _)) = find_spec(word, PC_REL_MASK, &PC_REL_SPECS) {
        let immlo = (word >> 29) & 3;
        let immhi = (word >> 5) & 0x0007_FFFF;
        let simm21 = sign_extend_i32((immhi << 2) | immlo, 21);
        return DecodeStep::Matched(if is_adrp {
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
    DecodeStep::Next
}

macro_rules! try_decode_step {
    ($step:expr, $word:expr) => {
        match $step {
            DecodeStep::Matched(inst) => return Ok(inst),
            DecodeStep::Invalid => {
                return Err(A64DecodeError::UnknownOrInvalidWord {
                    byte_offset: 0,
                    word: $word,
                });
            }
            DecodeStep::Next => {}
        }
    };
}

/// Decode one 32-bit ARMv8-A machine word into its unique typed [`A64Inst`] (fail-closed).
pub const fn decode_word(word: u32) -> Result<A64Inst, A64DecodeError> {
    let rd = A64Reg::from_u32_field(word);
    let rn = A64Reg::from_u32_field(word >> 5);
    let rm = A64Reg::from_u32_field(word >> 16);
    let imm12 = ((word >> 10) & 0x0FFF) as u16;
    let imm16 = ((word >> 5) & 0xFFFF) as u16;

    try_decode_step!(decode_sys_or_branch_reg(word, rn, imm16), word);
    try_decode_step!(decode_alu_or_shift(word, rd, rn, rm, imm12), word);
    try_decode_step!(decode_mov_or_branch(word, rd, rn, rm, imm16), word);
    try_decode_step!(decode_mem_or_pcrel(word, rd, rn, imm12), word);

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
            Err(A64DecodeError::UnknownOrInvalidWord {
                byte_offset: _,
                word,
            }) => {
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

#[derive(Clone, Copy)]
enum BranchFixupKind {
    B,
    Bl,
    Cbz(A64Reg),
    Cbnz(A64Reg),
    BCond(A64Cond),
}

impl BranchFixupKind {
    const fn tags(self) -> (&'static str, &'static str) {
        match self {
            Self::B | Self::Bl => ("b/bl", "b/bl"),
            Self::Cbz(_) | Self::Cbnz(_) => ("cbz", "cbz/cbnz"),
            Self::BCond(_) => ("b.cond", "b.cond"),
        }
    }

    const fn build_inst(self, byte_offset: i32) -> A64Inst {
        match self {
            Self::B => A64Inst::B { byte_offset },
            Self::Bl => A64Inst::Bl { byte_offset },
            Self::Cbz(rt) => A64Inst::Cbz { rt, byte_offset },
            Self::Cbnz(rt) => A64Inst::Cbnz { rt, byte_offset },
            Self::BCond(cond) => A64Inst::BCond { cond, byte_offset },
        }
    }
}

/// Symbolic AArch64 assembler backed strictly by [`A64Inst`] and [`encode`] (zero raw opcodes).
#[derive(Default)]
pub struct A64Assembler {
    code: Vec<u8>,
    labels: BTreeMap<String, usize>,
    branch_fixups: Vec<(usize, BranchFixupKind, String)>,
    rodata: Vec<u8>,
    rodata_fixups: Vec<(usize, A64Reg, usize)>,
    first_error: Option<String>,
}

fn align_up(val: usize, align: usize) -> usize {
    (val + (align - 1)) & !(align - 1)
}

const fn mov_wide_chunk(is_movz: bool, rd: A64Reg, val: u64, hw: u8) -> A64Inst {
    let imm16 = ((val >> ((hw as u32) * 16)) & 0xFFFF) as u16;
    if is_movz {
        A64Inst::Movz { rd, imm16, hw }
    } else {
        A64Inst::Movk { rd, imm16, hw }
    }
}

impl A64Assembler {
    fn record_error(&mut self, ctx: &str, err: A64EncodeError) {
        if self.first_error.is_none() {
            self.first_error = Some(format!("aarch64 {ctx} error at {}: {err}", self.pos()));
        }
    }

    fn emit_branch_fixup(&mut self, kind: BranchFixupKind, label: &str) {
        let p = self.pos();
        self.emit(A64Inst::Nop);
        self.branch_fixups.push((p, kind, label.to_string()));
    }

    /// Current byte position inside the executable code section.
    pub fn pos(&self) -> usize {
        self.code.len()
    }

    /// Emit one typed [`A64Inst`] via [`encode`]. Records any operand validation error fail-closed.
    pub fn emit(&mut self, inst: A64Inst) {
        match encode(&inst) {
            Ok(bytes) => self.code.extend_from_slice(&bytes),
            Err(err) => self.record_error("encode", err),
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
            if ((val >> (u32::from(hw) * 16)) & 0xFFFF) != 0 {
                self.emit(mov_wide_chunk(first, rd, val, hw));
                first = false;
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
            Err(err) => self.record_error("cset", err),
        }
    }

    /// Emit a symbolic unconditional branch `B label`.
    pub fn b(&mut self, label: &str) {
        self.emit_branch_fixup(BranchFixupKind::B, label);
    }

    /// Emit a symbolic branch-with-link `BL label`.
    pub fn bl(&mut self, label: &str) {
        self.emit_branch_fixup(BranchFixupKind::Bl, label);
    }

    /// Emit a symbolic `CBZ rt, label`.
    pub fn cbz(&mut self, rt: A64Reg, label: &str) {
        self.emit_branch_fixup(BranchFixupKind::Cbz(rt), label);
    }

    /// Emit a symbolic `CBNZ rt, label`.
    pub fn cbnz(&mut self, rt: A64Reg, label: &str) {
        self.emit_branch_fixup(BranchFixupKind::Cbnz(rt), label);
    }

    /// Emit a symbolic conditional branch `B.<cond> label`.
    pub fn bcond(&mut self, cond: A64Cond, label: &str) {
        self.emit_branch_fixup(BranchFixupKind::BCond(cond), label);
    }

    /// Long-range `if rt == 0 goto label` (`CBNZ rt, +8; B label`, works across +/- 128 MiB).
    pub fn cbz_far(&mut self, rt: A64Reg, label: &str) {
        self.emit(A64Inst::Cbnz { rt, byte_offset: 8 });
        self.b(label);
    }

    fn resolve_branch_fixups(&mut self) -> Result<(), String> {
        let fixups = std::mem::take(&mut self.branch_fixups);
        for (pos, kind, label) in fixups {
            let (undef_tag, err_tag) = kind.tags();
            let target = *self
                .labels
                .get(&label)
                .ok_or_else(|| format!("aarch64 undefined {undef_tag} label `{label}`"))?;
            let byte_offset = i32::try_from((target as isize) - (pos as isize))
                .map_err(|_| format!("aarch64 {err_tag} offset overflow for `{label}`"))?;
            let inst = kind.build_inst(byte_offset);
            let bytes = encode(&inst).map_err(|e| format!("aarch64 {err_tag} `{label}`: {e}"))?;
            self.code[pos..pos + 4].copy_from_slice(&bytes);
        }
        Ok(())
    }

    fn resolve_rodata_fixups(&mut self, rx_base: u64, rodata_start: usize) -> Result<(), String> {
        let fixups = std::mem::take(&mut self.rodata_fixups);
        for (pos, rd, ro_off) in fixups {
            let addr = rx_base + (rodata_start + ro_off) as u64;
            for hw in 0..4u8 {
                let inst = mov_wide_chunk(hw == 0, rd, addr, hw);
                let bytes = encode(&inst).map_err(|e| format!("aarch64 rodata fixup: {e}"))?;
                let off = pos + (hw as usize) * 4;
                self.code[off..off + 4].copy_from_slice(&bytes);
            }
        }
        Ok(())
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
        self.resolve_branch_fixups()?;
        self.resolve_rodata_fixups(rx_base, rodata_start)?;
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

fn validate_store_world_frame(
    fn_name: &str,
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
) -> Result<(u16, usize), String> {
    let arity_u8 = u8::try_from(arity).unwrap_or(u8::MAX);
    if noble_verified_cores::isa_lap_core::validate_a64_arg_count(arity_u8).is_err()
        || arity > MAX_AARCH64_AAPCS64_ARG_REGS
    {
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
    if noble_verified_cores::isa_lap_core::validate_a64_ret_slot_and_loop(
        u16::try_from(ret_slot).unwrap_or(u16::MAX),
        u16::try_from(num_slots).unwrap_or(0),
        1,
        0,
    )
    .is_err()
    {
        return Err(format!(
            "E_A64_TYPED_SLOT_OOB: aarch64 emitter ret_slot {ret_slot} >= num_slots {num_slots}"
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
    Ok((ret_off, slot_bytes))
}

fn emit_sp_adjust(asm: &mut A64Assembler, slot_bytes: usize, is_sub: bool) {
    if slot_bytes > 0 {
        let imm12 = slot_bytes as u16;
        let inst = if is_sub {
            A64Inst::SubImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12,
            }
        } else {
            A64Inst::AddImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12,
            }
        };
        asm.emit(inst);
    }
}

fn emit_store_world_parts_aarch64(
    asm: &mut A64Assembler,
    fn_label: &str,
    fn_name: &str,
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    body: &StoreWorldStmt,
) -> Result<u32, String> {
    let (ret_off, slot_bytes) = validate_store_world_frame(fn_name, arity, num_slots, ret_slot)?;

    asm.label(fn_label);
    asm.emit(A64Inst::Stp {
        rt1: A64Reg::FP,
        rt2: A64Reg::LR,
        rn: A64Reg::SP,
        byte_offset: -16,
        mode: A64PairMode::PreIndex,
    });
    emit_sp_adjust(asm, slot_bytes, true);

    // Store AAPCS64 register arguments `x0..x{arity}` and zero-initialize every remaining SSA slot
    // so unwritten slots deterministically equal `0` (matching `eval_store_world_ssa` and
    // preventing stack information leaks).
    for idx in 0..num_slots {
        let rt = if idx < arity {
            A64Reg::ALL[idx]
        } else {
            A64Reg::XZR
        };
        asm.emit(A64Inst::StrU64 {
            rt,
            rn: A64Reg::SP,
            byte_offset: (idx * 8) as u16,
        });
    }

    let mut ctx = SwEmitCtx {
        asm,
        prefix: fn_label,
        num_slots,
        lbl_counter: 0,
    };
    ctx.emit_stmt(body)?;

    asm.emit(A64Inst::LdrU64 {
        rt: A64Reg::X0,
        rn: A64Reg::SP,
        byte_offset: ret_off,
    });
    emit_sp_adjust(asm, slot_bytes, false);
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

struct SwEmitCtx<'a> {
    asm: &'a mut A64Assembler,
    prefix: &'a str,
    num_slots: usize,
    lbl_counter: usize,
}

impl SwEmitCtx<'_> {
    fn slot_off(&self, slot: usize, role: &str) -> Result<u16, String> {
        checked_slot_byte_offset(slot, self.num_slots, role)
    }

    fn emit_slot_u64(&mut self, is_load: bool, rt: A64Reg, byte_offset: u16) {
        let inst = if is_load {
            A64Inst::LdrU64 {
                rt,
                rn: A64Reg::SP,
                byte_offset,
            }
        } else {
            A64Inst::StrU64 {
                rt,
                rn: A64Reg::SP,
                byte_offset,
            }
        };
        self.asm.emit(inst);
    }

    fn next_label_pair(&mut self, tag_a: &str, tag_b: &str) -> (String, String) {
        let id = self.lbl_counter;
        self.lbl_counter += 1;
        let prefix = self.prefix;
        (
            format!("{prefix}_{tag_a}_{id}"),
            format!("{prefix}_{tag_b}_{id}"),
        )
    }

    fn emit_addr_x10(
        &mut self,
        base: usize,
        idx: usize,
        base_role: &str,
        idx_role: &str,
    ) -> Result<(), String> {
        let base_off = self.slot_off(base, base_role)?;
        let idx_off = self.slot_off(idx, idx_role)?;
        self.emit_slot_u64(true, A64Reg::X10, base_off);
        self.emit_slot_u64(true, A64Reg::X11, idx_off);
        Ok(())
    }

    fn emit_binop(
        &mut self,
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    ) -> Result<(), String> {
        let lhs_off = self.slot_off(lhs, "binop.lhs")?;
        let rhs_off = self.slot_off(rhs, "binop.rhs")?;
        let dst_off = self.slot_off(dst, "binop.dst")?;
        self.emit_slot_u64(true, A64Reg::X10, lhs_off);
        self.emit_slot_u64(true, A64Reg::X11, rhs_off);
        let (rd, rn, rm) = (A64Reg::X9, A64Reg::X10, A64Reg::X11);
        enum SwBinEmit {
            Inst(A64Inst),
            Cmp(A64Cond),
        }
        let action = match op {
            ScalarBinOp::Add => SwBinEmit::Inst(A64Inst::AddReg { rd, rn, rm }),
            ScalarBinOp::Sub => SwBinEmit::Inst(A64Inst::SubReg { rd, rn, rm }),
            ScalarBinOp::Mul => SwBinEmit::Inst(A64Inst::Mul { rd, rn, rm }),
            ScalarBinOp::Band => SwBinEmit::Inst(A64Inst::AndReg { rd, rn, rm }),
            ScalarBinOp::Bor => SwBinEmit::Inst(A64Inst::OrrReg { rd, rn, rm }),
            ScalarBinOp::Bxor => SwBinEmit::Inst(A64Inst::EorReg { rd, rn, rm }),
            ScalarBinOp::Shl => SwBinEmit::Inst(A64Inst::LslReg { rd, rn, rm }),
            ScalarBinOp::Shr => SwBinEmit::Inst(A64Inst::LsrReg { rd, rn, rm }),
            ScalarBinOp::Eq => SwBinEmit::Cmp(A64Cond::Eq),
            ScalarBinOp::Ne => SwBinEmit::Cmp(A64Cond::Ne),
            ScalarBinOp::Ult => SwBinEmit::Cmp(A64Cond::Lo),
            ScalarBinOp::Ule => SwBinEmit::Cmp(A64Cond::Ls),
            ScalarBinOp::Slt => SwBinEmit::Cmp(A64Cond::Lt),
            ScalarBinOp::Sle => SwBinEmit::Cmp(A64Cond::Le),
        };
        match action {
            SwBinEmit::Inst(inst) => self.asm.emit(inst),
            SwBinEmit::Cmp(cond) => {
                self.asm.emit(A64Inst::cmp_reg(rn, rm));
                self.asm.cset(rd, cond);
            }
        }
        self.emit_slot_u64(false, A64Reg::X9, dst_off);
        Ok(())
    }

    fn emit_load(
        &mut self,
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
    ) -> Result<(), String> {
        let dst_off = self.slot_off(dst, "load.dst")?;
        self.emit_addr_x10(base, idx, "load.base", "load.idx")?;
        self.asm.emit(A64Inst::AddReg {
            rd: A64Reg::X10,
            rn: A64Reg::X10,
            rm: A64Reg::X11,
        });
        let (rt, rn, byte_offset) = (A64Reg::X9, A64Reg::X10, 0);
        let inst = match width {
            LoadWidth::U8 => A64Inst::LdrU8 {
                rt,
                rn,
                byte_offset,
            },
            LoadWidth::U16 => A64Inst::LdrU16 {
                rt,
                rn,
                byte_offset,
            },
            LoadWidth::U32 => A64Inst::LdrU32 {
                rt,
                rn,
                byte_offset,
            },
            LoadWidth::U64 => A64Inst::LdrU64 {
                rt,
                rn,
                byte_offset,
            },
        };
        self.asm.emit(inst);
        self.emit_slot_u64(false, A64Reg::X9, dst_off);
        Ok(())
    }

    fn emit_store(
        &mut self,
        width: StoreWidth,
        base: usize,
        idx: usize,
        val: usize,
    ) -> Result<(), String> {
        let val_off = self.slot_off(val, "store.val")?;
        self.emit_addr_x10(base, idx, "store.base", "store.idx")?;
        self.emit_slot_u64(true, A64Reg::X9, val_off);
        self.asm.emit(A64Inst::AddReg {
            rd: A64Reg::X10,
            rn: A64Reg::X10,
            rm: A64Reg::X11,
        });
        let (rt, rn, byte_offset) = (A64Reg::X9, A64Reg::X10, 0);
        let inst = match width {
            StoreWidth::U8 => A64Inst::StrU8 {
                rt,
                rn,
                byte_offset,
            },
            StoreWidth::U16 => A64Inst::StrU16 {
                rt,
                rn,
                byte_offset,
            },
            StoreWidth::U32 => A64Inst::StrU32 {
                rt,
                rn,
                byte_offset,
            },
            StoreWidth::U64 => A64Inst::StrU64 {
                rt,
                rn,
                byte_offset,
            },
        };
        self.asm.emit(inst);
        Ok(())
    }

    fn emit_if_nz(
        &mut self,
        cond: usize,
        then_body: &StoreWorldStmt,
        else_body: &StoreWorldStmt,
    ) -> Result<(), String> {
        let cond_off = self.slot_off(cond, "if_nz.cond")?;
        let (else_lbl, end_lbl) = self.next_label_pair("if_else", "if_end");
        self.emit_slot_u64(true, A64Reg::X9, cond_off);
        self.asm.cbz_far(A64Reg::X9, &else_lbl);
        self.emit_stmt(then_body)?;
        self.asm.b(&end_lbl);
        self.asm.label(&else_lbl);
        self.emit_stmt(else_body)?;
        self.asm.label(&end_lbl);
        Ok(())
    }

    fn emit_for_loop(
        &mut self,
        count_slot: usize,
        iter_slot: usize,
        body: &StoreWorldStmt,
    ) -> Result<(), String> {
        let count_off = self.slot_off(count_slot, "for_loop.count")?;
        let iter_off = self.slot_off(iter_slot, "for_loop.iter")?;
        if iter_slot == count_slot
            || !sw_slot_not_written(count_slot, body)
            || !sw_slot_not_written(iter_slot, body)
        {
            return Err(format!(
                "E_A64_TYPED_FOR_LOOP_INVARIANT: forLoop requires distinct unwritten count ({count_slot}) and iter ({iter_slot})"
            ));
        }
        let (head_lbl, done_lbl) = self.next_label_pair("for_head", "for_done");
        self.asm.emit(A64Inst::Movz {
            rd: A64Reg::X9,
            imm16: 0,
            hw: 0,
        });
        self.emit_slot_u64(false, A64Reg::X9, iter_off);
        self.asm.label(&head_lbl);
        self.emit_slot_u64(true, A64Reg::X10, iter_off);
        self.emit_slot_u64(true, A64Reg::X11, count_off);
        self.asm.emit(A64Inst::cmp_reg(A64Reg::X10, A64Reg::X11));
        self.asm.cset(A64Reg::X9, A64Cond::Lo);
        self.asm.cbz_far(A64Reg::X9, &done_lbl);
        self.emit_stmt(body)?;
        self.emit_slot_u64(true, A64Reg::X10, iter_off);
        self.asm.emit(A64Inst::AddImm {
            rd: A64Reg::X10,
            rn: A64Reg::X10,
            imm12: 1,
        });
        self.emit_slot_u64(false, A64Reg::X10, iter_off);
        self.asm.b(&head_lbl);
        self.asm.label(&done_lbl);
        Ok(())
    }

    fn emit_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<(), String> {
        use StoreWorldStmt as S;
        match stmt {
            S::Nop => Ok(()),
            S::SetConst { dst, imm } => {
                let dst_off = self.slot_off(*dst, "set_const.dst")?;
                self.asm.mov_imm(A64Reg::X9, *imm);
                self.emit_slot_u64(false, A64Reg::X9, dst_off);
                Ok(())
            }
            S::Copy { dst, src } => {
                let src_off = self.slot_off(*src, "copy.src")?;
                let dst_off = self.slot_off(*dst, "copy.dst")?;
                self.emit_slot_u64(true, A64Reg::X9, src_off);
                self.emit_slot_u64(false, A64Reg::X9, dst_off);
                Ok(())
            }
            S::BinOp { op, dst, lhs, rhs } => self.emit_binop(*op, *dst, *lhs, *rhs),
            S::Load { rc: _, width, dst, base, idx } => self.emit_load(*width, *dst, *base, *idx),
            S::Store { rc: _, width, base, idx, val } => self.emit_store(*width, *base, *idx, *val),
            S::IfNz { cond, then_body, else_body } => self.emit_if_nz(*cond, then_body, else_body),
            S::ForLoop { count_slot, iter_slot, body } => self.emit_for_loop(*count_slot, *iter_slot, body),
            S::BreakIf { cond_slot } => Err(format!(
                "E_MULTI_ISA_UNSUPPORTED_BREAK_IF: aarch64 backend does not support break_if (cond_slot={cond_slot})"
            )),
            S::Pair(a, b) => {
                self.emit_stmt(a)?;
                self.emit_stmt(b)
            }
            S::LoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
            | S::StoreBE { rc: _, width: _, base: _, idx: _, val: _ }
            | S::Call { dst: _, callee_idx: _, callee_hash: _, args: _ }
            | S::CallSW { dst: _, callee_idx: _, callee_hash: _, args: _ } => Err(
                "aarch64 emitter: unsupported LoadBE/StoreBE/Call in leaf kernel".to_string(),
            ),
        }
    }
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
