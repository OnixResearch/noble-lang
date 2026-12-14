#![forbid(unsafe_code)]
//! Typed x86-64 / AVX2 / AVX-512 Instruction Layer and Single Byte Encoders for All Noble Emitters.
//!
//! **Strict Structural Invariant (Step 2 Pilot + Step 7A Full Migration):**
//! - [`RegAllocInst`] (47 variants) and ALL companion typed instruction enums
//!   ([`StoreWorldTypedInst`], [`SuperoptTypedInst`], [`Avx2TypedInst`]) have **NO `Raw(Vec<u8>)`
//!   constructor**. Emitting arbitrary unvalidated raw bytes across any of the 6 migrated x86-64 /
//!   AVX2 / AVX-512 emitters (`store_world_regalloc.rs`, `store_world_superopt.rs`,
//!   `store_world_emit.rs`, `nssa_call_emit.rs`, `avx2_emit.rs`, `literal_find_avx2.rs`) is
//!   unrepresentable at compile time.
//! - Forms that share architectural semantics but have distinct machine-code encodings keep
//!   distinct enum variants:
//!   - [`RegAllocInst::ShiftOne`] (`REX.W D1 /4|/5`, 3 B) vs [`RegAllocInst::ShiftImm8`] (`REX.W C1 /4|/5 imm8`, 4 B)
//!   - [`RegAllocInst::LoadSpill`] (`disp8` `1..=127`) vs [`RegAllocInst::LoadSpillNeg128`] (`disp8 = 0x80`) vs [`RegAllocInst::LoadSpill32`] (`disp32` `>= 129`)
//!   - [`RegAllocInst::LoadMemIdxSubForcedRex`] (canonical linked `0x40..0x47` REX) vs [`RegAllocInst::LoadMemIdxSubCompact`] (optional REX) vs [`StoreWorldTypedInst::LoadMemIdxSubRexW`] (`REX.W 0F B6/B7`)
//!   - [`RegAllocInst::MovzxAl`] (`0F B6`) vs [`StoreWorldTypedInst::MovzxAl64`] (`REX.W 0F B6`)
//!   - [`RegAllocInst::Bswap16Reg`] (`66 C1 C0 08`) vs [`StoreWorldTypedInst::XchgAlAh`] (`86 E0`)
//!   - [`RegAllocInst::JccRel8`] / [`RegAllocInst::JmpRel8`] (short 2 B) vs [`RegAllocInst::JccRel32`] / [`RegAllocInst::JmpRel32`] (near 5-6 B)
//! - Each typed enum has ONE single fail-closed `encode` function rejecting invalid operands
//!   (`idx == rsp`, out-of-range shift/rotate/spill/lane immediates, `DispKind::Zero` with
//!   `rbp`/`r13`, `base == rbp` on direct memory ops, EVEX zeroing with `k0`, duplicate/undefined
//!   labels, `rel8`/`rel32` range overflow), finishing symbolic layout BEFORE any byte is hashed.
//! - Mirrors Lean's `X86_64RegAllocSem.X86Inst`, `X86_64RegAllocLinkedSem.LinkedX86Inst`,
//!   `X86_64RegAllocSuperoptSem.SuperoptInst`, `X86_64StoreWorldSem`, `X86_64Avx2Sem`, and
//!   `X86_64RespIndexSem`.

use std::collections::BTreeMap;
use std::fmt;

/// Hardware x86-64 64-bit general-purpose registers (System V AMD64 hardware encodings `0..=15`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Gpr {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
}

impl Gpr {
    /// All 16 architectural x86-64 GPRs in hardware encoding order `0..=15`.
    pub const ALL: [Self; 16] = [
        Self::Rax,
        Self::Rcx,
        Self::Rdx,
        Self::Rbx,
        Self::Rsp,
        Self::Rbp,
        Self::Rsi,
        Self::Rdi,
        Self::R8,
        Self::R9,
        Self::R10,
        Self::R11,
        Self::R12,
        Self::R13,
        Self::R14,
        Self::R15,
    ];

    /// Decode a 4-bit hardware register encoding (`0..=15`), rejecting `>= 16` fail-closed.
    pub const fn from_enc(enc: u8) -> Result<Self, X86EncodeError> {
        match enc {
            0 => Ok(Self::Rax),
            1 => Ok(Self::Rcx),
            2 => Ok(Self::Rdx),
            3 => Ok(Self::Rbx),
            4 => Ok(Self::Rsp),
            5 => Ok(Self::Rbp),
            6 => Ok(Self::Rsi),
            7 => Ok(Self::Rdi),
            8 => Ok(Self::R8),
            9 => Ok(Self::R9),
            10 => Ok(Self::R10),
            11 => Ok(Self::R11),
            12 => Ok(Self::R12),
            13 => Ok(Self::R13),
            14 => Ok(Self::R14),
            15 => Ok(Self::R15),
            _ => Err(X86EncodeError::InvalidRegisterEncoding { enc }),
        }
    }

    /// 4-bit hardware register encoding (`0..=15`).
    pub const fn enc(self) -> u8 {
        self as u8
    }

    /// Low 3 bits of register encoding (`0..=7`).
    pub const fn low3(self) -> u8 {
        (self as u8) & 7
    }

    /// Whether the register requires a REX extension bit (`r8..=r15`).
    pub const fn is_ext(self) -> bool {
        (self as u8) >= 8
    }

    /// Whether the register is a callee-saved register in the regalloc pool (`rbx, r12..=r15`).
    pub const fn is_callee_saved(self) -> bool {
        matches!(
            self,
            Self::Rbx | Self::R12 | Self::R13 | Self::R14 | Self::R15
        )
    }

    /// Canonical lowercase assembly name matching Lean `X86_64RegAllocSem.Gpr`.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Rax => "rax",
            Self::Rcx => "rcx",
            Self::Rdx => "rdx",
            Self::Rbx => "rbx",
            Self::Rsp => "rsp",
            Self::Rbp => "rbp",
            Self::Rsi => "rsi",
            Self::Rdi => "rdi",
            Self::R8 => "r8",
            Self::R9 => "r9",
            Self::R10 => "r10",
            Self::R11 => "r11",
            Self::R12 => "r12",
            Self::R13 => "r13",
            Self::R14 => "r14",
            Self::R15 => "r15",
        }
    }
}

/// 64-bit binary ALU operations (`X86_64RegAllocSem.AluOp`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AluOp {
    Add,
    Sub,
    Band,
    Bor,
    Bxor,
}

impl AluOp {
    /// All 5 binary ALU operations.
    pub const ALL: [Self; 5] = [Self::Add, Self::Sub, Self::Band, Self::Bor, Self::Bxor];

    const fn rr_opcode(self) -> u8 {
        match self {
            Self::Add => 0x01,
            Self::Bor => 0x09,
            Self::Band => 0x21,
            Self::Sub => 0x29,
            Self::Bxor => 0x31,
        }
    }

    const fn ri_subop(self) -> u8 {
        match self {
            Self::Add => 0,
            Self::Bor => 1,
            Self::Band => 4,
            Self::Sub => 5,
            Self::Bxor => 6,
        }
    }
}

/// 64-bit shift operations (`X86_64RegAllocSem.ShiftOp`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ShiftOp {
    Shl,
    Shr,
}

impl ShiftOp {
    /// Both shift operations.
    pub const ALL: [Self; 2] = [Self::Shl, Self::Shr];

    const fn modrm_base(self) -> u8 {
        match self {
            Self::Shl => 0xe0,
            Self::Shr => 0xe8,
        }
    }
}

/// Architectural condition codes (`X86_64RegAllocSem.CondCode`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CondCode {
    Eq,
    Ne,
    Ult,
    Uge,
    Ule,
    Ugt,
    Slt,
    Sge,
    Sle,
    Sgt,
}

impl CondCode {
    /// All 10 condition codes.
    pub const ALL: [Self; 10] = [
        Self::Eq,
        Self::Ne,
        Self::Ult,
        Self::Uge,
        Self::Ule,
        Self::Ugt,
        Self::Slt,
        Self::Sge,
        Self::Sle,
        Self::Sgt,
    ];

    const fn jcc_op2(self) -> u8 {
        match self {
            Self::Ult => 0x82,
            Self::Uge => 0x83,
            Self::Eq => 0x84,
            Self::Ne => 0x85,
            Self::Ule => 0x86,
            Self::Ugt => 0x87,
            Self::Slt => 0x8c,
            Self::Sge => 0x8d,
            Self::Sle => 0x8e,
            Self::Sgt => 0x8f,
        }
    }

    const fn jcc_rel8_op(self) -> u8 {
        match self {
            Self::Ult => 0x72,
            Self::Uge => 0x73,
            Self::Eq => 0x74,
            Self::Ne => 0x75,
            Self::Ule => 0x76,
            Self::Ugt => 0x77,
            Self::Slt => 0x7c,
            Self::Sge => 0x7d,
            Self::Sle => 0x7e,
            Self::Sgt => 0x7f,
        }
    }

    const fn setcc_op2(self) -> u8 {
        match self {
            Self::Ult => 0x92,
            Self::Uge => 0x93,
            Self::Eq => 0x94,
            Self::Ne => 0x95,
            Self::Ule => 0x96,
            Self::Ugt => 0x97,
            Self::Slt => 0x9c,
            Self::Sge => 0x9d,
            Self::Sle => 0x9e,
            Self::Sgt => 0x9f,
        }
    }
}

/// Sub-64-bit memory widths (`X86_64RegAllocLinkedSem.SubWidth`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SubWidth {
    U8,
    U16,
    U32,
}

impl SubWidth {
    /// All 3 sub-64-bit widths.
    pub const ALL: [Self; 3] = [Self::U8, Self::U16, Self::U32];
}

/// Memory access widths (`X86_64RegAllocSuperoptSem.MemWidth`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemWidth {
    U8,
    U16,
    U32,
    U64,
}

impl MemWidth {
    /// All 4 memory access widths.
    pub const ALL: [Self; 4] = [Self::U8, Self::U16, Self::U32, Self::U64];
}

/// Sub-32-bit zero-extending widths used with `REX.W` (`48 0F B6` / `48 0F B7`) in baseline StoreWorld / call emitters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RexWSubWidth {
    U8,
    U16,
}

impl RexWSubWidth {
    /// Both `REX.W` sub-32-bit load widths.
    pub const ALL: [Self; 2] = [Self::U8, Self::U16];
}

/// Hardware x86-64 128-bit XMM vector registers (`xmm0..=xmm15`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Xmm {
    Xmm0 = 0,
    Xmm1 = 1,
    Xmm2 = 2,
    Xmm3 = 3,
    Xmm4 = 4,
    Xmm5 = 5,
    Xmm6 = 6,
    Xmm7 = 7,
    Xmm8 = 8,
    Xmm9 = 9,
    Xmm10 = 10,
    Xmm11 = 11,
    Xmm12 = 12,
    Xmm13 = 13,
    Xmm14 = 14,
    Xmm15 = 15,
}

impl Xmm {
    pub const ALL: [Self; 16] = [
        Self::Xmm0,
        Self::Xmm1,
        Self::Xmm2,
        Self::Xmm3,
        Self::Xmm4,
        Self::Xmm5,
        Self::Xmm6,
        Self::Xmm7,
        Self::Xmm8,
        Self::Xmm9,
        Self::Xmm10,
        Self::Xmm11,
        Self::Xmm12,
        Self::Xmm13,
        Self::Xmm14,
        Self::Xmm15,
    ];

    pub const fn from_enc(enc: u8) -> Result<Self, X86ExtEncodeError> {
        match enc {
            0 => Ok(Self::Xmm0),
            1 => Ok(Self::Xmm1),
            2 => Ok(Self::Xmm2),
            3 => Ok(Self::Xmm3),
            4 => Ok(Self::Xmm4),
            5 => Ok(Self::Xmm5),
            6 => Ok(Self::Xmm6),
            7 => Ok(Self::Xmm7),
            8 => Ok(Self::Xmm8),
            9 => Ok(Self::Xmm9),
            10 => Ok(Self::Xmm10),
            11 => Ok(Self::Xmm11),
            12 => Ok(Self::Xmm12),
            13 => Ok(Self::Xmm13),
            14 => Ok(Self::Xmm14),
            15 => Ok(Self::Xmm15),
            _ => Err(X86ExtEncodeError::InvalidVectorRegisterEncoding { kind: "xmm", enc }),
        }
    }

    pub const fn enc(self) -> u8 {
        self as u8
    }

    pub const fn low3(self) -> u8 {
        (self as u8) & 7
    }

    pub const fn is_ext(self) -> bool {
        (self as u8) >= 8
    }
}

/// Hardware AVX2 256-bit YMM vector registers (`ymm0..=ymm15`, matching `X86_64RegAllocSuperoptSem.YmmReg`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Ymm {
    Ymm0 = 0,
    Ymm1 = 1,
    Ymm2 = 2,
    Ymm3 = 3,
    Ymm4 = 4,
    Ymm5 = 5,
    Ymm6 = 6,
    Ymm7 = 7,
    Ymm8 = 8,
    Ymm9 = 9,
    Ymm10 = 10,
    Ymm11 = 11,
    Ymm12 = 12,
    Ymm13 = 13,
    Ymm14 = 14,
    Ymm15 = 15,
}

impl Ymm {
    pub const ALL: [Self; 16] = [
        Self::Ymm0,
        Self::Ymm1,
        Self::Ymm2,
        Self::Ymm3,
        Self::Ymm4,
        Self::Ymm5,
        Self::Ymm6,
        Self::Ymm7,
        Self::Ymm8,
        Self::Ymm9,
        Self::Ymm10,
        Self::Ymm11,
        Self::Ymm12,
        Self::Ymm13,
        Self::Ymm14,
        Self::Ymm15,
    ];

    pub const fn from_enc(enc: u8) -> Result<Self, X86ExtEncodeError> {
        match enc {
            0 => Ok(Self::Ymm0),
            1 => Ok(Self::Ymm1),
            2 => Ok(Self::Ymm2),
            3 => Ok(Self::Ymm3),
            4 => Ok(Self::Ymm4),
            5 => Ok(Self::Ymm5),
            6 => Ok(Self::Ymm6),
            7 => Ok(Self::Ymm7),
            8 => Ok(Self::Ymm8),
            9 => Ok(Self::Ymm9),
            10 => Ok(Self::Ymm10),
            11 => Ok(Self::Ymm11),
            12 => Ok(Self::Ymm12),
            13 => Ok(Self::Ymm13),
            14 => Ok(Self::Ymm14),
            15 => Ok(Self::Ymm15),
            _ => Err(X86ExtEncodeError::InvalidVectorRegisterEncoding { kind: "ymm", enc }),
        }
    }

    pub const fn enc(self) -> u8 {
        self as u8
    }

    pub const fn low3(self) -> u8 {
        (self as u8) & 7
    }

    pub const fn is_ext(self) -> bool {
        (self as u8) >= 8
    }
}

/// Hardware AVX-512 512-bit ZMM vector registers (`zmm0..=zmm15`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Zmm {
    Zmm0 = 0,
    Zmm1 = 1,
    Zmm2 = 2,
    Zmm3 = 3,
    Zmm4 = 4,
    Zmm5 = 5,
    Zmm6 = 6,
    Zmm7 = 7,
    Zmm8 = 8,
    Zmm9 = 9,
    Zmm10 = 10,
    Zmm11 = 11,
    Zmm12 = 12,
    Zmm13 = 13,
    Zmm14 = 14,
    Zmm15 = 15,
}

impl Zmm {
    pub const ALL: [Self; 16] = [
        Self::Zmm0,
        Self::Zmm1,
        Self::Zmm2,
        Self::Zmm3,
        Self::Zmm4,
        Self::Zmm5,
        Self::Zmm6,
        Self::Zmm7,
        Self::Zmm8,
        Self::Zmm9,
        Self::Zmm10,
        Self::Zmm11,
        Self::Zmm12,
        Self::Zmm13,
        Self::Zmm14,
        Self::Zmm15,
    ];

    pub const fn from_enc(enc: u8) -> Result<Self, X86ExtEncodeError> {
        match enc {
            0 => Ok(Self::Zmm0),
            1 => Ok(Self::Zmm1),
            2 => Ok(Self::Zmm2),
            3 => Ok(Self::Zmm3),
            4 => Ok(Self::Zmm4),
            5 => Ok(Self::Zmm5),
            6 => Ok(Self::Zmm6),
            7 => Ok(Self::Zmm7),
            8 => Ok(Self::Zmm8),
            9 => Ok(Self::Zmm9),
            10 => Ok(Self::Zmm10),
            11 => Ok(Self::Zmm11),
            12 => Ok(Self::Zmm12),
            13 => Ok(Self::Zmm13),
            14 => Ok(Self::Zmm14),
            15 => Ok(Self::Zmm15),
            _ => Err(X86ExtEncodeError::InvalidVectorRegisterEncoding { kind: "zmm", enc }),
        }
    }

    pub const fn enc(self) -> u8 {
        self as u8
    }

    pub const fn low3(self) -> u8 {
        (self as u8) & 7
    }

    pub const fn is_ext(self) -> bool {
        (self as u8) >= 8
    }
}

/// Hardware AVX-512 opmask registers (`k0..=k7`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Opmask {
    K0 = 0,
    K1 = 1,
    K2 = 2,
    K3 = 3,
    K4 = 4,
    K5 = 5,
    K6 = 6,
    K7 = 7,
}

impl Opmask {
    pub const ALL: [Self; 8] = [
        Self::K0,
        Self::K1,
        Self::K2,
        Self::K3,
        Self::K4,
        Self::K5,
        Self::K6,
        Self::K7,
    ];

    pub const fn from_enc(enc: u8) -> Result<Self, X86ExtEncodeError> {
        match enc {
            0 => Ok(Self::K0),
            1 => Ok(Self::K1),
            2 => Ok(Self::K2),
            3 => Ok(Self::K3),
            4 => Ok(Self::K4),
            5 => Ok(Self::K5),
            6 => Ok(Self::K6),
            7 => Ok(Self::K7),
            _ => Err(X86ExtEncodeError::InvalidVectorRegisterEncoding {
                kind: "opmask",
                enc,
            }),
        }
    }

    pub const fn enc(self) -> u8 {
        self as u8
    }
}

/// Signed base+displacement addressing mode (`X86_64RegAllocSuperoptSem.DispKind`).
///
/// Distinct variants preserve exact ModRM displacement width (`mod=00` vs `mod=01` vs `mod=10`).
/// `DispKind::Zero` is rejected fail-closed when `base.low3() == 5` (`rbp` / `r13`) because
/// x86-64 ModRM encodes `mod=00, rm=5` as RIP-relative `[rip + disp32]`; use `Disp8(0)` instead.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DispKind {
    Zero,
    Disp8(i8),
    Disp32(i32),
}

impl DispKind {
    /// Select the canonical shortest valid displacement encoding for `[base + disp]`.
    pub fn shortest_for_base(base: Gpr, disp: i32) -> Self {
        if disp == 0 && base.low3() != 5 {
            Self::Zero
        } else if let Ok(d8) = i8::try_from(disp) {
            Self::Disp8(d8)
        } else {
            Self::Disp32(disp)
        }
    }
}

/// Negative `[rbp - off]` displacement encoding for `cmp qword ptr [rbp - off], imm`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpillDisp {
    /// 1-byte negative displacement `1..=128` (encodes as `0u8.wrapping_sub(off)` in `0x80..=0xff`).
    Disp8(u8),
    /// 4-byte negative displacement `129..=i32::MAX as u32` (encodes as `0u32.wrapping_sub(off)`).
    Disp32(u32),
}

fn spill_offset_fits_i32_neg(off: u32) -> bool {
    i32::try_from(off).ok().and_then(i32::checked_neg).is_some()
}

impl SpillDisp {
    /// Construct the shortest valid `[rbp - off]` displacement for positive `off`.
    pub fn from_offset(off: u32) -> Result<Self, X86EncodeError> {
        if off == 0 {
            return Err(X86EncodeError::InvalidSpillOffset {
                off,
                reason: "spill offset must be >= 1",
            });
        }
        if off <= 128 {
            Ok(Self::Disp8(off as u8))
        } else if spill_offset_fits_i32_neg(off) {
            Ok(Self::Disp32(off))
        } else {
            Err(X86EncodeError::InvalidSpillOffset {
                off,
                reason: "spill offset negation exceeds signed i32 range",
            })
        }
    }

    fn validate(self) -> Result<(), X86EncodeError> {
        match self {
            Self::Disp8(off) => {
                if off == 0 || off > 128 {
                    Err(X86EncodeError::InvalidSpillOffset {
                        off: u32::from(off),
                        reason: "SpillDisp::Disp8 requires 1 <= off <= 128",
                    })
                } else {
                    Ok(())
                }
            }
            Self::Disp32(off) => {
                if off < 129 || !spill_offset_fits_i32_neg(off) {
                    Err(X86EncodeError::InvalidSpillOffset {
                        off,
                        reason: "SpillDisp::Disp32 requires 129 <= off <= i32::MAX",
                    })
                } else {
                    Ok(())
                }
            }
        }
    }
}

/// Fail-closed encoding and assembly error for [`RegAllocInst`] and [`AsmProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum X86EncodeError {
    InvalidRegisterEncoding { enc: u8 },
    InvalidSibIndexRsp,
    InvalidShiftAmount { shamt: u8 },
    InvalidSpillDisp8 { disp8: u8 },
    InvalidSpillDisp32 { disp32: u32 },
    InvalidSpillOffset { off: u32, reason: &'static str },
    InvalidDispBaseRbp,
    InvalidZeroDispForRbpOrR13 { base: Gpr },
    DuplicateLabel { label: LabelId },
    UndefinedLabel { label: LabelId },
    DuplicateCallSite { id: CallSiteId },
    MissingCallTarget { id: CallSiteId },
    BranchOutOfRange { disp: i64, width: &'static str },
    LayoutOverflow { context: &'static str },
    PaddingTargetBehindCursor { cursor: usize, target: usize },
}

impl fmt::Display for X86EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidRegisterEncoding { enc } => {
                write!(f, "invalid x86-64 register encoding {enc} (expected 0..=15)")
            }
            Self::InvalidSibIndexRsp => {
                write!(f, "rsp (encoding 4) cannot be used as a SIB index register")
            }
            Self::InvalidShiftAmount { shamt } => {
                write!(f, "shift immediate {shamt} out of 64-bit range 0..=63")
            }
            Self::InvalidSpillDisp8 { disp8 } => {
                write!(
                    f,
                    "loadSpill/storeSpill disp8={disp8} out of range 1..=127 (use Neg128 for 128)"
                )
            }
            Self::InvalidSpillDisp32 { disp32 } => {
                write!(
                    f,
                    "loadSpill32/storeSpill32 disp32={disp32} out of range 129..=i32::MAX"
                )
            }
            Self::InvalidSpillOffset { off, reason } => {
                write!(f, "invalid spill offset {off}: {reason}")
            }
            Self::InvalidDispBaseRbp => {
                write!(
                    f,
                    "LoadMemDisp/StoreMemDisp forbids base=rbp (use explicit spill instructions)"
                )
            }
            Self::InvalidZeroDispForRbpOrR13 { base } => {
                write!(
                    f,
                    "DispKind::Zero is invalid for base={} (low3 == 5 encodes RIP-relative; use Disp8(0))",
                    base.name()
                )
            }
            Self::DuplicateLabel { label } => write!(f, "duplicate label L{}", label.0),
            Self::UndefinedLabel { label } => write!(f, "undefined branch target label L{}", label.0),
            Self::DuplicateCallSite { id } => write!(f, "duplicate call site C{}", id.0),
            Self::MissingCallTarget { id } => {
                write!(f, "missing placed target offset for call site C{}", id.0)
            }
            Self::BranchOutOfRange { disp, width } => {
                write!(f, "branch/call displacement {disp} exceeds {width} range")
            }
            Self::LayoutOverflow { context } => {
                write!(f, "code layout byte-offset overflow during {context}")
            }
            Self::PaddingTargetBehindCursor { cursor, target } => {
                write!(
                    f,
                    "int3 padding target offset {target} is behind current cursor {cursor}"
                )
            }
        }
    }
}

impl std::error::Error for X86EncodeError {}

/// Extended fail-closed encoding error for [`SuperoptTypedInst`] and [`Avx2TypedInst`]
/// (preserves [`X86EncodeError`] untouched for `store_world_regalloc.rs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum X86ExtEncodeError {
    Base(X86EncodeError),
    InvalidVectorRegisterEncoding { kind: &'static str, enc: u8 },
    InvalidRotateAmount { shamt: u8, width: u8 },
    InvalidLaneSelectImm { imm8: u8 },
    InvalidZeroingMaskK0,
}

impl From<X86EncodeError> for X86ExtEncodeError {
    fn from(err: X86EncodeError) -> Self {
        Self::Base(err)
    }
}

impl fmt::Display for X86ExtEncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Base(err) => err.fmt(f),
            Self::InvalidVectorRegisterEncoding { kind, enc } => {
                write!(f, "invalid {kind} register encoding {enc}")
            }
            Self::InvalidRotateAmount { shamt, width } => {
                write!(
                    f,
                    "rotate immediate {shamt} out of {width}-bit range 0..={}",
                    width.saturating_sub(1)
                )
            }
            Self::InvalidLaneSelectImm { imm8 } => {
                write!(f, "vinserti128 lane select immediate {imm8} exceeds 0..=1")
            }
            Self::InvalidZeroingMaskK0 => {
                write!(
                    f,
                    "EVEX zeroing-masking {{z}} with k0 is architecturally forbidden (#UD)"
                )
            }
        }
    }
}

impl std::error::Error for X86ExtEncodeError {}

/// Typed x86-64 instruction enum for the register-allocating backend (`store_world_regalloc.rs`).
///
/// **NO `Raw(Vec<u8>)` variant exists.** Every machine byte produced by the pilot backend is
/// encoded through [`RegAllocInst::encode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RegAllocInst {
    // --- Base `X86_64RegAllocSem.X86Inst` (27 variants) ---
    PushReg(Gpr),
    PopReg(Gpr),
    MovRR { dst: Gpr, src: Gpr },
    MovImm64 { dst: Gpr, imm: u64 },
    MovImm32Z { dst: Gpr, imm: u32 },
    MovImm32S { dst: Gpr, imm: i32 },
    XorSelf32 { dst: Gpr },
    AluRR { op: AluOp, dst: Gpr, src: Gpr },
    AluRI8 { op: AluOp, dst: Gpr, imm8: i8 },
    AluRI32 { op: AluOp, dst: Gpr, imm32: i32 },
    ImulRR { dst: Gpr, src: Gpr },
    ShiftCl { op: ShiftOp, dst: Gpr },
    ShiftImm8 { op: ShiftOp, dst: Gpr, shamt: u8 },
    CmpRR { lhs: Gpr, rhs: Gpr },
    CmpRI8 { lhs: Gpr, imm8: i8 },
    CmpRI32 { lhs: Gpr, imm32: i32 },
    TestSelf(Gpr),
    IncReg(Gpr),
    SetccAl(CondCode),
    MovzxAl { dst: Gpr },
    LoadSpill { dst: Gpr, disp8: u8 },
    StoreSpill { disp8: u8, src: Gpr },
    LoadMemIdx { dst: Gpr, base: Gpr, idx: Gpr },
    StoreMemIdx { base: Gpr, idx: Gpr, src: Gpr },
    JccRel32 { cc: CondCode, rel32: i32 },
    JmpRel32 { rel32: i32 },
    Ret,

    // --- `X86_64RegAllocLinkedSem.LinkedX86Inst` extensions (10 variants) ---
    CallRel32 { rel32: i32 },
    /// Sub-64-bit indexed load `[base + idx]` with mandatory REX byte (`0x40..=0x47`),
    /// matching `X86_64RegAllocLinkedSem.LinkedX86Inst.loadMemSub`.
    LoadMemIdxSubForcedRex {
        width: SubWidth,
        dst: Gpr,
        base: Gpr,
        idx: Gpr,
    },
    /// Sub-64-bit indexed store `[base + idx]` with mandatory REX byte (`0x40..=0x47`),
    /// matching `X86_64RegAllocLinkedSem.LinkedX86Inst.storeMemSub`.
    StoreMemIdxSubForcedRex {
        width: SubWidth,
        base: Gpr,
        idx: Gpr,
        src: Gpr,
    },
    Bswap16Reg(Gpr),
    Bswap32Reg(Gpr),
    Bswap64Reg(Gpr),
    LoadSpillNeg128 { dst: Gpr },
    StoreSpillNeg128 { src: Gpr },
    LoadSpill32 { dst: Gpr, disp32: u32 },
    StoreSpill32 { disp32: u32, src: Gpr },

    // --- `X86_64RegAllocSuperoptSem.SuperoptInst` forms used by regalloc (3 variants) ---
    /// Compact 3-byte shift-by-1 (`REX.W D1 /4|/5`), matching `SuperoptInst.shiftOne`.
    ShiftOne { op: ShiftOp, dst: Gpr },
    /// Direct `[base + disp]` load, matching `SuperoptInst.loadMemDisp`.
    LoadMemDisp {
        width: MemWidth,
        dst: Gpr,
        base: Gpr,
        disp: DispKind,
    },
    /// Direct `[base + disp]` store, matching `SuperoptInst.storeMemDisp`.
    StoreMemDisp {
        width: MemWidth,
        base: Gpr,
        disp: DispKind,
        src: Gpr,
    },

    // --- Compact `OptimizedLeaf` forms emitted by `store_world_regalloc.rs` (4 variants) ---
    /// Sub-64-bit indexed load `[base + idx]` omitting REX when `r=0, x=0, b=0`.
    LoadMemIdxSubCompact {
        width: SubWidth,
        dst: Gpr,
        base: Gpr,
        idx: Gpr,
    },
    /// Sub-64-bit indexed store `[base + idx]` omitting REX when `r=0, x=0, b=0`
    /// (except `U8` stores from `enc >= 4`, which require `0x40` for `spl/bpl/sil/dil`).
    StoreMemIdxSubCompact {
        width: SubWidth,
        base: Gpr,
        idx: Gpr,
        src: Gpr,
    },
    /// `cmp qword ptr [rbp - off], imm8` (`48 83 /7`).
    CmpSpillImm8 { disp: SpillDisp, imm8: i8 },
    /// `cmp qword ptr [rbp - off], imm32` (`48 81 /7`).
    CmpSpillImm32 { disp: SpillDisp, imm32: i32 },

    // --- Short branch & trap padding encodings (3 variants) ---
    /// Short conditional jump (`7x rel8`, 2 bytes).
    JccRel8 { cc: CondCode, rel8: i8 },
    /// Short unconditional jump (`EB rel8`, 2 bytes).
    JmpRel8 { rel8: i8 },
    /// Single-byte hardware trap (`CC`, used for 16-byte inter-function alignment padding).
    Int3,
}

const fn rex_byte(w: bool, r: bool, x: bool, b: bool) -> u8 {
    0x40 | (if w { 8 } else { 0 })
        | (if r { 4 } else { 0 })
        | (if x { 2 } else { 0 })
        | (if b { 1 } else { 0 })
}

fn push_opt_rex_low(out: &mut Vec<u8>, r: bool, x: bool, b: bool, force: bool) {
    if r || x || b || force {
        out.push(rex_byte(false, r, x, b));
    }
}

fn validate_sib_idx(idx: Gpr) -> Result<(), X86EncodeError> {
    if idx == Gpr::Rsp {
        Err(X86EncodeError::InvalidSibIndexRsp)
    } else {
        Ok(())
    }
}

fn validate_disp_base(base: Gpr, disp: DispKind) -> Result<(), X86EncodeError> {
    if base == Gpr::Rbp {
        return Err(X86EncodeError::InvalidDispBaseRbp);
    }
    if disp == DispKind::Zero && base.low3() == 5 {
        return Err(X86EncodeError::InvalidZeroDispForRbpOrR13 { base });
    }
    Ok(())
}

fn push_sib_tail(out: &mut Vec<u8>, reg_field: Gpr, base: Gpr, idx: Gpr) {
    let sib = (idx.low3() << 3) | base.low3();
    if base.low3() == 5 {
        out.push(0x44 | (reg_field.low3() << 3));
        out.push(sib);
        out.push(0x00);
    } else {
        out.push(0x04 | (reg_field.low3() << 3));
        out.push(sib);
    }
}

fn push_disp_tail(out: &mut Vec<u8>, reg_low3: u8, base: Gpr, disp: DispKind) {
    let reg_bits = (reg_low3 & 7) << 3;
    let base_low3 = base.low3();
    match disp {
        DispKind::Zero => {
            out.push(reg_bits | base_low3);
            if base_low3 == 4 {
                out.push(0x24);
            }
        }
        DispKind::Disp8(d) => {
            out.push(0x40 | reg_bits | base_low3);
            if base_low3 == 4 {
                out.push(0x24);
            }
            out.push(d as u8);
        }
        DispKind::Disp32(d) => {
            out.push(0x80 | reg_bits | base_low3);
            if base_low3 == 4 {
                out.push(0x24);
            }
            out.extend_from_slice(&d.to_le_bytes());
        }
    }
}

fn push_spill_modrm_disp(out: &mut Vec<u8>, reg_field_low3: u8, disp: SpillDisp) {
    let reg_bits = (reg_field_low3 & 7) << 3;
    match disp {
        SpillDisp::Disp8(off) => {
            out.push(0x45 | reg_bits);
            out.push(0u8.wrapping_sub(off));
        }
        SpillDisp::Disp32(off) => {
            out.push(0x85 | reg_bits);
            out.extend_from_slice(&0u32.wrapping_sub(off).to_le_bytes());
        }
    }
}

impl RegAllocInst {
    /// Single canonical machine-code encoder for every [`RegAllocInst`] variant.
    ///
    /// Rejects invalid operands fail-closed without writing partial bytes to `out`.
    pub fn encode(&self, out: &mut Vec<u8>) -> Result<(), X86EncodeError> {
        match *self {
            Self::PushReg(r) => {
                if r.is_ext() {
                    out.push(0x41);
                }
                out.push(0x50 | r.low3());
            }
            Self::PopReg(r) => {
                if r.is_ext() {
                    out.push(0x41);
                }
                out.push(0x58 | r.low3());
            }
            Self::MovRR { dst, src } => {
                out.push(rex_byte(true, src.is_ext(), false, dst.is_ext()));
                out.push(0x89);
                out.push(0xc0 | (src.low3() << 3) | dst.low3());
            }
            Self::MovImm64 { dst, imm } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.push(0xb8 | dst.low3());
                out.extend_from_slice(&imm.to_le_bytes());
            }
            Self::MovImm32Z { dst, imm } => {
                if dst.is_ext() {
                    out.push(0x41);
                }
                out.push(0xb8 | dst.low3());
                out.extend_from_slice(&imm.to_le_bytes());
            }
            Self::MovImm32S { dst, imm } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.push(0xc7);
                out.push(0xc0 | dst.low3());
                out.extend_from_slice(&imm.to_le_bytes());
            }
            Self::XorSelf32 { dst } => {
                let modrm = 0xc0 | (dst.low3() << 3) | dst.low3();
                if dst.is_ext() {
                    out.push(0x45);
                }
                out.push(0x31);
                out.push(modrm);
            }
            Self::AluRR { op, dst, src } => {
                out.push(rex_byte(true, src.is_ext(), false, dst.is_ext()));
                out.push(op.rr_opcode());
                out.push(0xc0 | (src.low3() << 3) | dst.low3());
            }
            Self::AluRI8 { op, dst, imm8 } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.push(0x83);
                out.push(0xc0 | (op.ri_subop() << 3) | dst.low3());
                out.push(imm8 as u8);
            }
            Self::AluRI32 { op, dst, imm32 } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.push(0x81);
                out.push(0xc0 | (op.ri_subop() << 3) | dst.low3());
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::ImulRR { dst, src } => {
                out.push(rex_byte(true, dst.is_ext(), false, src.is_ext()));
                out.push(0x0f);
                out.push(0xaf);
                out.push(0xc0 | (dst.low3() << 3) | src.low3());
            }
            Self::ShiftCl { op, dst } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.push(0xd3);
                out.push(op.modrm_base() | dst.low3());
            }
            Self::ShiftOne { op, dst } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.push(0xd1);
                out.push(op.modrm_base() | dst.low3());
            }
            Self::ShiftImm8 { op, dst, shamt } => {
                if shamt > 63 {
                    return Err(X86EncodeError::InvalidShiftAmount { shamt });
                }
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.push(0xc1);
                out.push(op.modrm_base() | dst.low3());
                out.push(shamt);
            }
            Self::CmpRR { lhs, rhs } => {
                out.push(rex_byte(true, rhs.is_ext(), false, lhs.is_ext()));
                out.push(0x39);
                out.push(0xc0 | (rhs.low3() << 3) | lhs.low3());
            }
            Self::CmpRI8 { lhs, imm8 } => {
                out.push(rex_byte(true, false, false, lhs.is_ext()));
                out.push(0x83);
                out.push(0xf8 | lhs.low3());
                out.push(imm8 as u8);
            }
            Self::CmpRI32 { lhs, imm32 } => {
                out.push(rex_byte(true, false, false, lhs.is_ext()));
                out.push(0x81);
                out.push(0xf8 | lhs.low3());
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::CmpSpillImm8 { disp, imm8 } => {
                disp.validate()?;
                out.push(0x48);
                out.push(0x83);
                push_spill_modrm_disp(out, 7, disp);
                out.push(imm8 as u8);
            }
            Self::CmpSpillImm32 { disp, imm32 } => {
                disp.validate()?;
                out.push(0x48);
                out.push(0x81);
                push_spill_modrm_disp(out, 7, disp);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::TestSelf(r) => {
                out.push(rex_byte(true, r.is_ext(), false, r.is_ext()));
                out.push(0x85);
                out.push(0xc0 | (r.low3() << 3) | r.low3());
            }
            Self::IncReg(r) => {
                out.push(rex_byte(true, false, false, r.is_ext()));
                out.push(0xff);
                out.push(0xc0 | r.low3());
            }
            Self::SetccAl(cc) => {
                out.push(0x0f);
                out.push(cc.setcc_op2());
                out.push(0xc0);
            }
            Self::MovzxAl { dst } => {
                if dst.is_ext() {
                    out.push(0x44);
                }
                out.push(0x0f);
                out.push(0xb6);
                out.push(0xc0 | (dst.low3() << 3));
            }
            Self::LoadSpill { dst, disp8 } => {
                if disp8 == 0 || disp8 > 127 {
                    return Err(X86EncodeError::InvalidSpillDisp8 { disp8 });
                }
                out.push(rex_byte(true, dst.is_ext(), false, false));
                out.push(0x8b);
                out.push(0x45 | (dst.low3() << 3));
                out.push(0u8.wrapping_sub(disp8));
            }
            Self::StoreSpill { disp8, src } => {
                if disp8 == 0 || disp8 > 127 {
                    return Err(X86EncodeError::InvalidSpillDisp8 { disp8 });
                }
                out.push(rex_byte(true, src.is_ext(), false, false));
                out.push(0x89);
                out.push(0x45 | (src.low3() << 3));
                out.push(0u8.wrapping_sub(disp8));
            }
            Self::LoadSpillNeg128 { dst } => {
                out.push(rex_byte(true, dst.is_ext(), false, false));
                out.push(0x8b);
                out.push(0x45 | (dst.low3() << 3));
                out.push(0x80);
            }
            Self::StoreSpillNeg128 { src } => {
                out.push(rex_byte(true, src.is_ext(), false, false));
                out.push(0x89);
                out.push(0x45 | (src.low3() << 3));
                out.push(0x80);
            }
            Self::LoadSpill32 { dst, disp32 } => {
                if disp32 < 129 || !spill_offset_fits_i32_neg(disp32) {
                    return Err(X86EncodeError::InvalidSpillDisp32 { disp32 });
                }
                out.push(rex_byte(true, dst.is_ext(), false, false));
                out.push(0x8b);
                out.push(0x85 | (dst.low3() << 3));
                out.extend_from_slice(&0u32.wrapping_sub(disp32).to_le_bytes());
            }
            Self::StoreSpill32 { disp32, src } => {
                if disp32 < 129 || !spill_offset_fits_i32_neg(disp32) {
                    return Err(X86EncodeError::InvalidSpillDisp32 { disp32 });
                }
                out.push(rex_byte(true, src.is_ext(), false, false));
                out.push(0x89);
                out.push(0x85 | (src.low3() << 3));
                out.extend_from_slice(&0u32.wrapping_sub(disp32).to_le_bytes());
            }
            Self::LoadMemIdx { dst, base, idx } => {
                validate_sib_idx(idx)?;
                out.push(rex_byte(true, dst.is_ext(), idx.is_ext(), base.is_ext()));
                out.push(0x8b);
                push_sib_tail(out, dst, base, idx);
            }
            Self::StoreMemIdx { base, idx, src } => {
                validate_sib_idx(idx)?;
                out.push(rex_byte(true, src.is_ext(), idx.is_ext(), base.is_ext()));
                out.push(0x89);
                push_sib_tail(out, src, base, idx);
            }
            Self::LoadMemIdxSubForcedRex {
                width,
                dst,
                base,
                idx,
            } => {
                validate_sib_idx(idx)?;
                out.push(rex_byte(false, dst.is_ext(), idx.is_ext(), base.is_ext()));
                match width {
                    SubWidth::U8 => out.extend_from_slice(&[0x0f, 0xb6]),
                    SubWidth::U16 => out.extend_from_slice(&[0x0f, 0xb7]),
                    SubWidth::U32 => out.push(0x8b),
                }
                push_sib_tail(out, dst, base, idx);
            }
            Self::StoreMemIdxSubForcedRex {
                width,
                base,
                idx,
                src,
            } => {
                validate_sib_idx(idx)?;
                match width {
                    SubWidth::U8 => {
                        out.push(rex_byte(false, src.is_ext(), idx.is_ext(), base.is_ext()));
                        out.push(0x88);
                    }
                    SubWidth::U16 => {
                        out.push(0x66);
                        out.push(rex_byte(false, src.is_ext(), idx.is_ext(), base.is_ext()));
                        out.push(0x89);
                    }
                    SubWidth::U32 => {
                        out.push(rex_byte(false, src.is_ext(), idx.is_ext(), base.is_ext()));
                        out.push(0x89);
                    }
                }
                push_sib_tail(out, src, base, idx);
            }
            Self::LoadMemIdxSubCompact {
                width,
                dst,
                base,
                idx,
            } => {
                validate_sib_idx(idx)?;
                push_opt_rex_low(out, dst.is_ext(), idx.is_ext(), base.is_ext(), false);
                match width {
                    SubWidth::U8 => out.extend_from_slice(&[0x0f, 0xb6]),
                    SubWidth::U16 => out.extend_from_slice(&[0x0f, 0xb7]),
                    SubWidth::U32 => out.push(0x8b),
                }
                push_sib_tail(out, dst, base, idx);
            }
            Self::StoreMemIdxSubCompact {
                width,
                base,
                idx,
                src,
            } => {
                validate_sib_idx(idx)?;
                match width {
                    SubWidth::U8 => {
                        let force = src.enc() >= 4;
                        push_opt_rex_low(out, src.is_ext(), idx.is_ext(), base.is_ext(), force);
                        out.push(0x88);
                    }
                    SubWidth::U16 => {
                        out.push(0x66);
                        push_opt_rex_low(out, src.is_ext(), idx.is_ext(), base.is_ext(), false);
                        out.push(0x89);
                    }
                    SubWidth::U32 => {
                        push_opt_rex_low(out, src.is_ext(), idx.is_ext(), base.is_ext(), false);
                        out.push(0x89);
                    }
                }
                push_sib_tail(out, src, base, idx);
            }
            Self::LoadMemDisp {
                width,
                dst,
                base,
                disp,
            } => {
                validate_disp_base(base, disp)?;
                match width {
                    MemWidth::U8 => {
                        push_opt_rex_low(out, dst.is_ext(), false, base.is_ext(), false);
                        out.extend_from_slice(&[0x0f, 0xb6]);
                    }
                    MemWidth::U16 => {
                        push_opt_rex_low(out, dst.is_ext(), false, base.is_ext(), false);
                        out.extend_from_slice(&[0x0f, 0xb7]);
                    }
                    MemWidth::U32 => {
                        push_opt_rex_low(out, dst.is_ext(), false, base.is_ext(), false);
                        out.push(0x8b);
                    }
                    MemWidth::U64 => {
                        out.push(rex_byte(true, dst.is_ext(), false, base.is_ext()));
                        out.push(0x8b);
                    }
                }
                push_disp_tail(out, dst.low3(), base, disp);
            }
            Self::StoreMemDisp {
                width,
                base,
                disp,
                src,
            } => {
                validate_disp_base(base, disp)?;
                match width {
                    MemWidth::U8 => {
                        let force = src.enc() >= 4;
                        push_opt_rex_low(out, src.is_ext(), false, base.is_ext(), force);
                        out.push(0x88);
                    }
                    MemWidth::U16 => {
                        out.push(0x66);
                        push_opt_rex_low(out, src.is_ext(), false, base.is_ext(), false);
                        out.push(0x89);
                    }
                    MemWidth::U32 => {
                        push_opt_rex_low(out, src.is_ext(), false, base.is_ext(), false);
                        out.push(0x89);
                    }
                    MemWidth::U64 => {
                        out.push(rex_byte(true, src.is_ext(), false, base.is_ext()));
                        out.push(0x89);
                    }
                }
                push_disp_tail(out, src.low3(), base, disp);
            }
            Self::Bswap16Reg(r) => {
                out.push(0x66);
                if r.is_ext() {
                    out.push(0x41);
                }
                out.push(0xc1);
                out.push(0xc0 | r.low3());
                out.push(0x08);
            }
            Self::Bswap32Reg(r) => {
                if r.is_ext() {
                    out.push(0x41);
                }
                out.push(0x0f);
                out.push(0xc8 | r.low3());
            }
            Self::Bswap64Reg(r) => {
                out.push(rex_byte(true, false, false, r.is_ext()));
                out.push(0x0f);
                out.push(0xc8 | r.low3());
            }
            Self::JccRel8 { cc, rel8 } => {
                out.push(cc.jcc_rel8_op());
                out.push(rel8 as u8);
            }
            Self::JmpRel8 { rel8 } => {
                out.push(0xeb);
                out.push(rel8 as u8);
            }
            Self::JccRel32 { cc, rel32 } => {
                out.push(0x0f);
                out.push(cc.jcc_op2());
                out.extend_from_slice(&rel32.to_le_bytes());
            }
            Self::JmpRel32 { rel32 } => {
                out.push(0xe9);
                out.extend_from_slice(&rel32.to_le_bytes());
            }
            Self::CallRel32 { rel32 } => {
                out.push(0xe8);
                out.extend_from_slice(&rel32.to_le_bytes());
            }
            Self::Ret => {
                out.push(0xc3);
            }
            Self::Int3 => {
                out.push(0xcc);
            }
        }
        Ok(())
    }

    /// Encode this single instruction to a fresh `Vec<u8>`.
    pub fn encode_to_vec(&self) -> Result<Vec<u8>, X86EncodeError> {
        let mut out = Vec::with_capacity(12);
        self.encode(&mut out)?;
        Ok(out)
    }

    /// Exact encoded byte length of a valid instruction (computed via `encode` so it can never drift).
    pub fn encoded_len(&self) -> Result<usize, X86EncodeError> {
        Ok(self.encode_to_vec()?.len())
    }

    /// Helper selecting the exact spill load variant for a `[rbp - off]` offset (`1..=i32::MAX`).
    pub fn load_spill_for_offset(dst: Gpr, off: u32) -> Result<Self, X86EncodeError> {
        if off == 0 {
            return Err(X86EncodeError::InvalidSpillOffset {
                off,
                reason: "spill offset must be >= 1",
            });
        }
        if off <= 127 {
            Ok(Self::LoadSpill {
                dst,
                disp8: off as u8,
            })
        } else if off == 128 {
            Ok(Self::LoadSpillNeg128 { dst })
        } else if spill_offset_fits_i32_neg(off) {
            Ok(Self::LoadSpill32 { dst, disp32: off })
        } else {
            Err(X86EncodeError::InvalidSpillOffset {
                off,
                reason: "spill offset negation exceeds signed i32 range",
            })
        }
    }

    /// Helper selecting the exact spill store variant for a `[rbp - off]` offset (`1..=i32::MAX`).
    pub fn store_spill_for_offset(off: u32, src: Gpr) -> Result<Self, X86EncodeError> {
        if off == 0 {
            return Err(X86EncodeError::InvalidSpillOffset {
                off,
                reason: "spill offset must be >= 1",
            });
        }
        if off <= 127 {
            Ok(Self::StoreSpill {
                disp8: off as u8,
                src,
            })
        } else if off == 128 {
            Ok(Self::StoreSpillNeg128 { src })
        } else if spill_offset_fits_i32_neg(off) {
            Ok(Self::StoreSpill32 { disp32: off, src })
        } else {
            Err(X86EncodeError::InvalidSpillOffset {
                off,
                reason: "spill offset negation exceeds signed i32 range",
            })
        }
    }
}

/// Common trait implemented by all raw-free typed x86-64/AVX2/AVX-512 instruction enums.
pub trait TypedX86Inst: Copy + Eq + fmt::Debug {
    type Error: From<X86EncodeError> + fmt::Display + fmt::Debug + PartialEq + Eq;

    /// Encode this instruction fail-closed into `out`.
    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Self::Error>;

    /// Encode this single instruction to a fresh `Vec<u8>`.
    fn encode_to_vec(&self) -> Result<Vec<u8>, Self::Error> {
        let mut out = Vec::with_capacity(12);
        self.encode(&mut out)?;
        Ok(out)
    }

    /// Exact encoded byte length of a valid instruction (computed via `encode` so it can never drift).
    fn encoded_len(&self) -> Result<usize, Self::Error> {
        Ok(self.encode_to_vec()?.len())
    }

    fn jcc_rel8(cc: CondCode, rel8: i8) -> Self;
    fn jcc_rel32(cc: CondCode, rel32: i32) -> Self;
    fn jmp_rel8(rel8: i8) -> Self;
    fn jmp_rel32(rel32: i32) -> Self;
    fn call_rel32(rel32: i32) -> Self;
}

impl TypedX86Inst for RegAllocInst {
    type Error = X86EncodeError;

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), X86EncodeError> {
        Self::encode(self, out)
    }
    fn jcc_rel8(cc: CondCode, rel8: i8) -> Self {
        Self::JccRel8 { cc, rel8 }
    }
    fn jcc_rel32(cc: CondCode, rel32: i32) -> Self {
        Self::JccRel32 { cc, rel32 }
    }
    fn jmp_rel8(rel8: i8) -> Self {
        Self::JmpRel8 { rel8 }
    }
    fn jmp_rel32(rel32: i32) -> Self {
        Self::JmpRel32 { rel32 }
    }
    fn call_rel32(rel32: i32) -> Self {
        Self::CallRel32 { rel32 }
    }
}

fn push_sib_tail_low3(out: &mut Vec<u8>, reg_low3: u8, base: Gpr, idx: Gpr) {
    let sib = (idx.low3() << 3) | base.low3();
    if base.low3() == 5 {
        out.push(0x44 | ((reg_low3 & 7) << 3));
        out.push(sib);
        out.push(0x00);
    } else {
        out.push(0x04 | ((reg_low3 & 7) << 3));
        out.push(sib);
    }
}

fn push_sib_tail_scaled(out: &mut Vec<u8>, reg_low3: u8, base: Gpr, idx: Gpr, scale_bits: u8) {
    let sib = ((scale_bits & 3) << 6) | (idx.low3() << 3) | base.low3();
    if base.low3() == 5 {
        out.push(0x44 | ((reg_low3 & 7) << 3));
        out.push(sib);
        out.push(0x00);
    } else {
        out.push(0x04 | ((reg_low3 & 7) << 3));
        out.push(sib);
    }
}

fn validate_sib_disp(base: Gpr, idx: Gpr, disp: DispKind) -> Result<(), X86EncodeError> {
    validate_sib_idx(idx)?;
    if disp == DispKind::Zero && base.low3() == 5 {
        return Err(X86EncodeError::InvalidZeroDispForRbpOrR13 { base });
    }
    Ok(())
}

fn push_sib_disp_tail(out: &mut Vec<u8>, reg_low3: u8, base: Gpr, idx: Gpr, disp: DispKind) {
    let reg_bits = (reg_low3 & 7) << 3;
    let sib = (idx.low3() << 3) | base.low3();
    match disp {
        DispKind::Zero => {
            out.push(reg_bits | 4);
            out.push(sib);
        }
        DispKind::Disp8(d) => {
            out.push(0x44 | reg_bits);
            out.push(sib);
            out.push(d as u8);
        }
        DispKind::Disp32(d) => {
            out.push(0x84 | reg_bits);
            out.push(sib);
            out.extend_from_slice(&d.to_le_bytes());
        }
    }
}

struct VexSpec {
    r_ext: bool,
    x_ext: bool,
    b_ext: bool,
    map: u8,
    w: bool,
    vvvv: u8,
    l: bool,
    pp: u8,
}

fn push_vex(out: &mut Vec<u8>, spec: VexSpec) {
    let vvvv_inv = 0x0f - (spec.vvvv & 0x0f);
    let l_bit = if spec.l { 0x04 } else { 0x00 };
    let b2_low = (vvvv_inv << 3) | l_bit | (spec.pp & 0x03);
    if !spec.x_ext && !spec.b_ext && spec.map == 1 && !spec.w {
        out.push(0xc5);
        out.push((if spec.r_ext { 0x00 } else { 0x80 }) | b2_low);
    } else {
        let b1 = (if spec.r_ext { 0x00 } else { 0x80 })
            | (if spec.x_ext { 0x00 } else { 0x40 })
            | (if spec.b_ext { 0x00 } else { 0x20 })
            | (spec.map & 0x1f);
        let b2 = (if spec.w { 0x80 } else { 0x00 }) | b2_low;
        out.extend_from_slice(&[0xc4, b1, b2]);
    }
}

struct Evex512Spec {
    r_ext: bool,
    x_ext: bool,
    b_ext: bool,
    map: u8,
    w: bool,
    vvvv: u8,
    pp: u8,
    zeroing: bool,
    mask_reg: u8,
}

fn push_evex512(out: &mut Vec<u8>, spec: Evex512Spec) {
    let p0 = (if spec.r_ext { 0x00 } else { 0x80 })
        | (if spec.x_ext { 0x00 } else { 0x40 })
        | (if spec.b_ext { 0x00 } else { 0x20 })
        | 0x10
        | (spec.map & 0x03);
    let vvvv_inv = 0x0f - (spec.vvvv & 0x0f);
    let p1 = (if spec.w { 0x80 } else { 0x00 }) | (vvvv_inv << 3) | 0x04 | (spec.pp & 0x03);
    let p2 = (if spec.zeroing { 0x80 } else { 0x00 }) | 0x48 | (spec.mask_reg & 0x07);
    out.extend_from_slice(&[0x62, p0, p1, p2]);
}

/// Typed x86-64 instruction enum for the stack-slot baseline `StoreWorld` (`store_world_emit.rs`)
/// and NSSA-1.5 linked scalar call (`nssa_call_emit.rs`) emitters.
///
/// **NO `Raw(Vec<u8>)` variant exists.**
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StoreWorldTypedInst {
    /// Any of the 47 canonical [`RegAllocInst`] encodings.
    Base(RegAllocInst),
    /// 64-bit `movzx r64, al` (`REX.W 0F B6 ModRM(11, dst, 0)`), matching `X86_64StoreWorldSem` / `X86_64CallLinkSem`.
    MovzxAl64 { dst: Gpr },
    /// `REX.W` zero-extending indexed `u8`/`u16` load (`REX.W 0F B6/B7 SIB`).
    LoadMemIdxSubRexW {
        width: RexWSubWidth,
        dst: Gpr,
        base: Gpr,
        idx: Gpr,
    },
    /// 2-byte `xchg al, ah` (`86 E0`), used for 16-bit big-endian byte swap in baseline `StoreWorld`.
    XchgAlAh,
}

impl StoreWorldTypedInst {
    /// Single fail-closed machine-code encoder for [`StoreWorldTypedInst`].
    pub fn encode(&self, out: &mut Vec<u8>) -> Result<(), X86EncodeError> {
        match *self {
            Self::Base(inst) => inst.encode(out)?,
            Self::MovzxAl64 { dst } => {
                out.push(rex_byte(true, dst.is_ext(), false, false));
                out.extend_from_slice(&[0x0f, 0xb6, 0xc0 | (dst.low3() << 3)]);
            }
            Self::LoadMemIdxSubRexW {
                width,
                dst,
                base,
                idx,
            } => {
                validate_sib_idx(idx)?;
                out.push(rex_byte(true, dst.is_ext(), idx.is_ext(), base.is_ext()));
                match width {
                    RexWSubWidth::U8 => out.extend_from_slice(&[0x0f, 0xb6]),
                    RexWSubWidth::U16 => out.extend_from_slice(&[0x0f, 0xb7]),
                }
                push_sib_tail(out, dst, base, idx);
            }
            Self::XchgAlAh => {
                out.extend_from_slice(&[0x86, 0xe0]);
            }
        }
        Ok(())
    }

    pub fn encode_to_vec(&self) -> Result<Vec<u8>, X86EncodeError> {
        TypedX86Inst::encode_to_vec(self)
    }
}

impl TypedX86Inst for StoreWorldTypedInst {
    type Error = X86EncodeError;

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), X86EncodeError> {
        Self::encode(self, out)
    }
    fn jcc_rel8(cc: CondCode, rel8: i8) -> Self {
        Self::Base(RegAllocInst::JccRel8 { cc, rel8 })
    }
    fn jcc_rel32(cc: CondCode, rel32: i32) -> Self {
        Self::Base(RegAllocInst::JccRel32 { cc, rel32 })
    }
    fn jmp_rel8(rel8: i8) -> Self {
        Self::Base(RegAllocInst::JmpRel8 { rel8 })
    }
    fn jmp_rel32(rel32: i32) -> Self {
        Self::Base(RegAllocInst::JmpRel32 { rel32 })
    }
    fn call_rel32(rel32: i32) -> Self {
        Self::Base(RegAllocInst::CallRel32 { rel32 })
    }
}

/// Typed x86-64 + AVX2 VEX-256 instruction enum for the superoptimizing backend (`store_world_superopt.rs`).
///
/// **NO `Raw(Vec<u8>)` variant exists.** Covers every compact scalar rewrite and 256-bit AVX2 VEX
/// encoding matching `X86_64RegAllocSuperoptSem.SuperoptInst`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SuperoptTypedInst {
    /// Any of the 47 canonical [`RegAllocInst`] encodings.
    Base(RegAllocInst),
    /// 2–3 byte `mov dst32, src32` zero-extending to 64 bits (`SuperoptInst.mov32ZextRR`).
    Mov32ZextRR { dst: Gpr, src: Gpr },
    /// 3-operand 64-bit `imul dst, src, imm8` (`SuperoptInst.imulRRI8`).
    ImulRRI8 { dst: Gpr, src: Gpr, imm8: i8 },
    /// 3-operand 64-bit `imul dst, src, imm32` (`SuperoptInst.imulRRI32`).
    ImulRRI32 { dst: Gpr, src: Gpr, imm32: i32 },
    /// 3-operand 32-bit `imul dst32, src32, imm8` zero-extending to 64 bits.
    Imul32RRI8 { dst: Gpr, src: Gpr, imm8: i8 },
    /// 3-operand 32-bit `imul dst32, src32, imm32` zero-extending to 64 bits.
    Imul32RRI32 { dst: Gpr, src: Gpr, imm32: i32 },
    /// 32-bit GPR binary ALU op (`add/sub/and/or/xor dst32, src32`), zero-extending to 64 bits.
    Alu32RR { op: AluOp, dst: Gpr, src: Gpr },
    /// 32-bit GPR immediate ALU op (`imm8`), zero-extending to 64 bits.
    Alu32RI8 { op: AluOp, dst: Gpr, imm8: i8 },
    /// 32-bit GPR immediate ALU op (`imm32`), zero-extending to 64 bits.
    Alu32RI32 { op: AluOp, dst: Gpr, imm32: i32 },
    /// 64-bit `rol r64, 1` (`REX.W D1 /0`).
    Rol64One(Gpr),
    /// 64-bit `ror r64, 1` (`REX.W D1 /1`).
    Ror64One(Gpr),
    /// 64-bit `rol r64, imm8` (`REX.W C1 /0 imm8`, rejects `shamt > 63`).
    Rol64Imm8 { dst: Gpr, shamt: u8 },
    /// 64-bit `rol r64, cl` (`REX.W D3 /0`).
    Rol64Cl(Gpr),
    /// 32-bit `rol r32, 1` (`[optREX] D1 /0`), zero-extending to 64 bits.
    Rol32One(Gpr),
    /// 32-bit `ror r32, 1` (`[optREX] D1 /1`), zero-extending to 64 bits.
    Ror32One(Gpr),
    /// 32-bit `rol r32, imm8` (`[optREX] C1 /0 imm8`, rejects `shamt > 31`), zero-extending to 64 bits.
    Rol32Imm8 { dst: Gpr, shamt: u8 },
    /// 64-bit two's-complement negate `neg r64` (`REX.W F7 /3`).
    Neg64(Gpr),
    /// 3-operand `lea dst, [base + disp]` (`SuperoptInst.leaDisp`).
    LeaDisp { dst: Gpr, base: Gpr, disp: DispKind },
    /// 3-operand `lea dst, [base + idx + disp]`.
    LeaIdxDisp {
        dst: Gpr,
        base: Gpr,
        idx: Gpr,
        disp: DispKind,
    },
    /// Indexed+displacement `[base + idx + disp]` load with compact optional REX.
    LoadMemIdxDisp {
        width: MemWidth,
        dst: Gpr,
        base: Gpr,
        idx: Gpr,
        disp: DispKind,
    },
    /// Indexed+displacement `[base + idx + disp]` store with compact optional REX.
    StoreMemIdxDisp {
        width: MemWidth,
        base: Gpr,
        idx: Gpr,
        disp: DispKind,
        src: Gpr,
    },
    /// 256-bit `vmovdqu ymm, [base + disp]` (`SuperoptInst.vmovdquLoad`).
    VmovdquLoad { dst: Ymm, base: Gpr, disp: DispKind },
    /// 256-bit `vmovdqu ymm, [base + idx]` (`SuperoptInst.vmovdquLoadIdx`).
    VmovdquLoadIdx { dst: Ymm, base: Gpr, idx: Gpr },
    /// 256-bit `vmovdqu [base + disp], ymm` (`SuperoptInst.vmovdquStore`).
    VmovdquStore { base: Gpr, disp: DispKind, src: Ymm },
    /// 256-bit `vmovdqu [base + idx], ymm` (`SuperoptInst.vmovdquStoreIdx`).
    VmovdquStoreIdx { base: Gpr, idx: Gpr, src: Ymm },
    /// 256-bit `vpaddd dst, src1, src2` (`SuperoptInst.vpaddd`).
    Vpaddd { dst: Ymm, src1: Ymm, src2: Ymm },
    /// 256-bit `vpxor dst, src1, src2` (`SuperoptInst.vpxor`).
    Vpxor { dst: Ymm, src1: Ymm, src2: Ymm },
    /// `vzeroupper` (`C5 F8 77`, `SuperoptInst.vzeroupper`).
    Vzeroupper,
}

impl SuperoptTypedInst {
    /// Single fail-closed machine-code encoder for [`SuperoptTypedInst`].
    pub fn encode(&self, out: &mut Vec<u8>) -> Result<(), X86ExtEncodeError> {
        match *self {
            Self::Base(inst) => inst.encode(out)?,
            Self::Mov32ZextRR { dst, src } => {
                push_opt_rex_low(out, src.is_ext(), false, dst.is_ext(), false);
                out.push(0x89);
                out.push(0xc0 | (src.low3() << 3) | dst.low3());
            }
            Self::ImulRRI8 { dst, src, imm8 } => {
                out.push(rex_byte(true, dst.is_ext(), false, src.is_ext()));
                out.extend_from_slice(&[0x6b, 0xc0 | (dst.low3() << 3) | src.low3(), imm8 as u8]);
            }
            Self::ImulRRI32 { dst, src, imm32 } => {
                out.push(rex_byte(true, dst.is_ext(), false, src.is_ext()));
                out.extend_from_slice(&[0x69, 0xc0 | (dst.low3() << 3) | src.low3()]);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::Imul32RRI8 { dst, src, imm8 } => {
                push_opt_rex_low(out, dst.is_ext(), false, src.is_ext(), false);
                out.extend_from_slice(&[0x6b, 0xc0 | (dst.low3() << 3) | src.low3(), imm8 as u8]);
            }
            Self::Imul32RRI32 { dst, src, imm32 } => {
                push_opt_rex_low(out, dst.is_ext(), false, src.is_ext(), false);
                out.extend_from_slice(&[0x69, 0xc0 | (dst.low3() << 3) | src.low3()]);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::Alu32RR { op, dst, src } => {
                push_opt_rex_low(out, src.is_ext(), false, dst.is_ext(), false);
                out.push(op.rr_opcode());
                out.push(0xc0 | (src.low3() << 3) | dst.low3());
            }
            Self::Alu32RI8 { op, dst, imm8 } => {
                push_opt_rex_low(out, false, false, dst.is_ext(), false);
                out.push(0x83);
                out.push(0xc0 | (op.ri_subop() << 3) | dst.low3());
                out.push(imm8 as u8);
            }
            Self::Alu32RI32 { op, dst, imm32 } => {
                push_opt_rex_low(out, false, false, dst.is_ext(), false);
                out.push(0x81);
                out.push(0xc0 | (op.ri_subop() << 3) | dst.low3());
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::Rol64One(dst) => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.extend_from_slice(&[0xd1, 0xc0 | dst.low3()]);
            }
            Self::Ror64One(dst) => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.extend_from_slice(&[0xd1, 0xc8 | dst.low3()]);
            }
            Self::Rol64Imm8 { dst, shamt } => {
                if shamt > 63 {
                    return Err(X86ExtEncodeError::InvalidRotateAmount { shamt, width: 64 });
                }
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.extend_from_slice(&[0xc1, 0xc0 | dst.low3(), shamt]);
            }
            Self::Rol64Cl(dst) => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.extend_from_slice(&[0xd3, 0xc0 | dst.low3()]);
            }
            Self::Rol32One(dst) => {
                push_opt_rex_low(out, false, false, dst.is_ext(), false);
                out.extend_from_slice(&[0xd1, 0xc0 | dst.low3()]);
            }
            Self::Ror32One(dst) => {
                push_opt_rex_low(out, false, false, dst.is_ext(), false);
                out.extend_from_slice(&[0xd1, 0xc8 | dst.low3()]);
            }
            Self::Rol32Imm8 { dst, shamt } => {
                if shamt > 31 {
                    return Err(X86ExtEncodeError::InvalidRotateAmount { shamt, width: 32 });
                }
                push_opt_rex_low(out, false, false, dst.is_ext(), false);
                out.extend_from_slice(&[0xc1, 0xc0 | dst.low3(), shamt]);
            }
            Self::Neg64(r) => {
                out.push(rex_byte(true, false, false, r.is_ext()));
                out.extend_from_slice(&[0xf7, 0xd8 | r.low3()]);
            }
            Self::LeaDisp { dst, base, disp } => {
                validate_disp_base(base, disp)?;
                out.push(rex_byte(true, dst.is_ext(), false, base.is_ext()));
                out.push(0x8d);
                push_disp_tail(out, dst.low3(), base, disp);
            }
            Self::LeaIdxDisp {
                dst,
                base,
                idx,
                disp,
            } => {
                validate_sib_disp(base, idx, disp)?;
                out.push(rex_byte(true, dst.is_ext(), idx.is_ext(), base.is_ext()));
                out.push(0x8d);
                push_sib_disp_tail(out, dst.low3(), base, idx, disp);
            }
            Self::LoadMemIdxDisp {
                width,
                dst,
                base,
                idx,
                disp,
            } => {
                validate_sib_disp(base, idx, disp)?;
                match width {
                    MemWidth::U8 => {
                        push_opt_rex_low(out, dst.is_ext(), idx.is_ext(), base.is_ext(), false);
                        out.extend_from_slice(&[0x0f, 0xb6]);
                    }
                    MemWidth::U16 => {
                        push_opt_rex_low(out, dst.is_ext(), idx.is_ext(), base.is_ext(), false);
                        out.extend_from_slice(&[0x0f, 0xb7]);
                    }
                    MemWidth::U32 => {
                        push_opt_rex_low(out, dst.is_ext(), idx.is_ext(), base.is_ext(), false);
                        out.push(0x8b);
                    }
                    MemWidth::U64 => {
                        out.push(rex_byte(true, dst.is_ext(), idx.is_ext(), base.is_ext()));
                        out.push(0x8b);
                    }
                }
                push_sib_disp_tail(out, dst.low3(), base, idx, disp);
            }
            Self::StoreMemIdxDisp {
                width,
                base,
                idx,
                disp,
                src,
            } => {
                validate_sib_disp(base, idx, disp)?;
                match width {
                    MemWidth::U8 => {
                        let force = src.enc() >= 4;
                        push_opt_rex_low(out, src.is_ext(), idx.is_ext(), base.is_ext(), force);
                        out.push(0x88);
                    }
                    MemWidth::U16 => {
                        out.push(0x66);
                        push_opt_rex_low(out, src.is_ext(), idx.is_ext(), base.is_ext(), false);
                        out.push(0x89);
                    }
                    MemWidth::U32 => {
                        push_opt_rex_low(out, src.is_ext(), idx.is_ext(), base.is_ext(), false);
                        out.push(0x89);
                    }
                    MemWidth::U64 => {
                        out.push(rex_byte(true, src.is_ext(), idx.is_ext(), base.is_ext()));
                        out.push(0x89);
                    }
                }
                push_sib_disp_tail(out, src.low3(), base, idx, disp);
            }
            Self::VmovdquLoad { dst, base, disp } => {
                validate_disp_base(base, disp)?;
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: base.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: 0,
                        l: true,
                        pp: 0x02,
                    },
                );
                out.push(0x6f);
                push_disp_tail(out, dst.low3(), base, disp);
            }
            Self::VmovdquLoadIdx { dst, base, idx } => {
                validate_sib_idx(idx)?;
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: idx.is_ext(),
                        b_ext: base.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: 0,
                        l: true,
                        pp: 0x02,
                    },
                );
                out.push(0x6f);
                push_sib_tail_low3(out, dst.low3(), base, idx);
            }
            Self::VmovdquStore { base, disp, src } => {
                validate_disp_base(base, disp)?;
                push_vex(
                    out,
                    VexSpec {
                        r_ext: src.is_ext(),
                        x_ext: false,
                        b_ext: base.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: 0,
                        l: true,
                        pp: 0x02,
                    },
                );
                out.push(0x7f);
                push_disp_tail(out, src.low3(), base, disp);
            }
            Self::VmovdquStoreIdx { base, idx, src } => {
                validate_sib_idx(idx)?;
                push_vex(
                    out,
                    VexSpec {
                        r_ext: src.is_ext(),
                        x_ext: idx.is_ext(),
                        b_ext: base.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: 0,
                        l: true,
                        pp: 0x02,
                    },
                );
                out.push(0x7f);
                push_sib_tail_low3(out, src.low3(), base, idx);
            }
            Self::Vpaddd { dst, src1, src2 } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: src1.enc(),
                        l: true,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0xfe, 0xc0 | (dst.low3() << 3) | src2.low3()]);
            }
            Self::Vpxor { dst, src1, src2 } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: src1.enc(),
                        l: true,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0xef, 0xc0 | (dst.low3() << 3) | src2.low3()]);
            }
            Self::Vzeroupper => {
                out.extend_from_slice(&[0xc5, 0xf8, 0x77]);
            }
        }
        Ok(())
    }

    pub fn encode_to_vec(&self) -> Result<Vec<u8>, X86ExtEncodeError> {
        TypedX86Inst::encode_to_vec(self)
    }
}

impl TypedX86Inst for SuperoptTypedInst {
    type Error = X86ExtEncodeError;

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), X86ExtEncodeError> {
        Self::encode(self, out)
    }
    fn jcc_rel8(cc: CondCode, rel8: i8) -> Self {
        Self::Base(RegAllocInst::JccRel8 { cc, rel8 })
    }
    fn jcc_rel32(cc: CondCode, rel32: i32) -> Self {
        Self::Base(RegAllocInst::JccRel32 { cc, rel32 })
    }
    fn jmp_rel8(rel8: i8) -> Self {
        Self::Base(RegAllocInst::JmpRel8 { rel8 })
    }
    fn jmp_rel32(rel32: i32) -> Self {
        Self::Base(RegAllocInst::JmpRel32 { rel32 })
    }
    fn call_rel32(rel32: i32) -> Self {
        Self::Base(RegAllocInst::CallRel32 { rel32 })
    }
}

/// Typed x86-64 + AVX2 + AVX-512BW + BMI1/BMI2 instruction enum for `avx2_emit.rs` and
/// `literal_find_avx2.rs`.
///
/// **NO `Raw(Vec<u8>)` variant exists.** Replaces all 4 static machine-code byte templates with
/// structured symbolic instruction streams resolved via [`TypedAsmProgram`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Avx2TypedInst {
    /// Any [`SuperoptTypedInst`] (including all 47 [`RegAllocInst`] base forms).
    Superopt(SuperoptTypedInst),
    /// 64-bit `dec r64` (`REX.W FF /1`).
    DecReg(Gpr),
    /// 32-bit `not r32` (`[optREX] F7 /2`), zero-extending to 64 bits.
    Not32(Gpr),
    /// 32-bit `popcnt dst32, src32` (`F3 [optREX] 0F B8 /r`).
    Popcnt32 { dst: Gpr, src: Gpr },
    /// 64-bit `popcnt dst64, src64` (`F3 REX.W 0F B8 /r`).
    Popcnt64 { dst: Gpr, src: Gpr },
    /// 64-bit `tzcnt dst64, src64` (`F3 REX.W 0F BC /r`).
    Tzcnt64 { dst: Gpr, src: Gpr },
    /// 8-bit `cmp r8, imm8` (`[optREX] 80 /7 ib`).
    Cmp8RI8 { lhs: Gpr, imm8: u8 },
    /// 8-bit `setcc r8` (`[optREX] 0F 9x /0`).
    SetccReg8 { cc: CondCode, dst: Gpr },
    /// 64-bit scaled store `mov [base + idx*8], src` (`REX.W 89 SIB(scale=8)`).
    StoreMemIdxScale8 { base: Gpr, idx: Gpr, src: Gpr },
    /// 1-byte NOP (`90`).
    Nop1,
    /// 4-byte multi-byte NOP (`0F 1F 40 00`).
    Nop4,
    /// 8-byte multi-byte NOP (`0F 1F 84 00 00 00 00 00`).
    Nop8,
    /// BMI1 64-bit `blsr dst, src` (VEX.LZ.0F38.W1 `F3 /1`).
    Blsr64 { dst: Gpr, src: Gpr },
    /// BMI2 64-bit `shrx dst, src, count` (VEX.LZ.F2.0F38.W1 `F7 /r`).
    Shrx64 { dst: Gpr, src: Gpr, count: Gpr },
    /// `vmovd xmm, r32` (VEX.128.66.0F.W0 `6E /r`).
    VmovdFromGpr32 { dst: Xmm, src: Gpr },
    /// `vmovq xmm, r64` (VEX.128.66.0F.W1 `6E /r`).
    VmovqFromGpr64 { dst: Xmm, src: Gpr },
    /// `vpbroadcastb ymm, xmm` (VEX.256.66.0F38.W0 `78 /r`).
    VpbroadcastbYmm { dst: Ymm, src: Xmm },
    /// `vpunpcklqdq xmm, xmm, xmm` (VEX.128.66.0F.W0 `6C /r`).
    VpunpcklqdqXmm { dst: Xmm, src1: Xmm, src2: Xmm },
    /// `vinserti128 ymm, ymm, xmm, imm8` (VEX.256.66.0F3A.W0 `38 /r ib`, rejects `imm8 > 1`).
    Vinserti128 {
        dst: Ymm,
        src1: Ymm,
        src2: Xmm,
        imm8: u8,
    },
    /// `vpxor xmm, xmm, xmm` (VEX.128.66.0F.W0 `EF /r`).
    VpxorXmm { dst: Xmm, src1: Xmm, src2: Xmm },
    /// `vpsrlw ymm, ymm, imm8` (VEX.256.66.0F `71 /2 ib`).
    VpsrlwYmmImm8 { dst: Ymm, src: Ymm, imm8: u8 },
    /// `vpand ymm, ymm, ymm` (VEX.256.66.0F `DB /r`).
    VpandYmm { dst: Ymm, src1: Ymm, src2: Ymm },
    /// `vpshufb ymm, ymm, ymm` (VEX.256.66.0F38 `00 /r`).
    VpshufbYmm { dst: Ymm, src1: Ymm, src2: Ymm },
    /// `vpcmpeqb ymm, ymm, ymm` (VEX.256.66.0F `74 /r`).
    VpcmpeqbYmm { dst: Ymm, src1: Ymm, src2: Ymm },
    /// `vpmovmskb r32, ymm` (VEX.256.66.0F `D7 /r`).
    VpmovmskbYmm { dst: Gpr, src: Ymm },
    /// `kmovq r64, k` (VEX.L0.F2.0F.W1 `93 /r`).
    KmovqToGpr { dst: Gpr, src: Opmask },
    /// `kmovq k, r64` (VEX.L0.F2.0F.W1 `92 /r`).
    KmovqFromGpr { dst: Opmask, src: Gpr },
    /// `vpbroadcastb zmm, r32` (EVEX.512.66.0F38.W0 `7A /r`).
    VpbroadcastbZmmFromGpr { dst: Zmm, src: Gpr },
    /// `vshufi64x2 zmm, zmm, zmm, imm8` (EVEX.512.66.0F3A.W1 `43 /r ib`).
    Vshufi64x2Zmm {
        dst: Zmm,
        src1: Zmm,
        src2: Zmm,
        imm8: u8,
    },
    /// `vmovdqu8 zmm [{k}{z}], [base + idx]` (EVEX.512.F2.0F.W0 `6F /r`).
    Vmovdqu8ZmmLoadIdx {
        dst: Zmm,
        base: Gpr,
        idx: Gpr,
        mask: Option<(Opmask, bool)>,
    },
    /// `vpsrlw zmm, zmm, imm8` (EVEX.512.66.0F.W0 `71 /2 ib`).
    VpsrlwZmmImm8 { dst: Zmm, src: Zmm, imm8: u8 },
    /// `vpandq zmm, zmm, zmm` (EVEX.512.66.0F.W1 `DB /r`).
    VpandqZmm { dst: Zmm, src1: Zmm, src2: Zmm },
    /// `vpshufb zmm, zmm, zmm` (EVEX.512.66.0F38.W0 `00 /r`).
    VpshufbZmm { dst: Zmm, src1: Zmm, src2: Zmm },
    /// `vptestmb k [{k2}], zmm, zmm` (EVEX.512.66.0F38.W0 `26 /r`).
    VptestmbZmm {
        dst: Opmask,
        src1: Zmm,
        src2: Zmm,
        mask: Option<Opmask>,
    },
    /// `vpcmpeqb k [{k2}], zmm, zmm` (EVEX.512.66.0F.W0 `74 /r`).
    VpcmpeqbZmm {
        dst: Opmask,
        src1: Zmm,
        src2: Zmm,
        mask: Option<Opmask>,
    },
}

impl Avx2TypedInst {
    /// Convenience constructor wrapping any [`RegAllocInst`].
    pub const fn base(inst: RegAllocInst) -> Self {
        Self::Superopt(SuperoptTypedInst::Base(inst))
    }

    /// Single fail-closed machine-code encoder for [`Avx2TypedInst`].
    pub fn encode(&self, out: &mut Vec<u8>) -> Result<(), X86ExtEncodeError> {
        match *self {
            Self::Superopt(inst) => inst.encode(out)?,
            Self::DecReg(r) => {
                out.push(rex_byte(true, false, false, r.is_ext()));
                out.extend_from_slice(&[0xff, 0xc8 | r.low3()]);
            }
            Self::Not32(r) => {
                push_opt_rex_low(out, false, false, r.is_ext(), false);
                out.extend_from_slice(&[0xf7, 0xd0 | r.low3()]);
            }
            Self::Popcnt32 { dst, src } => {
                out.push(0xf3);
                push_opt_rex_low(out, dst.is_ext(), false, src.is_ext(), false);
                out.extend_from_slice(&[0x0f, 0xb8, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::Popcnt64 { dst, src } => {
                out.push(0xf3);
                out.push(rex_byte(true, dst.is_ext(), false, src.is_ext()));
                out.extend_from_slice(&[0x0f, 0xb8, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::Tzcnt64 { dst, src } => {
                out.push(0xf3);
                out.push(rex_byte(true, dst.is_ext(), false, src.is_ext()));
                out.extend_from_slice(&[0x0f, 0xbc, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::Cmp8RI8 { lhs, imm8 } => {
                push_opt_rex_low(out, false, false, lhs.is_ext(), lhs.enc() >= 4);
                out.extend_from_slice(&[0x80, 0xf8 | lhs.low3(), imm8]);
            }
            Self::SetccReg8 { cc, dst } => {
                push_opt_rex_low(out, false, false, dst.is_ext(), dst.enc() >= 4);
                out.extend_from_slice(&[0x0f, cc.setcc_op2(), 0xc0 | dst.low3()]);
            }
            Self::StoreMemIdxScale8 { base, idx, src } => {
                validate_sib_idx(idx)?;
                out.push(rex_byte(true, src.is_ext(), idx.is_ext(), base.is_ext()));
                out.push(0x89);
                push_sib_tail_scaled(out, src.low3(), base, idx, 3);
            }
            Self::Nop1 => out.push(0x90),
            Self::Nop4 => out.extend_from_slice(&[0x0f, 0x1f, 0x40, 0x00]),
            Self::Nop8 => {
                out.extend_from_slice(&[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]);
            }
            Self::Blsr64 { dst, src } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: false,
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 2,
                        w: true,
                        vvvv: dst.enc(),
                        l: false,
                        pp: 0x00,
                    },
                );
                out.extend_from_slice(&[0xf3, 0xc8 | src.low3()]);
            }
            Self::Shrx64 { dst, src, count } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 2,
                        w: true,
                        vvvv: count.enc(),
                        l: false,
                        pp: 0x03,
                    },
                );
                out.extend_from_slice(&[0xf7, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::VmovdFromGpr32 { dst, src } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: 0,
                        l: false,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0x6e, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::VmovqFromGpr64 { dst, src } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 1,
                        w: true,
                        vvvv: 0,
                        l: false,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0x6e, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::VpbroadcastbYmm { dst, src } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 2,
                        w: false,
                        vvvv: 0,
                        l: true,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0x78, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::VpunpcklqdqXmm { dst, src1, src2 } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: src1.enc(),
                        l: false,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0x6c, 0xc0 | (dst.low3() << 3) | src2.low3()]);
            }
            Self::Vinserti128 {
                dst,
                src1,
                src2,
                imm8,
            } => {
                if imm8 > 1 {
                    return Err(X86ExtEncodeError::InvalidLaneSelectImm { imm8 });
                }
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 3,
                        w: false,
                        vvvv: src1.enc(),
                        l: true,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0x38, 0xc0 | (dst.low3() << 3) | src2.low3(), imm8]);
            }
            Self::VpxorXmm { dst, src1, src2 } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: src1.enc(),
                        l: false,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0xef, 0xc0 | (dst.low3() << 3) | src2.low3()]);
            }
            Self::VpsrlwYmmImm8 { dst, src, imm8 } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: false,
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: dst.enc(),
                        l: true,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0x71, 0xd0 | src.low3(), imm8]);
            }
            Self::VpandYmm { dst, src1, src2 } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: src1.enc(),
                        l: true,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0xdb, 0xc0 | (dst.low3() << 3) | src2.low3()]);
            }
            Self::VpshufbYmm { dst, src1, src2 } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 2,
                        w: false,
                        vvvv: src1.enc(),
                        l: true,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0x00, 0xc0 | (dst.low3() << 3) | src2.low3()]);
            }
            Self::VpcmpeqbYmm { dst, src1, src2 } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: src1.enc(),
                        l: true,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0x74, 0xc0 | (dst.low3() << 3) | src2.low3()]);
            }
            Self::VpmovmskbYmm { dst, src } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: 0,
                        l: true,
                        pp: 0x01,
                    },
                );
                out.extend_from_slice(&[0xd7, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::KmovqToGpr { dst, src } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: false,
                        map: 1,
                        w: true,
                        vvvv: 0,
                        l: false,
                        pp: 0x03,
                    },
                );
                out.extend_from_slice(&[0x93, 0xc0 | (dst.low3() << 3) | src.enc()]);
            }
            Self::KmovqFromGpr { dst, src } => {
                push_vex(
                    out,
                    VexSpec {
                        r_ext: false,
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 1,
                        w: true,
                        vvvv: 0,
                        l: false,
                        pp: 0x03,
                    },
                );
                out.extend_from_slice(&[0x92, 0xc0 | (dst.enc() << 3) | src.low3()]);
            }
            Self::VpbroadcastbZmmFromGpr { dst, src } => {
                push_evex512(
                    out,
                    Evex512Spec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 2,
                        w: false,
                        vvvv: 0,
                        pp: 0x01,
                        zeroing: false,
                        mask_reg: 0,
                    },
                );
                out.extend_from_slice(&[0x7a, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::Vshufi64x2Zmm {
                dst,
                src1,
                src2,
                imm8,
            } => {
                push_evex512(
                    out,
                    Evex512Spec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 3,
                        w: true,
                        vvvv: src1.enc(),
                        pp: 0x01,
                        zeroing: false,
                        mask_reg: 0,
                    },
                );
                out.extend_from_slice(&[0x43, 0xc0 | (dst.low3() << 3) | src2.low3(), imm8]);
            }
            Self::Vmovdqu8ZmmLoadIdx {
                dst,
                base,
                idx,
                mask,
            } => {
                validate_sib_idx(idx)?;
                let (mask_reg, zeroing) = match mask {
                    None => (0, false),
                    Some((Opmask::K0, true)) => return Err(X86ExtEncodeError::InvalidZeroingMaskK0),
                    Some((k, z)) => (k.enc(), z),
                };
                push_evex512(
                    out,
                    Evex512Spec {
                        r_ext: dst.is_ext(),
                        x_ext: idx.is_ext(),
                        b_ext: base.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: 0,
                        pp: 0x03,
                        zeroing,
                        mask_reg,
                    },
                );
                out.push(0x6f);
                push_sib_tail_low3(out, dst.low3(), base, idx);
            }
            Self::VpsrlwZmmImm8 { dst, src, imm8 } => {
                push_evex512(
                    out,
                    Evex512Spec {
                        r_ext: false,
                        x_ext: false,
                        b_ext: src.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: dst.enc(),
                        pp: 0x01,
                        zeroing: false,
                        mask_reg: 0,
                    },
                );
                out.extend_from_slice(&[0x71, 0xd0 | src.low3(), imm8]);
            }
            Self::VpandqZmm { dst, src1, src2 } => {
                push_evex512(
                    out,
                    Evex512Spec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 1,
                        w: true,
                        vvvv: src1.enc(),
                        pp: 0x01,
                        zeroing: false,
                        mask_reg: 0,
                    },
                );
                out.extend_from_slice(&[0xdb, 0xc0 | (dst.low3() << 3) | src2.low3()]);
            }
            Self::VpshufbZmm { dst, src1, src2 } => {
                push_evex512(
                    out,
                    Evex512Spec {
                        r_ext: dst.is_ext(),
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 2,
                        w: false,
                        vvvv: src1.enc(),
                        pp: 0x01,
                        zeroing: false,
                        mask_reg: 0,
                    },
                );
                out.extend_from_slice(&[0x00, 0xc0 | (dst.low3() << 3) | src2.low3()]);
            }
            Self::VptestmbZmm {
                dst,
                src1,
                src2,
                mask,
            } => {
                push_evex512(
                    out,
                    Evex512Spec {
                        r_ext: false,
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 2,
                        w: false,
                        vvvv: src1.enc(),
                        pp: 0x01,
                        zeroing: false,
                        mask_reg: mask.map_or(0, Opmask::enc),
                    },
                );
                out.extend_from_slice(&[0x26, 0xc0 | (dst.enc() << 3) | src2.low3()]);
            }
            Self::VpcmpeqbZmm {
                dst,
                src1,
                src2,
                mask,
            } => {
                push_evex512(
                    out,
                    Evex512Spec {
                        r_ext: false,
                        x_ext: false,
                        b_ext: src2.is_ext(),
                        map: 1,
                        w: false,
                        vvvv: src1.enc(),
                        pp: 0x01,
                        zeroing: false,
                        mask_reg: mask.map_or(0, Opmask::enc),
                    },
                );
                out.extend_from_slice(&[0x74, 0xc0 | (dst.enc() << 3) | src2.low3()]);
            }
        }
        Ok(())
    }

    pub fn encode_to_vec(&self) -> Result<Vec<u8>, X86ExtEncodeError> {
        TypedX86Inst::encode_to_vec(self)
    }
}

impl TypedX86Inst for Avx2TypedInst {
    type Error = X86ExtEncodeError;

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), X86ExtEncodeError> {
        Self::encode(self, out)
    }
    fn jcc_rel8(cc: CondCode, rel8: i8) -> Self {
        Self::base(RegAllocInst::JccRel8 { cc, rel8 })
    }
    fn jcc_rel32(cc: CondCode, rel32: i32) -> Self {
        Self::base(RegAllocInst::JccRel32 { cc, rel32 })
    }
    fn jmp_rel8(rel8: i8) -> Self {
        Self::base(RegAllocInst::JmpRel8 { rel8 })
    }
    fn jmp_rel32(rel32: i32) -> Self {
        Self::base(RegAllocInst::JmpRel32 { rel32 })
    }
    fn call_rel32(rel32: i32) -> Self {
        Self::base(RegAllocInst::CallRel32 { rel32 })
    }
}

/// Encode a slice of concrete typed instructions through their single `encode` function.
pub fn encode_typed_stream<I: TypedX86Inst>(insts: &[I]) -> Result<Vec<u8>, I::Error> {
    let mut out = Vec::with_capacity(insts.len().saturating_mul(4));
    for inst in insts {
        inst.encode(&mut out)?;
    }
    Ok(out)
}

/// Encode a slice of concrete [`RegAllocInst`] instructions through the single [`RegAllocInst::encode`].
pub fn encode_stream(insts: &[RegAllocInst]) -> Result<Vec<u8>, X86EncodeError> {
    encode_typed_stream(insts)
}

/// Pad `out` up to `target_len` using typed [`RegAllocInst::Int3`] instructions.
pub fn pad_int3_to(out: &mut Vec<u8>, target_len: usize) -> Result<(), X86EncodeError> {
    if target_len < out.len() {
        return Err(X86EncodeError::PaddingTargetBehindCursor {
            cursor: out.len(),
            target: target_len,
        });
    }
    while out.len() < target_len {
        RegAllocInst::Int3.encode(out)?;
    }
    Ok(())
}

/// Assemble a linked `.text` image from `caller_bytes` followed by placed callees padded with
/// typed [`RegAllocInst::Int3`] traps.
pub fn assemble_linked_text(
    caller_bytes: &[u8],
    placed_callees: &[(usize, &[u8])],
    total_capacity: usize,
) -> Result<Vec<u8>, X86EncodeError> {
    let mut linked = Vec::with_capacity(total_capacity);
    linked.extend_from_slice(caller_bytes);
    for &(target_offset, callee_bytes) in placed_callees {
        pad_int3_to(&mut linked, target_offset)?;
        linked.extend_from_slice(callee_bytes);
    }
    Ok(linked)
}

/// Symbolic label handle within a [`TypedAsmProgram`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LabelId(pub u32);

/// Symbolic direct-call handle within a [`TypedAsmProgram`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallSiteId(pub u32);

/// Branch encoding policy used during [`TypedAsmProgram`] layout and encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BranchRelaxPolicy {
    /// Emit fixed-width near branches (`0F 8x rel32` / `E9 rel32`) at every branch site.
    /// Matches the frozen Step 1 `regalloc_leaf`, `regalloc_linked`, `baseline`, and `call_emission` policy.
    FixedRel32,
    /// Fixed-point branch relaxation: start with 2-byte short branches (`7x rel8` / `EB rel8`)
    /// and widen out-of-range sites to near `rel32` until convergence.
    RelaxShort,
}

/// Typed item in a symbolic instruction stream prior to label & call-target resolution.
/// Contains NO raw-byte variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypedAsmItem<I: TypedX86Inst> {
    Inst(I),
    Label(LabelId),
    JccLabel { cc: CondCode, target: LabelId },
    JmpLabel { target: LabelId },
    CallSite { id: CallSiteId },
}

/// Symbolic item alias for [`RegAllocInst`] streams (`store_world_regalloc.rs`).
pub type AsmItem = TypedAsmItem<RegAllocInst>;

/// Pre-encode deterministic layout computed from a [`TypedAsmProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AsmLayout {
    pub total_bytes: usize,
    pub label_offsets: BTreeMap<LabelId, usize>,
    pub call_site_offsets: BTreeMap<CallSiteId, usize>,
    short_branch_flags: Vec<bool>,
}

/// Resolved & encoded output of [`TypedAsmProgram::encode_with_layout`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EncodedProgram {
    pub bytes: Vec<u8>,
    pub label_offsets: BTreeMap<LabelId, usize>,
    pub call_site_offsets: BTreeMap<CallSiteId, (usize, i32)>,
    pub short_branch_count: usize,
}

impl EncodedProgram {
    /// Look up the exact byte offset of a bound label.
    pub fn label_offset(&self, label: LabelId) -> Result<usize, X86EncodeError> {
        self.label_offsets
            .get(&label)
            .copied()
            .ok_or(X86EncodeError::UndefinedLabel { label })
    }

    /// Look up `(call_offset, disp32)` for a resolved call site.
    pub fn call_site(&self, id: CallSiteId) -> Result<(usize, i32), X86EncodeError> {
        self.call_site_offsets
            .get(&id)
            .copied()
            .ok_or(X86EncodeError::MissingCallTarget { id })
    }
}

/// Symbolic typed x86-64/AVX2/AVX-512 instruction stream builder with label & call-target resolution.
#[derive(Clone, Debug)]
pub struct TypedAsmProgram<I: TypedX86Inst> {
    items: Vec<TypedAsmItem<I>>,
    next_label: u32,
    next_call_site: u32,
}

impl<I: TypedX86Inst> Default for TypedAsmProgram<I> {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            next_label: 0,
            next_call_site: 0,
        }
    }
}

/// Symbolic instruction stream alias for [`RegAllocInst`] (`store_world_regalloc.rs`).
pub type AsmProgram = TypedAsmProgram<RegAllocInst>;

impl<I: TypedX86Inst> TypedAsmProgram<I> {
    /// Create an empty typed instruction stream.
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocate a fresh unbound [`LabelId`].
    pub fn new_label(&mut self) -> LabelId {
        let id = LabelId(self.next_label);
        self.next_label = self.next_label.saturating_add(1);
        id
    }

    /// Bind `label` at the current position in the stream.
    pub fn bind_label(&mut self, label: LabelId) {
        self.items.push(TypedAsmItem::Label(label));
    }

    /// Append a concrete typed instruction.
    pub fn push(&mut self, inst: I) {
        self.items.push(TypedAsmItem::Inst(inst));
    }

    /// Append a conditional branch targeting `target`.
    pub fn jcc(&mut self, cc: CondCode, target: LabelId) {
        self.items.push(TypedAsmItem::JccLabel { cc, target });
    }

    /// Append an unconditional jump targeting `target`.
    pub fn jmp(&mut self, target: LabelId) {
        self.items.push(TypedAsmItem::JmpLabel { target });
    }

    /// Append a direct call site and return its handle for post-layout callee binding.
    pub fn call_site(&mut self) -> CallSiteId {
        let id = CallSiteId(self.next_call_site);
        self.next_call_site = self.next_call_site.saturating_add(1);
        self.items.push(TypedAsmItem::CallSite { id });
        id
    }

    /// Borrow the symbolic items.
    pub fn items(&self) -> &[TypedAsmItem<I>] {
        &self.items
    }

    /// Compute the deterministic byte layout (labels, call-site offsets, total byte length).
    pub fn compute_layout(&self, policy: BranchRelaxPolicy) -> Result<AsmLayout, I::Error> {
        let mut short_branch_flags = vec![policy == BranchRelaxPolicy::RelaxShort; self.items.len()];
        let mut item_base_lens = Vec::with_capacity(self.items.len());
        for item in &self.items {
            let len = match *item {
                TypedAsmItem::Inst(inst) => inst.encoded_len()?,
                TypedAsmItem::Label(_) => 0,
                TypedAsmItem::JccLabel { .. } => 6,
                TypedAsmItem::JmpLabel { .. } => 5,
                TypedAsmItem::CallSite { .. } => 5,
            };
            item_base_lens.push(len);
        }

        loop {
            let mut label_offsets: BTreeMap<LabelId, usize> = BTreeMap::new();
            let mut call_site_offsets: BTreeMap<CallSiteId, usize> = BTreeMap::new();
            let mut item_offsets = Vec::with_capacity(self.items.len());
            let mut pc = 0usize;

            for (idx, item) in self.items.iter().enumerate() {
                item_offsets.push(pc);
                let step = match *item {
                    TypedAsmItem::Inst(_) => item_base_lens[idx],
                    TypedAsmItem::Label(label) => {
                        if label_offsets.insert(label, pc).is_some() {
                            return Err(X86EncodeError::DuplicateLabel { label }.into());
                        }
                        0
                    }
                    TypedAsmItem::JccLabel { .. } => {
                        if short_branch_flags[idx] {
                            2
                        } else {
                            6
                        }
                    }
                    TypedAsmItem::JmpLabel { .. } => {
                        if short_branch_flags[idx] {
                            2
                        } else {
                            5
                        }
                    }
                    TypedAsmItem::CallSite { id } => {
                        if call_site_offsets.insert(id, pc).is_some() {
                            return Err(X86EncodeError::DuplicateCallSite { id }.into());
                        }
                        5
                    }
                };
                pc = pc
                    .checked_add(step)
                    .ok_or(X86EncodeError::LayoutOverflow { context: "layout" })?;
            }

            let mut relaxed_any = false;
            for (idx, item) in self.items.iter().enumerate() {
                match *item {
                    TypedAsmItem::JccLabel { target, .. } | TypedAsmItem::JmpLabel { target } => {
                        let target_pc = label_offsets
                            .get(&target)
                            .copied()
                            .ok_or(X86EncodeError::UndefinedLabel { label: target })?;
                        let inst_len = if short_branch_flags[idx] {
                            2
                        } else if matches!(item, TypedAsmItem::JccLabel { .. }) {
                            6
                        } else {
                            5
                        };
                        let next_pc = item_offsets[idx]
                            .checked_add(inst_len)
                            .ok_or(X86EncodeError::LayoutOverflow {
                                context: "branch next_pc",
                            })?;
                        let rel = checked_rel_i64(target_pc, next_pc)?;
                        if short_branch_flags[idx] {
                            if i8::try_from(rel).is_err() {
                                short_branch_flags[idx] = false;
                                relaxed_any = true;
                            }
                        } else if i32::try_from(rel).is_err() {
                            return Err(X86EncodeError::BranchOutOfRange {
                                disp: rel,
                                width: "rel32",
                            }
                            .into());
                        }
                    }
                    TypedAsmItem::Inst(_)
                    | TypedAsmItem::Label(_)
                    | TypedAsmItem::CallSite { .. } => {}
                }
            }

            if !relaxed_any {
                return Ok(AsmLayout {
                    total_bytes: pc,
                    label_offsets,
                    call_site_offsets,
                    short_branch_flags,
                });
            }
        }
    }

    /// Resolve all symbolic labels and call sites and encode through the single
    /// [`TypedX86Inst::encode`] function.
    pub fn encode_with_layout(
        &self,
        layout: &AsmLayout,
        call_targets: &BTreeMap<CallSiteId, usize>,
    ) -> Result<EncodedProgram, I::Error> {
        let mut concrete = Vec::with_capacity(self.items.len());
        let mut call_site_offsets = BTreeMap::new();
        let mut short_branch_count = 0usize;
        let mut pc = 0usize;

        for (idx, item) in self.items.iter().enumerate() {
            match *item {
                TypedAsmItem::Inst(inst) => {
                    let len = inst.encoded_len()?;
                    concrete.push(inst);
                    pc = pc
                        .checked_add(len)
                        .ok_or(X86EncodeError::LayoutOverflow { context: "encode" })?;
                }
                TypedAsmItem::Label(_) => {}
                TypedAsmItem::JccLabel { cc, target } => {
                    let target_pc = layout
                        .label_offsets
                        .get(&target)
                        .copied()
                        .ok_or(X86EncodeError::UndefinedLabel { label: target })?;
                    if layout.short_branch_flags[idx] {
                        let next_pc = pc.checked_add(2).ok_or(X86EncodeError::LayoutOverflow {
                            context: "jcc rel8",
                        })?;
                        let rel = checked_rel_i64(target_pc, next_pc)?;
                        let rel8 = i8::try_from(rel).map_err(|_| X86EncodeError::BranchOutOfRange {
                            disp: rel,
                            width: "rel8",
                        })?;
                        concrete.push(I::jcc_rel8(cc, rel8));
                        short_branch_count += 1;
                        pc = next_pc;
                    } else {
                        let next_pc = pc.checked_add(6).ok_or(X86EncodeError::LayoutOverflow {
                            context: "jcc rel32",
                        })?;
                        let rel = checked_rel_i64(target_pc, next_pc)?;
                        let rel32 =
                            i32::try_from(rel).map_err(|_| X86EncodeError::BranchOutOfRange {
                                disp: rel,
                                width: "rel32",
                            })?;
                        concrete.push(I::jcc_rel32(cc, rel32));
                        pc = next_pc;
                    }
                }
                TypedAsmItem::JmpLabel { target } => {
                    let target_pc = layout
                        .label_offsets
                        .get(&target)
                        .copied()
                        .ok_or(X86EncodeError::UndefinedLabel { label: target })?;
                    if layout.short_branch_flags[idx] {
                        let next_pc = pc.checked_add(2).ok_or(X86EncodeError::LayoutOverflow {
                            context: "jmp rel8",
                        })?;
                        let rel = checked_rel_i64(target_pc, next_pc)?;
                        let rel8 = i8::try_from(rel).map_err(|_| X86EncodeError::BranchOutOfRange {
                            disp: rel,
                            width: "rel8",
                        })?;
                        concrete.push(I::jmp_rel8(rel8));
                        short_branch_count += 1;
                        pc = next_pc;
                    } else {
                        let next_pc = pc.checked_add(5).ok_or(X86EncodeError::LayoutOverflow {
                            context: "jmp rel32",
                        })?;
                        let rel = checked_rel_i64(target_pc, next_pc)?;
                        let rel32 =
                            i32::try_from(rel).map_err(|_| X86EncodeError::BranchOutOfRange {
                                disp: rel,
                                width: "rel32",
                            })?;
                        concrete.push(I::jmp_rel32(rel32));
                        pc = next_pc;
                    }
                }
                TypedAsmItem::CallSite { id } => {
                    let target_pc = call_targets
                        .get(&id)
                        .copied()
                        .ok_or(X86EncodeError::MissingCallTarget { id })?;
                    let next_pc = pc.checked_add(5).ok_or(X86EncodeError::LayoutOverflow {
                        context: "call rel32",
                    })?;
                    let rel = checked_rel_i64(target_pc, next_pc)?;
                    let rel32 =
                        i32::try_from(rel).map_err(|_| X86EncodeError::BranchOutOfRange {
                            disp: rel,
                            width: "rel32",
                        })?;
                    call_site_offsets.insert(id, (pc, rel32));
                    concrete.push(I::call_rel32(rel32));
                    pc = next_pc;
                }
            }
        }

        let bytes = encode_typed_stream(&concrete)?;
        debug_assert_eq!(bytes.len(), layout.total_bytes);
        Ok(EncodedProgram {
            bytes,
            label_offsets: layout.label_offsets.clone(),
            call_site_offsets,
            short_branch_count,
        })
    }

    /// Convenience layout + encode for leaf programs with zero external call sites.
    pub fn encode_leaf(&self, policy: BranchRelaxPolicy) -> Result<EncodedProgram, I::Error> {
        let layout = self.compute_layout(policy)?;
        let empty = BTreeMap::new();
        self.encode_with_layout(&layout, &empty)
    }
}

fn checked_rel_i64(target: usize, next_pc: usize) -> Result<i64, X86EncodeError> {
    let t = i64::try_from(target).map_err(|_| X86EncodeError::LayoutOverflow {
        context: "target offset -> i64",
    })?;
    let n = i64::try_from(next_pc).map_err(|_| X86EncodeError::LayoutOverflow {
        context: "next_pc -> i64",
    })?;
    t.checked_sub(n)
        .ok_or(X86EncodeError::LayoutOverflow { context: "rel diff" })
}
