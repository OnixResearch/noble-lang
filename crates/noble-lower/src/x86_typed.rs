#![forbid(unsafe_code)]
//! Adapted LAP (Lisp Assembly Program) Bidirectional Single-Specification x86-64 / AVX2 / AVX-512
//! Encoder & Decoder for ALL Noble Emitters.
//!
//! **Strict Structural Invariant (Step 2 Pilot + Step 7A + Track 1B Full LAP Unification):**
//! - [`RegAllocInst`] (47 variants) and ALL companion typed instruction enums
//!   ([`StoreWorldTypedInst`], [`SuperoptTypedInst`], [`Avx2TypedInst`] / [`LapInst`]) have
//!   **NO `Raw(Vec<u8>)` constructor** and **ZERO lint-suppression attributes**. Emitting arbitrary
//!   unvalidated raw bytes across ANY x86-64 / AVX2 / AVX-512 emitter in `noble-lower`
//!   (`store_world_regalloc.rs`, `store_world_superopt.rs`, `store_world_emit.rs`,
//!   `nssa_call_emit.rs`, `avx2_emit.rs`, `literal_find_avx2.rs`, `bp_o1_dispatch.rs`,
//!   `emit_kernels.rs`, `unikernel.rs`) is unrepresentable at compile time.
//! - Shared single-specification tables (`ALU_OP_SPECS`, `SHIFT_OP_SPECS`, `COND_CODE_SPECS`,
//!   `RexPrefix`, `SibScale`, `VexSpec`, `Evex512Spec`) drive BOTH encoding (`encode`) AND
//!   fail-closed decoding (`decode_one_regalloc`, `decode_stream_regalloc`,
//!   `decode_one_store_world`, `decode_stream_store_world`, `decode_one_superopt`,
//!   `decode_stream_superopt`, `decode_one_avx2`/`decode_one_lap`,
//!   `decode_stream_avx2`/`decode_stream_lap`), ensuring `encode(decode(encode(inst))) == encode(inst)`.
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

/// Single-specification bidirectional table for binary ALU ops:
/// `(op, rr_opcode, ri_subop, eax_imm32_opcode)`.
const ALU_OP_SPECS: [(AluOp, u8, u8, u8); 5] = [
    (AluOp::Add, 0x01, 0, 0x05),
    (AluOp::Bor, 0x09, 1, 0x0d),
    (AluOp::Band, 0x21, 4, 0x25),
    (AluOp::Sub, 0x29, 5, 0x2d),
    (AluOp::Bxor, 0x31, 6, 0x35),
];

impl AluOp {
    /// All 5 binary ALU operations.
    pub const ALL: [Self; 5] = [Self::Add, Self::Sub, Self::Band, Self::Bor, Self::Bxor];

    const fn spec(self) -> (u8, u8, u8) {
        let mut i = 0;
        while i < ALU_OP_SPECS.len() {
            let (op, rr, ri, eax_i32) = ALU_OP_SPECS[i];
            if op as u8 == self as u8 {
                return (rr, ri, eax_i32);
            }
            i += 1;
        }
        unreachable!()
    }

    const fn rr_opcode(self) -> u8 {
        self.spec().0
    }

    const fn ri_subop(self) -> u8 {
        self.spec().1
    }

    const fn eax_imm32_opcode(self) -> u8 {
        self.spec().2
    }

    const fn from_rr_opcode(opcode: u8) -> Option<Self> {
        let mut i = 0;
        while i < ALU_OP_SPECS.len() {
            if ALU_OP_SPECS[i].1 == opcode {
                return Some(ALU_OP_SPECS[i].0);
            }
            i += 1;
        }
        None
    }

    const fn from_ri_subop(subop: u8) -> Option<Self> {
        let mut i = 0;
        while i < ALU_OP_SPECS.len() {
            if ALU_OP_SPECS[i].2 == subop {
                return Some(ALU_OP_SPECS[i].0);
            }
            i += 1;
        }
        None
    }

    const fn from_eax_imm32_opcode(opcode: u8) -> Option<Self> {
        let mut i = 0;
        while i < ALU_OP_SPECS.len() {
            if ALU_OP_SPECS[i].3 == opcode {
                return Some(ALU_OP_SPECS[i].0);
            }
            i += 1;
        }
        None
    }
}

/// 64-bit shift operations (`X86_64RegAllocSem.ShiftOp`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ShiftOp {
    Shl,
    Shr,
}

/// Single-specification bidirectional table for shift ops: `(op, modrm_reg_subop)`.
const SHIFT_OP_SPECS: [(ShiftOp, u8); 2] = [(ShiftOp::Shl, 4), (ShiftOp::Shr, 5)];

impl ShiftOp {
    /// Both shift operations.
    pub const ALL: [Self; 2] = [Self::Shl, Self::Shr];

    const fn subop(self) -> u8 {
        let mut i = 0;
        while i < SHIFT_OP_SPECS.len() {
            let (op, sub) = SHIFT_OP_SPECS[i];
            if op as u8 == self as u8 {
                return sub;
            }
            i += 1;
        }
        unreachable!()
    }

    const fn modrm_base(self) -> u8 {
        0xc0 | (self.subop() << 3)
    }

    const fn from_subop(subop: u8) -> Option<Self> {
        let mut i = 0;
        while i < SHIFT_OP_SPECS.len() {
            if SHIFT_OP_SPECS[i].1 == subop {
                return Some(SHIFT_OP_SPECS[i].0);
            }
            i += 1;
        }
        None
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

/// Single-specification bidirectional table for x86-64 condition codes: `(cc, low_nibble)`.
/// Drives `Jcc rel8` (`0x70|n`), `Jcc rel32` (`0F 80|n`), `Setcc` (`0F 90|n`), and `Cmovcc` (`0F 40|n`).
const COND_CODE_SPECS: [(CondCode, u8); 10] = [
    (CondCode::Ult, 0x2),
    (CondCode::Uge, 0x3),
    (CondCode::Eq, 0x4),
    (CondCode::Ne, 0x5),
    (CondCode::Ule, 0x6),
    (CondCode::Ugt, 0x7),
    (CondCode::Slt, 0xc),
    (CondCode::Sge, 0xd),
    (CondCode::Sle, 0xe),
    (CondCode::Sgt, 0xf),
];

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

    const fn nibble(self) -> u8 {
        let mut i = 0;
        while i < COND_CODE_SPECS.len() {
            let (cc, nib) = COND_CODE_SPECS[i];
            if cc as u8 == self as u8 {
                return nib;
            }
            i += 1;
        }
        unreachable!()
    }

    const fn from_nibble(nibble: u8) -> Option<Self> {
        let mut i = 0;
        while i < COND_CODE_SPECS.len() {
            if COND_CODE_SPECS[i].1 == nibble {
                return Some(COND_CODE_SPECS[i].0);
            }
            i += 1;
        }
        None
    }

    const fn jcc_op2(self) -> u8 {
        0x80 | self.nibble()
    }

    const fn jcc_rel8_op(self) -> u8 {
        0x70 | self.nibble()
    }

    const fn setcc_op2(self) -> u8 {
        0x90 | self.nibble()
    }

    const fn cmovcc_op2(self) -> u8 {
        0x40 | self.nibble()
    }

    const fn from_jcc_rel8_op(op: u8) -> Option<Self> {
        if (op & 0xf0) == 0x70 {
            Self::from_nibble(op & 0x0f)
        } else {
            None
        }
    }

    const fn from_jcc_op2(op2: u8) -> Option<Self> {
        if (op2 & 0xf0) == 0x80 {
            Self::from_nibble(op2 & 0x0f)
        } else {
            None
        }
    }

    const fn from_setcc_op2(op2: u8) -> Option<Self> {
        if (op2 & 0xf0) == 0x90 {
            Self::from_nibble(op2 & 0x0f)
        } else {
            None
        }
    }

    const fn from_cmovcc_op2(op2: u8) -> Option<Self> {
        if (op2 & 0xf0) == 0x40 {
            Self::from_nibble(op2 & 0x0f)
        } else {
            None
        }
    }
}

/// SIB index scaling factor (`1`, `2`, `4`, or `8` bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SibScale {
    Scale1 = 0,
    Scale2 = 1,
    Scale4 = 2,
    Scale8 = 3,
}

impl SibScale {
    /// All 4 architectural SIB scale factors.
    pub const ALL: [Self; 4] = [Self::Scale1, Self::Scale2, Self::Scale4, Self::Scale8];

    pub const fn bits(self) -> u8 {
        self as u8
    }

    pub const fn from_bits(bits: u8) -> Option<Self> {
        match bits {
            0 => Some(Self::Scale1),
            1 => Some(Self::Scale2),
            2 => Some(Self::Scale4),
            3 => Some(Self::Scale8),
            _ => None,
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
    InvalidShift32Amount { shamt: u8 },
    InvalidLaneSelectImm { imm8: u8 },
    InvalidZeroingMaskK0,
    InvalidOsBridgeOperand { reason: &'static str },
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
            Self::InvalidShift32Amount { shamt } => {
                write!(f, "32-bit shift immediate {shamt} out of range 0..=31")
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
            Self::InvalidOsBridgeOperand { reason } => {
                write!(f, "invalid OS bridge LAP operand: {reason}")
            }
        }
    }
}

impl std::error::Error for X86ExtEncodeError {}

/// Fail-closed decoding error for the Adapted LAP bidirectional x86-64/AVX2/AVX-512 decoder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LapDecodeError {
    EmptyInput,
    UnexpectedEof { offset: usize, needed: &'static str },
    UnknownOpcode { offset: usize, byte: u8 },
    InvalidPrefix { offset: usize, reason: &'static str },
    InvalidModRm { offset: usize, modrm: u8, reason: &'static str },
    InvalidSib { offset: usize, sib: u8, reason: &'static str },
    InvalidImmediate { offset: usize, reason: &'static str },
    NonCanonicalEncoding { offset: usize, reason: &'static str },
}

impl fmt::Display for LapDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyInput => write!(f, "cannot decode LAP instruction from empty byte slice"),
            Self::UnexpectedEof { offset, needed } => {
                write!(f, "unexpected EOF at offset {offset} while reading {needed}")
            }
            Self::UnknownOpcode { offset, byte } => {
                write!(f, "unknown or unsupported opcode 0x{byte:02x} at offset {offset}")
            }
            Self::InvalidPrefix { offset, reason } => {
                write!(f, "invalid prefix at offset {offset}: {reason}")
            }
            Self::InvalidModRm {
                offset,
                modrm,
                reason,
            } => {
                write!(
                    f,
                    "invalid ModRM byte 0x{modrm:02x} at offset {offset}: {reason}"
                )
            }
            Self::InvalidSib {
                offset,
                sib,
                reason,
            } => {
                write!(
                    f,
                    "invalid SIB byte 0x{sib:02x} at offset {offset}: {reason}"
                )
            }
            Self::InvalidImmediate { offset, reason } => {
                write!(f, "invalid immediate at offset {offset}: {reason}")
            }
            Self::NonCanonicalEncoding { offset, reason } => {
                write!(f, "non-canonical LAP encoding at offset {offset}: {reason}")
            }
        }
    }
}

impl std::error::Error for LapDecodeError {}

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

/// Bidirectional x86-64 REX prefix (`0x40..=0x4f`) shared by LAP encoder and decoder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RexPrefix {
    w: bool,
    r: bool,
    x: bool,
    b: bool,
}

impl RexPrefix {
    const fn encode(self) -> u8 {
        0x40 | (if self.w { 8 } else { 0 })
            | (if self.r { 4 } else { 0 })
            | (if self.x { 2 } else { 0 })
            | (if self.b { 1 } else { 0 })
    }

    const fn decode(byte: u8) -> Option<Self> {
        if (byte & 0xf0) == 0x40 {
            Some(Self {
                w: (byte & 8) != 0,
                r: (byte & 4) != 0,
                x: (byte & 2) != 0,
                b: (byte & 1) != 0,
            })
        } else {
            None
        }
    }
}

const fn rex_byte(w: bool, r: bool, x: bool, b: bool) -> u8 {
    RexPrefix { w, r, x, b }.encode()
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
    push_sib_scaled_disp_tail(out, reg_low3, base, idx, SibScale::Scale1, disp);
}

fn push_sib_scaled_disp_tail(
    out: &mut Vec<u8>,
    reg_low3: u8,
    base: Gpr,
    idx: Gpr,
    scale: SibScale,
    disp: DispKind,
) {
    let reg_bits = (reg_low3 & 7) << 3;
    let sib = (scale.bits() << 6) | (idx.low3() << 3) | base.low3();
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

    // --- Adapted LAP Unified Kernel / BP-Dispatch / VirtIO DMA forms (22 variants) ---
    /// 64-bit `movzx r64, al` (`REX.W 0F B6 ModRM(11, dst, 0)`).
    MovzxAl64 { dst: Gpr },
    /// 64-bit frame-slot load `mov r64, [rbp + disp32]` (`REX.W 8B ModRM(10, dst, rbp) disp32`).
    LoadRbpDisp32 { dst: Gpr, disp32: i32 },
    /// 64-bit frame-slot store `mov [rbp + disp32], r64` (`REX.W 89 ModRM(10, src, rbp) disp32`).
    StoreRbpDisp32 { disp32: i32, src: Gpr },
    /// 64-bit sign-extend `rax` into `rdx:rax` (`48 99`, `cqo`).
    Cqo,
    /// 64-bit signed divide `idiv r64` (`REX.W F7 /7`).
    Idiv64(Gpr),
    /// 64-bit conditional move `cmovcc dst, src` (`REX.W 0F 4x ModRM(11, dst, src)`).
    Cmovcc64 { cc: CondCode, dst: Gpr, src: Gpr },
    /// 64-bit memory-source add `add dst, [base + idx + disp]` (`REX.W 03 SIB [disp]`).
    Add64FromMemIdxDisp {
        dst: Gpr,
        base: Gpr,
        idx: Gpr,
        disp: DispKind,
    },
    /// 64-bit memory-source add-with-carry `adc dst, [base + idx + disp]` (`REX.W 13 SIB [disp]`).
    Adc64FromMemIdxDisp {
        dst: Gpr,
        base: Gpr,
        idx: Gpr,
        disp: DispKind,
    },
    /// 64-bit add-with-carry immediate `adc r64, imm8` (`REX.W 83 /2 imm8`).
    Adc64RI8 { dst: Gpr, imm8: i8 },
    /// 32-bit add-with-carry immediate `adc r32, imm8` (`[optREX] 83 /2 imm8`).
    Adc32RI8 { dst: Gpr, imm8: i8 },
    /// 32-bit shift immediate `shl/shr r32, imm8` (`[optREX] C1 /4|/5 imm8`, rejects `shamt > 31`).
    Shift32Imm8 { op: ShiftOp, dst: Gpr, shamt: u8 },
    /// Compact 5-byte 32-bit `add/or/and/sub/xor eax, imm32` (`05/0D/25/2D/35 id`).
    Alu32EaxImm32 { op: AluOp, imm32: i32 },
    /// 32-bit register compare `cmp lhs32, rhs32` (`[optREX] 39 /r`).
    Cmp32RR { lhs: Gpr, rhs: Gpr },
    /// 32-bit immediate compare `cmp lhs32, imm8` (`[optREX] 83 /7 ib`).
    Cmp32RI8 { lhs: Gpr, imm8: i8 },
    /// 32-bit immediate compare `cmp lhs32, imm32` (`[optREX] 81 /7 id`).
    Cmp32RI32 { lhs: Gpr, imm32: i32 },
    /// 32-bit self test `test r32, r32` (`[optREX] 85 /r`).
    Test32Self(Gpr),
    /// 32-bit increment `inc r32` (`[optREX] FF /0`).
    IncReg32(Gpr),
    /// Load fence `lfence` (`0F AE E8`).
    Lfence,
    /// Store fence `sfence` (`0F AE F8`).
    Sfence,
    /// Scaled indexed+displacement load `[base + idx*scale + disp]` with compact optional REX.
    LoadMemIdxScaledDisp {
        width: MemWidth,
        dst: Gpr,
        base: Gpr,
        idx: Gpr,
        scale: SibScale,
        disp: DispKind,
    },
    /// Scaled indexed+displacement store `[base + idx*scale + disp]` with compact optional REX.
    StoreMemIdxScaledDisp {
        width: MemWidth,
        base: Gpr,
        idx: Gpr,
        scale: SibScale,
        disp: DispKind,
        src: Gpr,
    },
    /// Byte immediate indexed store `mov byte ptr [base + idx], imm8` (`[optREX] C6 /0 SIB imm8`).
    StoreMemIdxImm8 { base: Gpr, idx: Gpr, imm8: u8 },
}

/// Top-level unified Adapted LAP instruction alias covering all x86-64, AVX2, AVX-512BW,
/// BMI1/BMI2, VirtIO DMA, and block-parameter dispatch forms.
pub type LapInst = Avx2TypedInst;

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
            Self::MovzxAl64 { dst } => {
                out.push(rex_byte(true, dst.is_ext(), false, false));
                out.extend_from_slice(&[0x0f, 0xb6, 0xc0 | (dst.low3() << 3)]);
            }
            Self::LoadRbpDisp32 { dst, disp32 } => {
                out.push(rex_byte(true, dst.is_ext(), false, false));
                out.push(0x8b);
                out.push(0x85 | (dst.low3() << 3));
                out.extend_from_slice(&disp32.to_le_bytes());
            }
            Self::StoreRbpDisp32 { disp32, src } => {
                out.push(rex_byte(true, src.is_ext(), false, false));
                out.push(0x89);
                out.push(0x85 | (src.low3() << 3));
                out.extend_from_slice(&disp32.to_le_bytes());
            }
            Self::Cqo => {
                out.extend_from_slice(&[0x48, 0x99]);
            }
            Self::Idiv64(r) => {
                out.push(rex_byte(true, false, false, r.is_ext()));
                out.extend_from_slice(&[0xf7, 0xf8 | r.low3()]);
            }
            Self::Cmovcc64 { cc, dst, src } => {
                out.push(rex_byte(true, dst.is_ext(), false, src.is_ext()));
                out.extend_from_slice(&[0x0f, cc.cmovcc_op2(), 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::Add64FromMemIdxDisp {
                dst,
                base,
                idx,
                disp,
            } => {
                validate_sib_disp(base, idx, disp)?;
                out.push(rex_byte(true, dst.is_ext(), idx.is_ext(), base.is_ext()));
                out.push(0x03);
                push_sib_disp_tail(out, dst.low3(), base, idx, disp);
            }
            Self::Adc64FromMemIdxDisp {
                dst,
                base,
                idx,
                disp,
            } => {
                validate_sib_disp(base, idx, disp)?;
                out.push(rex_byte(true, dst.is_ext(), idx.is_ext(), base.is_ext()));
                out.push(0x13);
                push_sib_disp_tail(out, dst.low3(), base, idx, disp);
            }
            Self::Adc64RI8 { dst, imm8 } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.extend_from_slice(&[0x83, 0xd0 | dst.low3(), imm8 as u8]);
            }
            Self::Adc32RI8 { dst, imm8 } => {
                push_opt_rex_low(out, false, false, dst.is_ext(), false);
                out.extend_from_slice(&[0x83, 0xd0 | dst.low3(), imm8 as u8]);
            }
            Self::Shift32Imm8 { op, dst, shamt } => {
                if shamt > 31 {
                    return Err(X86ExtEncodeError::InvalidShift32Amount { shamt });
                }
                push_opt_rex_low(out, false, false, dst.is_ext(), false);
                out.extend_from_slice(&[0xc1, op.modrm_base() | dst.low3(), shamt]);
            }
            Self::Alu32EaxImm32 { op, imm32 } => {
                out.push(op.eax_imm32_opcode());
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::Cmp32RR { lhs, rhs } => {
                push_opt_rex_low(out, rhs.is_ext(), false, lhs.is_ext(), false);
                out.extend_from_slice(&[0x39, 0xc0 | (rhs.low3() << 3) | lhs.low3()]);
            }
            Self::Cmp32RI8 { lhs, imm8 } => {
                push_opt_rex_low(out, false, false, lhs.is_ext(), false);
                out.extend_from_slice(&[0x83, 0xf8 | lhs.low3(), imm8 as u8]);
            }
            Self::Cmp32RI32 { lhs, imm32 } => {
                push_opt_rex_low(out, false, false, lhs.is_ext(), false);
                out.extend_from_slice(&[0x81, 0xf8 | lhs.low3()]);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::Test32Self(r) => {
                push_opt_rex_low(out, r.is_ext(), false, r.is_ext(), false);
                out.extend_from_slice(&[0x85, 0xc0 | (r.low3() << 3) | r.low3()]);
            }
            Self::IncReg32(r) => {
                push_opt_rex_low(out, false, false, r.is_ext(), false);
                out.extend_from_slice(&[0xff, 0xc0 | r.low3()]);
            }
            Self::Lfence => {
                out.extend_from_slice(&[0x0f, 0xae, 0xe8]);
            }
            Self::Sfence => {
                out.extend_from_slice(&[0x0f, 0xae, 0xf8]);
            }
            Self::LoadMemIdxScaledDisp {
                width,
                dst,
                base,
                idx,
                scale,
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
                push_sib_scaled_disp_tail(out, dst.low3(), base, idx, scale, disp);
            }
            Self::StoreMemIdxScaledDisp {
                width,
                base,
                idx,
                scale,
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
                push_sib_scaled_disp_tail(out, src.low3(), base, idx, scale, disp);
            }
            Self::StoreMemIdxImm8 { base, idx, imm8 } => {
                validate_sib_idx(idx)?;
                push_opt_rex_low(out, false, idx.is_ext(), base.is_ext(), false);
                out.push(0xc6);
                push_sib_tail_low3(out, 0, base, idx);
                out.push(imm8);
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

// ============================================================================
// Adapted LAP Bidirectional Single-Specification Decoder
// ============================================================================
//
// Derived from the exact same typed instruction tables (`ALU_OP_SPECS`,
// `SHIFT_OP_SPECS`, `COND_CODE_SPECS`, `RexPrefix`, `SibScale`, `VexSpec`,
// `Evex512Spec`) as `encode`. Rejects every truncated, unknown, non-canonical,
// or architecturally invalid encoding fail-closed so that for every accepted
// `(inst, len) = decode_one_*(bytes)`, `inst.encode_to_vec() == Ok(bytes[..len])`.

struct LapCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> LapCursor<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    const fn pos(&self) -> usize {
        self.pos
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn read_u8(&mut self, needed: &'static str) -> Result<u8, LapDecodeError> {
        let Some(&b) = self.bytes.get(self.pos) else {
            return Err(LapDecodeError::UnexpectedEof {
                offset: self.pos,
                needed,
            });
        };
        self.pos += 1;
        Ok(b)
    }

    fn read_i8(&mut self, needed: &'static str) -> Result<i8, LapDecodeError> {
        Ok(self.read_u8(needed)? as i8)
    }

    fn read_u16_le(&mut self, needed: &'static str) -> Result<u16, LapDecodeError> {
        let end = self.pos.checked_add(2).ok_or(LapDecodeError::UnexpectedEof {
            offset: self.pos,
            needed,
        })?;
        let Some(slice) = self.bytes.get(self.pos..end) else {
            return Err(LapDecodeError::UnexpectedEof {
                offset: self.pos,
                needed,
            });
        };
        let arr = [slice[0], slice[1]];
        self.pos = end;
        Ok(u16::from_le_bytes(arr))
    }

    fn read_u32_le(&mut self, needed: &'static str) -> Result<u32, LapDecodeError> {
        let end = self.pos.checked_add(4).ok_or(LapDecodeError::UnexpectedEof {
            offset: self.pos,
            needed,
        })?;
        let Some(slice) = self.bytes.get(self.pos..end) else {
            return Err(LapDecodeError::UnexpectedEof {
                offset: self.pos,
                needed,
            });
        };
        let arr = [slice[0], slice[1], slice[2], slice[3]];
        self.pos = end;
        Ok(u32::from_le_bytes(arr))
    }

    fn read_i32_le(&mut self, needed: &'static str) -> Result<i32, LapDecodeError> {
        Ok(i32::from_le_bytes(self.read_u32_le(needed)?.to_le_bytes()))
    }

    fn read_u64_le(&mut self, needed: &'static str) -> Result<u64, LapDecodeError> {
        let end = self.pos.checked_add(8).ok_or(LapDecodeError::UnexpectedEof {
            offset: self.pos,
            needed,
        })?;
        let Some(slice) = self.bytes.get(self.pos..end) else {
            return Err(LapDecodeError::UnexpectedEof {
                offset: self.pos,
                needed,
            });
        };
        let arr = [
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ];
        self.pos = end;
        Ok(u64::from_le_bytes(arr))
    }

    fn maybe_read_rex(&mut self) -> Option<RexPrefix> {
        let b = self.peek()?;
        let rex = RexPrefix::decode(b)?;
        self.pos += 1;
        Some(rex)
    }
}

const fn gpr_from_parts(low3: u8, ext: bool) -> Gpr {
    let enc = (low3 & 7) | (if ext { 8 } else { 0 });
    Gpr::ALL[enc as usize]
}

const fn xmm_from_parts(low3: u8, ext: bool) -> Xmm {
    let enc = (low3 & 7) | (if ext { 8 } else { 0 });
    Xmm::ALL[enc as usize]
}

const fn ymm_from_parts(low3: u8, ext: bool) -> Ymm {
    let enc = (low3 & 7) | (if ext { 8 } else { 0 });
    Ymm::ALL[enc as usize]
}

const fn zmm_from_parts(low3: u8, ext: bool) -> Zmm {
    let enc = (low3 & 7) | (if ext { 8 } else { 0 });
    Zmm::ALL[enc as usize]
}

const fn opmask_from_low3(low3: u8) -> Opmask {
    Opmask::ALL[(low3 & 7) as usize]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DecodedMem {
    Disp {
        base: Gpr,
        disp: DispKind,
    },
    Idx {
        base: Gpr,
        idx: Gpr,
        scale: SibScale,
        disp: DispKind,
    },
}

fn decode_disp_for_mod(cur: &mut LapCursor<'_>, mod_bits: u8) -> Result<DispKind, LapDecodeError> {
    match mod_bits {
        0 => Ok(DispKind::Zero),
        1 => Ok(DispKind::Disp8(cur.read_i8("disp8")?)),
        2 => Ok(DispKind::Disp32(cur.read_i32_le("disp32")?)),
        _ => Err(LapDecodeError::InvalidModRm {
            offset: cur.pos(),
            modrm: mod_bits << 6,
            reason: "expected memory ModRM (mod != 11)",
        }),
    }
}

fn decode_mem_operand(
    cur: &mut LapCursor<'_>,
    modrm: u8,
    modrm_off: usize,
    x_ext: bool,
    b_ext: bool,
) -> Result<DecodedMem, LapDecodeError> {
    let mod_bits = modrm >> 6;
    let rm_low3 = modrm & 7;
    if mod_bits == 3 {
        return Err(LapDecodeError::InvalidModRm {
            offset: modrm_off,
            modrm,
            reason: "expected memory ModRM (mod != 11)",
        });
    }
    if rm_low3 != 4 {
        if x_ext {
            return Err(LapDecodeError::NonCanonicalEncoding {
                offset: modrm_off,
                reason: "REX.X/VEX.X set without SIB byte",
            });
        }
        if mod_bits == 0 && rm_low3 == 5 {
            return Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "RIP-relative addressing [rip+disp32] is not in LAP subset",
            });
        }
        let base = gpr_from_parts(rm_low3, b_ext);
        let disp = decode_disp_for_mod(cur, mod_bits)?;
        Ok(DecodedMem::Disp { base, disp })
    } else {
        let sib_off = cur.pos();
        let sib = cur.read_u8("SIB")?;
        let scale_bits = sib >> 6;
        let idx_low3 = (sib >> 3) & 7;
        let base_low3 = sib & 7;
        let scale = SibScale::from_bits(scale_bits).ok_or(LapDecodeError::InvalidSib {
            offset: sib_off,
            sib,
            reason: "invalid SIB scale bits",
        })?;
        if mod_bits == 0 && base_low3 == 5 {
            return Err(LapDecodeError::InvalidSib {
                offset: sib_off,
                sib,
                reason: "disp32-only SIB without base register is not in LAP subset",
            });
        }
        if idx_low3 == 4 && !x_ext {
            if scale != SibScale::Scale1 || base_low3 != 4 {
                return Err(LapDecodeError::InvalidSib {
                    offset: sib_off,
                    sib,
                    reason: "SIB index=rsp (4) only valid as 0x24 disp-only encoding for rsp/r12",
                });
            }
            let base = gpr_from_parts(4, b_ext);
            let disp = decode_disp_for_mod(cur, mod_bits)?;
            Ok(DecodedMem::Disp { base, disp })
        } else {
            let idx = gpr_from_parts(idx_low3, x_ext);
            let base = gpr_from_parts(base_low3, b_ext);
            let disp = decode_disp_for_mod(cur, mod_bits)?;
            Ok(DecodedMem::Idx {
                base,
                idx,
                scale,
                disp,
            })
        }
    }
}

const fn is_zero_sib_disp(base: Gpr, disp: DispKind) -> bool {
    match disp {
        DispKind::Zero => base.low3() != 5,
        DispKind::Disp8(0) => base.low3() == 5,
        DispKind::Disp8(_) | DispKind::Disp32(_) => false,
    }
}

fn check_opt_rex_exact(
    rex: Option<RexPrefix>,
    r: bool,
    x: bool,
    b: bool,
    force: bool,
    offset: usize,
) -> Result<(), LapDecodeError> {
    let expected = if r || x || b || force {
        Some(RexPrefix { w: false, r, x, b })
    } else {
        None
    };
    if rex == expected {
        Ok(())
    } else {
        Err(LapDecodeError::NonCanonicalEncoding {
            offset,
            reason: "optional REX prefix does not match canonical encoder rule",
        })
    }
}

fn check_rex_w_exact(
    rex: Option<RexPrefix>,
    r: bool,
    x: bool,
    b: bool,
    offset: usize,
) -> Result<(), LapDecodeError> {
    if rex == Some(RexPrefix { w: true, r, x, b }) {
        Ok(())
    } else {
        Err(LapDecodeError::NonCanonicalEncoding {
            offset,
            reason: "REX.W prefix bits do not match canonical encoder rule",
        })
    }
}

fn decode_vex(cur: &mut LapCursor<'_>) -> Result<VexSpec, LapDecodeError> {
    let start = cur.pos();
    let lead = cur.read_u8("VEX lead byte")?;
    match lead {
        0xc5 => {
            let b1 = cur.read_u8("VEX2 payload")?;
            let r_ext = (b1 & 0x80) == 0;
            let vvvv = 0x0f - ((b1 >> 3) & 0x0f);
            let l = (b1 & 0x04) != 0;
            let pp = b1 & 0x03;
            Ok(VexSpec {
                r_ext,
                x_ext: false,
                b_ext: false,
                map: 1,
                w: false,
                vvvv,
                l,
                pp,
            })
        }
        0xc4 => {
            let b1 = cur.read_u8("VEX3 byte 1")?;
            let b2 = cur.read_u8("VEX3 byte 2")?;
            let r_ext = (b1 & 0x80) == 0;
            let x_ext = (b1 & 0x40) == 0;
            let b_ext = (b1 & 0x20) == 0;
            let map = b1 & 0x1f;
            let w = (b2 & 0x80) != 0;
            let vvvv = 0x0f - ((b2 >> 3) & 0x0f);
            let l = (b2 & 0x04) != 0;
            let pp = b2 & 0x03;
            if !x_ext && !b_ext && map == 1 && !w {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: start,
                    reason: "3-byte VEX (0xC4) used where canonical 2-byte VEX (0xC5) applies",
                });
            }
            Ok(VexSpec {
                r_ext,
                x_ext,
                b_ext,
                map,
                w,
                vvvv,
                l,
                pp,
            })
        }
        _ => Err(LapDecodeError::InvalidPrefix {
            offset: start,
            reason: "expected VEX prefix 0xC4 or 0xC5",
        }),
    }
}

fn decode_evex512(cur: &mut LapCursor<'_>) -> Result<Evex512Spec, LapDecodeError> {
    let start = cur.pos();
    let lead = cur.read_u8("EVEX lead byte")?;
    if lead != 0x62 {
        return Err(LapDecodeError::InvalidPrefix {
            offset: start,
            reason: "expected EVEX lead byte 0x62",
        });
    }
    let p0 = cur.read_u8("EVEX p0")?;
    let p1 = cur.read_u8("EVEX p1")?;
    let p2 = cur.read_u8("EVEX p2")?;
    if (p0 & 0x1c) != 0x10 {
        return Err(LapDecodeError::InvalidPrefix {
            offset: start,
            reason: "EVEX p0 reserved/R' bits outside 512-bit zmm0..15 LAP subset",
        });
    }
    if (p1 & 0x04) != 0x04 {
        return Err(LapDecodeError::InvalidPrefix {
            offset: start,
            reason: "EVEX p1 fixed bit 2 must be 1",
        });
    }
    if (p2 & 0x78) != 0x48 {
        return Err(LapDecodeError::InvalidPrefix {
            offset: start,
            reason: "EVEX p2 must encode L'L=10 (512-bit), b=0, V'=1",
        });
    }
    let r_ext = (p0 & 0x80) == 0;
    let x_ext = (p0 & 0x40) == 0;
    let b_ext = (p0 & 0x20) == 0;
    let map = p0 & 0x03;
    let w = (p1 & 0x80) != 0;
    let vvvv = 0x0f - ((p1 >> 3) & 0x0f);
    let pp = p1 & 0x03;
    let zeroing = (p2 & 0x80) != 0;
    let mask_reg = p2 & 0x07;
    if zeroing && mask_reg == 0 {
        return Err(LapDecodeError::InvalidPrefix {
            offset: start,
            reason: "EVEX zeroing-masking with k0 is architecturally forbidden (#UD)",
        });
    }
    Ok(Evex512Spec {
        r_ext,
        x_ext,
        b_ext,
        map,
        w,
        vvvv,
        pp,
        zeroing,
        mask_reg,
    })
}

fn decode_spill_disp_from_modrm(
    cur: &mut LapCursor<'_>,
    modrm: u8,
    modrm_off: usize,
) -> Result<SpillDisp, LapDecodeError> {
    let mod_bits = modrm >> 6;
    let rm = modrm & 7;
    if rm != 5 {
        return Err(LapDecodeError::InvalidModRm {
            offset: modrm_off,
            modrm,
            reason: "expected [rbp - off] spill operand (rm=5)",
        });
    }
    match mod_bits {
        1 => {
            let d = cur.read_u8("spill disp8")?;
            let off = 0u8.wrapping_sub(d);
            if off == 0 || off > 128 {
                return Err(LapDecodeError::InvalidImmediate {
                    offset: modrm_off,
                    reason: "spill disp8 must encode negative offset 1..=128",
                });
            }
            Ok(SpillDisp::Disp8(off))
        }
        2 => {
            let raw = cur.read_u32_le("spill disp32")?;
            let off = 0u32.wrapping_sub(raw);
            if off < 129 || !spill_offset_fits_i32_neg(off) {
                return Err(LapDecodeError::InvalidImmediate {
                    offset: modrm_off,
                    reason: "spill disp32 must encode negative offset 129..=i32::MAX",
                });
            }
            Ok(SpillDisp::Disp32(off))
        }
        _ => Err(LapDecodeError::InvalidModRm {
            offset: modrm_off,
            modrm,
            reason: "expected mod=01 or mod=10 for spill displacement",
        }),
    }
}

/// Decode one canonical [`RegAllocInst`] from the front of `bytes`, returning `(inst, consumed_len)`.
pub fn decode_one_regalloc(bytes: &[u8]) -> Result<(RegAllocInst, usize), LapDecodeError> {
    if bytes.is_empty() {
        return Err(LapDecodeError::EmptyInput);
    }
    let mut cur = LapCursor::new(bytes);
    let b0 = cur.peek().ok_or(LapDecodeError::EmptyInput)?;

    // 1. Operand-size prefix 0x66: Bswap16Reg or U16 stores
    if b0 == 0x66 {
        cur.read_u8("0x66 prefix")?;
        let rex = cur.maybe_read_rex();
        let op_off = cur.pos();
        let op = cur.read_u8("0x66 opcode")?;
        if let Some(r) = rex {
            if r.w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 1,
                    reason: "REX.W invalid after 0x66 in RegAllocInst",
                });
            }
        }
        match op {
            0xc1 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("bswap16 modrm")?;
                let imm = cur.read_u8("bswap16 imm8")?;
                if (modrm & 0xf8) != 0xc0 || imm != 0x08 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "expected 66 [41] C1 /0 imm8=8 for Bswap16Reg",
                    });
                }
                let r = gpr_from_parts(modrm & 7, rex.is_some_and(|x| x.b));
                check_opt_rex_exact(rex, false, false, r.is_ext(), false, 1)?;
                return Ok((RegAllocInst::Bswap16Reg(r), cur.pos()));
            }
            0x89 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("u16 store modrm")?;
                let src = gpr_from_parts((modrm >> 3) & 7, rex.is_some_and(|x| x.r));
                let mem = decode_mem_operand(
                    &mut cur,
                    modrm,
                    modrm_off,
                    rex.is_some_and(|x| x.x),
                    rex.is_some_and(|x| x.b),
                )?;
                let inst = match mem {
                    DecodedMem::Disp { base, disp } => {
                        if base == Gpr::Rbp {
                            return Err(LapDecodeError::InvalidModRm {
                                offset: modrm_off,
                                modrm,
                                reason: "StoreMemDisp forbids base=rbp",
                            });
                        }
                        check_opt_rex_exact(rex, src.is_ext(), false, base.is_ext(), false, 1)?;
                        RegAllocInst::StoreMemDisp {
                            width: MemWidth::U16,
                            base,
                            disp,
                            src,
                        }
                    }
                    DecodedMem::Idx {
                        base,
                        idx,
                        scale: SibScale::Scale1,
                        disp,
                    } if is_zero_sib_disp(base, disp) => {
                        if rex.is_some() {
                            RegAllocInst::StoreMemIdxSubForcedRex {
                                width: SubWidth::U16,
                                base,
                                idx,
                                src,
                            }
                        } else {
                            RegAllocInst::StoreMemIdxSubCompact {
                                width: SubWidth::U16,
                                base,
                                idx,
                                src,
                            }
                        }
                    }
                    _ => {
                        return Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "unsupported 0x66 0x89 memory form in RegAllocInst",
                        });
                    }
                };
                return Ok((inst, cur.pos()));
            }
            _ => {
                return Err(LapDecodeError::UnknownOpcode {
                    offset: op_off,
                    byte: op,
                });
            }
        }
    }

    // 2. Prefixless single-byte control-flow & trap instructions
    match b0 {
        0xc3 => {
            cur.read_u8("ret")?;
            return Ok((RegAllocInst::Ret, cur.pos()));
        }
        0xcc => {
            cur.read_u8("int3")?;
            return Ok((RegAllocInst::Int3, cur.pos()));
        }
        0xeb => {
            cur.read_u8("jmp rel8")?;
            let rel8 = cur.read_i8("rel8")?;
            return Ok((RegAllocInst::JmpRel8 { rel8 }, cur.pos()));
        }
        0xe9 => {
            cur.read_u8("jmp rel32")?;
            let rel32 = cur.read_i32_le("rel32")?;
            return Ok((RegAllocInst::JmpRel32 { rel32 }, cur.pos()));
        }
        0xe8 => {
            cur.read_u8("call rel32")?;
            let rel32 = cur.read_i32_le("rel32")?;
            return Ok((RegAllocInst::CallRel32 { rel32 }, cur.pos()));
        }
        _ => {
            if let Some(cc) = CondCode::from_jcc_rel8_op(b0) {
                cur.read_u8("jcc rel8")?;
                let rel8 = cur.read_i8("rel8")?;
                return Ok((RegAllocInst::JccRel8 { cc, rel8 }, cur.pos()));
            }
        }
    }

    // 3. Optional REX prefix
    let rex = cur.maybe_read_rex();
    let w = rex.is_some_and(|r| r.w);
    let r_ext = rex.is_some_and(|r| r.r);
    let x_ext = rex.is_some_and(|r| r.x);
    let b_ext = rex.is_some_and(|r| r.b);

    let op_off = cur.pos();
    let op = cur.read_u8("opcode")?;

    // Two-byte 0x0F escape
    if op == 0x0f {
        let op2_off = cur.pos();
        let op2 = cur.read_u8("0x0f opcode2")?;

        if let Some(cc) = CondCode::from_jcc_op2(op2) {
            if rex.is_some() {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: 0,
                    reason: "REX invalid on JccRel32",
                });
            }
            let rel32 = cur.read_i32_le("jcc rel32")?;
            return Ok((RegAllocInst::JccRel32 { cc, rel32 }, cur.pos()));
        }
        if let Some(cc) = CondCode::from_setcc_op2(op2) {
            if rex.is_some() {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: 0,
                    reason: "REX invalid on RegAllocInst::SetccAl",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("setcc modrm")?;
            if modrm != 0xc0 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "RegAllocInst::SetccAl requires modrm=0xC0 (al)",
                });
            }
            return Ok((RegAllocInst::SetccAl(cc), cur.pos()));
        }
        match op2 {
            0xaf => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("imul modrm")?;
                if (modrm >> 6) != 3 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "ImulRR requires mod=11",
                    });
                }
                let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
                let src = gpr_from_parts(modrm & 7, b_ext);
                check_rex_w_exact(rex, dst.is_ext(), false, src.is_ext(), 0)?;
                return Ok((RegAllocInst::ImulRR { dst, src }, cur.pos()));
            }
            0xb6 | 0xb7 => {
                if w {
                    return Err(LapDecodeError::InvalidPrefix {
                        offset: 0,
                        reason: "REX.W invalid on RegAllocInst 0F B6/B7",
                    });
                }
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("movzx modrm")?;
                let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
                if (modrm >> 6) == 3 {
                    if op2 != 0xb6 || (modrm & 7) != 0 {
                        return Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "RegAllocInst::MovzxAl requires 0F B6 ModRM(11, dst, 0)",
                        });
                    }
                    check_opt_rex_exact(rex, dst.is_ext(), false, false, false, 0)?;
                    return Ok((RegAllocInst::MovzxAl { dst }, cur.pos()));
                }
                let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                let (sub_w, mem_w) = if op2 == 0xb6 {
                    (SubWidth::U8, MemWidth::U8)
                } else {
                    (SubWidth::U16, MemWidth::U16)
                };
                let inst = match mem {
                    DecodedMem::Disp { base, disp } => {
                        if base == Gpr::Rbp {
                            return Err(LapDecodeError::InvalidModRm {
                                offset: modrm_off,
                                modrm,
                                reason: "LoadMemDisp forbids base=rbp",
                            });
                        }
                        check_opt_rex_exact(rex, dst.is_ext(), false, base.is_ext(), false, 0)?;
                        RegAllocInst::LoadMemDisp {
                            width: mem_w,
                            dst,
                            base,
                            disp,
                        }
                    }
                    DecodedMem::Idx {
                        base,
                        idx,
                        scale: SibScale::Scale1,
                        disp,
                    } if is_zero_sib_disp(base, disp) => {
                        if rex.is_some() {
                            RegAllocInst::LoadMemIdxSubForcedRex {
                                width: sub_w,
                                dst,
                                base,
                                idx,
                            }
                        } else {
                            RegAllocInst::LoadMemIdxSubCompact {
                                width: sub_w,
                                dst,
                                base,
                                idx,
                            }
                        }
                    }
                    _ => {
                        return Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "unsupported 0F B6/B7 memory form in RegAllocInst",
                        });
                    }
                };
                return Ok((inst, cur.pos()));
            }
            0xc8..=0xcf => {
                let r = gpr_from_parts(op2 & 7, b_ext);
                if w {
                    check_rex_w_exact(rex, false, false, r.is_ext(), 0)?;
                    return Ok((RegAllocInst::Bswap64Reg(r), cur.pos()));
                }
                check_opt_rex_exact(rex, false, false, r.is_ext(), false, 0)?;
                return Ok((RegAllocInst::Bswap32Reg(r), cur.pos()));
            }
            _ => {
                return Err(LapDecodeError::UnknownOpcode {
                    offset: op2_off,
                    byte: op2,
                });
            }
        }
    }

    // One-byte opcodes
    match op {
        0x50..=0x57 => {
            let r = gpr_from_parts(op & 7, b_ext);
            check_opt_rex_exact(rex, false, false, r.is_ext(), false, 0)?;
            Ok((RegAllocInst::PushReg(r), cur.pos()))
        }
        0x58..=0x5f => {
            let r = gpr_from_parts(op & 7, b_ext);
            check_opt_rex_exact(rex, false, false, r.is_ext(), false, 0)?;
            Ok((RegAllocInst::PopReg(r), cur.pos()))
        }
        0xb8..=0xbf => {
            let dst = gpr_from_parts(op & 7, b_ext);
            if w {
                check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
                let imm = cur.read_u64_le("imm64")?;
                Ok((RegAllocInst::MovImm64 { dst, imm }, cur.pos()))
            } else {
                check_opt_rex_exact(rex, false, false, dst.is_ext(), false, 0)?;
                let imm = cur.read_u32_le("imm32")?;
                Ok((RegAllocInst::MovImm32Z { dst, imm }, cur.pos()))
            }
        }
        0xc7 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("mov imm32s modrm")?;
            if (modrm & 0xf8) != 0xc0 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "MovImm32S requires mod=11, reg=0",
                });
            }
            let dst = gpr_from_parts(modrm & 7, b_ext);
            check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
            let imm = cur.read_i32_le("imm32s")?;
            Ok((RegAllocInst::MovImm32S { dst, imm }, cur.pos()))
        }
        0x01 | 0x09 | 0x21 | 0x29 | 0x31 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("alu rr modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "AluRR/XorSelf32 requires mod=11",
                });
            }
            let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let dst = gpr_from_parts(modrm & 7, b_ext);
            if !w {
                if op == 0x31 && dst == src {
                    check_opt_rex_exact(rex, dst.is_ext(), false, dst.is_ext(), false, 0)?;
                    return Ok((RegAllocInst::XorSelf32 { dst }, cur.pos()));
                }
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "32-bit ALU RR is not in RegAllocInst (except XorSelf32)",
                });
            }
            check_rex_w_exact(rex, src.is_ext(), false, dst.is_ext(), 0)?;
            let alu_op = AluOp::from_rr_opcode(op).ok_or(LapDecodeError::UnknownOpcode {
                offset: op_off,
                byte: op,
            })?;
            Ok((RegAllocInst::AluRR { op: alu_op, dst, src }, cur.pos()))
        }
        0x83 | 0x81 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("alu/cmp imm modrm")?;
            let mod_bits = modrm >> 6;
            let subop = (modrm >> 3) & 7;
            if mod_bits == 3 {
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
                if subop == 7 {
                    if op == 0x83 {
                        let imm8 = cur.read_i8("cmp imm8")?;
                        Ok((RegAllocInst::CmpRI8 { lhs: dst, imm8 }, cur.pos()))
                    } else {
                        let imm32 = cur.read_i32_le("cmp imm32")?;
                        Ok((RegAllocInst::CmpRI32 { lhs: dst, imm32 }, cur.pos()))
                    }
                } else {
                    let alu_op =
                        AluOp::from_ri_subop(subop).ok_or(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "unsupported 0x81/0x83 subop in RegAllocInst",
                        })?;
                    if op == 0x83 {
                        let imm8 = cur.read_i8("alu imm8")?;
                        Ok((
                            RegAllocInst::AluRI8 {
                                op: alu_op,
                                dst,
                                imm8,
                            },
                            cur.pos(),
                        ))
                    } else {
                        let imm32 = cur.read_i32_le("alu imm32")?;
                        Ok((
                            RegAllocInst::AluRI32 {
                                op: alu_op,
                                dst,
                                imm32,
                            },
                            cur.pos(),
                        ))
                    }
                }
            } else {
                // CmpSpillImm8 / CmpSpillImm32: 48 83/81 /7 [rbp - off], imm
                if subop != 7 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "memory 0x81/0x83 only supports /7 (CmpSpillImm) in RegAllocInst",
                    });
                }
                check_rex_w_exact(rex, false, false, false, 0)?;
                let disp = decode_spill_disp_from_modrm(&mut cur, modrm, modrm_off)?;
                if op == 0x83 {
                    let imm8 = cur.read_i8("cmp spill imm8")?;
                    Ok((RegAllocInst::CmpSpillImm8 { disp, imm8 }, cur.pos()))
                } else {
                    let imm32 = cur.read_i32_le("cmp spill imm32")?;
                    Ok((RegAllocInst::CmpSpillImm32 { disp, imm32 }, cur.pos()))
                }
            }
        }
        0xd3 | 0xd1 | 0xc1 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("shift modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "shift requires mod=11",
                });
            }
            let shift_op = ShiftOp::from_subop((modrm >> 3) & 7).ok_or(
                LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "RegAllocInst shift requires /4 (shl) or /5 (shr)",
                },
            )?;
            let dst = gpr_from_parts(modrm & 7, b_ext);
            check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
            match op {
                0xd3 => Ok((RegAllocInst::ShiftCl { op: shift_op, dst }, cur.pos())),
                0xd1 => Ok((RegAllocInst::ShiftOne { op: shift_op, dst }, cur.pos())),
                _ => {
                    let shamt_off = cur.pos();
                    let shamt = cur.read_u8("shift imm8")?;
                    if shamt > 63 {
                        return Err(LapDecodeError::InvalidImmediate {
                            offset: shamt_off,
                            reason: "shift imm8 > 63",
                        });
                    }
                    Ok((
                        RegAllocInst::ShiftImm8 {
                            op: shift_op,
                            dst,
                            shamt,
                        },
                        cur.pos(),
                    ))
                }
            }
        }
        0x39 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("cmp rr modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "CmpRR requires mod=11",
                });
            }
            let rhs = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let lhs = gpr_from_parts(modrm & 7, b_ext);
            check_rex_w_exact(rex, rhs.is_ext(), false, lhs.is_ext(), 0)?;
            Ok((RegAllocInst::CmpRR { lhs, rhs }, cur.pos()))
        }
        0x85 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("test self modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "TestSelf requires mod=11",
                });
            }
            let r1 = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let r2 = gpr_from_parts(modrm & 7, b_ext);
            if r1 != r2 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "TestSelf requires reg == rm",
                });
            }
            check_rex_w_exact(rex, r1.is_ext(), false, r1.is_ext(), 0)?;
            Ok((RegAllocInst::TestSelf(r1), cur.pos()))
        }
        0xff => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("inc modrm")?;
            if (modrm & 0xf8) != 0xc0 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "RegAllocInst::IncReg requires mod=11, reg=0",
                });
            }
            let r = gpr_from_parts(modrm & 7, b_ext);
            check_rex_w_exact(rex, false, false, r.is_ext(), 0)?;
            Ok((RegAllocInst::IncReg(r), cur.pos()))
        }
        0x88 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on u8 store 0x88",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("u8 store modrm")?;
            let reg_low3 = (modrm >> 3) & 7;
            if rex.is_none() && reg_low3 >= 4 {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "high-byte register (ah/ch/dh/bh) is not in LAP subset",
                });
            }
            let src = gpr_from_parts(reg_low3, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            let inst = match mem {
                DecodedMem::Disp { base, disp } => {
                    if base == Gpr::Rbp {
                        return Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "StoreMemDisp forbids base=rbp",
                        });
                    }
                    check_opt_rex_exact(
                        rex,
                        src.is_ext(),
                        false,
                        base.is_ext(),
                        src.enc() >= 4,
                        0,
                    )?;
                    RegAllocInst::StoreMemDisp {
                        width: MemWidth::U8,
                        base,
                        disp,
                        src,
                    }
                }
                DecodedMem::Idx {
                    base,
                    idx,
                    scale: SibScale::Scale1,
                    disp,
                } if is_zero_sib_disp(base, disp) => {
                    if rex.is_some() {
                        RegAllocInst::StoreMemIdxSubForcedRex {
                            width: SubWidth::U8,
                            base,
                            idx,
                            src,
                        }
                    } else {
                        RegAllocInst::StoreMemIdxSubCompact {
                            width: SubWidth::U8,
                            base,
                            idx,
                            src,
                        }
                    }
                }
                _ => {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 0x88 memory form in RegAllocInst",
                    });
                }
            };
            Ok((inst, cur.pos()))
        }
        0x8b => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("mov load modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            match mem {
                DecodedMem::Disp {
                    base: Gpr::Rbp,
                    disp,
                } => {
                    check_rex_w_exact(rex, dst.is_ext(), false, false, 0)?;
                    match disp {
                        DispKind::Disp8(d) => {
                            let off = 0u8.wrapping_sub(d as u8);
                            if off == 128 {
                                Ok((RegAllocInst::LoadSpillNeg128 { dst }, cur.pos()))
                            } else if (1..=127).contains(&off) {
                                Ok((RegAllocInst::LoadSpill { dst, disp8: off }, cur.pos()))
                            } else {
                                Err(LapDecodeError::InvalidImmediate {
                                    offset: modrm_off,
                                    reason: "LoadSpill disp8 must be negative 1..=128",
                                })
                            }
                        }
                        DispKind::Disp32(d) => {
                            let off = 0u32.wrapping_sub(d as u32);
                            if off >= 129 && spill_offset_fits_i32_neg(off) {
                                Ok((RegAllocInst::LoadSpill32 { dst, disp32: off }, cur.pos()))
                            } else {
                                Err(LapDecodeError::InvalidImmediate {
                                    offset: modrm_off,
                                    reason: "LoadSpill32 disp32 must be negative 129..=i32::MAX",
                                })
                            }
                        }
                        DispKind::Zero => Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "LoadSpill cannot have zero disp",
                        }),
                    }
                }
                DecodedMem::Disp { base, disp } => {
                    if w {
                        check_rex_w_exact(rex, dst.is_ext(), false, base.is_ext(), 0)?;
                        Ok((
                            RegAllocInst::LoadMemDisp {
                                width: MemWidth::U64,
                                dst,
                                base,
                                disp,
                            },
                            cur.pos(),
                        ))
                    } else {
                        check_opt_rex_exact(rex, dst.is_ext(), false, base.is_ext(), false, 0)?;
                        Ok((
                            RegAllocInst::LoadMemDisp {
                                width: MemWidth::U32,
                                dst,
                                base,
                                disp,
                            },
                            cur.pos(),
                        ))
                    }
                }
                DecodedMem::Idx {
                    base,
                    idx,
                    scale: SibScale::Scale1,
                    disp,
                } if is_zero_sib_disp(base, disp) => {
                    if w {
                        check_rex_w_exact(rex, dst.is_ext(), idx.is_ext(), base.is_ext(), 0)?;
                        Ok((RegAllocInst::LoadMemIdx { dst, base, idx }, cur.pos()))
                    } else if rex.is_some() {
                        Ok((
                            RegAllocInst::LoadMemIdxSubForcedRex {
                                width: SubWidth::U32,
                                dst,
                                base,
                                idx,
                            },
                            cur.pos(),
                        ))
                    } else {
                        Ok((
                            RegAllocInst::LoadMemIdxSubCompact {
                                width: SubWidth::U32,
                                dst,
                                base,
                                idx,
                            },
                            cur.pos(),
                        ))
                    }
                }
                _ => Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0x8B memory form in RegAllocInst",
                }),
            }
        }
        0x89 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("mov store/rr modrm")?;
            let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
            if (modrm >> 6) == 3 {
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_rex_w_exact(rex, src.is_ext(), false, dst.is_ext(), 0)?;
                return Ok((RegAllocInst::MovRR { dst, src }, cur.pos()));
            }
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            match mem {
                DecodedMem::Disp {
                    base: Gpr::Rbp,
                    disp,
                } => {
                    check_rex_w_exact(rex, src.is_ext(), false, false, 0)?;
                    match disp {
                        DispKind::Disp8(d) => {
                            let off = 0u8.wrapping_sub(d as u8);
                            if off == 128 {
                                Ok((RegAllocInst::StoreSpillNeg128 { src }, cur.pos()))
                            } else if (1..=127).contains(&off) {
                                Ok((RegAllocInst::StoreSpill { disp8: off, src }, cur.pos()))
                            } else {
                                Err(LapDecodeError::InvalidImmediate {
                                    offset: modrm_off,
                                    reason: "StoreSpill disp8 must be negative 1..=128",
                                })
                            }
                        }
                        DispKind::Disp32(d) => {
                            let off = 0u32.wrapping_sub(d as u32);
                            if off >= 129 && spill_offset_fits_i32_neg(off) {
                                Ok((RegAllocInst::StoreSpill32 { disp32: off, src }, cur.pos()))
                            } else {
                                Err(LapDecodeError::InvalidImmediate {
                                    offset: modrm_off,
                                    reason: "StoreSpill32 disp32 must be negative 129..=i32::MAX",
                                })
                            }
                        }
                        DispKind::Zero => Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "StoreSpill cannot have zero disp",
                        }),
                    }
                }
                DecodedMem::Disp { base, disp } => {
                    if w {
                        check_rex_w_exact(rex, src.is_ext(), false, base.is_ext(), 0)?;
                        Ok((
                            RegAllocInst::StoreMemDisp {
                                width: MemWidth::U64,
                                base,
                                disp,
                                src,
                            },
                            cur.pos(),
                        ))
                    } else {
                        check_opt_rex_exact(rex, src.is_ext(), false, base.is_ext(), false, 0)?;
                        Ok((
                            RegAllocInst::StoreMemDisp {
                                width: MemWidth::U32,
                                base,
                                disp,
                                src,
                            },
                            cur.pos(),
                        ))
                    }
                }
                DecodedMem::Idx {
                    base,
                    idx,
                    scale: SibScale::Scale1,
                    disp,
                } if is_zero_sib_disp(base, disp) => {
                    if w {
                        check_rex_w_exact(rex, src.is_ext(), idx.is_ext(), base.is_ext(), 0)?;
                        Ok((RegAllocInst::StoreMemIdx { base, idx, src }, cur.pos()))
                    } else if rex.is_some() {
                        Ok((
                            RegAllocInst::StoreMemIdxSubForcedRex {
                                width: SubWidth::U32,
                                base,
                                idx,
                                src,
                            },
                            cur.pos(),
                        ))
                    } else {
                        Ok((
                            RegAllocInst::StoreMemIdxSubCompact {
                                width: SubWidth::U32,
                                base,
                                idx,
                                src,
                            },
                            cur.pos(),
                        ))
                    }
                }
                _ => Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0x89 memory form in RegAllocInst",
                }),
            }
        }
        _ => Err(LapDecodeError::UnknownOpcode {
            offset: op_off,
            byte: op,
        }),
    }
}

/// Decode a complete machine-code stream into [`RegAllocInst`] instructions fail-closed.
pub fn decode_stream_regalloc(bytes: &[u8]) -> Result<Vec<RegAllocInst>, LapDecodeError> {
    decode_stream_with(bytes, decode_one_regalloc)
}

/// Decode one canonical [`StoreWorldTypedInst`] from the front of `bytes`.
pub fn decode_one_store_world(
    bytes: &[u8],
) -> Result<(StoreWorldTypedInst, usize), LapDecodeError> {
    if bytes.is_empty() {
        return Err(LapDecodeError::EmptyInput);
    }
    if let Ok((base, len)) = decode_one_regalloc(bytes) {
        return Ok((StoreWorldTypedInst::Base(base), len));
    }
    let mut cur = LapCursor::new(bytes);
    if cur.peek() == Some(0x86) {
        cur.read_u8("xchg")?;
        let modrm_off = cur.pos();
        let modrm = cur.read_u8("xchg modrm")?;
        if modrm == 0xe0 {
            return Ok((StoreWorldTypedInst::XchgAlAh, cur.pos()));
        }
        return Err(LapDecodeError::InvalidModRm {
            offset: modrm_off,
            modrm,
            reason: "expected 86 E0 for XchgAlAh",
        });
    }
    let rex = cur.maybe_read_rex();
    let Some(r) = rex else {
        return Err(LapDecodeError::UnknownOpcode {
            offset: 0,
            byte: bytes[0],
        });
    };
    if !r.w {
        return Err(LapDecodeError::InvalidPrefix {
            offset: 0,
            reason: "StoreWorldTypedInst extension requires REX.W",
        });
    }
    let op_off = cur.pos();
    let op = cur.read_u8("0x0f")?;
    if op != 0x0f {
        return Err(LapDecodeError::UnknownOpcode {
            offset: op_off,
            byte: op,
        });
    }
    let op2_off = cur.pos();
    let op2 = cur.read_u8("0x0f op2")?;
    if op2 != 0xb6 && op2 != 0xb7 {
        return Err(LapDecodeError::UnknownOpcode {
            offset: op2_off,
            byte: op2,
        });
    }
    let modrm_off = cur.pos();
    let modrm = cur.read_u8("movzx64 modrm")?;
    let dst = gpr_from_parts((modrm >> 3) & 7, r.r);
    if (modrm >> 6) == 3 {
        if op2 == 0xb6 && (modrm & 7) == 0 && !r.x && !r.b {
            return Ok((StoreWorldTypedInst::MovzxAl64 { dst }, cur.pos()));
        }
        return Err(LapDecodeError::InvalidModRm {
            offset: modrm_off,
            modrm,
            reason: "expected REX.W 0F B6 ModRM(11, dst, 0) for MovzxAl64",
        });
    }
    let mem = decode_mem_operand(&mut cur, modrm, modrm_off, r.x, r.b)?;
    if let DecodedMem::Idx {
        base,
        idx,
        scale: SibScale::Scale1,
        disp,
    } = mem
    {
        if is_zero_sib_disp(base, disp) {
            let width = if op2 == 0xb6 {
                RexWSubWidth::U8
            } else {
                RexWSubWidth::U16
            };
            return Ok((
                StoreWorldTypedInst::LoadMemIdxSubRexW {
                    width,
                    dst,
                    base,
                    idx,
                },
                cur.pos(),
            ));
        }
    }
    Err(LapDecodeError::InvalidModRm {
        offset: modrm_off,
        modrm,
        reason: "expected zero-disp SIB for LoadMemIdxSubRexW",
    })
}

/// Decode a complete machine-code stream into [`StoreWorldTypedInst`] instructions fail-closed.
pub fn decode_stream_store_world(
    bytes: &[u8],
) -> Result<Vec<StoreWorldTypedInst>, LapDecodeError> {
    decode_stream_with(bytes, decode_one_store_world)
}

/// Decode one canonical [`SuperoptTypedInst`] from the front of `bytes`.
pub fn decode_one_superopt(bytes: &[u8]) -> Result<(SuperoptTypedInst, usize), LapDecodeError> {
    if bytes.is_empty() {
        return Err(LapDecodeError::EmptyInput);
    }
    if let Ok((base, len)) = decode_one_regalloc(bytes) {
        return Ok((SuperoptTypedInst::Base(base), len));
    }
    let mut cur = LapCursor::new(bytes);
    let b0 = cur.peek().ok_or(LapDecodeError::EmptyInput)?;

    // 1. VEX-encoded AVX2 instructions in SuperoptTypedInst
    if b0 == 0xc4 || b0 == 0xc5 {
        let vex = decode_vex(&mut cur)?;
        let op_off = cur.pos();
        let op = cur.read_u8("VEX opcode")?;
        if vex.map == 1 && !vex.w {
            if !vex.l && vex.pp == 0 && op == 0x77 && vex.vvvv == 0 && !vex.r_ext && !vex.x_ext && !vex.b_ext {
                return Ok((SuperoptTypedInst::Vzeroupper, cur.pos()));
            }
            if vex.l && vex.pp == 0x02 && vex.vvvv == 0 && (op == 0x6f || op == 0x7f) {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("vmovdqu modrm")?;
                let yreg = ymm_from_parts((modrm >> 3) & 7, vex.r_ext);
                let mem = decode_mem_operand(&mut cur, modrm, modrm_off, vex.x_ext, vex.b_ext)?;
                let inst = match (op, mem) {
                    (0x6f, DecodedMem::Disp { base, disp }) if base != Gpr::Rbp => {
                        SuperoptTypedInst::VmovdquLoad {
                            dst: yreg,
                            base,
                            disp,
                        }
                    }
                    (
                        0x6f,
                        DecodedMem::Idx {
                            base,
                            idx,
                            scale: SibScale::Scale1,
                            disp,
                        },
                    ) if is_zero_sib_disp(base, disp) => SuperoptTypedInst::VmovdquLoadIdx {
                        dst: yreg,
                        base,
                        idx,
                    },
                    (0x7f, DecodedMem::Disp { base, disp }) if base != Gpr::Rbp => {
                        SuperoptTypedInst::VmovdquStore {
                            base,
                            disp,
                            src: yreg,
                        }
                    }
                    (
                        0x7f,
                        DecodedMem::Idx {
                            base,
                            idx,
                            scale: SibScale::Scale1,
                            disp,
                        },
                    ) if is_zero_sib_disp(base, disp) => SuperoptTypedInst::VmovdquStoreIdx {
                        base,
                        idx,
                        src: yreg,
                    },
                    _ => {
                        return Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "unsupported vmovdqu memory operand",
                        });
                    }
                };
                return Ok((inst, cur.pos()));
            }
            if vex.l && vex.pp == 0x01 && !vex.x_ext && (op == 0xfe || op == 0xef) {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("ymm alu modrm")?;
                if (modrm >> 6) != 3 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "vpaddd/vpxor requires mod=11",
                    });
                }
                let dst = ymm_from_parts((modrm >> 3) & 7, vex.r_ext);
                let src1 = Ymm::ALL[(vex.vvvv & 0x0f) as usize];
                let src2 = ymm_from_parts(modrm & 7, vex.b_ext);
                let inst = if op == 0xfe {
                    SuperoptTypedInst::Vpaddd { dst, src1, src2 }
                } else {
                    SuperoptTypedInst::Vpxor { dst, src1, src2 }
                };
                return Ok((inst, cur.pos()));
            }
        }
        return Err(LapDecodeError::UnknownOpcode {
            offset: op_off,
            byte: op,
        });
    }

    // 2. 0x66 prefix: U16 StoreMemIdxDisp (nonzero disp)
    if b0 == 0x66 {
        cur.read_u8("0x66")?;
        let rex = cur.maybe_read_rex();
        if rex.is_some_and(|r| r.w) {
            return Err(LapDecodeError::InvalidPrefix {
                offset: 1,
                reason: "REX.W invalid after 0x66",
            });
        }
        let op_off = cur.pos();
        let op = cur.read_u8("0x66 op")?;
        if op != 0x89 {
            return Err(LapDecodeError::UnknownOpcode {
                offset: op_off,
                byte: op,
            });
        }
        let modrm_off = cur.pos();
        let modrm = cur.read_u8("0x66 89 modrm")?;
        let src = gpr_from_parts((modrm >> 3) & 7, rex.is_some_and(|r| r.r));
        let mem = decode_mem_operand(
            &mut cur,
            modrm,
            modrm_off,
            rex.is_some_and(|r| r.x),
            rex.is_some_and(|r| r.b),
        )?;
        if let DecodedMem::Idx {
            base,
            idx,
            scale: SibScale::Scale1,
            disp,
        } = mem
        {
            check_opt_rex_exact(rex, src.is_ext(), idx.is_ext(), base.is_ext(), false, 1)?;
            return Ok((
                SuperoptTypedInst::StoreMemIdxDisp {
                    width: MemWidth::U16,
                    base,
                    idx,
                    disp,
                    src,
                },
                cur.pos(),
            ));
        }
        return Err(LapDecodeError::InvalidModRm {
            offset: modrm_off,
            modrm,
            reason: "expected scale=1 SIB for SuperoptTypedInst U16 store",
        });
    }

    // 3. Optional REX scalar superopt instructions
    let rex = cur.maybe_read_rex();
    let w = rex.is_some_and(|r| r.w);
    let r_ext = rex.is_some_and(|r| r.r);
    let x_ext = rex.is_some_and(|r| r.x);
    let b_ext = rex.is_some_and(|r| r.b);

    let op_off = cur.pos();
    let op = cur.read_u8("opcode")?;
    match op {
        0x89 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("mov32/store modrm")?;
            let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
            if (modrm >> 6) == 3 {
                if w {
                    return Err(LapDecodeError::NonCanonicalEncoding {
                        offset: 0,
                        reason: "64-bit MovRR belongs to RegAllocInst",
                    });
                }
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_opt_rex_exact(rex, src.is_ext(), false, dst.is_ext(), false, 0)?;
                return Ok((SuperoptTypedInst::Mov32ZextRR { dst, src }, cur.pos()));
            }
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            if let DecodedMem::Idx {
                base,
                idx,
                scale: SibScale::Scale1,
                disp,
            } = mem
            {
                let width = if w {
                    check_rex_w_exact(rex, src.is_ext(), idx.is_ext(), base.is_ext(), 0)?;
                    MemWidth::U64
                } else {
                    check_opt_rex_exact(rex, src.is_ext(), idx.is_ext(), base.is_ext(), false, 0)?;
                    MemWidth::U32
                };
                return Ok((
                    SuperoptTypedInst::StoreMemIdxDisp {
                        width,
                        base,
                        idx,
                        disp,
                        src,
                    },
                    cur.pos(),
                ));
            }
            Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "unsupported 0x89 form in SuperoptTypedInst",
            })
        }
        0x88 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on 0x88",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("u8 store modrm")?;
            let reg_low3 = (modrm >> 3) & 7;
            if rex.is_none() && reg_low3 >= 4 {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "high-byte register (ah/ch/dh/bh) invalid",
                });
            }
            let src = gpr_from_parts(reg_low3, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            if let DecodedMem::Idx {
                base,
                idx,
                scale: SibScale::Scale1,
                disp,
            } = mem
            {
                check_opt_rex_exact(
                    rex,
                    src.is_ext(),
                    idx.is_ext(),
                    base.is_ext(),
                    src.enc() >= 4,
                    0,
                )?;
                return Ok((
                    SuperoptTypedInst::StoreMemIdxDisp {
                        width: MemWidth::U8,
                        base,
                        idx,
                        disp,
                        src,
                    },
                    cur.pos(),
                ));
            }
            Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "unsupported 0x88 form in SuperoptTypedInst",
            })
        }
        0x8b => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("load idx disp modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            if let DecodedMem::Idx {
                base,
                idx,
                scale: SibScale::Scale1,
                disp,
            } = mem
            {
                let width = if w {
                    check_rex_w_exact(rex, dst.is_ext(), idx.is_ext(), base.is_ext(), 0)?;
                    MemWidth::U64
                } else {
                    check_opt_rex_exact(rex, dst.is_ext(), idx.is_ext(), base.is_ext(), false, 0)?;
                    MemWidth::U32
                };
                return Ok((
                    SuperoptTypedInst::LoadMemIdxDisp {
                        width,
                        dst,
                        base,
                        idx,
                        disp,
                    },
                    cur.pos(),
                ));
            }
            Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "unsupported 0x8B form in SuperoptTypedInst",
            })
        }
        0x0f => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on SuperoptTypedInst 0F B6/B7",
                });
            }
            let op2_off = cur.pos();
            let op2 = cur.read_u8("0x0f op2")?;
            let width = match op2 {
                0xb6 => MemWidth::U8,
                0xb7 => MemWidth::U16,
                _ => {
                    return Err(LapDecodeError::UnknownOpcode {
                        offset: op2_off,
                        byte: op2,
                    });
                }
            };
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("movzx idx disp modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            if let DecodedMem::Idx {
                base,
                idx,
                scale: SibScale::Scale1,
                disp,
            } = mem
            {
                check_opt_rex_exact(rex, dst.is_ext(), idx.is_ext(), base.is_ext(), false, 0)?;
                return Ok((
                    SuperoptTypedInst::LoadMemIdxDisp {
                        width,
                        dst,
                        base,
                        idx,
                        disp,
                    },
                    cur.pos(),
                ));
            }
            Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "unsupported 0F B6/B7 form in SuperoptTypedInst",
            })
        }
        0x6b | 0x69 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("imul imm modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "imul rri requires mod=11",
                });
            }
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let src = gpr_from_parts(modrm & 7, b_ext);
            if w {
                check_rex_w_exact(rex, dst.is_ext(), false, src.is_ext(), 0)?;
                if op == 0x6b {
                    let imm8 = cur.read_i8("imul imm8")?;
                    Ok((SuperoptTypedInst::ImulRRI8 { dst, src, imm8 }, cur.pos()))
                } else {
                    let imm32 = cur.read_i32_le("imul imm32")?;
                    Ok((SuperoptTypedInst::ImulRRI32 { dst, src, imm32 }, cur.pos()))
                }
            } else {
                check_opt_rex_exact(rex, dst.is_ext(), false, src.is_ext(), false, 0)?;
                if op == 0x6b {
                    let imm8 = cur.read_i8("imul32 imm8")?;
                    Ok((SuperoptTypedInst::Imul32RRI8 { dst, src, imm8 }, cur.pos()))
                } else {
                    let imm32 = cur.read_i32_le("imul32 imm32")?;
                    Ok((SuperoptTypedInst::Imul32RRI32 { dst, src, imm32 }, cur.pos()))
                }
            }
        }
        0x01 | 0x09 | 0x21 | 0x29 | 0x31 => {
            if w {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: 0,
                    reason: "64-bit AluRR belongs to RegAllocInst",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("alu32 rr modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Alu32RR requires mod=11",
                });
            }
            let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let dst = gpr_from_parts(modrm & 7, b_ext);
            check_opt_rex_exact(rex, src.is_ext(), false, dst.is_ext(), false, 0)?;
            let alu_op = AluOp::from_rr_opcode(op).ok_or(LapDecodeError::UnknownOpcode {
                offset: op_off,
                byte: op,
            })?;
            Ok((
                SuperoptTypedInst::Alu32RR {
                    op: alu_op,
                    dst,
                    src,
                },
                cur.pos(),
            ))
        }
        0x83 | 0x81 => {
            if w {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: 0,
                    reason: "64-bit 0x81/0x83 belongs to RegAllocInst",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("alu32 ri modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Alu32RI requires mod=11",
                });
            }
            let alu_op =
                AluOp::from_ri_subop((modrm >> 3) & 7).ok_or(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 32-bit 0x81/0x83 subop in SuperoptTypedInst",
                })?;
            let dst = gpr_from_parts(modrm & 7, b_ext);
            check_opt_rex_exact(rex, false, false, dst.is_ext(), false, 0)?;
            if op == 0x83 {
                let imm8 = cur.read_i8("alu32 imm8")?;
                Ok((
                    SuperoptTypedInst::Alu32RI8 {
                        op: alu_op,
                        dst,
                        imm8,
                    },
                    cur.pos(),
                ))
            } else {
                let imm32 = cur.read_i32_le("alu32 imm32")?;
                Ok((
                    SuperoptTypedInst::Alu32RI32 {
                        op: alu_op,
                        dst,
                        imm32,
                    },
                    cur.pos(),
                ))
            }
        }
        0xd1 | 0xc1 | 0xd3 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("rot modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "rotate requires mod=11",
                });
            }
            let subop = (modrm >> 3) & 7;
            let dst = gpr_from_parts(modrm & 7, b_ext);
            if w {
                check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
                match (op, subop) {
                    (0xd1, 0) => Ok((SuperoptTypedInst::Rol64One(dst), cur.pos())),
                    (0xd1, 1) => Ok((SuperoptTypedInst::Ror64One(dst), cur.pos())),
                    (0xd3, 0) => Ok((SuperoptTypedInst::Rol64Cl(dst), cur.pos())),
                    (0xc1, 0) => {
                        let shamt_off = cur.pos();
                        let shamt = cur.read_u8("rol64 imm8")?;
                        if shamt > 63 {
                            return Err(LapDecodeError::InvalidImmediate {
                                offset: shamt_off,
                                reason: "rol64 imm8 > 63",
                            });
                        }
                        Ok((SuperoptTypedInst::Rol64Imm8 { dst, shamt }, cur.pos()))
                    }
                    _ => Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 64-bit rotate subop",
                    }),
                }
            } else {
                check_opt_rex_exact(rex, false, false, dst.is_ext(), false, 0)?;
                match (op, subop) {
                    (0xd1, 0) => Ok((SuperoptTypedInst::Rol32One(dst), cur.pos())),
                    (0xd1, 1) => Ok((SuperoptTypedInst::Ror32One(dst), cur.pos())),
                    (0xc1, 0) => {
                        let shamt_off = cur.pos();
                        let shamt = cur.read_u8("rol32 imm8")?;
                        if shamt > 31 {
                            return Err(LapDecodeError::InvalidImmediate {
                                offset: shamt_off,
                                reason: "rol32 imm8 > 31",
                            });
                        }
                        Ok((SuperoptTypedInst::Rol32Imm8 { dst, shamt }, cur.pos()))
                    }
                    _ => Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 32-bit rotate subop in SuperoptTypedInst",
                    }),
                }
            }
        }
        0xf7 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("neg64 modrm")?;
            if (modrm & 0xf8) != 0xd8 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "SuperoptTypedInst 0xF7 requires /3 (Neg64)",
                });
            }
            let r = gpr_from_parts(modrm & 7, b_ext);
            check_rex_w_exact(rex, false, false, r.is_ext(), 0)?;
            Ok((SuperoptTypedInst::Neg64(r), cur.pos()))
        }
        0x8d => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("lea modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            match mem {
                DecodedMem::Disp { base, disp } => {
                    if base == Gpr::Rbp {
                        return Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "LeaDisp forbids base=rbp",
                        });
                    }
                    check_rex_w_exact(rex, dst.is_ext(), false, base.is_ext(), 0)?;
                    Ok((SuperoptTypedInst::LeaDisp { dst, base, disp }, cur.pos()))
                }
                DecodedMem::Idx {
                    base,
                    idx,
                    scale: SibScale::Scale1,
                    disp,
                } => {
                    check_rex_w_exact(rex, dst.is_ext(), idx.is_ext(), base.is_ext(), 0)?;
                    Ok((
                        SuperoptTypedInst::LeaIdxDisp {
                            dst,
                            base,
                            idx,
                            disp,
                        },
                        cur.pos(),
                    ))
                }
                _ => Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "LeaIdxDisp requires scale=1",
                }),
            }
        }
        _ => Err(LapDecodeError::UnknownOpcode {
            offset: op_off,
            byte: op,
        }),
    }
}

/// Decode a complete machine-code stream into [`SuperoptTypedInst`] instructions fail-closed.
pub fn decode_stream_superopt(bytes: &[u8]) -> Result<Vec<SuperoptTypedInst>, LapDecodeError> {
    decode_stream_with(bytes, decode_one_superopt)
}

/// Decode one canonical [`Avx2TypedInst`] (a.k.a. [`LapInst`]) from the front of `bytes`.
pub fn decode_one_avx2(bytes: &[u8]) -> Result<(Avx2TypedInst, usize), LapDecodeError> {
    if bytes.is_empty() {
        return Err(LapDecodeError::EmptyInput);
    }
    if let Ok((superopt, len)) = decode_one_superopt(bytes) {
        return Ok((Avx2TypedInst::Superopt(superopt), len));
    }
    let mut cur = LapCursor::new(bytes);
    let b0 = cur.peek().ok_or(LapDecodeError::EmptyInput)?;

    // 1. Single-byte Nop1 and short EAX ALU imm32
    if b0 == 0x90 {
        cur.read_u8("nop")?;
        return Ok((Avx2TypedInst::Nop1, cur.pos()));
    }
    if let Some(op) = AluOp::from_eax_imm32_opcode(b0) {
        cur.read_u8("alu32 eax imm32")?;
        let imm32 = cur.read_i32_le("eax imm32")?;
        return Ok((Avx2TypedInst::Alu32EaxImm32 { op, imm32 }, cur.pos()));
    }

    // 2. 0xF3 prefix: Popcnt32, Popcnt64, Tzcnt64
    if b0 == 0xf3 {
        cur.read_u8("0xf3")?;
        let rex = cur.maybe_read_rex();
        let w = rex.is_some_and(|r| r.w);
        let r_ext = rex.is_some_and(|r| r.r);
        let b_ext = rex.is_some_and(|r| r.b);
        let op_off = cur.pos();
        let op = cur.read_u8("0xf3 0x0f")?;
        if op != 0x0f {
            return Err(LapDecodeError::UnknownOpcode {
                offset: op_off,
                byte: op,
            });
        }
        let op2_off = cur.pos();
        let op2 = cur.read_u8("0xf3 0x0f op2")?;
        let modrm_off = cur.pos();
        let modrm = cur.read_u8("popcnt/tzcnt modrm")?;
        if (modrm >> 6) != 3 {
            return Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "popcnt/tzcnt requires mod=11",
            });
        }
        let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
        let src = gpr_from_parts(modrm & 7, b_ext);
        return match (op2, w) {
            (0xb8, false) => {
                check_opt_rex_exact(rex, dst.is_ext(), false, src.is_ext(), false, 1)?;
                Ok((Avx2TypedInst::Popcnt32 { dst, src }, cur.pos()))
            }
            (0xb8, true) => {
                check_rex_w_exact(rex, dst.is_ext(), false, src.is_ext(), 1)?;
                Ok((Avx2TypedInst::Popcnt64 { dst, src }, cur.pos()))
            }
            (0xbc, true) => {
                check_rex_w_exact(rex, dst.is_ext(), false, src.is_ext(), 1)?;
                Ok((Avx2TypedInst::Tzcnt64 { dst, src }, cur.pos()))
            }
            _ => Err(LapDecodeError::UnknownOpcode {
                offset: op2_off,
                byte: op2,
            }),
        };
    }

    // 3. 0xC4 / 0xC5 VEX instructions in Avx2TypedInst
    if b0 == 0xc4 || b0 == 0xc5 {
        let vex = decode_vex(&mut cur)?;
        let op_off = cur.pos();
        let op = cur.read_u8("VEX opcode")?;
        let modrm_off = cur.pos();
        let modrm = cur.read_u8("VEX modrm")?;
        if (modrm >> 6) != 3 || vex.x_ext {
            return Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "Avx2TypedInst VEX extensions require mod=11 and x_ext=0",
            });
        }
        let reg_low3 = (modrm >> 3) & 7;
        let rm_low3 = modrm & 7;
        let inst = match (vex.map, vex.w, vex.l, vex.pp, op) {
            (2, true, false, 0x00, 0xf3) if !vex.r_ext && reg_low3 == 1 => {
                Avx2TypedInst::Blsr64 {
                    dst: Gpr::ALL[(vex.vvvv & 0x0f) as usize],
                    src: gpr_from_parts(rm_low3, vex.b_ext),
                }
            }
            (2, true, false, 0x03, 0xf7) => Avx2TypedInst::Shrx64 {
                dst: gpr_from_parts(reg_low3, vex.r_ext),
                src: gpr_from_parts(rm_low3, vex.b_ext),
                count: Gpr::ALL[(vex.vvvv & 0x0f) as usize],
            },
            (1, false, false, 0x01, 0x6e) if vex.vvvv == 0 => Avx2TypedInst::VmovdFromGpr32 {
                dst: xmm_from_parts(reg_low3, vex.r_ext),
                src: gpr_from_parts(rm_low3, vex.b_ext),
            },
            (1, true, false, 0x01, 0x6e) if vex.vvvv == 0 => Avx2TypedInst::VmovqFromGpr64 {
                dst: xmm_from_parts(reg_low3, vex.r_ext),
                src: gpr_from_parts(rm_low3, vex.b_ext),
            },
            (2, false, true, 0x01, 0x78) if vex.vvvv == 0 => Avx2TypedInst::VpbroadcastbYmm {
                dst: ymm_from_parts(reg_low3, vex.r_ext),
                src: xmm_from_parts(rm_low3, vex.b_ext),
            },
            (1, false, false, 0x01, 0x6c) => Avx2TypedInst::VpunpcklqdqXmm {
                dst: xmm_from_parts(reg_low3, vex.r_ext),
                src1: Xmm::ALL[(vex.vvvv & 0x0f) as usize],
                src2: xmm_from_parts(rm_low3, vex.b_ext),
            },
            (3, false, true, 0x01, 0x38) => {
                let imm_off = cur.pos();
                let imm8 = cur.read_u8("vinserti128 imm8")?;
                if imm8 > 1 {
                    return Err(LapDecodeError::InvalidImmediate {
                        offset: imm_off,
                        reason: "vinserti128 lane select imm8 > 1",
                    });
                }
                Avx2TypedInst::Vinserti128 {
                    dst: ymm_from_parts(reg_low3, vex.r_ext),
                    src1: Ymm::ALL[(vex.vvvv & 0x0f) as usize],
                    src2: xmm_from_parts(rm_low3, vex.b_ext),
                    imm8,
                }
            }
            (1, false, false, 0x01, 0xef) => Avx2TypedInst::VpxorXmm {
                dst: xmm_from_parts(reg_low3, vex.r_ext),
                src1: Xmm::ALL[(vex.vvvv & 0x0f) as usize],
                src2: xmm_from_parts(rm_low3, vex.b_ext),
            },
            (1, false, true, 0x01, 0x71) if !vex.r_ext && reg_low3 == 2 => {
                let imm8 = cur.read_u8("vpsrlw imm8")?;
                Avx2TypedInst::VpsrlwYmmImm8 {
                    dst: Ymm::ALL[(vex.vvvv & 0x0f) as usize],
                    src: ymm_from_parts(rm_low3, vex.b_ext),
                    imm8,
                }
            }
            (1, false, true, 0x01, 0xdb) => Avx2TypedInst::VpandYmm {
                dst: ymm_from_parts(reg_low3, vex.r_ext),
                src1: Ymm::ALL[(vex.vvvv & 0x0f) as usize],
                src2: ymm_from_parts(rm_low3, vex.b_ext),
            },
            (2, false, true, 0x01, 0x00) => Avx2TypedInst::VpshufbYmm {
                dst: ymm_from_parts(reg_low3, vex.r_ext),
                src1: Ymm::ALL[(vex.vvvv & 0x0f) as usize],
                src2: ymm_from_parts(rm_low3, vex.b_ext),
            },
            (1, false, true, 0x01, 0x74) => Avx2TypedInst::VpcmpeqbYmm {
                dst: ymm_from_parts(reg_low3, vex.r_ext),
                src1: Ymm::ALL[(vex.vvvv & 0x0f) as usize],
                src2: ymm_from_parts(rm_low3, vex.b_ext),
            },
            (1, false, true, 0x01, 0xd7) if vex.vvvv == 0 => Avx2TypedInst::VpmovmskbYmm {
                dst: gpr_from_parts(reg_low3, vex.r_ext),
                src: ymm_from_parts(rm_low3, vex.b_ext),
            },
            (1, true, false, 0x03, 0x93) if vex.vvvv == 0 && !vex.b_ext => {
                Avx2TypedInst::KmovqToGpr {
                    dst: gpr_from_parts(reg_low3, vex.r_ext),
                    src: opmask_from_low3(rm_low3),
                }
            }
            (1, true, false, 0x03, 0x92) if vex.vvvv == 0 && !vex.r_ext => {
                Avx2TypedInst::KmovqFromGpr {
                    dst: opmask_from_low3(reg_low3),
                    src: gpr_from_parts(rm_low3, vex.b_ext),
                }
            }
            _ => {
                return Err(LapDecodeError::UnknownOpcode {
                    offset: op_off,
                    byte: op,
                });
            }
        };
        return Ok((inst, cur.pos()));
    }

    // 4. 0x62 EVEX-512 instructions
    if b0 == 0x62 {
        let evex = decode_evex512(&mut cur)?;
        let op_off = cur.pos();
        let op = cur.read_u8("EVEX opcode")?;
        let modrm_off = cur.pos();
        let modrm = cur.read_u8("EVEX modrm")?;
        if (evex.map, evex.w, evex.pp, op) == (1, false, 0x03, 0x6f) && evex.vvvv == 0 {
            let dst = zmm_from_parts((modrm >> 3) & 7, evex.r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, evex.x_ext, evex.b_ext)?;
            if let DecodedMem::Idx {
                base,
                idx,
                scale: SibScale::Scale1,
                disp,
            } = mem
            {
                if is_zero_sib_disp(base, disp) {
                    let mask = if evex.mask_reg == 0 {
                        None
                    } else {
                        Some((opmask_from_low3(evex.mask_reg), evex.zeroing))
                    };
                    return Ok((
                        Avx2TypedInst::Vmovdqu8ZmmLoadIdx {
                            dst,
                            base,
                            idx,
                            mask,
                        },
                        cur.pos(),
                    ));
                }
            }
            return Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "Vmovdqu8ZmmLoadIdx requires zero-disp SIB",
            });
        }
        if (modrm >> 6) != 3 || evex.x_ext || evex.zeroing {
            return Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "register EVEX instruction requires mod=11, x_ext=0, z=0",
            });
        }
        let reg_low3 = (modrm >> 3) & 7;
        let rm_low3 = modrm & 7;
        let inst = match (evex.map, evex.w, evex.pp, op) {
            (2, false, 0x01, 0x7a) if evex.vvvv == 0 && evex.mask_reg == 0 => {
                Avx2TypedInst::VpbroadcastbZmmFromGpr {
                    dst: zmm_from_parts(reg_low3, evex.r_ext),
                    src: gpr_from_parts(rm_low3, evex.b_ext),
                }
            }
            (3, true, 0x01, 0x43) if evex.mask_reg == 0 => {
                let imm8 = cur.read_u8("vshufi64x2 imm8")?;
                Avx2TypedInst::Vshufi64x2Zmm {
                    dst: zmm_from_parts(reg_low3, evex.r_ext),
                    src1: Zmm::ALL[(evex.vvvv & 0x0f) as usize],
                    src2: zmm_from_parts(rm_low3, evex.b_ext),
                    imm8,
                }
            }
            (1, false, 0x01, 0x71)
                if !evex.r_ext && reg_low3 == 2 && evex.mask_reg == 0 =>
            {
                let imm8 = cur.read_u8("vpsrlw zmm imm8")?;
                Avx2TypedInst::VpsrlwZmmImm8 {
                    dst: Zmm::ALL[(evex.vvvv & 0x0f) as usize],
                    src: zmm_from_parts(rm_low3, evex.b_ext),
                    imm8,
                }
            }
            (1, true, 0x01, 0xdb) if evex.mask_reg == 0 => Avx2TypedInst::VpandqZmm {
                dst: zmm_from_parts(reg_low3, evex.r_ext),
                src1: Zmm::ALL[(evex.vvvv & 0x0f) as usize],
                src2: zmm_from_parts(rm_low3, evex.b_ext),
            },
            (2, false, 0x01, 0x00) if evex.mask_reg == 0 => Avx2TypedInst::VpshufbZmm {
                dst: zmm_from_parts(reg_low3, evex.r_ext),
                src1: Zmm::ALL[(evex.vvvv & 0x0f) as usize],
                src2: zmm_from_parts(rm_low3, evex.b_ext),
            },
            (2, false, 0x01, 0x26) if !evex.r_ext => Avx2TypedInst::VptestmbZmm {
                dst: opmask_from_low3(reg_low3),
                src1: Zmm::ALL[(evex.vvvv & 0x0f) as usize],
                src2: zmm_from_parts(rm_low3, evex.b_ext),
                mask: if evex.mask_reg == 0 {
                    None
                } else {
                    Some(opmask_from_low3(evex.mask_reg))
                },
            },
            (1, false, 0x01, 0x74) if !evex.r_ext => Avx2TypedInst::VpcmpeqbZmm {
                dst: opmask_from_low3(reg_low3),
                src1: Zmm::ALL[(evex.vvvv & 0x0f) as usize],
                src2: zmm_from_parts(rm_low3, evex.b_ext),
                mask: if evex.mask_reg == 0 {
                    None
                } else {
                    Some(opmask_from_low3(evex.mask_reg))
                },
            },
            _ => {
                return Err(LapDecodeError::UnknownOpcode {
                    offset: op_off,
                    byte: op,
                });
            }
        };
        return Ok((inst, cur.pos()));
    }

    // 5. 0x66 prefix: U16 scaled store
    if b0 == 0x66 {
        cur.read_u8("0x66")?;
        let rex = cur.maybe_read_rex();
        if rex.is_some_and(|r| r.w) {
            return Err(LapDecodeError::InvalidPrefix {
                offset: 1,
                reason: "REX.W invalid after 0x66",
            });
        }
        let op_off = cur.pos();
        let op = cur.read_u8("0x66 op")?;
        if op != 0x89 {
            return Err(LapDecodeError::UnknownOpcode {
                offset: op_off,
                byte: op,
            });
        }
        let modrm_off = cur.pos();
        let modrm = cur.read_u8("0x66 scaled store modrm")?;
        let src = gpr_from_parts((modrm >> 3) & 7, rex.is_some_and(|r| r.r));
        let mem = decode_mem_operand(
            &mut cur,
            modrm,
            modrm_off,
            rex.is_some_and(|r| r.x),
            rex.is_some_and(|r| r.b),
        )?;
        if let DecodedMem::Idx {
            base,
            idx,
            scale,
            disp,
        } = mem
        {
            check_opt_rex_exact(rex, src.is_ext(), idx.is_ext(), base.is_ext(), false, 1)?;
            return Ok((
                Avx2TypedInst::StoreMemIdxScaledDisp {
                    width: MemWidth::U16,
                    base,
                    idx,
                    scale,
                    disp,
                    src,
                },
                cur.pos(),
            ));
        }
        return Err(LapDecodeError::InvalidModRm {
            offset: modrm_off,
            modrm,
            reason: "expected scaled SIB for 0x66 0x89 in Avx2TypedInst",
        });
    }

    // 6. Optional REX scalar LAP extensions
    let rex = cur.maybe_read_rex();
    let w = rex.is_some_and(|r| r.w);
    let r_ext = rex.is_some_and(|r| r.r);
    let x_ext = rex.is_some_and(|r| r.x);
    let b_ext = rex.is_some_and(|r| r.b);

    let op_off = cur.pos();
    let op = cur.read_u8("opcode")?;
    match op {
        0x0f => {
            let op2_off = cur.pos();
            let op2 = cur.read_u8("0x0f op2")?;
            if let Some(cc) = CondCode::from_cmovcc_op2(op2) {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("cmovcc modrm")?;
                if (modrm >> 6) != 3 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "Cmovcc64 requires mod=11",
                    });
                }
                let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
                let src = gpr_from_parts(modrm & 7, b_ext);
                check_rex_w_exact(rex, dst.is_ext(), false, src.is_ext(), 0)?;
                return Ok((Avx2TypedInst::Cmovcc64 { cc, dst, src }, cur.pos()));
            }
            if let Some(cc) = CondCode::from_setcc_op2(op2) {
                if w {
                    return Err(LapDecodeError::InvalidPrefix {
                        offset: 0,
                        reason: "REX.W invalid on SetccReg8",
                    });
                }
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("setcc8 modrm")?;
                if (modrm & 0xf8) != 0xc0 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "SetccReg8 requires mod=11, reg=0",
                    });
                }
                let rm_low3 = modrm & 7;
                if rex.is_none() && rm_low3 >= 4 {
                    return Err(LapDecodeError::NonCanonicalEncoding {
                        offset: modrm_off,
                        reason: "high-byte register invalid on SetccReg8",
                    });
                }
                let dst = gpr_from_parts(rm_low3, b_ext);
                check_opt_rex_exact(rex, false, false, dst.is_ext(), dst.enc() >= 4, 0)?;
                return Ok((Avx2TypedInst::SetccReg8 { cc, dst }, cur.pos()));
            }
            match op2 {
                0x1f => {
                    if rex.is_some() {
                        return Err(LapDecodeError::NonCanonicalEncoding {
                            offset: 0,
                            reason: "REX invalid on Nop4/Nop8",
                        });
                    }
                    let modrm_off = cur.pos();
                    let modrm = cur.read_u8("nop modrm")?;
                    if modrm == 0x40 {
                        let d = cur.read_u8("nop4 disp8")?;
                        if d == 0x00 {
                            return Ok((Avx2TypedInst::Nop4, cur.pos()));
                        }
                    } else if modrm == 0x84 {
                        let sib = cur.read_u8("nop8 sib")?;
                        let d32 = cur.read_u32_le("nop8 disp32")?;
                        if sib == 0x00 && d32 == 0 {
                            return Ok((Avx2TypedInst::Nop8, cur.pos()));
                        }
                    }
                    Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported multi-byte NOP",
                    })
                }
                0xae => {
                    if rex.is_some() {
                        return Err(LapDecodeError::NonCanonicalEncoding {
                            offset: 0,
                            reason: "REX invalid on lfence/sfence",
                        });
                    }
                    let modrm_off = cur.pos();
                    let modrm = cur.read_u8("fence modrm")?;
                    match modrm {
                        0xe8 => Ok((Avx2TypedInst::Lfence, cur.pos())),
                        0xf8 => Ok((Avx2TypedInst::Sfence, cur.pos())),
                        _ => Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "expected 0xE8 (lfence) or 0xF8 (sfence)",
                        }),
                    }
                }
                0xb6 | 0xb7 => {
                    let modrm_off = cur.pos();
                    let modrm = cur.read_u8("0f b6/b7 modrm")?;
                    let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
                    if w && op2 == 0xb6 && (modrm >> 6) == 3 && (modrm & 7) == 0 {
                        check_rex_w_exact(rex, dst.is_ext(), false, false, 0)?;
                        return Ok((Avx2TypedInst::MovzxAl64 { dst }, cur.pos()));
                    }
                    if w {
                        return Err(LapDecodeError::InvalidPrefix {
                            offset: 0,
                            reason: "REX.W invalid on scaled movzx load",
                        });
                    }
                    let width = if op2 == 0xb6 {
                        MemWidth::U8
                    } else {
                        MemWidth::U16
                    };
                    let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                    if let DecodedMem::Idx {
                        base,
                        idx,
                        scale,
                        disp,
                    } = mem
                    {
                        check_opt_rex_exact(
                            rex,
                            dst.is_ext(),
                            idx.is_ext(),
                            base.is_ext(),
                            false,
                            0,
                        )?;
                        return Ok((
                            Avx2TypedInst::LoadMemIdxScaledDisp {
                                width,
                                dst,
                                base,
                                idx,
                                scale,
                                disp,
                            },
                            cur.pos(),
                        ));
                    }
                    Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 0F B6/B7 form in Avx2TypedInst",
                    })
                }
                _ => Err(LapDecodeError::UnknownOpcode {
                    offset: op2_off,
                    byte: op2,
                }),
            }
        }
        0x99 => {
            check_rex_w_exact(rex, false, false, false, 0)?;
            Ok((Avx2TypedInst::Cqo, cur.pos()))
        }
        0x03 | 0x13 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("add/adc mem modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            if let DecodedMem::Idx {
                base,
                idx,
                scale: SibScale::Scale1,
                disp,
            } = mem
            {
                check_rex_w_exact(rex, dst.is_ext(), idx.is_ext(), base.is_ext(), 0)?;
                let inst = if op == 0x03 {
                    Avx2TypedInst::Add64FromMemIdxDisp {
                        dst,
                        base,
                        idx,
                        disp,
                    }
                } else {
                    Avx2TypedInst::Adc64FromMemIdxDisp {
                        dst,
                        base,
                        idx,
                        disp,
                    }
                };
                return Ok((inst, cur.pos()));
            }
            Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "Add64/Adc64FromMemIdxDisp requires scale=1 SIB",
            })
        }
        0x39 => {
            if w {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: 0,
                    reason: "64-bit CmpRR belongs to RegAllocInst",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("cmp32 rr modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Cmp32RR requires mod=11",
                });
            }
            let rhs = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let lhs = gpr_from_parts(modrm & 7, b_ext);
            check_opt_rex_exact(rex, rhs.is_ext(), false, lhs.is_ext(), false, 0)?;
            Ok((Avx2TypedInst::Cmp32RR { lhs, rhs }, cur.pos()))
        }
        0x80 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on Cmp8RI8",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("cmp8 ri8 modrm")?;
            if (modrm & 0xf8) != 0xf8 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Cmp8RI8 requires mod=11, reg=7",
                });
            }
            let rm_low3 = modrm & 7;
            if rex.is_none() && rm_low3 >= 4 {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "high-byte register invalid on Cmp8RI8",
                });
            }
            let lhs = gpr_from_parts(rm_low3, b_ext);
            check_opt_rex_exact(rex, false, false, lhs.is_ext(), lhs.enc() >= 4, 0)?;
            let imm8 = cur.read_u8("cmp8 imm8")?;
            Ok((Avx2TypedInst::Cmp8RI8 { lhs, imm8 }, cur.pos()))
        }
        0x83 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("adc/cmp32 ri8 modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "0x83 in Avx2TypedInst requires mod=11",
                });
            }
            let subop = (modrm >> 3) & 7;
            let dst = gpr_from_parts(modrm & 7, b_ext);
            let imm8 = cur.read_i8("imm8")?;
            match (w, subop) {
                (true, 2) => {
                    check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
                    Ok((Avx2TypedInst::Adc64RI8 { dst, imm8 }, cur.pos()))
                }
                (false, 2) => {
                    check_opt_rex_exact(rex, false, false, dst.is_ext(), false, 0)?;
                    Ok((Avx2TypedInst::Adc32RI8 { dst, imm8 }, cur.pos()))
                }
                (false, 7) => {
                    check_opt_rex_exact(rex, false, false, dst.is_ext(), false, 0)?;
                    Ok((Avx2TypedInst::Cmp32RI8 { lhs: dst, imm8 }, cur.pos()))
                }
                _ => Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0x83 subop in Avx2TypedInst",
                }),
            }
        }
        0x81 => {
            if w {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: 0,
                    reason: "64-bit 0x81 belongs to RegAllocInst",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("cmp32 ri32 modrm")?;
            if (modrm & 0xf8) != 0xf8 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Cmp32RI32 requires mod=11, reg=7",
                });
            }
            let lhs = gpr_from_parts(modrm & 7, b_ext);
            check_opt_rex_exact(rex, false, false, lhs.is_ext(), false, 0)?;
            let imm32 = cur.read_i32_le("cmp32 imm32")?;
            Ok((Avx2TypedInst::Cmp32RI32 { lhs, imm32 }, cur.pos()))
        }
        0x85 => {
            if w {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: 0,
                    reason: "64-bit TestSelf belongs to RegAllocInst",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("test32 modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Test32Self requires mod=11",
                });
            }
            let r1 = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let r2 = gpr_from_parts(modrm & 7, b_ext);
            if r1 != r2 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Test32Self requires reg == rm",
                });
            }
            check_opt_rex_exact(rex, r1.is_ext(), false, r1.is_ext(), false, 0)?;
            Ok((Avx2TypedInst::Test32Self(r1), cur.pos()))
        }
        0xc1 => {
            if w {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: 0,
                    reason: "64-bit 0xC1 belongs to RegAllocInst/SuperoptTypedInst",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("shift32 modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Shift32Imm8 requires mod=11",
                });
            }
            let shift_op = ShiftOp::from_subop((modrm >> 3) & 7).ok_or(
                LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Shift32Imm8 requires /4 (shl) or /5 (shr)",
                },
            )?;
            let dst = gpr_from_parts(modrm & 7, b_ext);
            check_opt_rex_exact(rex, false, false, dst.is_ext(), false, 0)?;
            let shamt_off = cur.pos();
            let shamt = cur.read_u8("shift32 imm8")?;
            if shamt > 31 {
                return Err(LapDecodeError::InvalidImmediate {
                    offset: shamt_off,
                    reason: "shift32 imm8 > 31",
                });
            }
            Ok((
                Avx2TypedInst::Shift32Imm8 {
                    op: shift_op,
                    dst,
                    shamt,
                },
                cur.pos(),
            ))
        }
        0xf7 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("f7 modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Not32/Idiv64 requires mod=11",
                });
            }
            let subop = (modrm >> 3) & 7;
            let r = gpr_from_parts(modrm & 7, b_ext);
            match (w, subop) {
                (false, 2) => {
                    check_opt_rex_exact(rex, false, false, r.is_ext(), false, 0)?;
                    Ok((Avx2TypedInst::Not32(r), cur.pos()))
                }
                (true, 7) => {
                    check_rex_w_exact(rex, false, false, r.is_ext(), 0)?;
                    Ok((Avx2TypedInst::Idiv64(r), cur.pos()))
                }
                _ => Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0xF7 subop in Avx2TypedInst",
                }),
            }
        }
        0xff => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("ff modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "DecReg/IncReg32 requires mod=11",
                });
            }
            let subop = (modrm >> 3) & 7;
            let r = gpr_from_parts(modrm & 7, b_ext);
            match (w, subop) {
                (true, 1) => {
                    check_rex_w_exact(rex, false, false, r.is_ext(), 0)?;
                    Ok((Avx2TypedInst::DecReg(r), cur.pos()))
                }
                (false, 0) => {
                    check_opt_rex_exact(rex, false, false, r.is_ext(), false, 0)?;
                    Ok((Avx2TypedInst::IncReg32(r), cur.pos()))
                }
                _ => Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0xFF subop in Avx2TypedInst",
                }),
            }
        }
        0xc6 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on StoreMemIdxImm8",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("c6 modrm")?;
            if ((modrm >> 3) & 7) != 0 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "StoreMemIdxImm8 requires /0",
                });
            }
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            if let DecodedMem::Idx {
                base,
                idx,
                scale: SibScale::Scale1,
                disp,
            } = mem
            {
                if is_zero_sib_disp(base, disp) {
                    check_opt_rex_exact(rex, false, idx.is_ext(), base.is_ext(), false, 0)?;
                    let imm8 = cur.read_u8("store imm8")?;
                    return Ok((Avx2TypedInst::StoreMemIdxImm8 { base, idx, imm8 }, cur.pos()));
                }
            }
            Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "StoreMemIdxImm8 requires zero-disp scale=1 SIB",
            })
        }
        0x88 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on u8 scaled store",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("u8 scaled store modrm")?;
            let reg_low3 = (modrm >> 3) & 7;
            if rex.is_none() && reg_low3 >= 4 {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "high-byte register invalid on u8 scaled store",
                });
            }
            let src = gpr_from_parts(reg_low3, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            if let DecodedMem::Idx {
                base,
                idx,
                scale,
                disp,
            } = mem
            {
                check_opt_rex_exact(
                    rex,
                    src.is_ext(),
                    idx.is_ext(),
                    base.is_ext(),
                    src.enc() >= 4,
                    0,
                )?;
                return Ok((
                    Avx2TypedInst::StoreMemIdxScaledDisp {
                        width: MemWidth::U8,
                        base,
                        idx,
                        scale,
                        disp,
                        src,
                    },
                    cur.pos(),
                ));
            }
            Err(LapDecodeError::InvalidModRm {
                offset: modrm_off,
                modrm,
                reason: "unsupported 0x88 form in Avx2TypedInst",
            })
        }
        0x8b => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("load rbp/scaled modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            match mem {
                DecodedMem::Disp {
                    base: Gpr::Rbp,
                    disp: DispKind::Disp32(disp32),
                } => {
                    check_rex_w_exact(rex, dst.is_ext(), false, false, 0)?;
                    Ok((Avx2TypedInst::LoadRbpDisp32 { dst, disp32 }, cur.pos()))
                }
                DecodedMem::Idx {
                    base,
                    idx,
                    scale,
                    disp,
                } => {
                    let width = if w {
                        check_rex_w_exact(rex, dst.is_ext(), idx.is_ext(), base.is_ext(), 0)?;
                        MemWidth::U64
                    } else {
                        check_opt_rex_exact(
                            rex,
                            dst.is_ext(),
                            idx.is_ext(),
                            base.is_ext(),
                            false,
                            0,
                        )?;
                        MemWidth::U32
                    };
                    Ok((
                        Avx2TypedInst::LoadMemIdxScaledDisp {
                            width,
                            dst,
                            base,
                            idx,
                            scale,
                            disp,
                        },
                        cur.pos(),
                    ))
                }
                _ => Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0x8B form in Avx2TypedInst",
                }),
            }
        }
        0x89 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("store rbp/scaled modrm")?;
            let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_mem_operand(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            match mem {
                DecodedMem::Disp {
                    base: Gpr::Rbp,
                    disp: DispKind::Disp32(disp32),
                } => {
                    check_rex_w_exact(rex, src.is_ext(), false, false, 0)?;
                    Ok((Avx2TypedInst::StoreRbpDisp32 { disp32, src }, cur.pos()))
                }
                DecodedMem::Idx {
                    base,
                    idx,
                    scale,
                    disp,
                } => {
                    if w && scale == SibScale::Scale8 && is_zero_sib_disp(base, disp) {
                        check_rex_w_exact(rex, src.is_ext(), idx.is_ext(), base.is_ext(), 0)?;
                        return Ok((Avx2TypedInst::StoreMemIdxScale8 { base, idx, src }, cur.pos()));
                    }
                    let width = if w {
                        check_rex_w_exact(rex, src.is_ext(), idx.is_ext(), base.is_ext(), 0)?;
                        MemWidth::U64
                    } else {
                        check_opt_rex_exact(
                            rex,
                            src.is_ext(),
                            idx.is_ext(),
                            base.is_ext(),
                            false,
                            0,
                        )?;
                        MemWidth::U32
                    };
                    Ok((
                        Avx2TypedInst::StoreMemIdxScaledDisp {
                            width,
                            base,
                            idx,
                            scale,
                            disp,
                            src,
                        },
                        cur.pos(),
                    ))
                }
                _ => Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0x89 form in Avx2TypedInst",
                }),
            }
        }
        _ => Err(LapDecodeError::UnknownOpcode {
            offset: op_off,
            byte: op,
        }),
    }
}

/// Decode a complete machine-code stream into [`Avx2TypedInst`] instructions fail-closed.
pub fn decode_stream_avx2(bytes: &[u8]) -> Result<Vec<Avx2TypedInst>, LapDecodeError> {
    decode_stream_with(bytes, decode_one_avx2)
}

/// Decode one top-level unified [`LapInst`] from the front of `bytes`.
pub fn decode_one_lap(bytes: &[u8]) -> Result<(LapInst, usize), LapDecodeError> {
    decode_one_avx2(bytes)
}

/// Decode a complete machine-code stream into unified [`LapInst`] instructions fail-closed.
pub fn decode_stream_lap(bytes: &[u8]) -> Result<Vec<LapInst>, LapDecodeError> {
    decode_stream_avx2(bytes)
}

type LapDecodeOneFn<I> = fn(&[u8]) -> Result<(I, usize), LapDecodeError>;

fn decode_stream_with<I>(
    bytes: &[u8],
    decode_one: LapDecodeOneFn<I>,
) -> Result<Vec<I>, LapDecodeError> {
    let mut out = Vec::new();
    let mut offset = 0usize;
    while offset < bytes.len() {
        let (inst, consumed) = decode_one(&bytes[offset..]).map_err(|err| shift_decode_err(err, offset))?;
        if consumed == 0 {
            return Err(LapDecodeError::InvalidPrefix {
                offset,
                reason: "decoder consumed 0 bytes",
            });
        }
        out.push(inst);
        offset += consumed;
    }
    Ok(out)
}

fn shift_decode_err(err: LapDecodeError, base_off: usize) -> LapDecodeError {
    match err {
        LapDecodeError::EmptyInput => LapDecodeError::EmptyInput,
        LapDecodeError::UnexpectedEof { offset, needed } => LapDecodeError::UnexpectedEof {
            offset: base_off + offset,
            needed,
        },
        LapDecodeError::UnknownOpcode { offset, byte } => LapDecodeError::UnknownOpcode {
            offset: base_off + offset,
            byte,
        },
        LapDecodeError::InvalidPrefix { offset, reason } => LapDecodeError::InvalidPrefix {
            offset: base_off + offset,
            reason,
        },
        LapDecodeError::InvalidModRm {
            offset,
            modrm,
            reason,
        } => LapDecodeError::InvalidModRm {
            offset: base_off + offset,
            modrm,
            reason,
        },
        LapDecodeError::InvalidSib {
            offset,
            sib,
            reason,
        } => LapDecodeError::InvalidSib {
            offset: base_off + offset,
            sib,
            reason,
        },
        LapDecodeError::InvalidImmediate { offset, reason } => LapDecodeError::InvalidImmediate {
            offset: base_off + offset,
            reason,
        },
        LapDecodeError::NonCanonicalEncoding { offset, reason } => {
            LapDecodeError::NonCanonicalEncoding {
                offset: base_off + offset,
                reason,
            }
        }
    }
}


// ============================================================================
// Adapted LAP Bidirectional OS Hardware-Bridge Specification (`OsBridgeInst`)
// ============================================================================
//
// Strictly bidirectional single-specification encoder + fail-closed decoder
// covering 100% of x86-64 system/hardware-bridge instructions emitted by
// `pure_noble_os` (PVH, NOS-4, NOS-7, NOS-10, R5-HW, UEFI PE32+, Composed-Root,
// R5-Composed).
//
// **NO `Raw` constructor exists.** Every instruction variant shares core LAP
// tables (`Gpr`, `AluOp`, `ShiftOp`, `CondCode`, `SibScale`, `DispKind`,
// `RexPrefix`, `ALU_OP_SPECS`, `SHIFT_OP_SPECS`, `COND_CODE_SPECS`) and
// satisfies exact structural roundtrip:
// `decode_one_os_bridge(&inst.encode_to_vec()?) == Ok((inst, len))`.

/// Legacy x86 high-byte registers (`ah`, `ch`, `dh`, `bh`), encodable only without REX.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum HighByteReg {
    Ah = 4,
    Ch = 5,
    Dh = 6,
    Bh = 7,
}

impl HighByteReg {
    pub const ALL: [Self; 4] = [Self::Ah, Self::Ch, Self::Dh, Self::Bh];

    const fn enc(self) -> u8 {
        self as u8
    }

    const fn from_enc(enc: u8) -> Option<Self> {
        match enc {
            4 => Some(Self::Ah),
            5 => Some(Self::Ch),
            6 => Some(Self::Dh),
            7 => Some(Self::Bh),
            _ => None,
        }
    }
}

/// Architectural x86-64 data/stack segment registers writable via `mov sreg, r32`.
/// (`cs` is intentionally unrepresentable because `mov cs, r` faults `#UD`.)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum DataSegReg {
    Es = 0,
    Ss = 2,
    Ds = 3,
    Fs = 4,
    Gs = 5,
}

impl DataSegReg {
    pub const ALL: [Self; 5] = [Self::Es, Self::Ss, Self::Ds, Self::Fs, Self::Gs];

    const fn enc(self) -> u8 {
        self as u8
    }

    const fn from_enc(enc: u8) -> Option<Self> {
        match enc {
            0 => Some(Self::Es),
            2 => Some(Self::Ss),
            3 => Some(Self::Ds),
            4 => Some(Self::Fs),
            5 => Some(Self::Gs),
            _ => None,
        }
    }
}

/// Architectural x86-64 control registers accessible via `mov r64, crN` / `mov crN, r64`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum CtrlReg {
    Cr0 = 0,
    Cr2 = 2,
    Cr3 = 3,
    Cr4 = 4,
}

impl CtrlReg {
    pub const ALL: [Self; 4] = [Self::Cr0, Self::Cr2, Self::Cr3, Self::Cr4];

    const fn enc(self) -> u8 {
        self as u8
    }

    const fn from_enc(enc: u8) -> Option<Self> {
        match enc {
            0 => Some(Self::Cr0),
            2 => Some(Self::Cr2),
            3 => Some(Self::Cr3),
            4 => Some(Self::Cr4),
            _ => None,
        }
    }
}

/// Condition code for OS bridge branches (all 10 [`CondCode`] values plus `Sign` `js`/`0x78`/`0x88`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BridgeCond {
    Cond(CondCode),
    Sign,
}

impl BridgeCond {
    pub const ALL: [Self; 11] = [
        Self::Cond(CondCode::Eq),
        Self::Cond(CondCode::Ne),
        Self::Cond(CondCode::Ult),
        Self::Cond(CondCode::Uge),
        Self::Cond(CondCode::Ule),
        Self::Cond(CondCode::Ugt),
        Self::Cond(CondCode::Slt),
        Self::Cond(CondCode::Sge),
        Self::Cond(CondCode::Sle),
        Self::Cond(CondCode::Sgt),
        Self::Sign,
    ];

    const fn nibble(self) -> u8 {
        match self {
            Self::Cond(cc) => cc.nibble(),
            Self::Sign => 0x8,
        }
    }

    const fn from_nibble(nibble: u8) -> Option<Self> {
        if nibble == 0x8 {
            Some(Self::Sign)
        } else if let Some(cc) = CondCode::from_nibble(nibble) {
            Some(Self::Cond(cc))
        } else {
            None
        }
    }

    pub const fn jcc_rel8_op(self) -> u8 {
        0x70 | self.nibble()
    }

    pub const fn jcc_rel32_op2(self) -> u8 {
        0x80 | self.nibble()
    }
}

/// 16-, 32-, or 64-bit word operand width (excludes 8-bit where architecturally distinct).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WordWidth {
    W16,
    W32,
    W64,
}

/// Zero-extension source width (`u8` -> `0F B6`, `u16` -> `0F B7`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZxSrcWidth {
    U8,
    U16,
}

/// Port I/O output width (`out dx, al/ax/eax`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortIoWidth {
    U8,
    U16,
    U32,
}

/// x86-64 string operation mnemonic (`movs`, `stos`, `lods`, `cmps`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StringOp {
    Movs,
    Stos,
    Lods,
    Cmps,
}

/// General x86-64 memory addressing mode for [`OsBridgeInst`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BridgeMem {
    /// `[base + disp]` (`rbp`/`r13` with zero offset MUST use `DispKind::Disp8(0)`).
    BaseDisp { base: Gpr, disp: DispKind },
    /// `[base + idx * scale + disp]` (`idx != rsp`; `rbp`/`r13` requires non-`Zero` disp).
    Sib {
        base: Gpr,
        idx: Gpr,
        scale: SibScale,
        disp: DispKind,
    },
    /// RIP-relative `[rip + disp32]` (`ModRM mod=00 rm=5, disp32`).
    RipRel { disp32: i32 },
    /// 32-bit sign-extended absolute `[ds:disp32]` (`ModRM mod=00 rm=4, SIB=0x25, disp32`).
    Abs32 { disp32: i32 },
}

impl BridgeMem {
    /// Construct shortest canonical `[base + disp]` addressing (`rbp`/`r13` at 0 uses `Disp8(0)`).
    pub const fn base_disp(base: Gpr, disp: i32) -> Self {
        let dk = if disp == 0 && base.low3() != 5 {
            DispKind::Zero
        } else if disp >= -128 && disp <= 127 {
            DispKind::Disp8(disp as i8)
        } else {
            DispKind::Disp32(disp)
        };
        Self::BaseDisp { base, disp: dk }
    }

    /// Construct shortest canonical `[base + idx * scale + disp]`.
    pub const fn sib_disp(base: Gpr, idx: Gpr, scale: SibScale, disp: i32) -> Self {
        let dk = if disp == 0 && base.low3() != 5 {
            DispKind::Zero
        } else if disp >= -128 && disp <= 127 {
            DispKind::Disp8(disp as i8)
        } else {
            DispKind::Disp32(disp)
        };
        Self::Sib {
            base,
            idx,
            scale,
            disp: dk,
        }
    }

    fn validate(self) -> Result<(), X86ExtEncodeError> {
        match self {
            Self::BaseDisp { base, disp } => {
                if disp == DispKind::Zero && base.low3() == 5 {
                    return Err(X86ExtEncodeError::InvalidOsBridgeOperand {
                        reason: "BridgeMem::BaseDisp with rbp/r13 requires Disp8(0), not Zero",
                    });
                }
                Ok(())
            }
            Self::Sib {
                base,
                idx,
                scale: _,
                disp,
            } => {
                validate_sib_idx(idx)?;
                if disp == DispKind::Zero && base.low3() == 5 {
                    return Err(X86ExtEncodeError::InvalidOsBridgeOperand {
                        reason: "BridgeMem::Sib with rbp/r13 requires Disp8(0), not Zero",
                    });
                }
                Ok(())
            }
            Self::RipRel { .. } | Self::Abs32 { .. } => Ok(()),
        }
    }

    const fn rex_x(self) -> bool {
        match self {
            Self::Sib { idx, .. } => idx.is_ext(),
            Self::BaseDisp { .. } | Self::RipRel { .. } | Self::Abs32 { .. } => false,
        }
    }

    const fn rex_b(self) -> bool {
        match self {
            Self::BaseDisp { base, .. } | Self::Sib { base, .. } => base.is_ext(),
            Self::RipRel { .. } | Self::Abs32 { .. } => false,
        }
    }

    fn push_tail(self, out: &mut Vec<u8>, reg_low3: u8) {
        let reg_bits = (reg_low3 & 7) << 3;
        match self {
            Self::BaseDisp { base, disp } => push_disp_tail(out, reg_low3, base, disp),
            Self::Sib {
                base,
                idx,
                scale,
                disp,
            } => {
                let sib = (scale.bits() << 6) | (idx.low3() << 3) | base.low3();
                match disp {
                    DispKind::Zero => {
                        out.push(0x04 | reg_bits);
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
            Self::RipRel { disp32 } => {
                out.push(0x05 | reg_bits);
                out.extend_from_slice(&disp32.to_le_bytes());
            }
            Self::Abs32 { disp32 } => {
                out.push(0x04 | reg_bits);
                out.push(0x25);
                out.extend_from_slice(&disp32.to_le_bytes());
            }
        }
    }
}

fn decode_bridge_mem(
    cur: &mut LapCursor<'_>,
    modrm: u8,
    modrm_off: usize,
    x_ext: bool,
    b_ext: bool,
) -> Result<BridgeMem, LapDecodeError> {
    let mod_bits = modrm >> 6;
    let rm_low3 = modrm & 7;
    if mod_bits == 3 {
        return Err(LapDecodeError::InvalidModRm {
            offset: modrm_off,
            modrm,
            reason: "expected memory ModRM (mod != 11)",
        });
    }
    if rm_low3 != 4 {
        if x_ext {
            return Err(LapDecodeError::NonCanonicalEncoding {
                offset: modrm_off,
                reason: "REX.X set without SIB byte",
            });
        }
        if mod_bits == 0 && rm_low3 == 5 {
            if b_ext {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "REX.B must be clear on RIP-relative addressing",
                });
            }
            let disp32 = cur.read_i32_le("rip-rel disp32")?;
            return Ok(BridgeMem::RipRel { disp32 });
        }
        let base = gpr_from_parts(rm_low3, b_ext);
        let disp = decode_disp_for_mod(cur, mod_bits)?;
        Ok(BridgeMem::BaseDisp { base, disp })
    } else {
        let sib_off = cur.pos();
        let sib = cur.read_u8("SIB")?;
        let scale_bits = sib >> 6;
        let idx_low3 = (sib >> 3) & 7;
        let base_low3 = sib & 7;
        if mod_bits == 0 && base_low3 == 5 {
            if sib == 0x25 && !x_ext && !b_ext {
                let disp32 = cur.read_i32_le("abs32 disp32")?;
                return Ok(BridgeMem::Abs32 { disp32 });
            }
            return Err(LapDecodeError::InvalidSib {
                offset: sib_off,
                sib,
                reason: "only SIB=0x25 (Abs32) is valid with mod=00 base=5",
            });
        }
        if idx_low3 == 4 && !x_ext {
            if scale_bits != 0 {
                return Err(LapDecodeError::InvalidSib {
                    offset: sib_off,
                    sib,
                    reason: "non-zero scale with no-index SIB (idx=rsp)",
                });
            }
            if base_low3 != 4 {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: sib_off,
                    reason: "unnecessary no-index SIB for non-rsp/r12 base",
                });
            }
            let base = gpr_from_parts(4, b_ext);
            let disp = decode_disp_for_mod(cur, mod_bits)?;
            return Ok(BridgeMem::BaseDisp { base, disp });
        }
        let scale = match scale_bits {
            0 => SibScale::Scale1,
            1 => SibScale::Scale2,
            2 => SibScale::Scale4,
            _ => SibScale::Scale8,
        };
        let idx = gpr_from_parts(idx_low3, x_ext);
        let base = gpr_from_parts(base_low3, b_ext);
        let disp = decode_disp_for_mod(cur, mod_bits)?;
        Ok(BridgeMem::Sib {
            base,
            idx,
            scale,
            disp,
        })
    }
}

/// Strictly bidirectional Adapted LAP instruction enum for OS hardware-bridge trampolines
/// (`pure_noble_os`). **NO `Raw` constructor exists.**
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OsBridgeInst {
    // --- Stack & Register/Immediate Moves ---
    PushReg(Gpr),
    PopReg(Gpr),
    PushImm8(i8),
    MovRR { width: MemWidth, dst: Gpr, src: Gpr },
    MovImm8 { dst: Gpr, imm8: u8 },
    MovHigh8Imm { dst: HighByteReg, imm8: u8 },
    MovImm16 { dst: Gpr, imm16: u16 },
    MovImm32Z { dst: Gpr, imm32: u32 },
    MovImm32S { dst: Gpr, imm32: i32 },
    MovImm64 { dst: Gpr, imm64: u64 },
    Movzx32FromReg { src_width: ZxSrcWidth, dst: Gpr, src: Gpr },
    XchgAcc { is_64: bool, reg: Gpr },
    XchgHighLow8(HighByteReg),
    Cmovcc64 { cc: CondCode, dst: Gpr, src: Gpr },
    SetccReg8 { cc: CondCode, dst: Gpr },

    // --- Memory Loads, Stores, Immediate Stores, LEA ---
    LoadMem { width: MemWidth, dst: Gpr, mem: BridgeMem },
    LoadMemZx32 { width: ZxSrcWidth, dst: Gpr, mem: BridgeMem },
    StoreMem { width: MemWidth, mem: BridgeMem, src: Gpr },
    StoreMemImm8 { mem: BridgeMem, imm8: u8 },
    StoreMemImm16 { mem: BridgeMem, imm16: u16 },
    StoreMemImm32 { mem: BridgeMem, imm32: u32 },
    StoreMemImm64S { mem: BridgeMem, imm32: i32 },
    Lea { is_64: bool, dst: Gpr, mem: BridgeMem },

    // --- ALU, Compare, Test, Shifts, Bit Ops, Inc/Dec/Neg/Not/Mul/Div ---
    AluRR { width: WordWidth, op: AluOp, dst: Gpr, src: Gpr },
    Alu64RegMem { op: AluOp, dst: Gpr, mem: BridgeMem },
    Alu64MemReg { op: AluOp, mem: BridgeMem, src: Gpr },
    AluAlImm8 { op: AluOp, imm8: u8 },
    AluAxImm16 { op: AluOp, imm16: u16 },
    AluEaxImm32 { op: AluOp, imm32: i32 },
    AluRaxImm32 { op: AluOp, imm32: i32 },
    AluR8Imm8 { op: AluOp, dst: Gpr, imm8: u8 },
    AluRI8 { width: WordWidth, op: AluOp, dst: Gpr, imm8: i8 },
    AluR16Imm16 { op: AluOp, dst: Gpr, imm16: u16 },
    AluRI32 { is_64: bool, op: AluOp, dst: Gpr, imm32: i32 },
    AluMem8Imm8 { op: AluOp, mem: BridgeMem, imm8: u8 },
    AluMemImm8 { is_64: bool, op: AluOp, mem: BridgeMem, imm8: i8 },
    AluMem32Imm32 { op: AluOp, mem: BridgeMem, imm32: i32 },
    Adc16RI8 { dst: Gpr, imm8: i8 },
    CmpRR { width: WordWidth, lhs: Gpr, rhs: Gpr },
    CmpMemReg { width: WordWidth, mem: BridgeMem, rhs: Gpr },
    CmpRegMem { is_64: bool, lhs: Gpr, mem: BridgeMem },
    CmpAlImm8(u8),
    CmpAxImm16(u16),
    CmpEaxImm32(i32),
    CmpRaxImm32(i32),
    CmpR8Imm8 { lhs: Gpr, imm8: u8 },
    CmpR16Imm16 { lhs: Gpr, imm16: u16 },
    CmpRI8 { width: WordWidth, lhs: Gpr, imm8: i8 },
    CmpRI32 { is_64: bool, lhs: Gpr, imm32: i32 },
    CmpMem8Imm8 { mem: BridgeMem, imm8: u8 },
    CmpMem16Imm16 { mem: BridgeMem, imm16: u16 },
    CmpMemImm8 { is_64: bool, mem: BridgeMem, imm8: i8 },
    CmpMemImm32 { is_64: bool, mem: BridgeMem, imm32: i32 },
    TestRR { width: MemWidth, lhs: Gpr, rhs: Gpr },
    TestAlImm8(u8),
    TestR8Imm8 { lhs: Gpr, imm8: u8 },
    TestRI32 { is_64: bool, lhs: Gpr, imm32: i32 },
    TestMem8Imm8 { mem: BridgeMem, imm8: u8 },
    TestMem32Imm32 { mem: BridgeMem, imm32: u32 },
    Shift8Imm8 { op: ShiftOp, dst: Gpr, shamt: u8 },
    ShiftImm8 { is_64: bool, op: ShiftOp, dst: Gpr, shamt: u8 },
    Shift64One { op: ShiftOp, dst: Gpr },
    Shift64Cl { op: ShiftOp, dst: Gpr },
    IncReg { is_64: bool, reg: Gpr },
    DecReg { is_64: bool, reg: Gpr },
    IncMem8 { mem: BridgeMem },
    IncMem64 { mem: BridgeMem },
    Neg64(Gpr),
    Not16(Gpr),
    Div64(Gpr),
    Imul64RegMem { dst: Gpr, mem: BridgeMem },
    Bt32RR { dst: Gpr, bit: Gpr },
    Bsf32RR { dst: Gpr, src: Gpr },
    Bts64Imm8 { dst: Gpr, bit: u8 },

    // --- Control Flow ---
    JccRel8 { cc: BridgeCond, rel8: i8 },
    JccRel32 { cc: BridgeCond, rel32: i32 },
    JmpRel8 { rel8: i8 },
    JmpRel32 { rel32: i32 },
    LoopRel8 { rel8: i8 },
    JrcxzRel8 { rel8: i8 },
    CallRel32 { rel32: i32 },
    CallReg64(Gpr),
    CallMem64 { mem: BridgeMem },
    Ret,

    // --- String Operations ---
    StringInst { rep: bool, op: StringOp, width: MemWidth },

    // --- Privileged / System / Port I/O / Memory Barriers ---
    Cli,
    Sti,
    Cld,
    Hlt,
    Pause,
    Lfence,
    Mfence,
    Sfence,
    Iretq,
    Rdmsr,
    Wrmsr,
    InDx { is_32: bool },
    OutDx { width: PortIoWidth },
    OutImm8Al { port: u8 },
    MovFromCr { dst: Gpr, cr: CtrlReg },
    MovToCr { cr: CtrlReg, src: Gpr },
    MovSegFromReg { seg: DataSegReg, src: Gpr },
    LidtMem { mem: BridgeMem },
    InvlpgMem { mem: BridgeMem },
}

fn push_word_prefix(out: &mut Vec<u8>, width: WordWidth, r: bool, x: bool, b: bool) {
    match width {
        WordWidth::W16 => {
            out.push(0x66);
            push_opt_rex_low(out, r, x, b, false);
        }
        WordWidth::W32 => push_opt_rex_low(out, r, x, b, false),
        WordWidth::W64 => out.push(rex_byte(true, r, x, b)),
    }
}

fn push_is64_prefix(out: &mut Vec<u8>, is_64: bool, r: bool, x: bool, b: bool) {
    if is_64 {
        out.push(rex_byte(true, r, x, b));
    } else {
        push_opt_rex_low(out, r, x, b, false);
    }
}

impl OsBridgeInst {
    /// Single fail-closed machine-code encoder for [`OsBridgeInst`].
    pub fn encode(&self, out: &mut Vec<u8>) -> Result<(), X86ExtEncodeError> {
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
            Self::PushImm8(imm8) => {
                out.extend_from_slice(&[0x6a, imm8 as u8]);
            }
            Self::MovRR { width, dst, src } => match width {
                MemWidth::U8 => {
                    push_opt_rex_low(
                        out,
                        src.is_ext(),
                        false,
                        dst.is_ext(),
                        src.enc() >= 4 || dst.enc() >= 4,
                    );
                    out.extend_from_slice(&[0x88, 0xc0 | (src.low3() << 3) | dst.low3()]);
                }
                MemWidth::U16 => {
                    push_word_prefix(out, WordWidth::W16, src.is_ext(), false, dst.is_ext());
                    out.extend_from_slice(&[0x89, 0xc0 | (src.low3() << 3) | dst.low3()]);
                }
                MemWidth::U32 => {
                    push_word_prefix(out, WordWidth::W32, src.is_ext(), false, dst.is_ext());
                    out.extend_from_slice(&[0x89, 0xc0 | (src.low3() << 3) | dst.low3()]);
                }
                MemWidth::U64 => {
                    push_word_prefix(out, WordWidth::W64, src.is_ext(), false, dst.is_ext());
                    out.extend_from_slice(&[0x89, 0xc0 | (src.low3() << 3) | dst.low3()]);
                }
            },
            Self::MovImm8 { dst, imm8 } => {
                push_opt_rex_low(out, false, false, dst.is_ext(), dst.enc() >= 4);
                out.extend_from_slice(&[0xb0 | dst.low3(), imm8]);
            }
            Self::MovHigh8Imm { dst, imm8 } => {
                out.extend_from_slice(&[0xb0 | dst.enc(), imm8]);
            }
            Self::MovImm16 { dst, imm16 } => {
                out.push(0x66);
                if dst.is_ext() {
                    out.push(0x41);
                }
                out.push(0xb8 | dst.low3());
                out.extend_from_slice(&imm16.to_le_bytes());
            }
            Self::MovImm32Z { dst, imm32 } => {
                if dst.is_ext() {
                    out.push(0x41);
                }
                out.push(0xb8 | dst.low3());
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::MovImm32S { dst, imm32 } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.extend_from_slice(&[0xc7, 0xc0 | dst.low3()]);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::MovImm64 { dst, imm64 } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.push(0xb8 | dst.low3());
                out.extend_from_slice(&imm64.to_le_bytes());
            }
            Self::Movzx32FromReg {
                src_width,
                dst,
                src,
            } => {
                let force_rex = matches!(src_width, ZxSrcWidth::U8) && src.enc() >= 4;
                push_opt_rex_low(out, dst.is_ext(), false, src.is_ext(), force_rex);
                let op2 = match src_width {
                    ZxSrcWidth::U8 => 0xb6,
                    ZxSrcWidth::U16 => 0xb7,
                };
                out.extend_from_slice(&[0x0f, op2, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::XchgAcc { is_64, reg } => {
                if reg == Gpr::Rax {
                    return Err(X86ExtEncodeError::InvalidOsBridgeOperand {
                        reason: "XchgAcc forbids Rax (0x90 is NOP)",
                    });
                }
                push_is64_prefix(out, is_64, false, false, reg.is_ext());
                out.push(0x90 | reg.low3());
            }
            Self::XchgHighLow8(reg) => {
                let lo = reg.enc() - 4;
                out.extend_from_slice(&[0x86, 0xc0 | (lo << 3) | reg.enc()]);
            }
            Self::Cmovcc64 { cc, dst, src } => {
                out.push(rex_byte(true, dst.is_ext(), false, src.is_ext()));
                out.extend_from_slice(&[
                    0x0f,
                    cc.cmovcc_op2(),
                    0xc0 | (dst.low3() << 3) | src.low3(),
                ]);
            }
            Self::SetccReg8 { cc, dst } => {
                push_opt_rex_low(out, false, false, dst.is_ext(), dst.enc() >= 4);
                out.extend_from_slice(&[0x0f, cc.setcc_op2(), 0xc0 | dst.low3()]);
            }
            Self::LoadMem { width, dst, mem } => {
                mem.validate()?;
                match width {
                    MemWidth::U8 => {
                        push_opt_rex_low(
                            out,
                            dst.is_ext(),
                            mem.rex_x(),
                            mem.rex_b(),
                            dst.enc() >= 4,
                        );
                        out.push(0x8a);
                    }
                    MemWidth::U16 => {
                        push_word_prefix(out, WordWidth::W16, dst.is_ext(), mem.rex_x(), mem.rex_b());
                        out.push(0x8b);
                    }
                    MemWidth::U32 => {
                        push_word_prefix(out, WordWidth::W32, dst.is_ext(), mem.rex_x(), mem.rex_b());
                        out.push(0x8b);
                    }
                    MemWidth::U64 => {
                        push_word_prefix(out, WordWidth::W64, dst.is_ext(), mem.rex_x(), mem.rex_b());
                        out.push(0x8b);
                    }
                }
                mem.push_tail(out, dst.low3());
            }
            Self::LoadMemZx32 { width, dst, mem } => {
                mem.validate()?;
                push_opt_rex_low(out, dst.is_ext(), mem.rex_x(), mem.rex_b(), false);
                let op2 = match width {
                    ZxSrcWidth::U8 => 0xb6,
                    ZxSrcWidth::U16 => 0xb7,
                };
                out.extend_from_slice(&[0x0f, op2]);
                mem.push_tail(out, dst.low3());
            }
            Self::StoreMem { width, mem, src } => {
                mem.validate()?;
                match width {
                    MemWidth::U8 => {
                        push_opt_rex_low(
                            out,
                            src.is_ext(),
                            mem.rex_x(),
                            mem.rex_b(),
                            src.enc() >= 4,
                        );
                        out.push(0x88);
                    }
                    MemWidth::U16 => {
                        push_word_prefix(out, WordWidth::W16, src.is_ext(), mem.rex_x(), mem.rex_b());
                        out.push(0x89);
                    }
                    MemWidth::U32 => {
                        push_word_prefix(out, WordWidth::W32, src.is_ext(), mem.rex_x(), mem.rex_b());
                        out.push(0x89);
                    }
                    MemWidth::U64 => {
                        push_word_prefix(out, WordWidth::W64, src.is_ext(), mem.rex_x(), mem.rex_b());
                        out.push(0x89);
                    }
                }
                mem.push_tail(out, src.low3());
            }
            Self::StoreMemImm8 { mem, imm8 } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.push(0xc6);
                mem.push_tail(out, 0);
                out.push(imm8);
            }
            Self::StoreMemImm16 { mem, imm16 } => {
                mem.validate()?;
                push_word_prefix(out, WordWidth::W16, false, mem.rex_x(), mem.rex_b());
                out.push(0xc7);
                mem.push_tail(out, 0);
                out.extend_from_slice(&imm16.to_le_bytes());
            }
            Self::StoreMemImm32 { mem, imm32 } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.push(0xc7);
                mem.push_tail(out, 0);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::StoreMemImm64S { mem, imm32 } => {
                mem.validate()?;
                out.push(rex_byte(true, false, mem.rex_x(), mem.rex_b()));
                out.push(0xc7);
                mem.push_tail(out, 0);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::Lea { is_64, dst, mem } => {
                mem.validate()?;
                push_is64_prefix(out, is_64, dst.is_ext(), mem.rex_x(), mem.rex_b());
                out.push(0x8d);
                mem.push_tail(out, dst.low3());
            }
            Self::AluRR {
                width,
                op,
                dst,
                src,
            } => {
                push_word_prefix(out, width, src.is_ext(), false, dst.is_ext());
                out.extend_from_slice(&[op.rr_opcode(), 0xc0 | (src.low3() << 3) | dst.low3()]);
            }
            Self::Alu64RegMem { op, dst, mem } => {
                mem.validate()?;
                out.push(rex_byte(true, dst.is_ext(), mem.rex_x(), mem.rex_b()));
                out.push(op.rr_opcode() + 2);
                mem.push_tail(out, dst.low3());
            }
            Self::Alu64MemReg { op, mem, src } => {
                mem.validate()?;
                out.push(rex_byte(true, src.is_ext(), mem.rex_x(), mem.rex_b()));
                out.push(op.rr_opcode());
                mem.push_tail(out, src.low3());
            }
            Self::AluAlImm8 { op, imm8 } => {
                out.extend_from_slice(&[op.eax_imm32_opcode() - 1, imm8]);
            }
            Self::AluAxImm16 { op, imm16 } => {
                out.extend_from_slice(&[0x66, op.eax_imm32_opcode()]);
                out.extend_from_slice(&imm16.to_le_bytes());
            }
            Self::AluEaxImm32 { op, imm32 } => {
                out.push(op.eax_imm32_opcode());
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::AluRaxImm32 { op, imm32 } => {
                out.extend_from_slice(&[0x48, op.eax_imm32_opcode()]);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::AluR8Imm8 { op, dst, imm8 } => {
                push_opt_rex_low(out, false, false, dst.is_ext(), dst.enc() >= 4);
                out.extend_from_slice(&[0x80, 0xc0 | (op.ri_subop() << 3) | dst.low3(), imm8]);
            }
            Self::AluRI8 {
                width,
                op,
                dst,
                imm8,
            } => {
                push_word_prefix(out, width, false, false, dst.is_ext());
                out.extend_from_slice(&[
                    0x83,
                    0xc0 | (op.ri_subop() << 3) | dst.low3(),
                    imm8 as u8,
                ]);
            }
            Self::AluR16Imm16 { op, dst, imm16 } => {
                push_word_prefix(out, WordWidth::W16, false, false, dst.is_ext());
                out.extend_from_slice(&[0x81, 0xc0 | (op.ri_subop() << 3) | dst.low3()]);
                out.extend_from_slice(&imm16.to_le_bytes());
            }
            Self::AluRI32 {
                is_64,
                op,
                dst,
                imm32,
            } => {
                push_is64_prefix(out, is_64, false, false, dst.is_ext());
                out.extend_from_slice(&[0x81, 0xc0 | (op.ri_subop() << 3) | dst.low3()]);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::AluMem8Imm8 { op, mem, imm8 } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.push(0x80);
                mem.push_tail(out, op.ri_subop());
                out.push(imm8);
            }
            Self::AluMemImm8 {
                is_64,
                op,
                mem,
                imm8,
            } => {
                mem.validate()?;
                push_is64_prefix(out, is_64, false, mem.rex_x(), mem.rex_b());
                out.push(0x83);
                mem.push_tail(out, op.ri_subop());
                out.push(imm8 as u8);
            }
            Self::AluMem32Imm32 { op, mem, imm32 } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.push(0x81);
                mem.push_tail(out, op.ri_subop());
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::Adc16RI8 { dst, imm8 } => {
                push_word_prefix(out, WordWidth::W16, false, false, dst.is_ext());
                out.extend_from_slice(&[0x83, 0xd0 | dst.low3(), imm8 as u8]);
            }
            Self::CmpRR { width, lhs, rhs } => {
                push_word_prefix(out, width, rhs.is_ext(), false, lhs.is_ext());
                out.extend_from_slice(&[0x39, 0xc0 | (rhs.low3() << 3) | lhs.low3()]);
            }
            Self::CmpMemReg { width, mem, rhs } => {
                mem.validate()?;
                push_word_prefix(out, width, rhs.is_ext(), mem.rex_x(), mem.rex_b());
                out.push(0x39);
                mem.push_tail(out, rhs.low3());
            }
            Self::CmpRegMem { is_64, lhs, mem } => {
                mem.validate()?;
                push_is64_prefix(out, is_64, lhs.is_ext(), mem.rex_x(), mem.rex_b());
                out.push(0x3b);
                mem.push_tail(out, lhs.low3());
            }
            Self::CmpAlImm8(imm8) => {
                out.extend_from_slice(&[0x3c, imm8]);
            }
            Self::CmpAxImm16(imm16) => {
                out.extend_from_slice(&[0x66, 0x3d]);
                out.extend_from_slice(&imm16.to_le_bytes());
            }
            Self::CmpEaxImm32(imm32) => {
                out.push(0x3d);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::CmpRaxImm32(imm32) => {
                out.extend_from_slice(&[0x48, 0x3d]);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::CmpR8Imm8 { lhs, imm8 } => {
                push_opt_rex_low(out, false, false, lhs.is_ext(), lhs.enc() >= 4);
                out.extend_from_slice(&[0x80, 0xf8 | lhs.low3(), imm8]);
            }
            Self::CmpR16Imm16 { lhs, imm16 } => {
                push_word_prefix(out, WordWidth::W16, false, false, lhs.is_ext());
                out.extend_from_slice(&[0x81, 0xf8 | lhs.low3()]);
                out.extend_from_slice(&imm16.to_le_bytes());
            }
            Self::CmpRI8 { width, lhs, imm8 } => {
                push_word_prefix(out, width, false, false, lhs.is_ext());
                out.extend_from_slice(&[0x83, 0xf8 | lhs.low3(), imm8 as u8]);
            }
            Self::CmpRI32 { is_64, lhs, imm32 } => {
                push_is64_prefix(out, is_64, false, false, lhs.is_ext());
                out.extend_from_slice(&[0x81, 0xf8 | lhs.low3()]);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::CmpMem8Imm8 { mem, imm8 } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.push(0x80);
                mem.push_tail(out, 7);
                out.push(imm8);
            }
            Self::CmpMem16Imm16 { mem, imm16 } => {
                mem.validate()?;
                push_word_prefix(out, WordWidth::W16, false, mem.rex_x(), mem.rex_b());
                out.push(0x81);
                mem.push_tail(out, 7);
                out.extend_from_slice(&imm16.to_le_bytes());
            }
            Self::CmpMemImm8 { is_64, mem, imm8 } => {
                mem.validate()?;
                push_is64_prefix(out, is_64, false, mem.rex_x(), mem.rex_b());
                out.push(0x83);
                mem.push_tail(out, 7);
                out.push(imm8 as u8);
            }
            Self::CmpMemImm32 {
                is_64,
                mem,
                imm32,
            } => {
                mem.validate()?;
                push_is64_prefix(out, is_64, false, mem.rex_x(), mem.rex_b());
                out.push(0x81);
                mem.push_tail(out, 7);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::TestRR { width, lhs, rhs } => match width {
                MemWidth::U8 => {
                    push_opt_rex_low(
                        out,
                        rhs.is_ext(),
                        false,
                        lhs.is_ext(),
                        rhs.enc() >= 4 || lhs.enc() >= 4,
                    );
                    out.extend_from_slice(&[0x84, 0xc0 | (rhs.low3() << 3) | lhs.low3()]);
                }
                MemWidth::U16 => {
                    push_word_prefix(out, WordWidth::W16, rhs.is_ext(), false, lhs.is_ext());
                    out.extend_from_slice(&[0x85, 0xc0 | (rhs.low3() << 3) | lhs.low3()]);
                }
                MemWidth::U32 => {
                    push_word_prefix(out, WordWidth::W32, rhs.is_ext(), false, lhs.is_ext());
                    out.extend_from_slice(&[0x85, 0xc0 | (rhs.low3() << 3) | lhs.low3()]);
                }
                MemWidth::U64 => {
                    push_word_prefix(out, WordWidth::W64, rhs.is_ext(), false, lhs.is_ext());
                    out.extend_from_slice(&[0x85, 0xc0 | (rhs.low3() << 3) | lhs.low3()]);
                }
            },
            Self::TestAlImm8(imm8) => {
                out.extend_from_slice(&[0xa8, imm8]);
            }
            Self::TestR8Imm8 { lhs, imm8 } => {
                push_opt_rex_low(out, false, false, lhs.is_ext(), lhs.enc() >= 4);
                out.extend_from_slice(&[0xf6, 0xc0 | lhs.low3(), imm8]);
            }
            Self::TestRI32 { is_64, lhs, imm32 } => {
                push_is64_prefix(out, is_64, false, false, lhs.is_ext());
                out.extend_from_slice(&[0xf7, 0xc0 | lhs.low3()]);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::TestMem8Imm8 { mem, imm8 } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.push(0xf6);
                mem.push_tail(out, 0);
                out.push(imm8);
            }
            Self::TestMem32Imm32 { mem, imm32 } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.push(0xf7);
                mem.push_tail(out, 0);
                out.extend_from_slice(&imm32.to_le_bytes());
            }
            Self::Shift8Imm8 { op, dst, shamt } => {
                if shamt > 7 {
                    return Err(X86ExtEncodeError::InvalidOsBridgeOperand {
                        reason: "8-bit shift immediate exceeds 0..=7",
                    });
                }
                push_opt_rex_low(out, false, false, dst.is_ext(), dst.enc() >= 4);
                out.extend_from_slice(&[0xc0, op.modrm_base() | dst.low3(), shamt]);
            }
            Self::ShiftImm8 {
                is_64,
                op,
                dst,
                shamt,
            } => {
                let max = if is_64 { 63 } else { 31 };
                if shamt > max {
                    return Err(if is_64 {
                        X86EncodeError::InvalidShiftAmount { shamt }.into()
                    } else {
                        X86ExtEncodeError::InvalidShift32Amount { shamt }
                    });
                }
                push_is64_prefix(out, is_64, false, false, dst.is_ext());
                out.extend_from_slice(&[0xc1, op.modrm_base() | dst.low3(), shamt]);
            }
            Self::Shift64One { op, dst } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.extend_from_slice(&[0xd1, op.modrm_base() | dst.low3()]);
            }
            Self::Shift64Cl { op, dst } => {
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.extend_from_slice(&[0xd3, op.modrm_base() | dst.low3()]);
            }
            Self::IncReg { is_64, reg } => {
                push_is64_prefix(out, is_64, false, false, reg.is_ext());
                out.extend_from_slice(&[0xff, 0xc0 | reg.low3()]);
            }
            Self::DecReg { is_64, reg } => {
                push_is64_prefix(out, is_64, false, false, reg.is_ext());
                out.extend_from_slice(&[0xff, 0xc8 | reg.low3()]);
            }
            Self::IncMem8 { mem } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.push(0xfe);
                mem.push_tail(out, 0);
            }
            Self::IncMem64 { mem } => {
                mem.validate()?;
                out.push(rex_byte(true, false, mem.rex_x(), mem.rex_b()));
                out.push(0xff);
                mem.push_tail(out, 0);
            }
            Self::Neg64(r) => {
                out.push(rex_byte(true, false, false, r.is_ext()));
                out.extend_from_slice(&[0xf7, 0xd8 | r.low3()]);
            }
            Self::Not16(r) => {
                push_word_prefix(out, WordWidth::W16, false, false, r.is_ext());
                out.extend_from_slice(&[0xf7, 0xd0 | r.low3()]);
            }
            Self::Div64(r) => {
                out.push(rex_byte(true, false, false, r.is_ext()));
                out.extend_from_slice(&[0xf7, 0xf0 | r.low3()]);
            }
            Self::Imul64RegMem { dst, mem } => {
                mem.validate()?;
                out.push(rex_byte(true, dst.is_ext(), mem.rex_x(), mem.rex_b()));
                out.extend_from_slice(&[0x0f, 0xaf]);
                mem.push_tail(out, dst.low3());
            }
            Self::Bt32RR { dst, bit } => {
                push_opt_rex_low(out, bit.is_ext(), false, dst.is_ext(), false);
                out.extend_from_slice(&[0x0f, 0xa3, 0xc0 | (bit.low3() << 3) | dst.low3()]);
            }
            Self::Bsf32RR { dst, src } => {
                push_opt_rex_low(out, dst.is_ext(), false, src.is_ext(), false);
                out.extend_from_slice(&[0x0f, 0xbc, 0xc0 | (dst.low3() << 3) | src.low3()]);
            }
            Self::Bts64Imm8 { dst, bit } => {
                if bit > 63 {
                    return Err(X86ExtEncodeError::InvalidOsBridgeOperand {
                        reason: "bts64 bit index exceeds 0..=63",
                    });
                }
                out.push(rex_byte(true, false, false, dst.is_ext()));
                out.extend_from_slice(&[0x0f, 0xba, 0xe8 | dst.low3(), bit]);
            }
            Self::JccRel8 { cc, rel8 } => {
                out.extend_from_slice(&[cc.jcc_rel8_op(), rel8 as u8]);
            }
            Self::JccRel32 { cc, rel32 } => {
                out.extend_from_slice(&[0x0f, cc.jcc_rel32_op2()]);
                out.extend_from_slice(&rel32.to_le_bytes());
            }
            Self::JmpRel8 { rel8 } => {
                out.extend_from_slice(&[0xeb, rel8 as u8]);
            }
            Self::JmpRel32 { rel32 } => {
                out.push(0xe9);
                out.extend_from_slice(&rel32.to_le_bytes());
            }
            Self::LoopRel8 { rel8 } => {
                out.extend_from_slice(&[0xe2, rel8 as u8]);
            }
            Self::JrcxzRel8 { rel8 } => {
                out.extend_from_slice(&[0xe3, rel8 as u8]);
            }
            Self::CallRel32 { rel32 } => {
                out.push(0xe8);
                out.extend_from_slice(&rel32.to_le_bytes());
            }
            Self::CallReg64(r) => {
                if r.is_ext() {
                    out.push(0x41);
                }
                out.extend_from_slice(&[0xff, 0xd0 | r.low3()]);
            }
            Self::CallMem64 { mem } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.push(0xff);
                mem.push_tail(out, 2);
            }
            Self::Ret => out.push(0xc3),
            Self::StringInst { rep, op, width } => {
                if rep {
                    out.push(0xf3);
                }
                match width {
                    MemWidth::U8 => {}
                    MemWidth::U16 => out.push(0x66),
                    MemWidth::U32 => {}
                    MemWidth::U64 => out.push(0x48),
                }
                let byte_op = match op {
                    StringOp::Movs => 0xa4,
                    StringOp::Cmps => 0xa6,
                    StringOp::Stos => 0xaa,
                    StringOp::Lods => 0xac,
                };
                out.push(if width == MemWidth::U8 {
                    byte_op
                } else {
                    byte_op + 1
                });
            }
            Self::Cli => out.push(0xfa),
            Self::Sti => out.push(0xfb),
            Self::Cld => out.push(0xfc),
            Self::Hlt => out.push(0xf4),
            Self::Pause => out.extend_from_slice(&[0xf3, 0x90]),
            Self::Lfence => out.extend_from_slice(&[0x0f, 0xae, 0xe8]),
            Self::Mfence => out.extend_from_slice(&[0x0f, 0xae, 0xf0]),
            Self::Sfence => out.extend_from_slice(&[0x0f, 0xae, 0xf8]),
            Self::Iretq => out.extend_from_slice(&[0x48, 0xcf]),
            Self::Rdmsr => out.extend_from_slice(&[0x0f, 0x32]),
            Self::Wrmsr => out.extend_from_slice(&[0x0f, 0x30]),
            Self::InDx { is_32 } => out.push(if is_32 { 0xed } else { 0xec }),
            Self::OutDx { width } => match width {
                PortIoWidth::U8 => out.push(0xee),
                PortIoWidth::U16 => out.extend_from_slice(&[0x66, 0xef]),
                PortIoWidth::U32 => out.push(0xef),
            },
            Self::OutImm8Al { port } => out.extend_from_slice(&[0xe6, port]),
            Self::MovFromCr { dst, cr } => {
                if dst.is_ext() {
                    out.push(0x41);
                }
                out.extend_from_slice(&[0x0f, 0x20, 0xc0 | (cr.enc() << 3) | dst.low3()]);
            }
            Self::MovToCr { cr, src } => {
                if src.is_ext() {
                    out.push(0x41);
                }
                out.extend_from_slice(&[0x0f, 0x22, 0xc0 | (cr.enc() << 3) | src.low3()]);
            }
            Self::MovSegFromReg { seg, src } => {
                if src.is_ext() {
                    out.push(0x41);
                }
                out.extend_from_slice(&[0x8e, 0xc0 | (seg.enc() << 3) | src.low3()]);
            }
            Self::LidtMem { mem } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.extend_from_slice(&[0x0f, 0x01]);
                mem.push_tail(out, 3);
            }
            Self::InvlpgMem { mem } => {
                mem.validate()?;
                push_opt_rex_low(out, false, mem.rex_x(), mem.rex_b(), false);
                out.extend_from_slice(&[0x0f, 0x01]);
                mem.push_tail(out, 7);
            }
        }
        Ok(())
    }

    /// Encode this instruction into a fresh byte vector.
    pub fn encode_to_vec(&self) -> Result<Vec<u8>, X86ExtEncodeError> {
        let mut out = Vec::with_capacity(12);
        self.encode(&mut out)?;
        Ok(out)
    }
}

fn decode_os_bridge_string_op(op: u8) -> Option<(StringOp, bool)> {
    match op {
        0xa4 => Some((StringOp::Movs, true)),
        0xa5 => Some((StringOp::Movs, false)),
        0xa6 => Some((StringOp::Cmps, true)),
        0xa7 => Some((StringOp::Cmps, false)),
        0xaa => Some((StringOp::Stos, true)),
        0xab => Some((StringOp::Stos, false)),
        0xac => Some((StringOp::Lods, true)),
        0xad => Some((StringOp::Lods, false)),
        _ => None,
    }
}

/// Fail-closed canonical decoder for [`OsBridgeInst`].
pub fn decode_one_os_bridge(bytes: &[u8]) -> Result<(OsBridgeInst, usize), LapDecodeError> {
    if bytes.is_empty() {
        return Err(LapDecodeError::EmptyInput);
    }
    let mut cur = LapCursor::new(bytes);
    let b0 = cur.peek().ok_or(LapDecodeError::EmptyInput)?;

    // 1. 0xF3 prefix: `pause` or `rep` string ops
    if b0 == 0xf3 {
        cur.read_u8("0xf3 prefix")?;
        if cur.peek() == Some(0x90) {
            cur.read_u8("pause")?;
            return Ok((OsBridgeInst::Pause, cur.pos()));
        }
        let has_66 = if cur.peek() == Some(0x66) {
            cur.read_u8("0x66")?;
            true
        } else {
            false
        };
        let rex = cur.maybe_read_rex();
        let op_off = cur.pos();
        let op = cur.read_u8("rep string opcode")?;
        let Some((sop, is_byte)) = decode_os_bridge_string_op(op) else {
            return Err(LapDecodeError::UnknownOpcode {
                offset: op_off,
                byte: op,
            });
        };
        let width = if is_byte {
            if has_66 || rex.is_some() {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 1,
                    reason: "0x66/REX invalid on byte rep string op",
                });
            }
            MemWidth::U8
        } else if has_66 {
            if rex.is_some() {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 2,
                    reason: "REX invalid after 0x66 on rep string op",
                });
            }
            MemWidth::U16
        } else if let Some(r) = rex {
            check_rex_w_exact(Some(r), false, false, false, 1)?;
            MemWidth::U64
        } else {
            MemWidth::U32
        };
        return Ok((
            OsBridgeInst::StringInst {
                rep: true,
                op: sop,
                width,
            },
            cur.pos(),
        ));
    }

    // 2. 0x66 operand-size prefix (16-bit forms)
    if b0 == 0x66 {
        cur.read_u8("0x66 prefix")?;
        let rex_off = cur.pos();
        let rex = cur.maybe_read_rex();
        if let Some(r) = rex {
            if r.w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: rex_off,
                    reason: "REX.W invalid after 0x66",
                });
            }
        }
        let r_ext = rex.is_some_and(|r| r.r);
        let x_ext = rex.is_some_and(|r| r.x);
        let b_ext = rex.is_some_and(|r| r.b);
        let op_off = cur.pos();
        let op = cur.read_u8("0x66 opcode")?;
        if let Some(alu_op) = AluOp::from_rr_opcode(op) {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("alu16 rr modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "AluRR(W16) requires mod=11",
                });
            }
            let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let dst = gpr_from_parts(modrm & 7, b_ext);
            check_opt_rex_exact(rex, src.is_ext(), false, dst.is_ext(), false, rex_off)?;
            return Ok((
                OsBridgeInst::AluRR {
                    width: WordWidth::W16,
                    op: alu_op,
                    dst,
                    src,
                },
                cur.pos(),
            ));
        }
        if let Some(alu_op) = AluOp::from_eax_imm32_opcode(op) {
            check_opt_rex_exact(rex, false, false, false, false, rex_off)?;
            let imm16 = cur.read_u16_le("alu ax imm16")?;
            return Ok((OsBridgeInst::AluAxImm16 { op: alu_op, imm16 }, cur.pos()));
        }
        match op {
            0x39 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("cmp16 modrm")?;
                let rhs = gpr_from_parts((modrm >> 3) & 7, r_ext);
                if (modrm >> 6) == 3 {
                    let lhs = gpr_from_parts(modrm & 7, b_ext);
                    check_opt_rex_exact(rex, rhs.is_ext(), false, lhs.is_ext(), false, rex_off)?;
                    return Ok((
                        OsBridgeInst::CmpRR {
                            width: WordWidth::W16,
                            lhs,
                            rhs,
                        },
                        cur.pos(),
                    ));
                }
                let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                check_opt_rex_exact(rex, rhs.is_ext(), mem.rex_x(), mem.rex_b(), false, rex_off)?;
                return Ok((
                    OsBridgeInst::CmpMemReg {
                        width: WordWidth::W16,
                        mem,
                        rhs,
                    },
                    cur.pos(),
                ));
            }
            0x3d => {
                check_opt_rex_exact(rex, false, false, false, false, rex_off)?;
                let imm16 = cur.read_u16_le("cmp ax imm16")?;
                return Ok((OsBridgeInst::CmpAxImm16(imm16), cur.pos()));
            }
            0x81 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("0x66 0x81 modrm")?;
                let sub = (modrm >> 3) & 7;
                if (modrm >> 6) == 3 {
                    let dst = gpr_from_parts(modrm & 7, b_ext);
                    check_opt_rex_exact(rex, false, false, dst.is_ext(), false, rex_off)?;
                    let imm16 = cur.read_u16_le("imm16")?;
                    if sub == 7 {
                        return Ok((OsBridgeInst::CmpR16Imm16 { lhs: dst, imm16 }, cur.pos()));
                    }
                    let Some(alu_op) = AluOp::from_ri_subop(sub) else {
                        return Err(LapDecodeError::InvalidModRm {
                            offset: modrm_off,
                            modrm,
                            reason: "unsupported 0x66 0x81 subop",
                        });
                    };
                    return Ok((
                        OsBridgeInst::AluR16Imm16 {
                            op: alu_op,
                            dst,
                            imm16,
                        },
                        cur.pos(),
                    ));
                }
                if sub != 7 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "0x66 0x81 memory form only supports /7 (cmp)",
                    });
                }
                let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, rex_off)?;
                let imm16 = cur.read_u16_le("cmp mem16 imm16")?;
                return Ok((OsBridgeInst::CmpMem16Imm16 { mem, imm16 }, cur.pos()));
            }
            0x83 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("0x66 0x83 modrm")?;
                if (modrm >> 6) != 3 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "0x66 0x83 requires mod=11",
                    });
                }
                let sub = (modrm >> 3) & 7;
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_opt_rex_exact(rex, false, false, dst.is_ext(), false, rex_off)?;
                let imm8 = cur.read_i8("imm8")?;
                if sub == 2 {
                    return Ok((OsBridgeInst::Adc16RI8 { dst, imm8 }, cur.pos()));
                }
                if sub == 7 {
                    return Ok((
                        OsBridgeInst::CmpRI8 {
                            width: WordWidth::W16,
                            lhs: dst,
                            imm8,
                        },
                        cur.pos(),
                    ));
                }
                let Some(alu_op) = AluOp::from_ri_subop(sub) else {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 0x66 0x83 subop",
                    });
                };
                return Ok((
                    OsBridgeInst::AluRI8 {
                        width: WordWidth::W16,
                        op: alu_op,
                        dst,
                        imm8,
                    },
                    cur.pos(),
                ));
            }
            0x85 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("test16 modrm")?;
                if (modrm >> 6) != 3 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "TestRR(U16) requires mod=11",
                    });
                }
                let rhs = gpr_from_parts((modrm >> 3) & 7, r_ext);
                let lhs = gpr_from_parts(modrm & 7, b_ext);
                check_opt_rex_exact(rex, rhs.is_ext(), false, lhs.is_ext(), false, rex_off)?;
                return Ok((
                    OsBridgeInst::TestRR {
                        width: MemWidth::U16,
                        lhs,
                        rhs,
                    },
                    cur.pos(),
                ));
            }
            0x89 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("mov16 store/rr modrm")?;
                let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
                if (modrm >> 6) == 3 {
                    let dst = gpr_from_parts(modrm & 7, b_ext);
                    check_opt_rex_exact(rex, src.is_ext(), false, dst.is_ext(), false, rex_off)?;
                    return Ok((
                        OsBridgeInst::MovRR {
                            width: MemWidth::U16,
                            dst,
                            src,
                        },
                        cur.pos(),
                    ));
                }
                let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                check_opt_rex_exact(rex, src.is_ext(), mem.rex_x(), mem.rex_b(), false, rex_off)?;
                return Ok((
                    OsBridgeInst::StoreMem {
                        width: MemWidth::U16,
                        mem,
                        src,
                    },
                    cur.pos(),
                ));
            }
            0x8b => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("load16 modrm")?;
                let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
                let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                check_opt_rex_exact(rex, dst.is_ext(), mem.rex_x(), mem.rex_b(), false, rex_off)?;
                return Ok((
                    OsBridgeInst::LoadMem {
                        width: MemWidth::U16,
                        dst,
                        mem,
                    },
                    cur.pos(),
                ));
            }
            0xa5 | 0xa7 | 0xab | 0xad => {
                check_opt_rex_exact(rex, false, false, false, false, rex_off)?;
                let (sop, _) = decode_os_bridge_string_op(op).unwrap();
                return Ok((
                    OsBridgeInst::StringInst {
                        rep: false,
                        op: sop,
                        width: MemWidth::U16,
                    },
                    cur.pos(),
                ));
            }
            0xb8..=0xbf => {
                let dst = gpr_from_parts(op & 7, b_ext);
                check_opt_rex_exact(rex, false, false, dst.is_ext(), false, rex_off)?;
                let imm16 = cur.read_u16_le("mov16 imm16")?;
                return Ok((OsBridgeInst::MovImm16 { dst, imm16 }, cur.pos()));
            }
            0xc7 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("store mem16 imm modrm")?;
                if ((modrm >> 3) & 7) != 0 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "StoreMemImm16 requires /0",
                    });
                }
                let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, rex_off)?;
                let imm16 = cur.read_u16_le("store mem16 imm16")?;
                return Ok((OsBridgeInst::StoreMemImm16 { mem, imm16 }, cur.pos()));
            }
            0xef => {
                check_opt_rex_exact(rex, false, false, false, false, rex_off)?;
                return Ok((
                    OsBridgeInst::OutDx {
                        width: PortIoWidth::U16,
                    },
                    cur.pos(),
                ));
            }
            0xf7 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("not16 modrm")?;
                if (modrm >> 6) != 3 || ((modrm >> 3) & 7) != 2 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "0x66 0xf7 only supports /2 mod=11 (not16)",
                    });
                }
                let r = gpr_from_parts(modrm & 7, b_ext);
                check_opt_rex_exact(rex, false, false, r.is_ext(), false, rex_off)?;
                return Ok((OsBridgeInst::Not16(r), cur.pos()));
            }
            _ => {
                return Err(LapDecodeError::UnknownOpcode {
                    offset: op_off,
                    byte: op,
                });
            }
        }
    }

    // 3. Optional REX prefix + primary/two-byte opcode
    let rex = cur.maybe_read_rex();
    let w = rex.is_some_and(|r| r.w);
    let r_ext = rex.is_some_and(|r| r.r);
    let x_ext = rex.is_some_and(|r| r.x);
    let b_ext = rex.is_some_and(|r| r.b);
    let op_off = cur.pos();
    let op = cur.read_u8("opcode")?;

    let check_is64_rex = |r: bool, x: bool, b: bool| -> Result<(), LapDecodeError> {
        if w {
            check_rex_w_exact(rex, r, x, b, 0)
        } else {
            check_opt_rex_exact(rex, r, x, b, false, 0)
        }
    };

    // Two-byte 0x0F opcodes
    if op == 0x0f {
        let op2_off = cur.pos();
        let op2 = cur.read_u8("0x0f op2")?;
        if (op2 & 0xf0) == 0x40 {
            let Some(cc) = CondCode::from_cmovcc_op2(op2) else {
                return Err(LapDecodeError::UnknownOpcode {
                    offset: op2_off,
                    byte: op2,
                });
            };
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("cmovcc modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Cmovcc64 requires mod=11",
                });
            }
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let src = gpr_from_parts(modrm & 7, b_ext);
            check_rex_w_exact(rex, dst.is_ext(), false, src.is_ext(), 0)?;
            return Ok((OsBridgeInst::Cmovcc64 { cc, dst, src }, cur.pos()));
        }
        if (op2 & 0xf0) == 0x80 {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            let Some(cc) = BridgeCond::from_nibble(op2 & 0x0f) else {
                return Err(LapDecodeError::UnknownOpcode {
                    offset: op2_off,
                    byte: op2,
                });
            };
            let rel32 = cur.read_i32_le("jcc rel32")?;
            return Ok((OsBridgeInst::JccRel32 { cc, rel32 }, cur.pos()));
        }
        if (op2 & 0xf0) == 0x90 {
            let Some(cc) = CondCode::from_setcc_op2(op2) else {
                return Err(LapDecodeError::UnknownOpcode {
                    offset: op2_off,
                    byte: op2,
                });
            };
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("setcc modrm")?;
            if (modrm >> 6) != 3 || ((modrm >> 3) & 7) != 0 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "SetccReg8 requires mod=11 /0",
                });
            }
            let dst = gpr_from_parts(modrm & 7, b_ext);
            if rex.is_none() && dst.enc() >= 4 {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "SetccReg8 forbids high-byte regs",
                });
            }
            check_opt_rex_exact(rex, false, false, dst.is_ext(), dst.enc() >= 4, 0)?;
            return Ok((OsBridgeInst::SetccReg8 { cc, dst }, cur.pos()));
        }
        return match op2 {
            0x01 => {
                if w {
                    return Err(LapDecodeError::InvalidPrefix {
                        offset: 0,
                        reason: "REX.W invalid on lidt/invlpg",
                    });
                }
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("0f 01 modrm")?;
                let sub = (modrm >> 3) & 7;
                let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, 0)?;
                match sub {
                    3 => Ok((OsBridgeInst::LidtMem { mem }, cur.pos())),
                    7 => Ok((OsBridgeInst::InvlpgMem { mem }, cur.pos())),
                    _ => Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "0f 01 only supports /3 (lidt) and /7 (invlpg)",
                    }),
                }
            }
            0x20 | 0x22 => {
                if w {
                    return Err(LapDecodeError::InvalidPrefix {
                        offset: 0,
                        reason: "REX.W invalid on mov crN",
                    });
                }
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("mov cr modrm")?;
                if (modrm >> 6) != 3 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "mov crN requires mod=11",
                    });
                }
                if r_ext {
                    return Err(LapDecodeError::InvalidPrefix {
                        offset: 0,
                        reason: "REX.R invalid on mov cr0/2/3/4",
                    });
                }
                let Some(cr) = CtrlReg::from_enc((modrm >> 3) & 7) else {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported control register",
                    });
                };
                let gpr = gpr_from_parts(modrm & 7, b_ext);
                check_opt_rex_exact(rex, false, false, gpr.is_ext(), false, 0)?;
                if op2 == 0x20 {
                    Ok((OsBridgeInst::MovFromCr { dst: gpr, cr }, cur.pos()))
                } else {
                    Ok((OsBridgeInst::MovToCr { cr, src: gpr }, cur.pos()))
                }
            }
            0x30 => {
                check_opt_rex_exact(rex, false, false, false, false, 0)?;
                Ok((OsBridgeInst::Wrmsr, cur.pos()))
            }
            0x32 => {
                check_opt_rex_exact(rex, false, false, false, false, 0)?;
                Ok((OsBridgeInst::Rdmsr, cur.pos()))
            }
            0xa3 => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("bt32 modrm")?;
                if (modrm >> 6) != 3 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "Bt32RR requires mod=11",
                    });
                }
                let bit = gpr_from_parts((modrm >> 3) & 7, r_ext);
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_opt_rex_exact(rex, bit.is_ext(), false, dst.is_ext(), false, 0)?;
                Ok((OsBridgeInst::Bt32RR { dst, bit }, cur.pos()))
            }
            0xae => {
                check_opt_rex_exact(rex, false, false, false, false, 0)?;
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("fence modrm")?;
                match modrm {
                    0xe8 => Ok((OsBridgeInst::Lfence, cur.pos())),
                    0xf0 => Ok((OsBridgeInst::Mfence, cur.pos())),
                    0xf8 => Ok((OsBridgeInst::Sfence, cur.pos())),
                    _ => Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 0f ae fence form",
                    }),
                }
            }
            0xaf => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("imul64 mem modrm")?;
                let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
                let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                check_rex_w_exact(rex, dst.is_ext(), mem.rex_x(), mem.rex_b(), 0)?;
                Ok((OsBridgeInst::Imul64RegMem { dst, mem }, cur.pos()))
            }
            0xb6 | 0xb7 => {
                if w {
                    return Err(LapDecodeError::InvalidPrefix {
                        offset: 0,
                        reason: "REX.W invalid on movzx32",
                    });
                }
                let src_width = if op2 == 0xb6 {
                    ZxSrcWidth::U8
                } else {
                    ZxSrcWidth::U16
                };
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("movzx32 modrm")?;
                let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
                if (modrm >> 6) == 3 {
                    let src = gpr_from_parts(modrm & 7, b_ext);
                    let force = matches!(src_width, ZxSrcWidth::U8) && src.enc() >= 4;
                    if rex.is_none() && force {
                        return Err(LapDecodeError::NonCanonicalEncoding {
                            offset: modrm_off,
                            reason: "Movzx32FromReg(U8) forbids high-byte regs",
                        });
                    }
                    check_opt_rex_exact(rex, dst.is_ext(), false, src.is_ext(), force, 0)?;
                    return Ok((
                        OsBridgeInst::Movzx32FromReg {
                            src_width,
                            dst,
                            src,
                        },
                        cur.pos(),
                    ));
                }
                let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
                check_opt_rex_exact(rex, dst.is_ext(), mem.rex_x(), mem.rex_b(), false, 0)?;
                Ok((
                    OsBridgeInst::LoadMemZx32 {
                        width: src_width,
                        dst,
                        mem,
                    },
                    cur.pos(),
                ))
            }
            0xba => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("bts64 modrm")?;
                if (modrm >> 6) != 3 || ((modrm >> 3) & 7) != 5 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "Bts64Imm8 requires mod=11 /5",
                    });
                }
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
                let bit = cur.read_u8("bts64 bit")?;
                if bit > 63 {
                    return Err(LapDecodeError::InvalidImmediate {
                        offset: cur.pos() - 1,
                        reason: "bts64 bit exceeds 63",
                    });
                }
                Ok((OsBridgeInst::Bts64Imm8 { dst, bit }, cur.pos()))
            }
            0xbc => {
                let modrm_off = cur.pos();
                let modrm = cur.read_u8("bsf32 modrm")?;
                if (modrm >> 6) != 3 {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "Bsf32RR requires mod=11",
                    });
                }
                let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
                let src = gpr_from_parts(modrm & 7, b_ext);
                check_opt_rex_exact(rex, dst.is_ext(), false, src.is_ext(), false, 0)?;
                Ok((OsBridgeInst::Bsf32RR { dst, src }, cur.pos()))
            }
            _ => Err(LapDecodeError::UnknownOpcode {
                offset: op2_off,
                byte: op2,
            }),
        };
    }

    // ALU reg-reg / mem-reg (`01/09/21/29/31`)
    if let Some(alu_op) = AluOp::from_rr_opcode(op) {
        let modrm_off = cur.pos();
        let modrm = cur.read_u8("alu rr/mr modrm")?;
        let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
        if (modrm >> 6) == 3 {
            let dst = gpr_from_parts(modrm & 7, b_ext);
            check_is64_rex(src.is_ext(), false, dst.is_ext())?;
            return Ok((
                OsBridgeInst::AluRR {
                    width: if w { WordWidth::W64 } else { WordWidth::W32 },
                    op: alu_op,
                    dst,
                    src,
                },
                cur.pos(),
            ));
        }
        let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
        check_rex_w_exact(rex, src.is_ext(), mem.rex_x(), mem.rex_b(), 0)?;
        return Ok((
            OsBridgeInst::Alu64MemReg {
                op: alu_op,
                mem,
                src,
            },
            cur.pos(),
        ));
    }

    // ALU reg-mem (`03/0b/23/2b/33`)
    if op >= 2 {
        if let Some(alu_op) = AluOp::from_rr_opcode(op - 2) {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("alu rm modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_rex_w_exact(rex, dst.is_ext(), mem.rex_x(), mem.rex_b(), 0)?;
            return Ok((
                OsBridgeInst::Alu64RegMem {
                    op: alu_op,
                    dst,
                    mem,
                },
                cur.pos(),
            ));
        }
    }

    // ALU al, imm8 (`04/0c/24/2c/34`)
    if let Some(alu_op) = AluOp::from_eax_imm32_opcode(op.wrapping_add(1)) {
        check_opt_rex_exact(rex, false, false, false, false, 0)?;
        let imm8 = cur.read_u8("alu al imm8")?;
        return Ok((OsBridgeInst::AluAlImm8 { op: alu_op, imm8 }, cur.pos()));
    }

    // ALU eax/rax, imm32 (`05/0d/25/2d/35`)
    if let Some(alu_op) = AluOp::from_eax_imm32_opcode(op) {
        check_is64_rex(false, false, false)?;
        let imm32 = cur.read_i32_le("alu acc imm32")?;
        return Ok((
            if w {
                OsBridgeInst::AluRaxImm32 { op: alu_op, imm32 }
            } else {
                OsBridgeInst::AluEaxImm32 { op: alu_op, imm32 }
            },
            cur.pos(),
        ));
    }

    // Short Jcc rel8 (`70..=7f`)
    if (op & 0xf0) == 0x70 {
        check_opt_rex_exact(rex, false, false, false, false, 0)?;
        let Some(cc) = BridgeCond::from_nibble(op & 0x0f) else {
            return Err(LapDecodeError::UnknownOpcode {
                offset: op_off,
                byte: op,
            });
        };
        let rel8 = cur.read_i8("jcc rel8")?;
        return Ok((OsBridgeInst::JccRel8 { cc, rel8 }, cur.pos()));
    }

    // Non-rep string ops (`a4..a7`, `aa..ad`)
    if let Some((sop, is_byte)) = decode_os_bridge_string_op(op) {
        let width = if is_byte {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            MemWidth::U8
        } else if w {
            check_rex_w_exact(rex, false, false, false, 0)?;
            MemWidth::U64
        } else {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            MemWidth::U32
        };
        return Ok((
            OsBridgeInst::StringInst {
                rep: false,
                op: sop,
                width,
            },
            cur.pos(),
        ));
    }

    match op {
        0x39 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("cmp rr/mr modrm")?;
            let rhs = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let width = if w { WordWidth::W64 } else { WordWidth::W32 };
            if (modrm >> 6) == 3 {
                let lhs = gpr_from_parts(modrm & 7, b_ext);
                check_is64_rex(rhs.is_ext(), false, lhs.is_ext())?;
                return Ok((OsBridgeInst::CmpRR { width, lhs, rhs }, cur.pos()));
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_is64_rex(rhs.is_ext(), mem.rex_x(), mem.rex_b())?;
            Ok((OsBridgeInst::CmpMemReg { width, mem, rhs }, cur.pos()))
        }
        0x3b => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("cmp rm modrm")?;
            let lhs = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_is64_rex(lhs.is_ext(), mem.rex_x(), mem.rex_b())?;
            Ok((OsBridgeInst::CmpRegMem { is_64: w, lhs, mem }, cur.pos()))
        }
        0x3c => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::CmpAlImm8(cur.read_u8("cmp al imm8")?), cur.pos()))
        }
        0x3d => {
            check_is64_rex(false, false, false)?;
            let imm32 = cur.read_i32_le("cmp acc imm32")?;
            Ok((
                if w {
                    OsBridgeInst::CmpRaxImm32(imm32)
                } else {
                    OsBridgeInst::CmpEaxImm32(imm32)
                },
                cur.pos(),
            ))
        }
        0x50..=0x57 => {
            let r = gpr_from_parts(op & 7, b_ext);
            check_opt_rex_exact(rex, false, false, r.is_ext(), false, 0)?;
            Ok((OsBridgeInst::PushReg(r), cur.pos()))
        }
        0x58..=0x5f => {
            let r = gpr_from_parts(op & 7, b_ext);
            check_opt_rex_exact(rex, false, false, r.is_ext(), false, 0)?;
            Ok((OsBridgeInst::PopReg(r), cur.pos()))
        }
        0x6a => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::PushImm8(cur.read_i8("push imm8")?), cur.pos()))
        }
        0x80 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on 0x80 byte alu/cmp",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("0x80 modrm")?;
            let sub = (modrm >> 3) & 7;
            if (modrm >> 6) == 3 {
                let dst = gpr_from_parts(modrm & 7, b_ext);
                if rex.is_none() && dst.enc() >= 4 {
                    return Err(LapDecodeError::NonCanonicalEncoding {
                        offset: modrm_off,
                        reason: "0x80 reg form forbids high-byte regs",
                    });
                }
                check_opt_rex_exact(rex, false, false, dst.is_ext(), dst.enc() >= 4, 0)?;
                let imm8 = cur.read_u8("imm8")?;
                if sub == 7 {
                    return Ok((OsBridgeInst::CmpR8Imm8 { lhs: dst, imm8 }, cur.pos()));
                }
                let Some(alu_op) = AluOp::from_ri_subop(sub) else {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 0x80 subop",
                    });
                };
                return Ok((
                    OsBridgeInst::AluR8Imm8 {
                        op: alu_op,
                        dst,
                        imm8,
                    },
                    cur.pos(),
                ));
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, 0)?;
            let imm8 = cur.read_u8("mem8 imm8")?;
            if sub == 7 {
                return Ok((OsBridgeInst::CmpMem8Imm8 { mem, imm8 }, cur.pos()));
            }
            let Some(alu_op) = AluOp::from_ri_subop(sub) else {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0x80 mem subop",
                });
            };
            Ok((
                OsBridgeInst::AluMem8Imm8 {
                    op: alu_op,
                    mem,
                    imm8,
                },
                cur.pos(),
            ))
        }
        0x81 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("0x81 modrm")?;
            let sub = (modrm >> 3) & 7;
            if (modrm >> 6) == 3 {
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_is64_rex(false, false, dst.is_ext())?;
                let imm32 = cur.read_i32_le("imm32")?;
                if sub == 7 {
                    return Ok((
                        OsBridgeInst::CmpRI32 {
                            is_64: w,
                            lhs: dst,
                            imm32,
                        },
                        cur.pos(),
                    ));
                }
                let Some(alu_op) = AluOp::from_ri_subop(sub) else {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 0x81 subop",
                    });
                };
                return Ok((
                    OsBridgeInst::AluRI32 {
                        is_64: w,
                        op: alu_op,
                        dst,
                        imm32,
                    },
                    cur.pos(),
                ));
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            let imm32 = cur.read_i32_le("mem imm32")?;
            if sub == 7 {
                check_is64_rex(false, mem.rex_x(), mem.rex_b())?;
                return Ok((
                    OsBridgeInst::CmpMemImm32 {
                        is_64: w,
                        mem,
                        imm32,
                    },
                    cur.pos(),
                ));
            }
            check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, 0)?;
            let Some(alu_op) = AluOp::from_ri_subop(sub) else {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0x81 mem subop",
                });
            };
            Ok((
                OsBridgeInst::AluMem32Imm32 {
                    op: alu_op,
                    mem,
                    imm32,
                },
                cur.pos(),
            ))
        }
        0x83 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("0x83 modrm")?;
            let sub = (modrm >> 3) & 7;
            if (modrm >> 6) == 3 {
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_is64_rex(false, false, dst.is_ext())?;
                let imm8 = cur.read_i8("imm8")?;
                let width = if w { WordWidth::W64 } else { WordWidth::W32 };
                if sub == 7 {
                    return Ok((
                        OsBridgeInst::CmpRI8 {
                            width,
                            lhs: dst,
                            imm8,
                        },
                        cur.pos(),
                    ));
                }
                let Some(alu_op) = AluOp::from_ri_subop(sub) else {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 0x83 subop",
                    });
                };
                return Ok((
                    OsBridgeInst::AluRI8 {
                        width,
                        op: alu_op,
                        dst,
                        imm8,
                    },
                    cur.pos(),
                ));
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_is64_rex(false, mem.rex_x(), mem.rex_b())?;
            let imm8 = cur.read_i8("mem imm8")?;
            if sub == 7 {
                return Ok((
                    OsBridgeInst::CmpMemImm8 {
                        is_64: w,
                        mem,
                        imm8,
                    },
                    cur.pos(),
                ));
            }
            let Some(alu_op) = AluOp::from_ri_subop(sub) else {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0x83 mem subop",
                });
            };
            Ok((
                OsBridgeInst::AluMemImm8 {
                    is_64: w,
                    op: alu_op,
                    mem,
                    imm8,
                },
                cur.pos(),
            ))
        }
        0x84 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on test8",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("test8 modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "TestRR(U8) requires mod=11",
                });
            }
            let rhs = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let lhs = gpr_from_parts(modrm & 7, b_ext);
            let force = rhs.enc() >= 4 || lhs.enc() >= 4;
            if rex.is_none() && force {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "TestRR(U8) forbids high-byte regs",
                });
            }
            check_opt_rex_exact(rex, rhs.is_ext(), false, lhs.is_ext(), force, 0)?;
            Ok((
                OsBridgeInst::TestRR {
                    width: MemWidth::U8,
                    lhs,
                    rhs,
                },
                cur.pos(),
            ))
        }
        0x85 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("test32/64 modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "TestRR requires mod=11",
                });
            }
            let rhs = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let lhs = gpr_from_parts(modrm & 7, b_ext);
            check_is64_rex(rhs.is_ext(), false, lhs.is_ext())?;
            Ok((
                OsBridgeInst::TestRR {
                    width: if w { MemWidth::U64 } else { MemWidth::U32 },
                    lhs,
                    rhs,
                },
                cur.pos(),
            ))
        }
        0x86 => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("xchg8 modrm")?;
            let reg = match modrm {
                0xc4 => HighByteReg::Ah,
                0xcd => HighByteReg::Ch,
                0xd6 => HighByteReg::Dh,
                0xdf => HighByteReg::Bh,
                _ => {
                    return Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "expected 0x86 xchg high/low 8-bit register pair",
                    });
                }
            };
            Ok((OsBridgeInst::XchgHighLow8(reg), cur.pos()))
        }
        0x88 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on mov8",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("mov8 modrm")?;
            let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
            if (modrm >> 6) == 3 {
                let dst = gpr_from_parts(modrm & 7, b_ext);
                let force = src.enc() >= 4 || dst.enc() >= 4;
                if rex.is_none() && force {
                    return Err(LapDecodeError::NonCanonicalEncoding {
                        offset: modrm_off,
                        reason: "MovRR(U8) forbids high-byte regs",
                    });
                }
                check_opt_rex_exact(rex, src.is_ext(), false, dst.is_ext(), force, 0)?;
                return Ok((
                    OsBridgeInst::MovRR {
                        width: MemWidth::U8,
                        dst,
                        src,
                    },
                    cur.pos(),
                ));
            }
            if rex.is_none() && src.enc() >= 4 {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "StoreMem(U8) forbids high-byte regs",
                });
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_opt_rex_exact(
                rex,
                src.is_ext(),
                mem.rex_x(),
                mem.rex_b(),
                src.enc() >= 4,
                0,
            )?;
            Ok((
                OsBridgeInst::StoreMem {
                    width: MemWidth::U8,
                    mem,
                    src,
                },
                cur.pos(),
            ))
        }
        0x89 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("mov32/64 modrm")?;
            let src = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let width = if w { MemWidth::U64 } else { MemWidth::U32 };
            if (modrm >> 6) == 3 {
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_is64_rex(src.is_ext(), false, dst.is_ext())?;
                return Ok((OsBridgeInst::MovRR { width, dst, src }, cur.pos()));
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_is64_rex(src.is_ext(), mem.rex_x(), mem.rex_b())?;
            Ok((OsBridgeInst::StoreMem { width, mem, src }, cur.pos()))
        }
        0x8a => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on load8",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("load8 modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            if rex.is_none() && dst.enc() >= 4 {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "LoadMem(U8) forbids high-byte regs",
                });
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_opt_rex_exact(
                rex,
                dst.is_ext(),
                mem.rex_x(),
                mem.rex_b(),
                dst.enc() >= 4,
                0,
            )?;
            Ok((
                OsBridgeInst::LoadMem {
                    width: MemWidth::U8,
                    dst,
                    mem,
                },
                cur.pos(),
            ))
        }
        0x8b => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("load32/64 modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_is64_rex(dst.is_ext(), mem.rex_x(), mem.rex_b())?;
            Ok((
                OsBridgeInst::LoadMem {
                    width: if w { MemWidth::U64 } else { MemWidth::U32 },
                    dst,
                    mem,
                },
                cur.pos(),
            ))
        }
        0x8d => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("lea modrm")?;
            let dst = gpr_from_parts((modrm >> 3) & 7, r_ext);
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_is64_rex(dst.is_ext(), mem.rex_x(), mem.rex_b())?;
            Ok((OsBridgeInst::Lea { is_64: w, dst, mem }, cur.pos()))
        }
        0x8e => {
            if w || r_ext || x_ext {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "invalid REX bits on mov sreg",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("mov sreg modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "MovSegFromReg requires mod=11",
                });
            }
            let Some(seg) = DataSegReg::from_enc((modrm >> 3) & 7) else {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "invalid/forbidden segment register",
                });
            };
            let src = gpr_from_parts(modrm & 7, b_ext);
            check_opt_rex_exact(rex, false, false, src.is_ext(), false, 0)?;
            Ok((OsBridgeInst::MovSegFromReg { seg, src }, cur.pos()))
        }
        0x90..=0x97 => {
            let reg = gpr_from_parts(op & 7, b_ext);
            if reg == Gpr::Rax {
                return Err(LapDecodeError::UnknownOpcode {
                    offset: op_off,
                    byte: op,
                });
            }
            check_is64_rex(false, false, reg.is_ext())?;
            Ok((OsBridgeInst::XchgAcc { is_64: w, reg }, cur.pos()))
        }
        0xa8 => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::TestAlImm8(cur.read_u8("test al imm8")?), cur.pos()))
        }
        0xb0..=0xb7 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on mov r8, imm8",
                });
            }
            let low3 = op & 7;
            let imm8 = cur.read_u8("mov8 imm8")?;
            if rex.is_none() && low3 >= 4 {
                let dst = HighByteReg::from_enc(low3).unwrap();
                return Ok((OsBridgeInst::MovHigh8Imm { dst, imm8 }, cur.pos()));
            }
            let dst = gpr_from_parts(low3, b_ext);
            check_opt_rex_exact(rex, false, false, dst.is_ext(), dst.enc() >= 4, 0)?;
            Ok((OsBridgeInst::MovImm8 { dst, imm8 }, cur.pos()))
        }
        0xb8..=0xbf => {
            let dst = gpr_from_parts(op & 7, b_ext);
            if w {
                check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
                let imm64 = cur.read_u64_le("mov64 imm64")?;
                return Ok((OsBridgeInst::MovImm64 { dst, imm64 }, cur.pos()));
            }
            check_opt_rex_exact(rex, false, false, dst.is_ext(), false, 0)?;
            let imm32 = cur.read_u32_le("mov32 imm32")?;
            Ok((OsBridgeInst::MovImm32Z { dst, imm32 }, cur.pos()))
        }
        0xc0 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on shift8",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("shift8 modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Shift8Imm8 requires mod=11",
                });
            }
            let Some(sop) = ShiftOp::from_subop((modrm >> 3) & 7) else {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported shift8 subop",
                });
            };
            let dst = gpr_from_parts(modrm & 7, b_ext);
            if rex.is_none() && dst.enc() >= 4 {
                return Err(LapDecodeError::NonCanonicalEncoding {
                    offset: modrm_off,
                    reason: "Shift8Imm8 forbids high-byte regs",
                });
            }
            check_opt_rex_exact(rex, false, false, dst.is_ext(), dst.enc() >= 4, 0)?;
            let shamt = cur.read_u8("shift8 imm8")?;
            if shamt > 7 {
                return Err(LapDecodeError::InvalidImmediate {
                    offset: cur.pos() - 1,
                    reason: "shift8 exceeds 7",
                });
            }
            Ok((
                OsBridgeInst::Shift8Imm8 {
                    op: sop,
                    dst,
                    shamt,
                },
                cur.pos(),
            ))
        }
        0xc1 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("shift modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "ShiftImm8 requires mod=11",
                });
            }
            let Some(sop) = ShiftOp::from_subop((modrm >> 3) & 7) else {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported shift subop",
                });
            };
            let dst = gpr_from_parts(modrm & 7, b_ext);
            check_is64_rex(false, false, dst.is_ext())?;
            let shamt = cur.read_u8("shift imm8")?;
            let max = if w { 63 } else { 31 };
            if shamt > max {
                return Err(LapDecodeError::InvalidImmediate {
                    offset: cur.pos() - 1,
                    reason: "shift immediate out of range",
                });
            }
            Ok((
                OsBridgeInst::ShiftImm8 {
                    is_64: w,
                    op: sop,
                    dst,
                    shamt,
                },
                cur.pos(),
            ))
        }
        0xc3 => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::Ret, cur.pos()))
        }
        0xc6 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on store mem8 imm8",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("c6 modrm")?;
            if ((modrm >> 3) & 7) != 0 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "StoreMemImm8 requires /0",
                });
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, 0)?;
            let imm8 = cur.read_u8("store mem8 imm8")?;
            Ok((OsBridgeInst::StoreMemImm8 { mem, imm8 }, cur.pos()))
        }
        0xc7 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("c7 modrm")?;
            if ((modrm >> 3) & 7) != 0 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "0xc7 requires /0",
                });
            }
            if (modrm >> 6) == 3 {
                let dst = gpr_from_parts(modrm & 7, b_ext);
                check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
                let imm32 = cur.read_i32_le("mov imm32s")?;
                return Ok((OsBridgeInst::MovImm32S { dst, imm32 }, cur.pos()));
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_is64_rex(false, mem.rex_x(), mem.rex_b())?;
            if w {
                let imm32 = cur.read_i32_le("store mem64s imm32")?;
                Ok((OsBridgeInst::StoreMemImm64S { mem, imm32 }, cur.pos()))
            } else {
                let imm32 = cur.read_u32_le("store mem32 imm32")?;
                Ok((OsBridgeInst::StoreMemImm32 { mem, imm32 }, cur.pos()))
            }
        }
        0xcf => {
            check_rex_w_exact(rex, false, false, false, 0)?;
            Ok((OsBridgeInst::Iretq, cur.pos()))
        }
        0xd1 | 0xd3 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("shift1/cl modrm")?;
            if (modrm >> 6) != 3 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "Shift64One/Cl requires mod=11",
                });
            }
            let Some(sop) = ShiftOp::from_subop((modrm >> 3) & 7) else {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported shift subop",
                });
            };
            let dst = gpr_from_parts(modrm & 7, b_ext);
            check_rex_w_exact(rex, false, false, dst.is_ext(), 0)?;
            if op == 0xd1 {
                Ok((OsBridgeInst::Shift64One { op: sop, dst }, cur.pos()))
            } else {
                Ok((OsBridgeInst::Shift64Cl { op: sop, dst }, cur.pos()))
            }
        }
        0xe2 => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::LoopRel8 { rel8: cur.read_i8("loop rel8")? }, cur.pos()))
        }
        0xe3 => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((
                OsBridgeInst::JrcxzRel8 {
                    rel8: cur.read_i8("jrcxz rel8")?,
                },
                cur.pos(),
            ))
        }
        0xe6 => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((
                OsBridgeInst::OutImm8Al {
                    port: cur.read_u8("out port imm8")?,
                },
                cur.pos(),
            ))
        }
        0xe8 => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((
                OsBridgeInst::CallRel32 {
                    rel32: cur.read_i32_le("call rel32")?,
                },
                cur.pos(),
            ))
        }
        0xe9 => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((
                OsBridgeInst::JmpRel32 {
                    rel32: cur.read_i32_le("jmp rel32")?,
                },
                cur.pos(),
            ))
        }
        0xeb => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((
                OsBridgeInst::JmpRel8 {
                    rel8: cur.read_i8("jmp rel8")?,
                },
                cur.pos(),
            ))
        }
        0xec => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::InDx { is_32: false }, cur.pos()))
        }
        0xed => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::InDx { is_32: true }, cur.pos()))
        }
        0xee => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((
                OsBridgeInst::OutDx {
                    width: PortIoWidth::U8,
                },
                cur.pos(),
            ))
        }
        0xef => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((
                OsBridgeInst::OutDx {
                    width: PortIoWidth::U32,
                },
                cur.pos(),
            ))
        }
        0xf4 => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::Hlt, cur.pos()))
        }
        0xf6 => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on test8 imm8",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("f6 modrm")?;
            if ((modrm >> 3) & 7) != 0 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "0xf6 only supports /0 (test)",
                });
            }
            if (modrm >> 6) == 3 {
                let lhs = gpr_from_parts(modrm & 7, b_ext);
                if rex.is_none() && lhs.enc() >= 4 {
                    return Err(LapDecodeError::NonCanonicalEncoding {
                        offset: modrm_off,
                        reason: "TestR8Imm8 forbids high-byte regs",
                    });
                }
                check_opt_rex_exact(rex, false, false, lhs.is_ext(), lhs.enc() >= 4, 0)?;
                let imm8 = cur.read_u8("test r8 imm8")?;
                return Ok((OsBridgeInst::TestR8Imm8 { lhs, imm8 }, cur.pos()));
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, 0)?;
            let imm8 = cur.read_u8("test mem8 imm8")?;
            Ok((OsBridgeInst::TestMem8Imm8 { mem, imm8 }, cur.pos()))
        }
        0xf7 => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("f7 modrm")?;
            let sub = (modrm >> 3) & 7;
            if (modrm >> 6) == 3 {
                let r = gpr_from_parts(modrm & 7, b_ext);
                return match sub {
                    0 => {
                        check_is64_rex(false, false, r.is_ext())?;
                        let imm32 = cur.read_i32_le("test imm32")?;
                        Ok((
                            OsBridgeInst::TestRI32 {
                                is_64: w,
                                lhs: r,
                                imm32,
                            },
                            cur.pos(),
                        ))
                    }
                    3 => {
                        check_rex_w_exact(rex, false, false, r.is_ext(), 0)?;
                        Ok((OsBridgeInst::Neg64(r), cur.pos()))
                    }
                    6 => {
                        check_rex_w_exact(rex, false, false, r.is_ext(), 0)?;
                        Ok((OsBridgeInst::Div64(r), cur.pos()))
                    }
                    _ => Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 0xf7 reg subop",
                    }),
                };
            }
            if sub != 0 || w {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "0xf7 memory form only supports 32-bit /0 (test)",
                });
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, 0)?;
            let imm32 = cur.read_u32_le("test mem32 imm32")?;
            Ok((OsBridgeInst::TestMem32Imm32 { mem, imm32 }, cur.pos()))
        }
        0xfa => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::Cli, cur.pos()))
        }
        0xfb => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::Sti, cur.pos()))
        }
        0xfc => {
            check_opt_rex_exact(rex, false, false, false, false, 0)?;
            Ok((OsBridgeInst::Cld, cur.pos()))
        }
        0xfe => {
            if w {
                return Err(LapDecodeError::InvalidPrefix {
                    offset: 0,
                    reason: "REX.W invalid on inc mem8",
                });
            }
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("fe modrm")?;
            if ((modrm >> 3) & 7) != 0 {
                return Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "IncMem8 requires /0",
                });
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, 0)?;
            Ok((OsBridgeInst::IncMem8 { mem }, cur.pos()))
        }
        0xff => {
            let modrm_off = cur.pos();
            let modrm = cur.read_u8("ff modrm")?;
            let sub = (modrm >> 3) & 7;
            if (modrm >> 6) == 3 {
                let r = gpr_from_parts(modrm & 7, b_ext);
                return match sub {
                    0 => {
                        check_is64_rex(false, false, r.is_ext())?;
                        Ok((OsBridgeInst::IncReg { is_64: w, reg: r }, cur.pos()))
                    }
                    1 => {
                        check_is64_rex(false, false, r.is_ext())?;
                        Ok((OsBridgeInst::DecReg { is_64: w, reg: r }, cur.pos()))
                    }
                    2 => {
                        check_opt_rex_exact(rex, false, false, r.is_ext(), false, 0)?;
                        Ok((OsBridgeInst::CallReg64(r), cur.pos()))
                    }
                    _ => Err(LapDecodeError::InvalidModRm {
                        offset: modrm_off,
                        modrm,
                        reason: "unsupported 0xff reg subop",
                    }),
                };
            }
            let mem = decode_bridge_mem(&mut cur, modrm, modrm_off, x_ext, b_ext)?;
            match sub {
                0 => {
                    check_rex_w_exact(rex, false, mem.rex_x(), mem.rex_b(), 0)?;
                    Ok((OsBridgeInst::IncMem64 { mem }, cur.pos()))
                }
                2 => {
                    check_opt_rex_exact(rex, false, mem.rex_x(), mem.rex_b(), false, 0)?;
                    Ok((OsBridgeInst::CallMem64 { mem }, cur.pos()))
                }
                _ => Err(LapDecodeError::InvalidModRm {
                    offset: modrm_off,
                    modrm,
                    reason: "unsupported 0xff mem subop",
                }),
            }
        }
        _ => Err(LapDecodeError::UnknownOpcode {
            offset: op_off,
            byte: op,
        }),
    }
}

/// Decode a complete machine-code stream into [`OsBridgeInst`] instructions fail-closed.
pub fn decode_stream_os_bridge(bytes: &[u8]) -> Result<Vec<OsBridgeInst>, LapDecodeError> {
    decode_stream_with(bytes, decode_one_os_bridge)
}
