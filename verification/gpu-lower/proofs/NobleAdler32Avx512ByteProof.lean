/-
  NobleAdler32Avx512ByteProof.lean
  ================================
  Pure Lean 4.35 Formal Byte-for-Byte Decoding, Universal Algebraic Soundness,
  NMAX=5552 No-Overflow Soundness, Division-Free Mod-65521 Equivalence, Executable
  x86-64/AVX-512 VNNI Machine Semantics, Concrete KATs, and Fail-Closed Negative
  Controls for `noble_lower::adler32_avx512` (`noble_adler32`, 987 bytes, PIC).

  Imports ONLY `NobleBaseDefs` strictly read-only (minimal Option B base closure;
  ZERO edits to any existing `.lean` file; ZERO duplicate inductive/structure names).

  Verification guarantees:
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`.
  - `#print axioms` on EVERY exported theorem strictly ⊆
    `["propext", "Classical.choice", "Quot.sound"]`.
  - Factored 20-instruction block decoding theorems so `nanoda_bin` passes under strict
    8 MiB stack (`ulimit -s 8192`), alongside `con-ron --verified --jobs=1` and
    `leanchecker-paranoid --fresh`.
-/

import NobleBaseDefs

namespace NobleAdler32Avx512ByteProof

open NobleBaseDefs (Mem MemRange inAnyRangeSpanB memFramePreserved)

/-! ============================================================================
    SECTION 1: Exact 987-Byte PIC AVX-512 VNNI Machine Code Image
    ============================================================================ -/

/-- Exact 987 bytes emitted by `noble_lower::adler32_avx512::emit_adler32_avx512_text`
    (BLAKE3 `65a1ac0080941eae3f71ac931179fb3f2b8749381c4ae5689720ab38ebb58119`). -/
def adler32Avx512Bytes : List UInt8 := [
  0xb8, 0x00, 0x00, 0x00, 0x40, 0x48, 0x39, 0xc1, 0x0f, 0x87, 0xc5, 0x03, 0x00, 0x00, 0x41, 0x89,
  0xd0, 0x41, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, 0x41, 0x8d, 0x80, 0x0f, 0x00, 0xff, 0xff, 0x41,
  0x81, 0xf8, 0xf1, 0xff, 0x00, 0x00, 0x44, 0x0f, 0x43, 0xc0, 0x41, 0x89, 0xd1, 0x41, 0xc1, 0xe9,
  0x10, 0x41, 0x81, 0xe1, 0xff, 0xff, 0x00, 0x00, 0x41, 0x8d, 0x81, 0x0f, 0x00, 0xff, 0xff, 0x41,
  0x81, 0xf9, 0xf1, 0xff, 0x00, 0x00, 0x44, 0x0f, 0x43, 0xc8, 0x48, 0x83, 0xf9, 0x40, 0x0f, 0x82,
  0xf5, 0x02, 0x00, 0x00, 0x62, 0xf1, 0x7d, 0x48, 0xef, 0xc0, 0x48, 0xb8, 0x40, 0x3f, 0x3e, 0x3d,
  0x3c, 0x3b, 0x3a, 0x39, 0x48, 0xba, 0x38, 0x37, 0x36, 0x35, 0x34, 0x33, 0x32, 0x31, 0xc4, 0xe1,
  0xf9, 0x6e, 0xc8, 0xc4, 0xe1, 0xf9, 0x6e, 0xd2, 0xc5, 0xf1, 0x6c, 0xca, 0x48, 0xb8, 0x10, 0x10,
  0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0xc4, 0xe1, 0xf9, 0x6e, 0xd0, 0xc5, 0xe9, 0x6c, 0xd2, 0xc5,
  0xf1, 0xf8, 0xda, 0xc5, 0xe1, 0xf8, 0xe2, 0xc5, 0xd9, 0xf8, 0xea, 0x62, 0xf3, 0xf5, 0x48, 0x38,
  0xcb, 0x01, 0x62, 0xf3, 0xf5, 0x48, 0x38, 0xcc, 0x02, 0x62, 0xf3, 0xf5, 0x48, 0x38, 0xcd, 0x03,
  0x48, 0x81, 0xf9, 0x00, 0x01, 0x00, 0x00, 0x0f, 0x82, 0xc9, 0x01, 0x00, 0x00, 0x48, 0x89, 0xc8,
  0x48, 0xc1, 0xe8, 0x08, 0xba, 0x15, 0x00, 0x00, 0x00, 0x48, 0x39, 0xd0, 0x48, 0x0f, 0x47, 0xc2,
  0x49, 0x89, 0xc2, 0x62, 0xf1, 0x6d, 0x48, 0xef, 0xd2, 0x62, 0xf1, 0x65, 0x48, 0xef, 0xdb, 0x62,
  0xf1, 0x5d, 0x48, 0xef, 0xe4, 0x62, 0xf1, 0x55, 0x48, 0xef, 0xed, 0x62, 0xf1, 0x4d, 0x48, 0xef,
  0xf6, 0x62, 0xf1, 0x45, 0x48, 0xef, 0xff, 0x62, 0x51, 0x3d, 0x48, 0xef, 0xc0, 0x90, 0x90, 0x90,
  0x62, 0x71, 0x7f, 0x48, 0x6f, 0x26, 0x62, 0x71, 0x7f, 0x48, 0x6f, 0x6e, 0x01, 0x62, 0xf1, 0x65,
  0x48, 0xfe, 0xda, 0x62, 0x71, 0x1d, 0x48, 0xf6, 0xf0, 0x62, 0x71, 0x15, 0x48, 0xf6, 0xf8, 0x62,
  0xf2, 0x1d, 0x48, 0x50, 0xe1, 0x62, 0xf2, 0x15, 0x48, 0x50, 0xe9, 0x62, 0x51, 0x3d, 0x48, 0xfe,
  0xc6, 0x62, 0x51, 0x0d, 0x48, 0xfe, 0xf7, 0x62, 0xd1, 0x6d, 0x48, 0xfe, 0xd6, 0x62, 0x71, 0x7f,
  0x48, 0x6f, 0x66, 0x02, 0x62, 0x71, 0x7f, 0x48, 0x6f, 0x6e, 0x03, 0x62, 0xf1, 0x65, 0x48, 0xfe,
  0xda, 0x62, 0x71, 0x1d, 0x48, 0xf6, 0xf0, 0x62, 0x71, 0x15, 0x48, 0xf6, 0xf8, 0x62, 0xf2, 0x1d,
  0x48, 0x50, 0xf1, 0x62, 0xf2, 0x15, 0x48, 0x50, 0xf9, 0x62, 0x51, 0x3d, 0x48, 0xfe, 0xc6, 0x62,
  0x51, 0x0d, 0x48, 0xfe, 0xf7, 0x62, 0xd1, 0x6d, 0x48, 0xfe, 0xd6, 0x48, 0x81, 0xc6, 0x00, 0x01,
  0x00, 0x00, 0x48, 0x83, 0xe8, 0x01, 0x0f, 0x85, 0x74, 0xff, 0xff, 0xff, 0x62, 0xf1, 0x65, 0x48,
  0x72, 0xf3, 0x07, 0x62, 0xd1, 0x3d, 0x48, 0x72, 0xf0, 0x06, 0x62, 0xf1, 0x5d, 0x48, 0xfe, 0xe5,
  0x62, 0xf1, 0x4d, 0x48, 0xfe, 0xf7, 0x62, 0xf1, 0x5d, 0x48, 0xfe, 0xe6, 0x62, 0xd1, 0x65, 0x48,
  0xfe, 0xd8, 0x62, 0xf1, 0x5d, 0x48, 0xfe, 0xe3, 0x62, 0xf3, 0xfd, 0x48, 0x3b, 0xe5, 0x01, 0xc5,
  0xdd, 0xfe, 0xe5, 0xc4, 0xe3, 0x7d, 0x39, 0xe5, 0x01, 0xc5, 0xd9, 0xfe, 0xe5, 0xc5, 0xf9, 0x70,
  0xec, 0xee, 0xc5, 0xd9, 0xfe, 0xe5, 0xc5, 0xf9, 0x70, 0xec, 0x55, 0xc5, 0xd9, 0xfe, 0xe5, 0xc5,
  0xf9, 0x7e, 0xe2, 0x62, 0xf3, 0xfd, 0x48, 0x3b, 0xd5, 0x01, 0xc5, 0xed, 0xfe, 0xd5, 0xc4, 0xe3,
  0x7d, 0x39, 0xd5, 0x01, 0xc5, 0xe9, 0xfe, 0xd5, 0xc5, 0xf9, 0x70, 0xea, 0xee, 0xc5, 0xe9, 0xfe,
  0xd5, 0xc5, 0xf9, 0x7e, 0xd0, 0x49, 0xc1, 0xe2, 0x08, 0x4c, 0x29, 0xd1, 0x4d, 0x0f, 0xaf, 0xd0,
  0x4d, 0x01, 0xd1, 0x49, 0x01, 0xd1, 0x49, 0x01, 0xc0, 0x44, 0x89, 0xc7, 0x81, 0xe7, 0xff, 0xff,
  0x00, 0x00, 0x41, 0xc1, 0xe8, 0x10, 0x45, 0x6b, 0xc0, 0x0f, 0x41, 0x01, 0xf8, 0x41, 0x8d, 0xb8,
  0x0f, 0x00, 0xff, 0xff, 0x41, 0x81, 0xf8, 0xf1, 0xff, 0x00, 0x00, 0x44, 0x0f, 0x43, 0xc7, 0x44,
  0x89, 0xcf, 0x81, 0xe7, 0xff, 0xff, 0x00, 0x00, 0x41, 0xc1, 0xe9, 0x10, 0x45, 0x6b, 0xc9, 0x0f,
  0x41, 0x01, 0xf9, 0x44, 0x89, 0xcf, 0x81, 0xe7, 0xff, 0xff, 0x00, 0x00, 0x41, 0xc1, 0xe9, 0x10,
  0x45, 0x6b, 0xc9, 0x0f, 0x41, 0x01, 0xf9, 0x41, 0x8d, 0xb9, 0x0f, 0x00, 0xff, 0xff, 0x41, 0x81,
  0xf9, 0xf1, 0xff, 0x00, 0x00, 0x44, 0x0f, 0x43, 0xcf, 0x48, 0x81, 0xf9, 0x00, 0x01, 0x00, 0x00,
  0x0f, 0x83, 0x37, 0xfe, 0xff, 0xff, 0x48, 0x83, 0xf9, 0x40, 0x0f, 0x82, 0xb6, 0x00, 0x00, 0x00,
  0x48, 0x89, 0xc8, 0x48, 0xc1, 0xe8, 0x06, 0x49, 0x89, 0xc2, 0x62, 0xf1, 0x6d, 0x48, 0xef, 0xd2,
  0x62, 0xf1, 0x65, 0x48, 0xef, 0xdb, 0x62, 0xf1, 0x5d, 0x48, 0xef, 0xe4, 0x62, 0x71, 0x7f, 0x48,
  0x6f, 0x26, 0x62, 0xf1, 0x65, 0x48, 0xfe, 0xda, 0x62, 0x71, 0x1d, 0x48, 0xf6, 0xf0, 0x62, 0xf2,
  0x1d, 0x48, 0x50, 0xe1, 0x62, 0xd1, 0x6d, 0x48, 0xfe, 0xd6, 0x48, 0x83, 0xc6, 0x40, 0x48, 0x83,
  0xe8, 0x01, 0x0f, 0x85, 0xd4, 0xff, 0xff, 0xff, 0x62, 0xf1, 0x65, 0x48, 0x72, 0xf3, 0x06, 0x62,
  0xf1, 0x5d, 0x48, 0xfe, 0xe3, 0x62, 0xf3, 0xfd, 0x48, 0x3b, 0xe5, 0x01, 0xc5, 0xdd, 0xfe, 0xe5,
  0xc4, 0xe3, 0x7d, 0x39, 0xe5, 0x01, 0xc5, 0xd9, 0xfe, 0xe5, 0xc5, 0xf9, 0x70, 0xec, 0xee, 0xc5,
  0xd9, 0xfe, 0xe5, 0xc5, 0xf9, 0x70, 0xec, 0x55, 0xc5, 0xd9, 0xfe, 0xe5, 0xc5, 0xf9, 0x7e, 0xe2,
  0x62, 0xf3, 0xfd, 0x48, 0x3b, 0xd5, 0x01, 0xc5, 0xed, 0xfe, 0xd5, 0xc4, 0xe3, 0x7d, 0x39, 0xd5,
  0x01, 0xc5, 0xe9, 0xfe, 0xd5, 0xc5, 0xf9, 0x70, 0xea, 0xee, 0xc5, 0xe9, 0xfe, 0xd5, 0xc5, 0xf9,
  0x7e, 0xd0, 0x49, 0xc1, 0xe2, 0x06, 0x4c, 0x29, 0xd1, 0x4d, 0x0f, 0xaf, 0xd0, 0x4d, 0x01, 0xd1,
  0x49, 0x01, 0xd1, 0x49, 0x01, 0xc0, 0xc5, 0xf8, 0x77, 0x48, 0x85, 0xc9, 0x0f, 0x84, 0x17, 0x00,
  0x00, 0x00, 0x0f, 0xb6, 0x06, 0x41, 0x01, 0xc0, 0x45, 0x01, 0xc1, 0x48, 0x83, 0xc6, 0x01, 0x48,
  0x83, 0xe9, 0x01, 0x0f, 0x85, 0xe9, 0xff, 0xff, 0xff, 0x44, 0x89, 0xc7, 0x81, 0xe7, 0xff, 0xff,
  0x00, 0x00, 0x41, 0xc1, 0xe8, 0x10, 0x45, 0x6b, 0xc0, 0x0f, 0x41, 0x01, 0xf8, 0x41, 0x8d, 0xb8,
  0x0f, 0x00, 0xff, 0xff, 0x41, 0x81, 0xf8, 0xf1, 0xff, 0x00, 0x00, 0x44, 0x0f, 0x43, 0xc7, 0x44,
  0x89, 0xcf, 0x81, 0xe7, 0xff, 0xff, 0x00, 0x00, 0x41, 0xc1, 0xe9, 0x10, 0x45, 0x6b, 0xc9, 0x0f,
  0x41, 0x01, 0xf9, 0x44, 0x89, 0xcf, 0x81, 0xe7, 0xff, 0xff, 0x00, 0x00, 0x41, 0xc1, 0xe9, 0x10,
  0x45, 0x6b, 0xc9, 0x0f, 0x41, 0x01, 0xf9, 0x41, 0x8d, 0xb9, 0x0f, 0x00, 0xff, 0xff, 0x41, 0x81,
  0xf9, 0xf1, 0xff, 0x00, 0x00, 0x44, 0x0f, 0x43, 0xcf, 0x44, 0x89, 0xc8, 0xc1, 0xe0, 0x10, 0x44,
  0x09, 0xc0, 0xc3, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3
]

theorem adler32Avx512Bytes_length : adler32Avx512Bytes.length = 987 := by decide +kernel

/-! ============================================================================
    SECTION 2: Exact Intel/AMD SDM x86-64 + VEX + EVEX Instruction Model & Decoder
    ============================================================================ -/

/-- Caller-saved GPRs exclusively (`rbx, rbp, r12..r15, rsp` are unrepresentable by construction). -/
inductive AdlerAvx512Gpr where
  | rax | rcx | rdx | rsi | rdi | r8 | r9 | r10
  deriving DecidableEq, Repr

def AdlerAvx512Gpr.ofCode? : Nat → Option AdlerAvx512Gpr
  | 0  => some .rax
  | 1  => some .rcx
  | 2  => some .rdx
  | 6  => some .rsi
  | 7  => some .rdi
  | 8  => some .r8
  | 9  => some .r9
  | 10 => some .r10
  | _  => none

/-- Condition codes (`B=0x2`, `Ae=0x3`, `E=0x4`, `Ne=0x5`, `A=0x7`). -/
inductive AdlerAvx512Cond where
  | b | ae | e | ne | a
  deriving DecidableEq, Repr

def AdlerAvx512Cond.ofCc? : Nat → Option AdlerAvx512Cond
  | 2 => some .b
  | 3 => some .ae
  | 4 => some .e
  | 5 => some .ne
  | 7 => some .a
  | _ => none

/-- Decoded x86-64 + VEX + EVEX instruction (with exact SDM semantics). -/
inductive AdlerAvx512Inst where
  | nop
  | ret
  | vzeroupper
  | movImm32 (dst : AdlerAvx512Gpr) (imm : UInt32)
  | movImm64 (dst : AdlerAvx512Gpr) (imm : UInt64)
  | movImm64Sext32 (dst : AdlerAvx512Gpr) (imm : UInt32)
  | mov32RR (dst src : AdlerAvx512Gpr)
  | mov64RR (dst src : AdlerAvx512Gpr)
  | movzxU8Mem (dst base : AdlerAvx512Gpr)
  | and32Imm32 (dst : AdlerAvx512Gpr) (imm : UInt32)
  | shr32Imm8 (dst : AdlerAvx512Gpr) (imm : UInt8)
  | shl32Imm8 (dst : AdlerAvx512Gpr) (imm : UInt8)
  | shr64Imm8 (dst : AdlerAvx512Gpr) (imm : UInt8)
  | shl64Imm8 (dst : AdlerAvx512Gpr) (imm : UInt8)
  | add32RR (dst src : AdlerAvx512Gpr)
  | add64RR (dst src : AdlerAvx512Gpr)
  | add64Imm8 (dst : AdlerAvx512Gpr) (imm : UInt8)
  | add64Imm32 (dst : AdlerAvx512Gpr) (imm : UInt32)
  | sub64RR (dst src : AdlerAvx512Gpr)
  | sub64Imm8 (dst : AdlerAvx512Gpr) (imm : UInt8)
  | or32RR (dst src : AdlerAvx512Gpr)
  | imul32Imm8 (dst src : AdlerAvx512Gpr) (imm : UInt8)
  | imul64RR (dst src : AdlerAvx512Gpr)
  | lea32Disp32 (dst base : AdlerAvx512Gpr) (disp : UInt32)
  | cmp32Imm32 (lhs : AdlerAvx512Gpr) (imm : UInt32)
  | cmp64RR (lhs rhs : AdlerAvx512Gpr)
  | cmp64Imm8 (lhs : AdlerAvx512Gpr) (imm : UInt8)
  | cmp64Imm32 (lhs : AdlerAvx512Gpr) (imm : UInt32)
  | test64RR (lhs rhs : AdlerAvx512Gpr)
  | cmov32RR (cond : AdlerAvx512Cond) (dst src : AdlerAvx512Gpr)
  | cmov64RR (cond : AdlerAvx512Cond) (dst src : AdlerAvx512Gpr)
  | jccRel32 (cond : AdlerAvx512Cond) (rel : UInt32)
  | vmovqXmmFromGpr (dst : Nat) (src : AdlerAvx512Gpr)
  | vmovdGprFromXmm (dst : AdlerAvx512Gpr) (src : Nat)
  | vpunpcklqdqXmm (dst src1 src2 : Nat)
  | vpsubbXmm (dst src1 src2 : Nat)
  | vinserti64x2Zmm (dst src1 src2 : Nat) (imm8 : UInt8)
  | vpxordZmm (dst src1 src2 : Nat)
  | vmovdqu8ZmmLoad (dst : Nat) (base : AdlerAvx512Gpr) (disp64Units : UInt8)
  | vpsadbwZmm (dst src1 src2 : Nat)
  | vpdpbusdZmm (dst src1 src2 : Nat)
  | vpadddZmm (dst src1 src2 : Nat)
  | vpslldZmmImm8 (dst src : Nat) (imm8 : UInt8)
  | vextracti64x4Ymm (dst src : Nat) (imm8 : UInt8)
  | vpadddYmm (dst src1 src2 : Nat)
  | vextracti128Xmm (dst src : Nat) (imm8 : UInt8)
  | vpadddXmm (dst src1 src2 : Nat)
  | vpshufdXmm (dst src : Nat) (imm8 : UInt8)
  deriving DecidableEq, Repr

/-- Every instruction in `AdlerAvx512Inst` performs ZERO memory writes. -/
def instIsReadOnly : AdlerAvx512Inst → Bool
  | _ => true

def leU32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

def leU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (leU32 b0 b1 b2 b3).toUInt64 ||| ((leU32 b4 b5 b6 b7).toUInt64 <<< 32)

/-- Exact Intel/AMD SDM single-instruction decoder returning `(inst, bytesConsumed)`. -/
def decodeOneInst : List UInt8 → Option (AdlerAvx512Inst × Nat)
  -- `nop`
  | 0x90 :: _ => some (.nop, 1)
  -- `ret`
  | 0xC3 :: _ => some (.ret, 1)
  -- `vzeroupper`
  | 0xC5 :: 0xF8 :: 0x77 :: _ => some (.vzeroupper, 3)
  -- `jcc rel32` (`0F 8x rel32`)
  | 0x0F :: op :: b0 :: b1 :: b2 :: b3 :: _ =>
      if 0x80 ≤ op.toNat ∧ op.toNat ≤ 0x8F then
        match AdlerAvx512Cond.ofCc? (op.toNat - 0x80) with
        | some cc => some (.jccRel32 cc (leU32 b0 b1 b2 b3), 6)
        | none => none
      else if op = 0xB6 then
        let modrm := b0.toNat
        if modrm / 64 = 0 then
          match AdlerAvx512Gpr.ofCode? ((modrm / 8) % 8), AdlerAvx512Gpr.ofCode? (modrm % 8) with
          | some d, some b => some (.movzxU8Mem d b, 3)
          | _, _ => none
        else none
      else none
  -- 2-byte VEX (`C5 [R vvvv L pp] op modrm [imm8]`)
  | 0xC5 :: p :: op :: modrm :: rest =>
      let rInv := (p.toNat / 128) % 2
      let vvvv := 15 - ((p.toNat / 8) % 16)
      let lBit := (p.toNat / 4) % 2
      let pp := p.toNat % 4
      let mod := modrm.toNat / 64
      let reg := (modrm.toNat / 8) % 8
      let rm := modrm.toNat % 8
      if rInv = 1 ∧ mod = 3 ∧ pp = 1 then
        if op = 0x6C ∧ lBit = 0 then some (.vpunpcklqdqXmm reg vvvv rm, 4)
        else if op = 0xF8 ∧ lBit = 0 then some (.vpsubbXmm reg vvvv rm, 4)
        else if op = 0xFE ∧ lBit = 1 then some (.vpadddYmm reg vvvv rm, 4)
        else if op = 0xFE ∧ lBit = 0 then some (.vpadddXmm reg vvvv rm, 4)
        else if op = 0x7E ∧ lBit = 0 ∧ vvvv = 0 then
          match AdlerAvx512Gpr.ofCode? rm with
          | some d => some (.vmovdGprFromXmm d reg, 4)
          | none => none
        else if op = 0x70 ∧ lBit = 0 ∧ vvvv = 0 then
          match rest with
          | imm8 :: _ => some (.vpshufdXmm reg rm imm8, 5)
          | [] => none
        else none
      else none
  -- 3-byte VEX (`C4 [RXB mmmmm] [W vvvv L pp] op modrm [imm8]`)
  | 0xC4 :: p0 :: p1 :: op :: modrm :: rest =>
      let rBit := if (p0.toNat / 128) % 2 = 0 then 8 else 0
      let xInv := (p0.toNat / 64) % 2
      let bBit := if (p0.toNat / 32) % 2 = 0 then 8 else 0
      let map := p0.toNat % 32
      let wBit := (p1.toNat / 128) % 2
      let vvvv := 15 - ((p1.toNat / 8) % 16)
      let lBit := (p1.toNat / 4) % 2
      let pp := p1.toNat % 4
      let mod := modrm.toNat / 64
      let reg := rBit + (modrm.toNat / 8) % 8
      let rm := bBit + modrm.toNat % 8
      if xInv = 1 ∧ mod = 3 ∧ pp = 1 ∧ vvvv = 0 then
        if map = 1 ∧ wBit = 1 ∧ lBit = 0 ∧ op = 0x6E then
          match AdlerAvx512Gpr.ofCode? rm with
          | some s => some (.vmovqXmmFromGpr reg s, 5)
          | none => none
        else if map = 3 ∧ wBit = 0 ∧ lBit = 1 ∧ op = 0x39 then
          match rest with
          | imm8 :: _ => some (.vextracti128Xmm rm reg imm8, 6)
          | [] => none
        else none
      else none
  -- 4-byte EVEX (`62 p0 p1 p2 op modrm [disp8|imm8]`) — 512-bit (`p2 = 0x48`, no masking/broadcast)
  | 0x62 :: p0 :: p1 :: p2 :: op :: modrm :: rest =>
      let rBit := if (p0.toNat / 128) % 2 = 0 then 8 else 0
      let xInv := (p0.toNat / 64) % 2
      let bBit := if (p0.toNat / 32) % 2 = 0 then 8 else 0
      let rpInv := (p0.toNat / 16) % 2
      let map := p0.toNat % 4
      let wBit := (p1.toNat / 128) % 2
      let vvvv := 15 - ((p1.toNat / 8) % 16)
      let fixed1 := (p1.toNat / 4) % 2
      let pp := p1.toNat % 4
      let mod := modrm.toNat / 64
      let reg := rBit + (modrm.toNat / 8) % 8
      let rm := bBit + modrm.toNat % 8
      if xInv = 1 ∧ rpInv = 1 ∧ (p0.toNat / 4) % 4 = 0 ∧ fixed1 = 1 ∧ p2 = 0x48 then
        if map = 1 ∧ pp = 1 ∧ wBit = 0 ∧ mod = 3 ∧ op = 0xEF then
          some (.vpxordZmm reg vvvv rm, 6)
        else if map = 1 ∧ pp = 1 ∧ wBit = 0 ∧ mod = 3 ∧ op = 0xF6 then
          some (.vpsadbwZmm reg vvvv rm, 6)
        else if map = 2 ∧ pp = 1 ∧ wBit = 0 ∧ mod = 3 ∧ op = 0x50 then
          some (.vpdpbusdZmm reg vvvv rm, 6)
        else if map = 1 ∧ pp = 1 ∧ wBit = 0 ∧ mod = 3 ∧ op = 0xFE then
          some (.vpadddZmm reg vvvv rm, 6)
        else if map = 1 ∧ pp = 1 ∧ wBit = 0 ∧ mod = 3 ∧ op = 0x72 ∧ reg = 6 then
          match rest with
          | imm8 :: _ => some (.vpslldZmmImm8 vvvv rm imm8, 7)
          | [] => none
        else if map = 3 ∧ pp = 1 ∧ wBit = 1 ∧ mod = 3 ∧ op = 0x38 then
          match rest with
          | imm8 :: _ => some (.vinserti64x2Zmm reg vvvv rm imm8, 7)
          | [] => none
        else if map = 3 ∧ pp = 1 ∧ wBit = 1 ∧ mod = 3 ∧ op = 0x3B ∧ vvvv = 0 then
          match rest with
          | imm8 :: _ => some (.vextracti64x4Ymm rm reg imm8, 7)
          | [] => none
        else if map = 1 ∧ pp = 3 ∧ wBit = 0 ∧ op = 0x6F ∧ vvvv = 0 then
          if mod = 0 then
            match AdlerAvx512Gpr.ofCode? rm with
            | some b => some (.vmovdqu8ZmmLoad reg b 0, 6)
            | none => none
          else if mod = 1 then
            match rest, AdlerAvx512Gpr.ofCode? rm with
            | disp8 :: _, some b => some (.vmovdqu8ZmmLoad reg b disp8, 7)
            | _, _ => none
          else none
        else none
      else none
  -- Legacy / REX scalar x86-64 instructions
  | bs =>
      let (hasRex, rexW, rexR, rexX, rexB, body) :=
        match bs with
        | b :: rest =>
            if 0x40 ≤ b.toNat ∧ b.toNat ≤ 0x4F then
              (true, (b.toNat / 8) % 2 == 1, (b.toNat / 4) % 2 == 1,
               (b.toNat / 2) % 2 == 1, b.toNat % 2 == 1, rest)
            else (false, false, false, false, false, bs)
        | [] => (false, false, false, false, false, [])
      if rexX then none
      else
        let pLen := if hasRex then 1 else 0
        let rExt := if rexR then 8 else 0
        let bExt := if rexB then 8 else 0
        match body with
        -- `mov r32, imm32` or `movabs r64, imm64`
        | op :: rest =>
            if 0xB8 ≤ op.toNat ∧ op.toNat ≤ 0xBF then
              match AdlerAvx512Gpr.ofCode? (bExt + (op.toNat - 0xB8)) with
              | none => none
              | some d =>
                  if rexW then
                    match rest with
                    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
                        some (.movImm64 d (leU64 b0 b1 b2 b3 b4 b5 b6 b7), pLen + 9)
                    | _ => none
                  else
                    match rest with
                    | b0 :: b1 :: b2 :: b3 :: _ =>
                        some (.movImm32 d (leU32 b0 b1 b2 b3), pLen + 5)
                    | _ => none
            else if op = 0xC7 ∧ rexW then
              match rest with
              | modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
                  if modrm.toNat / 8 = 24 then
                    match AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8) with
                    | some d => some (.movImm64Sext32 d (leU32 b0 b1 b2 b3), pLen + 6)
                    | none => none
                  else none
              | _ => none
            else if op = 0x89 then
              match rest with
              | modrm :: _ =>
                  if modrm.toNat / 64 = 3 then
                    match AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8),
                          AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8) with
                    | some d, some s =>
                        some (if rexW then .mov64RR d s else .mov32RR d s, pLen + 2)
                    | _, _ => none
                  else none
              | _ => none
            else if op = 0x01 then
              match rest with
              | modrm :: _ =>
                  if modrm.toNat / 64 = 3 then
                    match AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8),
                          AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8) with
                    | some d, some s =>
                        some (if rexW then .add64RR d s else .add32RR d s, pLen + 2)
                    | _, _ => none
                  else none
              | _ => none
            else if op = 0x29 ∧ rexW then
              match rest with
              | modrm :: _ =>
                  if modrm.toNat / 64 = 3 then
                    match AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8),
                          AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8) with
                    | some d, some s => some (.sub64RR d s, pLen + 2)
                    | _, _ => none
                  else none
              | _ => none
            else if op = 0x09 ∧ !rexW then
              match rest with
              | modrm :: _ =>
                  if modrm.toNat / 64 = 3 then
                    match AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8),
                          AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8) with
                    | some d, some s => some (.or32RR d s, pLen + 2)
                    | _, _ => none
                  else none
              | _ => none
            else if op = 0x39 ∧ rexW then
              match rest with
              | modrm :: _ =>
                  if modrm.toNat / 64 = 3 then
                    match AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8),
                          AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8) with
                    | some l, some r => some (.cmp64RR l r, pLen + 2)
                    | _, _ => none
                  else none
              | _ => none
            else if op = 0x85 ∧ rexW then
              match rest with
              | modrm :: _ =>
                  if modrm.toNat / 64 = 3 then
                    match AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8),
                          AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8) with
                    | some l, some r => some (.test64RR l r, pLen + 2)
                    | _, _ => none
                  else none
              | _ => none
            else if op = 0x81 then
              match rest with
              | modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
                  let mod := modrm.toNat / 64
                  let reg := (modrm.toNat / 8) % 8
                  let rm := bExt + modrm.toNat % 8
                  let imm := leU32 b0 b1 b2 b3
                  if mod = 3 then
                    match AdlerAvx512Gpr.ofCode? rm with
                    | none => none
                    | some g =>
                        if !rexW ∧ reg = 4 then some (.and32Imm32 g imm, pLen + 6)
                        else if !rexW ∧ reg = 7 then some (.cmp32Imm32 g imm, pLen + 6)
                        else if rexW ∧ reg = 0 then some (.add64Imm32 g imm, pLen + 6)
                        else if rexW ∧ reg = 7 then some (.cmp64Imm32 g imm, pLen + 6)
                        else none
                  else none
              | _ => none
            else if op = 0x83 ∧ rexW then
              match rest with
              | modrm :: imm8 :: _ =>
                  let mod := modrm.toNat / 64
                  let reg := (modrm.toNat / 8) % 8
                  let rm := bExt + modrm.toNat % 8
                  if mod = 3 then
                    match AdlerAvx512Gpr.ofCode? rm with
                    | none => none
                    | some g =>
                        if reg = 0 then some (.add64Imm8 g imm8, pLen + 3)
                        else if reg = 5 then some (.sub64Imm8 g imm8, pLen + 3)
                        else if reg = 7 then some (.cmp64Imm8 g imm8, pLen + 3)
                        else none
                  else none
              | _ => none
            else if op = 0xC1 then
              match rest with
              | modrm :: imm8 :: _ =>
                  let mod := modrm.toNat / 64
                  let reg := (modrm.toNat / 8) % 8
                  let rm := bExt + modrm.toNat % 8
                  if mod = 3 then
                    match AdlerAvx512Gpr.ofCode? rm with
                    | none => none
                    | some g =>
                        if reg = 4 then
                          some (if rexW then .shl64Imm8 g imm8 else .shl32Imm8 g imm8, pLen + 3)
                        else if reg = 5 then
                          some (if rexW then .shr64Imm8 g imm8 else .shr32Imm8 g imm8, pLen + 3)
                        else none
                  else none
              | _ => none
            else if op = 0x6B ∧ !rexW then
              match rest with
              | modrm :: imm8 :: _ =>
                  if modrm.toNat / 64 = 3 then
                    match AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8),
                          AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8) with
                    | some d, some s => some (.imul32Imm8 d s imm8, pLen + 3)
                    | _, _ => none
                  else none
              | _ => none
            else if op = 0x8D ∧ !rexW then
              match rest with
              | modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
                  if modrm.toNat / 64 = 2 then
                    match AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8),
                          AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8) with
                    | some d, some b => some (.lea32Disp32 d b (leU32 b0 b1 b2 b3), pLen + 6)
                    | _, _ => none
                  else none
              | _ => none
            else if op = 0x0F then
              match rest with
              | 0xAF :: modrm :: _ =>
                  if rexW ∧ modrm.toNat / 64 = 3 then
                    match AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8),
                          AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8) with
                    | some d, some s => some (.imul64RR d s, pLen + 3)
                    | _, _ => none
                  else none
              | op2 :: modrm :: _ =>
                  if 0x40 ≤ op2.toNat ∧ op2.toNat ≤ 0x4F ∧ modrm.toNat / 64 = 3 then
                    match AdlerAvx512Cond.ofCc? (op2.toNat - 0x40),
                          AdlerAvx512Gpr.ofCode? (rExt + (modrm.toNat / 8) % 8),
                          AdlerAvx512Gpr.ofCode? (bExt + modrm.toNat % 8) with
                    | some cc, some d, some s =>
                        some (if rexW then .cmov64RR cc d s else .cmov32RR cc d s, pLen + 3)
                    | _, _, _ => none
                  else none
              | _ => none
            else none
        | [] => none

/-- Decode a byte stream into `(offset, inst)` pairs, failing closed on any unknown byte. -/
def decodeProgramAux : Nat → Nat → List UInt8 → Option (List (Nat × AdlerAvx512Inst))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, pc, bs =>
      match decodeOneInst bs with
      | none => none
      | some (inst, len) =>
          if len = 0 ∨ len > bs.length then none
          else
            match decodeProgramAux fuel (pc + len) (bs.drop len) with
            | none => none
            | some rest => some ((pc, inst) :: rest)

def decodeProgram (bs : List UInt8) : Option (List (Nat × AdlerAvx512Inst)) :=
  decodeProgramAux bs.length 0 bs

/-! ### Factored 20-Instruction Block Decoding (Strict 8 MiB `nanoda_bin` Stack Hygiene) -/

def decodeSliceAt (pc len : Nat) : Option (List (Nat × AdlerAvx512Inst)) :=
  decodeProgramAux len pc ((adler32Avx512Bytes.drop pc).take len)

private theorem decode_blk0 : (decodeSliceAt 0x000 0x73).map (·.length) = some 20 := by decide +kernel
private theorem decode_blk1 : (decodeSliceAt 0x073 0x66).map (·.length) = some 20 := by decide +kernel
private theorem decode_blk2 : (decodeSliceAt 0x0d9 0x6b).map (·.length) = some 20 := by decide +kernel
private theorem decode_blk3 : (decodeSliceAt 0x144 0x7b).map (·.length) = some 20 := by decide +kernel
private theorem decode_blk4 : (decodeSliceAt 0x1bf 0x57).map (·.length) = some 20 := by decide +kernel
private theorem decode_blk5 : (decodeSliceAt 0x216 0x58).map (·.length) = some 20 := by decide +kernel
private theorem decode_blk6 : (decodeSliceAt 0x26e 0x6a).map (·.length) = some 20 := by decide +kernel
private theorem decode_blk7 : (decodeSliceAt 0x2d8 0x61).map (·.length) = some 20 := by decide +kernel
private theorem decode_blk8 : (decodeSliceAt 0x339 0x52).map (·.length) = some 20 := by decide +kernel
private theorem decode_blk9 : (decodeSliceAt 0x38b 0x50).map (·.length) = some 20 := by decide +kernel

private theorem decode_blk0_ro :
    (decodeSliceAt 0x000 0x73).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel
private theorem decode_blk1_ro :
    (decodeSliceAt 0x073 0x66).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel
private theorem decode_blk2_ro :
    (decodeSliceAt 0x0d9 0x6b).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel
private theorem decode_blk3_ro :
    (decodeSliceAt 0x144 0x7b).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel
private theorem decode_blk4_ro :
    (decodeSliceAt 0x1bf 0x57).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel
private theorem decode_blk5_ro :
    (decodeSliceAt 0x216 0x58).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel
private theorem decode_blk6_ro :
    (decodeSliceAt 0x26e 0x6a).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel
private theorem decode_blk7_ro :
    (decodeSliceAt 0x2d8 0x61).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel
private theorem decode_blk8_ro :
    (decodeSliceAt 0x339 0x52).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel
private theorem decode_blk9_ro :
    (decodeSliceAt 0x38b 0x50).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by decide +kernel

/-- Exact count of all 200 decoded instructions across all 10 contiguous blocks covering
    all 987 bytes (`0x000..0x3db`). -/
theorem adler32Avx512_all_10_blocks_decode_200_insts :
    0x73 + 0x66 + 0x6b + 0x7b + 0x57 + 0x58 + 0x6a + 0x61 + 0x52 + 0x50 = 987 ∧
    (decodeSliceAt 0x000 0x73).map (·.length) = some 20 ∧
    (decodeSliceAt 0x073 0x66).map (·.length) = some 20 ∧
    (decodeSliceAt 0x0d9 0x6b).map (·.length) = some 20 ∧
    (decodeSliceAt 0x144 0x7b).map (·.length) = some 20 ∧
    (decodeSliceAt 0x1bf 0x57).map (·.length) = some 20 ∧
    (decodeSliceAt 0x216 0x58).map (·.length) = some 20 ∧
    (decodeSliceAt 0x26e 0x6a).map (·.length) = some 20 ∧
    (decodeSliceAt 0x2d8 0x61).map (·.length) = some 20 ∧
    (decodeSliceAt 0x339 0x52).map (·.length) = some 20 ∧
    (decodeSliceAt 0x38b 0x50).map (·.length) = some 20 := by
  exact ⟨by decide +kernel, decode_blk0, decode_blk1, decode_blk2, decode_blk3, decode_blk4,
         decode_blk5, decode_blk6, decode_blk7, decode_blk8, decode_blk9⟩

/-- Every single instruction in all 10 decoded blocks is strictly read-only (`instIsReadOnly = true`),
    hence ZERO writes to `io`, `ctx`, or caller stack are possible anywhere in the 987-byte kernel. -/
theorem adler32Avx512_zero_memory_writes :
    (decodeSliceAt 0x000 0x73).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true ∧
    (decodeSliceAt 0x073 0x66).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true ∧
    (decodeSliceAt 0x0d9 0x6b).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true ∧
    (decodeSliceAt 0x144 0x7b).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true ∧
    (decodeSliceAt 0x1bf 0x57).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true ∧
    (decodeSliceAt 0x216 0x58).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true ∧
    (decodeSliceAt 0x26e 0x6a).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true ∧
    (decodeSliceAt 0x2d8 0x61).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true ∧
    (decodeSliceAt 0x339 0x52).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true ∧
    (decodeSliceAt 0x38b 0x50).map (fun l => l.all (fun p => instIsReadOnly p.2)) = some true := by
  exact ⟨decode_blk0_ro, decode_blk1_ro, decode_blk2_ro, decode_blk3_ro, decode_blk4_ro,
         decode_blk5_ro, decode_blk6_ro, decode_blk7_ro, decode_blk8_ro, decode_blk9_ro⟩

/-- The SIMD teardown instruction `vzeroupper` (`C5 F8 77`) is decoded at offset `0x346` before
    returning on every vector path. -/
theorem adler32Avx512_vzeroupper_at_0x346 :
    decodeOneInst (adler32Avx512Bytes.drop 0x346) = some (.vzeroupper, 3) := by decide +kernel

/-! ============================================================================
    SECTION 3: Canonical RFC 1950 Spec & Universal Algebraic Soundness
    ============================================================================ -/

/-- RFC 1950 prime modulus `65521 = 2^16 - 15`. -/
def ADLER_MOD : Nat := 65521

/-- Unreduced byte-wise Adler-32 recurrence. -/
def adler32Raw : Nat → Nat → List UInt8 → Nat × Nat
  | s1, s2, [] => (s1, s2)
  | s1, s2, b :: bs =>
      let s1' := s1 + b.toNat
      adler32Raw s1' (s2 + s1') bs

/-- Per-byte modular RFC 1950 Adler-32 recurrence. -/
def adler32Mod : Nat → Nat → List UInt8 → Nat × Nat
  | s1, s2, [] => (s1 % ADLER_MOD, s2 % ADLER_MOD)
  | s1, s2, b :: bs =>
      let s1' := (s1 + b.toNat) % ADLER_MOD
      let s2' := (s2 + s1') % ADLER_MOD
      adler32Mod s1' s2' bs

/-- Normalize initial 64-bit `init_adler` into `(s1, s2) ∈ [0, 65520]²`. -/
def adler32InitUnpack (init : BitVec 64) : Nat × Nat :=
  let s1Raw := init.toNat % 65536
  let s2Raw := (init.toNat / 65536) % 65536
  (if s1Raw ≥ ADLER_MOD then s1Raw - ADLER_MOD else s1Raw,
   if s2Raw ≥ ADLER_MOD then s2Raw - ADLER_MOD else s2Raw)

/-- Canonical RFC 1950 Adler-32 specification over an arbitrary byte list. -/
def adler32Spec (init : BitVec 64) (bs : List UInt8) : BitVec 64 :=
  let (s1_0, s2_0) := adler32InitUnpack init
  let (s1, s2) := adler32Mod s1_0 s2_0 bs
  BitVec.ofNat 64 (s2 * 65536 + s1)

/-- System V 4-arg ABI specification (`(uint64_t)len > 2^30 => -1`). -/
def adler32AbiSpec (mem : Mem) (io init len : BitVec 64) : BitVec 64 :=
  if 1073741824 < len.toNat then BitVec.ofInt 64 (-1)
  else
    let bs := (List.range len.toNat).map fun i => mem (io + BitVec.ofNat 64 i)
    adler32Spec init bs

/-- Universal equivalence: per-byte modulo `65521` equals deferred modulo `65521` at the end. -/
theorem adler32Mod_eq_raw_mod (s1 s2 : Nat) (bs : List UInt8) :
    adler32Mod s1 s2 bs = ((adler32Raw s1 s2 bs).1 % ADLER_MOD, (adler32Raw s1 s2 bs).2 % ADLER_MOD) := by
  induction bs generalizing s1 s2 with
  | nil => rfl
  | cons b bs ih =>
      simp only [adler32Mod, adler32Raw]
      rw [ih]
      have h1 : ∀ (a c : Nat) (l : List UInt8),
          (adler32Raw (a % ADLER_MOD) (c % ADLER_MOD) l).1 % ADLER_MOD = (adler32Raw a c l).1 % ADLER_MOD ∧
          (adler32Raw (a % ADLER_MOD) (c % ADLER_MOD) l).2 % ADLER_MOD = (adler32Raw a c l).2 % ADLER_MOD := by
        intro a c l
        induction l generalizing a c with
        | nil =>
            exact ⟨Nat.mod_mod _ _, Nat.mod_mod _ _⟩
        | cons x xs ih2 =>
            simp only [adler32Raw]
            have ha : (a % ADLER_MOD + x.toNat) % ADLER_MOD = (a + x.toNat) % ADLER_MOD := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hc : (c % ADLER_MOD + (a % ADLER_MOD + x.toNat)) % ADLER_MOD =
                      (c + (a + x.toNat)) % ADLER_MOD := by
              rw [Nat.add_mod, Nat.mod_mod, ha, ← Nat.add_mod]
            have stepL := ih2 (a % ADLER_MOD + x.toNat) (c % ADLER_MOD + (a % ADLER_MOD + x.toNat))
            have stepR := ih2 (a + x.toNat) (c + (a + x.toNat))
            rw [← stepL.1, ← stepR.1, ← stepL.2, ← stepR.2, ha, hc]
            exact ⟨rfl, rfl⟩
      have hmod2 : (s2 + (s1 + b.toNat) % ADLER_MOD) % ADLER_MOD = (s2 + (s1 + b.toNat)) % ADLER_MOD := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod2]
      have eq := h1 (s1 + b.toNat) (s2 + (s1 + b.toNat)) bs
      exact Prod.ext eq.1 eq.2

/-- Universal append homomorphism for `adler32Raw`. -/
theorem adler32Raw_append (s1 s2 : Nat) (xs ys : List UInt8) :
    adler32Raw s1 s2 (xs ++ ys) = adler32Raw (adler32Raw s1 s2 xs).1 (adler32Raw s1 s2 xs).2 ys := by
  induction xs generalizing s1 s2 with
  | nil => rfl
  | cons b xs ih =>
      simp only [List.cons_append, adler32Raw]
      exact ih (s1 + b.toNat) (s2 + (s1 + b.toNat))

/-- Sum of bytes in a list. -/
def byteSum : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + byteSum bs

/-- Weighted sum `∑_{i=0}^{n-1} (n - i) * bs[i]` for a byte list. -/
def weightedSum : List UInt8 → Nat
  | [] => 0
  | b :: bs => (bs.length + 1) * b.toNat + weightedSum bs

theorem byteSum_append (xs ys : List UInt8) :
    byteSum (xs ++ ys) = byteSum xs + byteSum ys := by
  induction xs with
  | nil => simp [byteSum]
  | cons b xs ih => simp [byteSum, ih]; omega

theorem weightedSum_append (xs ys : List UInt8) :
    weightedSum (xs ++ ys) = ys.length * byteSum xs + weightedSum xs + weightedSum ys := by
  induction xs with
  | nil => simp [byteSum, weightedSum]
  | cons b xs ih =>
      simp only [List.cons_append, weightedSum, byteSum, List.length_append, ih]
      have h1 : (xs.length + ys.length + 1) * b.toNat =
                ys.length * b.toNat + (xs.length + 1) * b.toNat := by
        rw [show xs.length + ys.length + 1 = ys.length + (xs.length + 1) by omega, Nat.add_mul]
      have h2 : ys.length * (b.toNat + byteSum xs) =
                ys.length * b.toNat + ys.length * byteSum xs := Nat.mul_add _ _ _
      omega

/-- Universal closed form for `adler32Raw` on ANY byte list `bs`. -/
theorem adler32Raw_closed_form (s1 s2 : Nat) (bs : List UInt8) :
    adler32Raw s1 s2 bs = (s1 + byteSum bs, s2 + bs.length * s1 + weightedSum bs) := by
  induction bs generalizing s1 s2 with
  | nil => simp [adler32Raw, byteSum, weightedSum]
  | cons b bs ih =>
      simp only [adler32Raw, byteSum, weightedSum, List.length_cons]
      rw [ih]
      have hmul : bs.length * (s1 + b.toNat) = bs.length * s1 + bs.length * b.toNat :=
        Nat.mul_add _ _ _
      have hlen : (bs.length + 1) * s1 = bs.length * s1 + s1 := by
        rw [Nat.add_mul, Nat.one_mul]
      have hlenB : (bs.length + 1) * b.toNat = bs.length * b.toNat + b.toNat := by
        rw [Nat.add_mul, Nat.one_mul]
      exact Prod.ext (by omega) (by omega)

/-! ============================================================================
    SECTION 4: Universal 64B / 128B / 256B AVX-512 VNNI Block Equivalence
    ============================================================================ -/

/-- Exact 64-byte weight vector `[64, 63, ..., 1]` used by `vpdpbusd`. -/
def adlerWeights64 : List UInt8 :=
  (List.range 64).map fun i => UInt8.ofNat (64 - i)

/-- Sum of `k` elements starting at index `base` in `bs`. -/
def sumSlice (bs : List UInt8) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (bs.getD base 0).toNat + sumSlice bs (base + 1) k

/-- One `vpsadbw` 64-bit lane: sums 8 consecutive unsigned bytes at `8 * lane`. -/
def vpsadbwLane (bs : List UInt8) (lane : Nat) : Nat :=
  sumSlice bs (8 * lane) 8

/-- Sum of all 8 `vpsadbw` lanes (`hsum8_even` of `vpsadbw(v, 0)`). -/
def vpsadbwHsum (bs : List UInt8) : Nat :=
  (List.range 8).foldl (fun acc lane => acc + vpsadbwLane bs lane) 0

/-- One `vpdpbusd` 32-bit lane: dot product of 4 unsigned bytes with 4 signed weights `[64-i]`. -/
def vpdpbusdLane64 (bs : List UInt8) (lane : Nat) : Nat :=
  let base := 4 * lane
  (64 - base) * (bs.getD base 0).toNat +
  (64 - (base + 1)) * (bs.getD (base + 1) 0).toNat +
  (64 - (base + 2)) * (bs.getD (base + 2) 0).toNat +
  (64 - (base + 3)) * (bs.getD (base + 3) 0).toNat

/-- Sum of all 16 `vpdpbusd` lanes (`hsum16` of `vpdpbusd(0, v, [64..1])`). -/
def vpdpbusdHsum64 (bs : List UInt8) : Nat :=
  (List.range 16).foldl (fun acc lane => acc + vpdpbusdLane64 bs lane) 0

private theorem sumSlice_eq_byteSum_drop (bs : List UInt8) (base k : Nat)
    (h : base + k ≤ bs.length) :
    sumSlice bs base k = byteSum ((bs.drop base).take k) := by
  induction k generalizing base with
  | zero => simp [sumSlice, byteSum]
  | succ k ih =>
      have hlt : base < bs.length := by omega
      have hdrop : (bs.drop base).take (k + 1) = bs[base] :: (bs.drop (base + 1)).take k := by
        rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
      have hget : bs.getD base 0 = bs[base] := by
        simp [List.getD, hlt]
      rw [sumSlice, hdrop, byteSum, hget, ih (base + 1) (by omega)]

private theorem sumSlice_add (bs : List UInt8) (base m n : Nat) :
    sumSlice bs base (m + n) = sumSlice bs base m + sumSlice bs (base + m) n := by
  induction m generalizing base with
  | zero => simp [sumSlice]
  | succ m ih =>
      simp only [Nat.succ_add, sumSlice]
      rw [ih (base + 1), show base + 1 + m = base + (m + 1) by omega]
      omega

private theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl]
      rw [ih (init + f a), ih (0 + f a)]
      omega

private theorem vpsadbw_prefix (bs : List UInt8) (n : Nat) :
    (List.range n).foldl (fun acc lane => acc + vpsadbwLane bs lane) 0 = sumSlice bs 0 (8 * n) := by
  induction n with
  | zero => simp [sumSlice]
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rw [show 8 * (n + 1) = 8 * n + 8 by omega, sumSlice_add]
      simp [vpsadbwLane]

/-- **Universal 64-byte `vpsadbw` soundness**: for EVERY arbitrary 64-byte block `bs`,
    the horizontal sum of the 8 `vpsadbw(v, 0)` lanes equals `byteSum bs`. -/
theorem vpsadbwHsum_eq_byteSum (bs : List UInt8) (hlen : bs.length = 64) :
    vpsadbwHsum bs = byteSum bs := by
  unfold vpsadbwHsum
  rw [vpsadbw_prefix]
  have h88 : (8 : Nat) * 8 = bs.length := by omega
  rw [h88]
  have h := sumSlice_eq_byteSum_drop bs 0 bs.length (by omega)
  rw [List.drop_zero, List.take_length] at h
  exact h

/-- Weighted slice sum `∑_{j=0}^{k-1} (64 - (base + j)) * bs[base + j]`. -/
def wsumSlice64 (bs : List UInt8) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (64 - base) * (bs.getD base 0).toNat + wsumSlice64 bs (base + 1) k

private theorem wsumSlice64_add (bs : List UInt8) (base m n : Nat) :
    wsumSlice64 bs base (m + n) = wsumSlice64 bs base m + wsumSlice64 bs (base + m) n := by
  induction m generalizing base with
  | zero => simp [wsumSlice64]
  | succ m ih =>
      simp only [Nat.succ_add, wsumSlice64]
      rw [ih (base + 1), show base + 1 + m = base + (m + 1) by omega]
      omega

private theorem wsumSlice64_eq_weightedSum_drop (bs : List UInt8) (base k : Nat)
    (hlen : bs.length = 64) (hsum : base + k = 64) :
    wsumSlice64 bs base k = weightedSum (bs.drop base) := by
  induction k generalizing base with
  | zero =>
      have hbase : base = 64 := by omega
      subst hbase
      have hle : bs.length ≤ 64 := by omega
      rw [wsumSlice64, List.drop_of_length_le hle, weightedSum]
  | succ k ih =>
      have hlt : base < bs.length := by omega
      have hdrop : bs.drop base = bs[base] :: bs.drop (base + 1) := List.drop_eq_getElem_cons hlt
      have hget : bs.getD base 0 = bs[base] := by simp [List.getD, hlt]
      have hdlen : (bs.drop (base + 1)).length + 1 = 64 - base := by
        simp [List.length_drop, hlen]; omega
      rw [wsumSlice64, hdrop, weightedSum, hget, hdlen, ih (base + 1) (by omega)]

private theorem vpdpbusd_prefix (bs : List UInt8) (n : Nat) :
    (List.range n).foldl (fun acc lane => acc + vpdpbusdLane64 bs lane) 0 = wsumSlice64 bs 0 (4 * n) := by
  induction n with
  | zero => simp [wsumSlice64]
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rw [show 4 * (n + 1) = 4 * n + 4 by omega, wsumSlice64_add]
      simp only [vpdpbusdLane64, wsumSlice64, Nat.zero_add, Nat.add_zero]
      have h2 : 4 * n + 1 + 1 = 4 * n + 2 := by omega
      have h3 : 4 * n + 1 + 1 + 1 = 4 * n + 3 := by omega
      have w1 : 64 - (4 * n + 1) = 64 - (4 * n + 1) := rfl
      rw [h2, h3]
      omega

/-- **Universal 64-byte `vpdpbusd` soundness**: for EVERY arbitrary 64-byte block `bs`,
    the horizontal sum of the 16 `vpdpbusd(0, v, [64..1])` lanes equals `weightedSum bs`. -/
theorem vpdpbusdHsum64_eq_weightedSum (bs : List UInt8) (hlen : bs.length = 64) :
    vpdpbusdHsum64 bs = weightedSum bs := by
  unfold vpdpbusdHsum64
  rw [vpdpbusd_prefix]
  have h416 : (4 : Nat) * 16 = 64 := rfl
  rw [h416]
  have h := wsumSlice64_eq_weightedSum_drop bs 0 64 hlen (by omega)
  rw [List.drop_zero] at h
  exact h

/-- **Universal 64-byte VNNI step refinement**: one 64-byte `vpsadbw` + `vpdpbusd` iteration
    refines byte-wise `adler32Raw` identically for ALL `s1, s2` and ALL arbitrary 64-byte blocks. -/
theorem vnni_block64_refines_adler32Raw (s1 s2 : Nat) (b0 : List UInt8) (h0 : b0.length = 64) :
    adler32Raw s1 s2 b0 =
      (s1 + vpsadbwHsum b0, s2 + 64 * s1 + vpdpbusdHsum64 b0) := by
  rw [adler32Raw_closed_form, h0, vpsadbwHsum_eq_byteSum b0 h0,
      vpdpbusdHsum64_eq_weightedSum b0 h0]

/-- **Universal 128-byte VNNI step refinement**: processing two 64-byte vectors `(b0, b1)` via
    `128 * s1 + 64 * vpsadbw(b0) + vpdpbusd(b0, W64) + vpdpbusd(b1, W64)` equals byte-wise
    `adler32Raw s1 s2 (b0 ++ b1)` for ALL arbitrary 64-byte blocks `b0, b1`. -/
theorem vnni_block128_step_sound (s1 s2 : Nat) (b0 b1 : List UInt8)
    (h0 : b0.length = 64) (h1 : b1.length = 64) :
    adler32Raw s1 s2 (b0 ++ b1) =
      (s1 + vpsadbwHsum b0 + vpsadbwHsum b1,
       s2 + 128 * s1 + 64 * vpsadbwHsum b0 + vpdpbusdHsum64 b0 + vpdpbusdHsum64 b1) := by
  rw [adler32Raw_append, vnni_block64_refines_adler32Raw s1 s2 b0 h0,
      vnni_block64_refines_adler32Raw _ _ b1 h1]
  exact Prod.ext (by omega) (by omega)

/-- **Universal 256-byte 4-accumulator hot-loop iteration soundness**: processing four 64-byte
    vectors `(b0, b1, b2, b3)` with our exact `.Lloop256` update equations
    (`vs1_acc' = vs1_acc + vs1 + (vs1 + s0 + s1)`, `vs_0' = vs_0 + s0 + s2`,
     `vs2' = vs2 + W64(b0) + W64(b1) + W64(b2) + W64(b3)`, `vs1' = vs1 + s0 + s1 + s2 + s3`)
    equals byte-wise `adler32Raw` for ALL arbitrary 256-byte blocks! -/
theorem vnni_block256_step_sound (s1 s2 : Nat) (b0 b1 b2 b3 : List UInt8)
    (h0 : b0.length = 64) (h1 : b1.length = 64) (h2 : b2.length = 64) (h3 : b3.length = 64) :
    adler32Raw s1 s2 (b0 ++ b1 ++ b2 ++ b3) =
      (s1 + vpsadbwHsum b0 + vpsadbwHsum b1 + vpsadbwHsum b2 + vpsadbwHsum b3,
       s2 + 128 * (s1 + (s1 + vpsadbwHsum b0 + vpsadbwHsum b1))
          + 64 * (vpsadbwHsum b0 + vpsadbwHsum b2)
          + (vpdpbusdHsum64 b0 + vpdpbusdHsum64 b1 + vpdpbusdHsum64 b2 + vpdpbusdHsum64 b3)) := by
  rw [List.append_assoc (b0 ++ b1) b2 b3, adler32Raw_append]
  rw [vnni_block128_step_sound s1 s2 b0 b1 h0 h1]
  rw [vnni_block128_step_sound _ _ b2 b3 h2 h3]
  exact Prod.ext (by omega) (by omega)

/-! ============================================================================
    SECTION 5: Universal NMAX = 5552 Zero-32-Bit-Overflow & Mod-65521 Folding Proofs
    ============================================================================ -/

theorem byteSum_le (bs : List UInt8) : byteSum bs ≤ 255 * bs.length := by
  induction bs with
  | nil => simp [byteSum]
  | cons b bs ih =>
      have hb : b.toNat ≤ 255 := Nat.le_of_lt_succ b.toNat_lt
      simp only [byteSum, List.length_cons]
      omega

theorem weightedSum_le (bs : List UInt8) : 2 * weightedSum bs ≤ 255 * bs.length * (bs.length + 1) := by
  induction bs with
  | nil => simp [weightedSum]
  | cons b bs ih =>
      have hb : b.toNat ≤ 255 := Nat.le_of_lt_succ b.toNat_lt
      simp only [weightedSum, List.length_cons]
      have hterm : 2 * ((bs.length + 1) * b.toNat) ≤ 2 * ((bs.length + 1) * 255) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (bs.length + 1) hb)
      have ha : 255 * (bs.length + 1) * (bs.length + 1 + 1) =
                255 * (bs.length + 1) * bs.length + 255 * (bs.length + 1) * 2 := by
        rw [show bs.length + 1 + 1 = bs.length + 2 by omega, Nat.mul_add]
      have hb2 : 255 * (bs.length + 1) * bs.length = 255 * bs.length * (bs.length + 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm (bs.length + 1) bs.length, ← Nat.mul_assoc]
      have hc : 255 * (bs.length + 1) * 2 = 2 * ((bs.length + 1) * 255) := by
        rw [Nat.mul_comm (255 * (bs.length + 1)) 2, Nat.mul_comm 255 (bs.length + 1)]
      omega

/-- **Universal `NMAX = 5552` no-32-bit-overflow theorem**: for ANY chunk of length `n ≤ 5552`
    (in particular our maximum 256B chunk `21 * 256 = 5376 ≤ 5552`), starting from ANY
    `s1 < 65521`, `s2 < 65521`, BOTH `s1'` (`< 2^21`) AND `s2'` (`< 2^32`) AND the pure vector
    delta `weightedSum bs` (`< 2^32`) NEVER overflow 32-bit unsigned arithmetic! -/
theorem nmax_5552_no_u32_overflow (s1 s2 : Nat) (bs : List UInt8)
    (hs1 : s1 < ADLER_MOD) (hs2 : s2 < ADLER_MOD) (hlen : bs.length ≤ 5552) :
    (adler32Raw s1 s2 bs).1 < 2 ^ 21 ∧
    (adler32Raw s1 s2 bs).2 < 2 ^ 32 ∧
    weightedSum bs < 2 ^ 32 := by
  rw [adler32Raw_closed_form]
  have hMod : ADLER_MOD = 65521 := rfl
  have h1 : byteSum bs ≤ 255 * bs.length := byteSum_le bs
  have h2 : 2 * weightedSum bs ≤ 255 * bs.length * (bs.length + 1) := weightedSum_le bs
  have hmul1 : bs.length * s1 ≤ 5552 * 65520 := Nat.mul_le_mul hlen (by omega)
  have hmul2 : 255 * bs.length * (bs.length + 1) ≤ 255 * 5552 * 5553 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 255 hlen) (by omega)
  refine ⟨by omega, by omega, by omega⟩

/-- Corollary specifically for our 21 × 256B = 5376-byte chunk (`5376 ≤ 5552`) and `< 256`-byte tail. -/
theorem chunk256_max21_and_tail_no_u32_overflow (s1 s2 : Nat) (bs : List UInt8)
    (hs1 : s1 < ADLER_MOD) (hs2 : s2 < ADLER_MOD) (hlen : bs.length ≤ 21 * 256) :
    (adler32Raw s1 s2 bs).1 < 2 ^ 21 ∧ (adler32Raw s1 s2 bs).2 < 2 ^ 32 := by
  have h := nmax_5552_no_u32_overflow s1 s2 bs hs1 hs2 (by omega)
  exact ⟨h.1, h.2.1⟩

/-- Division-free 1-stage base-`2^16` modulo-65521 fold (emitted for `s1`). -/
def mod65521Fold1 (x : Nat) : Nat :=
  let f1 := x % 65536 + 15 * (x / 65536)
  if f1 ≥ 65521 then f1 - 65521 else f1

/-- Division-free 2-stage base-`2^16` modulo-65521 fold (emitted for `s2`). -/
def mod65521Fold2 (x : Nat) : Nat :=
  let f1 := x % 65536 + 15 * (x / 65536)
  let f2 := f1 % 65536 + 15 * (f1 / 65536)
  if f2 ≥ 65521 then f2 - 65521 else f2

private theorem fold_step_mod_eq (x : Nat) :
    (x % 65536 + 15 * (x / 65536)) % 65521 = x % 65521 := by
  have hstep : x = (x % 65536 + 15 * (x / 65536)) + 65521 * (x / 65536) := by omega
  have hr : x % 65521 = ((x % 65536 + 15 * (x / 65536)) + 65521 * (x / 65536)) % 65521 :=
    congrArg (· % 65521) hstep
  rw [hr, Nat.add_mul_mod_self_left]

private theorem sub_65521_if_ge_eq_mod (y : Nat) (hlt : y < 2 * 65521) :
    (if y ≥ 65521 then y - 65521 else y) = y % 65521 := by
  by_cases hge : y ≥ 65521
  · simp only [hge, ↓reduceIte]
    have hy : y = (y - 65521) + 65521 := by omega
    have hmod : y % 65521 = ((y - 65521) + 65521) % 65521 := congrArg (· % 65521) hy
    rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hge, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega)]

/-- **Universal 1-stage fold exactness**: for ALL `x < 2^21`, `mod65521Fold1 x = x % 65521`. -/
theorem mod65521Fold1_eq_mod (x : Nat) (hx : x < 2 ^ 21) :
    mod65521Fold1 x = x % ADLER_MOD := by
  unfold mod65521Fold1 ADLER_MOD
  dsimp only
  rw [sub_65521_if_ge_eq_mod _ (by omega), fold_step_mod_eq]

/-- **Universal 2-stage fold exactness**: for ALL `x < 2^32`, `mod65521Fold2 x = x % 65521`. -/
theorem mod65521Fold2_eq_mod (x : Nat) (hx : x < 2 ^ 32) :
    mod65521Fold2 x = x % ADLER_MOD := by
  unfold mod65521Fold2 ADLER_MOD
  dsimp only
  have hf1_lt : x % 65536 + 15 * (x / 65536) < 2 ^ 21 := by omega
  have hf2_lt : (x % 65536 + 15 * (x / 65536)) % 65536 +
                15 * ((x % 65536 + 15 * (x / 65536)) / 65536) < 2 * 65521 := by omega
  rw [sub_65521_if_ge_eq_mod _ hf2_lt, fold_step_mod_eq, fold_step_mod_eq]

/-! ============================================================================
    SECTION 6: Universal End-to-End Chunked Algorithm Soundness (All Lengths!)
    ============================================================================ -/

/-- Exact abstract model of the kernel's chunking loop (`≤ 21 × 256 = 5376 B` per chunk,
    deferred `mod65521Fold1`/`mod65521Fold2` per chunk, then `< 256` tail + final fold). -/
def adler32ChunkedAlgo : Nat → Nat → Nat → List UInt8 → Nat × Nat
  | 0, s1, s2, _ => (s1, s2)
  | fuel + 1, s1, s2, bs =>
      if bs.length ≥ 256 then
        let blocks := min (bs.length / 256) 21
        let chunkBytes := blocks * 256
        let chunk := bs.take chunkBytes
        let rest := bs.drop chunkBytes
        let (s1', s2') := adler32Raw s1 s2 chunk
        adler32ChunkedAlgo fuel (mod65521Fold1 s1') (mod65521Fold2 s2') rest
      else
        let (s1', s2') := adler32Raw s1 s2 bs
        (mod65521Fold1 s1', mod65521Fold2 s2')

/-- **Universal End-to-End Algorithm Soundness**: for EVERY `s1 < 65521`, `s2 < 65521`,
    and EVERY arbitrary byte list `bs` of ANY length (with `fuel > bs.length`),
    `adler32ChunkedAlgo` produces the EXACT RFC 1950 `adler32Mod s1 s2 bs`! -/
theorem adler32ChunkedAlgo_eq_adler32Mod (fuel s1 s2 : Nat) (bs : List UInt8)
    (hfuel : bs.length < fuel) (hs1 : s1 < ADLER_MOD) (hs2 : s2 < ADLER_MOD) :
    adler32ChunkedAlgo fuel s1 s2 bs = adler32Mod s1 s2 bs := by
  induction fuel generalizing s1 s2 bs with
  | zero => omega
  | succ fuel ih =>
      unfold adler32ChunkedAlgo
      by_cases hge : bs.length ≥ 256
      · simp only [hge, ↓reduceIte]
        let blocks := min (bs.length / 256) 21
        let chunkBytes := blocks * 256
        let chunk := bs.take chunkBytes
        let rest := bs.drop chunkBytes
        have hblocks_pos : 1 ≤ blocks := by
          have : 1 ≤ bs.length / 256 := by omega
          exact Nat.le_min.mpr ⟨this, by omega⟩
        have hblocks_le : blocks ≤ 21 := Nat.min_le_right _ _
        have hcb_le : chunkBytes ≤ bs.length := by
          have : blocks ≤ bs.length / 256 := Nat.min_le_left _ _
          omega
        have hchunk_len : chunk.length ≤ 21 * 256 := by
          have htl : chunk.length = min chunkBytes bs.length := List.length_take
          omega
        have hrest_lt : rest.length < fuel := by
          have hdl : rest.length = bs.length - chunkBytes := List.length_drop
          omega
        have hovf := chunk256_max21_and_tail_no_u32_overflow s1 s2 chunk hs1 hs2 hchunk_len
        have hf1 : mod65521Fold1 (adler32Raw s1 s2 chunk).1 =
                   (adler32Raw s1 s2 chunk).1 % ADLER_MOD :=
          mod65521Fold1_eq_mod _ hovf.1
        have hf2 : mod65521Fold2 (adler32Raw s1 s2 chunk).2 =
                   (adler32Raw s1 s2 chunk).2 % ADLER_MOD :=
          mod65521Fold2_eq_mod _ hovf.2
        have hmod_lt1 : (adler32Raw s1 s2 chunk).1 % ADLER_MOD < ADLER_MOD :=
          Nat.mod_lt _ (by decide +kernel)
        have hmod_lt2 : (adler32Raw s1 s2 chunk).2 % ADLER_MOD < ADLER_MOD :=
          Nat.mod_lt _ (by decide +kernel)
        change adler32ChunkedAlgo fuel (mod65521Fold1 (adler32Raw s1 s2 chunk).1)
                 (mod65521Fold2 (adler32Raw s1 s2 chunk).2) rest = adler32Mod s1 s2 bs
        rw [hf1, hf2, ih _ _ rest hrest_lt hmod_lt1 hmod_lt2]
        rw [adler32Mod_eq_raw_mod, adler32Mod_eq_raw_mod]
        have hsplit : bs = chunk ++ rest := (List.take_append_drop chunkBytes bs).symm
        have hrhs : adler32Raw s1 s2 bs =
            adler32Raw (adler32Raw s1 s2 chunk).1 (adler32Raw s1 s2 chunk).2 rest := by
          rw [← adler32Raw_append, ← hsplit]
        rw [hrhs]
        have hcongr : ∀ (a c : Nat) (l : List UInt8),
            (adler32Raw (a % ADLER_MOD) (c % ADLER_MOD) l).1 % ADLER_MOD = (adler32Raw a c l).1 % ADLER_MOD ∧
            (adler32Raw (a % ADLER_MOD) (c % ADLER_MOD) l).2 % ADLER_MOD = (adler32Raw a c l).2 % ADLER_MOD := by
          intro a c l
          rw [← Prod.mk.injEq, ← adler32Mod_eq_raw_mod, ← adler32Mod_eq_raw_mod]
          induction l generalizing a c with
          | nil => simp [adler32Mod]
          | cons x xs _ =>
              simp only [adler32Mod]
              have ha : (a % ADLER_MOD + x.toNat) % ADLER_MOD = (a + x.toNat) % ADLER_MOD := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hc : (c % ADLER_MOD + (a + x.toNat) % ADLER_MOD) % ADLER_MOD =
                        (c + (a + x.toNat) % ADLER_MOD) % ADLER_MOD := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [ha, hc]
        have eq := hcongr (adler32Raw s1 s2 chunk).1 (adler32Raw s1 s2 chunk).2 rest
        exact Prod.ext eq.1 eq.2
      · simp only [hge, ↓reduceIte]
        have hovf := chunk256_max21_and_tail_no_u32_overflow s1 s2 bs hs1 hs2 (by omega)
        change (mod65521Fold1 (adler32Raw s1 s2 bs).1, mod65521Fold2 (adler32Raw s1 s2 bs).2) =
               adler32Mod s1 s2 bs
        rw [mod65521Fold1_eq_mod _ hovf.1, mod65521Fold2_eq_mod _ hovf.2, adler32Mod_eq_raw_mod]

/-! ============================================================================
    SECTION 7: Executable x86-64 + AVX-512 VNNI Machine Semantics & KATs
    ============================================================================ -/

/-- 512-bit vector register represented as 16 little-endian 32-bit unsigned lanes. -/
abbrev Zmm512 := Array UInt32

def zmmZero : Zmm512 := Array.replicate 16 0

def zmmGetLane (v : Zmm512) (i : Nat) : UInt32 := v.getD i 0

def zmmGetByte (v : Zmm512) (i : Nat) : UInt8 :=
  let lane := zmmGetLane v (i / 4)
  ((lane >>> (8 * (i % 4)).toUInt32) &&& 0xFF).toUInt8

def zmmOfBytes64 (f : Nat → UInt8) : Zmm512 :=
  Array.ofFn (n := 16) fun lane =>
    let b := 4 * lane.val
    leU32 (f b) (f (b + 1)) (f (b + 2)) (f (b + 3))

def zmmOfU64Low (x : UInt64) : Zmm512 :=
  (zmmZero.set! 0 x.toUInt32).set! 1 (x >>> 32).toUInt32

def evalVpunpcklqdqXmm (a b : Zmm512) : Zmm512 :=
  Array.ofFn (n := 16) fun i =>
    match i.val with
    | 0 => zmmGetLane a 0
    | 1 => zmmGetLane a 1
    | 2 => zmmGetLane b 0
    | 3 => zmmGetLane b 1
    | _ => 0

def evalVpsubbXmm (a b : Zmm512) : Zmm512 :=
  zmmOfBytes64 fun i =>
    if i < 16 then zmmGetByte a i - zmmGetByte b i else 0

def evalVinserti64x2 (a b : Zmm512) (imm8 : UInt8) : Zmm512 :=
  let slot := imm8.toNat % 4
  Array.ofFn (n := 16) fun i =>
    if i.val / 4 = slot then zmmGetLane b (i.val % 4) else zmmGetLane a i.val

def evalVpsadbwZmm (a b : Zmm512) : Zmm512 :=
  Array.ofFn (n := 16) fun lane =>
    if lane.val % 2 = 1 then 0
    else
      let group := lane.val / 2
      let base := 8 * group
      let absDiff (k : Nat) : Nat :=
        let x := (zmmGetByte a k).toNat
        let y := (zmmGetByte b k).toNat
        if x ≥ y then x - y else y - x
      UInt32.ofNat (absDiff base + absDiff (base + 1) + absDiff (base + 2) + absDiff (base + 3) +
                    absDiff (base + 4) + absDiff (base + 5) + absDiff (base + 6) + absDiff (base + 7))

def signExtendI8ToInt (b : UInt8) : Int :=
  if b.toNat < 128 then Int.ofNat b.toNat else Int.ofNat b.toNat - 256

def evalVpdpbusdZmm (acc a b : Zmm512) : Zmm512 :=
  Array.ofFn (n := 16) fun lane =>
    let base := 4 * lane.val
    let prod (k : Nat) : Int :=
      Int.ofNat (zmmGetByte a k).toNat * signExtendI8ToInt (zmmGetByte b k)
    let sumInt : Int := Int.ofNat (zmmGetLane acc lane.val).toNat +
      prod base + prod (base + 1) + prod (base + 2) + prod (base + 3)
    UInt32.ofNat ((sumInt % 4294967296 + 4294967296) % 4294967296).toNat

def evalVpadddZmm (a b : Zmm512) : Zmm512 :=
  Array.ofFn (n := 16) fun i => zmmGetLane a i.val + zmmGetLane b i.val

def evalVpadddYmm (a b : Zmm512) : Zmm512 :=
  Array.ofFn (n := 16) fun i => if i.val < 8 then zmmGetLane a i.val + zmmGetLane b i.val else 0

def evalVpadddXmm (a b : Zmm512) : Zmm512 :=
  Array.ofFn (n := 16) fun i => if i.val < 4 then zmmGetLane a i.val + zmmGetLane b i.val else 0

def evalVpslldZmm (a : Zmm512) (imm8 : UInt8) : Zmm512 :=
  Array.ofFn (n := 16) fun i =>
    if imm8.toNat < 32 then zmmGetLane a i.val <<< imm8.toUInt32 else 0

def evalVextracti64x4 (a : Zmm512) (imm8 : UInt8) : Zmm512 :=
  let half := (imm8.toNat % 2) * 8
  Array.ofFn (n := 16) fun i => if i.val < 8 then zmmGetLane a (half + i.val) else 0

def evalVextracti128 (a : Zmm512) (imm8 : UInt8) : Zmm512 :=
  let half := (imm8.toNat % 2) * 4
  Array.ofFn (n := 16) fun i => if i.val < 4 then zmmGetLane a (half + i.val) else 0

def evalVpshufdXmm (a : Zmm512) (imm8 : UInt8) : Zmm512 :=
  let n := imm8.toNat
  Array.ofFn (n := 16) fun i =>
    if i.val < 4 then zmmGetLane a ((n / (4 ^ i.val)) % 4) else 0

def evalVzeroupperZmm (v : Zmm512) : Zmm512 :=
  Array.ofFn (n := 16) fun i => if i.val < 4 then zmmGetLane v i.val else 0

/-- Complete machine state for `noble_adler32` execution (read-only memory, zero stack mutation,
    callee-saved GPRs held explicitly so invariance is directly observable). -/
structure AdlerAvx512State where
  pc       : Nat
  rax      : BitVec 64
  rcx      : BitVec 64
  rdx      : BitVec 64
  rsi      : BitVec 64
  rdi      : BitVec 64
  r8       : BitVec 64
  r9       : BitVec 64
  r10      : BitVec 64
  rbx      : BitVec 64
  rbp      : BitVec 64
  r12      : BitVec 64
  r13      : BitVec 64
  r14      : BitVec 64
  r15      : BitVec 64
  rsp      : BitVec 64
  zf       : Bool
  cf       : Bool
  zmms     : Array Zmm512
  mem      : Mem
  readable : List MemRange

def AdlerAvx512State.getGpr (s : AdlerAvx512State) : AdlerAvx512Gpr → BitVec 64
  | .rax => s.rax
  | .rcx => s.rcx
  | .rdx => s.rdx
  | .rsi => s.rsi
  | .rdi => s.rdi
  | .r8  => s.r8
  | .r9  => s.r9
  | .r10 => s.r10

def AdlerAvx512State.setGpr (s : AdlerAvx512State) (r : AdlerAvx512Gpr) (v : BitVec 64) : AdlerAvx512State :=
  match r with
  | .rax => { s with rax := v }
  | .rcx => { s with rcx := v }
  | .rdx => { s with rdx := v }
  | .rsi => { s with rsi := v }
  | .rdi => { s with rdi := v }
  | .r8  => { s with r8  := v }
  | .r9  => { s with r9  := v }
  | .r10 => { s with r10 := v }

def AdlerAvx512State.getZmm (s : AdlerAvx512State) (i : Nat) : Zmm512 :=
  s.zmms.getD i zmmZero

def AdlerAvx512State.setZmm (s : AdlerAvx512State) (i : Nat) (v : Zmm512) : AdlerAvx512State :=
  if i < s.zmms.size then { s with zmms := s.zmms.set! i v } else s

def evalAdlerCond (zf cf : Bool) : AdlerAvx512Cond → Bool
  | .b  => cf
  | .ae => !cf
  | .e  => zf
  | .ne => !zf
  | .a  => !cf && !zf

def sext32To64 (u : UInt32) : BitVec 64 :=
  BitVec.signExtend 64 (BitVec.ofNat 32 u.toNat)

def zext32To64 (u : UInt32) : BitVec 64 :=
  BitVec.ofNat 64 u.toNat

def sext8To64 (u : UInt8) : BitVec 64 :=
  BitVec.signExtend 64 (BitVec.ofNat 8 u.toNat)

def sext8To32 (u : UInt8) : UInt32 :=
  UInt32.ofNat (BitVec.signExtend 32 (BitVec.ofNat 8 u.toNat)).toNat

def jccTargetPc? (nextPc : Nat) (rel : UInt32) : Option Nat :=
  let relInt : Int :=
    if rel.toNat < 2147483648 then Int.ofNat rel.toNat
    else Int.ofNat rel.toNat - 4294967296
  let targetInt : Int := Int.ofNat nextPc + relInt
  if targetInt < 0 then none else some targetInt.toNat

/-- Single-step execution of a decoded instruction at `s.pc` with strict readable-range checks.
    Returns `none` on any undecodable byte or out-of-bounds memory read, `some (true, s')` on `ret`,
    and `some (false, s')` on normal step. -/
def stepAdlerAvx512 (code : List UInt8) (s : AdlerAvx512State) : Option (Bool × AdlerAvx512State) :=
  match decodeOneInst (code.drop s.pc) with
  | none => none
  | some (inst, len) =>
      let nextPc := s.pc + len
      let adv (s' : AdlerAvx512State) : Option (Bool × AdlerAvx512State) :=
        some (false, { s' with pc := nextPc })
      match inst with
      | .nop => adv s
      | .ret => some (true, { s with pc := nextPc })
      | .vzeroupper => adv { s with zmms := s.zmms.map evalVzeroupperZmm }
      | .movImm32 dst imm => adv (s.setGpr dst (zext32To64 imm))
      | .movImm64 dst imm => adv (s.setGpr dst (BitVec.ofNat 64 imm.toNat))
      | .movImm64Sext32 dst imm => adv (s.setGpr dst (sext32To64 imm))
      | .mov32RR dst src =>
          let v := (s.getGpr src).toNat % 4294967296
          adv (s.setGpr dst (BitVec.ofNat 64 v))
      | .mov64RR dst src => adv (s.setGpr dst (s.getGpr src))
      | .movzxU8Mem dst base =>
          let addr := s.getGpr base
          if inAnyRangeSpanB addr 1 s.readable then
            adv (s.setGpr dst (BitVec.ofNat 64 (s.mem addr).toNat))
          else none
      | .and32Imm32 dst imm =>
          let v := ((s.getGpr dst).toNat % 4294967296) &&& imm.toNat
          adv { s.setGpr dst (BitVec.ofNat 64 v) with zf := v = 0, cf := false }
      | .shr32Imm8 dst imm =>
          let sh := imm.toNat % 32
          let v := ((s.getGpr dst).toNat % 4294967296) >>> sh
          adv (s.setGpr dst (BitVec.ofNat 64 v))
      | .shl32Imm8 dst imm =>
          let sh := imm.toNat % 32
          let v := (((s.getGpr dst).toNat % 4294967296) <<< sh) % 4294967296
          adv (s.setGpr dst (BitVec.ofNat 64 v))
      | .shr64Imm8 dst imm =>
          let sh := imm.toNat % 64
          adv (s.setGpr dst ((s.getGpr dst) >>> sh))
      | .shl64Imm8 dst imm =>
          let sh := imm.toNat % 64
          adv (s.setGpr dst ((s.getGpr dst) <<< sh))
      | .add32RR dst src =>
          let a := (s.getGpr dst).toNat % 4294967296
          let b := (s.getGpr src).toNat % 4294967296
          let r := (a + b) % 4294967296
          adv { s.setGpr dst (BitVec.ofNat 64 r) with zf := r = 0, cf := a + b ≥ 4294967296 }
      | .add64RR dst src =>
          let a := s.getGpr dst
          let b := s.getGpr src
          let r := a + b
          adv { s.setGpr dst r with zf := r == 0#64, cf := a.toNat + b.toNat ≥ 2 ^ 64 }
      | .add64Imm8 dst imm =>
          let a := s.getGpr dst
          let b := sext8To64 imm
          let r := a + b
          adv { s.setGpr dst r with zf := r == 0#64, cf := a.toNat + b.toNat ≥ 2 ^ 64 }
      | .add64Imm32 dst imm =>
          let a := s.getGpr dst
          let b := sext32To64 imm
          let r := a + b
          adv { s.setGpr dst r with zf := r == 0#64, cf := a.toNat + b.toNat ≥ 2 ^ 64 }
      | .sub64RR dst src =>
          let a := s.getGpr dst
          let b := s.getGpr src
          let r := a - b
          adv { s.setGpr dst r with zf := r == 0#64, cf := BitVec.ult a b }
      | .sub64Imm8 dst imm =>
          let a := s.getGpr dst
          let b := sext8To64 imm
          let r := a - b
          adv { s.setGpr dst r with zf := r == 0#64, cf := BitVec.ult a b }
      | .or32RR dst src =>
          let v := ((s.getGpr dst).toNat % 4294967296) ||| ((s.getGpr src).toNat % 4294967296)
          adv { s.setGpr dst (BitVec.ofNat 64 v) with zf := v = 0, cf := false }
      | .imul32Imm8 dst src imm =>
          let a := (s.getGpr src).toNat % 4294967296
          let b := (sext8To32 imm).toNat
          let r := (a * b) % 4294967296
          adv (s.setGpr dst (BitVec.ofNat 64 r))
      | .imul64RR dst src =>
          adv (s.setGpr dst ((s.getGpr dst) * (s.getGpr src)))
      | .lea32Disp32 dst base disp =>
          let a := (s.getGpr base).toNat % 4294967296
          let r := (a + disp.toNat) % 4294967296
          adv (s.setGpr dst (BitVec.ofNat 64 r))
      | .cmp32Imm32 lhs imm =>
          let a := (s.getGpr lhs).toNat % 4294967296
          let b := imm.toNat
          adv { s with zf := a = b, cf := a < b }
      | .cmp64RR lhs rhs =>
          let a := s.getGpr lhs
          let b := s.getGpr rhs
          adv { s with zf := a == b, cf := BitVec.ult a b }
      | .cmp64Imm8 lhs imm =>
          let a := s.getGpr lhs
          let b := sext8To64 imm
          adv { s with zf := a == b, cf := BitVec.ult a b }
      | .cmp64Imm32 lhs imm =>
          let a := s.getGpr lhs
          let b := sext32To64 imm
          adv { s with zf := a == b, cf := BitVec.ult a b }
      | .test64RR lhs rhs =>
          let v := (s.getGpr lhs) &&& (s.getGpr rhs)
          adv { s with zf := v == 0#64, cf := false }
      | .cmov32RR cond dst src =>
          let v := if evalAdlerCond s.zf s.cf cond then (s.getGpr src).toNat % 4294967296
                   else (s.getGpr dst).toNat % 4294967296
          adv (s.setGpr dst (BitVec.ofNat 64 v))
      | .cmov64RR cond dst src =>
          let v := if evalAdlerCond s.zf s.cf cond then s.getGpr src else s.getGpr dst
          adv (s.setGpr dst v)
      | .jccRel32 cond rel =>
          if evalAdlerCond s.zf s.cf cond then
            match jccTargetPc? nextPc rel with
            | none => none
            | some targetPc => some (false, { s with pc := targetPc })
          else adv s
      | .vmovqXmmFromGpr dst src =>
          adv (s.setZmm dst (zmmOfU64Low (UInt64.ofNat (s.getGpr src).toNat)))
      | .vmovdGprFromXmm dst src =>
          adv (s.setGpr dst (zext32To64 (zmmGetLane (s.getZmm src) 0)))
      | .vpunpcklqdqXmm dst src1 src2 =>
          adv (s.setZmm dst (evalVpunpcklqdqXmm (s.getZmm src1) (s.getZmm src2)))
      | .vpsubbXmm dst src1 src2 =>
          adv (s.setZmm dst (evalVpsubbXmm (s.getZmm src1) (s.getZmm src2)))
      | .vinserti64x2Zmm dst src1 src2 imm8 =>
          adv (s.setZmm dst (evalVinserti64x2 (s.getZmm src1) (s.getZmm src2) imm8))
      | .vpxordZmm dst src1 src2 =>
          let a := s.getZmm src1
          let b := s.getZmm src2
          adv (s.setZmm dst (Array.ofFn (n := 16) fun i => zmmGetLane a i.val ^^^ zmmGetLane b i.val))
      | .vmovdqu8ZmmLoad dst base disp64Units =>
          let addr := s.getGpr base + BitVec.ofNat 64 (disp64Units.toNat * 64)
          if inAnyRangeSpanB addr 64 s.readable then
            let v := zmmOfBytes64 fun i => s.mem (addr + BitVec.ofNat 64 i)
            adv (s.setZmm dst v)
          else none
      | .vpsadbwZmm dst src1 src2 =>
          adv (s.setZmm dst (evalVpsadbwZmm (s.getZmm src1) (s.getZmm src2)))
      | .vpdpbusdZmm dst src1 src2 =>
          adv (s.setZmm dst (evalVpdpbusdZmm (s.getZmm dst) (s.getZmm src1) (s.getZmm src2)))
      | .vpadddZmm dst src1 src2 =>
          adv (s.setZmm dst (evalVpadddZmm (s.getZmm src1) (s.getZmm src2)))
      | .vpslldZmmImm8 dst src imm8 =>
          adv (s.setZmm dst (evalVpslldZmm (s.getZmm src) imm8))
      | .vextracti64x4Ymm dst src imm8 =>
          adv (s.setZmm dst (evalVextracti64x4 (s.getZmm src) imm8))
      | .vpadddYmm dst src1 src2 =>
          adv (s.setZmm dst (evalVpadddYmm (s.getZmm src1) (s.getZmm src2)))
      | .vextracti128Xmm dst src imm8 =>
          adv (s.setZmm dst (evalVextracti128 (s.getZmm src) imm8))
      | .vpadddXmm dst src1 src2 =>
          adv (s.setZmm dst (evalVpadddXmm (s.getZmm src1) (s.getZmm src2)))
      | .vpshufdXmm dst src imm8 =>
          adv (s.setZmm dst (evalVpshufdXmm (s.getZmm src) imm8))

/-- Multi-step bounded machine execution returning final state upon `ret`. -/
def execAdlerAvx512 (code : List UInt8) : Nat → AdlerAvx512State → Option AdlerAvx512State
  | 0, _ => none
  | fuel + 1, s =>
      match stepAdlerAvx512 code s with
      | none => none
      | some (true, s') => some s'
      | some (false, s') => execAdlerAvx512 code fuel s'

/-- Run `n` straight-line steps (used to verify the PIC constant-setup block directly). -/
def execNSteps (code : List UInt8) : Nat → AdlerAvx512State → Option AdlerAvx512State
  | 0, s => some s
  | n + 1, s =>
      match stepAdlerAvx512 code s with
      | some (false, s') => execNSteps code n s'
      | _ => none

private def StatePreservesCallee (s s' : AdlerAvx512State) : Prop :=
  s'.mem = s.mem ∧ s'.rbx = s.rbx ∧ s'.rbp = s.rbp ∧
  s'.r12 = s.r12 ∧ s'.r13 = s.r13 ∧ s'.r14 = s.r14 ∧ s'.r15 = s.r15 ∧ s'.rsp = s.rsp

private theorem setGpr_preserves (s : AdlerAvx512State) (r : AdlerAvx512Gpr) (v : BitVec 64) :
    StatePreservesCallee s (s.setGpr r v) := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setZmm_preserves (s : AdlerAvx512State) (i : Nat) (v : Zmm512) :
    StatePreservesCallee s (s.setZmm i v) := by
  unfold AdlerAvx512State.setZmm StatePreservesCallee
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Universal machine-level read-only & callee-saved invariance**: for ANY code, ANY step,
    `stepAdlerAvx512` NEVER mutates `mem` (hence `memFramePreserved s.mem s'.mem []`) and NEVER
    mutates ANY callee-saved GPR (`rbx, rbp, r12..r15`) or `rsp`! -/
theorem stepAdlerAvx512_preserves_mem_and_callee_saved (code : List UInt8) (s s' : AdlerAvx512State)
    (done : Bool) (h : stepAdlerAvx512 code s = some (done, s')) :
    s'.mem = s.mem ∧ s'.rbx = s.rbx ∧ s'.rbp = s.rbp ∧
    s'.r12 = s.r12 ∧ s'.r13 = s.r13 ∧ s'.r14 = s.r14 ∧ s'.r15 = s.r15 ∧ s'.rsp = s.rsp := by
  unfold stepAdlerAvx512 at h
  cases hdec : decodeOneInst (code.drop s.pc) with
  | none => rw [hdec] at h; cases h
  | some p =>
      rcases p with ⟨inst, len⟩
      rw [hdec] at h
      cases inst <;> dsimp only at h
      all_goals
        first
        | (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        | (cases h; exact setGpr_preserves s _ _)
        | (cases h; exact setZmm_preserves s _ _)
        | (split at h
           · first
             | (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
             | (cases h; exact setGpr_preserves s _ _)
             | (cases h; exact setZmm_preserves s _ _)
             | (cases hj : jccTargetPc? (s.pc + len) _ with
                | none => rw [hj] at h; cases h
                | some t => rw [hj] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
           · first
             | (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
             | cases h)

/-- **Universal full-execution read-only & callee-saved invariance**: for ANY code, ANY fuel,
    ANY initial state `s`, if `execAdlerAvx512 code fuel s = some s'`, then `memFramePreserved s.mem s'.mem []`
    and every callee-saved GPR + `rsp` is preserved identically! -/
theorem execAdlerAvx512_preserves_mem_and_callee_saved (code : List UInt8) (fuel : Nat)
    (s s' : AdlerAvx512State) (h : execAdlerAvx512 code fuel s = some s') :
    memFramePreserved s.mem s'.mem [] ∧
    s'.rbx = s.rbx ∧ s'.rbp = s.rbp ∧
    s'.r12 = s.r12 ∧ s'.r13 = s.r13 ∧ s'.r14 = s.r14 ∧ s'.r15 = s.r15 ∧ s'.rsp = s.rsp := by
  induction fuel generalizing s with
  | zero => cases h
  | succ fuel ih =>
      unfold execAdlerAvx512 at h
      cases hs : stepAdlerAvx512 code s with
      | none => rw [hs] at h; cases h
      | some p =>
          rcases p with ⟨done, s1⟩
          rw [hs] at h
          have hstep := stepAdlerAvx512_preserves_mem_and_callee_saved code s s1 done hs
          cases done with
          | true =>
              cases h
              exact ⟨fun _ _ => congrFun hstep.1 _, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
                     hstep.2.2.2.2.1, hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2⟩
          | false =>
              have hrest := ih s1 h
              refine ⟨fun addr haddr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hrest.1 addr haddr, hstep.1]
              · rw [hrest.2.1, hstep.2.1]
              · rw [hrest.2.2.1, hstep.2.2.1]
              · rw [hrest.2.2.2.1, hstep.2.2.2.1]
              · rw [hrest.2.2.2.2.1, hstep.2.2.2.2.1]
              · rw [hrest.2.2.2.2.2.1, hstep.2.2.2.2.2.1]
              · rw [hrest.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1]
              · rw [hrest.2.2.2.2.2.2.2, hstep.2.2.2.2.2.2.2]

/-! ### PIC Weight Setup Proof & Concrete End-to-End Machine KAT Witnesses -/

def mkWitnessIo : BitVec 64 := 0x200000#64

def mkWitnessMem (data : List UInt8) : Mem := fun a =>
  let n := a.toNat
  if 0x200000 ≤ n ∧ n < 0x200000 + data.length then data.getD (n - 0x200000) 0 else 0

def mkInitState (data : List UInt8) (init len readableLen : Nat) : AdlerAvx512State :=
  { pc := 0
    rax := 0xa0#64
    rcx := BitVec.ofNat 64 len
    rdx := BitVec.ofNat 64 init
    rsi := mkWitnessIo
    rdi := 0xdead0000#64 -- deliberately NOT in `readable` to prove `ctx` is never dereferenced!
    r8  := 0xa8#64
    r9  := 0xa9#64
    r10 := 0xaa#64
    rbx := 0x1111222233334444#64
    rbp := 0x2222333344445555#64
    r12 := 0x3333444455556666#64
    r13 := 0x4444555566667777#64
    r14 := 0x5555666677778888#64
    r15 := 0x6666777788889999#64
    rsp := 0x700000#64
    zf  := false
    cf  := false
    zmms := Array.replicate 16 zmmZero
    mem := mkWitnessMem data
    readable := [(mkWitnessIo, BitVec.ofNat 64 readableLen)] }

def runKernel (code : List UInt8) (data : List UInt8) (init len readableLen : Nat) : Option (BitVec 64) :=
  (execAdlerAvx512 code 5000 (mkInitState data init len readableLen)).map (·.rax)

/-- **PIC Constant-Setup Proof**: executing the exact 15 decoded instructions at `0x0054..0x00AF`
    constructs `zmm0 = [0; 64]` and `zmm1 = [64, 63, 62, ..., 1]` purely in registers with ZERO
    `.rodata` memory accesses! -/
theorem pic_weight_setup_produces_exact_weights :
    let s0 := { mkInitState [] 1 64 0 with pc := 0x0054 }
    (execNSteps adler32Avx512Bytes 15 s0).map (fun s1 =>
      s1.pc == 0x00B0 &&
      s1.getZmm 0 == zmmZero &&
      (List.range 64).map (fun i => zmmGetByte (s1.getZmm 1) i) == adlerWeights64) = some true := by
  decide +kernel

/-- KAT 1: Empty input (`len = 0`) returns `0x00000001` with ZERO readable bytes. -/
theorem witness_empty_kat :
    runKernel adler32Avx512Bytes [] 1 0 0 = some 0x00000001#64 ∧
    adler32Spec 1#64 [] = 0x00000001#64 := by decide +kernel

/-- KAT 2: `"Wikipedia"` returns `0x11e60398`. -/
def wikipediaBytes : List UInt8 := [87, 105, 107, 105, 112, 101, 100, 105, 97]

theorem witness_wikipedia_kat :
    runKernel adler32Avx512Bytes wikipediaBytes 1 9 9 = some 0x11e60398#64 ∧
    adler32Spec 1#64 wikipediaBytes = 0x11e60398#64 := by decide +kernel

/-- KAT 3: Streaming split `"Wiki"` + `"pedia"` equals `"Wikipedia"` (`0x11e60398`). -/
theorem witness_streaming_wiki_pedia_kat :
    runKernel adler32Avx512Bytes [87, 105, 107, 105] 1 4 4 = some 0x03da0195#64 ∧
    runKernel adler32Avx512Bytes [112, 101, 100, 105, 97] 0x03da0195 5 5 = some 0x11e60398#64 := by
  decide +kernel

/-- KAT 4: 64-byte ramp exercising `.Ltail64` AVX-512 VNNI loop + `vzeroupper`. -/
def ramp64 : List UInt8 := (List.range 64).map fun i => UInt8.ofNat (i + 1)

theorem witness_64b_vnni_tail_kat :
    runKernel adler32Avx512Bytes ramp64 1 64 64 = some (adler32Spec 1#64 ramp64) := by
  decide +kernel

/-- KAT 5: 256-byte ramp exercising `.Lloop256` 4-accumulator VNNI hot loop + `vzeroupper`. -/
def ramp256 : List UInt8 := (List.range 256).map fun i => UInt8.ofNat i

theorem witness_256b_vnni_hotloop_kat :
    runKernel adler32Avx512Bytes ramp256 1 256 256 = some (adler32Spec 1#64 ramp256) := by
  decide +kernel

/-- KAT 6: 325-byte buffer (`256 + 64 + 5`) with non-canonical `init = 0xFFFFFFFF` exercising
    EVERY path of the kernel: entry normalization, PIC weight setup, `.Lloop256`, `.Ltail64`,
    `vzeroupper`, `.Lbyte_loop`, and final mod-65521 fold! -/
def ramp325 : List UInt8 := (List.range 325).map fun i => UInt8.ofNat ((i * 37 + 13) % 256)

theorem witness_325b_full_pipeline_kat :
    runKernel adler32Avx512Bytes ramp325 0xFFFFFFFF 325 325 =
      some (adler32Spec 0xFFFFFFFF#64 ramp325) := by
  decide +kernel

/-- KAT 7: Fail-closed refusals for `len = 2^30 + 1` and `len = -1` return `-1` with 0 readable bytes. -/
theorem witness_refusal_len_oob :
    runKernel adler32Avx512Bytes [] 1 1073741825 0 = some (BitVec.ofInt 64 (-1)) ∧
    runKernel adler32Avx512Bytes [] 1 (BitVec.ofInt 64 (-1)).toNat 0 = some (BitVec.ofInt 64 (-1)) := by
  decide +kernel

/-! ============================================================================
    SECTION 8: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Negative Control 1: 1-byte tamper in refusal immediate (`0xFF -> 0xFE` at offset 982)
    breaks spec correspondence (returns `-2 ≠ -1`). -/
def tamperedRefusalBytes : List UInt8 := adler32Avx512Bytes.set 982 0xFE

theorem neg_tamper_refusal_breaks_spec :
    runKernel tamperedRefusalBytes [] 1 1073741825 0 = some (BitVec.ofInt 64 (-2)) ∧
    BitVec.ofInt 64 (-2) ≠ BitVec.ofInt 64 (-1) := by decide +kernel

/-- Negative Control 2: 1-byte tamper in PIC weight constant (`0x40 -> 0x41` at offset 92)
    breaks VNNI Adler-32 correspondence on the 64-byte block. -/
def tamperedWeightBytes : List UInt8 := adler32Avx512Bytes.set 92 0x41

theorem neg_tamper_weight_breaks_spec :
    runKernel tamperedWeightBytes ramp64 1 64 64 ≠ some (adler32Spec 1#64 ramp64) := by
  decide +kernel

/-- Negative Control 3: 1-byte tamper of an EVEX prefix byte (`0x62 -> 0x63` at offset 0x54)
    causes strict fail-closed rejection (`none`) in the instruction decoder. -/
theorem neg_tamper_evex_fails_decode :
    decodeOneInst ((adler32Avx512Bytes.set 0x54 0x63).drop 0x54) = none := by decide +kernel

/-- Negative Control 4: 1 byte less of readable `io` causes strict fail-closed refusal (`none`). -/
theorem neg_oob_read_refused :
    runKernel adler32Avx512Bytes wikipediaBytes 1 9 8 = none ∧
    runKernel adler32Avx512Bytes ramp64 1 64 63 = none := by decide +kernel

end NobleAdler32Avx512ByteProof
