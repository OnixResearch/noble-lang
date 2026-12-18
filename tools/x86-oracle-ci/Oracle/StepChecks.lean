-- Copyright 2026 OnixResearch / Noble contributors
-- SPDX-License-Identifier: Apache-2.0
import Oracle.Engine

/-!
# Single-Instruction Semantic Step Differential Checks (`Oracle.StepChecks`)

Exercises the shimmed Apache-2.0 `x86-model` instruction semantics (`X86.Insn.*.run`)
directly on real Noble-emitted machine bytes across scalar, `bswap`, `rol`, `imul-imm32`,
BMI1 (`andn`, `blsr`, `tzcnt`), AVX2 (`vpaddd`, `vpshufb` 256-bit 4×u64 `bswap64`), and
AVX-512VL EVEX (`vprord xmm3, xmm3, 16` from `noble_blake3_compress`), checking exact
architectural register outputs against Noble's pure Lean 4.35 specifications.
-/

namespace Oracle.StepChecks

open X86
open Oracle.Engine

structure StepCheckResult where
  id : String
  bytesHex : String
  passed : Bool
  detail : String

private def pack4x32 (w0 w1 w2 w3 : Bits 32) : Bits 512 :=
  BitVec.zeroExtend 512 w0 |||
  (BitVec.zeroExtend 512 w1 <<< 32) |||
  (BitVec.zeroExtend 512 w2 <<< 64) |||
  (BitVec.zeroExtend 512 w3 <<< 96)

private def pack4x64 (q0 q1 q2 q3 : Bits 64) : Bits 512 :=
  BitVec.zeroExtend 512 q0 |||
  (BitVec.zeroExtend 512 q1 <<< 64) |||
  (BitVec.zeroExtend 512 q2 <<< 128) |||
  (BitVec.zeroExtend 512 q3 <<< 192)

/-- Exact 256-bit `vpshufb` mask from `NobleNativeRefineExt3.bswap64Mask256` performing
    4×u64 `bswap64` in one AVX2 instruction. -/
private def bswap64Mask256Vec : Bits 512 :=
  pack4x64
    0x0001020304050607#64
    0x08090a0b0c0d0e0f#64
    0x0001020304050607#64
    0x08090a0b0c0d0e0f#64

private def checkGprStep
    (id : String)
    (features : List Feature)
    (rawBytes : List UInt8)
    (r0 : Regs)
    (reg : Gpr)
    (expected : Bits 64) : StepCheckResult :=
  let bs := u8ListToBytes rawBytes
  match decodeAndStepReg .manualOnly features bs r0 with
  | .error e =>
    { id, bytesHex := bytesToHex bs, passed := false, detail := s!"step failed: {e}" }
  | .ok (_, r1) =>
    let got := r1.gpr.get reg
    let ok := got == expected
    { id, bytesHex := bytesToHex bs, passed := ok,
      detail := if ok then s!"exact match (0x{Nat.toDigits 16 got.toNat |> String.ofList})"
                else s!"MISMATCH: got 0x{Nat.toDigits 16 got.toNat |> String.ofList}, expected 0x{Nat.toDigits 16 expected.toNat |> String.ofList}" }

private def checkVecStep
    (id : String)
    (features : List Feature)
    (rawBytes : List UInt8)
    (r0 : Regs)
    (vreg : VReg)
    (expected : Bits 512) : StepCheckResult :=
  let bs := u8ListToBytes rawBytes
  match decodeAndStepReg .manualOnly features bs r0 with
  | .error e =>
    { id, bytesHex := bytesToHex bs, passed := false, detail := s!"step failed: {e}" }
  | .ok (_, r1) =>
    let got := r1.vec.get vreg
    let ok := got == expected
    { id, bytesHex := bytesToHex bs, passed := ok,
      detail := if ok then "exact 512-bit vector register match (incl. zeroed upper lanes)"
                else "MISMATCH on vector register output" }

def runAllStepChecks : List StepCheckResult := [
  -- 1. bswap64 rax (48 0f c8)
  checkGprStep
    "STEP-01-bswap64-rax"
    featuresScalar64
    [0x48, 0x0F, 0xC8]
    (long64Regs [(.rax, 0x0102030405060708#64)])
    .rax
    0x0807060504030201#64,

  -- 2. bswap32 ecx (0f c9) — verifies upper 32 bits are zero-extended
  checkGprStep
    "STEP-02-bswap32-ecx-zext"
    featuresScalar64
    [0x0F, 0xC9]
    (long64Regs [(.rcx, 0xAABBCCDD11223344#64)])
    .rcx
    0x0000000044332211#64,

  -- 3. rol64 rax, 7 (48 c1 c0 07)
  checkGprStep
    "STEP-03-rol64-imm8"
    featuresScalar64
    [0x48, 0xC1, 0xC0, 0x07]
    (long64Regs [(.rax, 0x0123456789ABCDEF#64)])
    .rax
    (BitVec.rotateLeft 0x0123456789ABCDEF#64 7),

  -- 4. imul rax, rcx, imm32 (48 69 c1 ef be ad de) — sign-extended 0xDEADBEEF
  checkGprStep
    "STEP-04-imul-r64-r64-imm32"
    featuresScalar64
    [0x48, 0x69, 0xC1, 0xEF, 0xBE, 0xAD, 0xDE]
    (long64Regs [(.rcx, 0x0000000000000013#64)])
    .rax
    (0x0000000000000013#64 * BitVec.signExtend 64 0xDEADBEEF#32),

  -- 5. BMI1 andn rax, rcx, rdx (c4 e2 f0 f2 c2): (~rcx) & rdx
  checkGprStep
    "STEP-05-bmi1-andn64"
    featuresAvx2Bmi1
    [0xC4, 0xE2, 0xF0, 0xF2, 0xC2]
    (long64Regs [(.rcx, 0xF0F0F0F00F0F0F0F#64), (.rdx, 0xFFFFFFFF12345678#64)])
    .rax
    ((~~~0xF0F0F0F00F0F0F0F#64) &&& 0xFFFFFFFF12345678#64),

  -- 6. BMI1 blsr rax, rcx (c4 e2 f8 f3 c9): rcx & (rcx - 1)
  checkGprStep
    "STEP-06-bmi1-blsr64"
    featuresAvx2Bmi1
    [0xC4, 0xE2, 0xF8, 0xF3, 0xC9]
    (long64Regs [(.rcx, 0x0000000000000A80#64)])
    .rax
    (0x0000000000000A80#64 &&& (0x0000000000000A80#64 - 1#64)),

  -- 7. BMI1 tzcnt rax, rcx (f3 48 0f bc c1): trailing zeros of 0x800 = 11
  checkGprStep
    "STEP-07-bmi1-tzcnt64"
    featuresAvx2Bmi1
    [0xF3, 0x48, 0x0F, 0xBC, 0xC1]
    (long64Regs [(.rcx, 0x0000000000000800#64)])
    .rax
    11#64,

  -- 8. AVX-512VL EVEX vprord xmm3, xmm3, 16 (62 f1 65 08 72 c3 10 — verbatim from noble_blake3_compress!)
  checkVecStep
    "STEP-08-avx512vl-vprord-16"
    featuresAvx512VL
    [0x62, 0xF1, 0x65, 0x08, 0x72, 0xC3, 0x10]
    (long64Regs [] [(3#5, pack4x32 0x12345678#32 0x9ABCDEF0#32 0x6A09E667#32 0xBB67AE85#32)])
    3#5
    (pack4x32
      (BitVec.rotateRight 0x12345678#32 16)
      (BitVec.rotateRight 0x9ABCDEF0#32 16)
      (BitVec.rotateRight 0x6A09E667#32 16)
      (BitVec.rotateRight 0xBB67AE85#32 16)),

  -- 9. AVX2 vpaddd xmm0, xmm0, xmm4 (c5 f9 fe c4 — verbatim from noble_blake3_compress!)
  checkVecStep
    "STEP-09-avx2-vpaddd-xmm"
    featuresAvx2Bmi1
    [0xC5, 0xF9, 0xFE, 0xC4]
    (long64Regs []
      [(0#5, pack4x32 0x6A09E667#32 0xBB67AE85#32 0x3C6EF372#32 0xA54FF53A#32),
       (4#5, pack4x32 0x00000001#32 0xFFFFFFFF#32 0x11111111#32 0x80000000#32)])
    0#5
    (pack4x32
      (0x6A09E667#32 + 0x00000001#32)
      (0xBB67AE85#32 + 0xFFFFFFFF#32)
      (0x3C6EF372#32 + 0x11111111#32)
      (0xA54FF53A#32 + 0x80000000#32)),

  -- 10. AVX2 vpshufb ymm0, ymm0, ymm1 (c4 e2 7d 00 c1 — verbatim 4x u64 bswap64 from NobleNativeRefineExt3!)
  checkVecStep
    "STEP-10-avx2-vpshufb-4xbswap64"
    featuresAvx2Bmi1
    [0xC4, 0xE2, 0x7D, 0x00, 0xC1]
    (long64Regs []
      [(0#5, pack4x64 0x0102030405060708#64 0x1122334455667788#64 0xDEADBEEFCAFEBABE#64 0x0011223344556677#64),
       (1#5, bswap64Mask256Vec)])
    0#5
    (pack4x64
      0x0807060504030201#64
      0x8877665544332211#64
      0xBEBAFECAEFBEADDE#64
      0x7766554433221100#64)
]

end Oracle.StepChecks
