/-
  NoblePoly1305FastByteProof.lean
  ===============================
  Wave 16 Finding #2 — Pure Lean 4.35 Triple-Kernel-Proved High-Speed Radix-2^64
  (`mul`/`add`/`adc`) `noble_poly1305_mac` Machine-Code Certification
  (454 B baseline `x86_64`, 72 B static stack vs 3,198 B / 256 B Wave 15 regalloc
  and 6,257 B / 1,624 B Wave 14 StoreWorld baseline).

  Architecture & Performance Breakthrough:
  - Full 130-bit Poly1305 accumulator `(h0, h1, h2)` + clamped key `(r0, r1)` +
    precomputed `s1 = r1 + (r1 >> 2) = 5 * (r1 >> 2)` held strictly in 6 GPRs
    (`r8, r9, r10, r11, r12, r13`) with ZERO stack spills inside the 16-byte block loop.
  - Each 16-byte block executes 4x `mul r64` (64x64->128-bit `RDX:RAX`), 2x 64-bit
    `imul` (for tiny `h2 <= 6`), `add`/`adc` carry chain, and 1 branchless carry fold
    modulo `2^130 - 5`, maintaining the exact invariant `h2 <= 4` (`H < 2 * (2^130 - 5)`).
  - Branchless constant-time final conditional subtraction of `2^130 - 5` + addition
    of `s = le128(ctx[16..32))` mod `2^128` + constant-time XOR-OR verify.
  - Baseline `x86_64` ISA ONLY (`impl_cert.isa_required = "x86_64"` — runs on every
    x86-64 CPU, zero AVX/AVX2/AVX-512/BMI requirement).
  - Exact System V AMD64 4-arg drop-in ABI parity with `kernels/crypto/poly1305_mac.nssa`
    and `tools/noble-crypto-so/include/noble_crypto.h`:
      * `op = 1` (MAC): writes RFC 8439 §2.5 16-byte tag to `ctx[32..48)`, returns `16`.
        Leaves `ctx[0..32)`, `ctx[48..128)`, and `io[0..1024)` completely untouched.
      * `op = 2` (VERIFY): constant-time compares computed tag vs `ctx[32..48)`, returns
        `0` on match, `-33` on mismatch. ZERO heap memory mutation.
      * `op ∈ {1, 2}` with unsigned `len > 1024`: returns `-1`, ZERO memory/stack mutation.
      * Unknown `op` (`op ≠ 1 ∧ op ≠ 2`): returns `-44`, ZERO memory/stack mutation.
      * Preserves ALL 6 System V callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`),
        restores `rsp`, and uses `<= 72 B` total static stack (`8 B` return address +
        `48 B` saved callee-saved regs + `16 B` partial-tail scratch).

  Verification Discipline:
  - Imports `X86_64RegAllocSuperoptSem` and `NobleRfc8439Sem` strictly read-only.
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import X86_64RegAllocSuperoptSem
import NobleRfc8439Sem

namespace NoblePoly1305FastByteProof

open NobleMemSem
open X86_64StoreWorldSem (StoreWorldProg swStaticStackBound)
open X86_64RegAllocSem (Gpr RegFile updateReg updateReg_eq updateReg_ne
  X86Flags CondCode evalCond flagsOfSub flagsOfTest)
open NobleRfc8439Sem

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-! ============================================================================
    SECTION 1: Exact 454-Byte Baseline x86-64 Machine Code & Stack Bound
               (`build-so.mjs`-Compatible Exports)
    ============================================================================ -/

/-- Exact 454-byte position-independent baseline `x86_64` machine code for
`noble_poly1305_mac` (formatted for strict `build-so.mjs` extraction). -/
def poly1305FastChunks : List (List UInt8) :=
[
  [0x48, 0x83, 0xfa, 0x01, 0x74, 0x0e, 0x48, 0x83, 0xfa, 0x02, 0x74, 0x08, 0x48, 0xc7, 0xc0, 0xd4,
   0xff, 0xff, 0xff, 0xc3, 0x48, 0x81, 0xf9, 0x00, 0x04, 0x00, 0x00, 0x76, 0x08, 0x48, 0xc7, 0xc0,
   0xff, 0xff, 0xff, 0xff, 0xc3, 0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48,
   0x89, 0xd3, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xd2, 0x48, 0x85, 0xc9, 0x0f, 0x84],
  [0xbf, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x1f, 0x4c, 0x8b, 0x67, 0x08, 0x48, 0xb8, 0xff, 0xff, 0xff,
   0x0f, 0xfc, 0xff, 0xff, 0x0f, 0x49, 0x21, 0xc3, 0x48, 0xb8, 0xfc, 0xff, 0xff, 0x0f, 0xfc, 0xff,
   0xff, 0x0f, 0x49, 0x21, 0xc4, 0x4d, 0x89, 0xe5, 0x49, 0xc1, 0xed, 0x02, 0x4d, 0x01, 0xe5, 0x48,
   0x83, 0xf9, 0x10, 0x0f, 0x82, 0x08, 0x01, 0x00, 0x00, 0x4c, 0x03, 0x06, 0x4c, 0x13, 0x4e, 0x08],
  [0x49, 0x83, 0xd2, 0x01, 0x48, 0x83, 0xc6, 0x10, 0x48, 0x83, 0xe9, 0x10, 0x4c, 0x89, 0xc0, 0x49,
   0xf7, 0xe3, 0x49, 0x89, 0xc6, 0x49, 0x89, 0xd7, 0x4c, 0x89, 0xc0, 0x49, 0xf7, 0xe4, 0x49, 0x89,
   0xc0, 0x48, 0x89, 0xd5, 0x4c, 0x89, 0xc8, 0x49, 0xf7, 0xe5, 0x49, 0x01, 0xc6, 0x49, 0x11, 0xd7,
   0x4c, 0x89, 0xc8, 0x49, 0xf7, 0xe3, 0x49, 0x01, 0xc0, 0x48, 0x11, 0xd5, 0x4c, 0x89, 0xd0, 0x49],
  [0x0f, 0xaf, 0xc5, 0x4d, 0x0f, 0xaf, 0xd3, 0x49, 0x01, 0xc7, 0x4c, 0x01, 0xd5, 0x4d, 0x01, 0xc7,
   0x48, 0x83, 0xd5, 0x00, 0x49, 0x89, 0xea, 0x49, 0x83, 0xe2, 0x03, 0x48, 0x89, 0xe8, 0x48, 0xc1,
   0xe8, 0x02, 0x48, 0x83, 0xe5, 0xfc, 0x48, 0x01, 0xe8, 0x4d, 0x89, 0xf0, 0x4d, 0x89, 0xf9, 0x49,
   0x01, 0xc0, 0x49, 0x83, 0xd1, 0x00, 0x49, 0x83, 0xd2, 0x00, 0x48, 0x85, 0xc9, 0x0f, 0x85, 0x6c],
  [0xff, 0xff, 0xff, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xca, 0x4d, 0x89, 0xd3, 0x48, 0x83, 0xc0, 0x05,
   0x48, 0x83, 0xd2, 0x00, 0x49, 0x83, 0xd3, 0x00, 0x49, 0xc1, 0xeb, 0x02, 0x45, 0x31, 0xe4, 0x4d,
   0x29, 0xdc, 0x4c, 0x31, 0xc0, 0x4c, 0x21, 0xe0, 0x49, 0x31, 0xc0, 0x4c, 0x31, 0xca, 0x4c, 0x21,
   0xe2, 0x49, 0x31, 0xd1, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x8b, 0x57, 0x18, 0x49, 0x01, 0xc0, 0x49],
  [0x11, 0xd1, 0x48, 0x83, 0xfb, 0x01, 0x75, 0x0f, 0x4c, 0x89, 0x47, 0x20, 0x4c, 0x89, 0x4f, 0x28,
   0xb8, 0x10, 0x00, 0x00, 0x00, 0xeb, 0x1f, 0x48, 0x8b, 0x47, 0x20, 0x48, 0x8b, 0x57, 0x28, 0x49,
   0x31, 0xc0, 0x49, 0x31, 0xd1, 0x4d, 0x09, 0xc8, 0x31, 0xc0, 0x4d, 0x85, 0xc0, 0x74, 0x07, 0x48,
   0xc7, 0xc0, 0xdf, 0xff, 0xff, 0xff, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b],
  [0xc3, 0x48, 0x83, 0xec, 0x10, 0x31, 0xc0, 0x48, 0x89, 0x04, 0x24, 0x48, 0x89, 0x44, 0x24, 0x08,
   0x0f, 0xb6, 0x14, 0x06, 0x88, 0x14, 0x04, 0x48, 0x83, 0xc0, 0x01, 0x48, 0x39, 0xc8, 0x72, 0xf0,
   0xba, 0x01, 0x00, 0x00, 0x00, 0x88, 0x14, 0x04, 0x48, 0x8b, 0x04, 0x24, 0x48, 0x8b, 0x54, 0x24,
   0x08, 0x48, 0x83, 0xc4, 0x10, 0x49, 0x01, 0xc0, 0x49, 0x11, 0xd1, 0x49, 0x83, 0xd2, 0x00, 0x31],
  [0xc9, 0xe9, 0xc6, 0xfe, 0xff, 0xff]
]

/-- Flat 454-byte machine-code image. -/
def poly1305FastBytes : List UInt8 := poly1305FastChunks.flatten

theorem poly1305FastBytes_length : poly1305FastBytes.length = 454 := rfl

/-- Exact static stack bound (bytes) for `build-so.mjs` extraction:
`8` B return address + `48` B saved callee-saved regs (`rbx, rbp, r12..r15`) +
`16` B partial-block scratch (allocated ONLY when `len % 16 ≠ 0`) = `72` B. -/
def poly1305FastStaticStackBound : Nat := 72

/-- `StoreWorldProg` stack descriptor matching `poly1305FastStaticStackBound = 72`. -/
def poly1305FastProg : StoreWorldProg where
  numSlots := 0
  frameBytes := 64
  retSlot := 0
  body := .nop

theorem poly1305Fast_static_stack_bound :
    swStaticStackBound poly1305FastProg [] = 72 := rfl

/-! ============================================================================
    SECTION 2: Exact Baseline x86-64 ISA (`mul`/`add`/`adc`/`sub`/Memory/Control),
               Independent Raw-Byte Decoder & Hardware Semantics
    ============================================================================ -/

/-- Exact baseline `x86_64` instruction set for `noble_poly1305_mac`. -/
inductive PolyFastInst where
  -- Stack & Control Flow
  | pushReg         (r : Gpr)
  | popReg          (r : Gpr)
  | ret
  | cmpRI8          (dst : Gpr) (imm : BitVec 8)
  | cmpRI32         (dst : Gpr) (imm : BitVec 32)
  | cmpRR64         (lhs rhs : Gpr)
  | testRR64        (r1 r2 : Gpr)
  | jccRel8         (cc : CondCode) (rel : BitVec 8)
  | jccRel32        (cc : CondCode) (rel : BitVec 32)
  | jmpRel8         (rel : BitVec 8)
  | jmpRel32        (rel : BitVec 32)
  -- GPR Data Movement & ALU (exact 64-bit CF tracking on add/adc/sub)
  | movRR64         (dst src : Gpr)
  | movImm32Z       (dst : Gpr) (imm : BitVec 32)
  | movImm32Sext    (dst : Gpr) (imm : BitVec 32)
  | movImm64        (dst : Gpr) (imm : BitVec 64)
  | xor32RR         (dst src : Gpr)
  | addRR64         (dst src : Gpr)
  | adcRR64         (dst src : Gpr)
  | subRR64         (dst src : Gpr)
  | andRR64         (dst src : Gpr)
  | orRR64          (dst src : Gpr)
  | xorRR64         (dst src : Gpr)
  | addRI8          (dst : Gpr) (imm : BitVec 8)
  | adcRI8          (dst : Gpr) (imm : BitVec 8)
  | andRI8          (dst : Gpr) (imm : BitVec 8)
  | subRI8          (dst : Gpr) (imm : BitVec 8)
  | shrRI8          (dst : Gpr) (imm : BitVec 8)
  | mul64           (src : Gpr)
  | imulRR64        (dst src : Gpr)
  -- Memory Load / Store / Memory-Operand Add & Adc
  | loadU64Disp8    (dst base : Gpr) (disp : BitVec 8)
  | storeU64Disp8   (base : Gpr) (disp : BitVec 8) (src : Gpr)
  | addU64MemDisp8  (dst base : Gpr) (disp : BitVec 8)
  | adcU64MemDisp8  (dst base : Gpr) (disp : BitVec 8)
  | loadU8Idx       (dst base idx : Gpr)
  | storeU8Idx      (base idx src : Gpr)
  deriving DecidableEq, Repr

/-- Decode 4 little-endian bytes to `BitVec 32`. -/
def le4 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.zeroExtend 32 b0.toBitVec |||
  (BitVec.zeroExtend 32 b1.toBitVec <<< 8) |||
  (BitVec.zeroExtend 32 b2.toBitVec <<< 16) |||
  (BitVec.zeroExtend 32 b3.toBitVec <<< 24)

/-- Decode 8 little-endian bytes to `BitVec 64`. -/
def le8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.zeroExtend 64 (le4 b0 b1 b2 b3) |||
  (BitVec.zeroExtend 64 (le4 b4 b5 b6 b7) <<< 32)

/-- Decode `mod=0` (disp=0) or `mod=1` (disp8) ModRM memory tail, supporting both direct
`[base + disp8]` (`rm != 4`) and `[rsp/r12 + disp8]` (`rm == 4` with SIB `0x24`). -/
def decodeModRmDisp8 (bBit : Bool) (bs : List UInt8) : Option (UInt8 × Gpr × BitVec 8 × Nat) :=
  match bs with
  | modrm :: rest =>
    let md   := modrm >>> 6
    let regF := (modrm >>> 3) &&& 7
    let rmF  := modrm &&& 7
    if rmF == 4 then
      match rest with
      | 0x24 :: tail =>
        match Gpr.ofExtLow3 bBit 4 with
        | some base =>
          if md == 0 then some (regF, base, 0#8, 2)
          else if md == 1 then
            match tail with
            | d8 :: _ => some (regF, base, d8.toBitVec, 3)
            | [] => none
          else none
        | none => none
      | _ => none
    else if md == 0 && rmF != 5 then
      match Gpr.ofExtLow3 bBit rmF with
      | some base => some (regF, base, 0#8, 1)
      | none => none
    else if md == 1 then
      match rest with
      | d8 :: _ =>
        match Gpr.ofExtLow3 bBit rmF with
        | some base => some (regF, base, d8.toBitVec, 2)
        | none => none
      | [] => none
    else none
  | [] => none

/-- Decode `[base + idx]` SIB byte with `scale = 0`, `mod = 0`, `rm = 4`, `idx ≠ rsp`, `base ≠ rbp`. -/
def decodeSibZero (bs : List UInt8) : Option (UInt8 × Gpr × Gpr × Nat) :=
  match bs with
  | modrm :: sib :: _ =>
    let md   := modrm >>> 6
    let regF := (modrm >>> 3) &&& 7
    let rmF  := modrm &&& 7
    let sc   := sib >>> 6
    let idxF := (sib >>> 3) &&& 7
    let basF := sib &&& 7
    if md == 0 && rmF == 4 && sc == 0 && idxF != 4 && basF != 5 then
      match Gpr.ofExtLow3 false basF, Gpr.ofExtLow3 false idxF with
      | some base, some idx => some (regF, base, idx, 2)
      | _, _ => none
    else none
  | _ => none

/-- Decode REX.W (`0x48, 0x49, 0x4c, 0x4d`) 64-bit instructions. -/
def decodeRexWPoly (rex : UInt8) (tail : List UInt8) : Option (PolyFastInst × Nat) :=
  let rBit := (rex &&& 4) != 0
  let xBit := (rex &&& 2) != 0
  let bBit := (rex &&& 1) != 0
  if xBit then none
  else match tail with
  | 0x01 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.addRR64 dst src, 3)
      | _, _ => none
    else none
  | 0x03 :: rest =>
    match decodeModRmDisp8 bBit rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.addU64MemDisp8 dst base disp, 2 + n)
      | none => none
    | none => none
  | 0x09 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.orRR64 dst src, 3)
      | _, _ => none
    else none
  | 0x11 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.adcRR64 dst src, 3)
      | _, _ => none
    else none
  | 0x13 :: rest =>
    match decodeModRmDisp8 bBit rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.adcU64MemDisp8 dst base disp, 2 + n)
      | none => none
    | none => none
  | 0x21 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.andRR64 dst src, 3)
      | _, _ => none
    else none
  | 0x29 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.subRR64 dst src, 3)
      | _, _ => none
    else none
  | 0x31 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.xorRR64 dst src, 3)
      | _, _ => none
    else none
  | 0x39 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some rhs, some lhs => some (.cmpRR64 lhs rhs, 3)
      | _, _ => none
    else none
  | 0x81 :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
    if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 7 then
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst => some (.cmpRI32 dst (le4 b0 b1 b2 b3), 7)
      | none => none
    else none
  | 0x83 :: modrm :: imm8 :: _ =>
    if !rBit && (modrm >>> 6) == 3 then
      let subOp := (modrm >>> 3) &&& 7
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst =>
        if subOp == 0 then some (.addRI8 dst imm8.toBitVec, 4)
        else if subOp == 2 then some (.adcRI8 dst imm8.toBitVec, 4)
        else if subOp == 4 then some (.andRI8 dst imm8.toBitVec, 4)
        else if subOp == 5 then some (.subRI8 dst imm8.toBitVec, 4)
        else if subOp == 7 then some (.cmpRI8 dst imm8.toBitVec, 4)
        else none
      | none => none
    else none
  | 0x85 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some r2, some r1 => some (.testRR64 r1 r2, 3)
      | _, _ => none
    else none
  | 0x89 :: rest =>
    match rest with
    | modrm :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some src, some dst => some (.movRR64 dst src, 3)
        | _, _ => none
      else
        match decodeModRmDisp8 bBit rest with
        | some (regF, base, disp, n) =>
          match Gpr.ofExtLow3 rBit regF with
          | some src => some (.storeU64Disp8 base disp src, 2 + n)
          | none => none
        | none => none
    | [] => none
  | 0x8b :: rest =>
    match decodeModRmDisp8 bBit rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.loadU64Disp8 dst base disp, 2 + n)
      | none => none
    | none => none
  | 0xc1 :: modrm :: imm8 :: _ =>
    if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 5 then
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst => some (.shrRI8 dst imm8.toBitVec, 4)
      | none => none
    else none
  | 0xc7 :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
    if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 0 then
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst => some (.movImm32Sext dst (le4 b0 b1 b2 b3), 7)
      | none => none
    else none
  | 0xf7 :: modrm :: _ =>
    if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 4 then
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src => some (.mul64 src, 3)
      | none => none
    else none
  | 0x0f :: 0xaf :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst, some src => some (.imulRR64 dst src, 4)
      | _, _ => none
    else none
  | op :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    if !rBit && 0xb8 ≤ op && op ≤ 0xbf then
      match Gpr.ofExtLow3 bBit (op - 0xb8) with
      | some dst => some (.movImm64 dst (le8 b0 b1 b2 b3 b4 b5 b6 b7), 10)
      | none => none
    else none
  | _ => none

/-- Independent prefix-free raw-byte decoder for `PolyFastInst`. -/
def decodePolyFastPrefix (bs : List UInt8) : Option (PolyFastInst × Nat) :=
  match bs with
  | 0xc3 :: _ => some (.ret, 1)
  | 0x72 :: rel :: _ => some (.jccRel8 .ult rel.toBitVec, 2)
  | 0x74 :: rel :: _ => some (.jccRel8 .eq  rel.toBitVec, 2)
  | 0x75 :: rel :: _ => some (.jccRel8 .ne  rel.toBitVec, 2)
  | 0x76 :: rel :: _ => some (.jccRel8 .ule rel.toBitVec, 2)
  | 0xeb :: rel :: _ => some (.jmpRel8 rel.toBitVec, 2)
  | 0xe9 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jmpRel32 (le4 b0 b1 b2 b3), 5)
  | 0x0f :: 0x82 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jccRel32 .ult (le4 b0 b1 b2 b3), 6)
  | 0x0f :: 0x84 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jccRel32 .eq  (le4 b0 b1 b2 b3), 6)
  | 0x0f :: 0x85 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jccRel32 .ne  (le4 b0 b1 b2 b3), 6)
  | 0x0f :: 0xb6 :: rest =>
    match decodeSibZero rest with
    | some (regF, base, idx, n) =>
      match Gpr.ofExtLow3 false regF with
      | some dst => some (.loadU8Idx dst base idx, 2 + n)
      | none => none
    | none => none
  | 0x88 :: rest =>
    match decodeSibZero rest with
    | some (regF, base, idx, n) =>
      match Gpr.ofExtLow3 false regF with
      | some src => some (.storeU8Idx base idx src, 1 + n)
      | none => none
    | none => none
  | 0x31 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 false ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 false (modrm &&& 7) with
      | some src, some dst => some (.xor32RR dst src, 2)
      | _, _ => none
    else none
  | 0x45 :: 0x31 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 true ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 true (modrm &&& 7) with
      | some src, some dst => some (.xor32RR dst src, 3)
      | _, _ => none
    else none
  | 0x41 :: op :: _ =>
    if 0x50 ≤ op && op ≤ 0x57 then
      match Gpr.ofExtLow3 true (op - 0x50) with
      | some r => some (.pushReg r, 2)
      | none => none
    else if 0x58 ≤ op && op ≤ 0x5f then
      match Gpr.ofExtLow3 true (op - 0x58) with
      | some r => some (.popReg r, 2)
      | none => none
    else none
  | 0x48 :: tail => decodeRexWPoly 0x48 tail
  | 0x49 :: tail => decodeRexWPoly 0x49 tail
  | 0x4c :: tail => decodeRexWPoly 0x4c tail
  | 0x4d :: tail => decodeRexWPoly 0x4d tail
  | op :: b0 :: b1 :: b2 :: b3 :: _ =>
    if 0x50 ≤ op && op ≤ 0x57 then
      match Gpr.ofExtLow3 false (op - 0x50) with
      | some r => some (.pushReg r, 1)
      | none => none
    else if 0x58 ≤ op && op ≤ 0x5f then
      match Gpr.ofExtLow3 false (op - 0x58) with
      | some r => some (.popReg r, 1)
      | none => none
    else if 0xb8 ≤ op && op ≤ 0xbf then
      match Gpr.ofExtLow3 false (op - 0xb8) with
      | some dst => some (.movImm32Z dst (le4 b0 b1 b2 b3), 5)
      | none => none
    else none
  | op :: _ =>
    if 0x50 ≤ op && op ≤ 0x57 then
      match Gpr.ofExtLow3 false (op - 0x50) with
      | some r => some (.pushReg r, 1)
      | none => none
    else if 0x58 ≤ op && op ≤ 0x5f then
      match Gpr.ofExtLow3 false (op - 0x58) with
      | some r => some (.popReg r, 1)
      | none => none
    else none
  | [] => none

/-- Decode the instruction at byte offset `pc` in `code`. -/
def decodePolyFastAt (code : List UInt8) (pc : Nat) : Option (PolyFastInst × Nat) :=
  match decodePolyFastPrefix (code.drop pc) with
  | some (inst, len) => some (inst, pc + len)
  | none => none

/-- Decode an entire raw byte buffer into its instruction stream (rejects any unknown/truncated byte). -/
def decodePolyFastStreamAux : Nat → List UInt8 → Option (List PolyFastInst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match decodePolyFastPrefix bs with
    | some (inst, len) =>
      if len == 0 then none
      else
        match decodePolyFastStreamAux fuel (bs.drop len) with
        | some rest => some (inst :: rest)
        | none => none
    | none => none

def decodePolyFastStream (bs : List UInt8) : Option (List PolyFastInst) :=
  decodePolyFastStreamAux bs.length bs

/-- Exact signed 8-bit relative branch target. -/
def branchTarget8 (nextPc : Nat) (rel : BitVec 8) : Nat :=
  let n := rel.toNat
  if n < 128 then nextPc + n else nextPc - (256 - n)

/-- Exact signed 32-bit relative branch target. -/
def branchTarget32 (nextPc : Nat) (rel : BitVec 32) : Nat :=
  let n := rel.toNat
  if n < 2 ^ 31 then nextPc + n else nextPc - (2 ^ 32 - n)

/-- Architectural machine state for baseline `x86_64` execution. -/
structure PolyFastState where
  regs  : RegFile
  flags : X86Flags
  mem   : Mem
  pc    : Nat

/-- Exact Intel SDM 64-bit `add` flags (`cf = (a + b >= 2^64)`). -/
def flagsOfAdd64 (a b : BitVec 64) : X86Flags :=
  let r := a + b
  { zf  := (r == 0#64)
    cf  := decide (a.toNat + b.toNat ≥ 2 ^ 64)
    sf  := r.msb
    of_ := (a.msb == b.msb) && (r.msb != a.msb) }

/-- Exact Intel SDM 64-bit `adc` flags (`cf = (a + b + cf_in >= 2^64)`). -/
def flagsOfAdc64 (a b : BitVec 64) (c : Bool) : X86Flags :=
  let cin : Nat := if c then 1 else 0
  let r := a + b + (if c then 1#64 else 0#64)
  { zf  := (r == 0#64)
    cf  := decide (a.toNat + b.toNat + cin ≥ 2 ^ 64)
    sf  := r.msb
    of_ := (a.msb == b.msb) && (r.msb != a.msb) }

/-- Exact 32-bit `xor` flags. -/
def flagsOfXor32 (res : BitVec 32) : X86Flags :=
  { zf := (res == 0#32), cf := false, sf := res.msb, of_ := false }

/-- Exact 64×64→128-bit unsigned multiply high 64 bits (`RDX` output of `mul r64`). -/
def mulHi64 (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64)

/-- Single-instruction step with explicit read/write memory authorization (`inAnyRangeSpanB`).
Returns `Sum.inl st'` on normal step, `Sum.inr st'` on `ret`, or `none` on decode/bounds fault. -/
def stepPolyFast (readRanges writeRanges : List MemRange) (code : List UInt8) (st : PolyFastState) :
    Option (Sum PolyFastState PolyFastState) :=
  match decodePolyFastAt code st.pc with
  | none => none
  | some (inst, nextPc) =>
    match inst with
    | .ret => some (.inr { st with pc := nextPc })
    | .pushReg r =>
      let newRsp := st.regs .rsp - 8#64
      if inAnyRangeSpanB newRsp 8 writeRanges then
        some (.inl { st with
          regs := updateReg st.regs .rsp newRsp
          mem  := writeU64 st.mem newRsp (st.regs r)
          pc   := nextPc })
      else none
    | .popReg r =>
      let curRsp := st.regs .rsp
      if inAnyRangeSpanB curRsp 8 readRanges then
        let v := readU64 st.mem curRsp
        some (.inl { st with
          regs := updateReg (updateReg st.regs r v) .rsp (curRsp + 8#64)
          pc   := nextPc })
      else none
    | .cmpRI8 dst imm =>
      let a := st.regs dst
      let b := BitVec.signExtend 64 imm
      some (.inl { st with flags := flagsOfSub a b, pc := nextPc })
    | .cmpRI32 dst imm =>
      let a := st.regs dst
      let b := BitVec.signExtend 64 imm
      some (.inl { st with flags := flagsOfSub a b, pc := nextPc })
    | .cmpRR64 lhs rhs =>
      some (.inl { st with flags := flagsOfSub (st.regs lhs) (st.regs rhs), pc := nextPc })
    | .testRR64 r1 r2 =>
      some (.inl { st with flags := flagsOfTest (st.regs r1 &&& st.regs r2), pc := nextPc })
    | .jccRel8 cc rel =>
      let tgt := if evalCond cc st.flags then branchTarget8 nextPc rel else nextPc
      some (.inl { st with pc := tgt })
    | .jccRel32 cc rel =>
      let tgt := if evalCond cc st.flags then branchTarget32 nextPc rel else nextPc
      some (.inl { st with pc := tgt })
    | .jmpRel8 rel =>
      some (.inl { st with pc := branchTarget8 nextPc rel })
    | .jmpRel32 rel =>
      some (.inl { st with pc := branchTarget32 nextPc rel })
    | .movRR64 dst src =>
      some (.inl { st with regs := updateReg st.regs dst (st.regs src), pc := nextPc })
    | .movImm32Z dst imm =>
      some (.inl { st with regs := updateReg st.regs dst (BitVec.zeroExtend 64 imm), pc := nextPc })
    | .movImm32Sext dst imm =>
      some (.inl { st with regs := updateReg st.regs dst (BitVec.signExtend 64 imm), pc := nextPc })
    | .movImm64 dst imm =>
      some (.inl { st with regs := updateReg st.regs dst imm, pc := nextPc })
    | .xor32RR dst src =>
      let res := BitVec.extractLsb' 0 32 (st.regs dst) ^^^ BitVec.extractLsb' 0 32 (st.regs src)
      some (.inl { st with
        regs  := updateReg st.regs dst (BitVec.zeroExtend 64 res)
        flags := flagsOfXor32 res
        pc    := nextPc })
    | .addRR64 dst src =>
      let a := st.regs dst
      let b := st.regs src
      some (.inl { st with
        regs  := updateReg st.regs dst (a + b)
        flags := flagsOfAdd64 a b
        pc    := nextPc })
    | .adcRR64 dst src =>
      let a := st.regs dst
      let b := st.regs src
      let c := st.flags.cf
      let res := a + b + (if c then 1#64 else 0#64)
      some (.inl { st with
        regs  := updateReg st.regs dst res
        flags := flagsOfAdc64 a b c
        pc    := nextPc })
    | .subRR64 dst src =>
      let a := st.regs dst
      let b := st.regs src
      some (.inl { st with
        regs  := updateReg st.regs dst (a - b)
        flags := flagsOfSub a b
        pc    := nextPc })
    | .andRR64 dst src =>
      let res := st.regs dst &&& st.regs src
      some (.inl { st with regs := updateReg st.regs dst res, flags := flagsOfTest res, pc := nextPc })
    | .orRR64 dst src =>
      let res := st.regs dst ||| st.regs src
      some (.inl { st with regs := updateReg st.regs dst res, flags := flagsOfTest res, pc := nextPc })
    | .xorRR64 dst src =>
      let res := st.regs dst ^^^ st.regs src
      some (.inl { st with regs := updateReg st.regs dst res, flags := flagsOfTest res, pc := nextPc })
    | .addRI8 dst imm =>
      let a := st.regs dst
      let b := BitVec.signExtend 64 imm
      some (.inl { st with
        regs  := updateReg st.regs dst (a + b)
        flags := flagsOfAdd64 a b
        pc    := nextPc })
    | .adcRI8 dst imm =>
      let a := st.regs dst
      let b := BitVec.signExtend 64 imm
      let c := st.flags.cf
      let res := a + b + (if c then 1#64 else 0#64)
      some (.inl { st with
        regs  := updateReg st.regs dst res
        flags := flagsOfAdc64 a b c
        pc    := nextPc })
    | .andRI8 dst imm =>
      let res := st.regs dst &&& BitVec.signExtend 64 imm
      some (.inl { st with regs := updateReg st.regs dst res, flags := flagsOfTest res, pc := nextPc })
    | .subRI8 dst imm =>
      let a := st.regs dst
      let b := BitVec.signExtend 64 imm
      some (.inl { st with
        regs  := updateReg st.regs dst (a - b)
        flags := flagsOfSub a b
        pc    := nextPc })
    | .shrRI8 dst imm =>
      let res := st.regs dst >>> (imm.toNat % 64)
      some (.inl { st with regs := updateReg st.regs dst res, flags := flagsOfTest res, pc := nextPc })
    | .mul64 src =>
      let a := st.regs .rax
      let b := st.regs src
      let lo := a * b
      let hi := mulHi64 a b
      let ov := hi != 0#64
      some (.inl { st with
        regs  := updateReg (updateReg st.regs .rax lo) .rdx hi
        flags := { st.flags with cf := ov, of_ := ov }
        pc    := nextPc })
    | .imulRR64 dst src =>
      let res := st.regs dst * st.regs src
      some (.inl { st with regs := updateReg st.regs dst res, pc := nextPc })
    | .loadU64Disp8 dst base disp =>
      let addr := st.regs base + BitVec.signExtend 64 disp
      if inAnyRangeSpanB addr 8 readRanges then
        some (.inl { st with regs := updateReg st.regs dst (readU64 st.mem addr), pc := nextPc })
      else none
    | .storeU64Disp8 base disp src =>
      let addr := st.regs base + BitVec.signExtend 64 disp
      if inAnyRangeSpanB addr 8 writeRanges then
        some (.inl { st with mem := writeU64 st.mem addr (st.regs src), pc := nextPc })
      else none
    | .addU64MemDisp8 dst base disp =>
      let addr := st.regs base + BitVec.signExtend 64 disp
      if inAnyRangeSpanB addr 8 readRanges then
        let a := st.regs dst
        let b := readU64 st.mem addr
        some (.inl { st with
          regs  := updateReg st.regs dst (a + b)
          flags := flagsOfAdd64 a b
          pc    := nextPc })
      else none
    | .adcU64MemDisp8 dst base disp =>
      let addr := st.regs base + BitVec.signExtend 64 disp
      if inAnyRangeSpanB addr 8 readRanges then
        let a := st.regs dst
        let b := readU64 st.mem addr
        let c := st.flags.cf
        let res := a + b + (if c then 1#64 else 0#64)
        some (.inl { st with
          regs  := updateReg st.regs dst res
          flags := flagsOfAdc64 a b c
          pc    := nextPc })
      else none
    | .loadU8Idx dst base idx =>
      let addr := st.regs base + st.regs idx
      if inAnyRangeSpanB addr 1 readRanges then
        let v := BitVec.zeroExtend 64 (readU8Bv st.mem addr)
        some (.inl { st with regs := updateReg st.regs dst v, pc := nextPc })
      else none
    | .storeU8Idx base idx src =>
      let addr := st.regs base + st.regs idx
      if inAnyRangeSpanB addr 1 writeRanges then
        let b := BitVec.extractLsb' 0 8 (st.regs src)
        some (.inl { st with mem := writeU8Bv st.mem addr b, pc := nextPc })
      else none

/-- Execute up to `fuel` steps until `ret` (returns `some finalState`). -/
def execPolyFast (readRanges writeRanges : List MemRange) (code : List UInt8) :
    Nat → PolyFastState → Option PolyFastState
  | 0, _ => none
  | fuel + 1, st =>
    match stepPolyFast readRanges writeRanges code st with
    | none => none
    | some (.inr stFin) => some stFin
    | some (.inl stNext) => execPolyFast readRanges writeRanges code fuel stNext

/-- Execute exactly `n` non-returning steps. -/
def execPolyFastN (readRanges writeRanges : List MemRange) (code : List UInt8) :
    Nat → PolyFastState → Option PolyFastState
  | 0, st => some st
  | n + 1, st =>
    match stepPolyFast readRanges writeRanges code st with
    | some (.inl stNext) => execPolyFastN readRanges writeRanges code n stNext
    | _ => none

private theorem execPolyFastN_step {rr wr : List MemRange} {code : List UInt8}
    {n : Nat} {st st1 st2 : PolyFastState}
    (hs : stepPolyFast rr wr code st = some (.inl st1))
    (hr : execPolyFastN rr wr code n st1 = some st2) :
    execPolyFastN rr wr code (n + 1) st = some st2 := by
  simp only [execPolyFastN, hs]; exact hr

private theorem execPolyFast_ret {rr wr : List MemRange} {code : List UInt8}
    {st stFin : PolyFastState}
    (hs : stepPolyFast rr wr code st = some (.inr stFin)) :
    execPolyFast rr wr code 1 st = some stFin := by
  simp only [execPolyFast, hs]

private theorem execPolyFast_append (rr wr : List MemRange) (code : List UInt8)
    (n fuel : Nat) (st stMid stFin : PolyFastState)
    (h1 : execPolyFastN rr wr code n st = some stMid)
    (h2 : execPolyFast rr wr code fuel stMid = some stFin) :
    execPolyFast rr wr code (n + fuel) st = some stFin := by
  induction n generalizing st with
  | zero =>
    simp only [execPolyFastN, Option.some.injEq] at h1
    subst h1; simpa using h2
  | succ k ih =>
    simp only [execPolyFastN] at h1
    cases hstep : stepPolyFast rr wr code st with
    | none => simp [hstep] at h1
    | some res =>
      cases res with
      | inr _ => simp [hstep] at h1
      | inl stNext =>
        simp [hstep] at h1
        rw [Nat.succ_add]
        simp only [execPolyFast, hstep]
        exact ih stNext h1

private theorem execPolyFastN_append (rr wr : List MemRange) (code : List UInt8)
    (n1 n2 : Nat) (st stMid stEnd : PolyFastState)
    (h1 : execPolyFastN rr wr code n1 st = some stMid)
    (h2 : execPolyFastN rr wr code n2 stMid = some stEnd) :
    execPolyFastN rr wr code (n1 + n2) st = some stEnd := by
  induction n1 generalizing st with
  | zero =>
    simp only [execPolyFastN, Option.some.injEq] at h1
    subst h1; simpa using h2
  | succ k ih =>
    simp only [execPolyFastN] at h1
    cases hstep : stepPolyFast rr wr code st with
    | none => simp [hstep] at h1
    | some res =>
      cases res with
      | inr _ => simp [hstep] at h1
      | inl stNext =>
        simp [hstep] at h1
        rw [Nat.succ_add]
        simp only [execPolyFastN, hstep]
        exact ih stNext h1

theorem stepPolyFast_preserves_frame {rr wr : List MemRange} {code : List UInt8}
    {st st' : PolyFastState} {m0 : Mem}
    (hframe : memFramePreserved m0 st.mem wr)
    (hstep : stepPolyFast rr wr code st = some (.inl st') ∨ stepPolyFast rr wr code st = some (.inr st')) :
    memFramePreserved m0 st'.mem wr := by
  unfold stepPolyFast at hstep
  cases hdec : decodePolyFastAt code st.pc with
  | none => simp [hdec] at hstep
  | some p =>
    rcases p with ⟨inst, nextPc⟩
    simp only [hdec] at hstep
    cases inst with
    | pushReg r =>
      simp only at hstep
      split at hstep
      · rename_i hin
        rcases hstep with h | h
        · injection h with h; cases h
          exact writeU64_preserves_frame hframe hin
        · cases h
      · simp at hstep
    | storeU64Disp8 base disp src =>
      simp only at hstep
      split at hstep
      · rename_i hin
        rcases hstep with h | h
        · injection h with h; cases h
          exact writeU64_preserves_frame hframe hin
        · cases h
      · simp at hstep
    | storeU8Idx base idx src =>
      simp only at hstep
      split at hstep
      · rename_i hin
        rcases hstep with h | h
        · injection h with h; cases h
          exact writeU8Bv_preserves_frame hframe hin
        · cases h
      · simp at hstep
    | popReg _ | loadU64Disp8 _ _ _ | addU64MemDisp8 _ _ _ | adcU64MemDisp8 _ _ _ | loadU8Idx _ _ _ =>
      simp only at hstep
      split at hstep
      · rcases hstep with h | h
        · injection h with h; cases h; exact hframe
        · cases h
      · simp at hstep
    | _ =>
      simp only at hstep
      rcases hstep with h | h <;> (try cases h) <;> exact hframe

theorem execPolyFast_preserves_frame {rr wr : List MemRange} {code : List UInt8}
    {fuel : Nat} {st0 stFin : PolyFastState}
    (hexec : execPolyFast rr wr code fuel st0 = some stFin) :
    memFramePreserved st0.mem stFin.mem wr := by
  have aux : ∀ (f : Nat) (st : PolyFastState),
      memFramePreserved st0.mem st.mem wr →
      execPolyFast rr wr code f st = some stFin →
      memFramePreserved st0.mem stFin.mem wr := by
    intro f
    induction f with
    | zero => intro _ _ h; simp [execPolyFast] at h
    | succ k ih =>
      intro st hf h
      simp only [execPolyFast] at h
      cases hs : stepPolyFast rr wr code st with
      | none => simp [hs] at h
      | some res =>
        cases res with
        | inr stF =>
          simp only [hs, Option.some.injEq] at h
          subst h
          exact stepPolyFast_preserves_frame hf (Or.inr hs)
        | inl stN =>
          simp only [hs] at h
          exact ih stN (stepPolyFast_preserves_frame hf (Or.inl hs)) h
  exact aux fuel st0 (memFramePreserved_refl st0.mem wr) hexec

/-! ============================================================================
    SECTION 3: Complete 454-Byte Decode Proof & 1-Bit Tamper Negative Controls
    ============================================================================ -/

/-- Flip a bitmask at byte offset `idx` in a byte list (for fail-closed tamper controls). -/
def tamperByteAt (bs : List UInt8) (idx : Nat) (mask : UInt8) : List UInt8 :=
  match bs, idx with
  | [], _ => []
  | b :: rest, 0 => (b ^^^ mask) :: rest
  | b :: rest, n + 1 => b :: tamperByteAt rest n mask

theorem poly1305FastBytes_decodes_all_454_bytes :
    (decodePolyFastStream poly1305FastBytes).isSome = true := rfl

theorem poly1305FastBytes_decoded_inst_count :
    (decodePolyFastStream poly1305FastBytes).map List.length = some 134 := rfl

/-- Fail-closed 1-bit tamper control #1: flipping bit 1 (REX.X) on `mul r11` at `0x08f`
rejects with `none`. -/
theorem poly1305FastBytes_tamper_mul_fails_closed :
    decodePolyFastStream (tamperByteAt poly1305FastBytes 0x08f 0x02) = none := rfl

/-- Fail-closed 1-bit tamper control #2: flipping bit 3 of ModRM on `adc r10, 1` at `0x082`
(turning `/2` into `/3` sbb) rejects with `none`. -/
theorem poly1305FastBytes_tamper_adc_fails_closed :
    decodePolyFastStream (tamperByteAt poly1305FastBytes 0x082 0x08) = none := rfl

/-- Fail-closed 1-bit tamper control #3: flipping bit 1 (REX.X) on `cmp rcx, 1024` at `0x014`
rejects with `none`. -/
theorem poly1305FastBytes_tamper_cmp_len_fails_closed :
    decodePolyFastStream (tamperByteAt poly1305FastBytes 0x014 0x02) = none := rfl

/-- Fail-closed 1-bit tamper control #4: flipping bit 6 (scale) on SIB of `mov [rsp+rax], dl`
at `0x196` rejects with `none`. -/
theorem poly1305FastBytes_tamper_store_u8_fails_closed :
    decodePolyFastStream (tamperByteAt poly1305FastBytes 0x196 0x40) = none := rfl

private theorem dec_0x000 : decodePolyFastAt poly1305FastBytes 0x000 = some (.cmpRI8 .rdx 0x01#8, 0x004) := rfl
private theorem dec_0x004 : decodePolyFastAt poly1305FastBytes 0x004 = some (.jccRel8 .eq 0x0e#8, 0x006) := rfl
private theorem dec_0x006 : decodePolyFastAt poly1305FastBytes 0x006 = some (.cmpRI8 .rdx 0x02#8, 0x00a) := rfl
private theorem dec_0x00a : decodePolyFastAt poly1305FastBytes 0x00a = some (.jccRel8 .eq 0x08#8, 0x00c) := rfl
private theorem dec_0x00c : decodePolyFastAt poly1305FastBytes 0x00c = some (.movImm32Sext .rax 0xffffffd4#32, 0x013) := rfl
private theorem dec_0x013 : decodePolyFastAt poly1305FastBytes 0x013 = some (.ret, 0x014) := rfl
private theorem dec_0x014 : decodePolyFastAt poly1305FastBytes 0x014 = some (.cmpRI32 .rcx 0x00000400#32, 0x01b) := rfl
private theorem dec_0x01b : decodePolyFastAt poly1305FastBytes 0x01b = some (.jccRel8 .ule 0x08#8, 0x01d) := rfl
private theorem dec_0x01d : decodePolyFastAt poly1305FastBytes 0x01d = some (.movImm32Sext .rax 0xffffffff#32, 0x024) := rfl
private theorem dec_0x024 : decodePolyFastAt poly1305FastBytes 0x024 = some (.ret, 0x025) := rfl
private theorem dec_0x025 : decodePolyFastAt poly1305FastBytes 0x025 = some (.pushReg .rbx, 0x026) := rfl
private theorem dec_0x026 : decodePolyFastAt poly1305FastBytes 0x026 = some (.pushReg .rbp, 0x027) := rfl
private theorem dec_0x027 : decodePolyFastAt poly1305FastBytes 0x027 = some (.pushReg .r12, 0x029) := rfl
private theorem dec_0x029 : decodePolyFastAt poly1305FastBytes 0x029 = some (.pushReg .r13, 0x02b) := rfl
private theorem dec_0x02b : decodePolyFastAt poly1305FastBytes 0x02b = some (.pushReg .r14, 0x02d) := rfl
private theorem dec_0x02d : decodePolyFastAt poly1305FastBytes 0x02d = some (.pushReg .r15, 0x02f) := rfl
private theorem dec_0x02f : decodePolyFastAt poly1305FastBytes 0x02f = some (.movRR64 .rbx .rdx, 0x032) := rfl
private theorem dec_0x032 : decodePolyFastAt poly1305FastBytes 0x032 = some (.xor32RR .r8 .r8, 0x035) := rfl
private theorem dec_0x035 : decodePolyFastAt poly1305FastBytes 0x035 = some (.xor32RR .r9 .r9, 0x038) := rfl
private theorem dec_0x038 : decodePolyFastAt poly1305FastBytes 0x038 = some (.xor32RR .r10 .r10, 0x03b) := rfl
private theorem dec_0x03b : decodePolyFastAt poly1305FastBytes 0x03b = some (.testRR64 .rcx .rcx, 0x03e) := rfl
private theorem dec_0x03e : decodePolyFastAt poly1305FastBytes 0x03e = some (.jccRel32 .eq 0x000000bf#32, 0x044) := rfl
private theorem dec_0x044 : decodePolyFastAt poly1305FastBytes 0x044 = some (.loadU64Disp8 .r11 .rdi 0x00#8, 0x047) := rfl
private theorem dec_0x047 : decodePolyFastAt poly1305FastBytes 0x047 = some (.loadU64Disp8 .r12 .rdi 0x08#8, 0x04b) := rfl
private theorem dec_0x04b : decodePolyFastAt poly1305FastBytes 0x04b = some (.movImm64 .rax 0x0ffffffc0fffffff#64, 0x055) := rfl
private theorem dec_0x055 : decodePolyFastAt poly1305FastBytes 0x055 = some (.andRR64 .r11 .rax, 0x058) := rfl
private theorem dec_0x058 : decodePolyFastAt poly1305FastBytes 0x058 = some (.movImm64 .rax 0x0ffffffc0ffffffc#64, 0x062) := rfl
private theorem dec_0x062 : decodePolyFastAt poly1305FastBytes 0x062 = some (.andRR64 .r12 .rax, 0x065) := rfl
private theorem dec_0x065 : decodePolyFastAt poly1305FastBytes 0x065 = some (.movRR64 .r13 .r12, 0x068) := rfl
private theorem dec_0x068 : decodePolyFastAt poly1305FastBytes 0x068 = some (.shrRI8 .r13 0x02#8, 0x06c) := rfl
private theorem dec_0x06c : decodePolyFastAt poly1305FastBytes 0x06c = some (.addRR64 .r13 .r12, 0x06f) := rfl
private theorem dec_0x06f : decodePolyFastAt poly1305FastBytes 0x06f = some (.cmpRI8 .rcx 0x10#8, 0x073) := rfl
private theorem dec_0x073 : decodePolyFastAt poly1305FastBytes 0x073 = some (.jccRel32 .ult 0x00000108#32, 0x079) := rfl
private theorem dec_0x079 : decodePolyFastAt poly1305FastBytes 0x079 = some (.addU64MemDisp8 .r8 .rsi 0x00#8, 0x07c) := rfl
private theorem dec_0x07c : decodePolyFastAt poly1305FastBytes 0x07c = some (.adcU64MemDisp8 .r9 .rsi 0x08#8, 0x080) := rfl
private theorem dec_0x080 : decodePolyFastAt poly1305FastBytes 0x080 = some (.adcRI8 .r10 0x01#8, 0x084) := rfl
private theorem dec_0x084 : decodePolyFastAt poly1305FastBytes 0x084 = some (.addRI8 .rsi 0x10#8, 0x088) := rfl
private theorem dec_0x088 : decodePolyFastAt poly1305FastBytes 0x088 = some (.subRI8 .rcx 0x10#8, 0x08c) := rfl
private theorem dec_0x08c : decodePolyFastAt poly1305FastBytes 0x08c = some (.movRR64 .rax .r8, 0x08f) := rfl
private theorem dec_0x08f : decodePolyFastAt poly1305FastBytes 0x08f = some (.mul64 .r11, 0x092) := rfl
private theorem dec_0x092 : decodePolyFastAt poly1305FastBytes 0x092 = some (.movRR64 .r14 .rax, 0x095) := rfl
private theorem dec_0x095 : decodePolyFastAt poly1305FastBytes 0x095 = some (.movRR64 .r15 .rdx, 0x098) := rfl
private theorem dec_0x098 : decodePolyFastAt poly1305FastBytes 0x098 = some (.movRR64 .rax .r8, 0x09b) := rfl
private theorem dec_0x09b : decodePolyFastAt poly1305FastBytes 0x09b = some (.mul64 .r12, 0x09e) := rfl
private theorem dec_0x09e : decodePolyFastAt poly1305FastBytes 0x09e = some (.movRR64 .r8 .rax, 0x0a1) := rfl
private theorem dec_0x0a1 : decodePolyFastAt poly1305FastBytes 0x0a1 = some (.movRR64 .rbp .rdx, 0x0a4) := rfl
private theorem dec_0x0a4 : decodePolyFastAt poly1305FastBytes 0x0a4 = some (.movRR64 .rax .r9, 0x0a7) := rfl
private theorem dec_0x0a7 : decodePolyFastAt poly1305FastBytes 0x0a7 = some (.mul64 .r13, 0x0aa) := rfl
private theorem dec_0x0aa : decodePolyFastAt poly1305FastBytes 0x0aa = some (.addRR64 .r14 .rax, 0x0ad) := rfl
private theorem dec_0x0ad : decodePolyFastAt poly1305FastBytes 0x0ad = some (.adcRR64 .r15 .rdx, 0x0b0) := rfl
private theorem dec_0x0b0 : decodePolyFastAt poly1305FastBytes 0x0b0 = some (.movRR64 .rax .r9, 0x0b3) := rfl
private theorem dec_0x0b3 : decodePolyFastAt poly1305FastBytes 0x0b3 = some (.mul64 .r11, 0x0b6) := rfl
private theorem dec_0x0b6 : decodePolyFastAt poly1305FastBytes 0x0b6 = some (.addRR64 .r8 .rax, 0x0b9) := rfl
private theorem dec_0x0b9 : decodePolyFastAt poly1305FastBytes 0x0b9 = some (.adcRR64 .rbp .rdx, 0x0bc) := rfl
private theorem dec_0x0bc : decodePolyFastAt poly1305FastBytes 0x0bc = some (.movRR64 .rax .r10, 0x0bf) := rfl
private theorem dec_0x0bf : decodePolyFastAt poly1305FastBytes 0x0bf = some (.imulRR64 .rax .r13, 0x0c3) := rfl
private theorem dec_0x0c3 : decodePolyFastAt poly1305FastBytes 0x0c3 = some (.imulRR64 .r10 .r11, 0x0c7) := rfl
private theorem dec_0x0c7 : decodePolyFastAt poly1305FastBytes 0x0c7 = some (.addRR64 .r15 .rax, 0x0ca) := rfl
private theorem dec_0x0ca : decodePolyFastAt poly1305FastBytes 0x0ca = some (.addRR64 .rbp .r10, 0x0cd) := rfl
private theorem dec_0x0cd : decodePolyFastAt poly1305FastBytes 0x0cd = some (.addRR64 .r15 .r8, 0x0d0) := rfl
private theorem dec_0x0d0 : decodePolyFastAt poly1305FastBytes 0x0d0 = some (.adcRI8 .rbp 0x00#8, 0x0d4) := rfl
private theorem dec_0x0d4 : decodePolyFastAt poly1305FastBytes 0x0d4 = some (.movRR64 .r10 .rbp, 0x0d7) := rfl
private theorem dec_0x0d7 : decodePolyFastAt poly1305FastBytes 0x0d7 = some (.andRI8 .r10 0x03#8, 0x0db) := rfl
private theorem dec_0x0db : decodePolyFastAt poly1305FastBytes 0x0db = some (.movRR64 .rax .rbp, 0x0de) := rfl
private theorem dec_0x0de : decodePolyFastAt poly1305FastBytes 0x0de = some (.shrRI8 .rax 0x02#8, 0x0e2) := rfl
private theorem dec_0x0e2 : decodePolyFastAt poly1305FastBytes 0x0e2 = some (.andRI8 .rbp 0xfc#8, 0x0e6) := rfl
private theorem dec_0x0e6 : decodePolyFastAt poly1305FastBytes 0x0e6 = some (.addRR64 .rax .rbp, 0x0e9) := rfl
private theorem dec_0x0e9 : decodePolyFastAt poly1305FastBytes 0x0e9 = some (.movRR64 .r8 .r14, 0x0ec) := rfl
private theorem dec_0x0ec : decodePolyFastAt poly1305FastBytes 0x0ec = some (.movRR64 .r9 .r15, 0x0ef) := rfl
private theorem dec_0x0ef : decodePolyFastAt poly1305FastBytes 0x0ef = some (.addRR64 .r8 .rax, 0x0f2) := rfl
private theorem dec_0x0f2 : decodePolyFastAt poly1305FastBytes 0x0f2 = some (.adcRI8 .r9 0x00#8, 0x0f6) := rfl
private theorem dec_0x0f6 : decodePolyFastAt poly1305FastBytes 0x0f6 = some (.adcRI8 .r10 0x00#8, 0x0fa) := rfl
private theorem dec_0x0fa : decodePolyFastAt poly1305FastBytes 0x0fa = some (.testRR64 .rcx .rcx, 0x0fd) := rfl
private theorem dec_0x0fd : decodePolyFastAt poly1305FastBytes 0x0fd = some (.jccRel32 .ne 0xffffff6c#32, 0x103) := rfl
private theorem dec_0x103 : decodePolyFastAt poly1305FastBytes 0x103 = some (.movRR64 .rax .r8, 0x106) := rfl
private theorem dec_0x106 : decodePolyFastAt poly1305FastBytes 0x106 = some (.movRR64 .rdx .r9, 0x109) := rfl
private theorem dec_0x109 : decodePolyFastAt poly1305FastBytes 0x109 = some (.movRR64 .r11 .r10, 0x10c) := rfl
private theorem dec_0x10c : decodePolyFastAt poly1305FastBytes 0x10c = some (.addRI8 .rax 0x05#8, 0x110) := rfl
private theorem dec_0x110 : decodePolyFastAt poly1305FastBytes 0x110 = some (.adcRI8 .rdx 0x00#8, 0x114) := rfl
private theorem dec_0x114 : decodePolyFastAt poly1305FastBytes 0x114 = some (.adcRI8 .r11 0x00#8, 0x118) := rfl
private theorem dec_0x118 : decodePolyFastAt poly1305FastBytes 0x118 = some (.shrRI8 .r11 0x02#8, 0x11c) := rfl
private theorem dec_0x11c : decodePolyFastAt poly1305FastBytes 0x11c = some (.xor32RR .r12 .r12, 0x11f) := rfl
private theorem dec_0x11f : decodePolyFastAt poly1305FastBytes 0x11f = some (.subRR64 .r12 .r11, 0x122) := rfl
private theorem dec_0x122 : decodePolyFastAt poly1305FastBytes 0x122 = some (.xorRR64 .rax .r8, 0x125) := rfl
private theorem dec_0x125 : decodePolyFastAt poly1305FastBytes 0x125 = some (.andRR64 .rax .r12, 0x128) := rfl
private theorem dec_0x128 : decodePolyFastAt poly1305FastBytes 0x128 = some (.xorRR64 .r8 .rax, 0x12b) := rfl
private theorem dec_0x12b : decodePolyFastAt poly1305FastBytes 0x12b = some (.xorRR64 .rdx .r9, 0x12e) := rfl
private theorem dec_0x12e : decodePolyFastAt poly1305FastBytes 0x12e = some (.andRR64 .rdx .r12, 0x131) := rfl
private theorem dec_0x131 : decodePolyFastAt poly1305FastBytes 0x131 = some (.xorRR64 .r9 .rdx, 0x134) := rfl
private theorem dec_0x134 : decodePolyFastAt poly1305FastBytes 0x134 = some (.loadU64Disp8 .rax .rdi 0x10#8, 0x138) := rfl
private theorem dec_0x138 : decodePolyFastAt poly1305FastBytes 0x138 = some (.loadU64Disp8 .rdx .rdi 0x18#8, 0x13c) := rfl
private theorem dec_0x13c : decodePolyFastAt poly1305FastBytes 0x13c = some (.addRR64 .r8 .rax, 0x13f) := rfl
private theorem dec_0x13f : decodePolyFastAt poly1305FastBytes 0x13f = some (.adcRR64 .r9 .rdx, 0x142) := rfl
private theorem dec_0x142 : decodePolyFastAt poly1305FastBytes 0x142 = some (.cmpRI8 .rbx 0x01#8, 0x146) := rfl
private theorem dec_0x146 : decodePolyFastAt poly1305FastBytes 0x146 = some (.jccRel8 .ne 0x0f#8, 0x148) := rfl
private theorem dec_0x148 : decodePolyFastAt poly1305FastBytes 0x148 = some (.storeU64Disp8 .rdi 0x20#8 .r8, 0x14c) := rfl
private theorem dec_0x14c : decodePolyFastAt poly1305FastBytes 0x14c = some (.storeU64Disp8 .rdi 0x28#8 .r9, 0x150) := rfl
private theorem dec_0x150 : decodePolyFastAt poly1305FastBytes 0x150 = some (.movImm32Z .rax 0x00000010#32, 0x155) := rfl
private theorem dec_0x155 : decodePolyFastAt poly1305FastBytes 0x155 = some (.jmpRel8 0x1f#8, 0x157) := rfl
private theorem dec_0x157 : decodePolyFastAt poly1305FastBytes 0x157 = some (.loadU64Disp8 .rax .rdi 0x20#8, 0x15b) := rfl
private theorem dec_0x15b : decodePolyFastAt poly1305FastBytes 0x15b = some (.loadU64Disp8 .rdx .rdi 0x28#8, 0x15f) := rfl
private theorem dec_0x15f : decodePolyFastAt poly1305FastBytes 0x15f = some (.xorRR64 .r8 .rax, 0x162) := rfl
private theorem dec_0x162 : decodePolyFastAt poly1305FastBytes 0x162 = some (.xorRR64 .r9 .rdx, 0x165) := rfl
private theorem dec_0x165 : decodePolyFastAt poly1305FastBytes 0x165 = some (.orRR64 .r8 .r9, 0x168) := rfl
private theorem dec_0x168 : decodePolyFastAt poly1305FastBytes 0x168 = some (.xor32RR .rax .rax, 0x16a) := rfl
private theorem dec_0x16a : decodePolyFastAt poly1305FastBytes 0x16a = some (.testRR64 .r8 .r8, 0x16d) := rfl
private theorem dec_0x16d : decodePolyFastAt poly1305FastBytes 0x16d = some (.jccRel8 .eq 0x07#8, 0x16f) := rfl
private theorem dec_0x16f : decodePolyFastAt poly1305FastBytes 0x16f = some (.movImm32Sext .rax 0xffffffdf#32, 0x176) := rfl
private theorem dec_0x176 : decodePolyFastAt poly1305FastBytes 0x176 = some (.popReg .r15, 0x178) := rfl
private theorem dec_0x178 : decodePolyFastAt poly1305FastBytes 0x178 = some (.popReg .r14, 0x17a) := rfl
private theorem dec_0x17a : decodePolyFastAt poly1305FastBytes 0x17a = some (.popReg .r13, 0x17c) := rfl
private theorem dec_0x17c : decodePolyFastAt poly1305FastBytes 0x17c = some (.popReg .r12, 0x17e) := rfl
private theorem dec_0x17e : decodePolyFastAt poly1305FastBytes 0x17e = some (.popReg .rbp, 0x17f) := rfl
private theorem dec_0x17f : decodePolyFastAt poly1305FastBytes 0x17f = some (.popReg .rbx, 0x180) := rfl
private theorem dec_0x180 : decodePolyFastAt poly1305FastBytes 0x180 = some (.ret, 0x181) := rfl
private theorem dec_0x181 : decodePolyFastAt poly1305FastBytes 0x181 = some (.subRI8 .rsp 0x10#8, 0x185) := rfl
private theorem dec_0x185 : decodePolyFastAt poly1305FastBytes 0x185 = some (.xor32RR .rax .rax, 0x187) := rfl
private theorem dec_0x187 : decodePolyFastAt poly1305FastBytes 0x187 = some (.storeU64Disp8 .rsp 0x00#8 .rax, 0x18b) := rfl
private theorem dec_0x18b : decodePolyFastAt poly1305FastBytes 0x18b = some (.storeU64Disp8 .rsp 0x08#8 .rax, 0x190) := rfl
private theorem dec_0x190 : decodePolyFastAt poly1305FastBytes 0x190 = some (.loadU8Idx .rdx .rsi .rax, 0x194) := rfl
private theorem dec_0x194 : decodePolyFastAt poly1305FastBytes 0x194 = some (.storeU8Idx .rsp .rax .rdx, 0x197) := rfl
private theorem dec_0x197 : decodePolyFastAt poly1305FastBytes 0x197 = some (.addRI8 .rax 0x01#8, 0x19b) := rfl
private theorem dec_0x19b : decodePolyFastAt poly1305FastBytes 0x19b = some (.cmpRR64 .rax .rcx, 0x19e) := rfl
private theorem dec_0x19e : decodePolyFastAt poly1305FastBytes 0x19e = some (.jccRel8 .ult 0xf0#8, 0x1a0) := rfl
private theorem dec_0x1a0 : decodePolyFastAt poly1305FastBytes 0x1a0 = some (.movImm32Z .rdx 0x00000001#32, 0x1a5) := rfl
private theorem dec_0x1a5 : decodePolyFastAt poly1305FastBytes 0x1a5 = some (.storeU8Idx .rsp .rax .rdx, 0x1a8) := rfl
private theorem dec_0x1a8 : decodePolyFastAt poly1305FastBytes 0x1a8 = some (.loadU64Disp8 .rax .rsp 0x00#8, 0x1ac) := rfl
private theorem dec_0x1ac : decodePolyFastAt poly1305FastBytes 0x1ac = some (.loadU64Disp8 .rdx .rsp 0x08#8, 0x1b1) := rfl
private theorem dec_0x1b1 : decodePolyFastAt poly1305FastBytes 0x1b1 = some (.addRI8 .rsp 0x10#8, 0x1b5) := rfl
private theorem dec_0x1b5 : decodePolyFastAt poly1305FastBytes 0x1b5 = some (.addRR64 .r8 .rax, 0x1b8) := rfl
private theorem dec_0x1b8 : decodePolyFastAt poly1305FastBytes 0x1b8 = some (.adcRR64 .r9 .rdx, 0x1bb) := rfl
private theorem dec_0x1bb : decodePolyFastAt poly1305FastBytes 0x1bb = some (.adcRI8 .r10 0x00#8, 0x1bf) := rfl
private theorem dec_0x1bf : decodePolyFastAt poly1305FastBytes 0x1bf = some (.xor32RR .rcx .rcx, 0x1c1) := rfl
private theorem dec_0x1c1 : decodePolyFastAt poly1305FastBytes 0x1c1 = some (.jmpRel32 0xfffffec6#32, 0x1c6) := rfl

/-! ============================================================================
    SECTION 4: Pure Radix-2^64 Poly1305 Algebraic Equivalence to `NobleRfc8439Sem`
    ============================================================================ -/

/-- Read `len` consecutive bytes starting at `base + off` from `mem` as `List Nat`. -/
def readMemBytesAux (mem : Mem) (base : BitVec 64) (off : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (mem (base + BitVec.ofNat 64 off)).toNat :: readMemBytesAux mem base (off + 1) n

def readMemBytes (mem : Mem) (base : BitVec 64) (len : Nat) : List Nat :=
  readMemBytesAux mem base 0 len

/-- Pure 64-bit add returning `(sum, carry)`. -/
def bvAddC (a b : BitVec 64) : BitVec 64 × Bool :=
  (a + b, decide (a.toNat + b.toNat ≥ 2 ^ 64))

/-- Pure 64-bit add-with-carry returning `(sum, carry)`. -/
def bvAdcC (a b : BitVec 64) (c : Bool) : BitVec 64 × Bool :=
  let cin : Nat := if c then 1 else 0
  (a + b + (if c then 1#64 else 0#64), decide (a.toNat + b.toNat + cin ≥ 2 ^ 64))

/-- Exact 1-block add `(h0, h1, h2) + (m0, m1, hibit)` matching hardware `add/adc/adc`. -/
def radix64AddBlock (h0 h1 h2 m0 m1 hibit : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let (a0, c0) := bvAddC h0 m0
  let (a1, c1) := bvAdcC h1 m1 c0
  let (a2, _)  := bvAdcC h2 hibit c1
  (a0, a1, a2)

/-- Exact 1-block radix-2^64 multiply & carry fold matching `0x08c .. 0x0fa` verbatim. -/
def radix64MulReduce (r0 r1 s1 h0 h1 h2 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let d0_0 := h0 * r0
  let d1_0 := mulHi64 h0 r0
  let t1_0 := h0 * r1
  let d2_0 := mulHi64 h0 r1
  let (d0_1, c0) := bvAddC d0_0 (h1 * s1)
  let (d1_1, _)  := bvAdcC d1_0 (mulHi64 h1 s1) c0
  let (t1_1, cm) := bvAddC t1_0 (h1 * r0)
  let (d2_1, _)  := bvAdcC d2_0 (mulHi64 h1 r0) cm
  let d1_2 := d1_1 + h2 * s1
  let d2_2 := d2_1 + h2 * r0
  let (d1_3, cd) := bvAddC d1_2 t1_1
  let (d2_3, _)  := bvAdcC d2_2 0#64 cd
  let h2_0 := d2_3 &&& 3#64
  let q    := d2_3 >>> 2
  let q4   := d2_3 &&& BitVec.signExtend 64 0xfc#8
  let q5   := q + q4
  let (h0', cf0) := bvAddC d0_1 q5
  let (h1', cf1) := bvAdcC d1_3 0#64 cf0
  let (h2', _)   := bvAdcC h2_0 0#64 cf1
  (h0', h1', h2')

/-- Exact constant-time final reduction mod `2^130 - 5` + add `s` mod `2^128` (`0x103 .. 0x142`). -/
def radix64Finalize (h0 h1 h2 s0 s1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  let g0 := (bvAddC h0 5#64).1
  let c0 := (bvAddC h0 5#64).2
  let g1 := (bvAdcC h1 0#64 c0).1
  let c1 := (bvAdcC h1 0#64 c0).2
  let g2 := (bvAdcC h2 0#64 c1).1
  let useG := g2 >>> 2
  let mask := 0#64 - useG
  let f0 := h0 ^^^ ((g0 ^^^ h0) &&& mask)
  let f1 := h1 ^^^ ((g1 ^^^ h1) &&& mask)
  let t0 := (bvAddC f0 s0).1
  let cs := (bvAddC f0 s0).2
  let t1 := (bvAdcC f1 s1 cs).1
  (t0, t1)

/-- 130-bit natural value represented by 3 radix-2^64 limbs `(h0, h1, h2)`. -/
def limbsVal (h0 h1 h2 : BitVec 64) : Nat :=
  h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat

private theorem bvAddC_nat (a b : BitVec 64) :
    (bvAddC a b).1.toNat + 2 ^ 64 * (if (bvAddC a b).2 then 1 else 0) = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  unfold bvAddC
  simp only [BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat ≥ 2 ^ 64
  · simp [h]; omega
  · simp [h]; omega

private theorem bvAdcC_nat (a b : BitVec 64) (c : Bool) :
    (bvAdcC a b c).1.toNat + 2 ^ 64 * (if (bvAdcC a b c).2 then 1 else 0) =
      a.toNat + b.toNat + (if c then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  cases c with
  | false =>
    unfold bvAdcC
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.add_zero, BitVec.toNat_add]
    by_cases h : a.toNat + b.toNat ≥ 2 ^ 64
    · simp [h]; omega
    · simp [h]; omega
  | true =>
    unfold bvAdcC
    simp only [↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ 64 = 1 := by decide
    rw [h1]
    by_cases h : a.toNat + b.toNat + 1 ≥ 2 ^ 64
    · simp [h]; omega
    · simp [h]; omega

private theorem mul64_nat (a b : BitVec 64) :
    (a * b).toNat + 2 ^ 64 * (mulHi64 a b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have hdiv : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  unfold mulHi64
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]
  exact Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 64)

private theorem mulHi64_lt_bound (a b : BitVec 64) (B : Nat) (hb : b.toNat < B) :
    (mulHi64 a b).toNat < B := by
  have ha := a.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * B := Nat.mul_lt_mul'' ha hb
  have hprod2 : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha b.isLt
  have hdiv1 : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod2
  have hdiv2 : (a.toNat * b.toNat) / 2 ^ 64 < B := Nat.div_lt_of_lt_mul hprod
  unfold mulHi64
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv1]
  exact hdiv2

private theorem bvAnd3_nat (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := by
  have h3 : (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 := by decide
  rw [BitVec.toNat_and, h3, Nat.and_two_pow_sub_one_eq_mod]

private theorem bvShr2_nat (x : BitVec 64) : (x >>> 2).toNat = x.toNat / 4 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bvAndNeg4_nat (x : BitVec 64) :
    (x &&& BitVec.signExtend 64 0xfc#8).toNat = 4 * (x.toNat / 4) := by
  have hse : BitVec.signExtend 64 0xfc#8 = 0xfffffffffffffffc#64 := rfl
  rw [hse]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and]
  have hmul4 : 4 * (x.toNat / 4) = (x.toNat / 4) <<< 2 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [hmul4, Nat.testBit_shiftLeft]
  by_cases hi2 : i < 2
  · have hge : ¬(2 ≤ i) := by omega
    have hm : (0xfffffffffffffffc#64 : BitVec 64).getLsbD i = false := by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    simp [hge, hm]
  · by_cases hi64 : i < 64
    · have hge : 2 ≤ i := by omega
      have hm : (0xfffffffffffffffc#64 : BitVec 64).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]
        have htb : (0xfffffffffffffffc : Nat).testBit i = true := by
          have hsh : (0xfffffffffffffffc : Nat) = (2 ^ 62 - 1) <<< 2 := by decide
          rw [hsh, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
          simp [hge, show i - 2 < 62 by omega]
        simp [hi64, htb]
      simp only [hge, decide_true, Bool.true_and, hm, Bool.and_true]
      rw [← Nat.shiftRight_eq_div_pow (m := x.toNat) (n := 2), Nat.testBit_shiftRight,
          BitVec.testBit_toNat, show 2 + (i - 2) = i by omega]
    · have hge1 : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (by omega)
      have hge2 : (x.toNat / 4).testBit (i - 2) = false := by
        apply Nat.testBit_lt_two_pow
        have := x.isLt
        have hpow : 2 ^ 62 ≤ 2 ^ (i - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge1, hge2]

private theorem bvAdcC_nc (a b : BitVec 64) (c : Bool)
    (hlt : a.toNat + b.toNat + (if c then 1 else 0) < 2 ^ 64) :
    (bvAdcC a b c).2 = false ∧ (bvAdcC a b c).1.toNat = a.toNat + b.toNat + (if c then 1 else 0) := by
  have h := bvAdcC_nat a b c
  have hnc : (bvAdcC a b c).2 = false := by
    unfold bvAdcC
    simp only [decide_eq_false_iff_not]
    omega
  rw [hnc] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h
  exact ⟨hnc, h⟩

/-- **Theorem (`radix64AddBlock_sound`)**:
Exact 130-bit unsigned addition of accumulator `(h0, h1, h2)` (`h2 ≤ 4`) and message block
`(m0, m1, hibit)` (`hibit ≤ 1`) produces `h2' ≤ 6` with ZERO overflow. -/
theorem radix64AddBlock_sound (h0 h1 h2 m0 m1 hibit : BitVec 64)
    (hh2 : h2.toNat ≤ 4) (hhib : hibit.toNat ≤ 1) :
    let (a0, a1, a2) := radix64AddBlock h0 h1 h2 m0 m1 hibit
    a2.toNat ≤ 6 ∧
    limbsVal a0 a1 a2 = limbsVal h0 h1 h2 + limbsVal m0 m1 hibit := by
  dsimp only [radix64AddBlock, limbsVal]
  have hadd0 := bvAddC_nat h0 m0
  have hadd1 := bvAdcC_nat h1 m1 (bvAddC h0 m0).2
  have hadd2 := (bvAdcC_nc h2 hibit (bvAdcC h1 m1 (bvAddC h0 m0).2).2 (by
    cases (bvAdcC h1 m1 (bvAddC h0 m0).2).2 <;> simp <;> omega)).2
  constructor <;> omega

private theorem radix64_nat_mod_equiv
    (h0 h1 h2 r0 r1 s1 d0_1 d1_1 t1_1 d2_1 d1_3 d2_3 h0' h1' h2' : Nat)
    (hr1_4 : r1 % 4 = 0)
    (hs1 : s1 = 5 * (r1 / 4))
    (h1_sum : d0_1 + 2 ^ 64 * d1_1 = h0 * r0 + h1 * s1)
    (h2_sum : t1_1 + 2 ^ 64 * d2_1 = h0 * r1 + h1 * r0)
    (h3_sum : d1_3 + 2 ^ 64 * d2_3 = (d1_1 + h2 * s1) + t1_1 + 2 ^ 64 * (d2_1 + h2 * r0))
    (hH' : h0' + 2 ^ 64 * h1' + 2 ^ 128 * h2' =
      d0_1 + 5 * (d2_3 / 4) + 2 ^ 64 * d1_3 + 2 ^ 128 * (d2_3 % 4)) :
    (h0' + 2 ^ 64 * h1' + 2 ^ 128 * h2') % poly1305Prime =
      ((h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2) * (r0 + 2 ^ 64 * r1)) % poly1305Prime := by
  have hP : poly1305Prime = 2 ^ 130 - 5 := rfl
  have hD_eq : d0_1 + 2 ^ 64 * d1_3 + 2 ^ 128 * d2_3 =
      h0 * r0 + h1 * s1 + 2 ^ 64 * (h0 * r1 + h1 * r0 + h2 * s1) + 2 ^ 128 * (h2 * r0) := by
    omega
  have hFold_eq : d0_1 + 2 ^ 64 * d1_3 + 2 ^ 128 * d2_3 =
      (h0' + 2 ^ 64 * h1' + 2 ^ 128 * h2') + poly1305Prime * (d2_3 / 4) := by
    rw [hH', hP]
    have h2130 : (2 ^ 130 - 5) * (d2_3 / 4) + 5 * (d2_3 / 4) = 2 ^ 130 * (d2_3 / 4) := by
      have hmul := Nat.add_mul (2 ^ 130 - 5) 5 (d2_3 / 4)
      have hsub : 2 ^ 130 - 5 + 5 = 2 ^ 130 := by decide
      rw [hsub] at hmul; exact hmul.symm
    have h128 : 2 ^ 128 * (4 * (d2_3 / 4)) = 2 ^ 130 * (d2_3 / 4) := by omega
    omega
  have hHR_eq : (h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2) * (r0 + 2 ^ 64 * r1) =
      (d0_1 + 2 ^ 64 * d1_3 + 2 ^ 128 * d2_3) +
      poly1305Prime * (h1 * (r1 / 4) + 2 ^ 64 * (h2 * (r1 / 4))) := by
    let k := r1 / 4
    have hr1_eq : r1 = 4 * k := by omega
    have hs1_eq : s1 = 5 * k := hs1
    have hPk : poly1305Prime * k + 5 * k = 2 ^ 130 * k := by
      rw [hP]
      have hmul := Nat.add_mul (2 ^ 130 - 5) 5 k
      have hsub : 2 ^ 130 - 5 + 5 = 2 ^ 130 := by decide
      rw [hsub] at hmul; exact hmul.symm
    have hTerm1 : 2 ^ 128 * (h1 * r1) = h1 * s1 + poly1305Prime * (h1 * k) := by
      rw [hr1_eq, hs1_eq]
      have h1_2130 : 2 ^ 128 * (h1 * (4 * k)) = h1 * (2 ^ 130 * k) := by
        have hpow : 2 ^ 128 * 4 = 2 ^ 130 := by decide
        calc 2 ^ 128 * (h1 * (4 * k))
            = h1 * ((2 ^ 128 * 4) * k) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ = h1 * (2 ^ 130 * k) := by rw [hpow]
      rw [h1_2130, ← hPk, Nat.mul_add, Nat.mul_left_comm h1 poly1305Prime k]
      omega
    have hTerm2 : 2 ^ 192 * (h2 * r1) = 2 ^ 64 * (h2 * s1) + poly1305Prime * (2 ^ 64 * (h2 * k)) := by
      rw [hr1_eq, hs1_eq]
      have h2192 : 2 ^ 192 * (h2 * (4 * k)) = 2 ^ 64 * (h2 * (2 ^ 130 * k)) := by
        have hpow : 2 ^ 192 * 4 = 2 ^ 64 * 2 ^ 130 := by decide
        calc 2 ^ 192 * (h2 * (4 * k))
            = h2 * ((2 ^ 192 * 4) * k) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ = h2 * ((2 ^ 64 * 2 ^ 130) * k) := by rw [hpow]
          _ = 2 ^ 64 * (h2 * (2 ^ 130 * k)) := by rw [Nat.mul_assoc (2 ^ 64), Nat.mul_left_comm h2 (2 ^ 64)]
      rw [h2192, ← hPk, Nat.mul_add, Nat.mul_add]
      have h2a : 2 ^ 64 * (h2 * (poly1305Prime * k)) = poly1305Prime * (2 ^ 64 * (h2 * k)) := by
        rw [Nat.mul_left_comm h2 poly1305Prime, Nat.mul_left_comm (2 ^ 64) poly1305Prime]
      rw [h2a]; omega
    have hExp : (h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2) * (r0 + 2 ^ 64 * r1) =
        h0 * r0 + 2 ^ 64 * (h0 * r1 + h1 * r0) + 2 ^ 128 * (h1 * r1) +
        2 ^ 128 * (h2 * r0) + 2 ^ 192 * (h2 * r1) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h64_64 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
      have h128_64 : 2 ^ 128 * 2 ^ 64 = 2 ^ 192 := by decide
      have a1 : h0 * (2 ^ 64 * r1) = 2 ^ 64 * (h0 * r1) := by rw [Nat.mul_left_comm]
      have a2 : 2 ^ 64 * h1 * r0 = 2 ^ 64 * (h1 * r0) := by rw [Nat.mul_assoc]
      have a3 : 2 ^ 64 * h1 * (2 ^ 64 * r1) = 2 ^ 128 * (h1 * r1) := by
        calc 2 ^ 64 * h1 * (2 ^ 64 * r1)
            = (2 ^ 64 * 2 ^ 64) * (h1 * r1) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm h1 (2 ^ 64), ← Nat.mul_assoc]
          _ = 2 ^ 128 * (h1 * r1) := by rw [h64_64]
      have a4 : 2 ^ 128 * h2 * r0 = 2 ^ 128 * (h2 * r0) := by rw [Nat.mul_assoc]
      have a5 : 2 ^ 128 * h2 * (2 ^ 64 * r1) = 2 ^ 192 * (h2 * r1) := by
        calc 2 ^ 128 * h2 * (2 ^ 64 * r1)
            = (2 ^ 128 * 2 ^ 64) * (h2 * r1) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm h2 (2 ^ 64), ← Nat.mul_assoc]
          _ = 2 ^ 192 * (h2 * r1) := by rw [h128_64]
      rw [a1, a2, a3, a4, a5, Nat.mul_add (2 ^ 64)]; omega
    rw [hExp, hTerm1, hTerm2, hD_eq]; dsimp only [k]; simp only [Nat.mul_add]; omega
  have hFinal : (h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2) * (r0 + 2 ^ 64 * r1) =
      (h0' + 2 ^ 64 * h1' + 2 ^ 128 * h2') +
      poly1305Prime * (d2_3 / 4 + (h1 * (r1 / 4) + 2 ^ 64 * (h2 * (r1 / 4)))) := by
    rw [hHR_eq, hFold_eq]; simp only [Nat.mul_add]; omega
  rw [hFinal, Nat.add_mul_mod_self_left]

/-- **Theorem (`radix64MulReduce_sound`)**:
Exact radix-2^64 modular multiplication & carry fold modulo `poly1305Prime = 2^130 - 5`:
preserves `h2' ≤ 4` and proves `(H' % P) = ((H * R) % P)` for ALL inputs with `h2 ≤ 6`
and clamped `(r0, r1, s1)` (pure `Nat` arithmetic, ZERO `bv_decide`, ZERO `sorry`). -/
theorem radix64MulReduce_sound (r0 r1 s1 h0 h1 h2 : BitVec 64)
    (hh2 : h2.toNat ≤ 6)
    (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60)
    (hr1_4 : r1.toNat % 4 = 0)
    (hs1 : s1.toNat = 5 * (r1.toNat / 4)) :
    let (h0', h1', h2') := radix64MulReduce r0 r1 s1 h0 h1 h2
    h2'.toNat ≤ 4 ∧
    limbsVal h0' h1' h2' % poly1305Prime =
      (limbsVal h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat)) % poly1305Prime := by
  dsimp only [radix64MulReduce]
  have hs1_lt : s1.toNat < 5 * 2 ^ 58 := by omega
  have hm0 := mul64_nat h0 r0
  have hm1 := mul64_nat h0 r1
  have hm2 := mul64_nat h1 s1
  have hm3 := mul64_nat h1 r0
  have hhi0 : (mulHi64 h0 r0).toNat < 2 ^ 60 := mulHi64_lt_bound h0 r0 (2 ^ 60) hr0
  have hhi1 : (mulHi64 h0 r1).toNat < 2 ^ 60 := mulHi64_lt_bound h0 r1 (2 ^ 60) hr1
  have hhi2 : (mulHi64 h1 s1).toNat < 5 * 2 ^ 58 := mulHi64_lt_bound h1 s1 (5 * 2 ^ 58) hs1_lt
  have hhi3 : (mulHi64 h1 r0).toNat < 2 ^ 60 := mulHi64_lt_bound h1 r0 (2 ^ 60) hr0
  have ha0 := bvAddC_nat (h0 * r0) (h1 * s1)
  have ha1 := (bvAdcC_nc (mulHi64 h0 r0) (mulHi64 h1 s1) (bvAddC (h0 * r0) (h1 * s1)).2 (by
    cases (bvAddC (h0 * r0) (h1 * s1)).2 <;> simp <;> omega)).2
  have hb0 := bvAddC_nat (h0 * r1) (h1 * r0)
  have hb1 := (bvAdcC_nc (mulHi64 h0 r1) (mulHi64 h1 r0) (bvAddC (h0 * r1) (h1 * r0)).2 (by
    cases (bvAddC (h0 * r1) (h1 * r0)).2 <;> simp <;> omega)).2
  have hh2s1_lt : h2.toNat * s1.toNat < 30 * 2 ^ 58 := by
    have : h2.toNat * s1.toNat ≤ 6 * (5 * 2 ^ 58 - 1) := Nat.mul_le_mul hh2 (by omega); omega
  have hh2r0_lt : h2.toNat * r0.toNat < 6 * 2 ^ 60 := by
    have : h2.toNat * r0.toNat ≤ 6 * (2 ^ 60 - 1) := Nat.mul_le_mul hh2 (by omega); omega
  have hh2s1 : (h2 * s1).toNat = h2.toNat * s1.toNat := by
    rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hh2r0 : (h2 * r0).toNat = h2.toNat * r0.toNat := by
    rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  let d0_1 := (bvAddC (h0 * r0) (h1 * s1)).1
  let d1_1 := (bvAdcC (mulHi64 h0 r0) (mulHi64 h1 s1) (bvAddC (h0 * r0) (h1 * s1)).2).1
  let t1_1 := (bvAddC (h0 * r1) (h1 * r0)).1
  let d2_1 := (bvAdcC (mulHi64 h0 r1) (mulHi64 h1 r0) (bvAddC (h0 * r1) (h1 * r0)).2).1
  have hd1_1_lt : d1_1.toNat < 2 ^ 60 + 5 * 2 ^ 58 + 1 := by
    change (bvAdcC (mulHi64 h0 r0) (mulHi64 h1 s1) (bvAddC (h0 * r0) (h1 * s1)).2).1.toNat < _
    rw [ha1]; cases (bvAddC (h0 * r0) (h1 * s1)).2 <;> simp <;> omega
  have hd2_1_lt : d2_1.toNat < 2 * 2 ^ 60 + 1 := by
    change (bvAdcC (mulHi64 h0 r1) (mulHi64 h1 r0) (bvAddC (h0 * r1) (h1 * r0)).2).1.toNat < _
    rw [hb1]; cases (bvAddC (h0 * r1) (h1 * r0)).2 <;> simp <;> omega
  have hd1_2 : (d1_1 + h2 * s1).toNat = d1_1.toNat + h2.toNat * s1.toNat := by
    rw [BitVec.toNat_add, hh2s1]; exact Nat.mod_eq_of_lt (by omega)
  have hd2_2 : (d2_1 + h2 * r0).toNat = d2_1.toNat + h2.toNat * r0.toNat := by
    rw [BitVec.toNat_add, hh2r0]; exact Nat.mod_eq_of_lt (by omega)
  have hc0 := bvAddC_nat (d1_1 + h2 * s1) t1_1
  have h0_nat : (0#64 : BitVec 64).toNat = 0 := rfl
  have hc1 := (bvAdcC_nc (d2_1 + h2 * r0) 0#64 (bvAddC (d1_1 + h2 * s1) t1_1).2 (by
    rw [hd2_2, h0_nat]; cases (bvAddC (d1_1 + h2 * s1) t1_1).2 <;> simp <;> omega)).2
  let d1_3 := (bvAddC (d1_1 + h2 * s1) t1_1).1
  let d2_3 := (bvAdcC (d2_1 + h2 * r0) 0#64 (bvAddC (d1_1 + h2 * s1) t1_1).2).1
  have hd2_3_lt : d2_3.toNat < 8 * 2 ^ 60 + 2 := by
    change (bvAdcC (d2_1 + h2 * r0) 0#64 (bvAddC (d1_1 + h2 * s1) t1_1).2).1.toNat < _
    rw [hc1, hd2_2, h0_nat]; cases (bvAddC (d1_1 + h2 * s1) t1_1).2 <;> simp <;> omega
  have hh2_0 : (d2_3 &&& 3#64).toNat = d2_3.toNat % 4 := bvAnd3_nat d2_3
  have hq : (d2_3 >>> 2).toNat = d2_3.toNat / 4 := bvShr2_nat d2_3
  have hq4 : (d2_3 &&& BitVec.signExtend 64 0xfc#8).toNat = 4 * (d2_3.toNat / 4) := bvAndNeg4_nat d2_3
  have hq5 : ((d2_3 >>> 2) + (d2_3 &&& BitVec.signExtend 64 0xfc#8)).toNat = 5 * (d2_3.toNat / 4) := by
    rw [BitVec.toNat_add, hq, hq4]
    have hlt : d2_3.toNat / 4 + 4 * (d2_3.toNat / 4) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  let q5 := (d2_3 >>> 2) + (d2_3 &&& BitVec.signExtend 64 0xfc#8)
  have hf0 := bvAddC_nat d0_1 q5
  have hf1 := bvAdcC_nat d1_3 0#64 (bvAddC d0_1 q5).2
  have hf2 := (bvAdcC_nc (d2_3 &&& 3#64) 0#64 (bvAdcC d1_3 0#64 (bvAddC d0_1 q5).2).2 (by
    rw [hh2_0, h0_nat]; cases (bvAdcC d1_3 0#64 (bvAddC d0_1 q5).2).2 <;> simp <;> omega)).2
  let h0' := (bvAddC d0_1 q5).1
  let h1' := (bvAdcC d1_3 0#64 (bvAddC d0_1 q5).2).1
  let h2' := (bvAdcC (d2_3 &&& 3#64) 0#64 (bvAdcC d1_3 0#64 (bvAddC d0_1 q5).2).2).1
  constructor
  · change (bvAdcC (d2_3 &&& 3#64) 0#64 (bvAdcC d1_3 0#64 (bvAddC d0_1 q5).2).2).1.toNat ≤ 4
    rw [hf2, hh2_0, h0_nat]
    cases (bvAdcC d1_3 0#64 (bvAddC d0_1 q5).2).2 <;> simp <;> omega
  · unfold limbsVal
    exact radix64_nat_mod_equiv h0.toNat h1.toNat h2.toNat r0.toNat r1.toNat s1.toNat
      d0_1.toNat d1_1.toNat t1_1.toNat d2_1.toNat d1_3.toNat d2_3.toNat h0'.toNat h1'.toNat h2'.toNat
      hr1_4 hs1
      (by have : d0_1.toNat + 2 ^ 64 * d1_1.toNat = (h0 * r0).toNat + (h1 * s1).toNat + 2 ^ 64 * ((mulHi64 h0 r0).toNat + (mulHi64 h1 s1).toNat) := by
            change (bvAddC (h0 * r0) (h1 * s1)).1.toNat + 2 ^ 64 * (bvAdcC (mulHi64 h0 r0) (mulHi64 h1 s1) (bvAddC (h0 * r0) (h1 * s1)).2).1.toNat = _
            rw [ha1]; omega
          omega)
      (by have : t1_1.toNat + 2 ^ 64 * d2_1.toNat = (h0 * r1).toNat + (h1 * r0).toNat + 2 ^ 64 * ((mulHi64 h0 r1).toNat + (mulHi64 h1 r0).toNat) := by
            change (bvAddC (h0 * r1) (h1 * r0)).1.toNat + 2 ^ 64 * (bvAdcC (mulHi64 h0 r1) (mulHi64 h1 r0) (bvAddC (h0 * r1) (h1 * r0)).2).1.toNat = _
            rw [hb1]; omega
          omega)
      (by change (bvAddC (d1_1 + h2 * s1) t1_1).1.toNat + 2 ^ 64 * (bvAdcC (d2_1 + h2 * r0) 0#64 (bvAddC (d1_1 + h2 * s1) t1_1).2).1.toNat = _
          rw [hc1, hd2_2, h0_nat]; rw [hd1_2] at hc0; omega)
      (by change (bvAddC d0_1 q5).1.toNat + 2 ^ 64 * (bvAdcC d1_3 0#64 (bvAddC d0_1 q5).2).1.toNat +
            2 ^ 128 * (bvAdcC (d2_3 &&& 3#64) 0#64 (bvAdcC d1_3 0#64 (bvAddC d0_1 q5).2).2).1.toNat = _
          rw [hf2, hh2_0, h0_nat]; rw [h0_nat] at hf1; rw [hq5] at hf0; omega)

/-- **Theorem (`radix64Finalize_sound`)**:
Exact constant-time final reduction modulo `2^130 - 5` and addition of `s = s0 + 2^64 * s1`
modulo `2^128` for ANY `(h0, h1, h2)` with `h2 ≤ 4` (pure `Nat` arithmetic, ZERO `bv_decide`). -/
theorem radix64Finalize_sound (h0 h1 h2 s0 s1 : BitVec 64) (hh2 : h2.toNat ≤ 4) :
    let (t0, t1) := radix64Finalize h0 h1 h2 s0 s1
    t0.toNat + 2 ^ 64 * t1.toNat =
      (limbsVal h0 h1 h2 % poly1305Prime + (s0.toNat + 2 ^ 64 * s1.toNat)) % 2 ^ 128 := by
  dsimp only [radix64Finalize]
  have h0_0 : (0#64 : BitVec 64).toNat = 0 := rfl
  have h5_5 : (5#64 : BitVec 64).toNat = 5 := rfl
  have hg0 := bvAddC_nat h0 5#64
  have hg1 := bvAdcC_nat h1 0#64 (bvAddC h0 5#64).2
  have hg2 := (bvAdcC_nc h2 0#64 (bvAdcC h1 0#64 (bvAddC h0 5#64).2).2 (by
    rw [h0_0]; cases (bvAdcC h1 0#64 (bvAddC h0 5#64).2).2 <;> simp <;> omega)).2
  let g0 := (bvAddC h0 5#64).1
  let g1 := (bvAdcC h1 0#64 (bvAddC h0 5#64).2).1
  let g2 := (bvAdcC h2 0#64 (bvAdcC h1 0#64 (bvAddC h0 5#64).2).2).1
  have hg2_le5 : g2.toNat ≤ 5 := by
    change (bvAdcC h2 0#64 (bvAdcC h1 0#64 (bvAddC h0 5#64).2).2).1.toNat ≤ 5
    rw [hg2, h0_0]; cases (bvAdcC h1 0#64 (bvAddC h0 5#64).2).2 <;> simp <;> omega
  have hG_eq : limbsVal g0 g1 g2 = limbsVal h0 h1 h2 + 5 := by
    unfold limbsVal
    change (bvAddC h0 5#64).1.toNat + 2 ^ 64 * (bvAdcC h1 0#64 (bvAddC h0 5#64).2).1.toNat +
      2 ^ 128 * (bvAdcC h2 0#64 (bvAdcC h1 0#64 (bvAddC h0 5#64).2).2).1.toNat = _
    rw [h5_5] at hg0; rw [h0_0] at hg1 hg2; rw [hg2]; omega
  have hP : poly1305Prime = 2 ^ 130 - 5 := rfl
  have hH_lt_2P : limbsVal h0 h1 h2 < 2 * poly1305Prime := by
    unfold limbsVal; rw [hP]
    have := h0.isLt; have := h1.isLt; omega
  have huseG_nat : (g2 >>> 2).toNat = g2.toNat / 4 := bvShr2_nat g2
  -- Select (f0, f1) matches (H % P) % 2^128 in both cases (g2 < 4 vs 4 <= g2 <= 5)
  have hSel :
      let f0 := h0 ^^^ ((g0 ^^^ h0) &&& (0#64 - (g2 >>> 2)))
      let f1 := h1 ^^^ ((g1 ^^^ h1) &&& (0#64 - (g2 >>> 2)))
      f0.toNat + 2 ^ 64 * f1.toNat = (limbsVal h0 h1 h2 % poly1305Prime) % 2 ^ 128 := by
    dsimp only
    by_cases hlt4 : g2.toNat < 4
    · have huse0 : (g2 >>> 2) = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [huseG_nat]; simp; omega
      rw [huse0, show (0#64 : BitVec 64) - 0#64 = 0#64 from rfl]
      simp only [BitVec.and_zero, BitVec.xor_zero]
      have hH_lt_P : limbsVal h0 h1 h2 < poly1305Prime := by
        have := g0.isLt; have := g1.isLt
        have hG_nat : g0.toNat + 2 ^ 64 * g1.toNat + 2 ^ 128 * g2.toNat = limbsVal h0 h1 h2 + 5 := hG_eq
        rw [hP]; omega
      rw [Nat.mod_eq_of_lt hH_lt_P]
      unfold limbsVal
      have := h0.isLt; have := h1.isLt
      have hmul : 2 ^ 128 * h2.toNat = h2.toNat * 2 ^ 128 := Nat.mul_comm _ _
      rw [hmul, Nat.add_mul_mod_self_right]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · have huse1 : (g2 >>> 2) = 1#64 := by
        apply BitVec.eq_of_toNat_eq; rw [huseG_nat]; simp; omega
      have hmask : (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 := rfl
      rw [huse1, hmask, BitVec.and_allOnes, BitVec.and_allOnes]
      have hxor_cancel : ∀ a b : BitVec 64, a ^^^ (b ^^^ a) = b := fun a b => by
        rw [BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      rw [hxor_cancel h0 g0, hxor_cancel h1 g1]
      have hH_ge_P : poly1305Prime ≤ limbsVal h0 h1 h2 := by
        have hG_nat : g0.toNat + 2 ^ 64 * g1.toNat + 2 ^ 128 * g2.toNat = limbsVal h0 h1 h2 + 5 := hG_eq
        rw [hP]; omega
      have hMod : limbsVal h0 h1 h2 % poly1305Prime = limbsVal h0 h1 h2 - poly1305Prime := by
        have hsub : limbsVal h0 h1 h2 - poly1305Prime < poly1305Prime := by omega
        have hre : limbsVal h0 h1 h2 = (limbsVal h0 h1 h2 - poly1305Prime) + poly1305Prime := by omega
        calc limbsVal h0 h1 h2 % poly1305Prime
            = ((limbsVal h0 h1 h2 - poly1305Prime) + poly1305Prime) % poly1305Prime := by rw [← hre]
          _ = (limbsVal h0 h1 h2 - poly1305Prime) % poly1305Prime := Nat.add_mod_right _ _
          _ = limbsVal h0 h1 h2 - poly1305Prime := Nat.mod_eq_of_lt hsub
      rw [hMod]
      have hsub_eq : limbsVal h0 h1 h2 - poly1305Prime =
          g0.toNat + 2 ^ 64 * g1.toNat + (g2.toNat - 4) * 2 ^ 128 := by
        have hG_nat : g0.toNat + 2 ^ 64 * g1.toNat + 2 ^ 128 * g2.toNat = limbsVal h0 h1 h2 + 5 := hG_eq
        rw [hP]; omega
      rw [hsub_eq, Nat.add_mul_mod_self_right]
      have := g0.isLt; have := g1.isLt
      exact (Nat.mod_eq_of_lt (by omega)).symm
  dsimp only at hSel
  let f0 := h0 ^^^ ((g0 ^^^ h0) &&& (0#64 - (g2 >>> 2)))
  let f1 := h1 ^^^ ((g1 ^^^ h1) &&& (0#64 - (g2 >>> 2)))
  have ht0 := bvAddC_nat f0 s0
  have ht1 := bvAdcC_nat f1 s1 (bvAddC f0 s0).2
  let t0 := (bvAddC f0 s0).1
  let t1 := (bvAdcC f1 s1 (bvAddC f0 s0).2).1
  have htot : t0.toNat + 2 ^ 64 * t1.toNat =
      (f0.toNat + 2 ^ 64 * f1.toNat + (s0.toNat + 2 ^ 64 * s1.toNat)) % 2 ^ 128 := by
    have hlt128 : t0.toNat + 2 ^ 64 * t1.toNat < 2 ^ 128 := by
      have := t0.isLt; have := t1.isLt; omega
    have hsum : f0.toNat + 2 ^ 64 * f1.toNat + (s0.toNat + 2 ^ 64 * s1.toNat) =
        (t0.toNat + 2 ^ 64 * t1.toNat) +
        (if (bvAdcC f1 s1 (bvAddC f0 s0).2).2 then 1 else 0) * 2 ^ 128 := by
      dsimp only [t0, t1]; omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt128]
  rw [htot, hSel, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### Memory <-> RFC 8439 Byte-List Bridges -/

private theorem readMemBytesAux_len (mem : Mem) (base : BitVec 64) (off n : Nat) :
    (readMemBytesAux mem base off n).length = n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih => simp [readMemBytesAux, ih]

private theorem readMemBytes_len (mem : Mem) (base : BitVec 64) (n : Nat) :
    (readMemBytes mem base n).length = n :=
  readMemBytesAux_len mem base 0 n

private theorem readMemBytesAux_append (mem : Mem) (base : BitVec 64) (off a b : Nat) :
    readMemBytesAux mem base off (a + b) =
      readMemBytesAux mem base off a ++ readMemBytesAux mem base (off + a) b := by
  induction a generalizing off with
  | zero => simp [readMemBytesAux]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [readMemBytesAux, List.cons_append]
    congr 1
    rw [ih (off + 1), show off + 1 + k = off + (k + 1) by omega]

private theorem readMemBytesAux_shift (mem : Mem) (base : BitVec 64) (off k n : Nat) :
    readMemBytesAux mem (base + BitVec.ofNat 64 k) off n =
      readMemBytesAux mem base (k + off) n := by
  induction n generalizing off with
  | zero => rfl
  | succ m ih =>
    simp only [readMemBytesAux]
    have haddr : (base + BitVec.ofNat 64 k) + BitVec.ofNat 64 off =
        base + BitVec.ofNat 64 (k + off) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [haddr, ih (off + 1), show k + (off + 1) = k + off + 1 by omega]

private theorem leBytesToNat_append (xs ys : List Nat) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + (leBytesToNat ys <<< (8 * xs.length)) := by
  induction xs with
  | nil => simp [leBytesToNat]
  | cons b bs ih =>
    simp only [List.cons_append, leBytesToNat, List.length_cons, ih]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]
    have hpow : 2 ^ (8 * bs.length) * 2 ^ 8 = 2 ^ (8 * (bs.length + 1)) := by
      rw [← Nat.pow_add, show 8 * bs.length + 8 = 8 * (bs.length + 1) by omega]
    rw [hpow]; omega

private theorem nat_testBit_add_mul_pow (a b k i : Nat) (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, show i + (k - i) = k by omega]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [hsplit, Nat.mul_comm (2 ^ i), ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
    have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [← Nat.pow_succ']
      exact congrArg (2 ^ ·) (show k - i = (k - i - 1) + 1 by omega)
    rw [hdiv, h2, ← Nat.mul_assoc]
    have heven : (a / 2 ^ i + b * 2 * 2 ^ (k - i - 1)) % 2 = (a / 2 ^ i) % 2 := by
      have : b * 2 * 2 ^ (k - i - 1) = 2 * (b * 2 ^ (k - i - 1)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm]
      rw [this, Nat.add_mul_mod_self_left]
    have hband : ∀ n : Nat, (1 &&& n) = n % 2 := fun n => by
      rw [Nat.and_comm, Nat.and_one_is_mod]
    rw [hband, hband, heven]
  · simp only [hi, ↓reduceIte]
    have hsplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, show k + (i - k) = i by omega]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private theorem nat_or_mul_pow_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, nat_testBit_add_mul_pow a b k i ha,
      show b * 2 ^ k = b <<< k from (Nat.shiftLeft_eq b k).symm, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · simp [hi, show ¬(k ≤ i) by omega]
  · have hge : k ≤ i := by omega
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
    simp [hi, hge, ha0]

private theorem readU64_eq_leBytesToNat_8 (mem : Mem) (addr : BitVec 64) :
    (readU64 mem addr).toNat = leBytesToNat (readMemBytes mem addr 8) := by
  have hsh_nat : ∀ (x : UInt8) (k : Nat), k < 8 →
      (BitVec.zeroExtend 64 x.toBitVec <<< BitVec.ofNat 64 (8 * k)).toNat =
        x.toNat * 2 ^ (8 * k) := by
    intro x k hk
    have hx : x.toNat < 256 := x.toBitVec.isLt
    have hpow : 256 * 2 ^ (8 * k) ≤ 2 ^ 64 := by
      have : 256 * 2 ^ (8 * k) = 2 ^ (8 * k + 8) := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.mul_comm, ← Nat.pow_add]
      rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : x.toNat * 2 ^ (8 * k) < 2 ^ 64 := by
      have : x.toNat * 2 ^ (8 * k) < 256 * 2 ^ (8 * k) :=
        Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by omega))
      omega
    have hze : (BitVec.zeroExtend 64 x.toBitVec).toNat = x.toNat := by
      simp [BitVec.toNat_setWidth]
    change ((BitVec.zeroExtend 64 x.toBitVec).toNat <<< (BitVec.ofNat 64 (8 * k)).toNat) % 2 ^ 64 = _
    rw [hze, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * k < 2 ^ 64 by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  have hor_step : ∀ (u : BitVec 64) (x : UInt8) (k : Nat), 1 ≤ k → k < 8 →
      u.toNat < 2 ^ (8 * k) →
      (u ||| (BitVec.zeroExtend 64 x.toBitVec <<< BitVec.ofNat 64 (8 * k))).toNat =
        u.toNat + x.toNat * 2 ^ (8 * k) := by
    intro u x k _ hk8 hu
    rw [BitVec.toNat_or, hsh_nat x k hk8, nat_or_mul_pow_eq_add u.toNat x.toNat (8 * k) hu]
  have hb_lt : ∀ a : BitVec 64, (mem a).toNat < 256 := fun a => (mem a).toBitVec.isLt
  have hLhs : (readU64 mem addr).toNat =
      (mem addr).toNat + (mem (addr + 1#64)).toNat * 2 ^ 8 +
      (mem (addr + 2#64)).toNat * 2 ^ 16 + (mem (addr + 3#64)).toNat * 2 ^ 24 +
      (mem (addr + 4#64)).toNat * 2 ^ 32 + (mem (addr + 5#64)).toNat * 2 ^ 40 +
      (mem (addr + 6#64)).toNat * 2 ^ 48 + (mem (addr + 7#64)).toNat * 2 ^ 56 := by
    unfold readU64
    dsimp only
    let b0 := BitVec.zeroExtend 64 (mem addr).toBitVec
    let b1 := BitVec.zeroExtend 64 (mem (addr + 1#64)).toBitVec
    let b2 := BitVec.zeroExtend 64 (mem (addr + 2#64)).toBitVec
    let b3 := BitVec.zeroExtend 64 (mem (addr + 3#64)).toBitVec
    let b4 := BitVec.zeroExtend 64 (mem (addr + 4#64)).toBitVec
    let b5 := BitVec.zeroExtend 64 (mem (addr + 5#64)).toBitVec
    let b6 := BitVec.zeroExtend 64 (mem (addr + 6#64)).toBitVec
    let b7 := BitVec.zeroExtend 64 (mem (addr + 7#64)).toBitVec
    have hb0_nat : b0.toNat = (mem addr).toNat := by simp [b0, BitVec.toNat_setWidth]
    have hb0_lt : b0.toNat < 2 ^ 8 := by rw [hb0_nat]; exact hb_lt addr
    have s1 := hor_step b0 (mem (addr + 1#64)) 1 (by omega) (by omega) hb0_lt
    have lt1 : (b0 ||| b1 <<< 8#64).toNat < 2 ^ 16 := by have := hb_lt (addr + 1#64); rw [s1]; omega
    have s2 := hor_step (b0 ||| b1 <<< 8#64) (mem (addr + 2#64)) 2 (by omega) (by omega) lt1
    have lt2 : (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64).toNat < 2 ^ 24 := by have := hb_lt (addr + 2#64); rw [s2]; omega
    have s3 := hor_step (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64) (mem (addr + 3#64)) 3 (by omega) (by omega) lt2
    have lt3 : (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64 ||| b3 <<< 24#64).toNat < 2 ^ 32 := by have := hb_lt (addr + 3#64); rw [s3]; omega
    have s4 := hor_step (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64 ||| b3 <<< 24#64) (mem (addr + 4#64)) 4 (by omega) (by omega) lt3
    have lt4 : (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64 ||| b3 <<< 24#64 ||| b4 <<< 32#64).toNat < 2 ^ 40 := by have := hb_lt (addr + 4#64); rw [s4]; omega
    have s5 := hor_step (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64 ||| b3 <<< 24#64 ||| b4 <<< 32#64) (mem (addr + 5#64)) 5 (by omega) (by omega) lt4
    have lt5 : (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64 ||| b3 <<< 24#64 ||| b4 <<< 32#64 ||| b5 <<< 40#64).toNat < 2 ^ 48 := by have := hb_lt (addr + 5#64); rw [s5]; omega
    have s6 := hor_step (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64 ||| b3 <<< 24#64 ||| b4 <<< 32#64 ||| b5 <<< 40#64) (mem (addr + 6#64)) 6 (by omega) (by omega) lt5
    have lt6 : (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64 ||| b3 <<< 24#64 ||| b4 <<< 32#64 ||| b5 <<< 40#64 ||| b6 <<< 48#64).toNat < 2 ^ 56 := by have := hb_lt (addr + 6#64); rw [s6]; omega
    have s7 := hor_step (b0 ||| b1 <<< 8#64 ||| b2 <<< 16#64 ||| b3 <<< 24#64 ||| b4 <<< 32#64 ||| b5 <<< 40#64 ||| b6 <<< 48#64) (mem (addr + 7#64)) 7 (by omega) (by omega) lt6
    have e1 : (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) := rfl
    have e2 : (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) := rfl
    have e3 : (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) := rfl
    have e4 : (32#64 : BitVec 64) = BitVec.ofNat 64 (8 * 4) := rfl
    have e5 : (40#64 : BitVec 64) = BitVec.ofNat 64 (8 * 5) := rfl
    have e6 : (48#64 : BitVec 64) = BitVec.ofNat 64 (8 * 6) := rfl
    have e7 : (56#64 : BitVec 64) = BitVec.ofNat 64 (8 * 7) := rfl
    rw [e7, s7, e6, s6, e5, s5, e4, s4, e3, s3, e2, s2, e1, s1, hb0_nat]
  have hRhs : leBytesToNat (readMemBytes mem addr 8) =
      (mem addr).toNat + (mem (addr + 1#64)).toNat * 2 ^ 8 +
      (mem (addr + 2#64)).toNat * 2 ^ 16 + (mem (addr + 3#64)).toNat * 2 ^ 24 +
      (mem (addr + 4#64)).toNat * 2 ^ 32 + (mem (addr + 5#64)).toNat * 2 ^ 40 +
      (mem (addr + 6#64)).toNat * 2 ^ 48 + (mem (addr + 7#64)).toNat * 2 ^ 56 := by
    have hlist : readMemBytes mem addr 8 =
        [(mem addr).toNat, (mem (addr + 1#64)).toNat, (mem (addr + 2#64)).toNat,
         (mem (addr + 3#64)).toNat, (mem (addr + 4#64)).toNat, (mem (addr + 5#64)).toNat,
         (mem (addr + 6#64)).toNat, (mem (addr + 7#64)).toNat] := by
      unfold readMemBytes readMemBytesAux
      rw [BitVec.add_zero]
      rfl
    rw [hlist]
    have hmod : ∀ a : BitVec 64, (mem a).toNat % 256 = (mem a).toNat := fun a => Nat.mod_eq_of_lt (hb_lt a)
    simp only [leBytesToNat, hmod, Nat.shiftLeft_eq]
    omega
  rw [hLhs, hRhs]

private theorem readU64_pair_eq_leBytesToNat_16 (mem : Mem) (addr : BitVec 64) :
    (readU64 mem addr).toNat + 2 ^ 64 * (readU64 mem (addr + 8#64)).toNat =
      leBytesToNat (readMemBytes mem addr 16) := by
  have h16 : readMemBytes mem addr 16 =
      readMemBytes mem addr 8 ++ readMemBytes mem (addr + 8#64) 8 := by
    unfold readMemBytes
    have := readMemBytesAux_append mem addr 0 8 8
    have hsh := readMemBytesAux_shift mem addr 0 8 8
    simpa using this.trans (by rw [← hsh])
  rw [h16, leBytesToNat_append, readMemBytes_len, readU64_eq_leBytesToNat_8,
      readU64_eq_leBytesToNat_8, Nat.shiftLeft_eq]
  omega

private theorem clamp_r_sound (mem : Mem) (ctx : BitVec 64) :
    let r0 := readU64 mem ctx &&& 0x0ffffffc0fffffff#64
    let r1 := readU64 mem (ctx + 8#64) &&& 0x0ffffffc0ffffffc#64
    let s1 := (r1 >>> 2) + r1
    r0.toNat < 2 ^ 60 ∧
    r1.toNat < 2 ^ 60 ∧
    r1.toNat % 4 = 0 ∧
    s1.toNat = 5 * (r1.toNat / 4) ∧
    r0.toNat + 2 ^ 64 * r1.toNat = clampR (leBytesToNat (readMemBytes mem ctx 16)) := by
  dsimp only
  let w0 := readU64 mem ctx
  let w1 := readU64 mem (ctx + 8#64)
  let r0 := w0 &&& 0x0ffffffc0fffffff#64
  let r1 := w1 &&& 0x0ffffffc0ffffffc#64
  have hr0_lt : r0.toNat < 2 ^ 60 := by
    have hle : r0.toNat ≤ (0x0ffffffc0fffffff#64 : BitVec 64).toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    have hconst : (0x0ffffffc0fffffff#64 : BitVec 64).toNat < 2 ^ 60 := by decide
    omega
  have hr1_lt : r1.toNat < 2 ^ 60 := by
    have hle : r1.toNat ≤ (0x0ffffffc0ffffffc#64 : BitVec 64).toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    have hconst : (0x0ffffffc0ffffffc#64 : BitVec 64).toNat < 2 ^ 60 := by decide
    omega
  have hr1_4 : r1.toNat % 4 = 0 := by
    have h0 : r1.toNat.testBit 0 = false := by
      rw [BitVec.testBit_toNat]; simp [r1]
    have h1 : r1.toNat.testBit 1 = false := by
      rw [BitVec.testBit_toNat]; simp [r1]
    rw [Nat.testBit_zero] at h0
    rw [Nat.testBit_succ, Nat.testBit_zero] at h1
    simp only [decide_eq_false_iff_not] at h0 h1
    omega
  have hs1_eq : ((r1 >>> 2) + r1).toNat = 5 * (r1.toNat / 4) := by
    rw [BitVec.toNat_add, bvShr2_nat]
    have hlt : r1.toNat / 4 + r1.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  refine ⟨hr0_lt, hr1_lt, hr1_4, hs1_eq, ?_⟩
  rw [← readU64_pair_eq_leBytesToNat_16]
  unfold clampR
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hsum_tb : ∀ (a b : Nat), a < 2 ^ 64 →
      (a + 2 ^ 64 * b).testBit i = if i < 64 then a.testBit i else b.testBit (i - 64) := by
    intro a b ha
    rw [Nat.mul_comm (2 ^ 64) b]
    exact nat_testBit_add_mul_pow a b 64 i ha
  have hmask_split : poly1305ClampMask =
      (0x0ffffffc0fffffff#64 : BitVec 64).toNat + 2 ^ 64 * (0x0ffffffc0ffffffc#64 : BitVec 64).toNat := by
    decide
  rw [hmask_split, hsum_tb r0.toNat r1.toNat r0.isLt, hsum_tb w0.toNat w1.toNat w0.isLt,
      hsum_tb _ _ (by decide)]
  by_cases hi : i < 64
  · simp [hi, r0, BitVec.toNat_and, Nat.testBit_and]
  · simp [hi, r1, BitVec.toNat_and, Nat.testBit_and]

private theorem writeU64_readMemBytes_8 (mem : Mem) (addr v : BitVec 64) :
    readMemBytes (writeU64 mem addr v) addr 8 = natToLeBytes 8 v.toNat := by
  have hne : ∀ (a b : Nat), a < 8 → b < 8 → a ≠ b →
      (addr + BitVec.ofNat 64 a == addr + BitVec.ofNat 64 b) = false := by
    intro a b ha hb hab
    rw [beq_eq_false_iff_ne]
    intro heq
    have hn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at hn
    have := addr.isLt; omega
  have hextr_nat : ∀ (s : Nat),
      (UInt8.ofBitVec (BitVec.extractLsb' s 8 v)).toNat = (v.toNat / 2 ^ s) % 256 := by
    intro s
    change (BitVec.extractLsb' s 8 v).toNat = (v.toNat / 2 ^ s) % 256
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have hread : ∀ k : Nat, k < 8 →
      (writeU64 mem addr v (addr + BitVec.ofNat 64 k)).toNat = (v.toNat / 2 ^ (8 * k)) % 256 := by
    intro k hk
    unfold writeU64 writeU8Bv writeU8
    have h0 : addr + BitVec.ofNat 64 0 = addr := BitVec.add_zero addr
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hne 0 7 (by omega) (by omega) (by omega), hne 0 6 (by omega) (by omega) (by omega),
          hne 0 5 (by omega) (by omega) (by omega), hne 0 4 (by omega) (by omega) (by omega),
          hne 0 3 (by omega) (by omega) (by omega), hne 0 2 (by omega) (by omega) (by omega),
          hne 0 1 (by omega) (by omega) (by omega), h0, beq_self_eq_true]
      exact hextr_nat 0
    · rw [hne 1 7 (by omega) (by omega) (by omega), hne 1 6 (by omega) (by omega) (by omega),
          hne 1 5 (by omega) (by omega) (by omega), hne 1 4 (by omega) (by omega) (by omega),
          hne 1 3 (by omega) (by omega) (by omega), hne 1 2 (by omega) (by omega) (by omega),
          beq_self_eq_true]
      exact hextr_nat 8
    · rw [hne 2 7 (by omega) (by omega) (by omega), hne 2 6 (by omega) (by omega) (by omega),
          hne 2 5 (by omega) (by omega) (by omega), hne 2 4 (by omega) (by omega) (by omega),
          hne 2 3 (by omega) (by omega) (by omega), beq_self_eq_true]
      exact hextr_nat 16
    · rw [hne 3 7 (by omega) (by omega) (by omega), hne 3 6 (by omega) (by omega) (by omega),
          hne 3 5 (by omega) (by omega) (by omega), hne 3 4 (by omega) (by omega) (by omega),
          beq_self_eq_true]
      exact hextr_nat 24
    · rw [hne 4 7 (by omega) (by omega) (by omega), hne 4 6 (by omega) (by omega) (by omega),
          hne 4 5 (by omega) (by omega) (by omega), beq_self_eq_true]
      exact hextr_nat 32
    · rw [hne 5 7 (by omega) (by omega) (by omega), hne 5 6 (by omega) (by omega) (by omega),
          beq_self_eq_true]
      exact hextr_nat 40
    · rw [hne 6 7 (by omega) (by omega) (by omega), beq_self_eq_true]
      exact hextr_nat 48
    · rw [beq_self_eq_true]
      exact hextr_nat 56
  change [
    (writeU64 mem addr v (addr + BitVec.ofNat 64 0)).toNat,
    (writeU64 mem addr v (addr + BitVec.ofNat 64 1)).toNat,
    (writeU64 mem addr v (addr + BitVec.ofNat 64 2)).toNat,
    (writeU64 mem addr v (addr + BitVec.ofNat 64 3)).toNat,
    (writeU64 mem addr v (addr + BitVec.ofNat 64 4)).toNat,
    (writeU64 mem addr v (addr + BitVec.ofNat 64 5)).toNat,
    (writeU64 mem addr v (addr + BitVec.ofNat 64 6)).toNat,
    (writeU64 mem addr v (addr + BitVec.ofNat 64 7)).toNat
  ] = natToLeBytes 8 v.toNat
  rw [hread 0 (by omega), hread 1 (by omega), hread 2 (by omega), hread 3 (by omega),
      hread 4 (by omega), hread 5 (by omega), hread 6 (by omega), hread 7 (by omega)]
  unfold natToLeBytes
  simp only [Nat.shiftRight_eq_div_pow]
  have hcons : ∀ {a b : Nat} {xs ys : List Nat}, a = b → xs = ys → a :: xs = b :: ys := by
    intro _ _ _ _ h1 h2; rw [h1, h2]
  refine hcons (by omega) (hcons (by omega) (hcons (by omega) (hcons (by omega)
    (hcons (by omega) (hcons (by omega) (hcons (by omega) (hcons (by omega) rfl)))))))

private theorem natToLeBytes_16_eq_pair (t0 t1 : BitVec 64) :
    natToLeBytes 8 t0.toNat ++ natToLeBytes 8 t1.toNat =
      natToLeBytes 16 (t0.toNat + 2 ^ 64 * t1.toNat) := by
  have h0 := t0.isLt; have h1 := t1.isLt
  have hstep : ∀ (n : Nat) (x : Nat),
      natToLeBytes (n + 1) x = (x % 256) :: natToLeBytes n (x / 256) := by
    intro n x; simp [natToLeBytes, Nat.shiftRight_eq_div_pow]
  have haux : ∀ (k : Nat) (a b : Nat), k ≤ 8 → a < 2 ^ (8 * k) →
      natToLeBytes k a ++ natToLeBytes 8 b = natToLeBytes (k + 8) (a + 2 ^ (8 * k) * b) := by
    intro k
    induction k with
    | zero => intro a b _ ha; simp [natToLeBytes]; congr 1; omega
    | succ m ih =>
      intro a b hm ha
      have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega
      have hdiv : (a + 2 ^ (8 * (m + 1)) * b) / 256 = a / 256 + 2 ^ (8 * m) * b := by
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by omega)]
      have hmod : (a + 2 ^ (8 * (m + 1)) * b) % 256 = a % 256 := by
        rw [hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      have ha' : a / 256 < 2 ^ (8 * m) := by rw [hpow] at ha; omega
      rw [hstep m a, show m + 1 + 8 = (m + 8) + 1 by omega, hstep (m + 8), List.cons_append,
          hmod, hdiv, ih (a / 256) b (by omega) ha']
  exact haux 8 t0.toNat t1.toNat (by omega) h0

private theorem natToLeBytes_16_mod (v : Nat) :
    natToLeBytes 16 (v % 2 ^ 128) = natToLeBytes 16 v := by
  have haux : ∀ (k : Nat) (x : Nat),
      natToLeBytes k (x % 2 ^ (8 * k)) = natToLeBytes k x := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro x
      have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, show 8 + 8 * m = 8 * (m + 1) by omega]
      simp only [natToLeBytes, Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 from rfl]
      congr 1
      · rw [hpow, Nat.mod_mul_right_mod]
      · have hdiv : (x % (256 * 2 ^ (8 * m))) / 256 = (x / 256) % 2 ^ (8 * m) := by
          rw [Nat.mod_mul_right_div_self]
        rw [hpow, hdiv, ih (x / 256)]
  exact haux 16 v

private theorem poly1305Blocks_fuel_ge (xs : List Nat) (f1 f2 : Nat)
    (h1 : xs.length < f1) (h2 : xs.length < f2) :
    poly1305Blocks f1 xs = poly1305Blocks f2 xs := by
  induction f1 generalizing xs f2 with
  | zero => omega
  | succ k ih =>
    cases f2 with
    | zero => omega
    | succ m =>
      cases xs with
      | nil => rfl
      | cons b bs =>
        simp only [poly1305Blocks]
        congr 1
        have hdrop : ((b :: bs).drop 16).length < (b :: bs).length := by
          simp; omega
        exact ih ((b :: bs).drop 16) m (by omega) (by omega)

/-! ============================================================================
    SECTION 5: Machine-Code Symbolic Execution, Loop Invariants & Stack/ABI Proof
    ============================================================================ -/

/-- Exact System V AMD64 ABI & memory non-overlap preconditions for `noble_poly1305_mac`:
- `ctx` owns `[ctx, ctx + 128)` (no wraparound)
- `io` owns `[io, io + 1024)` (no wraparound)
- Stack frame owns `[rsp0 - 64, rsp0)` (`48 B` saved callee-saved regs + `16 B` partial-tail
  scratch; plus `8 B` return address = `72 B` total static stack bound)
- `ctx`, `io`, and `[rsp0 - 64, rsp0)` are pairwise disjoint. -/
structure Poly1305AbiPre (ctx io rsp0 : BitVec 64) : Prop where
  ctx_noWrap   : ctx.toNat + 128 < 2 ^ 64
  io_noWrap    : io.toNat + 1024 < 2 ^ 64
  stack_ge     : 64 ≤ rsp0.toNat
  rsp_align    : rsp0.toNat % 16 = 8
  ctx_io_disj  : ctx.toNat + 128 ≤ io.toNat ∨ io.toNat + 1024 ≤ ctx.toNat
  ctx_stk_disj : ctx.toNat + 128 ≤ rsp0.toNat - 64 ∨ rsp0.toNat ≤ ctx.toNat
  io_stk_disj  : io.toNat + 1024 ≤ rsp0.toNat - 64 ∨ rsp0.toNat ≤ io.toNat

/-- System V AMD64 callee-saved GPR + `rsp` preservation predicate. -/
def sysvPreserved (r0 r1 : RegFile) : Prop :=
  r1 .rbx = r0 .rbx ∧ r1 .rbp = r0 .rbp ∧
  r1 .r12 = r0 .r12 ∧ r1 .r13 = r0 .r13 ∧
  r1 .r14 = r0 .r14 ∧ r1 .r15 = r0 .r15 ∧
  r1 .rsp = r0 .rsp

/-- Unified initial memory built from arbitrary heap memory `heapMem0` and arbitrary
(possibly poisoned) caller stack memory `stackMem0` in `[rsp0 - 64, rsp0)`. -/
def mkPolyInitMem (heapMem0 stackMem0 : Mem) (rsp0 : BitVec 64) : Mem :=
  fun a => if inRangeB a (rsp0 - 64#64, 64#64) then stackMem0 a else heapMem0 a

private theorem mkPolyInitMem_outside (heapMem0 stackMem0 : Mem) (rsp0 a : BitVec 64)
    (hnot : ¬inRange a (rsp0 - 64#64, 64#64)) :
    mkPolyInitMem heapMem0 stackMem0 rsp0 a = heapMem0 a := by
  unfold mkPolyInitMem
  have hf : inRangeB a (rsp0 - 64#64, 64#64) = false := by
    cases hb : inRangeB a (rsp0 - 64#64, 64#64)
    · rfl
    · exact absurd hb hnot
  rw [hf]; rfl

private theorem inRange_iff_nat (a base len : BitVec 64)
    (hnoWrap : base.toNat + len.toNat < 2 ^ 64) :
    inRange a (base, len) ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len.toNat := by
  unfold inRange inRangeB
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub]
  have ha := a.isLt; have hb := base.isLt; have hl := len.isLt
  omega

private theorem inAnyRangeSpanB_of_subrange (addr : BitVec 64) (w : Nat)
    (base len : BitVec 64) (ranges : List MemRange)
    (hmem : (base, len) ∈ ranges)
    (hnoWrap : base.toNat + len.toNat < 2 ^ 64)
    (hlo : base.toNat ≤ addr.toNat)
    (hhi : addr.toNat + w ≤ base.toNat + len.toNat) :
    inAnyRangeSpanB addr w ranges = true := by
  have hspan : inRangeSpanB addr w (base, len) = true := by
    unfold inRangeSpanB
    simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have ha := addr.isLt; have hb := base.isLt; have hl := len.isLt
    have hw : w < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hw]
    exact ⟨by omega, by omega⟩
  induction ranges with
  | nil => simp at hmem
  | cons r rs ih =>
    unfold inAnyRangeSpanB
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · rw [hspan]; rfl
    · rw [ih hrest]; exact Bool.or_true _

private theorem addr_sub_toNat (rsp0 : BitVec 64) (k : Nat) (hk : k ≤ rsp0.toNat) :
    (rsp0 - BitVec.ofNat 64 k).toNat = rsp0.toNat - k := by
  have hr := rsp0.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  omega

private theorem addr_add_toNat (base : BitVec 64) (k : Nat) (h : base.toNat + k < 2 ^ 64) :
    (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt h

private theorem writeU64_outside_range (mem : Mem) (addr v a : BitVec 64)
    (hout : ∀ k : Nat, k < 8 → a ≠ addr + BitVec.ofNat 64 k) :
    writeU64 mem addr v a = mem a := by
  have h0 : addr + BitVec.ofNat 64 0 = addr := BitVec.add_zero addr
  have hne : ∀ k : Nat, k < 8 → (a == addr + BitVec.ofNat 64 k) = false := fun k hk =>
    beq_eq_false_iff_ne.mpr (hout k hk)
  have hne0 : (a == addr) = false := by simpa [h0] using hne 0 (by omega)
  unfold writeU64 writeU8Bv writeU8
  rw [hne 7 (by omega), hne 6 (by omega), hne 5 (by omega), hne 4 (by omega),
      hne 3 (by omega), hne 2 (by omega), hne 1 (by omega), hne0]
  rfl

private theorem readU64_congr (m1 m2 : Mem) (addr : BitVec 64)
    (heq : ∀ k : Nat, k < 8 → m1 (addr + BitVec.ofNat 64 k) = m2 (addr + BitVec.ofNat 64 k)) :
    readU64 m1 addr = readU64 m2 addr := by
  have h0 : addr + BitVec.ofNat 64 0 = addr := BitVec.add_zero addr
  unfold readU64
  rw [heq 7 (by omega), heq 6 (by omega), heq 5 (by omega), heq 4 (by omega),
      heq 3 (by omega), heq 2 (by omega), heq 1 (by omega),
      show m1 addr = m2 addr from by simpa [h0] using heq 0 (by omega)]

private theorem readU64_writeU64_eq (mem : Mem) (addr v : BitVec 64) :
    readU64 (writeU64 mem addr v) addr = v := by
  apply BitVec.eq_of_toNat_eq
  rw [readU64_eq_leBytesToNat_8, writeU64_readMemBytes_8]
  have hle : ∀ (n w : Nat), w < 2 ^ (8 * n) → leBytesToNat (natToLeBytes n w) = w := by
    intro n
    induction n with
    | zero => intro w hw; simp [natToLeBytes, leBytesToNat]; omega
    | succ k ih =>
      intro w hw
      simp only [natToLeBytes, leBytesToNat, Nat.mod_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hdiv : w / 2 ^ 8 < 2 ^ (8 * k) := by
        have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 2 ^ 8 := by
          rw [← Nat.pow_add, show 8 * k + 8 = 8 * (k + 1) by omega]
        rw [hpow] at hw
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw)
      rw [ih (w / 2 ^ 8) hdiv]
      omega
  exact hle 8 v.toNat v.isLt

private theorem readMemBytesAux_congr (m1 m2 : Mem) (base : BitVec 64) (off n : Nat)
    (heq : ∀ k : Nat, k < n → m1 (base + BitVec.ofNat 64 (off + k)) = m2 (base + BitVec.ofNat 64 (off + k))) :
    readMemBytesAux m1 base off n = readMemBytesAux m2 base off n := by
  induction n generalizing off with
  | zero => rfl
  | succ m ih =>
    simp only [readMemBytesAux]
    congr 1
    · exact congrArg UInt8.toNat (heq 0 (by omega))
    · exact ih (off + 1) (fun k hk => by
        have := heq (k + 1) (by omega)
        simpa [show off + (k + 1) = off + 1 + k by omega] using this)

private theorem readMemBytes_congr (m1 m2 : Mem) (base : BitVec 64) (n : Nat)
    (heq : ∀ k : Nat, k < n → m1 (base + BitVec.ofNat 64 k) = m2 (base + BitVec.ofNat 64 k)) :
    readMemBytes m1 base n = readMemBytes m2 base n :=
  readMemBytesAux_congr m1 m2 base 0 n (fun k hk => by simpa using heq k hk)

/-! ### Helper 5.1: `exec_do_block` (`0x08c → 0x0fa`, 34 steps, ZERO memory accesses) -/

private theorem exec_do_block (rr wr : List MemRange)
    (regs : RegFile) (flags : X86Flags) (mem : Mem) :
    ∃ regs' flags',
      execPolyFastN rr wr poly1305FastBytes 34
        { regs := regs, flags := flags, mem := mem, pc := 0x08c } =
        some { regs := regs', flags := flags', mem := mem, pc := 0x0fa } ∧
      (regs' .r8, regs' .r9, regs' .r10) =
        radix64MulReduce (regs .r11) (regs .r12) (regs .r13) (regs .r8) (regs .r9) (regs .r10) ∧
      regs' .rdi = regs .rdi ∧ regs' .rsi = regs .rsi ∧ regs' .rcx = regs .rcx ∧
      regs' .rbx = regs .rbx ∧ regs' .rsp = regs .rsp ∧
      regs' .r11 = regs .r11 ∧ regs' .r12 = regs .r12 ∧ regs' .r13 = regs .r13 := by
  let h0 := regs .r8
  let h1 := regs .r9
  let h2 := regs .r10
  let r0 := regs .r11
  let r1 := regs .r12
  let s1 := regs .r13
  -- Chunk A (8 steps: 0x08c → 0x0a4): (r14, r15) = h0*r0; (r8, rbp) = h0*r1
  let d0_0 := h0 * r0
  let d1_0 := mulHi64 h0 r0
  let t1_0 := h0 * r1
  let d2_0 := mulHi64 h0 r1
  let rA1 := updateReg regs .rax h0
  let rA2 := updateReg (updateReg rA1 .rax d0_0) .rdx d1_0
  let rA3 := updateReg rA2 .r14 d0_0
  let rA4 := updateReg rA3 .r15 d1_0
  let rA5 := updateReg rA4 .rax h0
  let rA6 := updateReg (updateReg rA5 .rax t1_0) .rdx d2_0
  let rA7 := updateReg rA6 .r8 t1_0
  let rA8 := updateReg rA7 .rbp d2_0
  let fA2 : X86Flags := { flags with cf := d1_0 != 0#64, of_ := d1_0 != 0#64 }
  let fA6 : X86Flags := { fA2 with cf := d2_0 != 0#64, of_ := d2_0 != 0#64 }
  have hChunkA : execPolyFastN rr wr poly1305FastBytes 8
      { regs := regs, flags := flags, mem := mem, pc := 0x08c } =
      some { regs := rA8, flags := fA6, mem := mem, pc := 0x0a4 } := by
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regs, flags := flags, mem := mem, pc := 0x08c } =
        some (.inl { regs := rA1, flags := flags, mem := mem, pc := 0x08f }) := by
      unfold stepPolyFast; rw [dec_0x08c]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := rA1, flags := flags, mem := mem, pc := 0x08f } =
        some (.inl { regs := rA2, flags := fA2, mem := mem, pc := 0x092 }) := by
      unfold stepPolyFast; rw [dec_0x08f]; dsimp only [rA1, rA2, fA2, d0_0, d1_0]
      rw [updateReg_eq, updateReg_ne _ _ (by decide)]
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := rA2, flags := fA2, mem := mem, pc := 0x092 } =
        some (.inl { regs := rA3, flags := fA2, mem := mem, pc := 0x095 }) := by
      unfold stepPolyFast; rw [dec_0x092]; dsimp only [rA2, rA3]
      rw [updateReg_ne _ _ (by decide), updateReg_eq]
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := rA3, flags := fA2, mem := mem, pc := 0x095 } =
        some (.inl { regs := rA4, flags := fA2, mem := mem, pc := 0x098 }) := by
      unfold stepPolyFast; rw [dec_0x095]; dsimp only [rA3, rA2, rA4]
      rw [updateReg_ne _ _ (by decide), updateReg_eq]
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := rA4, flags := fA2, mem := mem, pc := 0x098 } =
        some (.inl { regs := rA5, flags := fA2, mem := mem, pc := 0x09b }) := by
      unfold stepPolyFast; rw [dec_0x098]; dsimp only [rA4, rA3, rA2, rA1, rA5]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := rA5, flags := fA2, mem := mem, pc := 0x09b } =
        some (.inl { regs := rA6, flags := fA6, mem := mem, pc := 0x09e }) := by
      unfold stepPolyFast; rw [dec_0x09b]; dsimp only [rA5, rA4, rA3, rA2, rA1, rA6, fA6, t1_0, d2_0]
      rw [updateReg_eq, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide)]
    have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := rA6, flags := fA6, mem := mem, pc := 0x09e } =
        some (.inl { regs := rA7, flags := fA6, mem := mem, pc := 0x0a1 }) := by
      unfold stepPolyFast; rw [dec_0x09e]; dsimp only [rA6, rA7]
      rw [updateReg_ne _ _ (by decide), updateReg_eq]
    have s8_ : stepPolyFast rr wr poly1305FastBytes { regs := rA7, flags := fA6, mem := mem, pc := 0x0a1 } =
        some (.inl { regs := rA8, flags := fA6, mem := mem, pc := 0x0a4 }) := by
      unfold stepPolyFast; rw [dec_0x0a1]; dsimp only [rA7, rA6, rA8]
      rw [updateReg_ne _ _ (by decide), updateReg_eq]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_
      (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ (execPolyFastN_step s8_ rfl)))))))
  -- Record clean register reads out of rA8
  have hrA8_other : ∀ g : Gpr, g ≠ .rax → g ≠ .rdx → g ≠ .r14 → g ≠ .r15 → g ≠ .r8 → g ≠ .rbp →
      rA8 g = regs g := by
    intro g h1 h2 h3 h4 h5 h6
    dsimp only [rA8, rA7, rA6, rA5, rA4, rA3, rA2, rA1]
    simp only [updateReg_ne _ _ h6, updateReg_ne _ _ h5, updateReg_ne _ _ h2, updateReg_ne _ _ h1,
      updateReg_ne _ _ h4, updateReg_ne _ _ h3]
  have hrA8_r14 : rA8 .r14 = d0_0 := by
    dsimp only [rA8, rA7, rA6, rA5, rA4, rA3]
    simp [updateReg]
  have hrA8_r15 : rA8 .r15 = d1_0 := by
    dsimp only [rA8, rA7, rA6, rA5, rA4]
    simp [updateReg]
  have hrA8_r8 : rA8 .r8 = t1_0 := by
    dsimp only [rA8, rA7]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
  have hrA8_rbp : rA8 .rbp = d2_0 := by
    dsimp only [rA8]; exact updateReg_eq _ _ _
  -- Chunk B (8 steps: 0x0a4 → 0x0bc): (r14, r15) += h1*s1; (r8, rbp) += h1*r0
  let p2_lo := h1 * s1
  let p2_hi := mulHi64 h1 s1
  let p3_lo := h1 * r0
  let p3_hi := mulHi64 h1 r0
  let c0 := (bvAddC d0_0 p2_lo).2
  let d0_1 := (bvAddC d0_0 p2_lo).1
  let d1_1 := (bvAdcC d1_0 p2_hi c0).1
  let cm := (bvAddC t1_0 p3_lo).2
  let t1_1 := (bvAddC t1_0 p3_lo).1
  let d2_1 := (bvAdcC d2_0 p3_hi cm).1
  let rB1 := updateReg rA8 .rax h1
  let rB2 := updateReg (updateReg rB1 .rax p2_lo) .rdx p2_hi
  let rB3 := updateReg rB2 .r14 d0_1
  let rB4 := updateReg rB3 .r15 d1_1
  let rB5 := updateReg rB4 .rax h1
  let rB6 := updateReg (updateReg rB5 .rax p3_lo) .rdx p3_hi
  let rB7 := updateReg rB6 .r8 t1_1
  let rB8 := updateReg rB7 .rbp d2_1
  let fB2 : X86Flags := { fA6 with cf := p2_hi != 0#64, of_ := p2_hi != 0#64 }
  let fB3 := flagsOfAdd64 d0_0 p2_lo
  let fB4 := flagsOfAdc64 d1_0 p2_hi c0
  let fB6 : X86Flags := { fB4 with cf := p3_hi != 0#64, of_ := p3_hi != 0#64 }
  let fB7 := flagsOfAdd64 t1_0 p3_lo
  let fB8 := flagsOfAdc64 d2_0 p3_hi cm
  have hChunkB : execPolyFastN rr wr poly1305FastBytes 8
      { regs := rA8, flags := fA6, mem := mem, pc := 0x0a4 } =
      some { regs := rB8, flags := fB8, mem := mem, pc := 0x0bc } := by
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := rA8, flags := fA6, mem := mem, pc := 0x0a4 } =
        some (.inl { regs := rB1, flags := fA6, mem := mem, pc := 0x0a7 }) := by
      unfold stepPolyFast; rw [dec_0x0a4]; dsimp only [rB1]
      rw [hrA8_other .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := rB1, flags := fA6, mem := mem, pc := 0x0a7 } =
        some (.inl { regs := rB2, flags := fB2, mem := mem, pc := 0x0aa }) := by
      unfold stepPolyFast; rw [dec_0x0a7]; dsimp only [rB1, rB2, fB2, p2_lo, p2_hi]
      rw [updateReg_eq, updateReg_ne _ _ (by decide),
          hrA8_other .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := rB2, flags := fB2, mem := mem, pc := 0x0aa } =
        some (.inl { regs := rB3, flags := fB3, mem := mem, pc := 0x0ad }) := by
      unfold stepPolyFast; rw [dec_0x0aa]; dsimp only [rB2, rB1, rB3, fB3, d0_1, bvAddC]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hrA8_r14, updateReg_ne _ _ (by decide), updateReg_eq]
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := rB3, flags := fB3, mem := mem, pc := 0x0ad } =
        some (.inl { regs := rB4, flags := fB4, mem := mem, pc := 0x0b0 }) := by
      unfold stepPolyFast; rw [dec_0x0ad]; dsimp only [rB3, rB2, rB1, rB4, fB4, d1_1, c0, fB3, flagsOfAdd64, bvAddC, bvAdcC]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), hrA8_r15, updateReg_ne _ _ (by decide), updateReg_eq]
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := rB4, flags := fB4, mem := mem, pc := 0x0b0 } =
        some (.inl { regs := rB5, flags := fB4, mem := mem, pc := 0x0b3 }) := by
      unfold stepPolyFast; rw [dec_0x0b0]; dsimp only [rB4, rB3, rB2, rB1, rB5]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hrA8_other .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := rB5, flags := fB4, mem := mem, pc := 0x0b3 } =
        some (.inl { regs := rB6, flags := fB6, mem := mem, pc := 0x0b6 }) := by
      unfold stepPolyFast; rw [dec_0x0b3]; dsimp only [rB5, rB4, rB3, rB2, rB1, rB6, fB6, p3_lo, p3_hi]
      rw [updateReg_eq, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide),
          hrA8_other .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := rB6, flags := fB6, mem := mem, pc := 0x0b6 } =
        some (.inl { regs := rB7, flags := fB7, mem := mem, pc := 0x0b9 }) := by
      unfold stepPolyFast; rw [dec_0x0b6]; dsimp only [rB6, rB5, rB4, rB3, rB2, rB1, rB7, fB7, t1_1, bvAddC]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrA8_r8,
          updateReg_ne _ _ (by decide), updateReg_eq]
    have s8_ : stepPolyFast rr wr poly1305FastBytes { regs := rB7, flags := fB7, mem := mem, pc := 0x0b9 } =
        some (.inl { regs := rB8, flags := fB8, mem := mem, pc := 0x0bc }) := by
      unfold stepPolyFast; rw [dec_0x0b9]; dsimp only [rB7, rB6, rB5, rB4, rB3, rB2, rB1, rB8, fB8, d2_1, cm, fB7, flagsOfAdd64, bvAddC, bvAdcC]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hrA8_rbp, updateReg_ne _ _ (by decide), updateReg_eq]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_
      (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ (execPolyFastN_step s8_ rfl)))))))
  have hrB8_other : ∀ g : Gpr, g ≠ .rax → g ≠ .rdx → g ≠ .r14 → g ≠ .r15 → g ≠ .r8 → g ≠ .rbp →
      rB8 g = regs g := by
    intro g h1 h2 h3 h4 h5 h6
    dsimp only [rB8, rB7, rB6, rB5, rB4, rB3, rB2, rB1]
    simp only [updateReg_ne _ _ h6, updateReg_ne _ _ h5, updateReg_ne _ _ h2, updateReg_ne _ _ h1,
      updateReg_ne _ _ h4, updateReg_ne _ _ h3]
    exact hrA8_other g h1 h2 h3 h4 h5 h6
  have hrB8_r14 : rB8 .r14 = d0_1 := by
    dsimp only [rB8, rB7, rB6, rB5, rB4, rB3]; simp [updateReg]
  have hrB8_r15 : rB8 .r15 = d1_1 := by
    dsimp only [rB8, rB7, rB6, rB5, rB4]; simp [updateReg]
  have hrB8_r8 : rB8 .r8 = t1_1 := by
    dsimp only [rB8, rB7]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
  have hrB8_rbp : rB8 .rbp = d2_1 := by
    dsimp only [rB8]; exact updateReg_eq _ _ _
  -- Chunk C (7 steps: 0x0bc → 0x0d4): h2*s1, h2*r0, combine d1_3 & d2_3
  let d1_2 := d1_1 + h2 * s1
  let d2_2 := d2_1 + h2 * r0
  let cd := (bvAddC d1_2 t1_1).2
  let d1_3 := (bvAddC d1_2 t1_1).1
  let d2_3 := (bvAdcC d2_2 0#64 cd).1
  let rC1 := updateReg rB8 .rax h2
  let rC2 := updateReg rC1 .rax (h2 * s1)
  let rC3 := updateReg rC2 .r10 (h2 * r0)
  let rC4 := updateReg rC3 .r15 d1_2
  let rC5 := updateReg rC4 .rbp d2_2
  let rC6 := updateReg rC5 .r15 d1_3
  let rC7 := updateReg rC6 .rbp d2_3
  let fC4 := flagsOfAdd64 d1_1 (h2 * s1)
  let fC5 := flagsOfAdd64 d2_1 (h2 * r0)
  let fC6 := flagsOfAdd64 d1_2 t1_1
  let fC7 := flagsOfAdc64 d2_2 0#64 cd
  have hChunkC : execPolyFastN rr wr poly1305FastBytes 7
      { regs := rB8, flags := fB8, mem := mem, pc := 0x0bc } =
      some { regs := rC7, flags := fC7, mem := mem, pc := 0x0d4 } := by
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := rB8, flags := fB8, mem := mem, pc := 0x0bc } =
        some (.inl { regs := rC1, flags := fB8, mem := mem, pc := 0x0bf }) := by
      unfold stepPolyFast; rw [dec_0x0bc]; dsimp only [rC1]
      rw [hrB8_other .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := rC1, flags := fB8, mem := mem, pc := 0x0bf } =
        some (.inl { regs := rC2, flags := fB8, mem := mem, pc := 0x0c3 }) := by
      unfold stepPolyFast; rw [dec_0x0bf]; dsimp only [rC1, rC2]
      rw [updateReg_eq, updateReg_ne _ _ (by decide),
          hrB8_other .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := rC2, flags := fB8, mem := mem, pc := 0x0c3 } =
        some (.inl { regs := rC3, flags := fB8, mem := mem, pc := 0x0c7 }) := by
      unfold stepPolyFast; rw [dec_0x0c3]; dsimp only [rC2, rC1, rC3]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hrB8_other .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hrB8_other .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := rC3, flags := fB8, mem := mem, pc := 0x0c7 } =
        some (.inl { regs := rC4, flags := fC4, mem := mem, pc := 0x0ca }) := by
      unfold stepPolyFast; rw [dec_0x0c7]; dsimp only [rC3, rC2, rC1, rC4, fC4, d1_2]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hrB8_r15, updateReg_ne _ _ (by decide), updateReg_eq]
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := rC4, flags := fC4, mem := mem, pc := 0x0ca } =
        some (.inl { regs := rC5, flags := fC5, mem := mem, pc := 0x0cd }) := by
      unfold stepPolyFast; rw [dec_0x0ca]; dsimp only [rC4, rC3, rC2, rC1, rC5, fC5, d2_2]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), hrB8_rbp, updateReg_ne _ _ (by decide), updateReg_eq]
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := rC5, flags := fC5, mem := mem, pc := 0x0cd } =
        some (.inl { regs := rC6, flags := fC6, mem := mem, pc := 0x0d0 }) := by
      unfold stepPolyFast; rw [dec_0x0cd]; dsimp only [rC5, rC4, rC3, rC2, rC1, rC6, fC6, d1_3, bvAddC]
      rw [updateReg_ne _ _ (by decide), updateReg_eq,
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrB8_r8]
    have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := rC6, flags := fC6, mem := mem, pc := 0x0d0 } =
        some (.inl { regs := rC7, flags := fC7, mem := mem, pc := 0x0d4 }) := by
      unfold stepPolyFast; rw [dec_0x0d0]; dsimp only
      have hse0 : BitVec.signExtend 64 0x00#8 = 0#64 := rfl
      rw [hse0]; dsimp only [rC6, rC5, rC7, fC7, d2_3, cd, fC6, flagsOfAdd64, bvAddC, bvAdcC]
      rw [updateReg_ne _ _ (by decide), updateReg_eq]; rfl
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_
      (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ rfl))))))
  have hrC7_other : ∀ g : Gpr, g ≠ .rax → g ≠ .rdx → g ≠ .r14 → g ≠ .r15 → g ≠ .r8 → g ≠ .rbp → g ≠ .r10 →
      rC7 g = regs g := by
    intro g h1 h2 h3 h4 h5 h6 h7
    dsimp only [rC7, rC6, rC5, rC4, rC3, rC2, rC1]
    simp only [updateReg_ne _ _ h6, updateReg_ne _ _ h4, updateReg_ne _ _ h7, updateReg_ne _ _ h1]
    exact hrB8_other g h1 h2 h3 h4 h5 h6
  have hrC7_r14 : rC7 .r14 = d0_1 := by
    dsimp only [rC7, rC6, rC5, rC4, rC3, rC2, rC1]
    simp [updateReg]; exact hrB8_r14
  have hrC7_r15 : rC7 .r15 = d1_3 := by
    dsimp only [rC7, rC6]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
  have hrC7_rbp : rC7 .rbp = d2_3 := by
    dsimp only [rC7]; exact updateReg_eq _ _ _
  -- Chunk D (11 steps: 0x0d4 → 0x0fa): carry fold into (r8, r9, r10)
  let h2_0 := d2_3 &&& 3#64
  let q := d2_3 >>> 2
  let q4 := d2_3 &&& BitVec.signExtend 64 0xfc#8
  let q5 := q + q4
  let cf0 := (bvAddC d0_1 q5).2
  let h0' := (bvAddC d0_1 q5).1
  let cf1 := (bvAdcC d1_3 0#64 cf0).2
  let h1' := (bvAdcC d1_3 0#64 cf0).1
  let h2' := (bvAdcC h2_0 0#64 cf1).1
  let rD1 := updateReg rC7 .r10 d2_3
  let rD2 := updateReg rD1 .r10 h2_0
  let rD3 := updateReg rD2 .rax d2_3
  let rD4 := updateReg rD3 .rax q
  let rD5 := updateReg rD4 .rbp q4
  let rD6 := updateReg rD5 .rax q5
  let rD7 := updateReg rD6 .r8 d0_1
  let rD8 := updateReg rD7 .r9 d1_3
  let rD9 := updateReg rD8 .r8 h0'
  let rD10 := updateReg rD9 .r9 h1'
  let rD11 := updateReg rD10 .r10 h2'
  let fD2 := flagsOfTest h2_0
  let fD4 := flagsOfTest q
  let fD5 := flagsOfTest q4
  let fD6 := flagsOfAdd64 q q4
  let fD9 := flagsOfAdd64 d0_1 q5
  let fD10 := flagsOfAdc64 d1_3 0#64 cf0
  let fD11 := flagsOfAdc64 h2_0 0#64 cf1
  have hChunkD : execPolyFastN rr wr poly1305FastBytes 11
      { regs := rC7, flags := fC7, mem := mem, pc := 0x0d4 } =
      some { regs := rD11, flags := fD11, mem := mem, pc := 0x0fa } := by
    have hse0 : BitVec.signExtend 64 0x00#8 = 0#64 := rfl
    have hse3 : BitVec.signExtend 64 0x03#8 = 3#64 := rfl
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := rC7, flags := fC7, mem := mem, pc := 0x0d4 } =
        some (.inl { regs := rD1, flags := fC7, mem := mem, pc := 0x0d7 }) := by
      unfold stepPolyFast; rw [dec_0x0d4]; dsimp only [rD1]; rw [hrC7_rbp]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := rD1, flags := fC7, mem := mem, pc := 0x0d7 } =
        some (.inl { regs := rD2, flags := fD2, mem := mem, pc := 0x0db }) := by
      unfold stepPolyFast; rw [dec_0x0d7]; dsimp only; rw [hse3]; dsimp only [rD1, rD2, fD2, h2_0]; rw [updateReg_eq]
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := rD2, flags := fD2, mem := mem, pc := 0x0db } =
        some (.inl { regs := rD3, flags := fD2, mem := mem, pc := 0x0de }) := by
      unfold stepPolyFast; rw [dec_0x0db]; dsimp only [rD2, rD1, rD3]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrC7_rbp]
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := rD3, flags := fD2, mem := mem, pc := 0x0de } =
        some (.inl { regs := rD4, flags := fD4, mem := mem, pc := 0x0e2 }) := by
      unfold stepPolyFast; rw [dec_0x0de]; dsimp only [rD3, rD4, fD4, q]; rw [updateReg_eq]; rfl
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := rD4, flags := fD4, mem := mem, pc := 0x0e2 } =
        some (.inl { regs := rD5, flags := fD5, mem := mem, pc := 0x0e6 }) := by
      unfold stepPolyFast; rw [dec_0x0e2]; dsimp only [rD4, rD3, rD2, rD1, rD5, fD5, q4]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), hrC7_rbp]
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := rD5, flags := fD5, mem := mem, pc := 0x0e6 } =
        some (.inl { regs := rD6, flags := fD6, mem := mem, pc := 0x0e9 }) := by
      unfold stepPolyFast; rw [dec_0x0e6]; dsimp only [rD5, rD4, rD6, fD6, q5]
      rw [updateReg_ne _ _ (by decide), updateReg_eq, updateReg_eq]
    have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := rD6, flags := fD6, mem := mem, pc := 0x0e9 } =
        some (.inl { regs := rD7, flags := fD6, mem := mem, pc := 0x0ec }) := by
      unfold stepPolyFast; rw [dec_0x0e9]; dsimp only [rD6, rD5, rD4, rD3, rD2, rD1, rD7]
      simp [updateReg]; rw [hrC7_r14]
    have s8_ : stepPolyFast rr wr poly1305FastBytes { regs := rD7, flags := fD6, mem := mem, pc := 0x0ec } =
        some (.inl { regs := rD8, flags := fD6, mem := mem, pc := 0x0ef }) := by
      unfold stepPolyFast; rw [dec_0x0ec]; dsimp only [rD7, rD6, rD5, rD4, rD3, rD2, rD1, rD8]
      simp [updateReg]; rw [hrC7_r15]
    have s9_ : stepPolyFast rr wr poly1305FastBytes { regs := rD8, flags := fD6, mem := mem, pc := 0x0ef } =
        some (.inl { regs := rD9, flags := fD9, mem := mem, pc := 0x0f2 }) := by
      unfold stepPolyFast; rw [dec_0x0ef]; dsimp only [rD8, rD7, rD6, rD9, fD9, h0', bvAddC]
      rw [updateReg_ne _ _ (by decide), updateReg_eq, updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_eq]
    have s10_ : stepPolyFast rr wr poly1305FastBytes { regs := rD9, flags := fD9, mem := mem, pc := 0x0f2 } =
        some (.inl { regs := rD10, flags := fD10, mem := mem, pc := 0x0f6 }) := by
      unfold stepPolyFast; rw [dec_0x0f2]; dsimp only; rw [hse0]
      dsimp only [rD9, rD8, rD10, fD10, h1', cf0, fD9, flagsOfAdd64, bvAddC, bvAdcC]
      rw [updateReg_ne _ _ (by decide), updateReg_eq]; rfl
    have s11_ : stepPolyFast rr wr poly1305FastBytes { regs := rD10, flags := fD10, mem := mem, pc := 0x0f6 } =
        some (.inl { regs := rD11, flags := fD11, mem := mem, pc := 0x0fa }) := by
      unfold stepPolyFast; rw [dec_0x0f6]; dsimp only; rw [hse0]
      dsimp only [rD10, rD9, rD8, rD7, rD6, rD5, rD4, rD3, rD2, rD11, fD11, h2', cf1, fD10, flagsOfAdc64, bvAdcC]
      simp [updateReg]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_
      (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ (execPolyFastN_step s8_
        (execPolyFastN_step s9_ (execPolyFastN_step s10_ (execPolyFastN_step s11_ rfl))))))))))
  have hAll := execPolyFastN_append rr wr poly1305FastBytes 23 11 _ _ _
    (execPolyFastN_append rr wr poly1305FastBytes 16 7 _ _ _
      (execPolyFastN_append rr wr poly1305FastBytes 8 8 _ _ _ hChunkA hChunkB) hChunkC) hChunkD
  refine ⟨rD11, fD11, hAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hr8 : rD11 .r8 = h0' := by
      dsimp only [rD11, rD10, rD9]; simp [updateReg]
    have hr9 : rD11 .r9 = h1' := by
      dsimp only [rD11, rD10]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
    have hr10 : rD11 .r10 = h2' := by
      dsimp only [rD11]; exact updateReg_eq _ _ _
    rw [hr8, hr9, hr10]; rfl
  · dsimp only [rD11, rD10, rD9, rD8, rD7, rD6, rD5, rD4, rD3, rD2, rD1]
    simp [updateReg]
    exact hrC7_other .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [rD11, rD10, rD9, rD8, rD7, rD6, rD5, rD4, rD3, rD2, rD1]
    simp [updateReg]
    exact hrC7_other .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [rD11, rD10, rD9, rD8, rD7, rD6, rD5, rD4, rD3, rD2, rD1]
    simp [updateReg]
    exact hrC7_other .rcx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [rD11, rD10, rD9, rD8, rD7, rD6, rD5, rD4, rD3, rD2, rD1]
    simp [updateReg]
    exact hrC7_other .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [rD11, rD10, rD9, rD8, rD7, rD6, rD5, rD4, rD3, rD2, rD1]
    simp [updateReg]
    exact hrC7_other .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [rD11, rD10, rD9, rD8, rD7, rD6, rD5, rD4, rD3, rD2, rD1]
    simp [updateReg]
    exact hrC7_other .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [rD11, rD10, rD9, rD8, rD7, rD6, rD5, rD4, rD3, rD2, rD1]
    simp [updateReg]
    exact hrC7_other .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [rD11, rD10, rD9, rD8, rD7, rD6, rD5, rD4, rD3, rD2, rD1]
    simp [updateReg]
    exact hrC7_other .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Helper 5.2: `exec_copy_loop` & `exec_partial_tail` (`0x181 → 0x08c`) -/

private theorem leBytesToNat_zeros (n : Nat) :
    leBytesToNat (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, leBytesToNat, ih]

private theorem partial_scratch_leBytesToNat (mem0 memS : Mem) (ioPos scr : BitVec 64)
    (rem : Nat) (hrem_pos : 1 ≤ rem) (hrem_lt : rem < 16)
    (hcopy : ∀ k : Nat, k < rem → memS (scr + BitVec.ofNat 64 k) = mem0 (ioPos + BitVec.ofNat 64 k))
    (hhib : memS (scr + BitVec.ofNat 64 rem) = 1)
    (hzero : ∀ k : Nat, rem < k → k < 16 → memS (scr + BitVec.ofNat 64 k) = 0) :
    (readU64 memS scr).toNat + 2 ^ 64 * (readU64 memS (scr + 8#64)).toNat =
      leBytesToNat (readMemBytes mem0 ioPos rem ++ [1]) := by
  rw [readU64_pair_eq_leBytesToNat_16]
  have h16 : readMemBytes memS scr 16 =
      readMemBytes mem0 ioPos rem ++ [1] ++ List.replicate (15 - rem) 0 := by
    have hsplit1 : readMemBytes memS scr 16 =
        readMemBytesAux memS scr 0 rem ++ readMemBytesAux memS scr rem (16 - rem) := by
      unfold readMemBytes
      have := readMemBytesAux_append memS scr 0 rem (16 - rem)
      simpa [show rem + (16 - rem) = 16 by omega] using this
    have hfirst : readMemBytesAux memS scr 0 rem = readMemBytes mem0 ioPos rem := by
      unfold readMemBytes
      have aux : ∀ (off n : Nat), (∀ k, k < n → memS (scr + BitVec.ofNat 64 (off + k)) =
          mem0 (ioPos + BitVec.ofNat 64 (off + k))) →
          readMemBytesAux memS scr off n = readMemBytesAux mem0 ioPos off n := by
        intro off n
        induction n generalizing off with
        | zero => intro _; rfl
        | succ m ih =>
          intro h
          simp only [readMemBytesAux]
          congr 1
          · exact congrArg UInt8.toNat (h 0 (by omega))
          · exact ih (off + 1) (fun k hk => by
              have := h (k + 1) (by omega)
              simpa [show off + (k + 1) = off + 1 + k by omega] using this)
      exact aux 0 rem (fun k hk => by simpa using hcopy k hk)
    have hrest_eq : 16 - rem = 1 + (15 - rem) := by omega
    have htail : readMemBytesAux memS scr rem (16 - rem) = [1] ++ List.replicate (15 - rem) 0 := by
      rw [hrest_eq, show 1 + (15 - rem) = (15 - rem) + 1 by omega]
      have hrep : ∀ (off n : Nat), (∀ k, k < n → memS (scr + BitVec.ofNat 64 (off + k)) = 0) →
          readMemBytesAux memS scr off n = List.replicate n 0 := by
        intro off n
        induction n generalizing off with
        | zero => intro _; rfl
        | succ m ih =>
          intro h
          simp only [readMemBytesAux, List.replicate_succ]
          congr 1
          · have h0 := h 0 (by omega); rw [Nat.add_zero] at h0; rw [h0]; rfl
          · exact ih (off + 1) (fun k hk => by
              have := h (k + 1) (by omega)
              simpa [show off + (k + 1) = off + 1 + k by omega] using this)
      have hstep : readMemBytesAux memS scr rem ((15 - rem) + 1) =
          (memS (scr + BitVec.ofNat 64 rem)).toNat :: readMemBytesAux memS scr (rem + 1) (15 - rem) := rfl
      rw [hstep, hhib]
      simp only [List.singleton_append]
      congr 1
      exact hrep (rem + 1) (15 - rem) (fun k hk => hzero (rem + 1 + k) (by omega) (by omega))
    rw [hsplit1, hfirst, htail, List.append_assoc]
  rw [h16, leBytesToNat_append, leBytesToNat_zeros]
  simp

private theorem exec_copy_loop (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_io : (io, 1024#64) ∈ rr)
    (hwr_stk : (rsp0 - 64#64, 64#64) ∈ wr)
    (pos rem : Nat) (hrem_pos : 1 ≤ rem) (hrem_lt : rem < 16) (hlen : pos + rem ≤ 1024)
    (memOrig : Mem) :
    ∀ (stepsLeft i : Nat) (regs : RegFile) (flags : X86Flags) (mem : Mem),
      i + stepsLeft = rem →
      stepsLeft ≥ 1 →
      regs .rsi = io + BitVec.ofNat 64 pos →
      regs .rcx = BitVec.ofNat 64 rem →
      regs .rsp = rsp0 - 64#64 →
      regs .rax = BitVec.ofNat 64 i →
      (∀ k : Nat, k < i → mem (rsp0 - 64#64 + BitVec.ofNat 64 k) = memOrig (io + BitVec.ofNat 64 (pos + k))) →
      (∀ k : Nat, i ≤ k → k < 16 → mem (rsp0 - 64#64 + BitVec.ofNat 64 k) = 0) →
      (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → mem a = memOrig a) →
      ∃ regs' flags' mem',
        execPolyFastN rr wr poly1305FastBytes (5 * stepsLeft)
          { regs := regs, flags := flags, mem := mem, pc := 0x190 } =
          some { regs := regs', flags := flags', mem := mem', pc := 0x1a0 } ∧
        regs' .rax = BitVec.ofNat 64 rem ∧
        (∀ g : Gpr, g ≠ .rax → g ≠ .rdx → regs' g = regs g) ∧
        (∀ k : Nat, k < rem → mem' (rsp0 - 64#64 + BitVec.ofNat 64 k) = memOrig (io + BitVec.ofNat 64 (pos + k))) ∧
        (∀ k : Nat, rem ≤ k → k < 16 → mem' (rsp0 - 64#64 + BitVec.ofNat 64 k) = 0) ∧
        (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → mem' a = memOrig a) := by
  intro stepsLeft
  induction stepsLeft with
  | zero => intro _ _ _ _ _ hge; omega
  | succ sl ih =>
    intro i regs flags mem hsum _ hrsi hrcx hrsp hrax hcopied hzeros hout
    have hi_lt : i < rem := by omega
    have hstk64 : (rsp0 - 64#64).toNat = rsp0.toNat - 64 := addr_sub_toNat rsp0 64 pre.stack_ge
    have hstk_nw : (rsp0 - 64#64).toNat + 64 < 2 ^ 64 := by have := rsp0.isLt; omega
    have hscr_nw : (rsp0 - 64#64).toNat + 16 < 2 ^ 64 := by have := rsp0.isLt; omega
    have hsrc_addr : regs .rsi + regs .rax = io + BitVec.ofNat 64 (pos + i) := by
      rw [hrsi, hrax, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hsrc_in : inAnyRangeSpanB (regs .rsi + regs .rax) 1 rr = true := by
      rw [hsrc_addr]
      exact inAnyRangeSpanB_of_subrange _ 1 io 1024#64 rr hrr_io pre.io_noWrap
        (by rw [addr_add_toNat io (pos + i) (by have := pre.io_noWrap; omega)]; omega)
        (by rw [addr_add_toNat io (pos + i) (by have := pre.io_noWrap; omega)]; simp only [BitVec.toNat_ofNat]; omega)
    have hsrc_not_scr : ¬inRange (io + BitVec.ofNat 64 (pos + i)) (rsp0 - 64#64, 16#64) := by
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hscr_nw, addr_add_toNat io (pos + i) (by have := pre.io_noWrap; omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 < 2 ^ 64 by omega), hstk64]
      rcases pre.io_stk_disj with h1 | h2 <;> omega
    have hdst_addr : regs .rsp + regs .rax = rsp0 - 64#64 + BitVec.ofNat 64 i := by
      rw [hrsp, hrax]
    have hdst_in : inAnyRangeSpanB (regs .rsp + regs .rax) 1 wr = true := by
      rw [hdst_addr]
      exact inAnyRangeSpanB_of_subrange _ 1 (rsp0 - 64#64) 64#64 wr hwr_stk hstk_nw
        (by rw [addr_add_toNat (rsp0 - 64#64) i (by omega)]; omega)
        (by rw [addr_add_toNat (rsp0 - 64#64) i (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
    let byteVal : UInt8 := memOrig (io + BitVec.ofNat 64 (pos + i))
    let r1 := updateReg regs .rdx (BitVec.zeroExtend 64 byteVal.toBitVec)
    let m1 := writeU8Bv mem (rsp0 - 64#64 + BitVec.ofNat 64 i) byteVal.toBitVec
    let r2 := updateReg r1 .rax (BitVec.ofNat 64 (i + 1))
    let f2 := flagsOfAdd64 (BitVec.ofNat 64 i) 1#64
    let f3 := flagsOfSub (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 rem)
    have hs1 : stepPolyFast rr wr poly1305FastBytes { regs := regs, flags := flags, mem := mem, pc := 0x190 } =
        some (.inl { regs := r1, flags := flags, mem := mem, pc := 0x194 }) := by
      unfold stepPolyFast; rw [dec_0x190]; dsimp only
      rw [hsrc_in]; simp only [↓reduceIte, hsrc_addr, readU8Bv, hout _ hsrc_not_scr]; rfl
    have hs2 : stepPolyFast rr wr poly1305FastBytes { regs := r1, flags := flags, mem := mem, pc := 0x194 } =
        some (.inl { regs := r1, flags := flags, mem := m1, pc := 0x197 }) := by
      unfold stepPolyFast; rw [dec_0x194]; dsimp only [r1]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hdst_in]
      simp only [↓reduceIte, hdst_addr, updateReg_eq]
      have hextr : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 byteVal.toBitVec) = byteVal.toBitVec := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [hb, show b < 64 by omega]
      rw [hextr]
    have hs3 : stepPolyFast rr wr poly1305FastBytes { regs := r1, flags := flags, mem := m1, pc := 0x197 } =
        some (.inl { regs := r2, flags := f2, mem := m1, pc := 0x19b }) := by
      unfold stepPolyFast; rw [dec_0x197]; dsimp only [r1, r2, f2]
      have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
      rw [hse1, updateReg_ne _ _ (by decide), hrax]
      have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      rw [hadd1]
    have hs4 : stepPolyFast rr wr poly1305FastBytes { regs := r2, flags := f2, mem := m1, pc := 0x19b } =
        some (.inl { regs := r2, flags := f3, mem := m1, pc := 0x19e }) := by
      unfold stepPolyFast; rw [dec_0x19b]; dsimp only [r2, r1, f3]
      rw [updateReg_eq, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrcx]
    -- Mem invariants for m1
    have hm1_copied : ∀ k : Nat, k < i + 1 →
        m1 (rsp0 - 64#64 + BitVec.ofNat 64 k) = memOrig (io + BitVec.ofNat 64 (pos + k)) := by
      intro k hk
      unfold m1 writeU8Bv writeU8
      by_cases hki : k = i
      · subst hki; simp [byteVal]
      · have hne : rsp0 - 64#64 + BitVec.ofNat 64 k ≠ rsp0 - 64#64 + BitVec.ofNat 64 i := by
          intro h; have hn := congrArg BitVec.toNat h
          rw [addr_add_toNat _ k (by omega), addr_add_toNat _ i (by omega)] at hn; omega
        simp only [beq_eq_false_iff_ne.mpr hne, Bool.cond_false]
        exact hcopied k (by omega)
    have hm1_zeros : ∀ k : Nat, i + 1 ≤ k → k < 16 → m1 (rsp0 - 64#64 + BitVec.ofNat 64 k) = 0 := by
      intro k hk1 hk2
      unfold m1 writeU8Bv writeU8
      have hne : rsp0 - 64#64 + BitVec.ofNat 64 k ≠ rsp0 - 64#64 + BitVec.ofNat 64 i := by
        intro h; have hn := congrArg BitVec.toNat h
        rw [addr_add_toNat _ k (by omega), addr_add_toNat _ i (by omega)] at hn; omega
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.cond_false]
      exact hzeros k (by omega) hk2
    have hm1_out : ∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → m1 a = memOrig a := by
      intro a ha
      unfold m1 writeU8Bv writeU8
      have hne : a ≠ rsp0 - 64#64 + BitVec.ofNat 64 i := by
        intro h; subst h; apply ha
        rw [inRange_iff_nat _ _ _ hscr_nw, addr_add_toNat _ i (by omega)]; simp; omega
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.cond_false]
      exact hout a ha
    cases sl with
    | zero =>
      -- i + 1 == rem: jb NOT taken -> pc = 0x1a0!
      have heq_rem : i + 1 = rem := by omega
      have hnotlt : evalCond .ult f3 = false := by
        simp only [evalCond, f3, flagsOfSub, decide_eq_false_iff_not, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)]
        omega
      have hs5 : stepPolyFast rr wr poly1305FastBytes { regs := r2, flags := f3, mem := m1, pc := 0x19e } =
          some (.inl { regs := r2, flags := f3, mem := m1, pc := 0x1a0 }) := by
        unfold stepPolyFast; rw [dec_0x19e]; dsimp only; rw [hnotlt]; rfl
      refine ⟨r2, f3, m1, ?_, ?_, ?_, ?_, ?_, hm1_out⟩
      · exact execPolyFastN_step hs1 (execPolyFastN_step hs2 (execPolyFastN_step hs3
          (execPolyFastN_step hs4 (execPolyFastN_step hs5 rfl))))
      · dsimp only [r2]; rw [updateReg_eq, heq_rem]
      · intro g hga hgd; dsimp only [r2, r1]; rw [updateReg_ne _ _ hga, updateReg_ne _ _ hgd]
      · intro k hk; exact hm1_copied k (by omega)
      · intro k hk1 hk2; exact hm1_zeros k (by omega) hk2
    | succ sl' =>
      -- i + 1 < rem: jb TAKEN -> back to 0x190!
      have hlt_rem : i + 1 < rem := by omega
      have hlt : evalCond .ult f3 = true := by
        simp only [evalCond, f3, flagsOfSub, decide_eq_true_eq, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)]
        omega
      have hbt : branchTarget8 0x1a0 0xf0#8 = 0x190 := rfl
      have hs5 : stepPolyFast rr wr poly1305FastBytes { regs := r2, flags := f3, mem := m1, pc := 0x19e } =
          some (.inl { regs := r2, flags := f3, mem := m1, pc := 0x190 }) := by
        unfold stepPolyFast; rw [dec_0x19e]; dsimp only; rw [hlt, hbt]; rfl
      have h5 : execPolyFastN rr wr poly1305FastBytes 5
          { regs := regs, flags := flags, mem := mem, pc := 0x190 } =
          some { regs := r2, flags := f3, mem := m1, pc := 0x190 } :=
        execPolyFastN_step hs1 (execPolyFastN_step hs2 (execPolyFastN_step hs3
          (execPolyFastN_step hs4 (execPolyFastN_step hs5 rfl))))
      rcases ih (i + 1) r2 f3 m1 (by omega) (by omega)
        (by dsimp only [r2, r1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrsi])
        (by dsimp only [r2, r1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrcx])
        (by dsimp only [r2, r1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrsp])
        (by dsimp only [r2]; exact updateReg_eq _ _ _)
        hm1_copied hm1_zeros hm1_out with
        ⟨regs', flags', mem', hrest, hrax', hoth', hcop', hzer', hout'⟩
      have hcomb := execPolyFastN_append rr wr poly1305FastBytes 5 (5 * (sl' + 1)) _ _ _ h5 hrest
      have hmul5 : 5 + 5 * (sl' + 1) = 5 * (sl' + 1 + 1) := by omega
      rw [hmul5] at hcomb
      refine ⟨regs', flags', mem', hcomb, hrax', ?_, hcop', hzer', hout'⟩
      intro g hga hgd
      rw [hoth' g hga hgd]; dsimp only [r2, r1]; rw [updateReg_ne _ _ hga, updateReg_ne _ _ hgd]

private theorem exec_partial_tail (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_io : (io, 1024#64) ∈ rr)
    (hrr_stk : (rsp0 - 64#64, 64#64) ∈ rr)
    (hwr_stk : (rsp0 - 64#64, 64#64) ∈ wr)
    (pos rem : Nat) (hrem_pos : 1 ≤ rem) (hrem_lt : rem < 16) (hlen : pos + rem ≤ 1024)
    (regs : RegFile) (flags : X86Flags) (mem : Mem)
    (hrsi : regs .rsi = io + BitVec.ofNat 64 pos)
    (hrcx : regs .rcx = BitVec.ofNat 64 rem)
    (hrsp : regs .rsp = rsp0 - 48#64) :
    ∃ regs' flags' mem' m0 m1,
      execPolyFastN rr wr poly1305FastBytes (14 + 5 * rem)
        { regs := regs, flags := flags, mem := mem, pc := 0x181 } =
        some { regs := regs', flags := flags', mem := mem', pc := 0x08c } ∧
      (regs' .r8, regs' .r9, regs' .r10) =
        radix64AddBlock (regs .r8) (regs .r9) (regs .r10) m0 m1 0#64 ∧
      m0.toNat + 2 ^ 64 * m1.toNat = leBytesToNat (readMemBytes mem (io + BitVec.ofNat 64 pos) rem ++ [1]) ∧
      regs' .rcx = 0#64 ∧
      regs' .rsp = rsp0 - 48#64 ∧
      regs' .rdi = regs .rdi ∧ regs' .rbx = regs .rbx ∧
      regs' .r11 = regs .r11 ∧ regs' .r12 = regs .r12 ∧ regs' .r13 = regs .r13 ∧
      (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → mem' a = mem a) := by
  have hstk64 : (rsp0 - 64#64).toNat = rsp0.toNat - 64 := addr_sub_toNat rsp0 64 pre.stack_ge
  have hstk48 : (rsp0 - 48#64).toNat = rsp0.toNat - 48 := addr_sub_toNat rsp0 48 (by have := pre.stack_ge; omega)
  have hstk_nw : (rsp0 - 64#64).toNat + 64 < 2 ^ 64 := by have := rsp0.isLt; omega
  have hscr_nw : (rsp0 - 64#64).toNat + 16 < 2 ^ 64 := by have := rsp0.isLt; omega
  have hsub16 : rsp0 - 48#64 - 16#64 = rsp0 - 64#64 := by
    apply BitVec.eq_of_toNat_eq
    have := pre.stack_ge
    have h1 := addr_sub_toNat (rsp0 - 48#64) 16 (by omega)
    rw [h1, hstk48, hstk64]; omega
  have hadd16 : rsp0 - 64#64 + 16#64 = rsp0 - 48#64 := by
    apply BitVec.eq_of_toNat_eq
    have := pre.stack_ge
    rw [addr_add_toNat _ 16 (by omega), hstk64, hstk48]; omega
  have hse0 : BitVec.signExtend 64 0x00#8 = 0#64 := rfl
  have hse8 : BitVec.signExtend 64 0x08#8 = 8#64 := rfl
  have hse10 : BitVec.signExtend 64 0x10#8 = 16#64 := rfl
  -- Part 1 (4 steps: 0x181 → 0x190): sub rsp, 16; xor eax, eax; zero [rsp], [rsp+8]
  let r1 := updateReg regs .rsp (rsp0 - 64#64)
  let r2 := updateReg r1 .rax 0#64
  let m1 := writeU64 mem (rsp0 - 64#64) 0#64
  let m2 := writeU64 m1 (rsp0 - 64#64 + 8#64) 0#64
  have hwr0 : inAnyRangeSpanB (rsp0 - 64#64) 8 wr = true :=
    inAnyRangeSpanB_of_subrange _ 8 (rsp0 - 64#64) 64#64 wr hwr_stk hstk_nw (by omega) (by simp only [BitVec.toNat_ofNat]; omega)
  have hwr8 : inAnyRangeSpanB (rsp0 - 64#64 + 8#64) 8 wr = true :=
    inAnyRangeSpanB_of_subrange _ 8 (rsp0 - 64#64) 64#64 wr hwr_stk hstk_nw
      (by rw [addr_add_toNat _ 8 (by omega)]; omega)
      (by rw [addr_add_toNat _ 8 (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
  have hrr0 : inAnyRangeSpanB (rsp0 - 64#64) 8 rr = true :=
    inAnyRangeSpanB_of_subrange _ 8 (rsp0 - 64#64) 64#64 rr hrr_stk hstk_nw (by omega) (by simp only [BitVec.toNat_ofNat]; omega)
  have hrr8 : inAnyRangeSpanB (rsp0 - 64#64 + 8#64) 8 rr = true :=
    inAnyRangeSpanB_of_subrange _ 8 (rsp0 - 64#64) 64#64 rr hrr_stk hstk_nw
      (by rw [addr_add_toNat _ 8 (by omega)]; omega)
      (by rw [addr_add_toNat _ 8 (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
  have hpre4 : execPolyFastN rr wr poly1305FastBytes 4
      { regs := regs, flags := flags, mem := mem, pc := 0x181 } =
      some { regs := r2, flags := flagsOfXor32 0#32, mem := m2, pc := 0x190 } := by
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regs, flags := flags, mem := mem, pc := 0x181 } =
        some (.inl { regs := r1, flags := flagsOfSub (rsp0 - 48#64) 16#64, mem := mem, pc := 0x185 }) := by
      unfold stepPolyFast; rw [dec_0x181]; dsimp only [r1]; rw [hse10, hrsp, hsub16]
    have s2_ : stepPolyFast rr wr poly1305FastBytes
        { regs := r1, flags := flagsOfSub (rsp0 - 48#64) 16#64, mem := mem, pc := 0x185 } =
        some (.inl { regs := r2, flags := flagsOfXor32 0#32, mem := mem, pc := 0x187 }) := by
      unfold stepPolyFast; rw [dec_0x185]; dsimp only [r2]; simp [BitVec.xor_self]
    have s3_ : stepPolyFast rr wr poly1305FastBytes
        { regs := r2, flags := flagsOfXor32 0#32, mem := mem, pc := 0x187 } =
        some (.inl { regs := r2, flags := flagsOfXor32 0#32, mem := m1, pc := 0x18b }) := by
      unfold stepPolyFast; rw [dec_0x187]; dsimp only [r2, r1, m1]
      rw [hse0, updateReg_ne _ _ (by decide), updateReg_eq, BitVec.add_zero, hwr0]
      simp only [↓reduceIte, updateReg_eq]
    have s4_ : stepPolyFast rr wr poly1305FastBytes
        { regs := r2, flags := flagsOfXor32 0#32, mem := m1, pc := 0x18b } =
        some (.inl { regs := r2, flags := flagsOfXor32 0#32, mem := m2, pc := 0x190 }) := by
      unfold stepPolyFast; rw [dec_0x18b]; dsimp only [r2, r1, m2]
      rw [hse8, updateReg_ne _ _ (by decide), updateReg_eq, hwr8]
      simp only [↓reduceIte, updateReg_eq]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_ rfl)))
  -- Prove m2 is zero on [rsp0-64, rsp0-48) and equals mem outside!
  have hm2_zeros : ∀ k : Nat, 0 ≤ k → k < 16 → m2 (rsp0 - 64#64 + BitVec.ofNat 64 k) = 0 := by
    intro k _ hk
    have hm1_z : ∀ j : Nat, j < 8 → m1 (rsp0 - 64#64 + BitVec.ofNat 64 j) = 0 := by
      intro j hj
      have hr8 := writeU64_readMemBytes_8 mem (rsp0 - 64#64) 0#64
      have hj_eq : (m1 (rsp0 - 64#64 + BitVec.ofNat 64 j)).toNat = 0 := by
        have hmem := congrArg (fun l => l.getD j 99) hr8
        have hget : ∀ (m : Mem) (base : BitVec 64) (off n idx : Nat), idx < n →
            (readMemBytesAux m base off n).getD idx 99 = (m (base + BitVec.ofNat 64 (off + idx))).toNat := by
          intro m base off n
          induction n generalizing off with
          | zero => intro _ h; omega
          | succ p ih =>
            intro idx hidx
            cases idx with
            | zero => simp [readMemBytesAux]
            | succ idx' =>
              simp only [readMemBytesAux, List.getD_cons_succ]
              rw [ih (off + 1) idx' (by omega), show off + 1 + idx' = off + (idx' + 1) by omega]
        have h1 := hget m1 (rsp0 - 64#64) 0 8 j hj
        simp only [Nat.zero_add] at h1
        change (readMemBytesAux m1 (rsp0 - 64#64) 0 8).getD j 99 = _ at hmem
        rw [h1] at hmem
        have hnat0 : (natToLeBytes 8 0).getD j 99 = 0 := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        change _ = (natToLeBytes 8 0).getD j 99 at hmem
        rw [hnat0] at hmem; exact hmem
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hj_eq)
    by_cases hk8 : k < 8
    · dsimp only [m2]
      rw [writeU64_outside_range m1 (rsp0 - 64#64 + 8#64) 0#64]
      · exact hm1_z k hk8
      · intro j hj heq
        have hn := congrArg BitVec.toNat heq
        have h1 : (rsp0 - 64#64 + 8#64 + BitVec.ofNat 64 j).toNat = rsp0.toNat - 64 + 8 + j := by
          rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
          rw [addr_add_toNat _ (8 + j) (by omega), hstk64]; omega
        rw [addr_add_toNat _ k (by omega), hstk64, h1] at hn; omega
    · have hj8 : k - 8 < 8 := by omega
      have haddr8 : rsp0 - 64#64 + BitVec.ofNat 64 k = (rsp0 - 64#64 + 8#64) + BitVec.ofNat 64 (k - 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [haddr8]
      have hr8 := writeU64_readMemBytes_8 m1 (rsp0 - 64#64 + 8#64) 0#64
      have hj_eq : (m2 ((rsp0 - 64#64 + 8#64) + BitVec.ofNat 64 (k - 8))).toNat = 0 := by
        have hmem := congrArg (fun l => l.getD (k - 8) 99) hr8
        have hget : ∀ (m : Mem) (base : BitVec 64) (off n idx : Nat), idx < n →
            (readMemBytesAux m base off n).getD idx 99 = (m (base + BitVec.ofNat 64 (off + idx))).toNat := by
          intro m base off n
          induction n generalizing off with
          | zero => intro _ h; omega
          | succ p ih =>
            intro idx hidx
            cases idx with
            | zero => simp [readMemBytesAux]
            | succ idx' =>
              simp only [readMemBytesAux, List.getD_cons_succ]
              rw [ih (off + 1) idx' (by omega), show off + 1 + idx' = off + (idx' + 1) by omega]
        have h1 := hget m2 (rsp0 - 64#64 + 8#64) 0 8 (k - 8) hj8
        simp only [Nat.zero_add] at h1
        change (readMemBytesAux m2 (rsp0 - 64#64 + 8#64) 0 8).getD (k - 8) 99 = _ at hmem
        rw [h1] at hmem
        have hnat0 : (natToLeBytes 8 0).getD (k - 8) 99 = 0 := by
          have : k - 8 = 0 ∨ k - 8 = 1 ∨ k - 8 = 2 ∨ k - 8 = 3 ∨ k - 8 = 4 ∨ k - 8 = 5 ∨ k - 8 = 6 ∨ k - 8 = 7 := by omega
          rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
        change _ = (natToLeBytes 8 0).getD (k - 8) 99 at hmem
        rw [hnat0] at hmem; exact hmem
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hj_eq)
  have hm2_out : ∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → m2 a = mem a := by
    intro a ha
    dsimp only [m2, m1]
    rw [writeU64_outside_range _ (rsp0 - 64#64 + 8#64) 0#64 a,
        writeU64_outside_range mem (rsp0 - 64#64) 0#64 a]
    · intro k hk heq; subst heq; apply ha
      rw [inRange_iff_nat _ _ _ hscr_nw, addr_add_toNat _ k (by omega)]; simp; omega
    · intro k hk heq; subst heq; apply ha
      rw [inRange_iff_nat _ _ _ hscr_nw]
      have h1 : (rsp0 - 64#64 + 8#64 + BitVec.ofNat 64 k).toNat = rsp0.toNat - 64 + 8 + k := by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 + k) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
        rw [addr_add_toNat _ (8 + k) (by omega), hstk64]; omega
      rw [h1, hstk64]; simp; omega
  -- Part 2 (5 * rem steps: 0x190 → 0x1a0): copy_loop
  rcases exec_copy_loop ctx io rsp0 pre rr wr hrr_io hwr_stk pos rem hrem_pos hrem_lt hlen mem
      rem 0 r2 (flagsOfXor32 0#32) m2 (by omega) hrem_pos
      (by dsimp only [r2, r1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrsi])
      (by dsimp only [r2, r1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrcx])
      (by dsimp only [r2, r1]; rw [updateReg_ne _ _ (by decide), updateReg_eq])
      (by dsimp only [r2]; exact updateReg_eq _ _ _)
      (fun _ hk => by omega) hm2_zeros hm2_out with
    ⟨r3, f3, m3, hcopyExec, hr3_rax, hr3_oth, hm3_cop, hm3_zer, hm3_out⟩
  have hr3_rsp : r3 .rsp = rsp0 - 64#64 := by
    rw [hr3_oth .rsp (by decide) (by decide)]; dsimp only [r2, r1]
    rw [updateReg_ne _ _ (by decide), updateReg_eq]
  -- Part 3 (10 steps: 0x1a0 → 0x08c): store hibit=1, load m0/m1, add rsp 16, add/adc/adc, xor ecx, jmp 0x08c
  let r4 := updateReg r3 .rdx 1#64
  let m4 := writeU8Bv m3 (rsp0 - 64#64 + BitVec.ofNat 64 rem) 1#8
  let m0 := readU64 m4 (rsp0 - 64#64)
  let m1_w := readU64 m4 (rsp0 - 64#64 + 8#64)
  let r5 := updateReg r4 .rax m0
  let r6 := updateReg r5 .rdx m1_w
  let r7 := updateReg r6 .rsp (rsp0 - 48#64)
  let a0 := (bvAddC (regs .r8) m0).1
  let ca0 := (bvAddC (regs .r8) m0).2
  let a1 := (bvAdcC (regs .r9) m1_w ca0).1
  let ca1 := (bvAdcC (regs .r9) m1_w ca0).2
  let a2 := (bvAdcC (regs .r10) 0#64 ca1).1
  let r8_ := updateReg r7 .r8 a0
  let r9_ := updateReg r8_ .r9 a1
  let r10_ := updateReg r9_ .r10 a2
  let r11_ := updateReg r10_ .rcx 0#64
  let f7 := flagsOfAdd64 (rsp0 - 64#64) 16#64
  let f8 := flagsOfAdd64 (regs .r8) m0
  let f9 := flagsOfAdc64 (regs .r9) m1_w ca0
  let f10 := flagsOfAdc64 (regs .r10) 0#64 ca1
  let f11 := flagsOfXor32 0#32
  have hhib_in : inAnyRangeSpanB (rsp0 - 64#64 + BitVec.ofNat 64 rem) 1 wr = true :=
    inAnyRangeSpanB_of_subrange _ 1 (rsp0 - 64#64) 64#64 wr hwr_stk hstk_nw
      (by rw [addr_add_toNat _ rem (by omega)]; omega)
      (by rw [addr_add_toNat _ rem (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
  have hpost10 : execPolyFastN rr wr poly1305FastBytes 10
      { regs := r3, flags := f3, mem := m3, pc := 0x1a0 } =
      some { regs := r11_, flags := f11, mem := m4, pc := 0x08c } := by
    have hbt_blk : branchTarget32 0x1c6 0xfffffec6#32 = 0x08c := rfl
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := r3, flags := f3, mem := m3, pc := 0x1a0 } =
        some (.inl { regs := r4, flags := f3, mem := m3, pc := 0x1a5 }) := by
      unfold stepPolyFast; rw [dec_0x1a0]; rfl
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := r4, flags := f3, mem := m3, pc := 0x1a5 } =
        some (.inl { regs := r4, flags := f3, mem := m4, pc := 0x1a8 }) := by
      unfold stepPolyFast; rw [dec_0x1a5]; dsimp only [r4, m4]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hr3_rsp, hr3_rax, hhib_in]
      simp only [↓reduceIte, updateReg_eq]; rfl
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := r4, flags := f3, mem := m4, pc := 0x1a8 } =
        some (.inl { regs := r5, flags := f3, mem := m4, pc := 0x1ac }) := by
      unfold stepPolyFast; rw [dec_0x1a8]; dsimp only [r4, r5, m0]
      rw [hse0, updateReg_ne _ _ (by decide), hr3_rsp, BitVec.add_zero, hrr0]; simp only [↓reduceIte]
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := r5, flags := f3, mem := m4, pc := 0x1ac } =
        some (.inl { regs := r6, flags := f3, mem := m4, pc := 0x1b1 }) := by
      unfold stepPolyFast; rw [dec_0x1ac]; dsimp only [r5, r4, r6, m1_w]
      rw [hse8, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hr3_rsp, hrr8]
      simp only [↓reduceIte]
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := r6, flags := f3, mem := m4, pc := 0x1b1 } =
        some (.inl { regs := r7, flags := f7, mem := m4, pc := 0x1b5 }) := by
      unfold stepPolyFast; rw [dec_0x1b1]; dsimp only [r6, r5, r4, r7, f7]
      rw [hse10, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hr3_rsp, hadd16]
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := r7, flags := f7, mem := m4, pc := 0x1b5 } =
        some (.inl { regs := r8_, flags := f8, mem := m4, pc := 0x1b8 }) := by
      unfold stepPolyFast; rw [dec_0x1b5]; dsimp only [r7, r6, r5, r4, r8_, f8, a0, bvAddC]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), hr3_oth .r8 (by decide) (by decide)]
      dsimp only [r2, r1]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_eq]
    have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := r8_, flags := f8, mem := m4, pc := 0x1b8 } =
        some (.inl { regs := r9_, flags := f9, mem := m4, pc := 0x1bb }) := by
      have hr8_r9 : r8_ .r9 = regs .r9 := by
        dsimp only [r8_, r7, r6, r5, r4]
        rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hr3_oth .r9 (by decide) (by decide)]
        dsimp only [r2, r1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]
      have hr8_rdx : r8_ .rdx = m1_w := by
        dsimp only [r8_, r7, r6]
        rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq]
      unfold stepPolyFast; rw [dec_0x1b8]; dsimp only
      rw [hr8_r9, hr8_rdx]; rfl
    have s8_ : stepPolyFast rr wr poly1305FastBytes { regs := r9_, flags := f9, mem := m4, pc := 0x1bb } =
        some (.inl { regs := r10_, flags := f10, mem := m4, pc := 0x1bf }) := by
      have hr9_r10 : r9_ .r10 = regs .r10 := by
        dsimp only [r9_, r8_, r7, r6, r5, r4]
        rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            hr3_oth .r10 (by decide) (by decide)]
        dsimp only [r2, r1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]
      unfold stepPolyFast; rw [dec_0x1bb]; dsimp only
      rw [hse0, hr9_r10]; rfl
    have s9_ : stepPolyFast rr wr poly1305FastBytes { regs := r10_, flags := f10, mem := m4, pc := 0x1bf } =
        some (.inl { regs := r11_, flags := f11, mem := m4, pc := 0x1c1 }) := by
      unfold stepPolyFast; rw [dec_0x1bf]; dsimp only [r11_, f11]; simp [BitVec.xor_self]
    have s10_ : stepPolyFast rr wr poly1305FastBytes { regs := r11_, flags := f11, mem := m4, pc := 0x1c1 } =
        some (.inl { regs := r11_, flags := f11, mem := m4, pc := 0x08c }) := by
      unfold stepPolyFast; rw [dec_0x1c1]; dsimp only; rw [hbt_blk]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_
      (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ (execPolyFastN_step s8_
        (execPolyFastN_step s9_ (execPolyFastN_step s10_ rfl)))))))))
  have hTotal := execPolyFastN_append rr wr poly1305FastBytes (4 + 5 * rem) 10 _ _ _
    (execPolyFastN_append rr wr poly1305FastBytes 4 (5 * rem) _ _ _ hpre4 hcopyExec) hpost10
  have hstepsEq : 4 + 5 * rem + 10 = 14 + 5 * rem := by omega
  rw [hstepsEq] at hTotal
  have hm4_val : m0.toNat + 2 ^ 64 * m1_w.toNat =
      leBytesToNat (readMemBytes mem (io + BitVec.ofNat 64 pos) rem ++ [1]) := by
    apply partial_scratch_leBytesToNat mem m4 (io + BitVec.ofNat 64 pos) (rsp0 - 64#64) rem hrem_pos hrem_lt
    · intro k hk
      unfold m4 writeU8Bv writeU8
      have hne : rsp0 - 64#64 + BitVec.ofNat 64 k ≠ rsp0 - 64#64 + BitVec.ofNat 64 rem := by
        intro h; have hn := congrArg BitVec.toNat h
        rw [addr_add_toNat _ k (by omega), addr_add_toNat _ rem (by omega)] at hn; omega
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.cond_false]
      have hposk : (io + BitVec.ofNat 64 pos) + BitVec.ofNat 64 k = io + BitVec.ofNat 64 (pos + k) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      rw [hposk]; exact hm3_cop k hk
    · unfold m4 writeU8Bv writeU8; simp
    · intro k hk1 hk2
      unfold m4 writeU8Bv writeU8
      have hne : rsp0 - 64#64 + BitVec.ofNat 64 k ≠ rsp0 - 64#64 + BitVec.ofNat 64 rem := by
        intro h; have hn := congrArg BitVec.toNat h
        rw [addr_add_toNat _ k (by omega), addr_add_toNat _ rem (by omega)] at hn; omega
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.cond_false]
      exact hm3_zer k (by omega) hk2
  have hm4_out : ∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → m4 a = mem a := by
    intro a ha
    unfold m4 writeU8Bv writeU8
    have hne : a ≠ rsp0 - 64#64 + BitVec.ofNat 64 rem := by
      intro h; subst h; apply ha
      rw [inRange_iff_nat _ _ _ hscr_nw, addr_add_toNat _ rem (by omega)]; simp; omega
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.cond_false]
    exact hm3_out a ha
  have hr11_other : ∀ g : Gpr, g ≠ .rax → g ≠ .rdx → g ≠ .rcx → g ≠ .rsp →
      g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → r11_ g = regs g := by
    intro g h1 h2 h3 h4 h5 h6 h7
    dsimp only [r11_, r10_, r9_, r8_, r7, r6, r5, r4]
    simp only [updateReg_ne _ _ h3, updateReg_ne _ _ h7, updateReg_ne _ _ h6, updateReg_ne _ _ h5,
      updateReg_ne _ _ h4, updateReg_ne _ _ h2, updateReg_ne _ _ h1]
    rw [hr3_oth g h1 h2]; dsimp only [r2, r1]
    rw [updateReg_ne _ _ h1, updateReg_ne _ _ h4]
  refine ⟨r11_, f11, m4, m0, m1_w, hTotal, ?_, hm4_val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm4_out⟩
  · have h8 : r11_ .r8 = a0 := by dsimp only [r11_, r10_, r9_, r8_]; simp [updateReg]
    have h9 : r11_ .r9 = a1 := by dsimp only [r11_, r10_, r9_]; simp [updateReg]
    have h10 : r11_ .r10 = a2 := by dsimp only [r11_, r10_]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
    rw [h8, h9, h10]; rfl
  · dsimp only [r11_]; exact updateReg_eq _ _ _
  · dsimp only [r11_, r10_, r9_, r8_, r7]; simp [updateReg]
  · exact hr11_other .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hr11_other .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hr11_other .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hr11_other .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hr11_other .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Helper 5.3: `exec_block_loop` (`0x06f → 0x103`, arbitrary `1 ≤ rem ≤ 1024`) -/

private theorem hbt_tail_eq : branchTarget32 0x079 0x00000108#32 = 0x181 := rfl
private theorem hbt_loop_eq : branchTarget32 0x103 0xffffff6c#32 = 0x06f := rfl

private theorem exec_block_loop_partial (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_io : (io, 1024#64) ∈ rr)
    (hrr_stk : (rsp0 - 64#64, 64#64) ∈ rr)
    (hwr_stk : (rsp0 - 64#64, 64#64) ∈ wr)
    (r0 r1 s1 : BitVec 64)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (hr1_4 : r1.toNat % 4 = 0) (hs1 : s1.toNat = 5 * (r1.toNat / 4))
    (rem pos : Nat) (hrem_pos : 1 ≤ rem) (hlt16 : rem < 16) (hlen : pos + rem ≤ 1024)
    (regs : RegFile) (flags : X86Flags) (mem : Mem)
    (hrdi : regs .rdi = ctx) (hrsi : regs .rsi = io + BitVec.ofNat 64 pos)
    (hrcx : regs .rcx = BitVec.ofNat 64 rem) (hrsp : regs .rsp = rsp0 - 48#64)
    (hr11 : regs .r11 = r0) (hr12 : regs .r12 = r1) (hr13 : regs .r13 = s1)
    (hh2 : (regs .r10).toNat ≤ 4) :
    ∃ n regs' flags' mem',
      execPolyFastN rr wr poly1305FastBytes n
        { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
        some { regs := regs', flags := flags', mem := mem', pc := 0x103 } ∧
      (regs' .r10).toNat ≤ 4 ∧
      limbsVal (regs' .r8) (regs' .r9) (regs' .r10) % poly1305Prime =
        poly1305Loop (r0.toNat + 2 ^ 64 * r1.toNat)
          (limbsVal (regs .r8) (regs .r9) (regs .r10) % poly1305Prime)
          (poly1305Blocks (rem + 1) (readMemBytes mem (io + BitVec.ofNat 64 pos) rem)) ∧
      regs' .rdi = ctx ∧ regs' .rbx = regs .rbx ∧ regs' .rsp = rsp0 - 48#64 ∧
      (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → mem' a = mem a) := by
  have hse10 : BitVec.signExtend 64 0x10#8 = 16#64 := rfl
  let fCmp := flagsOfSub (BitVec.ofNat 64 rem) 16#64
  have hsCmp : stepPolyFast rr wr poly1305FastBytes
      { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
      some (.inl { regs := regs, flags := fCmp, mem := mem, pc := 0x073 }) := by
    unfold stepPolyFast; rw [dec_0x06f]; dsimp only [fCmp]; rw [hse10, hrcx]
  have hjb_true : evalCond .ult fCmp = true := by
    simp only [evalCond, fCmp, flagsOfSub, decide_eq_true_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)]; omega
  have hsJb : stepPolyFast rr wr poly1305FastBytes
      { regs := regs, flags := fCmp, mem := mem, pc := 0x073 } =
      some (.inl { regs := regs, flags := fCmp, mem := mem, pc := 0x181 }) := by
    unfold stepPolyFast; rw [dec_0x073]; simp [hjb_true, hbt_tail_eq]
  rcases exec_partial_tail ctx io rsp0 pre rr wr hrr_io hrr_stk hwr_stk pos rem hrem_pos hlt16 hlen
      regs fCmp mem hrsi hrcx hrsp with
    ⟨rT, fT, mT, m0, m1, htailExec, haddT, hmVal, hrT_rcx, hrT_rsp, hrT_rdi, hrT_rbx,
     hrT_r11, hrT_r12, hrT_r13, hmT_out⟩
  rcases exec_do_block rr wr rT fT mT with
    ⟨rB, fB, hblkExec, hmulB, hrB_rdi, _, hrB_rcx, hrB_rbx, hrB_rsp, _, _, _⟩
  have hrcx0 : rB .rcx = 0#64 := by rw [hrB_rcx, hrT_rcx]
  have hsTest : stepPolyFast rr wr poly1305FastBytes
      { regs := rB, flags := fB, mem := mT, pc := 0x0fa } =
      some (.inl { regs := rB, flags := flagsOfTest 0#64, mem := mT, pc := 0x0fd }) := by
    unfold stepPolyFast; rw [dec_0x0fa]; dsimp only; rw [hrcx0, BitVec.and_self]
  have hne_false : evalCond .ne (flagsOfTest 0#64) = false := rfl
  have hsJne : stepPolyFast rr wr poly1305FastBytes
      { regs := rB, flags := flagsOfTest 0#64, mem := mT, pc := 0x0fd } =
      some (.inl { regs := rB, flags := flagsOfTest 0#64, mem := mT, pc := 0x103 }) := by
    unfold stepPolyFast; rw [dec_0x0fd]; dsimp only; rw [hne_false]; rfl
  have hExec := execPolyFastN_append rr wr poly1305FastBytes (2 + (14 + 5 * rem) + 34) 2 _ _ _
    (execPolyFastN_append rr wr poly1305FastBytes (2 + (14 + 5 * rem)) 34 _ _ _
      (execPolyFastN_append rr wr poly1305FastBytes 2 (14 + 5 * rem) _ _ _
        (execPolyFastN_step hsCmp (execPolyFastN_step hsJb rfl)) htailExec)
      hblkExec)
    (execPolyFastN_step hsTest (execPolyFastN_step hsJne rfl))
  have haddS := radix64AddBlock_sound (regs .r8) (regs .r9) (regs .r10) m0 m1 0#64 hh2 (Nat.zero_le 1)
  rw [← haddT] at haddS
  have hmulS := radix64MulReduce_sound r0 r1 s1 (rT .r8) (rT .r9) (rT .r10)
    haddS.1 hr0 hr1 hr1_4 hs1
  have hrT_r0 : rT .r11 = r0 := by rw [hrT_r11, hr11]
  have hrT_r1 : rT .r12 = r1 := by rw [hrT_r12, hr12]
  have hrT_s1 : rT .r13 = s1 := by rw [hrT_r13, hr13]
  rw [hrT_r0, hrT_r1, hrT_s1] at hmulB
  rw [← hmulB] at hmulS
  let msg := readMemBytes mem (io + BitVec.ofNat 64 pos) rem
  have hmsg_len : msg.length = rem := readMemBytes_len mem _ rem
  have hblks : poly1305Blocks (rem + 1) msg = [msg] := by
    cases hmsg : msg with
    | nil => rw [hmsg] at hmsg_len; simp at hmsg_len; omega
    | cons b bs =>
      have htake : (b :: bs).take 16 = b :: bs := List.take_of_length_le (by rw [← hmsg, hmsg_len]; omega)
      have hdrop : (b :: bs).drop 16 = [] := List.drop_eq_nil_of_le (by rw [← hmsg, hmsg_len]; omega)
      simp only [poly1305Blocks, htake, hdrop]
      cases rem with
      | zero => omega
      | succ rem' => rfl
  refine ⟨2 + (14 + 5 * rem) + 34 + 2, rB, flagsOfTest 0#64, mT, hExec, hmulS.1, ?_,
          by rw [hrB_rdi, hrT_rdi, hrdi], by rw [hrB_rbx, hrT_rbx], by rw [hrB_rsp, hrT_rsp], hmT_out⟩
  rw [hblks]
  simp only [poly1305Loop]
  rw [hmulS.2, haddS.2]
  have hlimbM : limbsVal m0 m1 0#64 = leBytesToNat (msg ++ [1]) := by
    unfold limbsVal; simp [hmVal, msg]
  rw [hlimbM]; simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]

private theorem exec_full_block_add7 (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_io : (io, 1024#64) ∈ rr)
    (rem pos : Nat) (hge16 : 16 ≤ rem) (hlen : pos + rem ≤ 1024)
    (regs : RegFile) (flags : X86Flags) (mem : Mem)
    (hrsi : regs .rsi = io + BitVec.ofNat 64 pos)
    (hrcx : regs .rcx = BitVec.ofNat 64 rem) :
    let m0 := readU64 mem (io + BitVec.ofNat 64 pos)
    let m1 := readU64 mem (io + BitVec.ofNat 64 pos + 8#64)
    ∃ regs' flags',
      execPolyFastN rr wr poly1305FastBytes 7
        { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
        some { regs := regs', flags := flags', mem := mem, pc := 0x08c } ∧
      (regs' .r8, regs' .r9, regs' .r10) =
        radix64AddBlock (regs .r8) (regs .r9) (regs .r10) m0 m1 1#64 ∧
      regs' .rsi = io + BitVec.ofNat 64 (pos + 16) ∧
      regs' .rcx = BitVec.ofNat 64 (rem - 16) ∧
      (∀ g : Gpr, g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → regs' g = regs g) := by
  dsimp only
  have hse10 : BitVec.signExtend 64 0x10#8 = 16#64 := rfl
  have hse0 : BitVec.signExtend 64 0x00#8 = 0#64 := rfl
  have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
  have hse8 : BitVec.signExtend 64 0x08#8 = 8#64 := rfl
  let fCmp := flagsOfSub (BitVec.ofNat 64 rem) 16#64
  have hsCmp : stepPolyFast rr wr poly1305FastBytes
      { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
      some (.inl { regs := regs, flags := fCmp, mem := mem, pc := 0x073 }) := by
    unfold stepPolyFast; rw [dec_0x06f]; dsimp only [fCmp]; rw [hse10, hrcx]
  have hjb_false : evalCond .ult fCmp = false := by
    simp only [evalCond, fCmp, flagsOfSub, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)]; omega
  have hsJb : stepPolyFast rr wr poly1305FastBytes
      { regs := regs, flags := fCmp, mem := mem, pc := 0x073 } =
      some (.inl { regs := regs, flags := fCmp, mem := mem, pc := 0x079 }) := by
    unfold stepPolyFast; rw [dec_0x073]; simp [hjb_false]
  have hio0 : inAnyRangeSpanB (io + BitVec.ofNat 64 pos) 8 rr = true :=
    inAnyRangeSpanB_of_subrange _ 8 io 1024#64 rr hrr_io pre.io_noWrap
      (by rw [addr_add_toNat io pos (by have := pre.io_noWrap; omega)]; omega)
      (by rw [addr_add_toNat io pos (by have := pre.io_noWrap; omega)]; simp only [BitVec.toNat_ofNat]; omega)
  have hio8 : inAnyRangeSpanB (io + BitVec.ofNat 64 pos + 8#64) 8 rr = true :=
    inAnyRangeSpanB_of_subrange _ 8 io 1024#64 rr hrr_io pre.io_noWrap
      (by rw [BitVec.add_assoc, show BitVec.ofNat 64 pos + 8#64 = BitVec.ofNat 64 (pos + 8) by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add],
            addr_add_toNat io (pos + 8) (by have := pre.io_noWrap; omega)]; omega)
      (by rw [BitVec.add_assoc, show BitVec.ofNat 64 pos + 8#64 = BitVec.ofNat 64 (pos + 8) by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add],
            addr_add_toNat io (pos + 8) (by have := pre.io_noWrap; omega)]; simp only [BitVec.toNat_ofNat]; omega)
  let m0 := readU64 mem (io + BitVec.ofNat 64 pos)
  let m1 := readU64 mem (io + BitVec.ofNat 64 pos + 8#64)
  let a0 := (bvAddC (regs .r8) m0).1
  let ca0 := (bvAddC (regs .r8) m0).2
  let a1 := (bvAdcC (regs .r9) m1 ca0).1
  let ca1 := (bvAdcC (regs .r9) m1 ca0).2
  let a2 := (bvAdcC (regs .r10) 1#64 ca1).1
  let r1_ := updateReg regs .r8 a0
  let r2_ := updateReg r1_ .r9 a1
  let r3_ := updateReg r2_ .r10 a2
  let r4_ := updateReg r3_ .rsi (io + BitVec.ofNat 64 (pos + 16))
  let r5_ := updateReg r4_ .rcx (BitVec.ofNat 64 (rem - 16))
  let f1_ := flagsOfAdd64 (regs .r8) m0
  let f2_ := flagsOfAdc64 (regs .r9) m1 ca0
  let f3_ := flagsOfAdc64 (regs .r10) 1#64 ca1
  let f4_ := flagsOfAdd64 (io + BitVec.ofNat 64 pos) 16#64
  let f5_ := flagsOfSub (BitVec.ofNat 64 rem) 16#64
  have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := regs, flags := fCmp, mem := mem, pc := 0x079 } =
      some (.inl { regs := r1_, flags := f1_, mem := mem, pc := 0x07c }) := by
    unfold stepPolyFast; rw [dec_0x079]; dsimp only [r1_, f1_, a0, m0, bvAddC]
    rw [hse0, hrsi, BitVec.add_zero, hio0]; simp only [↓reduceIte]
  have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := r1_, flags := f1_, mem := mem, pc := 0x07c } =
      some (.inl { regs := r2_, flags := f2_, mem := mem, pc := 0x080 }) := by
    have hr1_rsi : r1_ .rsi = io + BitVec.ofNat 64 pos := by
      dsimp only [r1_]; rw [updateReg_ne _ _ (by decide), hrsi]
    have hr1_r9 : r1_ .r9 = regs .r9 := by
      dsimp only [r1_]; rw [updateReg_ne _ _ (by decide)]
    unfold stepPolyFast; rw [dec_0x07c]; dsimp only
    rw [hse8, hr1_rsi, hio8]; simp only [↓reduceIte, hr1_r9]; rfl
  have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := r2_, flags := f2_, mem := mem, pc := 0x080 } =
      some (.inl { regs := r3_, flags := f3_, mem := mem, pc := 0x084 }) := by
    have hr2_r10 : r2_ .r10 = regs .r10 := by
      dsimp only [r2_, r1_]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]
    unfold stepPolyFast; rw [dec_0x080]; dsimp only
    rw [hse1, hr2_r10]; rfl
  have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := r3_, flags := f3_, mem := mem, pc := 0x084 } =
      some (.inl { regs := r4_, flags := f4_, mem := mem, pc := 0x088 }) := by
    unfold stepPolyFast; rw [dec_0x084]; dsimp only; rw [hse10]; dsimp only [r3_, r2_, r1_, r4_, f4_]
    rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrsi]
    have hadd16 : (io + BitVec.ofNat 64 pos) + 16#64 = io + BitVec.ofNat 64 (pos + 16) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [hadd16]
  have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := r4_, flags := f4_, mem := mem, pc := 0x088 } =
      some (.inl { regs := r5_, flags := f5_, mem := mem, pc := 0x08c }) := by
    unfold stepPolyFast; rw [dec_0x088]; dsimp only; rw [hse10]; dsimp only [r4_, r3_, r2_, r1_, r5_, f5_]
    rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
        updateReg_ne _ _ (by decide), hrcx]
    have hsub16 : BitVec.ofNat 64 rem - 16#64 = BitVec.ofNat 64 (rem - 16) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    rw [hsub16]
  have hFull7 : execPolyFastN rr wr poly1305FastBytes 7
      { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
      some { regs := r5_, flags := f5_, mem := mem, pc := 0x08c } :=
    execPolyFastN_step hsCmp (execPolyFastN_step hsJb (execPolyFastN_step s3_
      (execPolyFastN_step s4_ (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ rfl))))))
  refine ⟨r5_, f5_, hFull7, ?_, ?_, ?_, ?_⟩
  · have h8 : r5_ .r8 = a0 := by dsimp only [r5_, r4_, r3_, r2_, r1_]; simp [updateReg]
    have h9 : r5_ .r9 = a1 := by dsimp only [r5_, r4_, r3_, r2_]; simp [updateReg]
    have h10 : r5_ .r10 = a2 := by dsimp only [r5_, r4_, r3_]; simp [updateReg]
    rw [h8, h9, h10]; rfl
  · dsimp only [r5_, r4_]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
  · dsimp only [r5_]; exact updateReg_eq _ _ _
  · intro g h1 h2 h3 h4 h5; dsimp only [r5_, r4_, r3_, r2_, r1_]
    simp only [updateReg_ne _ _ h5, updateReg_ne _ _ h4, updateReg_ne _ _ h3, updateReg_ne _ _ h2, updateReg_ne _ _ h1]

private theorem exec_block_loop_full_step (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_io : (io, 1024#64) ∈ rr)
    (r0 r1 s1 : BitVec 64)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (hr1_4 : r1.toNat % 4 = 0) (hs1 : s1.toNat = 5 * (r1.toNat / 4))
    (rem pos : Nat) (hge16 : 16 ≤ rem) (hlen : pos + rem ≤ 1024)
    (regs : RegFile) (flags : X86Flags) (mem : Mem)
    (hrdi : regs .rdi = ctx) (hrsi : regs .rsi = io + BitVec.ofNat 64 pos)
    (hrcx : regs .rcx = BitVec.ofNat 64 rem) (hrsp : regs .rsp = rsp0 - 48#64)
    (hr11 : regs .r11 = r0) (hr12 : regs .r12 = r1) (hr13 : regs .r13 = s1)
    (hh2 : (regs .r10).toNat ≤ 4) :
    ∃ nStep rB fB,
      execPolyFastN rr wr poly1305FastBytes nStep
        { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
        some { regs := rB, flags := fB, mem := mem, pc := 0x0fa } ∧
      (rB .r10).toNat ≤ 4 ∧
      limbsVal (rB .r8) (rB .r9) (rB .r10) % poly1305Prime =
        ((limbsVal (regs .r8) (regs .r9) (regs .r10) % poly1305Prime +
            leBytesToNat (readMemBytes mem (io + BitVec.ofNat 64 pos) 16 ++ [1])) *
          (r0.toNat + 2 ^ 64 * r1.toNat)) % poly1305Prime ∧
      rB .rdi = ctx ∧ rB .rsi = io + BitVec.ofNat 64 (pos + 16) ∧
      rB .rcx = BitVec.ofNat 64 (rem - 16) ∧ rB .rbx = regs .rbx ∧
      rB .rsp = rsp0 - 48#64 ∧ rB .r11 = r0 ∧ rB .r12 = r1 ∧ rB .r13 = s1 := by
  let m0 := readU64 mem (io + BitVec.ofNat 64 pos)
  let m1 := readU64 mem (io + BitVec.ofNat 64 pos + 8#64)
  rcases exec_full_block_add7 ctx io rsp0 pre rr wr hrr_io rem pos hge16 hlen regs flags mem hrsi hrcx with
    ⟨r5_, f5_, hFull7, hr5_h, hr5_rsi, hr5_rcx, hr5_oth⟩
  rcases exec_do_block rr wr r5_ f5_ mem with
    ⟨rB, fB, hblkExec, hmulB, hrB_rdi, hrB_rsi, hrB_rcx, hrB_rbx, hrB_rsp, hrB_r11, hrB_r12, hrB_r13⟩
  have haddS := radix64AddBlock_sound (regs .r8) (regs .r9) (regs .r10) m0 m1 1#64 hh2 (Nat.le_refl 1)
  rw [← hr5_h] at haddS
  have hmulS := radix64MulReduce_sound r0 r1 s1 (r5_ .r8) (r5_ .r9) (r5_ .r10)
    haddS.1 hr0 hr1 hr1_4 hs1
  have hr5_r11 : r5_ .r11 = r0 := by rw [hr5_oth .r11 (by decide) (by decide) (by decide) (by decide) (by decide), hr11]
  have hr5_r12 : r5_ .r12 = r1 := by rw [hr5_oth .r12 (by decide) (by decide) (by decide) (by decide) (by decide), hr12]
  have hr5_r13 : r5_ .r13 = s1 := by rw [hr5_oth .r13 (by decide) (by decide) (by decide) (by decide) (by decide), hr13]
  rw [hr5_r11, hr5_r12, hr5_r13] at hmulB
  rw [← hmulB] at hmulS
  let blk16 := readMemBytes mem (io + BitVec.ofNat 64 pos) 16
  have hblk16_val : limbsVal m0 m1 1#64 = leBytesToNat (blk16 ++ [1]) := by
    rw [leBytesToNat_append, show blk16.length = 16 from readMemBytes_len _ _ 16]
    unfold limbsVal; dsimp only [m0, m1, blk16]
    rw [← readU64_pair_eq_leBytesToNat_16 mem (io + BitVec.ofNat 64 pos)]
    simp [leBytesToNat, Nat.shiftLeft_eq]
  have hstep_mod : limbsVal (rB .r8) (rB .r9) (rB .r10) % poly1305Prime =
      ((limbsVal (regs .r8) (regs .r9) (regs .r10) % poly1305Prime + leBytesToNat (blk16 ++ [1])) *
        (r0.toNat + 2 ^ 64 * r1.toNat)) % poly1305Prime := by
    rw [hmulS.2, haddS.2, hblk16_val]; simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  refine ⟨7 + 34, rB, fB, execPolyFastN_append rr wr poly1305FastBytes 7 34 _ _ _ hFull7 hblkExec,
          hmulS.1, hstep_mod,
          by rw [hrB_rdi, hr5_oth .rdi (by decide) (by decide) (by decide) (by decide) (by decide), hrdi],
          by rw [hrB_rsi, hr5_rsi],
          by rw [hrB_rcx, hr5_rcx],
          by rw [hrB_rbx, hr5_oth .rbx (by decide) (by decide) (by decide) (by decide) (by decide)],
          by rw [hrB_rsp, hr5_oth .rsp (by decide) (by decide) (by decide) (by decide) (by decide), hrsp],
          by rw [hrB_r11, hr5_r11],
          by rw [hrB_r12, hr5_r12],
          by rw [hrB_r13, hr5_r13]⟩

private theorem bv64_ofNat_ne_zero (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 1024) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have hnat := congrArg BitVec.toNat h
  have hlt : n < 2 ^ 64 := Nat.lt_of_le_of_lt h2 (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat
  exact Nat.ne_of_gt h1 hnat

private theorem poly1305Blocks_singleton_16 (mem : Mem) (addr : BitVec 64) :
    poly1305Blocks 17 (readMemBytes mem addr 16) = [readMemBytes mem addr 16] := by
  have hlen16 : (readMemBytes mem addr 16).length = 16 := readMemBytes_len _ _ 16
  cases hb : readMemBytes mem addr 16 with
  | nil => rw [hb] at hlen16; simp at hlen16
  | cons b bs =>
    have ht : (b :: bs).take 16 = b :: bs := List.take_of_length_le (by rw [← hb, hlen16]; omega)
    have hd : (b :: bs).drop 16 = [] := List.drop_eq_nil_of_le (by rw [← hb, hlen16]; omega)
    simp [poly1305Blocks, ht, hd]

private theorem poly1305Blocks_step_gt16 (mem : Mem) (io : BitVec 64) (pos rem : Nat) (hgt : 16 < rem) :
    poly1305Blocks (rem + 1) (readMemBytes mem (io + BitVec.ofNat 64 pos) rem) =
      readMemBytes mem (io + BitVec.ofNat 64 pos) 16 ::
        poly1305Blocks (rem - 16 + 1) (readMemBytes mem (io + BitVec.ofNat 64 (pos + 16)) (rem - 16)) := by
  let blk16 := readMemBytes mem (io + BitVec.ofNat 64 pos) 16
  let restMsg := readMemBytes mem (io + BitVec.ofNat 64 (pos + 16)) (rem - 16)
  have hmsg_split : readMemBytes mem (io + BitVec.ofNat 64 pos) rem = blk16 ++ restMsg := by
    unfold blk16 restMsg readMemBytes
    have h1 := readMemBytesAux_append mem (io + BitVec.ofNat 64 pos) 0 16 (rem - 16)
    have h2 := readMemBytesAux_shift mem (io + BitVec.ofNat 64 pos) 0 16 (rem - 16)
    have haddr16 : (io + BitVec.ofNat 64 pos) + BitVec.ofNat 64 16 = io + BitVec.ofNat 64 (pos + 16) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [haddr16] at h2
    simpa [show 16 + (rem - 16) = rem by omega, h2] using h1
  rw [hmsg_split]
  have hblk_len : blk16.length = 16 := readMemBytes_len _ _ 16
  cases hb : blk16 with
  | nil => rw [hb] at hblk_len; simp at hblk_len
  | cons b bs =>
    simp only [List.cons_append, poly1305Blocks]
    have hbl : (b :: bs).length = 16 := by rw [← hb, hblk_len]
    have ht : (b :: (bs ++ restMsg)).take 16 = b :: bs := by
      rw [← List.cons_append, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
    have hd : (b :: (bs ++ restMsg)).drop 16 = restMsg := by
      rw [← List.cons_append, List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [ht, hd]
    congr 1
    · exact hb.symm
    · exact poly1305Blocks_fuel_ge restMsg rem (rem - 16 + 1)
        (by rw [readMemBytes_len]; omega) (by rw [readMemBytes_len]; omega)

private theorem exec_loop_tail_exit (rr wr : List MemRange)
    (rB : RegFile) (fB : X86Flags) (mem : Mem) (hrcx0 : rB .rcx = 0#64) :
    execPolyFastN rr wr poly1305FastBytes 2
      { regs := rB, flags := fB, mem := mem, pc := 0x0fa } =
      some { regs := rB, flags := flagsOfTest 0#64, mem := mem, pc := 0x103 } := by
  have hsTest : stepPolyFast rr wr poly1305FastBytes
      { regs := rB, flags := fB, mem := mem, pc := 0x0fa } =
      some (.inl { regs := rB, flags := flagsOfTest 0#64, mem := mem, pc := 0x0fd }) := by
    unfold stepPolyFast; rw [dec_0x0fa]; dsimp only; rw [hrcx0, BitVec.and_self]
  have hne_false : evalCond .ne (flagsOfTest 0#64) = false := rfl
  have hsJne : stepPolyFast rr wr poly1305FastBytes
      { regs := rB, flags := flagsOfTest 0#64, mem := mem, pc := 0x0fd } =
      some (.inl { regs := rB, flags := flagsOfTest 0#64, mem := mem, pc := 0x103 }) := by
    unfold stepPolyFast; rw [dec_0x0fd]; dsimp only; rw [hne_false]; rfl
  exact execPolyFastN_step hsTest (execPolyFastN_step hsJne rfl)

private theorem exec_loop_tail_cont (rr wr : List MemRange)
    (rB : RegFile) (fB : X86Flags) (mem : Mem) (rem' : Nat)
    (h1 : 1 ≤ rem') (h2 : rem' ≤ 1024) (hrcx : rB .rcx = BitVec.ofNat 64 rem') :
    execPolyFastN rr wr poly1305FastBytes 2
      { regs := rB, flags := fB, mem := mem, pc := 0x0fa } =
      some { regs := rB, flags := flagsOfTest (BitVec.ofNat 64 rem'), mem := mem, pc := 0x06f } := by
  have hsTest : stepPolyFast rr wr poly1305FastBytes
      { regs := rB, flags := fB, mem := mem, pc := 0x0fa } =
      some (.inl { regs := rB, flags := flagsOfTest (BitVec.ofNat 64 rem'), mem := mem, pc := 0x0fd }) := by
    unfold stepPolyFast; rw [dec_0x0fa]; dsimp only; rw [hrcx, BitVec.and_self]
  have hrcx_nz : (BitVec.ofNat 64 rem' == 0#64) = false := bv64_ofNat_ne_zero rem' h1 h2
  have hne_true : evalCond .ne (flagsOfTest (BitVec.ofNat 64 rem')) = true := by
    unfold evalCond flagsOfTest; rw [hrcx_nz]; rfl
  have hsJne : stepPolyFast rr wr poly1305FastBytes
      { regs := rB, flags := flagsOfTest (BitVec.ofNat 64 rem'), mem := mem, pc := 0x0fd } =
      some (.inl { regs := rB, flags := flagsOfTest (BitVec.ofNat 64 rem'), mem := mem, pc := 0x06f }) := by
    unfold stepPolyFast; rw [dec_0x0fd]; dsimp only; rw [hne_true, hbt_loop_eq]; rfl
  exact execPolyFastN_step hsTest (execPolyFastN_step hsJne rfl)

private theorem bv64_sub16_zero : BitVec.ofNat 64 (16 - 16) = 0#64 := rfl

private theorem poly1305Loop_singleton (r acc : Nat) (blk : List Nat) :
    poly1305Loop r acc [blk] = ((acc + leBytesToNat (blk ++ [1])) * r) % poly1305Prime := rfl

private theorem poly1305Loop_cons (r acc : Nat) (blk : List Nat) (rest : List (List Nat)) :
    poly1305Loop r acc (blk :: rest) =
      poly1305Loop r (((acc + leBytesToNat (blk ++ [1])) * r) % poly1305Prime) rest := rfl

private theorem exec_block_loop_done (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_io : (io, 1024#64) ∈ rr)
    (r0 r1 s1 : BitVec 64)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (hr1_4 : r1.toNat % 4 = 0) (hs1 : s1.toNat = 5 * (r1.toNat / 4))
    (pos : Nat) (hlen : pos + 16 ≤ 1024)
    (regs : RegFile) (flags : X86Flags) (mem : Mem)
    (hrdi : regs .rdi = ctx) (hrsi : regs .rsi = io + BitVec.ofNat 64 pos)
    (hrcx : regs .rcx = BitVec.ofNat 64 16) (hrsp : regs .rsp = rsp0 - 48#64)
    (hr11 : regs .r11 = r0) (hr12 : regs .r12 = r1) (hr13 : regs .r13 = s1)
    (hh2 : (regs .r10).toNat ≤ 4) :
    ∃ n regs' flags' mem',
      execPolyFastN rr wr poly1305FastBytes n
        { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
        some { regs := regs', flags := flags', mem := mem', pc := 0x103 } ∧
      (regs' .r10).toNat ≤ 4 ∧
      limbsVal (regs' .r8) (regs' .r9) (regs' .r10) % poly1305Prime =
        poly1305Loop (r0.toNat + 2 ^ 64 * r1.toNat)
          (limbsVal (regs .r8) (regs .r9) (regs .r10) % poly1305Prime)
          (poly1305Blocks (16 + 1) (readMemBytes mem (io + BitVec.ofNat 64 pos) 16)) ∧
      regs' .rdi = ctx ∧ regs' .rbx = regs .rbx ∧ regs' .rsp = rsp0 - 48#64 ∧
      (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → mem' a = mem a) := by
  rcases exec_block_loop_full_step ctx io rsp0 pre rr wr hrr_io
      r0 r1 s1 hr0 hr1 hr1_4 hs1 16 pos (Nat.le_refl 16) hlen regs flags mem
      hrdi hrsi hrcx hrsp hr11 hr12 hr13 hh2 with
    ⟨nStep, rB, fB, hStep, hh2B, hstep_mod, hrB_rdi, _hrB_rsi, hrB_rcx, hrB_rbx, hrB_rsp, _hrB_r11, _hrB_r12, _hrB_r13⟩
  have hrcx0 : rB .rcx = 0#64 := by rw [hrB_rcx, bv64_sub16_zero]
  have hExec := execPolyFastN_append rr wr poly1305FastBytes nStep 2 _ _ _ hStep
    (exec_loop_tail_exit rr wr rB fB mem hrcx0)
  refine ⟨nStep + 2, rB, flagsOfTest 0#64, mem, hExec, hh2B, ?_, hrB_rdi, hrB_rbx, hrB_rsp, fun _ _ => rfl⟩
  rw [poly1305Blocks_singleton_16, poly1305Loop_singleton]
  exact hstep_mod

private theorem exec_block_loop_cont (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_io : (io, 1024#64) ∈ rr)
    (r0 r1 s1 : BitVec 64)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (hr1_4 : r1.toNat % 4 = 0) (hs1 : s1.toNat = 5 * (r1.toNat / 4))
    (rem pos : Nat) (hgt16 : 16 < rem) (hlen : pos + rem ≤ 1024)
    (regs : RegFile) (flags : X86Flags) (mem : Mem)
    (hrdi : regs .rdi = ctx) (hrsi : regs .rsi = io + BitVec.ofNat 64 pos)
    (hrcx : regs .rcx = BitVec.ofNat 64 rem) (hrsp : regs .rsp = rsp0 - 48#64)
    (hr11 : regs .r11 = r0) (hr12 : regs .r12 = r1) (hr13 : regs .r13 = s1)
    (hh2 : (regs .r10).toNat ≤ 4)
    (hRest : ∀ (rB : RegFile) (fB : X86Flags),
      rB .rdi = ctx → rB .rsi = io + BitVec.ofNat 64 (pos + 16) →
      rB .rcx = BitVec.ofNat 64 (rem - 16) → rB .rsp = rsp0 - 48#64 →
      rB .r11 = r0 → rB .r12 = r1 → rB .r13 = s1 → (rB .r10).toNat ≤ 4 →
      ∃ n regs' flags' mem',
        execPolyFastN rr wr poly1305FastBytes n
          { regs := rB, flags := fB, mem := mem, pc := 0x06f } =
          some { regs := regs', flags := flags', mem := mem', pc := 0x103 } ∧
        (regs' .r10).toNat ≤ 4 ∧
        limbsVal (regs' .r8) (regs' .r9) (regs' .r10) % poly1305Prime =
          poly1305Loop (r0.toNat + 2 ^ 64 * r1.toNat)
            (limbsVal (rB .r8) (rB .r9) (rB .r10) % poly1305Prime)
            (poly1305Blocks (rem - 16 + 1) (readMemBytes mem (io + BitVec.ofNat 64 (pos + 16)) (rem - 16))) ∧
        regs' .rdi = ctx ∧ regs' .rbx = rB .rbx ∧ regs' .rsp = rsp0 - 48#64 ∧
        (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → mem' a = mem a)) :
    ∃ n regs' flags' mem',
      execPolyFastN rr wr poly1305FastBytes n
        { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
        some { regs := regs', flags := flags', mem := mem', pc := 0x103 } ∧
      (regs' .r10).toNat ≤ 4 ∧
      limbsVal (regs' .r8) (regs' .r9) (regs' .r10) % poly1305Prime =
        poly1305Loop (r0.toNat + 2 ^ 64 * r1.toNat)
          (limbsVal (regs .r8) (regs .r9) (regs .r10) % poly1305Prime)
          (poly1305Blocks (rem + 1) (readMemBytes mem (io + BitVec.ofNat 64 pos) rem)) ∧
      regs' .rdi = ctx ∧ regs' .rbx = regs .rbx ∧ regs' .rsp = rsp0 - 48#64 ∧
      (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → mem' a = mem a) := by
  rcases exec_block_loop_full_step ctx io rsp0 pre rr wr hrr_io
      r0 r1 s1 hr0 hr1 hr1_4 hs1 rem pos (Nat.le_of_lt hgt16) hlen regs flags mem
      hrdi hrsi hrcx hrsp hr11 hr12 hr13 hh2 with
    ⟨nStep, rB, fB, hStep, hh2B, hstep_mod, hrB_rdi, hrB_rsi, hrB_rcx, hrB_rbx, hrB_rsp, hrB_r11, hrB_r12, hrB_r13⟩
  have hIter := execPolyFastN_append rr wr poly1305FastBytes nStep 2 _ _ _ hStep
    (exec_loop_tail_cont rr wr rB fB mem (rem - 16) (by omega) (by omega) hrB_rcx)
  rcases hRest rB (flagsOfTest (BitVec.ofNat 64 (rem - 16)))
      hrB_rdi hrB_rsi hrB_rcx hrB_rsp hrB_r11 hrB_r12 hrB_r13 hh2B with
    ⟨nRest, regs', flags', mem', hRestExec, hh2', hloop', hrdi', hrbx', hrsp', hmOut'⟩
  have hComb := execPolyFastN_append rr wr poly1305FastBytes (nStep + 2) nRest _ _ _ hIter hRestExec
  refine ⟨nStep + 2 + nRest, regs', flags', mem', hComb, hh2', ?_, hrdi',
          by rw [hrbx', hrB_rbx], hrsp', hmOut'⟩
  rw [poly1305Blocks_step_gt16 mem io pos rem hgt16, poly1305Loop_cons, ← hstep_mod]
  exact hloop'

private theorem nat_sub16_le_fuel (rem k : Nat) (h : rem ≤ 16 * (k + 1)) : rem - 16 ≤ 16 * k := by omega
private theorem nat_add16_sub16_le (pos rem : Nat) (h1 : 16 < rem) (h2 : pos + rem ≤ 1024) :
    (pos + 16) + (rem - 16) ≤ 1024 := by omega

private theorem exec_block_loop_by_fuel (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_io : (io, 1024#64) ∈ rr)
    (hrr_stk : (rsp0 - 64#64, 64#64) ∈ rr)
    (hwr_stk : (rsp0 - 64#64, 64#64) ∈ wr)
    (r0 r1 s1 : BitVec 64)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (hr1_4 : r1.toNat % 4 = 0) (hs1 : s1.toNat = 5 * (r1.toNat / 4)) :
    ∀ (fuel rem pos : Nat) (regs : RegFile) (flags : X86Flags) (mem : Mem),
      1 ≤ rem → rem ≤ 16 * fuel → pos + rem ≤ 1024 →
      regs .rdi = ctx →
      regs .rsi = io + BitVec.ofNat 64 pos →
      regs .rcx = BitVec.ofNat 64 rem →
      regs .rsp = rsp0 - 48#64 →
      regs .r11 = r0 → regs .r12 = r1 → regs .r13 = s1 →
      (regs .r10).toNat ≤ 4 →
      ∃ n regs' flags' mem',
        execPolyFastN rr wr poly1305FastBytes n
          { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
          some { regs := regs', flags := flags', mem := mem', pc := 0x103 } ∧
        (regs' .r10).toNat ≤ 4 ∧
        limbsVal (regs' .r8) (regs' .r9) (regs' .r10) % poly1305Prime =
          poly1305Loop (r0.toNat + 2 ^ 64 * r1.toNat)
            (limbsVal (regs .r8) (regs .r9) (regs .r10) % poly1305Prime)
            (poly1305Blocks (rem + 1) (readMemBytes mem (io + BitVec.ofNat 64 pos) rem)) ∧
        regs' .rdi = ctx ∧ regs' .rbx = regs .rbx ∧ regs' .rsp = rsp0 - 48#64 ∧
        (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → mem' a = mem a) := by
  intro fuel
  induction fuel with
  | zero => intro rem _ _ _ _ h1 h2; exact False.elim (Nat.not_le_of_gt h1 h2)
  | succ k ih =>
    intro rem pos regs flags mem hrem_pos hfuel hlen hrdi hrsi hrcx hrsp hr11 hr12 hr13 hh2
    by_cases hlt16 : rem < 16
    · exact exec_block_loop_partial ctx io rsp0 pre rr wr hrr_io hrr_stk hwr_stk
        r0 r1 s1 hr0 hr1 hr1_4 hs1 rem pos hrem_pos hlt16 hlen regs flags mem
        hrdi hrsi hrcx hrsp hr11 hr12 hr13 hh2
    · by_cases hdone : rem = 16
      · subst hdone
        exact exec_block_loop_done ctx io rsp0 pre rr wr hrr_io r0 r1 s1 hr0 hr1 hr1_4 hs1
          pos hlen regs flags mem hrdi hrsi hrcx hrsp hr11 hr12 hr13 hh2
      · have hgt16 : 16 < rem := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt16) (Ne.symm hdone)
        exact exec_block_loop_cont ctx io rsp0 pre rr wr hrr_io r0 r1 s1 hr0 hr1 hr1_4 hs1
          rem pos hgt16 hlen regs flags mem hrdi hrsi hrcx hrsp hr11 hr12 hr13 hh2
          (fun rB fB => ih (rem - 16) (pos + 16) rB fB mem
            (Nat.sub_pos_of_lt hgt16) (nat_sub16_le_fuel rem k hfuel)
            (nat_add16_sub16_le pos rem hgt16 hlen))

private theorem exec_block_loop (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_io : (io, 1024#64) ∈ rr)
    (hrr_stk : (rsp0 - 64#64, 64#64) ∈ rr)
    (hwr_stk : (rsp0 - 64#64, 64#64) ∈ wr)
    (r0 r1 s1 : BitVec 64)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (hr1_4 : r1.toNat % 4 = 0) (hs1 : s1.toNat = 5 * (r1.toNat / 4)) :
    ∀ (rem pos : Nat) (regs : RegFile) (flags : X86Flags) (mem : Mem),
      1 ≤ rem → pos + rem ≤ 1024 →
      regs .rdi = ctx →
      regs .rsi = io + BitVec.ofNat 64 pos →
      regs .rcx = BitVec.ofNat 64 rem →
      regs .rsp = rsp0 - 48#64 →
      regs .r11 = r0 → regs .r12 = r1 → regs .r13 = s1 →
      (regs .r10).toNat ≤ 4 →
      ∃ n regs' flags' mem',
        execPolyFastN rr wr poly1305FastBytes n
          { regs := regs, flags := flags, mem := mem, pc := 0x06f } =
          some { regs := regs', flags := flags', mem := mem', pc := 0x103 } ∧
        (regs' .r10).toNat ≤ 4 ∧
        limbsVal (regs' .r8) (regs' .r9) (regs' .r10) % poly1305Prime =
          poly1305Loop (r0.toNat + 2 ^ 64 * r1.toNat)
            (limbsVal (regs .r8) (regs .r9) (regs .r10) % poly1305Prime)
            (poly1305Blocks (rem + 1) (readMemBytes mem (io + BitVec.ofNat 64 pos) rem)) ∧
        regs' .rdi = ctx ∧ regs' .rbx = regs .rbx ∧ regs' .rsp = rsp0 - 48#64 ∧
        (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 16#64) → mem' a = mem a) :=
  fun rem pos regs flags mem hrem_pos hlen =>
    exec_block_loop_by_fuel ctx io rsp0 pre rr wr hrr_io hrr_stk hwr_stk
      r0 r1 s1 hr0 hr1 hr1_4 hs1 64 rem pos regs flags mem hrem_pos (by omega) hlen

/-! ### Helper 5.4: `exec_epilogue` (`0x176 → ret`) & `exec_finalize` (`0x103 → ret`) -/

private theorem exec_epilogue (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_stk : (rsp0 - 64#64, 64#64) ∈ rr)
    (regs0 regs : RegFile) (flags : X86Flags) (mem : Mem)
    (hrsp : regs .rsp = rsp0 - 48#64)
    (hs15 : readU64 mem (rsp0 - 48#64) = regs0 .r15)
    (hs14 : readU64 mem (rsp0 - 40#64) = regs0 .r14)
    (hs13 : readU64 mem (rsp0 - 32#64) = regs0 .r13)
    (hs12 : readU64 mem (rsp0 - 24#64) = regs0 .r12)
    (hsbp : readU64 mem (rsp0 - 16#64) = regs0 .rbp)
    (hsbx : readU64 mem (rsp0 - 8#64)  = regs0 .rbx) :
    ∃ stFin,
      execPolyFast rr wr poly1305FastBytes 7
        { regs := regs, flags := flags, mem := mem, pc := 0x176 } = some stFin ∧
      stFin.regs .rax = regs .rax ∧
      stFin.mem = mem ∧
      stFin.regs .rbx = regs0 .rbx ∧ stFin.regs .rbp = regs0 .rbp ∧
      stFin.regs .r12 = regs0 .r12 ∧ stFin.regs .r13 = regs0 .r13 ∧
      stFin.regs .r14 = regs0 .r14 ∧ stFin.regs .r15 = regs0 .r15 ∧
      stFin.regs .rsp = rsp0 := by
  have hstk64 : (rsp0 - 64#64).toNat = rsp0.toNat - 64 := addr_sub_toNat rsp0 64 pre.stack_ge
  have hstk_nw : (rsp0 - 64#64).toNat + 64 < 2 ^ 64 := by have := rsp0.isLt; omega
  have hsub_add8 : ∀ (k : Nat), 8 ≤ k → k ≤ 48 →
      (rsp0 - BitVec.ofNat 64 k) + 8#64 = rsp0 - BitVec.ofNat 64 (k - 8) := by
    intro k hk1 hk2
    have := pre.stack_ge
    apply BitVec.eq_of_toNat_eq
    have h1 := addr_sub_toNat rsp0 k (by omega)
    have h2 := addr_sub_toNat rsp0 (k - 8) (by omega)
    have hnw : (rsp0 - BitVec.ofNat 64 k).toNat + 8 < 2 ^ 64 := by have := rsp0.isLt; omega
    rw [addr_add_toNat _ 8 hnw, h1, h2]; omega
  have hspan_k : ∀ (k : Nat), 8 ≤ k → k ≤ 48 →
      inAnyRangeSpanB (rsp0 - BitVec.ofNat 64 k) 8 rr = true := by
    intro k hk1 hk2
    have := pre.stack_ge
    exact inAnyRangeSpanB_of_subrange _ 8 (rsp0 - 64#64) 64#64 rr hrr_stk hstk_nw
      (by rw [addr_sub_toNat rsp0 k (by omega), hstk64]; omega)
      (by rw [addr_sub_toNat rsp0 k (by omega), hstk64]; simp only [BitVec.toNat_ofNat]; omega)
  let r1 := updateReg (updateReg regs .r15 (regs0 .r15)) .rsp (rsp0 - 40#64)
  let r2 := updateReg (updateReg r1   .r14 (regs0 .r14)) .rsp (rsp0 - 32#64)
  let r3 := updateReg (updateReg r2   .r13 (regs0 .r13)) .rsp (rsp0 - 24#64)
  let r4 := updateReg (updateReg r3   .r12 (regs0 .r12)) .rsp (rsp0 - 16#64)
  let r5 := updateReg (updateReg r4   .rbp (regs0 .rbp)) .rsp (rsp0 - 8#64)
  let r6 := updateReg (updateReg r5   .rbx (regs0 .rbx)) .rsp rsp0
  let stFin : PolyFastState := { regs := r6, flags := flags, mem := mem, pc := 0x181 }
  have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regs, flags := flags, mem := mem, pc := 0x176 } =
      some (.inl { regs := r1, flags := flags, mem := mem, pc := 0x178 }) := by
    unfold stepPolyFast; rw [dec_0x176]; dsimp only [r1]
    rw [hrsp, hspan_k 48 (by omega) (by omega), hs15, hsub_add8 48 (by omega) (by omega)]; rfl
  have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := r1, flags := flags, mem := mem, pc := 0x178 } =
      some (.inl { regs := r2, flags := flags, mem := mem, pc := 0x17a }) := by
    unfold stepPolyFast; rw [dec_0x178]; dsimp only [r1, r2]
    rw [updateReg_eq, hspan_k 40 (by omega) (by omega), hs14, hsub_add8 40 (by omega) (by omega)]; rfl
  have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := r2, flags := flags, mem := mem, pc := 0x17a } =
      some (.inl { regs := r3, flags := flags, mem := mem, pc := 0x17c }) := by
    unfold stepPolyFast; rw [dec_0x17a]; dsimp only [r2, r3]
    rw [updateReg_eq, hspan_k 32 (by omega) (by omega), hs13, hsub_add8 32 (by omega) (by omega)]; rfl
  have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := r3, flags := flags, mem := mem, pc := 0x17c } =
      some (.inl { regs := r4, flags := flags, mem := mem, pc := 0x17e }) := by
    unfold stepPolyFast; rw [dec_0x17c]; dsimp only [r3, r4]
    rw [updateReg_eq, hspan_k 24 (by omega) (by omega), hs12, hsub_add8 24 (by omega) (by omega)]; rfl
  have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := r4, flags := flags, mem := mem, pc := 0x17e } =
      some (.inl { regs := r5, flags := flags, mem := mem, pc := 0x17f }) := by
    unfold stepPolyFast; rw [dec_0x17e]; dsimp only [r4, r5]
    rw [updateReg_eq, hspan_k 16 (by omega) (by omega), hsbp, hsub_add8 16 (by omega) (by omega)]; rfl
  have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := r5, flags := flags, mem := mem, pc := 0x17f } =
      some (.inl { regs := r6, flags := flags, mem := mem, pc := 0x180 }) := by
    unfold stepPolyFast; rw [dec_0x17f]; dsimp only [r5, r6]
    have h80 : (rsp0 - 8#64) + 8#64 = rsp0 := by
      simpa [BitVec.sub_zero] using hsub_add8 8 (by omega) (by omega)
    rw [updateReg_eq, hspan_k 8 (by omega) (by omega), hsbx, h80]; rfl
  have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := r6, flags := flags, mem := mem, pc := 0x180 } =
      some (.inr stFin) := by
    unfold stepPolyFast; rw [dec_0x180]
  have hExec := execPolyFast_append rr wr poly1305FastBytes 6 1 _ _ _
    (execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_
      (execPolyFastN_step s4_ (execPolyFastN_step s5_ (execPolyFastN_step s6_ rfl))))))
    (execPolyFast_ret s7_)
  have hrbx : r6 .rbx = regs0 .rbx := by dsimp only [r6]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
  have hrbp : r6 .rbp = regs0 .rbp := by dsimp only [r6, r5]; simp [updateReg]
  have hr12 : r6 .r12 = regs0 .r12 := by dsimp only [r6, r5, r4]; simp [updateReg]
  have hr13 : r6 .r13 = regs0 .r13 := by dsimp only [r6, r5, r4, r3]; simp [updateReg]
  have hr14 : r6 .r14 = regs0 .r14 := by dsimp only [r6, r5, r4, r3, r2]; simp [updateReg]
  have hr15 : r6 .r15 = regs0 .r15 := by dsimp only [r6, r5, r4, r3, r2, r1]; simp [updateReg]
  have hrsp' : r6 .rsp = rsp0 := by dsimp only [r6]; exact updateReg_eq _ _ _
  have hrax' : r6 .rax = regs .rax := by
    dsimp only [r6, r5, r4, r3, r2, r1]; simp [updateReg]
  refine ⟨stFin, hExec, hrax', rfl, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp'⟩

private theorem exec_finalize_core (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_ctx : (ctx, 128#64) ∈ rr)
    (regs : RegFile) (flags : X86Flags) (mem : Mem)
    (hrdi : regs .rdi = ctx) :
    ∃ regs' flags',
      execPolyFastN rr wr poly1305FastBytes 19
        { regs := regs, flags := flags, mem := mem, pc := 0x103 } =
        some { regs := regs', flags := flags', mem := mem, pc := 0x142 } ∧
      (regs' .r8, regs' .r9) =
        radix64Finalize (regs .r8) (regs .r9) (regs .r10)
          (readU64 mem (ctx + 16#64)) (readU64 mem (ctx + 24#64)) ∧
      regs' .rdi = ctx ∧ regs' .rbx = regs .rbx ∧ regs' .rsp = regs .rsp := by
  let h0 := regs .r8
  let h1 := regs .r9
  let h2 := regs .r10
  let s0 := readU64 mem (ctx + 16#64)
  let s1 := readU64 mem (ctx + 24#64)
  have hse0 : BitVec.signExtend 64 0x00#8 = 0#64 := rfl
  have hse5 : BitVec.signExtend 64 0x05#8 = 5#64 := rfl
  have hse10 : BitVec.signExtend 64 0x10#8 = 16#64 := rfl
  have hse18 : BitVec.signExtend 64 0x18#8 = 24#64 := rfl
  have hctx16 : inAnyRangeSpanB (ctx + 16#64) 8 rr = true :=
    inAnyRangeSpanB_of_subrange _ 8 ctx 128#64 rr hrr_ctx pre.ctx_noWrap
      (by rw [addr_add_toNat ctx 16 (by have := pre.ctx_noWrap; omega)]; omega)
      (by rw [addr_add_toNat ctx 16 (by have := pre.ctx_noWrap; omega)]; simp only [BitVec.toNat_ofNat]; omega)
  have hctx24 : inAnyRangeSpanB (ctx + 24#64) 8 rr = true :=
    inAnyRangeSpanB_of_subrange _ 8 ctx 128#64 rr hrr_ctx pre.ctx_noWrap
      (by rw [addr_add_toNat ctx 24 (by have := pre.ctx_noWrap; omega)]; omega)
      (by rw [addr_add_toNat ctx 24 (by have := pre.ctx_noWrap; omega)]; simp only [BitVec.toNat_ofNat]; omega)
  let g0 := (bvAddC h0 5#64).1
  let c0 := (bvAddC h0 5#64).2
  let g1 := (bvAdcC h1 0#64 c0).1
  let c1 := (bvAdcC h1 0#64 c0).2
  let g2 := (bvAdcC h2 0#64 c1).1
  let useG := g2 >>> 2
  let mask := 0#64 - useG
  let f0 := h0 ^^^ ((g0 ^^^ h0) &&& mask)
  let f1 := h1 ^^^ ((g1 ^^^ h1) &&& mask)
  let t0 := (bvAddC f0 s0).1
  let cs := (bvAddC f0 s0).2
  let t1 := (bvAdcC f1 s1 cs).1
  -- Part A (9 steps: 0x103 → 0x122): compute g0, g1, g2, useG, mask
  let r1 := updateReg regs .rax h0
  let r2 := updateReg r1 .rdx h1
  let r3 := updateReg r2 .r11 h2
  let r4 := updateReg r3 .rax g0
  let r5 := updateReg r4 .rdx g1
  let r6 := updateReg r5 .r11 g2
  let r7 := updateReg r6 .r11 useG
  let r8_ := updateReg r7 .r12 0#64
  let r9_ := updateReg r8_ .r12 mask
  let f4 := flagsOfAdd64 h0 5#64
  let f5 := flagsOfAdc64 h1 0#64 c0
  let f6 := flagsOfAdc64 h2 0#64 c1
  let f7 := flagsOfTest useG
  let f8 := flagsOfXor32 0#32
  let f9 := flagsOfSub 0#64 useG
  have hPartA : execPolyFastN rr wr poly1305FastBytes 9
      { regs := regs, flags := flags, mem := mem, pc := 0x103 } =
      some { regs := r9_, flags := f9, mem := mem, pc := 0x122 } := by
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regs, flags := flags, mem := mem, pc := 0x103 } =
        some (.inl { regs := r1, flags := flags, mem := mem, pc := 0x106 }) := by
      unfold stepPolyFast; rw [dec_0x103]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := r1, flags := flags, mem := mem, pc := 0x106 } =
        some (.inl { regs := r2, flags := flags, mem := mem, pc := 0x109 }) := by
      unfold stepPolyFast; rw [dec_0x106]; dsimp only [r1, r2]; rw [updateReg_ne _ _ (by decide)]
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := r2, flags := flags, mem := mem, pc := 0x109 } =
        some (.inl { regs := r3, flags := flags, mem := mem, pc := 0x10c }) := by
      unfold stepPolyFast; rw [dec_0x109]; dsimp only [r2, r1, r3]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := r3, flags := flags, mem := mem, pc := 0x10c } =
        some (.inl { regs := r4, flags := f4, mem := mem, pc := 0x110 }) := by
      unfold stepPolyFast; rw [dec_0x10c]; dsimp only; rw [hse5]; dsimp only [r3, r2, r1, r4, f4, g0, bvAddC]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq]
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := r4, flags := f4, mem := mem, pc := 0x110 } =
        some (.inl { regs := r5, flags := f5, mem := mem, pc := 0x114 }) := by
      unfold stepPolyFast; rw [dec_0x110]; dsimp only; rw [hse0]
      dsimp only [r4, r3, r2, r5, f5, g1, c0, f4, flagsOfAdd64, bvAddC, bvAdcC]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq]; rfl
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := r5, flags := f5, mem := mem, pc := 0x114 } =
        some (.inl { regs := r6, flags := f6, mem := mem, pc := 0x118 }) := by
      unfold stepPolyFast; rw [dec_0x114]; dsimp only; rw [hse0]
      dsimp only [r5, r4, r3, r6, f6, g2, c1, f5, flagsOfAdc64, bvAdcC]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq]; rfl
    have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := r6, flags := f6, mem := mem, pc := 0x118 } =
        some (.inl { regs := r7, flags := f7, mem := mem, pc := 0x11c }) := by
      unfold stepPolyFast; rw [dec_0x118]; dsimp only [r6, r7, f7, useG]; rw [updateReg_eq]; rfl
    have s8_ : stepPolyFast rr wr poly1305FastBytes { regs := r7, flags := f7, mem := mem, pc := 0x11c } =
        some (.inl { regs := r8_, flags := f8, mem := mem, pc := 0x11f }) := by
      unfold stepPolyFast; rw [dec_0x11c]; dsimp only [r8_, f8]; simp [BitVec.xor_self]
    have s9_ : stepPolyFast rr wr poly1305FastBytes { regs := r8_, flags := f8, mem := mem, pc := 0x11f } =
        some (.inl { regs := r9_, flags := f9, mem := mem, pc := 0x122 }) := by
      unfold stepPolyFast; rw [dec_0x11f]; dsimp only [r8_, r7, r9_, f9, mask]
      rw [updateReg_eq, updateReg_ne _ _ (by decide), updateReg_eq]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_
      (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ (execPolyFastN_step s8_
        (execPolyFastN_step s9_ rfl))))))))
  have hr9_rax : r9_ .rax = g0 := by dsimp only [r9_, r8_, r7, r6, r5, r4]; simp [updateReg]
  have hr9_rdx : r9_ .rdx = g1 := by dsimp only [r9_, r8_, r7, r6, r5]; simp [updateReg]
  have hr9_r12 : r9_ .r12 = mask := by dsimp only [r9_]; exact updateReg_eq _ _ _
  have hr9_oth : ∀ g : Gpr, g ≠ .rax → g ≠ .rdx → g ≠ .r11 → g ≠ .r12 → r9_ g = regs g := by
    intro g h1 h2 h3 h4; dsimp only [r9_, r8_, r7, r6, r5, r4, r3, r2, r1]
    simp only [updateReg_ne _ _ h4, updateReg_ne _ _ h3, updateReg_ne _ _ h2, updateReg_ne _ _ h1]
  -- Part B (10 steps: 0x122 → 0x142): branchless select (f0, f1) + add (s0, s1)
  let rB1 := updateReg r9_ .rax (g0 ^^^ h0)
  let rB2 := updateReg rB1 .rax ((g0 ^^^ h0) &&& mask)
  let rB3 := updateReg rB2 .r8 f0
  let rB4 := updateReg rB3 .rdx (g1 ^^^ h1)
  let rB5 := updateReg rB4 .rdx ((g1 ^^^ h1) &&& mask)
  let rB6 := updateReg rB5 .r9 f1
  let rB7 := updateReg rB6 .rax s0
  let rB8 := updateReg rB7 .rdx s1
  let rB9 := updateReg rB8 .r8 t0
  let rB10 := updateReg rB9 .r9 t1
  let fB1 := flagsOfTest (g0 ^^^ h0)
  let fB2 := flagsOfTest ((g0 ^^^ h0) &&& mask)
  let fB3 := flagsOfTest f0
  let fB4 := flagsOfTest (g1 ^^^ h1)
  let fB5 := flagsOfTest ((g1 ^^^ h1) &&& mask)
  let fB6 := flagsOfTest f1
  let fB9 := flagsOfAdd64 f0 s0
  let fB10 := flagsOfAdc64 f1 s1 cs
  have hPartB : execPolyFastN rr wr poly1305FastBytes 10
      { regs := r9_, flags := f9, mem := mem, pc := 0x122 } =
      some { regs := rB10, flags := fB10, mem := mem, pc := 0x142 } := by
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := r9_, flags := f9, mem := mem, pc := 0x122 } =
        some (.inl { regs := rB1, flags := fB1, mem := mem, pc := 0x125 }) := by
      unfold stepPolyFast; rw [dec_0x122]; dsimp only [rB1, fB1]
      rw [hr9_rax, hr9_oth .r8 (by decide) (by decide) (by decide) (by decide)]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := rB1, flags := fB1, mem := mem, pc := 0x125 } =
        some (.inl { regs := rB2, flags := fB2, mem := mem, pc := 0x128 }) := by
      unfold stepPolyFast; rw [dec_0x125]; dsimp only [rB1, rB2, fB2]
      rw [updateReg_eq, updateReg_ne _ _ (by decide), hr9_r12]
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := rB2, flags := fB2, mem := mem, pc := 0x128 } =
        some (.inl { regs := rB3, flags := fB3, mem := mem, pc := 0x12b }) := by
      unfold stepPolyFast; rw [dec_0x128]; dsimp only [rB2, rB1, rB3, fB3, f0]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hr9_oth .r8 (by decide) (by decide) (by decide) (by decide), updateReg_eq]
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := rB3, flags := fB3, mem := mem, pc := 0x12b } =
        some (.inl { regs := rB4, flags := fB4, mem := mem, pc := 0x12e }) := by
      unfold stepPolyFast; rw [dec_0x12b]; dsimp only [rB3, rB2, rB1, rB4, fB4]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hr9_rdx, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          hr9_oth .r9 (by decide) (by decide) (by decide) (by decide)]
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := rB4, flags := fB4, mem := mem, pc := 0x12e } =
        some (.inl { regs := rB5, flags := fB5, mem := mem, pc := 0x131 }) := by
      unfold stepPolyFast; rw [dec_0x12e]; dsimp only [rB4, rB3, rB2, rB1, rB5, fB5]
      rw [updateReg_eq, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hr9_r12]
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := rB5, flags := fB5, mem := mem, pc := 0x131 } =
        some (.inl { regs := rB6, flags := fB6, mem := mem, pc := 0x134 }) := by
      have hrB5_r9 : rB5 .r9 = h1 := by
        dsimp only [rB5, rB4, rB3, rB2, rB1]; simp [updateReg]
        exact hr9_oth .r9 (by decide) (by decide) (by decide) (by decide)
      have hrB5_rdx : rB5 .rdx = (g1 ^^^ h1) &&& mask := by
        dsimp only [rB5]; exact updateReg_eq _ _ _
      unfold stepPolyFast; rw [dec_0x131]; dsimp only
      rw [hrB5_r9, hrB5_rdx]
    have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := rB6, flags := fB6, mem := mem, pc := 0x134 } =
        some (.inl { regs := rB7, flags := fB6, mem := mem, pc := 0x138 }) := by
      have hrB6_rdi : rB6 .rdi = ctx := by
        dsimp only [rB6, rB5, rB4, rB3, rB2, rB1]; simp [updateReg]
        rw [hr9_oth .rdi (by decide) (by decide) (by decide) (by decide), hrdi]
      unfold stepPolyFast; rw [dec_0x134]; dsimp only
      rw [hse10, hrB6_rdi, hctx16]; rfl
    have s8_ : stepPolyFast rr wr poly1305FastBytes { regs := rB7, flags := fB6, mem := mem, pc := 0x138 } =
        some (.inl { regs := rB8, flags := fB6, mem := mem, pc := 0x13c }) := by
      have hrB7_rdi : rB7 .rdi = ctx := by
        dsimp only [rB7, rB6, rB5, rB4, rB3, rB2, rB1]; simp [updateReg]
        rw [hr9_oth .rdi (by decide) (by decide) (by decide) (by decide), hrdi]
      unfold stepPolyFast; rw [dec_0x138]; dsimp only
      rw [hse18, hrB7_rdi, hctx24]; rfl
    have s9_ : stepPolyFast rr wr poly1305FastBytes { regs := rB8, flags := fB6, mem := mem, pc := 0x13c } =
        some (.inl { regs := rB9, flags := fB9, mem := mem, pc := 0x13f }) := by
      unfold stepPolyFast; rw [dec_0x13c]; dsimp only [rB8, rB7, rB6, rB5, rB4, rB3, rB9, fB9, t0, bvAddC]
      simp [updateReg]
    have s10_ : stepPolyFast rr wr poly1305FastBytes { regs := rB9, flags := fB9, mem := mem, pc := 0x13f } =
        some (.inl { regs := rB10, flags := fB10, mem := mem, pc := 0x142 }) := by
      unfold stepPolyFast; rw [dec_0x13f]
      dsimp only [rB9, rB8, rB7, rB6, rB10, fB10, t1, cs, fB9, flagsOfAdd64, bvAddC, bvAdcC]
      simp [updateReg]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_
      (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ (execPolyFastN_step s8_
        (execPolyFastN_step s9_ (execPolyFastN_step s10_ rfl)))))))))
  refine ⟨rB10, fB10, execPolyFastN_append rr wr poly1305FastBytes 9 10 _ _ _ hPartA hPartB, ?_, ?_, ?_, ?_⟩
  · have h8 : rB10 .r8 = t0 := by dsimp only [rB10, rB9]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
    have h9 : rB10 .r9 = t1 := by dsimp only [rB10]; exact updateReg_eq _ _ _
    rw [h8, h9]; rfl
  · dsimp only [rB10, rB9, rB8, rB7, rB6, rB5, rB4, rB3, rB2, rB1]; simp [updateReg]
    rw [hr9_oth .rdi (by decide) (by decide) (by decide) (by decide), hrdi]
  · dsimp only [rB10, rB9, rB8, rB7, rB6, rB5, rB4, rB3, rB2, rB1]; simp [updateReg]
    exact hr9_oth .rbx (by decide) (by decide) (by decide) (by decide)
  · dsimp only [rB10, rB9, rB8, rB7, rB6, rB5, rB4, rB3, rB2, rB1]; simp [updateReg]
    exact hr9_oth .rsp (by decide) (by decide) (by decide) (by decide)

/-! ### Helper 5.5: Prologue & Saved Callee-Saved Stack Frame (`0x000 → 0x03e`) -/

private theorem exec_prologue_valid (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hwr_stk : (rsp0 - 64#64, 64#64) ∈ wr)
    (op : BitVec 64) (hop : op = 1#64 ∨ op = 2#64)
    (len : Nat) (hlen : len ≤ 1024)
    (regs0 : RegFile) (flags0 : X86Flags) (mem0 : Mem)
    (hrdi : regs0 .rdi = ctx) (hrsi : regs0 .rsi = io)
    (hrdx : regs0 .rdx = op) (hrcx : regs0 .rcx = BitVec.ofNat 64 len)
    (hrsp : regs0 .rsp = rsp0) :
    ∃ nPre regsP flagsP memP,
      execPolyFastN rr wr poly1305FastBytes nPre
        { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } =
        some { regs := regsP, flags := flagsP, mem := memP, pc := 0x03e } ∧
      regsP .rdi = ctx ∧ regsP .rsi = io ∧ regsP .rbx = op ∧
      regsP .rcx = BitVec.ofNat 64 len ∧ regsP .rsp = rsp0 - 48#64 ∧
      regsP .r8 = 0#64 ∧ regsP .r9 = 0#64 ∧ regsP .r10 = 0#64 ∧
      flagsP = flagsOfTest (BitVec.ofNat 64 len) ∧
      readU64 memP (rsp0 - 48#64) = regs0 .r15 ∧
      readU64 memP (rsp0 - 40#64) = regs0 .r14 ∧
      readU64 memP (rsp0 - 32#64) = regs0 .r13 ∧
      readU64 memP (rsp0 - 24#64) = regs0 .r12 ∧
      readU64 memP (rsp0 - 16#64) = regs0 .rbp ∧
      readU64 memP (rsp0 - 8#64)  = regs0 .rbx ∧
      (∀ a : BitVec 64, ¬inRange a (rsp0 - 48#64, 48#64) → memP a = mem0 a) := by
  have hstk64 : (rsp0 - 64#64).toNat = rsp0.toNat - 64 := addr_sub_toNat rsp0 64 pre.stack_ge
  have hstk48 : (rsp0 - 48#64).toNat = rsp0.toNat - 48 := addr_sub_toNat rsp0 48 (by have := pre.stack_ge; omega)
  have hstk_nw : (rsp0 - 64#64).toNat + 64 < 2 ^ 64 := by have := rsp0.isLt; omega
  have hsav_nw : (rsp0 - 48#64).toNat + 48 < 2 ^ 64 := by have := rsp0.isLt; omega
  have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
  have hse2 : BitVec.signExtend 64 0x02#8 = 2#64 := rfl
  have hse400 : BitVec.signExtend 64 0x00000400#32 = 1024#64 := rfl
  -- Dispatch op in {1, 2} to 0x014
  have hTo014 : ∃ nOp fOp,
      execPolyFastN rr wr poly1305FastBytes nOp
        { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } =
        some { regs := regs0, flags := fOp, mem := mem0, pc := 0x014 } := by
    rcases hop with rfl | rfl
    · refine ⟨2, flagsOfSub 1#64 1#64, ?_⟩
      have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } =
          some (.inl { regs := regs0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x004 }) := by
        unfold stepPolyFast; rw [dec_0x000]; dsimp only; rw [hse1, hrdx]
      have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := regs0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x004 } =
          some (.inl { regs := regs0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x014 }) := by
        unfold stepPolyFast; rw [dec_0x004]; rfl
      exact execPolyFastN_step s1_ (execPolyFastN_step s2_ rfl)
    · refine ⟨4, flagsOfSub 2#64 2#64, ?_⟩
      have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } =
          some (.inl { regs := regs0, flags := flagsOfSub 2#64 1#64, mem := mem0, pc := 0x004 }) := by
        unfold stepPolyFast; rw [dec_0x000]; dsimp only; rw [hse1, hrdx]
      have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := regs0, flags := flagsOfSub 2#64 1#64, mem := mem0, pc := 0x004 } =
          some (.inl { regs := regs0, flags := flagsOfSub 2#64 1#64, mem := mem0, pc := 0x006 }) := by
        unfold stepPolyFast; rw [dec_0x004]; rfl
      have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := regs0, flags := flagsOfSub 2#64 1#64, mem := mem0, pc := 0x006 } =
          some (.inl { regs := regs0, flags := flagsOfSub 2#64 2#64, mem := mem0, pc := 0x00a }) := by
        unfold stepPolyFast; rw [dec_0x006]; dsimp only; rw [hse2, hrdx]
      have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := regs0, flags := flagsOfSub 2#64 2#64, mem := mem0, pc := 0x00a } =
          some (.inl { regs := regs0, flags := flagsOfSub 2#64 2#64, mem := mem0, pc := 0x014 }) := by
        unfold stepPolyFast; rw [dec_0x00a]; rfl
      exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_ rfl)))
  rcases hTo014 with ⟨nOp, fOp, hOpExec⟩
  -- Length check 0x014 -> 0x025 (2 steps)
  let fLen := flagsOfSub (BitVec.ofNat 64 len) 1024#64
  have hjbe_true : evalCond .ule fLen = true := by
    simp only [evalCond, fLen, flagsOfSub, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hlt : (BitVec.ofNat 64 len).toNat = len := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
    have h1024 : (1024#64 : BitVec 64).toNat = 1024 := rfl
    by_cases h : len < 1024
    · exact Or.inl (by rw [hlt, h1024]; exact h)
    · exact Or.inr (by apply BitVec.eq_of_toNat_eq; rw [hlt, h1024]; omega)
  have hLen2 : execPolyFastN rr wr poly1305FastBytes 2
      { regs := regs0, flags := fOp, mem := mem0, pc := 0x014 } =
      some { regs := regs0, flags := fLen, mem := mem0, pc := 0x025 } := by
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regs0, flags := fOp, mem := mem0, pc := 0x014 } =
        some (.inl { regs := regs0, flags := fLen, mem := mem0, pc := 0x01b }) := by
      unfold stepPolyFast; rw [dec_0x014]; dsimp only; rw [hse400, hrcx]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := regs0, flags := fLen, mem := mem0, pc := 0x01b } =
        some (.inl { regs := regs0, flags := fLen, mem := mem0, pc := 0x025 }) := by
      unfold stepPolyFast; rw [dec_0x01b]; dsimp only; rw [hjbe_true]; rfl
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ rfl)
  -- Push 6 callee-saved regs (0x025 -> 0x02f, 6 steps) + mov rbx, rdx + zero r8/r9/r10 + test rcx (5 steps)
  have hsub8 : ∀ (k : Nat), k ≤ 40 →
      (rsp0 - BitVec.ofNat 64 k) - 8#64 = rsp0 - BitVec.ofNat 64 (k + 8) := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    have := pre.stack_ge
    have h1 := addr_sub_toNat rsp0 k (by omega)
    have h2 := addr_sub_toNat rsp0 (k + 8) (by omega)
    have h3 := addr_sub_toNat (rsp0 - BitVec.ofNat 64 k) 8 (by omega)
    rw [h3, h1, h2]; omega
  have hwr_k : ∀ (k : Nat), 8 ≤ k → k ≤ 48 →
      inAnyRangeSpanB (rsp0 - BitVec.ofNat 64 k) 8 wr = true := by
    intro k hk1 hk2
    have := pre.stack_ge
    exact inAnyRangeSpanB_of_subrange _ 8 (rsp0 - 64#64) 64#64 wr hwr_stk hstk_nw
      (by rw [addr_sub_toNat rsp0 k (by omega), hstk64]; omega)
      (by rw [addr_sub_toNat rsp0 k (by omega), hstk64]; simp only [BitVec.toNat_ofNat]; omega)
  let m1 := writeU64 mem0 (rsp0 - 8#64)  (regs0 .rbx)
  let m2 := writeU64 m1   (rsp0 - 16#64) (regs0 .rbp)
  let m3 := writeU64 m2   (rsp0 - 24#64) (regs0 .r12)
  let m4 := writeU64 m3   (rsp0 - 32#64) (regs0 .r13)
  let m5 := writeU64 m4   (rsp0 - 40#64) (regs0 .r14)
  let m6 := writeU64 m5   (rsp0 - 48#64) (regs0 .r15)
  let r1 := updateReg regs0 .rsp (rsp0 - 8#64)
  let r2 := updateReg r1 .rsp (rsp0 - 16#64)
  let r3 := updateReg r2 .rsp (rsp0 - 24#64)
  let r4 := updateReg r3 .rsp (rsp0 - 32#64)
  let r5 := updateReg r4 .rsp (rsp0 - 40#64)
  let r6 := updateReg r5 .rsp (rsp0 - 48#64)
  let r7 := updateReg r6 .rbx op
  let r8_ := updateReg r7 .r8 0#64
  let r9_ := updateReg r8_ .r9 0#64
  let r10_ := updateReg r9_ .r10 0#64
  have hPush6 : execPolyFastN rr wr poly1305FastBytes 6
      { regs := regs0, flags := fLen, mem := mem0, pc := 0x025 } =
      some { regs := r6, flags := fLen, mem := m6, pc := 0x02f } := by
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regs0, flags := fLen, mem := mem0, pc := 0x025 } =
        some (.inl { regs := r1, flags := fLen, mem := m1, pc := 0x026 }) := by
      unfold stepPolyFast; rw [dec_0x025]; dsimp only [r1, m1]; rw [hrsp, hwr_k 8 (by omega) (by omega)]; rfl
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := r1, flags := fLen, mem := m1, pc := 0x026 } =
        some (.inl { regs := r2, flags := fLen, mem := m2, pc := 0x027 }) := by
      unfold stepPolyFast; rw [dec_0x026]; dsimp only [r1, r2, m2]
      rw [updateReg_eq, hsub8 8 (by omega), hwr_k 16 (by omega) (by omega), updateReg_ne _ _ (by decide)]; rfl
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := r2, flags := fLen, mem := m2, pc := 0x027 } =
        some (.inl { regs := r3, flags := fLen, mem := m3, pc := 0x029 }) := by
      unfold stepPolyFast; rw [dec_0x027]; dsimp only [r2, r1, r3, m3]
      rw [updateReg_eq, hsub8 16 (by omega), hwr_k 24 (by omega) (by omega),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]; rfl
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := r3, flags := fLen, mem := m3, pc := 0x029 } =
        some (.inl { regs := r4, flags := fLen, mem := m4, pc := 0x02b }) := by
      unfold stepPolyFast; rw [dec_0x029]; dsimp only [r3, r2, r1, r4, m4]
      rw [updateReg_eq, hsub8 24 (by omega), hwr_k 32 (by omega) (by omega),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]; rfl
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := r4, flags := fLen, mem := m4, pc := 0x02b } =
        some (.inl { regs := r5, flags := fLen, mem := m5, pc := 0x02d }) := by
      unfold stepPolyFast; rw [dec_0x02b]; dsimp only [r4, r3, r2, r1, r5, m5]
      rw [updateReg_eq, hsub8 32 (by omega), hwr_k 40 (by omega) (by omega),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]; rfl
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := r5, flags := fLen, mem := m5, pc := 0x02d } =
        some (.inl { regs := r6, flags := fLen, mem := m6, pc := 0x02f }) := by
      unfold stepPolyFast; rw [dec_0x02d]; dsimp only [r5, r4, r3, r2, r1, r6, m6]
      rw [updateReg_eq, hsub8 40 (by omega), hwr_k 48 (by omega) (by omega),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]; rfl
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_
      (execPolyFastN_step s4_ (execPolyFastN_step s5_ (execPolyFastN_step s6_ rfl)))))
  have hInit5 : execPolyFastN rr wr poly1305FastBytes 5
      { regs := r6, flags := fLen, mem := m6, pc := 0x02f } =
      some { regs := r10_, flags := flagsOfTest (BitVec.ofNat 64 len), mem := m6, pc := 0x03e } := by
    have hr6_oth : ∀ g : Gpr, g ≠ .rsp → r6 g = regs0 g := by
      intro g hg; dsimp only [r6, r5, r4, r3, r2, r1]; simp only [updateReg_ne _ _ hg]
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := r6, flags := fLen, mem := m6, pc := 0x02f } =
        some (.inl { regs := r7, flags := fLen, mem := m6, pc := 0x032 }) := by
      unfold stepPolyFast; rw [dec_0x02f]; dsimp only [r7]; rw [hr6_oth .rdx (by decide), hrdx]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := r7, flags := fLen, mem := m6, pc := 0x032 } =
        some (.inl { regs := r8_, flags := flagsOfXor32 0#32, mem := m6, pc := 0x035 }) := by
      unfold stepPolyFast; rw [dec_0x032]; dsimp only [r8_]; simp [BitVec.xor_self]
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := r8_, flags := flagsOfXor32 0#32, mem := m6, pc := 0x035 } =
        some (.inl { regs := r9_, flags := flagsOfXor32 0#32, mem := m6, pc := 0x038 }) := by
      unfold stepPolyFast; rw [dec_0x035]; dsimp only [r9_]; simp [BitVec.xor_self]
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := r9_, flags := flagsOfXor32 0#32, mem := m6, pc := 0x038 } =
        some (.inl { regs := r10_, flags := flagsOfXor32 0#32, mem := m6, pc := 0x03b }) := by
      unfold stepPolyFast; rw [dec_0x038]; dsimp only [r10_]; simp [BitVec.xor_self]
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := r10_, flags := flagsOfXor32 0#32, mem := m6, pc := 0x03b } =
        some (.inl { regs := r10_, flags := flagsOfTest (BitVec.ofNat 64 len), mem := m6, pc := 0x03e }) := by
      unfold stepPolyFast; rw [dec_0x03b]; dsimp only [r10_, r9_, r8_, r7]
      simp [updateReg]
      rw [hr6_oth .rcx (by decide), hrcx]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_
      (execPolyFastN_step s4_ (execPolyFastN_step s5_ rfl))))
  have hComb := execPolyFastN_append rr wr poly1305FastBytes (nOp + 2 + 6) 5 _ _ _
    (execPolyFastN_append rr wr poly1305FastBytes (nOp + 2) 6 _ _ _
      (execPolyFastN_append rr wr poly1305FastBytes nOp 2 _ _ _ hOpExec hLen2) hPush6) hInit5
  -- Disjointness between distinct 8-byte push slots at rsp0 - 8, -16, -24, -32, -40, -48
  have hdisj_slot : ∀ (a b : Nat) (k : Nat), 8 ≤ a → a ≤ 48 → 8 ≤ b → b ≤ 48 →
      a + 8 ≤ b ∨ b + 8 ≤ a → k < 8 →
      ∀ j : Nat, j < 8 → rsp0 - BitVec.ofNat 64 a + BitVec.ofNat 64 k ≠
        rsp0 - BitVec.ofNat 64 b + BitVec.ofNat 64 j := by
    intro a b k ha1 ha2 hb1 hb2 hsep hk j hj heq
    have := pre.stack_ge
    have hn := congrArg BitVec.toNat heq
    have h1 := addr_sub_toNat rsp0 a (by omega)
    have h2 := addr_sub_toNat rsp0 b (by omega)
    rw [addr_add_toNat _ k (by have := rsp0.isLt; omega),
        addr_add_toNat _ j (by have := rsp0.isLt; omega), h1, h2] at hn
    omega
  have hr_slot : ∀ (m : Mem) (b a : Nat) (v : BitVec 64),
      8 ≤ a → a ≤ 48 → 8 ≤ b → b ≤ 48 → (a + 8 ≤ b ∨ b + 8 ≤ a) →
      readU64 (writeU64 m (rsp0 - BitVec.ofNat 64 b) v) (rsp0 - BitVec.ofNat 64 a) =
        readU64 m (rsp0 - BitVec.ofNat 64 a) := by
    intro m b a v ha1 ha2 hb1 hb2 hsep
    apply readU64_congr; intro k hk
    exact writeU64_outside_range m _ v _ (fun j hj => hdisj_slot a b k ha1 ha2 hb1 hb2 hsep hk j hj)
  have hs15 : readU64 m6 (rsp0 - 48#64) = regs0 .r15 := readU64_writeU64_eq m5 _ _
  have hs14 : readU64 m6 (rsp0 - 40#64) = regs0 .r14 := by
    rw [hr_slot m5 48 40 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact readU64_writeU64_eq m4 _ _
  have hs13 : readU64 m6 (rsp0 - 32#64) = regs0 .r13 := by
    rw [hr_slot m5 48 32 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m4 40 32 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact readU64_writeU64_eq m3 _ _
  have hs12 : readU64 m6 (rsp0 - 24#64) = regs0 .r12 := by
    rw [hr_slot m5 48 24 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m4 40 24 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m3 32 24 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact readU64_writeU64_eq m2 _ _
  have hsbp : readU64 m6 (rsp0 - 16#64) = regs0 .rbp := by
    rw [hr_slot m5 48 16 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m4 40 16 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m3 32 16 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m2 24 16 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact readU64_writeU64_eq m1 _ _
  have hsbx : readU64 m6 (rsp0 - 8#64) = regs0 .rbx := by
    rw [hr_slot m5 48 8 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m4 40 8 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m3 32 8 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m2 24 8 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hr_slot m1 16 8 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact readU64_writeU64_eq mem0 _ _
  have hm6_out : ∀ a : BitVec 64, ¬inRange a (rsp0 - 48#64, 48#64) → m6 a = mem0 a := by
    intro a ha
    have hout_slot : ∀ (k : Nat), 8 ≤ k → k ≤ 48 → ∀ j : Nat, j < 8 →
        a ≠ rsp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 j := by
      intro k hk1 hk2 j hj heq; subst heq; apply ha
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hsav_nw, addr_add_toNat _ j (by have := rsp0.isLt; rw [addr_sub_toNat rsp0 k (by omega)]; omega),
          addr_sub_toNat rsp0 k (by omega), hstk48]; simp; omega
    dsimp only [m6, m5, m4, m3, m2, m1]
    rw [writeU64_outside_range _ _ _ a (hout_slot 48 (by omega) (by omega)),
        writeU64_outside_range _ _ _ a (hout_slot 40 (by omega) (by omega)),
        writeU64_outside_range _ _ _ a (hout_slot 32 (by omega) (by omega)),
        writeU64_outside_range _ _ _ a (hout_slot 24 (by omega) (by omega)),
        writeU64_outside_range _ _ _ a (hout_slot 16 (by omega) (by omega)),
        writeU64_outside_range _ _ _ a (hout_slot 8 (by omega) (by omega))]
  refine ⟨nOp + 2 + 6 + 5, r10_, flagsOfTest (BitVec.ofNat 64 len), m6, hComb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl,
          hs15, hs14, hs13, hs12, hsbp, hsbx, hm6_out⟩
  · dsimp only [r10_, r9_, r8_, r7, r6, r5, r4, r3, r2, r1]; simp [updateReg]; exact hrdi
  · dsimp only [r10_, r9_, r8_, r7, r6, r5, r4, r3, r2, r1]; simp [updateReg]; exact hrsi
  · dsimp only [r10_, r9_, r8_, r7]; simp [updateReg]
  · dsimp only [r10_, r9_, r8_, r7, r6, r5, r4, r3, r2, r1]; simp [updateReg]; exact hrcx
  · dsimp only [r10_, r9_, r8_, r7, r6]; simp [updateReg]
  · dsimp only [r10_, r9_, r8_]; simp [updateReg]
  · dsimp only [r10_, r9_]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
  · dsimp only [r10_]; exact updateReg_eq _ _ _

/-! ### Helper 5.6: Shared Body (`0x000 → 0x103`) Producing Exact `poly1305Loop` Accumulator -/

private theorem exec_to_finalize (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (rr wr : List MemRange)
    (hrr_ctx : (ctx, 128#64) ∈ rr)
    (hrr_io : (io, 1024#64) ∈ rr)
    (hrr_stk : (rsp0 - 64#64, 64#64) ∈ rr)
    (hwr_stk : (rsp0 - 64#64, 64#64) ∈ wr)
    (op : BitVec 64) (hop : op = 1#64 ∨ op = 2#64)
    (len : Nat) (hlen : len ≤ 1024)
    (regs0 : RegFile) (flags0 : X86Flags) (mem0 : Mem)
    (hrdi : regs0 .rdi = ctx) (hrsi : regs0 .rsi = io)
    (hrdx : regs0 .rdx = op) (hrcx : regs0 .rcx = BitVec.ofNat 64 len)
    (hrsp : regs0 .rsp = rsp0) :
    ∃ n regsF flagsF memF,
      execPolyFastN rr wr poly1305FastBytes n
        { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } =
        some { regs := regsF, flags := flagsF, mem := memF, pc := 0x103 } ∧
      (regsF .r10).toNat ≤ 4 ∧
      limbsVal (regsF .r8) (regsF .r9) (regsF .r10) % poly1305Prime =
        poly1305Loop (clampR (leBytesToNat (readMemBytes mem0 ctx 16))) 0
          (poly1305Blocks (len + 1) (readMemBytes mem0 io len)) ∧
      regsF .rdi = ctx ∧ regsF .rbx = op ∧ regsF .rsp = rsp0 - 48#64 ∧
      readU64 memF (rsp0 - 48#64) = regs0 .r15 ∧
      readU64 memF (rsp0 - 40#64) = regs0 .r14 ∧
      readU64 memF (rsp0 - 32#64) = regs0 .r13 ∧
      readU64 memF (rsp0 - 24#64) = regs0 .r12 ∧
      readU64 memF (rsp0 - 16#64) = regs0 .rbp ∧
      readU64 memF (rsp0 - 8#64)  = regs0 .rbx ∧
      (∀ a : BitVec 64, ¬inRange a (rsp0 - 64#64, 64#64) → memF a = mem0 a) := by
  have hstk64 : (rsp0 - 64#64).toNat = rsp0.toNat - 64 := addr_sub_toNat rsp0 64 pre.stack_ge
  have hstk48 : (rsp0 - 48#64).toNat = rsp0.toNat - 48 := addr_sub_toNat rsp0 48 (by have := pre.stack_ge; omega)
  have hstk_nw : (rsp0 - 64#64).toNat + 64 < 2 ^ 64 := by have := rsp0.isLt; omega
  have hsav_nw : (rsp0 - 48#64).toNat + 48 < 2 ^ 64 := by have := rsp0.isLt; omega
  have hscr_nw : (rsp0 - 64#64).toNat + 16 < 2 ^ 64 := by have := rsp0.isLt; omega
  rcases exec_prologue_valid ctx io rsp0 pre rr wr hwr_stk op hop len hlen regs0 flags0 mem0
      hrdi hrsi hrdx hrcx hrsp with
    ⟨nPre, regsP, flagsP, memP, hPreExec, hrP_rdi, hrP_rsi, hrP_rbx, hrP_rcx, hrP_rsp,
     hrP_r8, hrP_r9, hrP_r10, hfP, hs15, hs14, hs13, hs12, hsbp, hsbx, hmP_out⟩
  cases len with
  | zero =>
    -- len = 0: je 0x103 taken immediately!
    have hbt : branchTarget32 0x044 0x000000bf#32 = 0x103 := rfl
    have hsJe : stepPolyFast rr wr poly1305FastBytes
        { regs := regsP, flags := flagsP, mem := memP, pc := 0x03e } =
        some (.inl { regs := regsP, flags := flagsP, mem := memP, pc := 0x103 }) := by
      unfold stepPolyFast; rw [dec_0x03e]; dsimp only; rw [hfP]; dsimp only [evalCond, flagsOfTest]; rw [hbt]; rfl
    have hExec := execPolyFastN_append rr wr poly1305FastBytes nPre 1 _ _ _ hPreExec (execPolyFastN_step hsJe rfl)
    refine ⟨nPre + 1, regsP, flagsP, memP, hExec, by rw [hrP_r10]; decide, ?_,
            hrP_rdi, hrP_rbx, hrP_rsp, hs15, hs14, hs13, hs12, hsbp, hsbx, ?_⟩
    · rw [hrP_r8, hrP_r9, hrP_r10]
      simp only [readMemBytes, readMemBytesAux, poly1305Blocks, poly1305Loop, limbsVal, BitVec.toNat_ofNat]
      exact Nat.zero_mod poly1305Prime
    · intro a ha; apply hmP_out; intro h48; apply ha
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hsav_nw, hstk48] at h48
      rw [inRange_iff_nat _ _ _ hstk_nw, hstk64]; simp at h48 ⊢; omega
  | succ len' =>
    -- 1 <= len' + 1 <= 1024: je 0x103 NOT taken -> load & clamp r (9 steps) -> exec_block_loop!
    have hnz : (BitVec.ofNat 64 (len' + 1) == 0#64) = false :=
      bv64_ofNat_ne_zero (len' + 1) (by omega) hlen
    have hsJe : stepPolyFast rr wr poly1305FastBytes
        { regs := regsP, flags := flagsP, mem := memP, pc := 0x03e } =
        some (.inl { regs := regsP, flags := flagsP, mem := memP, pc := 0x044 }) := by
      unfold stepPolyFast; rw [dec_0x03e]; dsimp only; rw [hfP]; dsimp only [evalCond, flagsOfTest]; simp [hnz]
    -- ctx[0..16) in memP equals mem0 (disjoint from [rsp0-48, rsp0))
    have hctx_eq : ∀ k : Nat, k < 16 → memP (ctx + BitVec.ofNat 64 k) = mem0 (ctx + BitVec.ofNat 64 k) := by
      intro k hk; apply hmP_out
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hsav_nw, addr_add_toNat ctx k (by have := pre.ctx_noWrap; omega), hstk48]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 48 < 2 ^ 64 by omega)]
      rcases pre.ctx_stk_disj with h1 | h2 <;> omega
    have hr0_eq : readU64 memP ctx = readU64 mem0 ctx :=
      readU64_congr memP mem0 ctx (fun k hk => hctx_eq k (by omega))
    have hr1_eq : readU64 memP (ctx + 8#64) = readU64 mem0 (ctx + 8#64) :=
      readU64_congr memP mem0 (ctx + 8#64) (fun k hk => by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 + k) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
        exact hctx_eq (8 + k) (by omega))
    have hctx0_in : inAnyRangeSpanB ctx 8 rr = true :=
      inAnyRangeSpanB_of_subrange _ 8 ctx 128#64 rr hrr_ctx pre.ctx_noWrap (by omega) (by simp only [BitVec.toNat_ofNat]; omega)
    have hctx8_in : inAnyRangeSpanB (ctx + 8#64) 8 rr = true :=
      inAnyRangeSpanB_of_subrange _ 8 ctx 128#64 rr hrr_ctx pre.ctx_noWrap
        (by rw [addr_add_toNat ctx 8 (by have := pre.ctx_noWrap; omega)]; omega)
        (by rw [addr_add_toNat ctx 8 (by have := pre.ctx_noWrap; omega)]; simp only [BitVec.toNat_ofNat]; omega)
    have hse0 : BitVec.signExtend 64 0x00#8 = 0#64 := rfl
    have hse8 : BitVec.signExtend 64 0x08#8 = 8#64 := rfl
    let w0 := readU64 mem0 ctx
    let w1 := readU64 mem0 (ctx + 8#64)
    let r0 := w0 &&& 0x0ffffffc0fffffff#64
    let r1 := w1 &&& 0x0ffffffc0ffffffc#64
    let s1 := (r1 >>> 2) + r1
    let rc1 := updateReg regsP .r11 w0
    let rc2 := updateReg rc1 .r12 w1
    let rc3 := updateReg rc2 .rax 0x0ffffffc0fffffff#64
    let rc4 := updateReg rc3 .r11 r0
    let rc5 := updateReg rc4 .rax 0x0ffffffc0ffffffc#64
    let rc6 := updateReg rc5 .r12 r1
    let rc7 := updateReg rc6 .r13 r1
    let rc8 := updateReg rc7 .r13 (r1 >>> 2)
    let rc9 := updateReg rc8 .r13 s1
    let fc4 := flagsOfTest r0
    let fc6 := flagsOfTest r1
    let fc8 := flagsOfTest (r1 >>> 2)
    let fc9 := flagsOfAdd64 (r1 >>> 2) r1
    have hClamp9 : execPolyFastN rr wr poly1305FastBytes 9
        { regs := regsP, flags := flagsP, mem := memP, pc := 0x044 } =
        some { regs := rc9, flags := fc9, mem := memP, pc := 0x06f } := by
      have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regsP, flags := flagsP, mem := memP, pc := 0x044 } =
          some (.inl { regs := rc1, flags := flagsP, mem := memP, pc := 0x047 }) := by
        unfold stepPolyFast; rw [dec_0x044]; dsimp only; rw [hse0, hrP_rdi, BitVec.add_zero, hctx0_in, hr0_eq]; rfl
      have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := rc1, flags := flagsP, mem := memP, pc := 0x047 } =
          some (.inl { regs := rc2, flags := flagsP, mem := memP, pc := 0x04b }) := by
        have hrc1_rdi : rc1 .rdi = ctx := by dsimp only [rc1]; rw [updateReg_ne _ _ (by decide), hrP_rdi]
        unfold stepPolyFast; rw [dec_0x047]; dsimp only
        rw [hse8, hrc1_rdi, hctx8_in, hr1_eq]; rfl
      have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := rc2, flags := flagsP, mem := memP, pc := 0x04b } =
          some (.inl { regs := rc3, flags := flagsP, mem := memP, pc := 0x055 }) := by
        unfold stepPolyFast; rw [dec_0x04b]
      have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := rc3, flags := flagsP, mem := memP, pc := 0x055 } =
          some (.inl { regs := rc4, flags := fc4, mem := memP, pc := 0x058 }) := by
        unfold stepPolyFast; rw [dec_0x055]; dsimp only [rc3, rc2, rc1, rc4, fc4, r0]
        rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq, updateReg_eq]
      have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := rc4, flags := fc4, mem := memP, pc := 0x058 } =
          some (.inl { regs := rc5, flags := fc4, mem := memP, pc := 0x062 }) := by
        unfold stepPolyFast; rw [dec_0x058]
      have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := rc5, flags := fc4, mem := memP, pc := 0x062 } =
          some (.inl { regs := rc6, flags := fc6, mem := memP, pc := 0x065 }) := by
        unfold stepPolyFast; rw [dec_0x062]; dsimp only [rc5, rc4, rc3, rc2, rc6, fc6, r1]
        simp [updateReg]
      have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := rc6, flags := fc6, mem := memP, pc := 0x065 } =
          some (.inl { regs := rc7, flags := fc6, mem := memP, pc := 0x068 }) := by
        unfold stepPolyFast; rw [dec_0x065]; dsimp only [rc6, rc7]; rw [updateReg_eq]
      have s8_ : stepPolyFast rr wr poly1305FastBytes { regs := rc7, flags := fc6, mem := memP, pc := 0x068 } =
          some (.inl { regs := rc8, flags := fc8, mem := memP, pc := 0x06c }) := by
        unfold stepPolyFast; rw [dec_0x068]; dsimp only [rc7, rc8, fc8]; rw [updateReg_eq]; rfl
      have s9_ : stepPolyFast rr wr poly1305FastBytes { regs := rc8, flags := fc8, mem := memP, pc := 0x06c } =
          some (.inl { regs := rc9, flags := fc9, mem := memP, pc := 0x06f }) := by
        unfold stepPolyFast; rw [dec_0x06c]; dsimp only [rc8, rc7, rc6, rc9, fc9, s1]
        rw [updateReg_eq, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq]
      exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_
        (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ (execPolyFastN_step s8_
          (execPolyFastN_step s9_ rfl))))))))
    rcases clamp_r_sound mem0 ctx with ⟨hr0_lt, hr1_lt, hr1_4, hs1_eq, hR_eq⟩
    have hrc9_oth : ∀ g : Gpr, g ≠ .rax → g ≠ .r11 → g ≠ .r12 → g ≠ .r13 → rc9 g = regsP g := by
      intro g h1 h2 h3 h4; dsimp only [rc9, rc8, rc7, rc6, rc5, rc4, rc3, rc2, rc1]
      simp only [updateReg_ne _ _ h4, updateReg_ne _ _ h3, updateReg_ne _ _ h2, updateReg_ne _ _ h1]
    rcases exec_block_loop ctx io rsp0 pre rr wr hrr_io hrr_stk hwr_stk r0 r1 s1 hr0_lt hr1_lt hr1_4 hs1_eq
        (len' + 1) 0 rc9 fc9 memP (by omega) (by omega)
        (by rw [hrc9_oth .rdi (by decide) (by decide) (by decide) (by decide), hrP_rdi])
        (by rw [hrc9_oth .rsi (by decide) (by decide) (by decide) (by decide), hrP_rsi]; simp [BitVec.add_zero])
        (by rw [hrc9_oth .rcx (by decide) (by decide) (by decide) (by decide), hrP_rcx])
        (by rw [hrc9_oth .rsp (by decide) (by decide) (by decide) (by decide), hrP_rsp])
        (by dsimp only [rc9, rc8, rc7, rc6, rc5, rc4]; simp [updateReg])
        (by dsimp only [rc9, rc8, rc7, rc6]; simp [updateReg])
        (by dsimp only [rc9]; exact updateReg_eq _ _ _)
        (by rw [hrc9_oth .r10 (by decide) (by decide) (by decide) (by decide), hrP_r10]; decide) with
      ⟨nLoop, regsF, flagsF, memF, hLoopExec, hh2F, hLoopVal, hrF_rdi, hrF_rbx, hrF_rsp, hmF_out⟩
    have hComb := execPolyFastN_append rr wr poly1305FastBytes (nPre + 1 + 9) nLoop _ _ _
      (execPolyFastN_append rr wr poly1305FastBytes (nPre + 1) 9 _ _ _
        (execPolyFastN_append rr wr poly1305FastBytes nPre 1 _ _ _ hPreExec (execPolyFastN_step hsJe rfl))
        hClamp9) hLoopExec
    -- memF agrees with memP on saved callee-saved slots [rsp0-48, rsp0) (disjoint from [rsp0-64, rsp0-48))
    have hsav_eq : ∀ k : Nat, 8 ≤ k → k ≤ 48 → readU64 memF (rsp0 - BitVec.ofNat 64 k) = readU64 memP (rsp0 - BitVec.ofNat 64 k) := by
      intro k hk1 hk2
      apply readU64_congr; intro j hj
      apply hmF_out
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hscr_nw,
          addr_add_toNat _ j (by have := rsp0.isLt; rw [addr_sub_toNat rsp0 k (by omega)]; omega),
          addr_sub_toNat rsp0 k (by omega), hstk64]; simp; omega
    -- readMemBytes memP io (len' + 1) = readMemBytes mem0 io (len' + 1)
    have hio_eq : readMemBytes memP (io + BitVec.ofNat 64 0) (len' + 1) = readMemBytes mem0 io (len' + 1) := by
      rw [BitVec.add_zero]
      apply readMemBytes_congr; intro k hk; apply hmP_out
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hsav_nw, addr_add_toNat io k (by have := pre.io_noWrap; omega), hstk48]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 48 < 2 ^ 64 by omega)]
      rcases pre.io_stk_disj with h1 | h2 <;> omega
    have hinit0 : limbsVal (rc9 .r8) (rc9 .r9) (rc9 .r10) % poly1305Prime = 0 := by
      rw [hrc9_oth .r8 (by decide) (by decide) (by decide) (by decide),
          hrc9_oth .r9 (by decide) (by decide) (by decide) (by decide),
          hrc9_oth .r10 (by decide) (by decide) (by decide) (by decide),
          hrP_r8, hrP_r9, hrP_r10]
      simp only [limbsVal, BitVec.toNat_ofNat]
      exact Nat.zero_mod poly1305Prime
    rw [hinit0, hR_eq, hio_eq] at hLoopVal
    refine ⟨nPre + 1 + 9 + nLoop, regsF, flagsF, memF, hComb, hh2F, hLoopVal, hrF_rdi,
            by rw [hrF_rbx, hrc9_oth .rbx (by decide) (by decide) (by decide) (by decide), hrP_rbx],
            hrF_rsp,
            by rw [hsav_eq 48 (by omega) (by omega), hs15],
            by rw [hsav_eq 40 (by omega) (by omega), hs14],
            by rw [hsav_eq 32 (by omega) (by omega), hs13],
            by rw [hsav_eq 24 (by omega) (by omega), hs12],
            by rw [hsav_eq 16 (by omega) (by omega), hsbp],
            by rw [hsav_eq 8 (by omega) (by omega), hsbx], ?_⟩
    intro a ha
    have hnot16 : ¬inRange a (rsp0 - 64#64, 16#64) := by
      intro h16; apply ha
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hscr_nw, hstk64] at h16
      rw [inRange_iff_nat _ _ _ hstk_nw, hstk64]; simp at h16 ⊢; omega
    have hnot48 : ¬inRange a (rsp0 - 48#64, 48#64) := by
      intro h48; apply ha
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hsav_nw, hstk48] at h48
      rw [inRange_iff_nat _ _ _ hstk_nw, hstk64]; simp at h48 ⊢; omega
    rw [hmF_out a hnot16, hmP_out a hnot48]

/-! ============================================================================
    SECTION 6: Top-Level Certified End-to-End Theorems, Fail-Closed Controls,
               RFC 8439 §2.5.2 KAT & Constructive Non-Vacuity
    ============================================================================ -/

/-- **Theorem (`poly1305Fast_invalid_op_fails_closed`)**:
Any unknown `op ∉ {1, 2}` returns `-44#64` (`NOBLE_CRYPTO_ERR_UNKNOWN_OP`) with ZERO
memory reads, ZERO memory writes (`wr = []`), ZERO stack touches, and exact System V
callee-saved + `rsp` preservation. -/
theorem poly1305Fast_invalid_op_fails_closed
    (regs0 : RegFile) (flags0 : X86Flags) (mem0 : Mem)
    (hne1 : regs0 .rdx ≠ 1#64) (hne2 : regs0 .rdx ≠ 2#64) :
    ∃ stFin,
      execPolyFast [] [] poly1305FastBytes 6
        { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } = some stFin ∧
      stFin.regs .rax = (-44#64 : BitVec 64) ∧
      stFin.mem = mem0 ∧
      sysvPreserved regs0 stFin.regs := by
  have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
  have hse2 : BitVec.signExtend 64 0x02#8 = 2#64 := rfl
  have hsed4 : BitVec.signExtend 64 0xffffffd4#32 = (-44#64 : BitVec 64) := rfl
  have hzf1 : (regs0 .rdx == 1#64) = false := beq_eq_false_iff_ne.mpr hne1
  have hzf2 : (regs0 .rdx == 2#64) = false := beq_eq_false_iff_ne.mpr hne2
  let f1 := flagsOfSub (regs0 .rdx) 1#64
  let f2 := flagsOfSub (regs0 .rdx) 2#64
  let rFin := updateReg regs0 .rax (-44#64 : BitVec 64)
  let stFin : PolyFastState := { regs := rFin, flags := f2, mem := mem0, pc := 0x014 }
  have s1_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } =
      some (.inl { regs := regs0, flags := f1, mem := mem0, pc := 0x004 }) := by
    unfold stepPolyFast; rw [dec_0x000]; dsimp only; rw [hse1]
  have s2_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := f1, mem := mem0, pc := 0x004 } =
      some (.inl { regs := regs0, flags := f1, mem := mem0, pc := 0x006 }) := by
    unfold stepPolyFast; rw [dec_0x004]; simp [evalCond, f1, flagsOfSub, hzf1]
  have s3_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := f1, mem := mem0, pc := 0x006 } =
      some (.inl { regs := regs0, flags := f2, mem := mem0, pc := 0x00a }) := by
    unfold stepPolyFast; rw [dec_0x006]; dsimp only; rw [hse2]
  have s4_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := f2, mem := mem0, pc := 0x00a } =
      some (.inl { regs := regs0, flags := f2, mem := mem0, pc := 0x00c }) := by
    unfold stepPolyFast; rw [dec_0x00a]; simp [evalCond, f2, flagsOfSub, hzf2]
  have s5_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := f2, mem := mem0, pc := 0x00c } =
      some (.inl { regs := rFin, flags := f2, mem := mem0, pc := 0x013 }) := by
    unfold stepPolyFast; rw [dec_0x00c]; dsimp only; rw [hsed4]
  have s6_ : stepPolyFast [] [] poly1305FastBytes { regs := rFin, flags := f2, mem := mem0, pc := 0x013 } =
      some (.inr stFin) := by
    unfold stepPolyFast; rw [dec_0x013]
  refine ⟨stFin, execPolyFast_append [] [] poly1305FastBytes 5 1 _ _ _
    (execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_
      (execPolyFastN_step s4_ (execPolyFastN_step s5_ rfl))))) (execPolyFast_ret s6_),
    by dsimp only [stFin, rFin]; exact updateReg_eq _ _ _, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [stFin, rFin]; exact updateReg_ne _ _ (by decide))

/-- **Theorem (`poly1305Fast_bad_len_fails_closed`)**:
For `op ∈ {1, 2}` and unsigned `len > 1024` (covering negative signed lengths and lengths `> 1024`),
returns `-1#64` (`NOBLE_CRYPTO_ERR_BAD_LEN`) with ZERO memory reads, ZERO memory writes (`wr = []`),
ZERO stack touches, and exact System V callee-saved + `rsp` preservation. -/
theorem poly1305Fast_bad_len_fails_closed
    (regs0 : RegFile) (flags0 : X86Flags) (mem0 : Mem)
    (hop : regs0 .rdx = 1#64 ∨ regs0 .rdx = 2#64)
    (hlen : (regs0 .rcx).toNat > 1024) :
    ∃ fuel stFin,
      execPolyFast [] [] poly1305FastBytes fuel
        { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } = some stFin ∧
      stFin.regs .rax = (-1#64 : BitVec 64) ∧
      stFin.mem = mem0 ∧
      sysvPreserved regs0 stFin.regs := by
  have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
  have hse2 : BitVec.signExtend 64 0x02#8 = 2#64 := rfl
  have hse400 : BitVec.signExtend 64 0x00000400#32 = 1024#64 := rfl
  have hseff : BitVec.signExtend 64 0xffffffff#32 = (-1#64 : BitVec 64) := rfl
  have hTo014 : ∃ nOp fOp,
      execPolyFastN [] [] poly1305FastBytes nOp
        { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } =
        some { regs := regs0, flags := fOp, mem := mem0, pc := 0x014 } := by
    rcases hop with h1 | h2
    · refine ⟨2, flagsOfSub 1#64 1#64, ?_⟩
      have s1_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } =
          some (.inl { regs := regs0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x004 }) := by
        unfold stepPolyFast; rw [dec_0x000]; dsimp only; rw [hse1, h1]
      have s2_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x004 } =
          some (.inl { regs := regs0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x014 }) := by
        unfold stepPolyFast; rw [dec_0x004]; rfl
      exact execPolyFastN_step s1_ (execPolyFastN_step s2_ rfl)
    · refine ⟨4, flagsOfSub 2#64 2#64, ?_⟩
      have s1_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := flags0, mem := mem0, pc := 0x000 } =
          some (.inl { regs := regs0, flags := flagsOfSub 2#64 1#64, mem := mem0, pc := 0x004 }) := by
        unfold stepPolyFast; rw [dec_0x000]; dsimp only; rw [hse1, h2]
      have s2_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := flagsOfSub 2#64 1#64, mem := mem0, pc := 0x004 } =
          some (.inl { regs := regs0, flags := flagsOfSub 2#64 1#64, mem := mem0, pc := 0x006 }) := by
        unfold stepPolyFast; rw [dec_0x004]; rfl
      have s3_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := flagsOfSub 2#64 1#64, mem := mem0, pc := 0x006 } =
          some (.inl { regs := regs0, flags := flagsOfSub 2#64 2#64, mem := mem0, pc := 0x00a }) := by
        unfold stepPolyFast; rw [dec_0x006]; dsimp only; rw [hse2, h2]
      have s4_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := flagsOfSub 2#64 2#64, mem := mem0, pc := 0x00a } =
          some (.inl { regs := regs0, flags := flagsOfSub 2#64 2#64, mem := mem0, pc := 0x014 }) := by
        unfold stepPolyFast; rw [dec_0x00a]; rfl
      exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_ rfl)))
  rcases hTo014 with ⟨nOp, fOp, hOpExec⟩
  let fLen := flagsOfSub (regs0 .rcx) 1024#64
  have hjbe_false : evalCond .ule fLen = false := by
    simp only [evalCond, fLen, flagsOfSub, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    constructor
    · change ¬((regs0 .rcx).toNat < 1024); omega
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  let rFin := updateReg regs0 .rax (-1#64 : BitVec 64)
  let stFin : PolyFastState := { regs := rFin, flags := fLen, mem := mem0, pc := 0x025 }
  have s1_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := fOp, mem := mem0, pc := 0x014 } =
      some (.inl { regs := regs0, flags := fLen, mem := mem0, pc := 0x01b }) := by
    unfold stepPolyFast; rw [dec_0x014]; dsimp only; rw [hse400]
  have s2_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := fLen, mem := mem0, pc := 0x01b } =
      some (.inl { regs := regs0, flags := fLen, mem := mem0, pc := 0x01d }) := by
    unfold stepPolyFast; rw [dec_0x01b]; dsimp only; rw [hjbe_false]; rfl
  have s3_ : stepPolyFast [] [] poly1305FastBytes { regs := regs0, flags := fLen, mem := mem0, pc := 0x01d } =
      some (.inl { regs := rFin, flags := fLen, mem := mem0, pc := 0x024 }) := by
    unfold stepPolyFast; rw [dec_0x01d]; dsimp only; rw [hseff]
  have s4_ : stepPolyFast [] [] poly1305FastBytes { regs := rFin, flags := fLen, mem := mem0, pc := 0x024 } =
      some (.inr stFin) := by
    unfold stepPolyFast; rw [dec_0x024]
  refine ⟨nOp + 3 + 1, stFin, execPolyFast_append [] [] poly1305FastBytes (nOp + 3) 1 _ _ _
    (execPolyFastN_append [] [] poly1305FastBytes nOp 3 _ _ _ hOpExec
      (execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ rfl))))
    (execPolyFast_ret s4_),
    by dsimp only [stFin, rFin]; exact updateReg_eq _ _ _, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [stFin, rFin]; exact updateReg_ne _ _ (by decide))

/-- **Theorem (`poly1305Fast_op1_mac_refines_rfc8439`)**:
ZERO-GAP End-to-End Machine-Code Refinement for `noble_poly1305_mac` (`op = 1`, MAC) over
ALL 32-byte keys, ALL message lengths `0 ≤ len ≤ 1024`, arbitrary `heapMem0`, and arbitrary
(possibly poisoned) caller `stackMem0`:
  - Halts cleanly via `ret` within finite fuel
  - Returns `16#64` in `rax`
  - Writes the EXACT 16-byte `NobleRfc8439Sem.poly1305Mac key msg` to `ctx[32..48)`
  - Preserves ALL memory outside `ctx[32..48) ∪ stack[rsp0 - 64, rsp0)` (including `ctx[0..32)`,
    `ctx[48..128)`, and ALL of `io[0..1024)`)
  - Preserves ALL 6 System V callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) and `rsp`. -/
theorem poly1305Fast_op1_mac_refines_rfc8439
    (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (len : Nat) (hlen : len ≤ 1024)
    (regs0 : RegFile) (flags0 : X86Flags) (heapMem0 stackMem0 : Mem)
    (hrdi : regs0 .rdi = ctx) (hrsi : regs0 .rsi = io)
    (hrdx : regs0 .rdx = 1#64) (hrcx : regs0 .rcx = BitVec.ofNat 64 len)
    (hrsp : regs0 .rsp = rsp0) :
    let initMem := mkPolyInitMem heapMem0 stackMem0 rsp0
    let rr : List MemRange := [(ctx, 128#64), (io, 1024#64), (rsp0 - 64#64, 64#64)]
    let wr : List MemRange := [(ctx + 32#64, 16#64), (rsp0 - 64#64, 64#64)]
    ∃ fuel stFin,
      execPolyFast rr wr poly1305FastBytes fuel
        { regs := regs0, flags := flags0, mem := initMem, pc := 0x000 } = some stFin ∧
      stFin.regs .rax = 16#64 ∧
      readMemBytes stFin.mem (ctx + 32#64) 16 =
        poly1305Mac (readMemBytes heapMem0 ctx 32) (readMemBytes heapMem0 io len) ∧
      memFramePreserved initMem stFin.mem wr ∧
      sysvPreserved regs0 stFin.regs := by
  dsimp only
  let initMem := mkPolyInitMem heapMem0 stackMem0 rsp0
  let rr : List MemRange := [(ctx, 128#64), (io, 1024#64), (rsp0 - 64#64, 64#64)]
  let wr : List MemRange := [(ctx + 32#64, 16#64), (rsp0 - 64#64, 64#64)]
  have hstk64 : (rsp0 - 64#64).toNat = rsp0.toNat - 64 := addr_sub_toNat rsp0 64 pre.stack_ge
  have hstk_nw : (rsp0 - 64#64).toNat + 64 < 2 ^ 64 := by have := rsp0.isLt; omega
  have hrr_ctx : (ctx, 128#64) ∈ rr := by simp [rr]
  have hrr_io  : (io, 1024#64) ∈ rr := by simp [rr]
  have hrr_stk : (rsp0 - 64#64, 64#64) ∈ rr := by simp [rr]
  have hwr_tag : (ctx + 32#64, 16#64) ∈ wr := by simp [wr]
  have hwr_stk : (rsp0 - 64#64, 64#64) ∈ wr := by simp [wr]
  rcases exec_to_finalize ctx io rsp0 pre rr wr hrr_ctx hrr_io hrr_stk hwr_stk
      1#64 (Or.inl rfl) len hlen regs0 flags0 initMem hrdi hrsi hrdx hrcx hrsp with
    ⟨nBody, regsF, flagsF, memF, hBodyExec, hh2F, hLoopVal, hrF_rdi, hrF_rbx, hrF_rsp,
     hs15, hs14, hs13, hs12, hsbp, hsbx, hmF_out⟩
  rcases exec_finalize_core ctx io rsp0 pre rr wr hrr_ctx regsF flagsF memF hrF_rdi with
    ⟨regsC, flagsC, hFinCore, hTagEq, hrC_rdi, hrC_rbx, hrC_rsp⟩
  -- op = 1 branch: 0x142 -> 0x176 (6 steps)
  have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
  have hse20 : BitVec.signExtend 64 0x20#8 = 32#64 := rfl
  have hse28 : BitVec.signExtend 64 0x28#8 = 40#64 := rfl
  have htag_nw : (ctx + 32#64).toNat + 16 < 2 ^ 64 := by
    rw [addr_add_toNat ctx 32 (by have := pre.ctx_noWrap; omega)]; have := pre.ctx_noWrap; omega
  have hwr32 : inAnyRangeSpanB (ctx + 32#64) 8 wr = true :=
    inAnyRangeSpanB_of_subrange _ 8 (ctx + 32#64) 16#64 wr hwr_tag htag_nw (by omega) (by simp only [BitVec.toNat_ofNat]; omega)
  have hwr40 : inAnyRangeSpanB (ctx + 40#64) 8 wr = true :=
    inAnyRangeSpanB_of_subrange _ 8 (ctx + 32#64) 16#64 wr hwr_tag htag_nw
      (by rw [addr_add_toNat ctx 40 (by have := pre.ctx_noWrap; omega),
              addr_add_toNat ctx 32 (by have := pre.ctx_noWrap; omega)]; omega)
      (by rw [addr_add_toNat ctx 40 (by have := pre.ctx_noWrap; omega),
              addr_add_toNat ctx 32 (by have := pre.ctx_noWrap; omega)]; simp only [BitVec.toNat_ofNat]; omega)
  let t0 := regsC .r8
  let t1 := regsC .r9
  let mT1 := writeU64 memF (ctx + 32#64) t0
  let mT2 := writeU64 mT1  (ctx + 40#64) t1
  let rM := updateReg regsC .rax 16#64
  have hMac6 : execPolyFastN rr wr poly1305FastBytes 6
      { regs := regsC, flags := flagsC, mem := memF, pc := 0x142 } =
      some { regs := rM, flags := flagsOfSub 1#64 1#64, mem := mT2, pc := 0x176 } := by
    have hbt_ep : branchTarget8 0x157 0x1f#8 = 0x176 := rfl
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regsC, flags := flagsC, mem := memF, pc := 0x142 } =
        some (.inl { regs := regsC, flags := flagsOfSub 1#64 1#64, mem := memF, pc := 0x146 }) := by
      unfold stepPolyFast; rw [dec_0x142]; dsimp only; rw [hse1, hrC_rbx, hrF_rbx]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := regsC, flags := flagsOfSub 1#64 1#64, mem := memF, pc := 0x146 } =
        some (.inl { regs := regsC, flags := flagsOfSub 1#64 1#64, mem := memF, pc := 0x148 }) := by
      unfold stepPolyFast; rw [dec_0x146]; rfl
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := regsC, flags := flagsOfSub 1#64 1#64, mem := memF, pc := 0x148 } =
        some (.inl { regs := regsC, flags := flagsOfSub 1#64 1#64, mem := mT1, pc := 0x14c }) := by
      unfold stepPolyFast; rw [dec_0x148]; dsimp only; rw [hse20, hrC_rdi, hwr32]; rfl
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := regsC, flags := flagsOfSub 1#64 1#64, mem := mT1, pc := 0x14c } =
        some (.inl { regs := regsC, flags := flagsOfSub 1#64 1#64, mem := mT2, pc := 0x150 }) := by
      unfold stepPolyFast; rw [dec_0x14c]; dsimp only; rw [hse28, hrC_rdi, hwr40]; rfl
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := regsC, flags := flagsOfSub 1#64 1#64, mem := mT2, pc := 0x150 } =
        some (.inl { regs := rM, flags := flagsOfSub 1#64 1#64, mem := mT2, pc := 0x155 }) := by
      unfold stepPolyFast; rw [dec_0x150]; rfl
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := rM, flags := flagsOfSub 1#64 1#64, mem := mT2, pc := 0x155 } =
        some (.inl { regs := rM, flags := flagsOfSub 1#64 1#64, mem := mT2, pc := 0x176 }) := by
      unfold stepPolyFast; rw [dec_0x155]; dsimp only; rw [hbt_ep]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_
      (execPolyFastN_step s4_ (execPolyFastN_step s5_ (execPolyFastN_step s6_ rfl)))))
  -- Saved callee-saved slots at [rsp0-48, rsp0) are disjoint from ctx+32 / ctx+40!
  have htag_disj_stk : ∀ (k : Nat), 8 ≤ k → k ≤ 48 →
      readU64 mT2 (rsp0 - BitVec.ofNat 64 k) = readU64 memF (rsp0 - BitVec.ofNat 64 k) := by
    intro k hk1 hk2
    apply readU64_congr; intro j hj
    have hneq : ∀ (off : Nat), off = 32 ∨ off = 40 → ∀ d : Nat, d < 8 →
        rsp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 j ≠ ctx + BitVec.ofNat 64 off + BitVec.ofNat 64 d := by
      intro off hoff d hd heq
      have hn := congrArg BitVec.toNat heq
      have h1 : (rsp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat = rsp0.toNat - k + j := by
        have := pre.stack_ge
        rw [addr_add_toNat _ j (by have := rsp0.isLt; rw [addr_sub_toNat rsp0 k (by omega)]; omega),
            addr_sub_toNat rsp0 k (by omega)]
      have h2 : (ctx + BitVec.ofNat 64 off + BitVec.ofNat 64 d).toNat = ctx.toNat + off + d := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 off + BitVec.ofNat 64 d = BitVec.ofNat 64 (off + d) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
        rw [addr_add_toNat ctx (off + d) (by have := pre.ctx_noWrap; omega)]; omega
      rw [h1, h2] at hn
      rcases pre.ctx_stk_disj with ha | hb <;> omega
    dsimp only [mT2, mT1]
    rw [writeU64_outside_range _ (ctx + 40#64) t1 _ (hneq 40 (Or.inr rfl)),
        writeU64_outside_range memF (ctx + 32#64) t0 _ (hneq 32 (Or.inl rfl))]
  rcases exec_epilogue ctx io rsp0 pre rr wr hrr_stk regs0 rM (flagsOfSub 1#64 1#64) mT2
      (by dsimp only [rM]; rw [updateReg_ne _ _ (by decide), hrC_rsp, hrF_rsp])
      (by rw [htag_disj_stk 48 (by omega) (by omega), hs15])
      (by rw [htag_disj_stk 40 (by omega) (by omega), hs14])
      (by rw [htag_disj_stk 32 (by omega) (by omega), hs13])
      (by rw [htag_disj_stk 24 (by omega) (by omega), hs12])
      (by rw [htag_disj_stk 16 (by omega) (by omega), hsbp])
      (by rw [htag_disj_stk 8 (by omega) (by omega), hsbx]) with
    ⟨stFin, hEpExec, hraxFin, hmemFin, hrbxF, hrbpF, hr12F, hr13F, hr14F, hr15F, hrspF⟩
  have hFullExec := execPolyFast_append rr wr poly1305FastBytes (nBody + 19 + 6) 7 _ _ _
    (execPolyFastN_append rr wr poly1305FastBytes (nBody + 19) 6 _ _ _
      (execPolyFastN_append rr wr poly1305FastBytes nBody 19 _ _ _ hBodyExec hFinCore) hMac6)
    hEpExec
  -- Connect mT2[ctx+32..ctx+48) to NobleRfc8439Sem.poly1305Mac!
  have hctx_init_eq : ∀ k : Nat, k < 32 → initMem (ctx + BitVec.ofNat 64 k) = heapMem0 (ctx + BitVec.ofNat 64 k) := by
    intro k hk; apply mkPolyInitMem_outside
    have := pre.stack_ge
    rw [inRange_iff_nat _ _ _ hstk_nw, addr_add_toNat ctx k (by have := pre.ctx_noWrap; omega), hstk64]
    simp only [BitVec.toNat_ofNat]; rcases pre.ctx_stk_disj with h1 | h2 <;> omega
  have hio_init_eq : ∀ k : Nat, k < len → initMem (io + BitVec.ofNat 64 k) = heapMem0 (io + BitVec.ofNat 64 k) := by
    intro k hk; apply mkPolyInitMem_outside
    have := pre.stack_ge
    rw [inRange_iff_nat _ _ _ hstk_nw, addr_add_toNat io k (by have := pre.io_noWrap; omega), hstk64]
    simp only [BitVec.toNat_ofNat]; rcases pre.io_stk_disj with h1 | h2 <;> omega
  have hctx_F_eq : ∀ k : Nat, k < 32 → memF (ctx + BitVec.ofNat 64 k) = heapMem0 (ctx + BitVec.ofNat 64 k) := by
    intro k hk
    have hnot : ¬inRange (ctx + BitVec.ofNat 64 k) (rsp0 - 64#64, 64#64) := by
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hstk_nw, addr_add_toNat ctx k (by have := pre.ctx_noWrap; omega), hstk64]
      simp only [BitVec.toNat_ofNat]; rcases pre.ctx_stk_disj with h1 | h2 <;> omega
    rw [hmF_out _ hnot, hctx_init_eq k hk]
  have hs0_eq : readU64 memF (ctx + 16#64) = readU64 heapMem0 (ctx + 16#64) :=
    readU64_congr memF heapMem0 (ctx + 16#64) (fun k hk => by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (16 + k) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
      exact hctx_F_eq (16 + k) (by omega))
  have hs1_eq : readU64 memF (ctx + 24#64) = readU64 heapMem0 (ctx + 24#64) :=
    readU64_congr memF heapMem0 (ctx + 24#64) (fun k hk => by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (24 + k) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
      exact hctx_F_eq (24 + k) (by omega))
  have hFinSound := radix64Finalize_sound (regsF .r8) (regsF .r9) (regsF .r10)
    (readU64 memF (ctx + 16#64)) (readU64 memF (ctx + 24#64)) hh2F
  rw [← hTagEq] at hFinSound
  -- Read back 16 bytes from mT2 at ctx + 32
  have hTagBytes : readMemBytes mT2 (ctx + 32#64) 16 = natToLeBytes 16 (t0.toNat + 2 ^ 64 * t1.toNat) := by
    have hsplit : readMemBytes mT2 (ctx + 32#64) 16 =
        readMemBytes mT2 (ctx + 32#64) 8 ++ readMemBytes mT2 (ctx + 40#64) 8 := by
      unfold readMemBytes
      have h1 := readMemBytesAux_append mT2 (ctx + 32#64) 0 8 8
      have h2 := readMemBytesAux_shift mT2 (ctx + 32#64) 0 8 8
      have h40 : (ctx + 32#64) + BitVec.ofNat 64 8 = ctx + 40#64 := by
        rw [BitVec.add_assoc]; congr 1
      rw [h40] at h2; simpa [h2] using h1
    have hlo : readMemBytes mT2 (ctx + 32#64) 8 = natToLeBytes 8 t0.toNat := by
      rw [readMemBytes_congr mT2 mT1 (ctx + 32#64) 8 (fun k hk => by
        apply writeU64_outside_range mT1 (ctx + 40#64) t1 _
        intro j hj heq
        have hn := congrArg BitVec.toNat heq
        have ha : (ctx + 32#64 + BitVec.ofNat 64 k).toNat = ctx.toNat + 32 + k := by
          rw [BitVec.add_assoc, show (32#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 + k) by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
          rw [addr_add_toNat ctx (32 + k) (by have := pre.ctx_noWrap; omega)]; omega
        have hb : (ctx + 40#64 + BitVec.ofNat 64 j).toNat = ctx.toNat + 40 + j := by
          rw [BitVec.add_assoc, show (40#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (40 + j) by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
          rw [addr_add_toNat ctx (40 + j) (by have := pre.ctx_noWrap; omega)]; omega
        rw [ha, hb] at hn; omega)]
      exact writeU64_readMemBytes_8 memF (ctx + 32#64) t0
    have hhi : readMemBytes mT2 (ctx + 40#64) 8 = natToLeBytes 8 t1.toNat :=
      writeU64_readMemBytes_8 mT1 (ctx + 40#64) t1
    rw [hsplit, hlo, hhi, natToLeBytes_16_eq_pair]
  -- Connect poly1305Mac slices of readMemBytes heapMem0 ctx 32
  have hKeySplit : readMemBytes heapMem0 ctx 32 =
      readMemBytes heapMem0 ctx 16 ++ readMemBytes heapMem0 (ctx + 16#64) 16 := by
    unfold readMemBytes
    have h1 := readMemBytesAux_append heapMem0 ctx 0 16 16
    have h2 := readMemBytesAux_shift heapMem0 ctx 0 16 16
    simpa [h2] using h1
  have hKeyTake : (readMemBytes heapMem0 ctx 32).take 16 = readMemBytes heapMem0 ctx 16 := by
    rw [hKeySplit, List.take_append_of_le_length (by rw [readMemBytes_len]; omega),
        List.take_of_length_le (by rw [readMemBytes_len]; omega)]
  have hKeyDrop : ((readMemBytes heapMem0 ctx 32).drop 16).take 16 = readMemBytes heapMem0 (ctx + 16#64) 16 := by
    rw [hKeySplit, List.drop_append_of_le_length (by rw [readMemBytes_len]; omega),
        List.drop_eq_nil_of_le (by rw [readMemBytes_len]; omega), List.nil_append,
        List.take_of_length_le (by rw [readMemBytes_len]; omega)]
  have hKey16 : readMemBytes initMem ctx 16 = readMemBytes heapMem0 ctx 16 :=
    readMemBytes_congr initMem heapMem0 ctx 16 (fun k hk => hctx_init_eq k (by omega))
  have hMsgEq : readMemBytes initMem io len = readMemBytes heapMem0 io len :=
    readMemBytes_congr initMem heapMem0 io len (fun k hk => hio_init_eq k hk)
  refine ⟨nBody + 19 + 6 + 7, stFin, hFullExec,
          by rw [hraxFin]; dsimp only [rM]; exact updateReg_eq _ _ _,
          ?_, execPolyFast_preserves_frame hFullExec,
          ⟨hrbxF, hrbpF, hr12F, hr13F, hr14F, hr15F, by rw [hrspF, hrsp]⟩⟩
  rw [hmemFin, hTagBytes, hFinSound, natToLeBytes_16_mod, hs0_eq, hs1_eq, hLoopVal, hKey16, hMsgEq]
  have h24 : (ctx + 16#64) + 8#64 = ctx + 24#64 := by rw [BitVec.add_assoc]; congr 1
  rw [← h24, readU64_pair_eq_leBytesToNat_16]
  unfold poly1305Mac
  rw [hKeyTake, hKeyDrop, readMemBytes_len]

/-- **Theorem (`poly1305Fast_op2_verify_refines_rfc8439`)**:
ZERO-GAP End-to-End Machine-Code Refinement for `noble_poly1305_mac` (`op = 2`, VERIFY) over
ALL 32-byte keys, ALL message lengths `0 ≤ len ≤ 1024`, ALL expected 16-byte tags in
`ctx[32..48)`, arbitrary `heapMem0`, and arbitrary (possibly poisoned) caller `stackMem0`:
  - Halts cleanly via `ret` within finite fuel
  - Returns `0#64` if `readMemBytes heapMem0 (ctx + 32) 16 = poly1305Mac key msg`,
    else returns `-33#64` (`NOBLE_CRYPTO_ERR_TAG_MISMATCH`)
  - ZERO heap writes (`wr = [(rsp0 - 64#64, 64#64)]` — ALL of `ctx[0..128)` and `io[0..1024)`
    are guaranteed byte-for-byte unchanged!)
  - Preserves ALL 6 System V callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) and `rsp`. -/
theorem poly1305Fast_op2_verify_refines_rfc8439
    (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (len : Nat) (hlen : len ≤ 1024)
    (regs0 : RegFile) (flags0 : X86Flags) (heapMem0 stackMem0 : Mem)
    (hrdi : regs0 .rdi = ctx) (hrsi : regs0 .rsi = io)
    (hrdx : regs0 .rdx = 2#64) (hrcx : regs0 .rcx = BitVec.ofNat 64 len)
    (hrsp : regs0 .rsp = rsp0) :
    let initMem := mkPolyInitMem heapMem0 stackMem0 rsp0
    let rr : List MemRange := [(ctx, 128#64), (io, 1024#64), (rsp0 - 64#64, 64#64)]
    let wr : List MemRange := [(rsp0 - 64#64, 64#64)]
    let expected := poly1305Mac (readMemBytes heapMem0 ctx 32) (readMemBytes heapMem0 io len)
    let provided := readMemBytes heapMem0 (ctx + 32#64) 16
    ∃ fuel stFin,
      execPolyFast rr wr poly1305FastBytes fuel
        { regs := regs0, flags := flags0, mem := initMem, pc := 0x000 } = some stFin ∧
      (provided = expected → stFin.regs .rax = 0#64) ∧
      (provided ≠ expected → stFin.regs .rax = (-33#64 : BitVec 64)) ∧
      memFramePreserved initMem stFin.mem wr ∧
      sysvPreserved regs0 stFin.regs := by
  dsimp only
  let initMem := mkPolyInitMem heapMem0 stackMem0 rsp0
  let rr : List MemRange := [(ctx, 128#64), (io, 1024#64), (rsp0 - 64#64, 64#64)]
  let wr : List MemRange := [(rsp0 - 64#64, 64#64)]
  have hstk64 : (rsp0 - 64#64).toNat = rsp0.toNat - 64 := addr_sub_toNat rsp0 64 pre.stack_ge
  have hstk_nw : (rsp0 - 64#64).toNat + 64 < 2 ^ 64 := by have := rsp0.isLt; omega
  have hrr_ctx : (ctx, 128#64) ∈ rr := by simp [rr]
  have hrr_io  : (io, 1024#64) ∈ rr := by simp [rr]
  have hrr_stk : (rsp0 - 64#64, 64#64) ∈ rr := by simp [rr]
  have hwr_stk : (rsp0 - 64#64, 64#64) ∈ wr := by simp [wr]
  rcases exec_to_finalize ctx io rsp0 pre rr wr hrr_ctx hrr_io hrr_stk hwr_stk
      2#64 (Or.inr rfl) len hlen regs0 flags0 initMem hrdi hrsi hrdx hrcx hrsp with
    ⟨nBody, regsF, flagsF, memF, hBodyExec, hh2F, hLoopVal, hrF_rdi, hrF_rbx, hrF_rsp,
     hs15, hs14, hs13, hs12, hsbp, hsbx, hmF_out⟩
  rcases exec_finalize_core ctx io rsp0 pre rr wr hrr_ctx regsF flagsF memF hrF_rdi with
    ⟨regsC, flagsC, hFinCore, hTagEq, hrC_rdi, hrC_rbx, hrC_rsp⟩
  -- op = 2 branch: 0x142 -> 0x176
  have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
  have hse20 : BitVec.signExtend 64 0x20#8 = 32#64 := rfl
  have hse28 : BitVec.signExtend 64 0x28#8 = 40#64 := rfl
  have hsedf : BitVec.signExtend 64 0xffffffdf#32 = (-33#64 : BitVec 64) := rfl
  have hrr32 : inAnyRangeSpanB (ctx + 32#64) 8 rr = true :=
    inAnyRangeSpanB_of_subrange _ 8 ctx 128#64 rr hrr_ctx pre.ctx_noWrap
      (by rw [addr_add_toNat ctx 32 (by have := pre.ctx_noWrap; omega)]; omega)
      (by rw [addr_add_toNat ctx 32 (by have := pre.ctx_noWrap; omega)]; simp only [BitVec.toNat_ofNat]; omega)
  have hrr40 : inAnyRangeSpanB (ctx + 40#64) 8 rr = true :=
    inAnyRangeSpanB_of_subrange _ 8 ctx 128#64 rr hrr_ctx pre.ctx_noWrap
      (by rw [addr_add_toNat ctx 40 (by have := pre.ctx_noWrap; omega)]; omega)
      (by rw [addr_add_toNat ctx 40 (by have := pre.ctx_noWrap; omega)]; simp only [BitVec.toNat_ofNat]; omega)
  let t0 := regsC .r8
  let t1 := regsC .r9
  let e0 := readU64 memF (ctx + 32#64)
  let e1 := readU64 memF (ctx + 40#64)
  let diff := (t0 ^^^ e0) ||| (t1 ^^^ e1)
  let rV1 := updateReg regsC .rax e0
  let rV2 := updateReg rV1 .rdx e1
  let rV3 := updateReg rV2 .r8 (t0 ^^^ e0)
  let rV4 := updateReg rV3 .r9 (t1 ^^^ e1)
  let rV5 := updateReg rV4 .r8 diff
  let rV6 := updateReg rV5 .rax 0#64
  have hVer9 : execPolyFastN rr wr poly1305FastBytes 9
      { regs := regsC, flags := flagsC, mem := memF, pc := 0x142 } =
      some { regs := rV6, flags := flagsOfTest diff, mem := memF, pc := 0x16d } := by
    have hbt_ver : branchTarget8 0x148 0x0f#8 = 0x157 := rfl
    have s1_ : stepPolyFast rr wr poly1305FastBytes { regs := regsC, flags := flagsC, mem := memF, pc := 0x142 } =
        some (.inl { regs := regsC, flags := flagsOfSub 2#64 1#64, mem := memF, pc := 0x146 }) := by
      unfold stepPolyFast; rw [dec_0x142]; dsimp only; rw [hse1, hrC_rbx, hrF_rbx]
    have s2_ : stepPolyFast rr wr poly1305FastBytes { regs := regsC, flags := flagsOfSub 2#64 1#64, mem := memF, pc := 0x146 } =
        some (.inl { regs := regsC, flags := flagsOfSub 2#64 1#64, mem := memF, pc := 0x157 }) := by
      unfold stepPolyFast; rw [dec_0x146]; dsimp only [evalCond, flagsOfSub]; rw [hbt_ver]; rfl
    have s3_ : stepPolyFast rr wr poly1305FastBytes { regs := regsC, flags := flagsOfSub 2#64 1#64, mem := memF, pc := 0x157 } =
        some (.inl { regs := rV1, flags := flagsOfSub 2#64 1#64, mem := memF, pc := 0x15b }) := by
      unfold stepPolyFast; rw [dec_0x157]; dsimp only; rw [hse20, hrC_rdi, hrr32]; rfl
    have s4_ : stepPolyFast rr wr poly1305FastBytes { regs := rV1, flags := flagsOfSub 2#64 1#64, mem := memF, pc := 0x15b } =
        some (.inl { regs := rV2, flags := flagsOfSub 2#64 1#64, mem := memF, pc := 0x15f }) := by
      have hrV1_rdi : rV1 .rdi = ctx := by dsimp only [rV1]; rw [updateReg_ne _ _ (by decide), hrC_rdi]
      unfold stepPolyFast; rw [dec_0x15b]; dsimp only
      rw [hse28, hrV1_rdi, hrr40]; rfl
    have s5_ : stepPolyFast rr wr poly1305FastBytes { regs := rV2, flags := flagsOfSub 2#64 1#64, mem := memF, pc := 0x15f } =
        some (.inl { regs := rV3, flags := flagsOfTest (t0 ^^^ e0), mem := memF, pc := 0x162 }) := by
      unfold stepPolyFast; rw [dec_0x15f]; dsimp only [rV2, rV1, rV3]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq]
    have s6_ : stepPolyFast rr wr poly1305FastBytes { regs := rV3, flags := flagsOfTest (t0 ^^^ e0), mem := memF, pc := 0x162 } =
        some (.inl { regs := rV4, flags := flagsOfTest (t1 ^^^ e1), mem := memF, pc := 0x165 }) := by
      unfold stepPolyFast; rw [dec_0x162]; dsimp only [rV3, rV2, rV1, rV4]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_eq]
    have s7_ : stepPolyFast rr wr poly1305FastBytes { regs := rV4, flags := flagsOfTest (t1 ^^^ e1), mem := memF, pc := 0x165 } =
        some (.inl { regs := rV5, flags := flagsOfTest diff, mem := memF, pc := 0x168 }) := by
      unfold stepPolyFast; rw [dec_0x165]; dsimp only [rV4, rV3, rV5, diff]
      rw [updateReg_ne _ _ (by decide), updateReg_eq, updateReg_eq]
    have s8_ : stepPolyFast rr wr poly1305FastBytes { regs := rV5, flags := flagsOfTest diff, mem := memF, pc := 0x168 } =
        some (.inl { regs := rV6, flags := flagsOfXor32 0#32, mem := memF, pc := 0x16a }) := by
      unfold stepPolyFast; rw [dec_0x168]; dsimp only [rV6]; simp [BitVec.xor_self]
    have s9_ : stepPolyFast rr wr poly1305FastBytes { regs := rV6, flags := flagsOfXor32 0#32, mem := memF, pc := 0x16a } =
        some (.inl { regs := rV6, flags := flagsOfTest diff, mem := memF, pc := 0x16d }) := by
      unfold stepPolyFast; rw [dec_0x16a]; dsimp only [rV6, rV5]
      rw [updateReg_ne _ _ (by decide), updateReg_eq, BitVec.and_self]
    exact execPolyFastN_step s1_ (execPolyFastN_step s2_ (execPolyFastN_step s3_ (execPolyFastN_step s4_
      (execPolyFastN_step s5_ (execPolyFastN_step s6_ (execPolyFastN_step s7_ (execPolyFastN_step s8_
        (execPolyFastN_step s9_ rfl))))))))
  -- Prove algebraic equivalence: diff = 0#64 <-> provided = expected!
  have hctx_init_eq : ∀ k : Nat, k < 48 → initMem (ctx + BitVec.ofNat 64 k) = heapMem0 (ctx + BitVec.ofNat 64 k) := by
    intro k hk; apply mkPolyInitMem_outside
    have := pre.stack_ge
    rw [inRange_iff_nat _ _ _ hstk_nw, addr_add_toNat ctx k (by have := pre.ctx_noWrap; omega), hstk64]
    simp only [BitVec.toNat_ofNat]; rcases pre.ctx_stk_disj with h1 | h2 <;> omega
  have hio_init_eq : ∀ k : Nat, k < len → initMem (io + BitVec.ofNat 64 k) = heapMem0 (io + BitVec.ofNat 64 k) := by
    intro k hk; apply mkPolyInitMem_outside
    have := pre.stack_ge
    rw [inRange_iff_nat _ _ _ hstk_nw, addr_add_toNat io k (by have := pre.io_noWrap; omega), hstk64]
    simp only [BitVec.toNat_ofNat]; rcases pre.io_stk_disj with h1 | h2 <;> omega
  have hctx_F_eq : ∀ k : Nat, k < 48 → memF (ctx + BitVec.ofNat 64 k) = heapMem0 (ctx + BitVec.ofNat 64 k) := by
    intro k hk
    have hnot : ¬inRange (ctx + BitVec.ofNat 64 k) (rsp0 - 64#64, 64#64) := by
      have := pre.stack_ge
      rw [inRange_iff_nat _ _ _ hstk_nw, addr_add_toNat ctx k (by have := pre.ctx_noWrap; omega), hstk64]
      simp only [BitVec.toNat_ofNat]; rcases pre.ctx_stk_disj with h1 | h2 <;> omega
    rw [hmF_out _ hnot, hctx_init_eq k hk]
  have hs0_eq : readU64 memF (ctx + 16#64) = readU64 heapMem0 (ctx + 16#64) :=
    readU64_congr memF heapMem0 (ctx + 16#64) (fun k hk => by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (16 + k) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
      exact hctx_F_eq (16 + k) (by omega))
  have hs1_eq : readU64 memF (ctx + 24#64) = readU64 heapMem0 (ctx + 24#64) :=
    readU64_congr memF heapMem0 (ctx + 24#64) (fun k hk => by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (24 + k) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
      exact hctx_F_eq (24 + k) (by omega))
  have he0_eq : e0 = readU64 heapMem0 (ctx + 32#64) :=
    readU64_congr memF heapMem0 (ctx + 32#64) (fun k hk => by
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 + k) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
      exact hctx_F_eq (32 + k) (by omega))
  have he1_eq : e1 = readU64 heapMem0 (ctx + 40#64) :=
    readU64_congr memF heapMem0 (ctx + 40#64) (fun k hk => by
      rw [BitVec.add_assoc, show (40#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (40 + k) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
      exact hctx_F_eq (40 + k) (by omega))
  have hFinSound := radix64Finalize_sound (regsF .r8) (regsF .r9) (regsF .r10)
    (readU64 memF (ctx + 16#64)) (readU64 memF (ctx + 24#64)) hh2F
  rw [← hTagEq] at hFinSound
  have hKeySplit : readMemBytes heapMem0 ctx 32 =
      readMemBytes heapMem0 ctx 16 ++ readMemBytes heapMem0 (ctx + 16#64) 16 := by
    unfold readMemBytes
    have h1 := readMemBytesAux_append heapMem0 ctx 0 16 16
    have h2 := readMemBytesAux_shift heapMem0 ctx 0 16 16
    simpa [h2] using h1
  have hKeyTake : (readMemBytes heapMem0 ctx 32).take 16 = readMemBytes heapMem0 ctx 16 := by
    rw [hKeySplit, List.take_append_of_le_length (by rw [readMemBytes_len]; omega),
        List.take_of_length_le (by rw [readMemBytes_len]; omega)]
  have hKeyDrop : ((readMemBytes heapMem0 ctx 32).drop 16).take 16 = readMemBytes heapMem0 (ctx + 16#64) 16 := by
    rw [hKeySplit, List.drop_append_of_le_length (by rw [readMemBytes_len]; omega),
        List.drop_eq_nil_of_le (by rw [readMemBytes_len]; omega), List.nil_append,
        List.take_of_length_le (by rw [readMemBytes_len]; omega)]
  have hExpEq : poly1305Mac (readMemBytes heapMem0 ctx 32) (readMemBytes heapMem0 io len) =
      natToLeBytes 16 (t0.toNat + 2 ^ 64 * t1.toNat) := by
    rw [hFinSound, natToLeBytes_16_mod, hs0_eq, hs1_eq, hLoopVal]
    rw [readMemBytes_congr initMem heapMem0 ctx 16 (fun k hk => hctx_init_eq k (by omega)),
        readMemBytes_congr initMem heapMem0 io len (fun k hk => hio_init_eq k hk)]
    have h24 : (ctx + 16#64) + 8#64 = ctx + 24#64 := by rw [BitVec.add_assoc]; congr 1
    rw [← h24, readU64_pair_eq_leBytesToNat_16]
    unfold poly1305Mac; rw [hKeyTake, hKeyDrop, readMemBytes_len]
  have hProvEq : readMemBytes heapMem0 (ctx + 32#64) 16 = natToLeBytes 16 (e0.toNat + 2 ^ 64 * e1.toNat) := by
    rw [he0_eq, he1_eq]
    have h40 : (ctx + 32#64) + 8#64 = ctx + 40#64 := by rw [BitVec.add_assoc]; congr 1
    rw [← h40, readU64_pair_eq_leBytesToNat_16]
    -- Show readMemBytes m a 16 = natToLeBytes 16 (leBytesToNat (readMemBytes m a 16))
    have hround : ∀ (xs : List Nat), (∀ b ∈ xs, b < 256) → natToLeBytes xs.length (leBytesToNat xs) = xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons b bs ih =>
        intro hb
        have hb0 : b < 256 := hb b (by simp)
        have hbs : ∀ c ∈ bs, c < 256 := fun c hc => hb c (by simp [hc])
        simp only [List.length_cons, natToLeBytes, leBytesToNat, Nat.mod_eq_of_lt hb0,
          Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        have hmod : (b + leBytesToNat bs * 2 ^ 8) % 256 = b := by omega
        have hdiv : (b + leBytesToNat bs * 2 ^ 8) / 2 ^ 8 = leBytesToNat bs := by omega
        rw [hmod, hdiv, ih hbs]
    have hlt256 : ∀ (m : Mem) (base : BitVec 64) (off n : Nat),
        ∀ b ∈ readMemBytesAux m base off n, b < 256 := by
      intro m base off n
      induction n generalizing off with
      | zero => intro _ h; simp [readMemBytesAux] at h
      | succ k ih =>
        intro b hb; simp only [readMemBytesAux, List.mem_cons] at hb
        rcases hb with rfl | hrest
        · exact (m _).toBitVec.isLt
        · exact ih (off + 1) b hrest
    have h16 := hround (readMemBytes heapMem0 (ctx + 32#64) 16) (hlt256 heapMem0 (ctx + 32#64) 0 16)
    rw [readMemBytes_len] at h16
    exact h16.symm
  have hDiffIff : diff = 0#64 ↔ readMemBytes heapMem0 (ctx + 32#64) 16 =
      poly1305Mac (readMemBytes heapMem0 ctx 32) (readMemBytes heapMem0 io len) := by
    have hxor0 : diff = 0#64 ↔ t0 = e0 ∧ t1 = e1 := by
      unfold diff
      constructor
      · intro h
        constructor
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hi' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi'
          cases ht : t0.getLsbD i <;> cases he : e0.getLsbD i <;> simp [ht, he] at hi' ⊢
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hi' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi'
          cases ht : t1.getLsbD i <;> cases he : e1.getLsbD i <;> simp [ht, he] at hi' ⊢
      · rintro ⟨h0, h1⟩
        rw [h0, h1]
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp
    rw [hxor0, hProvEq, hExpEq]
    constructor
    · rintro ⟨h0, h1⟩; rw [h0, h1]
    · intro heq
      have hle_inj : ∀ (a b : Nat), a < 2 ^ 128 → b < 2 ^ 128 →
          natToLeBytes 16 a = natToLeBytes 16 b → a = b := by
        intro a b ha hb hnat
        have hback : ∀ (n w : Nat), w < 2 ^ (8 * n) → leBytesToNat (natToLeBytes n w) = w := by
          intro n; induction n with
          | zero => intro w hw; simp [natToLeBytes, leBytesToNat]; omega
          | succ k ih =>
            intro w hw
            simp only [natToLeBytes, leBytesToNat, Nat.mod_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
            have hdiv : w / 2 ^ 8 < 2 ^ (8 * k) := by
              have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 2 ^ 8 := by
                rw [← Nat.pow_add, show 8 * k + 8 = 8 * (k + 1) by omega]
              rw [hpow] at hw; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw)
            rw [ih (w / 2 ^ 8) hdiv]; omega
        have h1 := hback 16 a ha
        have h2 := hback 16 b hb
        rw [← h1, hnat, h2]
      have hsum := hle_inj (e0.toNat + 2 ^ 64 * e1.toNat) (t0.toNat + 2 ^ 64 * t1.toNat)
        (by have := e0.isLt; have := e1.isLt; omega)
        (by have := t0.isLt; have := t1.isLt; omega) heq
      have := e0.isLt; have := t0.isLt
      exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
  by_cases hzero : diff = 0#64
  · -- Match: je 0x176 taken -> rax = 0#64
    have hbt_ep : branchTarget8 0x16f 0x07#8 = 0x176 := rfl
    have hsJe : stepPolyFast rr wr poly1305FastBytes
        { regs := rV6, flags := flagsOfTest diff, mem := memF, pc := 0x16d } =
        some (.inl { regs := rV6, flags := flagsOfTest diff, mem := memF, pc := 0x176 }) := by
      unfold stepPolyFast; rw [dec_0x16d]; simp [evalCond, flagsOfTest, hzero, hbt_ep]
    rcases exec_epilogue ctx io rsp0 pre rr wr hrr_stk regs0 rV6 (flagsOfTest diff) memF
        (by dsimp only [rV6, rV5, rV4, rV3, rV2, rV1]; simp [updateReg]; rw [hrC_rsp, hrF_rsp])
        hs15 hs14 hs13 hs12 hsbp hsbx with
      ⟨stFin, hEpExec, hraxFin, _, hrbxF, hrbpF, hr12F, hr13F, hr14F, hr15F, hrspF⟩
    have hFullExec := execPolyFast_append rr wr poly1305FastBytes (nBody + 19 + 9 + 1) 7 _ _ _
      (execPolyFastN_append rr wr poly1305FastBytes (nBody + 19 + 9) 1 _ _ _
        (execPolyFastN_append rr wr poly1305FastBytes (nBody + 19) 9 _ _ _
          (execPolyFastN_append rr wr poly1305FastBytes nBody 19 _ _ _ hBodyExec hFinCore) hVer9)
        (execPolyFastN_step hsJe rfl)) hEpExec
    refine ⟨nBody + 19 + 9 + 1 + 7, stFin, hFullExec,
            fun _ => by rw [hraxFin]; dsimp only [rV6]; exact updateReg_eq _ _ _,
            fun hne => absurd (hDiffIff.mp hzero) hne,
            execPolyFast_preserves_frame hFullExec,
            ⟨hrbxF, hrbpF, hr12F, hr13F, hr14F, hr15F, by rw [hrspF, hrsp]⟩⟩
  · -- Mismatch: je NOT taken -> mov rax, -33 -> 0x176
    have hnz : (diff == 0#64) = false := beq_eq_false_iff_ne.mpr hzero
    let rV7 := updateReg rV6 .rax (-33#64 : BitVec 64)
    have hsJe : stepPolyFast rr wr poly1305FastBytes
        { regs := rV6, flags := flagsOfTest diff, mem := memF, pc := 0x16d } =
        some (.inl { regs := rV6, flags := flagsOfTest diff, mem := memF, pc := 0x16f }) := by
      unfold stepPolyFast; rw [dec_0x16d]; simp [evalCond, flagsOfTest, hnz]
    have hsMov : stepPolyFast rr wr poly1305FastBytes
        { regs := rV6, flags := flagsOfTest diff, mem := memF, pc := 0x16f } =
        some (.inl { regs := rV7, flags := flagsOfTest diff, mem := memF, pc := 0x176 }) := by
      unfold stepPolyFast; rw [dec_0x16f]; dsimp only; rw [hsedf]
    rcases exec_epilogue ctx io rsp0 pre rr wr hrr_stk regs0 rV7 (flagsOfTest diff) memF
        (by dsimp only [rV7, rV6, rV5, rV4, rV3, rV2, rV1]; simp [updateReg]; rw [hrC_rsp, hrF_rsp])
        hs15 hs14 hs13 hs12 hsbp hsbx with
      ⟨stFin, hEpExec, hraxFin, _, hrbxF, hrbpF, hr12F, hr13F, hr14F, hr15F, hrspF⟩
    have hFullExec := execPolyFast_append rr wr poly1305FastBytes (nBody + 19 + 9 + 2) 7 _ _ _
      (execPolyFastN_append rr wr poly1305FastBytes (nBody + 19 + 9) 2 _ _ _
        (execPolyFastN_append rr wr poly1305FastBytes (nBody + 19) 9 _ _ _
          (execPolyFastN_append rr wr poly1305FastBytes nBody 19 _ _ _ hBodyExec hFinCore) hVer9)
        (execPolyFastN_step hsJe (execPolyFastN_step hsMov rfl))) hEpExec
    refine ⟨nBody + 19 + 9 + 2 + 7, stFin, hFullExec,
            fun heq => absurd (hDiffIff.mpr heq) hzero,
            fun _ => by rw [hraxFin]; dsimp only [rV7]; exact updateReg_eq _ _ _,
            execPolyFast_preserves_frame hFullExec,
            ⟨hrbxF, hrbpF, hr12F, hr13F, hr14F, hr15F, by rw [hrspF, hrsp]⟩⟩

/-- **Theorem (`poly1305Fast_non_vacuous`)**:
Constructive non-vacuity witness showing `Poly1305AbiPre` is satisfiable on concrete
non-overlapping System V AMD64 addresses (`ctx = 0x10000`, `io = 0x20000`, `rsp0 = 0x80008`). -/
theorem poly1305Fast_non_vacuous :
    Poly1305AbiPre 0x10000#64 0x20000#64 0x80008#64 :=
  { ctx_noWrap   := by decide
    io_noWrap    := by decide
    stack_ge     := by decide
    rsp_align    := by decide
    ctx_io_disj  := Or.inl (by decide)
    ctx_stk_disj := Or.inl (by decide)
    io_stk_disj  := Or.inl (by decide) }

/-- **Theorem (`poly1305Fast_rfc8439_2_5_2_kat`)**:
Machine-code instantiation on the official IETF RFC 8439 §2.5.2 34-byte test vector
(exercising BOTH 2 full 16-byte radix-2^64 blocks AND the 2-byte partial stack-scratch tail!):
  - `op = 1` (MAC) writes the exact 16-byte `rfc252ExpectedTag` to `ctx[32..48)` and returns `16`.
  - `op = 2` (VERIFY) on `rfc252ExpectedTag` returns `0` with ZERO heap mutation.
  - `op = 2` (VERIFY) on any tampered tag `tag ≠ rfc252ExpectedTag` returns `-33`. -/
theorem poly1305Fast_rfc8439_2_5_2_kat
    (ctx io rsp0 : BitVec 64) (pre : Poly1305AbiPre ctx io rsp0)
    (regs0 : RegFile) (flags0 : X86Flags) (heapMem0 stackMem0 : Mem)
    (hrdi : regs0 .rdi = ctx) (hrsi : regs0 .rsi = io)
    (hrcx : regs0 .rcx = 34#64) (hrsp : regs0 .rsp = rsp0)
    (hkey : readMemBytes heapMem0 ctx 32 = rfc252Key)
    (hmsg : readMemBytes heapMem0 io 34 = rfc252Msg) :
    let initMem := mkPolyInitMem heapMem0 stackMem0 rsp0
    let rr : List MemRange := [(ctx, 128#64), (io, 1024#64), (rsp0 - 64#64, 64#64)]
    (∃ fuel stFin,
      execPolyFast rr [(ctx + 32#64, 16#64), (rsp0 - 64#64, 64#64)] poly1305FastBytes fuel
        { regs := updateReg regs0 .rdx 1#64, flags := flags0, mem := initMem, pc := 0x000 } = some stFin ∧
      stFin.regs .rax = 16#64 ∧
      readMemBytes stFin.mem (ctx + 32#64) 16 = rfc252ExpectedTag) ∧
    (readMemBytes heapMem0 (ctx + 32#64) 16 = rfc252ExpectedTag →
      ∃ fuel stFin,
        execPolyFast rr [(rsp0 - 64#64, 64#64)] poly1305FastBytes fuel
          { regs := updateReg regs0 .rdx 2#64, flags := flags0, mem := initMem, pc := 0x000 } = some stFin ∧
        stFin.regs .rax = 0#64) ∧
    (readMemBytes heapMem0 (ctx + 32#64) 16 ≠ rfc252ExpectedTag →
      ∃ fuel stFin,
        execPolyFast rr [(rsp0 - 64#64, 64#64)] poly1305FastBytes fuel
          { regs := updateReg regs0 .rdx 2#64, flags := flags0, mem := initMem, pc := 0x000 } = some stFin ∧
        stFin.regs .rax = (-33#64 : BitVec 64)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rcases poly1305Fast_op1_mac_refines_rfc8439 ctx io rsp0 pre 34 (by omega)
        (updateReg regs0 .rdx 1#64) flags0 heapMem0 stackMem0
        (by rw [updateReg_ne _ _ (by decide), hrdi])
        (by rw [updateReg_ne _ _ (by decide), hrsi])
        (updateReg_eq _ _ _)
        (by rw [updateReg_ne _ _ (by decide), hrcx])
        (by rw [updateReg_ne _ _ (by decide), hrsp]) with
      ⟨fuel, stFin, hexec, hrax, hout, _, _⟩
    rw [hkey, hmsg, rfc8439_2_5_2_poly1305_mac_vector] at hout
    exact ⟨fuel, stFin, hexec, hrax, hout⟩
  · intro htag
    rcases poly1305Fast_op2_verify_refines_rfc8439 ctx io rsp0 pre 34 (by omega)
        (updateReg regs0 .rdx 2#64) flags0 heapMem0 stackMem0
        (by rw [updateReg_ne _ _ (by decide), hrdi])
        (by rw [updateReg_ne _ _ (by decide), hrsi])
        (updateReg_eq _ _ _)
        (by rw [updateReg_ne _ _ (by decide), hrcx])
        (by rw [updateReg_ne _ _ (by decide), hrsp]) with
      ⟨fuel, stFin, hexec, hok, _, _, _⟩
    rw [hkey, hmsg, rfc8439_2_5_2_poly1305_mac_vector] at hok
    exact ⟨fuel, stFin, hexec, hok htag⟩
  · intro hne
    rcases poly1305Fast_op2_verify_refines_rfc8439 ctx io rsp0 pre 34 (by omega)
        (updateReg regs0 .rdx 2#64) flags0 heapMem0 stackMem0
        (by rw [updateReg_ne _ _ (by decide), hrdi])
        (by rw [updateReg_ne _ _ (by decide), hrsi])
        (updateReg_eq _ _ _)
        (by rw [updateReg_ne _ _ (by decide), hrcx])
        (by rw [updateReg_ne _ _ (by decide), hrsp]) with
      ⟨fuel, stFin, hexec, _, hbad, _, _⟩
    rw [hkey, hmsg, rfc8439_2_5_2_poly1305_mac_vector] at hbad
    exact ⟨fuel, stFin, hexec, hbad hne⟩

end NoblePoly1305FastByteProof
