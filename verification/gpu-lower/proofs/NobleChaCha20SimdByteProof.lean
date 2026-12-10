/-
  NobleChaCha20SimdByteProof.lean
  ===============================
  Wave 15 Benchmark Finding #1 — Proved High-Speed 128-Bit Vectorized/SIMD ChaCha20
  Machine-Code Certification (`noble_chacha20_block`, 534 B x86-64 + AVX2 VEX + AVX-512VL EVEX,
  72 B static stack vs 4,226 B / 1,032 B StoreWorld baseline).

  Architecture & Performance Breakthrough:
  - 4-row 128-bit XMM register-resident ChaCha20 state (`xmm0..xmm3` working state,
    `xmm4..xmm7` initial state copy, `xmm8` XOR load scratch).
  - Row-1-fixed ChaCha20 diagonalization (`vpshufd` on `xmm0`, `xmm2`, `xmm3` overlapped
    off the critical path; `xmm1` NEVER shuffled) + 128-bit EVEX `vprold` single-instruction
    rotates (`16, 12, 8, 7`) + `vpaddd` / `vpxor` / `vmovdqu` / `vzeroupper`.
  - ZERO memory reads or writes inside the 10-iteration double-round loop.
  - ZERO callee-saved GPRs modified (`rbx, rbp, r12..r15` untouched).
  - ZERO `.rodata` / RIP-relative relocations (100% position-independent raw machine bytes).
  - Exact System V AMD64 4-arg drop-in ABI parity with `kernels/crypto/chacha20_block.nssa`
    and `tools/noble-crypto-so/include/noble_crypto.h`:
      * `op = 1` (BLOCK): writes RFC 8439 §2.3.2 64-byte keystream block to `io[0..64)`,
        returns `64`, leaves `ctx`, stack, and `io[64..2048)` untouched (0 B stack frame).
      * `op = 2` (XOR):   for `0 <= len <= 1024`, reads `io[0..len)`, XORs with RFC 8439 §2.4
        keystream, writes `io[1024..1024+len)`, returns `len`; uses 64 B stack scratch ONLY
        on non-multiple-of-64 final tail (`72 B` total static stack including return address).
      * `op = 2` with `len < 0 || len > 1024` (unsigned `len > 1024`): returns `-1`, ZERO mutation.
      * Unknown `op` (`op != 1 && op != 2`): returns `-44`, ZERO mutation.
  - Honest ISA Disclosure (`impl_cert.isa_required`): `x86_64+avx2+avx512f+avx512vl`
    (verified on live AMD Zen 5 `aspen3`).

  Verification Discipline:
  - Imports `X86_64RegAllocSuperoptSem` and `NobleRfc8439Sem` strictly read-only.
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import X86_64RegAllocSuperoptSem
import NobleRfc8439Sem

namespace NobleChaCha20SimdByteProof

open NobleMemSem
open X86_64StoreWorldSem (StoreWorldProg swStaticStackBound)
open X86_64RegAllocSem (Gpr RegFile updateReg updateReg_eq updateReg_ne
  X86Flags CondCode evalCond flagsOfSub flagsOfTest)
open X86_64RegAllocSuperoptSem (Ymm YmmReg YmmFile updateYmm updateYmm_eq updateYmm_ne getDword)
open NobleRfc8439Sem

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-! ============================================================================
    SECTION 1: Exact 534-Byte x86-64+AVX2+AVX-512VL Machine Code & Stack Bound
               (`build-so.mjs`-Compatible Exports)
    ============================================================================ -/

/-- Exact 534-byte position-independent x86-64+AVX2+AVX-512VL machine code for
`noble_chacha20_block` (formatted for strict `build-so.mjs` extraction). -/
def chacha20SimdChunks : List (List UInt8) :=
[
  [0x48, 0x83, 0xfa, 0x01, 0x0f, 0x85, 0x31, 0x01, 0x00, 0x00, 0xc5, 0xfa, 0x6f, 0x2f, 0xc5, 0xfa,
   0x6f, 0x77, 0x10, 0x8b, 0x47, 0x2c, 0x44, 0x8b, 0x57, 0x20, 0x49, 0xc1, 0xe2, 0x20, 0x4c, 0x09,
   0xd0, 0xc4, 0xe1, 0xf9, 0x6e, 0xf8, 0x4c, 0x8b, 0x57, 0x24, 0xc4, 0xc1, 0xf9, 0x6e, 0xc2, 0xc5,
   0xc1, 0x6c, 0xf8, 0x48, 0xb8, 0x65, 0x78, 0x70, 0x61, 0x6e, 0x64, 0x20, 0x33, 0xc4, 0xe1, 0xf9],
  [0x6e, 0xe0, 0x49, 0xba, 0x32, 0x2d, 0x62, 0x79, 0x74, 0x65, 0x20, 0x6b, 0xc4, 0xc1, 0xf9, 0x6e,
   0xc2, 0xc5, 0xd9, 0x6c, 0xe0, 0xc5, 0xf9, 0x6f, 0xc4, 0xc5, 0xf9, 0x6f, 0xcd, 0xc5, 0xf9, 0x6f,
   0xd6, 0xc5, 0xf9, 0x6f, 0xdf, 0xb8, 0x0a, 0x00, 0x00, 0x00, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1,
   0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xcb, 0x10, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef],
  [0xca, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc9, 0x0c, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8,
   0xc5, 0xf9, 0x70, 0xc0, 0x93, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xcb, 0x08, 0xc5, 0xe9, 0xfe, 0xd3,
   0xc5, 0xf9, 0x70, 0xdb, 0x4e, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xf9, 0x70, 0xd2, 0x39, 0x62, 0xf1,
   0x75, 0x08, 0x72, 0xc9, 0x07, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65],
  [0x08, 0x72, 0xcb, 0x10, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0x62, 0xf1, 0x75, 0x08,
   0x72, 0xc9, 0x0c, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xf9, 0x70, 0xc0, 0x39,
   0x62, 0xf1, 0x65, 0x08, 0x72, 0xcb, 0x08, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf9, 0x70, 0xdb, 0x4e,
   0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xf9, 0x70, 0xd2, 0x93, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc9, 0x07],
  [0x83, 0xe8, 0x01, 0x0f, 0x85, 0x61, 0xff, 0xff, 0xff, 0xc5, 0xf9, 0xfe, 0xc4, 0xc5, 0xf1, 0xfe,
   0xcd, 0xc5, 0xe9, 0xfe, 0xd6, 0xc5, 0xe1, 0xfe, 0xdf, 0x48, 0x83, 0xfa, 0x01, 0x75, 0x52, 0xc5,
   0xfa, 0x7f, 0x06, 0xc5, 0xfa, 0x7f, 0x4e, 0x10, 0xc5, 0xfa, 0x7f, 0x56, 0x20, 0xc5, 0xfa, 0x7f,
   0x5e, 0x30, 0xc5, 0xf8, 0x77, 0xb8, 0x40, 0x00, 0x00, 0x00, 0xc3, 0x48, 0x83, 0xfa, 0x02, 0x75],
  [0x1d, 0x48, 0x81, 0xf9, 0x00, 0x04, 0x00, 0x00, 0x77, 0x1c, 0x48, 0x85, 0xc9, 0x74, 0x1f, 0x49,
   0x89, 0xc8, 0x4c, 0x8d, 0x8e, 0x00, 0x04, 0x00, 0x00, 0xe9, 0xac, 0xfe, 0xff, 0xff, 0x48, 0xc7,
   0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3, 0x31, 0xc0,
   0xc3, 0x49, 0x83, 0xf8, 0x40, 0x72, 0x5b, 0xc5, 0x7a, 0x6f, 0x06, 0xc5, 0xb9, 0xef, 0xc0, 0xc4],
  [0xc1, 0x7a, 0x7f, 0x01, 0xc5, 0x7a, 0x6f, 0x46, 0x10, 0xc5, 0xb9, 0xef, 0xc9, 0xc4, 0xc1, 0x7a,
   0x7f, 0x49, 0x10, 0xc5, 0x7a, 0x6f, 0x46, 0x20, 0xc5, 0xb9, 0xef, 0xd2, 0xc4, 0xc1, 0x7a, 0x7f,
   0x51, 0x20, 0xc5, 0x7a, 0x6f, 0x46, 0x30, 0xc5, 0xb9, 0xef, 0xdb, 0xc4, 0xc1, 0x7a, 0x7f, 0x59,
   0x30, 0x48, 0x83, 0xc6, 0x40, 0x49, 0x83, 0xc1, 0x40, 0x49, 0x83, 0xe8, 0x40, 0x74, 0x50, 0xb8],
  [0x01, 0x00, 0x00, 0x00, 0xc4, 0xe1, 0xf9, 0x6e, 0xc0, 0xc5, 0xc1, 0xfe, 0xf8, 0xe9, 0x83, 0xfe,
   0xff, 0xff, 0x48, 0x83, 0xec, 0x40, 0x48, 0x89, 0xe7, 0xc5, 0xfa, 0x7f, 0x07, 0xc5, 0xfa, 0x7f,
   0x4f, 0x10, 0xc5, 0xfa, 0x7f, 0x57, 0x20, 0xc5, 0xfa, 0x7f, 0x5f, 0x30, 0x0f, 0xb6, 0x07, 0x44,
   0x0f, 0xb6, 0x1e, 0x44, 0x31, 0xd8, 0x41, 0x88, 0x01, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xc6],
  [0x01, 0x49, 0x83, 0xc1, 0x01, 0x49, 0x83, 0xe8, 0x01, 0x75, 0xe1, 0x48, 0x83, 0xc4, 0x40, 0xc5,
   0xf8, 0x77, 0x48, 0x89, 0xc8, 0xc3]
]

/-- Flat 534-byte machine-code image. -/
def chacha20SimdBytes : List UInt8 := chacha20SimdChunks.flatten

theorem chacha20SimdBytes_length : chacha20SimdBytes.length = 534 := rfl

/-- Static stack-bound descriptor for `build-so.mjs` extraction:
`8` B return address + `64` B stack frame (allocated ONLY on `op=2` partial tail) = `72` B. -/
def chacha20SimdProg : StoreWorldProg where
  numSlots := 0
  frameBytes := 64
  retSlot := 0
  body := .nop

theorem chacha20Simd_static_stack_bound :
    swStaticStackBound chacha20SimdProg [] = 72 := rfl

/-! ============================================================================
    SECTION 2: 128-Bit XMM / 256-Bit YMM Vector Semantics & Lane Algebra
    ============================================================================ -/

/-- Construct a 256-bit `Ymm` register whose low 128 bits hold 4 little-endian 32-bit
dwords `(w0, w1, w2, w3)` and whose upper 128 bits `[128..255]` are zeroed (exact Intel SDM
VEX.128 / EVEX.128 write semantics). -/
def xmmOfDwords (w0 w1 w2 w3 : BitVec 32) : Ymm :=
  BitVec.zeroExtend 256 w0 |||
  (BitVec.zeroExtend 256 w1 <<< 32) |||
  (BitVec.zeroExtend 256 w2 <<< 64) |||
  (BitVec.zeroExtend 256 w3 <<< 96)

/-- Zero bits `[128..255]` of a `Ymm` register (exact `VMOVDQA xmm, xmm` / `VZEROUPPER` lane effect). -/
def xmmLow128 (v : Ymm) : Ymm :=
  xmmOfDwords (getDword v 0) (getDword v 1) (getDword v 2) (getDword v 3)

/-- `VPADDD xmm, xmm, xmm` (4×u32 lane-wise wrapping addition, upper 128 bits zeroed). -/
def xmmAdd32 (a b : Ymm) : Ymm :=
  xmmOfDwords
    (getDword a 0 + getDword b 0)
    (getDword a 1 + getDword b 1)
    (getDword a 2 + getDword b 2)
    (getDword a 3 + getDword b 3)

/-- `VPXOR xmm, xmm, xmm` (128-bit bitwise XOR, upper 128 bits zeroed). -/
def xmmXor128 (a b : Ymm) : Ymm :=
  xmmOfDwords
    (getDword a 0 ^^^ getDword b 0)
    (getDword a 1 ^^^ getDword b 1)
    (getDword a 2 ^^^ getDword b 2)
    (getDword a 3 ^^^ getDword b 3)

/-- `VPROLD xmm, xmm, imm8` (4×u32 lane-wise rotate-left by `imm8 % 32`, upper 128 bits zeroed). -/
def xmmRotl32 (v : Ymm) (imm : UInt8) : Ymm :=
  let k := imm.toNat % 32
  xmmOfDwords
    (BitVec.rotateLeft (getDword v 0) k)
    (BitVec.rotateLeft (getDword v 1) k)
    (BitVec.rotateLeft (getDword v 2) k)
    (BitVec.rotateLeft (getDword v 3) k)

/-- `VPSHUFD xmm, xmm, imm8` (4×u32 lane permutation by 2-bit selectors, upper 128 bits zeroed). -/
def xmmShufD (v : Ymm) (imm : UInt8) : Ymm :=
  let s0 := (imm.toNat) % 4
  let s1 := (imm.toNat / 4) % 4
  let s2 := (imm.toNat / 16) % 4
  let s3 := (imm.toNat / 64) % 4
  xmmOfDwords (getDword v s0) (getDword v s1) (getDword v s2) (getDword v s3)

/-- `VMOVQ xmm, r64` (zero-extends 64-bit GPR into lanes 0..1; lanes 2..7 zeroed). -/
def xmmMovQ (q : BitVec 64) : Ymm :=
  xmmOfDwords (BitVec.extractLsb' 0 32 q) (BitVec.extractLsb' 32 32 q) 0#32 0#32

/-- `VPUNPCKLQDQ xmm, xmm, xmm` (low 64 bits of `a` into lanes 0..1, low 64 bits of `b` into
lanes 2..3, upper 128 bits zeroed). -/
def xmmUnpckLqDq (a b : Ymm) : Ymm :=
  xmmOfDwords (getDword a 0) (getDword a 1) (getDword b 0) (getDword b 1)

/-- `VZEROUPPER`: zeroes bits `[128..255]` of all 16 YMM registers. -/
def vzeroupperFile (ymms : YmmFile) : YmmFile :=
  fun r => xmmLow128 (ymms r)

/-- Read 16 little-endian bytes from memory `m` at `addr` into low 128 bits (upper 128 zeroed). -/
def readU128 (m : Mem) (addr : BitVec 64) : Ymm :=
  xmmOfDwords
    (readU32 m addr)
    (readU32 m (addr + 4#64))
    (readU32 m (addr + 8#64))
    (readU32 m (addr + 12#64))

/-- Write 16 little-endian bytes from low 128 bits of `v` into memory `m` at `addr`. -/
def writeU128 (m : Mem) (addr : BitVec 64) (v : Ymm) : Mem :=
  let m0 := writeU32 m addr (getDword v 0)
  let m1 := writeU32 m0 (addr + 4#64) (getDword v 1)
  let m2 := writeU32 m1 (addr + 8#64) (getDword v 2)
  writeU32 m2 (addr + 12#64) (getDword v 3)

private theorem getLsbD_xmmOfDwords (w0 w1 w2 w3 : BitVec 32) (bit : Nat) (hbit : bit < 256) :
    (xmmOfDwords w0 w1 w2 w3).getLsbD bit =
      if bit < 32 then w0.getLsbD bit
      else if bit < 64 then w1.getLsbD (bit - 32)
      else if bit < 96 then w2.getLsbD (bit - 64)
      else if bit < 128 then w3.getLsbD (bit - 96)
      else false := by
  unfold xmmOfDwords
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hbit,
    decide_true, Bool.true_and]
  by_cases h0 : bit < 32
  · simp [h0, show bit < 64 by omega, show bit < 96 by omega]
  · by_cases h1 : bit < 64
    · have hge0 : w0.getLsbD bit = false := BitVec.getLsbD_of_ge w0 bit (by omega)
      simp [h0, h1, hge0, show bit < 96 by omega, show bit - 32 < 256 by omega]
    · by_cases h2 : bit < 96
      · have hge0 : w0.getLsbD bit = false := BitVec.getLsbD_of_ge w0 bit (by omega)
        have hge1 : w1.getLsbD (bit - 32) = false := BitVec.getLsbD_of_ge w1 (bit - 32) (by omega)
        simp [h0, h1, h2, hge0, hge1, show bit - 32 < 256 by omega, show bit - 64 < 256 by omega]
      · by_cases h3 : bit < 128
        · have hge0 : w0.getLsbD bit = false := BitVec.getLsbD_of_ge w0 bit (by omega)
          have hge1 : w1.getLsbD (bit - 32) = false := BitVec.getLsbD_of_ge w1 (bit - 32) (by omega)
          have hge2 : w2.getLsbD (bit - 64) = false := BitVec.getLsbD_of_ge w2 (bit - 64) (by omega)
          simp [h0, h1, h2, h3, hge0, hge1, hge2, show bit - 32 < 256 by omega,
                show bit - 64 < 256 by omega, show bit - 96 < 256 by omega]
        · have hge0 : w0.getLsbD bit = false := BitVec.getLsbD_of_ge w0 bit (by omega)
          have hge1 : w1.getLsbD (bit - 32) = false := BitVec.getLsbD_of_ge w1 (bit - 32) (by omega)
          have hge2 : w2.getLsbD (bit - 64) = false := BitVec.getLsbD_of_ge w2 (bit - 64) (by omega)
          have hge3 : w3.getLsbD (bit - 96) = false := BitVec.getLsbD_of_ge w3 (bit - 96) (by omega)
          simp [h0, h1, h2, h3, hge0, hge1, hge2, hge3, show bit - 32 < 256 by omega,
                show bit - 64 < 256 by omega, show bit - 96 < 256 by omega]

@[simp] theorem getDword_xmmOfDwords_0 (w0 w1 w2 w3 : BitVec 32) :
    getDword (xmmOfDwords w0 w1 w2 w3) 0 = w0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getDword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.mul_zero,
    Nat.zero_add]
  rw [getLsbD_xmmOfDwords w0 w1 w2 w3 i (by omega)]; simp [hi]

@[simp] theorem getDword_xmmOfDwords_1 (w0 w1 w2 w3 : BitVec 32) :
    getDword (xmmOfDwords w0 w1 w2 w3) 1 = w1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getDword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_xmmOfDwords w0 w1 w2 w3 (32 * 1 + i) (by omega)]
  simp [show ¬(32 * 1 + i < 32) by omega, show 32 * 1 + i < 64 by omega,
        show 32 * 1 + i - 32 = i by omega]

@[simp] theorem getDword_xmmOfDwords_2 (w0 w1 w2 w3 : BitVec 32) :
    getDword (xmmOfDwords w0 w1 w2 w3) 2 = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getDword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_xmmOfDwords w0 w1 w2 w3 (32 * 2 + i) (by omega)]
  simp [show ¬(32 * 2 + i < 32) by omega, show ¬(32 * 2 + i < 64) by omega,
        show 32 * 2 + i < 96 by omega, show 32 * 2 + i - 64 = i by omega]

@[simp] theorem getDword_xmmOfDwords_3 (w0 w1 w2 w3 : BitVec 32) :
    getDword (xmmOfDwords w0 w1 w2 w3) 3 = w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getDword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_xmmOfDwords w0 w1 w2 w3 (32 * 3 + i) (by omega)]
  simp [show ¬(32 * 3 + i < 32) by omega, show ¬(32 * 3 + i < 64) by omega,
        show ¬(32 * 3 + i < 96) by omega, show 32 * 3 + i < 128 by omega,
        show 32 * 3 + i - 96 = i by omega]

theorem upper128_xmmOfDwords_zero (w0 w1 w2 w3 : BitVec 32) (bit : Nat)
    (hlo : 128 ≤ bit) (hhi : bit < 256) :
    (xmmOfDwords w0 w1 w2 w3).getLsbD bit = false := by
  rw [getLsbD_xmmOfDwords w0 w1 w2 w3 bit hhi]
  simp [show ¬(bit < 32) by omega, show ¬(bit < 64) by omega,
        show ¬(bit < 96) by omega, show ¬(bit < 128) by omega]

theorem vzeroupperFile_upper_zero (ymms : YmmFile) (r : YmmReg) (bit : Nat)
    (hlo : 128 ≤ bit) (hhi : bit < 256) :
    (vzeroupperFile ymms r).getLsbD bit = false :=
  upper128_xmmOfDwords_zero _ _ _ _ bit hlo hhi

/-- Pure-kernel proof that `BitVec.rotateLeft w k` equals `NobleRfc8439Sem.rotl32 w.toNat k`
for every `0 < k < 32` (zero `bv_decide`, zero native axioms). -/
private theorem rotl32_bv_toNat (w : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    (BitVec.rotateLeft w k).toNat = NobleRfc8439Sem.rotl32 w.toNat k := by
  have hwlt : w.toNat < NobleRfc8439Sem.mask32 := w.isLt
  have hmod : w.toNat % NobleRfc8439Sem.mask32 = w.toNat := Nat.mod_eq_of_lt hwlt
  have hkm : k % 32 = k := Nat.mod_eq_of_lt hk32
  unfold NobleRfc8439Sem.rotl32
  rw [hmod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_rotateLeft, hkm, Nat.testBit_or]
  have hm32 : NobleRfc8439Sem.mask32 = 2 ^ 32 := rfl
  rw [hm32, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 32
  · by_cases hik : i < k
    · have hge : ¬(k ≤ i) := by omega
      simp [hi, hik, hge, BitVec.testBit_toNat, show 32 - k + i = i + (32 - k) by omega]
    · have hge : k ≤ i := by omega
      have hhi : Nat.testBit w.toNat (32 - k + i) = false := by
        rw [BitVec.testBit_toNat]
        exact BitVec.getLsbD_of_ge w (32 - k + i) (by omega)
      simp [hi, hik, hge, hhi, BitVec.testBit_toNat]
  · have hhi : Nat.testBit w.toNat (32 - k + i) = false := by
      rw [BitVec.testBit_toNat]
      exact BitVec.getLsbD_of_ge w (32 - k + i) (by omega)
    have hnik : ¬(i < k) := by omega
    simp [hi, hnik, hhi]

private theorem add32_bv_toNat (a b : BitVec 32) :
    (a + b).toNat = NobleRfc8439Sem.add32 a.toNat b.toNat := by
  rfl

private theorem xor32_bv_toNat (a b : BitVec 32) :
    (a ^^^ b).toNat = a.toNat ^^^ b.toNat := by
  simp [BitVec.toNat_xor]

/-! ============================================================================
    SECTION 3: Exact x86-64 + AVX2 + AVX-512VL ISA, Independent Raw-Byte Decoder,
               and Hardware Execution Semantics (Arbitrary `mem0` / `stackMem0`)
    ============================================================================ -/

/-- Exact x86-64 + AVX2 VEX + AVX-512VL EVEX instruction set for `noble_chacha20_block`. -/
inductive SimdInst where
  -- Control flow
  | cmpRI8        (dst : Gpr) (imm : BitVec 8)
  | cmpRI32       (dst : Gpr) (imm : BitVec 32)
  | testRR64      (r1 r2 : Gpr)
  | jccRel8       (cc : CondCode) (rel : BitVec 8)
  | jccRel32      (cc : CondCode) (rel : BitVec 32)
  | jmpRel32      (rel : BitVec 32)
  | ret
  -- Scalar GPR ALU / Moves
  | movRR64       (dst src : Gpr)
  | movImm32Z     (dst : Gpr) (imm : BitVec 32)
  | movImm32Sext  (dst : Gpr) (imm : BitVec 32)
  | movImm64      (dst : Gpr) (imm : BitVec 64)
  | xor32RR       (dst src : Gpr)
  | addRI8        (dst : Gpr) (imm : BitVec 8)
  | subRI8        (dst : Gpr) (imm : BitVec 8)
  | sub32RI8      (dst : Gpr) (imm : BitVec 8)
  | shlRI8        (dst : Gpr) (imm : BitVec 8)
  | orRR64        (dst src : Gpr)
  | leaDisp32     (dst base : Gpr) (disp : BitVec 32)
  -- Scalar Memory
  | loadU8Zero    (dst base : Gpr)
  | loadU32Disp8  (dst base : Gpr) (disp : BitVec 8)
  | loadU64Disp8  (dst base : Gpr) (disp : BitVec 8)
  | storeU8Zero   (base src : Gpr)
  -- 128-bit VEX/EVEX SIMD
  | vmovdquLoad128  (dst : YmmReg) (base : Gpr) (disp : BitVec 8)
  | vmovdquStore128 (base : Gpr) (disp : BitVec 8) (src : YmmReg)
  | vmovdqaRR128    (dst src : YmmReg)
  | vmovqFromGpr    (dst : YmmReg) (src : Gpr)
  | vpunpcklqdq128  (dst src1 src2 : YmmReg)
  | vpaddd128       (dst src1 src2 : YmmReg)
  | vpxor128        (dst src1 src2 : YmmReg)
  | vpshufd128      (dst src : YmmReg) (imm : UInt8)
  | vprold128       (dst src : YmmReg) (imm : UInt8)
  | vzeroupper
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

/-- Decode `mod=0` (disp=0) or `mod=1` (disp8) ModRM memory tail with no SIB (`rm != 4`,
and `rm != 5` for `mod=0`). Returns `(regLow3, baseGpr, disp8, bytesConsumed)`. -/
def decodeModRmDisp8 (bBit : Bool) (bs : List UInt8) : Option (UInt8 × Gpr × BitVec 8 × Nat) :=
  match bs with
  | modrm :: rest =>
    let md := modrm >>> 6
    let regF := (modrm >>> 3) &&& 7
    let rmF := modrm &&& 7
    if rmF == 4 then none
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

/-- Decode 2-byte (`0xC5`) VEX 128-bit (`L=0`) instructions and `vzeroupper`. -/
def decodeVex2Simd (b1 : UInt8) (tail : List UInt8) : Option (SimdInst × Nat) :=
  if b1 == 0xf8 then
    match tail with
    | 0x77 :: _ => some (.vzeroupper, 3)
    | _ => none
  else
    let rExt := (b1 &&& 0x80) == 0
    let lBit := (b1 &&& 0x04) != 0
    let pp   := b1 &&& 0x03
    let vvvv := (0x0f : UInt8) - ((b1 >>> 3) &&& 0x0f)
    if lBit then none
    else match tail with
    | 0x6f :: rest =>
      if pp == 0x02 && vvvv == 0 then
        -- vmovdqu xmm, [base + disp8] (F3 0F 6F)
        match decodeModRmDisp8 false rest with
        | some (regF, base, disp, n) =>
          match YmmReg.ofExtLow3 rExt regF with
          | some dst => some (.vmovdquLoad128 dst base disp, 3 + n)
          | none => none
        | none => none
      else if pp == 0x01 && vvvv == 0 then
        -- vmovdqa xmm, xmm (66 0F 6F, mod=3)
        match rest with
        | modrm :: _ =>
          if (modrm >>> 6) == 3 then
            match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7),
                  YmmReg.ofExtLow3 false (modrm &&& 7) with
            | some dst, some src => some (.vmovdqaRR128 dst src, 4)
            | _, _ => none
          else none
        | [] => none
      else none
    | 0x7f :: rest =>
      if pp == 0x02 && vvvv == 0 then
        -- vmovdqu [base + disp8], xmm (F3 0F 7F)
        match decodeModRmDisp8 false rest with
        | some (regF, base, disp, n) =>
          match YmmReg.ofExtLow3 rExt regF with
          | some src => some (.vmovdquStore128 base disp src, 3 + n)
          | none => none
        | none => none
      else none
    | 0x6c :: modrm :: _ =>
      if pp == 0x01 && (modrm >>> 6) == 3 then
        match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7),
              YmmReg.ofEnc? vvvv,
              YmmReg.ofExtLow3 false (modrm &&& 7) with
        | some dst, some src1, some src2 => some (.vpunpcklqdq128 dst src1 src2, 4)
        | _, _, _ => none
      else none
    | 0xfe :: modrm :: _ =>
      if pp == 0x01 && (modrm >>> 6) == 3 then
        match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7),
              YmmReg.ofEnc? vvvv,
              YmmReg.ofExtLow3 false (modrm &&& 7) with
        | some dst, some src1, some src2 => some (.vpaddd128 dst src1 src2, 4)
        | _, _, _ => none
      else none
    | 0xef :: modrm :: _ =>
      if pp == 0x01 && (modrm >>> 6) == 3 then
        match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7),
              YmmReg.ofEnc? vvvv,
              YmmReg.ofExtLow3 false (modrm &&& 7) with
        | some dst, some src1, some src2 => some (.vpxor128 dst src1 src2, 4)
        | _, _, _ => none
      else none
    | 0x70 :: modrm :: imm8 :: _ =>
      if pp == 0x01 && vvvv == 0 && (modrm >>> 6) == 3 then
        match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7),
              YmmReg.ofExtLow3 false (modrm &&& 7) with
        | some dst, some src => some (.vpshufd128 dst src imm8, 5)
        | _, _ => none
      else none
    | _ => none

/-- Decode 3-byte (`0xC4`) VEX 128-bit (`L=0`) instructions:
`vmovq xmm, r64` (`W=1, pp=66, map=0F, op=6E`) and
`vmovdqu [base + disp8], xmm` (`W=0, pp=F3, map=0F, op=7F`, extended base GPR). -/
def decodeVex3Simd (b1 b2 : UInt8) (tail : List UInt8) : Option (SimdInst × Nat) :=
  let rExt := (b1 &&& 0x80) == 0
  let xExt := (b1 &&& 0x40) == 0
  let bExt := (b1 &&& 0x20) == 0
  let map  := b1 &&& 0x1f
  let wBit := (b2 &&& 0x80) != 0
  let lBit := (b2 &&& 0x04) != 0
  let pp   := b2 &&& 0x03
  let vvvv := (0x0f : UInt8) - ((b2 >>> 3) &&& 0x0f)
  if map != 0x01 || xExt || lBit || vvvv != 0 then none
  else match tail with
  | 0x6e :: modrm :: _ =>
    if wBit && pp == 0x01 && (modrm >>> 6) == 3 then
      match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7),
            Gpr.ofExtLow3 bExt (modrm &&& 7) with
      | some dst, some src => some (.vmovqFromGpr dst src, 5)
      | _, _ => none
    else none
  | 0x7f :: rest =>
    if !wBit && pp == 0x02 then
      match decodeModRmDisp8 bExt rest with
      | some (regF, base, disp, n) =>
        match YmmReg.ofExtLow3 rExt regF with
        | some src => some (.vmovdquStore128 base disp src, 4 + n)
        | none => none
      | none => none
    else none
  | _ => none

/-- Decode 4-byte (`0x62`) EVEX 128-bit AVX-512VL `VPROLD xmm1, xmm2, imm8`
(`EVEX.128.66.0F.W0 72 /1 ib`). Strictly checks `mm=01`, `W=0`, fixed bit2=1, `pp=01`,
`z=0`, `L'L=00` (128-bit), `b=0`, `V'=1` (low 16), `aaa=000` (unmasked), `mod=3`, `reg=/1`. -/
def decodeEvexSimd (p0 p1 p2 : UInt8) (tail : List UInt8) : Option (SimdInst × Nat) :=
  let rExt  := (p0 &&& 0x80) == 0
  let xExt  := (p0 &&& 0x40) == 0
  let bExt  := (p0 &&& 0x20) == 0
  let rpExt := (p0 &&& 0x10) == 0
  let zero2 := (p0 &&& 0x0c) == 0
  let mm    := p0 &&& 0x03
  let wBit  := (p1 &&& 0x80) != 0
  let vvvv  := (0x0f : UInt8) - ((p1 >>> 3) &&& 0x0f)
  let fix1  := (p1 &&& 0x04) != 0
  let pp    := p1 &&& 0x03
  if !rExt && !xExt && !rpExt && zero2 && mm == 0x01 && !wBit && fix1 && pp == 0x01 && p2 == 0x08 then
    match tail with
    | 0x72 :: modrm :: imm8 :: _ =>
      if (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 1 then
        match YmmReg.ofEnc? vvvv, YmmReg.ofExtLow3 bExt (modrm &&& 7) with
        | some dst, some src => some (.vprold128 dst src imm8, 7)
        | _, _ => none
      else none
    | _ => none
  else none

/-- Decode REX.W (`0x48..0x4f`) scalar 64-bit instructions. -/
def decodeRexWSimd (rex : UInt8) (tail : List UInt8) : Option (SimdInst × Nat) :=
  let rBit := (rex &&& 4) != 0
  let xBit := (rex &&& 2) != 0
  let bBit := (rex &&& 1) != 0
  if xBit then none
  else match tail with
  | 0x83 :: modrm :: imm8 :: _ =>
    if !rBit && (modrm >>> 6) == 3 then
      let subOp := (modrm >>> 3) &&& 7
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst =>
        if subOp == 0 then some (.addRI8 dst imm8.toBitVec, 4)
        else if subOp == 5 then some (.subRI8 dst imm8.toBitVec, 4)
        else if subOp == 7 then some (.cmpRI8 dst imm8.toBitVec, 4)
        else none
      | none => none
    else none
  | 0x81 :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
    if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 7 then
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst => some (.cmpRI32 dst (le4 b0 b1 b2 b3), 7)
      | none => none
    else none
  | 0x85 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some r2, some r1 => some (.testRR64 r1 r2, 3)
      | _, _ => none
    else none
  | 0x89 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.movRR64 dst src, 3)
      | _, _ => none
    else none
  | 0x09 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.orRR64 dst src, 3)
      | _, _ => none
    else none
  | 0xc1 :: modrm :: imm8 :: _ =>
    if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 4 then
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst => some (.shlRI8 dst imm8.toBitVec, 4)
      | none => none
    else none
  | 0xc7 :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
    if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 0 then
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst => some (.movImm32Sext dst (le4 b0 b1 b2 b3), 7)
      | none => none
    else none
  | 0x8b :: rest =>
    match decodeModRmDisp8 bBit rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.loadU64Disp8 dst base disp, 2 + n)
      | none => none
    | none => none
  | 0x8d :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
    if (modrm >>> 6) == 2 && (modrm &&& 7) != 4 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst, some base => some (.leaDisp32 dst base (le4 b0 b1 b2 b3), 7)
      | _, _ => none
    else none
  | op :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    if !rBit && 0xb8 ≤ op && op ≤ 0xbf then
      match Gpr.ofExtLow3 bBit (op - 0xb8) with
      | some dst => some (.movImm64 dst (le8 b0 b1 b2 b3 b4 b5 b6 b7), 10)
      | none => none
    else none
  | _ => none

/-- Decode non-REX.W 32-bit/8-bit scalar instructions (with optional REX `0x40..0x47`). -/
def decodeScalarLow (rBit bBit : Bool) (prefLen : Nat) (tail : List UInt8) :
    Option (SimdInst × Nat) :=
  match tail with
  | 0x8b :: rest =>
    match decodeModRmDisp8 bBit rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.loadU32Disp8 dst base disp, prefLen + 1 + n)
      | none => none
    | none => none
  | 0x0f :: 0xb6 :: modrm :: _ =>
    if (modrm >>> 6) == 0 && (modrm &&& 7) != 4 && (modrm &&& 7) != 5 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst, some base => some (.loadU8Zero dst base, prefLen + 3)
      | _, _ => none
    else none
  | 0x31 :: modrm :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.xor32RR dst src, prefLen + 2)
      | _, _ => none
    else none
  | 0x88 :: modrm :: _ =>
    if (modrm >>> 6) == 0 && (modrm &&& 7) != 4 && (modrm &&& 7) != 5 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some base => some (.storeU8Zero base src, prefLen + 2)
      | _, _ => none
    else none
  | 0x83 :: modrm :: imm8 :: _ =>
    if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 5 then
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst => some (.sub32RI8 dst imm8.toBitVec, prefLen + 3)
      | none => none
    else none
  | op :: b0 :: b1 :: b2 :: b3 :: _ =>
    if !rBit && 0xb8 ≤ op && op ≤ 0xbf then
      match Gpr.ofExtLow3 bBit (op - 0xb8) with
      | some dst => some (.movImm32Z dst (le4 b0 b1 b2 b3), prefLen + 5)
      | none => none
    else none
  | _ => none

/-- Independent prefix-free raw-byte decoder for `SimdInst`. -/
def decodeSimdPrefix (bs : List UInt8) : Option (SimdInst × Nat) :=
  match bs with
  | 0xc5 :: b1 :: tail => decodeVex2Simd b1 tail
  | 0xc4 :: b1 :: b2 :: tail => decodeVex3Simd b1 b2 tail
  | 0x62 :: p0 :: p1 :: p2 :: tail => decodeEvexSimd p0 p1 p2 tail
  | 0xc3 :: _ => some (.ret, 1)
  | 0x72 :: rel :: _ => some (.jccRel8 .ult rel.toBitVec, 2)
  | 0x74 :: rel :: _ => some (.jccRel8 .eq  rel.toBitVec, 2)
  | 0x75 :: rel :: _ => some (.jccRel8 .ne  rel.toBitVec, 2)
  | 0x77 :: rel :: _ => some (.jccRel8 .ugt rel.toBitVec, 2)
  | 0x0f :: 0x85 :: b0 :: b1 :: b2 :: b3 :: _ =>
    some (.jccRel32 .ne (le4 b0 b1 b2 b3), 6)
  | 0xe9 :: b0 :: b1 :: b2 :: b3 :: _ =>
    some (.jmpRel32 (le4 b0 b1 b2 b3), 5)
  | rex :: tail =>
    if 0x48 ≤ rex && rex ≤ 0x4f then
      decodeRexWSimd rex tail
    else if rex == 0x41 || rex == 0x44 || rex == 0x45 then
      decodeScalarLow ((rex &&& 4) != 0) ((rex &&& 1) != 0) 1 tail
    else
      decodeScalarLow false false 0 bs
  | [] => none

/-- Decode the instruction at byte offset `pc` in `code`. -/
def decodeSimdAt (code : List UInt8) (pc : Nat) : Option (SimdInst × Nat) :=
  match decodeSimdPrefix (code.drop pc) with
  | some (inst, len) => some (inst, pc + len)
  | none => none

/-- Linearly decode an entire byte stream with fuel, returning `some insts` iff EVERY byte
is consumed cleanly with zero trailing bytes. -/
def decodeSimdStreamAux : Nat → List UInt8 → Option (List SimdInst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match decodeSimdPrefix bs with
    | some (inst, len) =>
      if len == 0 || len > bs.length then none
      else
        match decodeSimdStreamAux fuel (bs.drop len) with
        | some rest => some (inst :: rest)
        | none => none
    | none => none

def decodeSimdStream (bs : List UInt8) : Option (List SimdInst) :=
  decodeSimdStreamAux bs.length bs

/-- Architectural machine state for 128-bit/256-bit SIMD + x86-64 GPR execution. -/
structure SimdState where
  regs  : RegFile
  ymms  : YmmFile
  flags : X86Flags
  mem   : Mem
  pc    : Nat

/-- Relative signed 8-bit branch target from `nextPc`. -/
def branchTarget8 (nextPc : Nat) (rel : BitVec 8) : Nat :=
  (BitVec.ofNat 64 nextPc + BitVec.signExtend 64 rel).toNat

/-- Relative signed 32-bit branch target from `nextPc`. -/
def branchTarget32 (nextPc : Nat) (rel : BitVec 32) : Nat :=
  (BitVec.ofNat 64 nextPc + BitVec.signExtend 64 rel).toNat

/-- Flags for 32-bit `sub r32, imm8` (exact Intel SDM 32-bit ZF/CF/SF/OF). -/
def flagsOfSub32 (a b : BitVec 32) : X86Flags :=
  { zf  := (a == b)
    cf  := decide (a.toNat < b.toNat)
    sf  := (a - b).msb
    of_ := (a.msb != b.msb) && ((a - b).msb != a.msb) }

/-- Flags for 32-bit `xor r32, r32`. -/
def flagsOfXor32 (res : BitVec 32) : X86Flags :=
  { zf := (res == 0#32), cf := false, sf := res.msb, of_ := false }

/-- Flags for 64-bit `add r64, imm8`. -/
def flagsOfAdd64 (a b : BitVec 64) : X86Flags :=
  { zf  := (a + b == 0#64)
    cf  := decide (a.toNat + b.toNat ≥ 2 ^ 64)
    sf  := (a + b).msb
    of_ := (a.msb == b.msb) && ((a + b).msb != a.msb) }

/-- Intel SDM 64-bit `shl r64, imm8` (`sh = imm8 % 64`) architectural flag semantics:
    - `sh = 0`: flags unchanged (`prev`).
    - `sh > 0`: `ZF = (res == 0)`, `SF = MSB(res)`, `CF = last bit shifted out = a[64 - sh]`,
      `OF = (MSB(res) XOR CF)` for `sh = 1`, else undefined (explicitly cleared to `false`). -/
def flagsOfShl64 (a : BitVec 64) (sh : Nat) (prev : X86Flags) : X86Flags :=
  if sh == 0 then prev
  else
    let res := a <<< sh
    let cf := a.getLsbD (64 - sh)
    { zf  := (res == 0#64)
      cf  := cf
      sf  := res.msb
      of_ := if sh == 1 then (res.msb != cf) else false }

/-- Single-instruction step with explicit read/write memory authorization (`inAnyRangeSpanB`).
Returns `Sum.inl st'` on normal step, `Sum.inr st'` on `ret`, or `none` on decode/bounds fault. -/
def stepSimd (readRanges writeRanges : List MemRange) (code : List UInt8) (st : SimdState) :
    Option (Sum SimdState SimdState) :=
  match decodeSimdAt code st.pc with
  | none => none
  | some (inst, nextPc) =>
    match inst with
    | .ret => some (.inr { st with pc := nextPc })
    | .cmpRI8 dst imm =>
      let a := st.regs dst
      let b := BitVec.signExtend 64 imm
      some (.inl { st with flags := flagsOfSub a b, pc := nextPc })
    | .cmpRI32 dst imm =>
      let a := st.regs dst
      let b := BitVec.signExtend 64 imm
      some (.inl { st with flags := flagsOfSub a b, pc := nextPc })
    | .testRR64 r1 r2 =>
      some (.inl { st with flags := flagsOfTest (st.regs r1 &&& st.regs r2), pc := nextPc })
    | .jccRel8 cc rel =>
      let tgt := if evalCond cc st.flags then branchTarget8 nextPc rel else nextPc
      some (.inl { st with pc := tgt })
    | .jccRel32 cc rel =>
      let tgt := if evalCond cc st.flags then branchTarget32 nextPc rel else nextPc
      some (.inl { st with pc := tgt })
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
    | .addRI8 dst imm =>
      let a := st.regs dst
      let b := BitVec.signExtend 64 imm
      some (.inl { st with
        regs  := updateReg st.regs dst (a + b)
        flags := flagsOfAdd64 a b
        pc    := nextPc })
    | .subRI8 dst imm =>
      let a := st.regs dst
      let b := BitVec.signExtend 64 imm
      some (.inl { st with
        regs  := updateReg st.regs dst (a - b)
        flags := flagsOfSub a b
        pc    := nextPc })
    | .sub32RI8 dst imm =>
      let a := BitVec.extractLsb' 0 32 (st.regs dst)
      let b := BitVec.signExtend 32 imm
      let res := a - b
      some (.inl { st with
        regs  := updateReg st.regs dst (BitVec.zeroExtend 64 res)
        flags := flagsOfSub32 a b
        pc    := nextPc })
    | .shlRI8 dst imm =>
      let a := st.regs dst
      let sh := (imm.toNat) % 64
      some (.inl { st with
        regs  := updateReg st.regs dst (a <<< sh)
        flags := flagsOfShl64 a sh st.flags
        pc    := nextPc })
    | .orRR64 dst src =>
      let res := st.regs dst ||| st.regs src
      some (.inl { st with
        regs  := updateReg st.regs dst res
        flags := flagsOfTest res
        pc    := nextPc })
    | .leaDisp32 dst base disp =>
      let addr := st.regs base + BitVec.signExtend 64 disp
      some (.inl { st with regs := updateReg st.regs dst addr, pc := nextPc })
    | .loadU8Zero dst base =>
      let addr := st.regs base
      if inAnyRangeSpanB addr 1 readRanges then
        let v := BitVec.zeroExtend 64 (readU8Bv st.mem addr)
        some (.inl { st with regs := updateReg st.regs dst v, pc := nextPc })
      else none
    | .loadU32Disp8 dst base disp =>
      let addr := st.regs base + BitVec.signExtend 64 disp
      if inAnyRangeSpanB addr 4 readRanges then
        let v := BitVec.zeroExtend 64 (readU32 st.mem addr)
        some (.inl { st with regs := updateReg st.regs dst v, pc := nextPc })
      else none
    | .loadU64Disp8 dst base disp =>
      let addr := st.regs base + BitVec.signExtend 64 disp
      if inAnyRangeSpanB addr 8 readRanges then
        let v := readU64 st.mem addr
        some (.inl { st with regs := updateReg st.regs dst v, pc := nextPc })
      else none
    | .storeU8Zero base src =>
      let addr := st.regs base
      if inAnyRangeSpanB addr 1 writeRanges then
        let b := BitVec.extractLsb' 0 8 (st.regs src)
        some (.inl { st with mem := writeU8Bv st.mem addr b, pc := nextPc })
      else none
    | .vmovdquLoad128 dst base disp =>
      let addr := st.regs base + BitVec.signExtend 64 disp
      if inAnyRangeSpanB addr 16 readRanges then
        let v := readU128 st.mem addr
        some (.inl { st with ymms := updateYmm st.ymms dst v, pc := nextPc })
      else none
    | .vmovdquStore128 base disp src =>
      let addr := st.regs base + BitVec.signExtend 64 disp
      if inAnyRangeSpanB addr 16 writeRanges then
        let m' := writeU128 st.mem addr (st.ymms src)
        some (.inl { st with mem := m', pc := nextPc })
      else none
    | .vmovdqaRR128 dst src =>
      some (.inl { st with ymms := updateYmm st.ymms dst (xmmLow128 (st.ymms src)), pc := nextPc })
    | .vmovqFromGpr dst src =>
      some (.inl { st with ymms := updateYmm st.ymms dst (xmmMovQ (st.regs src)), pc := nextPc })
    | .vpunpcklqdq128 dst src1 src2 =>
      some (.inl { st with
        ymms := updateYmm st.ymms dst (xmmUnpckLqDq (st.ymms src1) (st.ymms src2)), pc := nextPc })
    | .vpaddd128 dst src1 src2 =>
      some (.inl { st with
        ymms := updateYmm st.ymms dst (xmmAdd32 (st.ymms src1) (st.ymms src2)), pc := nextPc })
    | .vpxor128 dst src1 src2 =>
      some (.inl { st with
        ymms := updateYmm st.ymms dst (xmmXor128 (st.ymms src1) (st.ymms src2)), pc := nextPc })
    | .vpshufd128 dst src imm =>
      some (.inl { st with
        ymms := updateYmm st.ymms dst (xmmShufD (st.ymms src) imm), pc := nextPc })
    | .vprold128 dst src imm =>
      some (.inl { st with
        ymms := updateYmm st.ymms dst (xmmRotl32 (st.ymms src) imm), pc := nextPc })
    | .vzeroupper =>
      some (.inl { st with ymms := vzeroupperFile st.ymms, pc := nextPc })

/-- Execute up to `fuel` steps until `ret` (returns `some finalState`). -/
def execSimd (readRanges writeRanges : List MemRange) (code : List UInt8) :
    Nat → SimdState → Option SimdState
  | 0, _ => none
  | fuel + 1, st =>
    match stepSimd readRanges writeRanges code st with
    | none => none
    | some (.inr stFin) => some stFin
    | some (.inl stNext) => execSimd readRanges writeRanges code fuel stNext

/-- Execute exactly `n` non-returning steps (convenient for straight-line & loop proofs). -/
def execSimdN (readRanges writeRanges : List MemRange) (code : List UInt8) :
    Nat → SimdState → Option SimdState
  | 0, st => some st
  | n + 1, st =>
    match stepSimd readRanges writeRanges code st with
    | some (.inl stNext) => execSimdN readRanges writeRanges code n stNext
    | _ => none

private theorem execSimd_append (rr wr : List MemRange) (code : List UInt8)
    (n fuel : Nat) (st stMid stFin : SimdState)
    (h1 : execSimdN rr wr code n st = some stMid)
    (h2 : execSimd rr wr code fuel stMid = some stFin) :
    execSimd rr wr code (n + fuel) st = some stFin := by
  induction n generalizing st with
  | zero =>
    simp only [execSimdN, Option.some.injEq] at h1
    subst h1; simpa using h2
  | succ k ih =>
    simp only [execSimdN] at h1
    cases hstep : stepSimd rr wr code st with
    | none => simp [hstep] at h1
    | some res =>
      cases res with
      | inr _ => simp [hstep] at h1
      | inl stNext =>
        simp [hstep] at h1
        rw [Nat.succ_add]
        simp only [execSimd, hstep]
        exact ih stNext h1

private theorem execSimdN_append (rr wr : List MemRange) (code : List UInt8)
    (n1 n2 : Nat) (st stMid stEnd : SimdState)
    (h1 : execSimdN rr wr code n1 st = some stMid)
    (h2 : execSimdN rr wr code n2 stMid = some stEnd) :
    execSimdN rr wr code (n1 + n2) st = some stEnd := by
  induction n1 generalizing st with
  | zero =>
    simp only [execSimdN, Option.some.injEq] at h1
    subst h1; simpa using h2
  | succ k ih =>
    simp only [execSimdN] at h1
    cases hstep : stepSimd rr wr code st with
    | none => simp [hstep] at h1
    | some res =>
      cases res with
      | inr _ => simp [hstep] at h1
      | inl stNext =>
        simp [hstep] at h1
        rw [Nat.succ_add]
        simp only [execSimdN, hstep]
        exact ih stNext h1

/-! ### Automatic Frame Preservation Across `writeU128`, `stepSimd`, `execSimd` -/

private theorem writeU128_preserves_frame {m0 m1 : Mem} {addr : BitVec 64} {v : Ymm}
    {ranges : List MemRange}
    (hframe : memFramePreserved m0 m1 ranges)
    (hin : inAnyRangeSpanB addr 16 ranges = true) :
    memFramePreserved m0 (writeU128 m1 addr v) ranges := by
  rcases inAnyRangeSpanB_exists hin with ⟨r, hrmem, hspan⟩
  have hbyte : ∀ k : Nat, k < 16 → inRange (addr + BitVec.ofNat 64 k) r :=
    fun k hk => span_byte_inRange_offset addr 16 k r (by omega) hk hspan
  have h0 : inRange addr r := by simpa [BitVec.add_zero] using hbyte 0 (by omega)
  have hadd : ∀ (a b : Nat), (addr + BitVec.ofNat 64 a) + BitVec.ofNat 64 b =
      addr + BitVec.ofNat 64 (a + b) := by
    intro a b
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold writeU128 writeU32 writeU8Bv
  apply writeU8_preserves_frame _ ⟨r, hrmem, by rw [hadd 12 3]; exact hbyte 15 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, by rw [hadd 12 2]; exact hbyte 14 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, by rw [hadd 12 1]; exact hbyte 13 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, hbyte 12 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, by rw [hadd 8 3]; exact hbyte 11 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, by rw [hadd 8 2]; exact hbyte 10 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, by rw [hadd 8 1]; exact hbyte 9 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, hbyte 8 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, by rw [hadd 4 3]; exact hbyte 7 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, by rw [hadd 4 2]; exact hbyte 6 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, by rw [hadd 4 1]; exact hbyte 5 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, hbyte 4 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, hbyte 3 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, hbyte 2 (by omega)⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, hbyte 1 (by omega)⟩
  exact writeU8_preserves_frame hframe ⟨r, hrmem, h0⟩

theorem stepSimd_preserves_frame {rr wr : List MemRange} {code : List UInt8}
    {st st' : SimdState} {m0 : Mem}
    (hframe : memFramePreserved m0 st.mem wr)
    (hstep : stepSimd rr wr code st = some (.inl st') ∨ stepSimd rr wr code st = some (.inr st')) :
    memFramePreserved m0 st'.mem wr := by
  unfold stepSimd at hstep
  cases hdec : decodeSimdAt code st.pc with
  | none => simp [hdec] at hstep
  | some p =>
    rcases p with ⟨inst, nextPc⟩
    simp only [hdec] at hstep
    cases inst with
    | storeU8Zero base src =>
      simp only at hstep
      split at hstep
      · rename_i hin
        rcases hstep with h | h
        · injection h with h; cases h
          exact writeU8Bv_preserves_frame hframe hin
        · cases h
      · simp at hstep
    | vmovdquStore128 base disp src =>
      simp only at hstep
      split at hstep
      · rename_i hin
        rcases hstep with h | h
        · injection h with h; cases h
          exact writeU128_preserves_frame hframe hin
        · cases h
      · simp at hstep
    | loadU8Zero _ _ | loadU32Disp8 _ _ _ | loadU64Disp8 _ _ _ | vmovdquLoad128 _ _ _ =>
      simp only at hstep
      split at hstep
      · rcases hstep with h | h
        · injection h with h; cases h; exact hframe
        · cases h
      · simp at hstep
    | _ =>
      simp only at hstep
      rcases hstep with h | h <;> (try cases h) <;> exact hframe

theorem execSimd_preserves_frame {rr wr : List MemRange} {code : List UInt8}
    {fuel : Nat} {st0 stFin : SimdState}
    (hexec : execSimd rr wr code fuel st0 = some stFin) :
    memFramePreserved st0.mem stFin.mem wr := by
  have aux : ∀ (f : Nat) (st : SimdState),
      memFramePreserved st0.mem st.mem wr →
      execSimd rr wr code f st = some stFin →
      memFramePreserved st0.mem stFin.mem wr := by
    intro f
    induction f with
    | zero => intro _ _ h; simp [execSimd] at h
    | succ k ih =>
      intro st hf h
      simp only [execSimd] at h
      cases hs : stepSimd rr wr code st with
      | none => simp [hs] at h
      | some res =>
        cases res with
        | inr stF =>
          simp only [hs, Option.some.injEq] at h
          subst h
          exact stepSimd_preserves_frame hf (Or.inr hs)
        | inl stN =>
          simp only [hs] at h
          exact ih stN (stepSimd_preserves_frame hf (Or.inl hs)) h
  exact aux fuel st0 (memFramePreserved_refl st0.mem wr) hexec

/-! ============================================================================
    SECTION 4: Factored Per-Instruction Decode Proofs (All 123 Instructions),
               534-Byte Completeness & Fail-Closed 1-Bit Tamper Negative Controls
    ============================================================================ -/

/-- Flip a bitmask at byte offset `idx` in a byte list (for negative tamper controls). -/
def tamperByteAt (bs : List UInt8) (idx : Nat) (mask : UInt8) : List UInt8 :=
  match bs, idx with
  | [], _ => []
  | b :: rest, 0 => (b ^^^ mask) :: rest
  | b :: rest, n + 1 => b :: tamperByteAt rest n mask

theorem chacha20SimdBytes_decodes_all_534_bytes :
    (decodeSimdStream chacha20SimdBytes).isSome = true := rfl

theorem chacha20SimdBytes_decoded_inst_count :
    (decodeSimdStream chacha20SimdBytes).map List.length = some 123 := rfl

/-- Fail-closed 1-bit tamper negative control #1: flipping bit 0 of the VEX prefix at
offset `0x00a` (`vmovdqu xmm5, [rdi]`) causes raw-byte decoding to reject with `none`. -/
theorem chacha20SimdBytes_tamper_vex_fails_closed :
    decodeSimdStream (tamperByteAt chacha20SimdBytes 0x00a 0x01) = none := rfl

/-- Fail-closed 1-bit tamper negative control #2: flipping bit 0 of the EVEX prefix at
offset `0x072` (`vprold xmm3, xmm3, 16`) causes raw-byte decoding to reject with `none`. -/
theorem chacha20SimdBytes_tamper_evex_fails_closed :
    decodeSimdStream (tamperByteAt chacha20SimdBytes 0x072 0x01) = none := rfl

/-- Fail-closed 1-bit tamper negative control #3: flipping bit 2 (`L` bit) of the VEX
byte at `0x06b` (`vpaddd xmm0, xmm0, xmm1`) into a 256-bit YMM form rejects with `none`. -/
theorem chacha20SimdBytes_tamper_vex_lbit_fails_closed :
    decodeSimdStream (tamperByteAt chacha20SimdBytes 0x06b 0x04) = none := rfl

private theorem dec_0x000 : decodeSimdAt chacha20SimdBytes 0x000 = some (.cmpRI8 .rdx 0x01#8, 0x004) := rfl
private theorem dec_0x004 : decodeSimdAt chacha20SimdBytes 0x004 = some (.jccRel32 .ne 0x00000131#32, 0x00a) := rfl
private theorem dec_0x00a : decodeSimdAt chacha20SimdBytes 0x00a = some (.vmovdquLoad128 .ymm5 .rdi 0x00#8, 0x00e) := rfl
private theorem dec_0x00e : decodeSimdAt chacha20SimdBytes 0x00e = some (.vmovdquLoad128 .ymm6 .rdi 0x10#8, 0x013) := rfl
private theorem dec_0x013 : decodeSimdAt chacha20SimdBytes 0x013 = some (.loadU32Disp8 .rax .rdi 0x2c#8, 0x016) := rfl
private theorem dec_0x016 : decodeSimdAt chacha20SimdBytes 0x016 = some (.loadU32Disp8 .r10 .rdi 0x20#8, 0x01a) := rfl
private theorem dec_0x01a : decodeSimdAt chacha20SimdBytes 0x01a = some (.shlRI8 .r10 0x20#8, 0x01e) := rfl
private theorem dec_0x01e : decodeSimdAt chacha20SimdBytes 0x01e = some (.orRR64 .rax .r10, 0x021) := rfl
private theorem dec_0x021 : decodeSimdAt chacha20SimdBytes 0x021 = some (.vmovqFromGpr .ymm7 .rax, 0x026) := rfl
private theorem dec_0x026 : decodeSimdAt chacha20SimdBytes 0x026 = some (.loadU64Disp8 .r10 .rdi 0x24#8, 0x02a) := rfl
private theorem dec_0x02a : decodeSimdAt chacha20SimdBytes 0x02a = some (.vmovqFromGpr .ymm0 .r10, 0x02f) := rfl
private theorem dec_0x02f : decodeSimdAt chacha20SimdBytes 0x02f = some (.vpunpcklqdq128 .ymm7 .ymm7 .ymm0, 0x033) := rfl
private theorem dec_0x033 : decodeSimdAt chacha20SimdBytes 0x033 = some (.movImm64 .rax 0x3320646e61707865#64, 0x03d) := rfl
private theorem dec_0x03d : decodeSimdAt chacha20SimdBytes 0x03d = some (.vmovqFromGpr .ymm4 .rax, 0x042) := rfl
private theorem dec_0x042 : decodeSimdAt chacha20SimdBytes 0x042 = some (.movImm64 .r10 0x6b20657479622d32#64, 0x04c) := rfl
private theorem dec_0x04c : decodeSimdAt chacha20SimdBytes 0x04c = some (.vmovqFromGpr .ymm0 .r10, 0x051) := rfl
private theorem dec_0x051 : decodeSimdAt chacha20SimdBytes 0x051 = some (.vpunpcklqdq128 .ymm4 .ymm4 .ymm0, 0x055) := rfl
private theorem dec_0x055 : decodeSimdAt chacha20SimdBytes 0x055 = some (.vmovdqaRR128 .ymm0 .ymm4, 0x059) := rfl
private theorem dec_0x059 : decodeSimdAt chacha20SimdBytes 0x059 = some (.vmovdqaRR128 .ymm1 .ymm5, 0x05d) := rfl
private theorem dec_0x05d : decodeSimdAt chacha20SimdBytes 0x05d = some (.vmovdqaRR128 .ymm2 .ymm6, 0x061) := rfl
private theorem dec_0x061 : decodeSimdAt chacha20SimdBytes 0x061 = some (.vmovdqaRR128 .ymm3 .ymm7, 0x065) := rfl
private theorem dec_0x065 : decodeSimdAt chacha20SimdBytes 0x065 = some (.movImm32Z .rax 0x0000000a#32, 0x06a) := rfl
private theorem dec_0x06a : decodeSimdAt chacha20SimdBytes 0x06a = some (.vpaddd128 .ymm0 .ymm0 .ymm1, 0x06e) := rfl
private theorem dec_0x06e : decodeSimdAt chacha20SimdBytes 0x06e = some (.vpxor128 .ymm3 .ymm3 .ymm0, 0x072) := rfl
private theorem dec_0x072 : decodeSimdAt chacha20SimdBytes 0x072 = some (.vprold128 .ymm3 .ymm3 0x10, 0x079) := rfl
private theorem dec_0x079 : decodeSimdAt chacha20SimdBytes 0x079 = some (.vpaddd128 .ymm2 .ymm2 .ymm3, 0x07d) := rfl
private theorem dec_0x07d : decodeSimdAt chacha20SimdBytes 0x07d = some (.vpxor128 .ymm1 .ymm1 .ymm2, 0x081) := rfl
private theorem dec_0x081 : decodeSimdAt chacha20SimdBytes 0x081 = some (.vprold128 .ymm1 .ymm1 0x0c, 0x088) := rfl
private theorem dec_0x088 : decodeSimdAt chacha20SimdBytes 0x088 = some (.vpaddd128 .ymm0 .ymm0 .ymm1, 0x08c) := rfl
private theorem dec_0x08c : decodeSimdAt chacha20SimdBytes 0x08c = some (.vpxor128 .ymm3 .ymm3 .ymm0, 0x090) := rfl
private theorem dec_0x090 : decodeSimdAt chacha20SimdBytes 0x090 = some (.vpshufd128 .ymm0 .ymm0 0x93, 0x095) := rfl
private theorem dec_0x095 : decodeSimdAt chacha20SimdBytes 0x095 = some (.vprold128 .ymm3 .ymm3 0x08, 0x09c) := rfl
private theorem dec_0x09c : decodeSimdAt chacha20SimdBytes 0x09c = some (.vpaddd128 .ymm2 .ymm2 .ymm3, 0x0a0) := rfl
private theorem dec_0x0a0 : decodeSimdAt chacha20SimdBytes 0x0a0 = some (.vpshufd128 .ymm3 .ymm3 0x4e, 0x0a5) := rfl
private theorem dec_0x0a5 : decodeSimdAt chacha20SimdBytes 0x0a5 = some (.vpxor128 .ymm1 .ymm1 .ymm2, 0x0a9) := rfl
private theorem dec_0x0a9 : decodeSimdAt chacha20SimdBytes 0x0a9 = some (.vpshufd128 .ymm2 .ymm2 0x39, 0x0ae) := rfl
private theorem dec_0x0ae : decodeSimdAt chacha20SimdBytes 0x0ae = some (.vprold128 .ymm1 .ymm1 0x07, 0x0b5) := rfl
private theorem dec_0x0b5 : decodeSimdAt chacha20SimdBytes 0x0b5 = some (.vpaddd128 .ymm0 .ymm0 .ymm1, 0x0b9) := rfl
private theorem dec_0x0b9 : decodeSimdAt chacha20SimdBytes 0x0b9 = some (.vpxor128 .ymm3 .ymm3 .ymm0, 0x0bd) := rfl
private theorem dec_0x0bd : decodeSimdAt chacha20SimdBytes 0x0bd = some (.vprold128 .ymm3 .ymm3 0x10, 0x0c4) := rfl
private theorem dec_0x0c4 : decodeSimdAt chacha20SimdBytes 0x0c4 = some (.vpaddd128 .ymm2 .ymm2 .ymm3, 0x0c8) := rfl
private theorem dec_0x0c8 : decodeSimdAt chacha20SimdBytes 0x0c8 = some (.vpxor128 .ymm1 .ymm1 .ymm2, 0x0cc) := rfl
private theorem dec_0x0cc : decodeSimdAt chacha20SimdBytes 0x0cc = some (.vprold128 .ymm1 .ymm1 0x0c, 0x0d3) := rfl
private theorem dec_0x0d3 : decodeSimdAt chacha20SimdBytes 0x0d3 = some (.vpaddd128 .ymm0 .ymm0 .ymm1, 0x0d7) := rfl
private theorem dec_0x0d7 : decodeSimdAt chacha20SimdBytes 0x0d7 = some (.vpxor128 .ymm3 .ymm3 .ymm0, 0x0db) := rfl
private theorem dec_0x0db : decodeSimdAt chacha20SimdBytes 0x0db = some (.vpshufd128 .ymm0 .ymm0 0x39, 0x0e0) := rfl
private theorem dec_0x0e0 : decodeSimdAt chacha20SimdBytes 0x0e0 = some (.vprold128 .ymm3 .ymm3 0x08, 0x0e7) := rfl
private theorem dec_0x0e7 : decodeSimdAt chacha20SimdBytes 0x0e7 = some (.vpaddd128 .ymm2 .ymm2 .ymm3, 0x0eb) := rfl
private theorem dec_0x0eb : decodeSimdAt chacha20SimdBytes 0x0eb = some (.vpshufd128 .ymm3 .ymm3 0x4e, 0x0f0) := rfl
private theorem dec_0x0f0 : decodeSimdAt chacha20SimdBytes 0x0f0 = some (.vpxor128 .ymm1 .ymm1 .ymm2, 0x0f4) := rfl
private theorem dec_0x0f4 : decodeSimdAt chacha20SimdBytes 0x0f4 = some (.vpshufd128 .ymm2 .ymm2 0x93, 0x0f9) := rfl
private theorem dec_0x0f9 : decodeSimdAt chacha20SimdBytes 0x0f9 = some (.vprold128 .ymm1 .ymm1 0x07, 0x100) := rfl
private theorem dec_0x100 : decodeSimdAt chacha20SimdBytes 0x100 = some (.sub32RI8 .rax 0x01#8, 0x103) := rfl
private theorem dec_0x103 : decodeSimdAt chacha20SimdBytes 0x103 = some (.jccRel32 .ne 0xffffff61#32, 0x109) := rfl
private theorem dec_0x109 : decodeSimdAt chacha20SimdBytes 0x109 = some (.vpaddd128 .ymm0 .ymm0 .ymm4, 0x10d) := rfl
private theorem dec_0x10d : decodeSimdAt chacha20SimdBytes 0x10d = some (.vpaddd128 .ymm1 .ymm1 .ymm5, 0x111) := rfl
private theorem dec_0x111 : decodeSimdAt chacha20SimdBytes 0x111 = some (.vpaddd128 .ymm2 .ymm2 .ymm6, 0x115) := rfl
private theorem dec_0x115 : decodeSimdAt chacha20SimdBytes 0x115 = some (.vpaddd128 .ymm3 .ymm3 .ymm7, 0x119) := rfl
private theorem dec_0x119 : decodeSimdAt chacha20SimdBytes 0x119 = some (.cmpRI8 .rdx 0x01#8, 0x11d) := rfl
private theorem dec_0x11d : decodeSimdAt chacha20SimdBytes 0x11d = some (.jccRel8 .ne 0x52#8, 0x11f) := rfl
private theorem dec_0x11f : decodeSimdAt chacha20SimdBytes 0x11f = some (.vmovdquStore128 .rsi 0x00#8 .ymm0, 0x123) := rfl
private theorem dec_0x123 : decodeSimdAt chacha20SimdBytes 0x123 = some (.vmovdquStore128 .rsi 0x10#8 .ymm1, 0x128) := rfl
private theorem dec_0x128 : decodeSimdAt chacha20SimdBytes 0x128 = some (.vmovdquStore128 .rsi 0x20#8 .ymm2, 0x12d) := rfl
private theorem dec_0x12d : decodeSimdAt chacha20SimdBytes 0x12d = some (.vmovdquStore128 .rsi 0x30#8 .ymm3, 0x132) := rfl
private theorem dec_0x132 : decodeSimdAt chacha20SimdBytes 0x132 = some (.vzeroupper, 0x135) := rfl
private theorem dec_0x135 : decodeSimdAt chacha20SimdBytes 0x135 = some (.movImm32Z .rax 0x00000040#32, 0x13a) := rfl
private theorem dec_0x13a : decodeSimdAt chacha20SimdBytes 0x13a = some (.ret, 0x13b) := rfl
private theorem dec_0x13b : decodeSimdAt chacha20SimdBytes 0x13b = some (.cmpRI8 .rdx 0x02#8, 0x13f) := rfl
private theorem dec_0x13f : decodeSimdAt chacha20SimdBytes 0x13f = some (.jccRel8 .ne 0x1d#8, 0x141) := rfl
private theorem dec_0x141 : decodeSimdAt chacha20SimdBytes 0x141 = some (.cmpRI32 .rcx 0x00000400#32, 0x148) := rfl
private theorem dec_0x148 : decodeSimdAt chacha20SimdBytes 0x148 = some (.jccRel8 .ugt 0x1c#8, 0x14a) := rfl
private theorem dec_0x14a : decodeSimdAt chacha20SimdBytes 0x14a = some (.testRR64 .rcx .rcx, 0x14d) := rfl
private theorem dec_0x14d : decodeSimdAt chacha20SimdBytes 0x14d = some (.jccRel8 .eq 0x1f#8, 0x14f) := rfl
private theorem dec_0x14f : decodeSimdAt chacha20SimdBytes 0x14f = some (.movRR64 .r8 .rcx, 0x152) := rfl
private theorem dec_0x152 : decodeSimdAt chacha20SimdBytes 0x152 = some (.leaDisp32 .r9 .rsi 0x00000400#32, 0x159) := rfl
private theorem dec_0x159 : decodeSimdAt chacha20SimdBytes 0x159 = some (.jmpRel32 0xfffffeac#32, 0x15e) := rfl
private theorem dec_0x15e : decodeSimdAt chacha20SimdBytes 0x15e = some (.movImm32Sext .rax 0xffffffd4#32, 0x165) := rfl
private theorem dec_0x165 : decodeSimdAt chacha20SimdBytes 0x165 = some (.ret, 0x166) := rfl
private theorem dec_0x166 : decodeSimdAt chacha20SimdBytes 0x166 = some (.movImm32Sext .rax 0xffffffff#32, 0x16d) := rfl
private theorem dec_0x16d : decodeSimdAt chacha20SimdBytes 0x16d = some (.ret, 0x16e) := rfl
private theorem dec_0x16e : decodeSimdAt chacha20SimdBytes 0x16e = some (.xor32RR .rax .rax, 0x170) := rfl
private theorem dec_0x170 : decodeSimdAt chacha20SimdBytes 0x170 = some (.ret, 0x171) := rfl
private theorem dec_0x171 : decodeSimdAt chacha20SimdBytes 0x171 = some (.cmpRI8 .r8 0x40#8, 0x175) := rfl
private theorem dec_0x175 : decodeSimdAt chacha20SimdBytes 0x175 = some (.jccRel8 .ult 0x5b#8, 0x177) := rfl
private theorem dec_0x177 : decodeSimdAt chacha20SimdBytes 0x177 = some (.vmovdquLoad128 .ymm8 .rsi 0x00#8, 0x17b) := rfl
private theorem dec_0x17b : decodeSimdAt chacha20SimdBytes 0x17b = some (.vpxor128 .ymm0 .ymm8 .ymm0, 0x17f) := rfl
private theorem dec_0x17f : decodeSimdAt chacha20SimdBytes 0x17f = some (.vmovdquStore128 .r9 0x00#8 .ymm0, 0x184) := rfl
private theorem dec_0x184 : decodeSimdAt chacha20SimdBytes 0x184 = some (.vmovdquLoad128 .ymm8 .rsi 0x10#8, 0x189) := rfl
private theorem dec_0x189 : decodeSimdAt chacha20SimdBytes 0x189 = some (.vpxor128 .ymm1 .ymm8 .ymm1, 0x18d) := rfl
private theorem dec_0x18d : decodeSimdAt chacha20SimdBytes 0x18d = some (.vmovdquStore128 .r9 0x10#8 .ymm1, 0x193) := rfl
private theorem dec_0x193 : decodeSimdAt chacha20SimdBytes 0x193 = some (.vmovdquLoad128 .ymm8 .rsi 0x20#8, 0x198) := rfl
private theorem dec_0x198 : decodeSimdAt chacha20SimdBytes 0x198 = some (.vpxor128 .ymm2 .ymm8 .ymm2, 0x19c) := rfl
private theorem dec_0x19c : decodeSimdAt chacha20SimdBytes 0x19c = some (.vmovdquStore128 .r9 0x20#8 .ymm2, 0x1a2) := rfl
private theorem dec_0x1a2 : decodeSimdAt chacha20SimdBytes 0x1a2 = some (.vmovdquLoad128 .ymm8 .rsi 0x30#8, 0x1a7) := rfl
private theorem dec_0x1a7 : decodeSimdAt chacha20SimdBytes 0x1a7 = some (.vpxor128 .ymm3 .ymm8 .ymm3, 0x1ab) := rfl
private theorem dec_0x1ab : decodeSimdAt chacha20SimdBytes 0x1ab = some (.vmovdquStore128 .r9 0x30#8 .ymm3, 0x1b1) := rfl
private theorem dec_0x1b1 : decodeSimdAt chacha20SimdBytes 0x1b1 = some (.addRI8 .rsi 0x40#8, 0x1b5) := rfl
private theorem dec_0x1b5 : decodeSimdAt chacha20SimdBytes 0x1b5 = some (.addRI8 .r9 0x40#8, 0x1b9) := rfl
private theorem dec_0x1b9 : decodeSimdAt chacha20SimdBytes 0x1b9 = some (.subRI8 .r8 0x40#8, 0x1bd) := rfl
private theorem dec_0x1bd : decodeSimdAt chacha20SimdBytes 0x1bd = some (.jccRel8 .eq 0x50#8, 0x1bf) := rfl
private theorem dec_0x1bf : decodeSimdAt chacha20SimdBytes 0x1bf = some (.movImm32Z .rax 0x00000001#32, 0x1c4) := rfl
private theorem dec_0x1c4 : decodeSimdAt chacha20SimdBytes 0x1c4 = some (.vmovqFromGpr .ymm0 .rax, 0x1c9) := rfl
private theorem dec_0x1c9 : decodeSimdAt chacha20SimdBytes 0x1c9 = some (.vpaddd128 .ymm7 .ymm7 .ymm0, 0x1cd) := rfl
private theorem dec_0x1cd : decodeSimdAt chacha20SimdBytes 0x1cd = some (.jmpRel32 0xfffffe83#32, 0x1d2) := rfl
private theorem dec_0x1d2 : decodeSimdAt chacha20SimdBytes 0x1d2 = some (.subRI8 .rsp 0x40#8, 0x1d6) := rfl
private theorem dec_0x1d6 : decodeSimdAt chacha20SimdBytes 0x1d6 = some (.movRR64 .rdi .rsp, 0x1d9) := rfl
private theorem dec_0x1d9 : decodeSimdAt chacha20SimdBytes 0x1d9 = some (.vmovdquStore128 .rdi 0x00#8 .ymm0, 0x1dd) := rfl
private theorem dec_0x1dd : decodeSimdAt chacha20SimdBytes 0x1dd = some (.vmovdquStore128 .rdi 0x10#8 .ymm1, 0x1e2) := rfl
private theorem dec_0x1e2 : decodeSimdAt chacha20SimdBytes 0x1e2 = some (.vmovdquStore128 .rdi 0x20#8 .ymm2, 0x1e7) := rfl
private theorem dec_0x1e7 : decodeSimdAt chacha20SimdBytes 0x1e7 = some (.vmovdquStore128 .rdi 0x30#8 .ymm3, 0x1ec) := rfl
private theorem dec_0x1ec : decodeSimdAt chacha20SimdBytes 0x1ec = some (.loadU8Zero .rax .rdi, 0x1ef) := rfl
private theorem dec_0x1ef : decodeSimdAt chacha20SimdBytes 0x1ef = some (.loadU8Zero .r11 .rsi, 0x1f3) := rfl
private theorem dec_0x1f3 : decodeSimdAt chacha20SimdBytes 0x1f3 = some (.xor32RR .rax .r11, 0x1f6) := rfl
private theorem dec_0x1f6 : decodeSimdAt chacha20SimdBytes 0x1f6 = some (.storeU8Zero .r9 .rax, 0x1f9) := rfl
private theorem dec_0x1f9 : decodeSimdAt chacha20SimdBytes 0x1f9 = some (.addRI8 .rdi 0x01#8, 0x1fd) := rfl
private theorem dec_0x1fd : decodeSimdAt chacha20SimdBytes 0x1fd = some (.addRI8 .rsi 0x01#8, 0x201) := rfl
private theorem dec_0x201 : decodeSimdAt chacha20SimdBytes 0x201 = some (.addRI8 .r9 0x01#8, 0x205) := rfl
private theorem dec_0x205 : decodeSimdAt chacha20SimdBytes 0x205 = some (.subRI8 .r8 0x01#8, 0x209) := rfl
private theorem dec_0x209 : decodeSimdAt chacha20SimdBytes 0x209 = some (.jccRel8 .ne 0xe1#8, 0x20b) := rfl
private theorem dec_0x20b : decodeSimdAt chacha20SimdBytes 0x20b = some (.addRI8 .rsp 0x40#8, 0x20f) := rfl
private theorem dec_0x20f : decodeSimdAt chacha20SimdBytes 0x20f = some (.vzeroupper, 0x212) := rfl
private theorem dec_0x212 : decodeSimdAt chacha20SimdBytes 0x212 = some (.movRR64 .rax .rcx, 0x215) := rfl
private theorem dec_0x215 : decodeSimdAt chacha20SimdBytes 0x215 = some (.ret, 0x216) := rfl

/-! ============================================================================
    SECTION 5: Universal ChaCha20 Algebraic Equivalence, Setup, 10-Double-Round
               XMM Loop, and Memory Serialization / XOR Bridges
    ============================================================================ -/

/-- Read `len` consecutive bytes starting at `base + off` from `mem` as `List Nat`
(matching `NobleRfc8439Sem`'s byte-list representation). -/
def readMemBytesAux (mem : Mem) (base : BitVec 64) (off : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (mem (base + BitVec.ofNat 64 off)).toNat :: readMemBytesAux mem base (off + 1) n

def readMemBytes (mem : Mem) (base : BitVec 64) (len : Nat) : List Nat :=
  readMemBytesAux mem base 0 len

/-- Extract the 16-word RFC 8439 `ChaChaState` from the 4 XMM row registers `(r0, r1, r2, r3)`. -/
def stateOfRows (r0 r1 r2 r3 : Ymm) : ChaChaState where
  s0  := (getDword r0 0).toNat; s1  := (getDword r0 1).toNat
  s2  := (getDword r0 2).toNat; s3  := (getDword r0 3).toNat
  s4  := (getDword r1 0).toNat; s5  := (getDword r1 1).toNat
  s6  := (getDword r1 2).toNat; s7  := (getDword r1 3).toNat
  s8  := (getDword r2 0).toNat; s9  := (getDword r2 1).toNat
  s10 := (getDword r2 2).toNat; s11 := (getDword r2 3).toNat
  s12 := (getDword r3 0).toNat; s13 := (getDword r3 1).toNat
  s14 := (getDword r3 2).toNat; s15 := (getDword r3 3).toNat

/-- 4-row SIMD quarter-round (matches the 12 vector ALU instructions per half-round). -/
def simdQuarterRoundRows (r0 r1 r2 r3 : Ymm) : Ymm × Ymm × Ymm × Ymm :=
  let r0 := xmmAdd32 r0 r1
  let r3 := xmmRotl32 (xmmXor128 r3 r0) 16
  let r2 := xmmAdd32 r2 r3
  let r1 := xmmRotl32 (xmmXor128 r1 r2) 12
  let r0 := xmmAdd32 r0 r1
  let r3 := xmmRotl32 (xmmXor128 r3 r0) 8
  let r2 := xmmAdd32 r2 r3
  let r1 := xmmRotl32 (xmmXor128 r1 r2) 7
  (r0, r1, r2, r3)

/-- Row-1-fixed SIMD double-round (column QR, row-1-fixed diagonal permute, diagonal QR,
row-1-fixed inverse permute). -/
def simdDoubleRoundRows (r0 r1 r2 r3 : Ymm) : Ymm × Ymm × Ymm × Ymm :=
  let (c0, c1, c2, c3) := simdQuarterRoundRows r0 r1 r2 r3
  let (d0, d1, d2, d3) := simdQuarterRoundRows
    (xmmShufD c0 0x93) c1 (xmmShufD c2 0x39) (xmmShufD c3 0x4e)
  (xmmShufD d0 0x39, d1, xmmShufD d2 0x93, xmmShufD d3 0x4e)

def simdRoundsRows : Nat → Ymm × Ymm × Ymm × Ymm → Ymm × Ymm × Ymm × Ymm
  | 0, rows => rows
  | n + 1, (r0, r1, r2, r3) => simdRoundsRows n (simdDoubleRoundRows r0 r1 r2 r3)

private theorem qrLane_eq (a b c d : BitVec 32) :
    let a1 := a + b
    let d1 := BitVec.rotateLeft (d ^^^ a1) 16
    let c1 := c + d1
    let b1 := BitVec.rotateLeft (b ^^^ c1) 12
    let a2 := a1 + b1
    let d2 := BitVec.rotateLeft (d1 ^^^ a2) 8
    let c2 := c1 + d2
    let b2 := BitVec.rotateLeft (b1 ^^^ c2) 7
    (a2.toNat, b2.toNat, c2.toNat, d2.toNat) =
      NobleRfc8439Sem.chachaQuarterRound a.toNat b.toNat c.toNat d.toNat := by
  simp only [NobleRfc8439Sem.chachaQuarterRound, add32_bv_toNat, xor32_bv_toNat,
    rotl32_bv_toNat _ 16 (by omega) (by omega),
    rotl32_bv_toNat _ 12 (by omega) (by omega),
    rotl32_bv_toNat _ 8  (by omega) (by omega),
    rotl32_bv_toNat _ 7  (by omega) (by omega)]

private theorem xmmRotl32_16 (v : Ymm) :
    xmmRotl32 v 16 = xmmOfDwords (BitVec.rotateLeft (getDword v 0) 16)
      (BitVec.rotateLeft (getDword v 1) 16) (BitVec.rotateLeft (getDword v 2) 16)
      (BitVec.rotateLeft (getDword v 3) 16) := rfl

private theorem xmmRotl32_12 (v : Ymm) :
    xmmRotl32 v 12 = xmmOfDwords (BitVec.rotateLeft (getDword v 0) 12)
      (BitVec.rotateLeft (getDword v 1) 12) (BitVec.rotateLeft (getDword v 2) 12)
      (BitVec.rotateLeft (getDword v 3) 12) := rfl

private theorem xmmRotl32_8 (v : Ymm) :
    xmmRotl32 v 8 = xmmOfDwords (BitVec.rotateLeft (getDword v 0) 8)
      (BitVec.rotateLeft (getDword v 1) 8) (BitVec.rotateLeft (getDword v 2) 8)
      (BitVec.rotateLeft (getDword v 3) 8) := rfl

private theorem xmmRotl32_7 (v : Ymm) :
    xmmRotl32 v 7 = xmmOfDwords (BitVec.rotateLeft (getDword v 0) 7)
      (BitVec.rotateLeft (getDword v 1) 7) (BitVec.rotateLeft (getDword v 2) 7)
      (BitVec.rotateLeft (getDword v 3) 7) := rfl

private theorem xmmShufD_93 (v : Ymm) :
    xmmShufD v 0x93 = xmmOfDwords (getDword v 3) (getDword v 0) (getDword v 1) (getDword v 2) := rfl

private theorem xmmShufD_39 (v : Ymm) :
    xmmShufD v 0x39 = xmmOfDwords (getDword v 1) (getDword v 2) (getDword v 3) (getDword v 0) := rfl

private theorem xmmShufD_4e (v : Ymm) :
    xmmShufD v 0x4e = xmmOfDwords (getDword v 2) (getDword v 3) (getDword v 0) (getDword v 1) := rfl

/-- Pure-32-bit quarter-round on `(a, b, c, d : BitVec 32)`. -/
private def qr32 (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b; let d := BitVec.rotateLeft (d ^^^ a) 16
  let c := c + d; let b := BitVec.rotateLeft (b ^^^ c) 12
  let a := a + b; let d := BitVec.rotateLeft (d ^^^ a) 8
  let c := c + d; let b := BitVec.rotateLeft (b ^^^ c) 7
  (a, b, c, d)

private theorem qr32_toNat (a b c d : BitVec 32) :
    let q := qr32 a b c d
    (q.1.toNat, q.2.1.toNat, q.2.2.1.toNat, q.2.2.2.toNat) =
      NobleRfc8439Sem.chachaQuarterRound a.toNat b.toNat c.toNat d.toNat :=
  qrLane_eq a b c d

private theorem simdQuarterRoundRows_eq (r0 r1 r2 r3 : Ymm) :
    let q0 := qr32 (getDword r0 0) (getDword r1 0) (getDword r2 0) (getDword r3 0)
    let q1 := qr32 (getDword r0 1) (getDword r1 1) (getDword r2 1) (getDword r3 1)
    let q2 := qr32 (getDword r0 2) (getDword r1 2) (getDword r2 2) (getDword r3 2)
    let q3 := qr32 (getDword r0 3) (getDword r1 3) (getDword r2 3) (getDword r3 3)
    simdQuarterRoundRows r0 r1 r2 r3 =
      (xmmOfDwords q0.1 q1.1 q2.1 q3.1,
       xmmOfDwords q0.2.1 q1.2.1 q2.2.1 q3.2.1,
       xmmOfDwords q0.2.2.1 q1.2.2.1 q2.2.2.1 q3.2.2.1,
       xmmOfDwords q0.2.2.2 q1.2.2.2 q2.2.2.2 q3.2.2.2) := by
  simp only [simdQuarterRoundRows, qr32, xmmAdd32, xmmXor128, xmmRotl32_16, xmmRotl32_12,
    xmmRotl32_8, xmmRotl32_7, getDword_xmmOfDwords_0, getDword_xmmOfDwords_1,
    getDword_xmmOfDwords_2, getDword_xmmOfDwords_3]

/-- **Algebraic Equivalence (`stateOfRows_simdDoubleRoundRows`)**:
Our row-1-fixed 4-row SIMD double-round is universally bit-for-bit identical to
`NobleRfc8439Sem.chachaDoubleRound` for ALL 16 arbitrary 32-bit state words. -/
theorem stateOfRows_simdDoubleRoundRows (r0 r1 r2 r3 : Ymm) :
    let res := simdDoubleRoundRows r0 r1 r2 r3
    stateOfRows res.1 res.2.1 res.2.2.1 res.2.2.2 =
      chachaDoubleRound (stateOfRows r0 r1 r2 r3) := by
  dsimp only [simdDoubleRoundRows]
  rw [simdQuarterRoundRows_eq r0 r1 r2 r3]
  let c0 := qr32 (getDword r0 0) (getDword r1 0) (getDword r2 0) (getDword r3 0)
  let c1 := qr32 (getDword r0 1) (getDword r1 1) (getDword r2 1) (getDword r3 1)
  let c2 := qr32 (getDword r0 2) (getDword r1 2) (getDword r2 2) (getDword r3 2)
  let c3 := qr32 (getDword r0 3) (getDword r1 3) (getDword r2 3) (getDword r3 3)
  change stateOfRows
    (xmmShufD (simdQuarterRoundRows (xmmShufD (xmmOfDwords c0.1 c1.1 c2.1 c3.1) 0x93)
      (xmmOfDwords c0.2.1 c1.2.1 c2.2.1 c3.2.1)
      (xmmShufD (xmmOfDwords c0.2.2.1 c1.2.2.1 c2.2.2.1 c3.2.2.1) 0x39)
      (xmmShufD (xmmOfDwords c0.2.2.2 c1.2.2.2 c2.2.2.2 c3.2.2.2) 0x4e)).1 0x39)
    (simdQuarterRoundRows (xmmShufD (xmmOfDwords c0.1 c1.1 c2.1 c3.1) 0x93)
      (xmmOfDwords c0.2.1 c1.2.1 c2.2.1 c3.2.1)
      (xmmShufD (xmmOfDwords c0.2.2.1 c1.2.2.1 c2.2.2.1 c3.2.2.1) 0x39)
      (xmmShufD (xmmOfDwords c0.2.2.2 c1.2.2.2 c2.2.2.2 c3.2.2.2) 0x4e)).2.1
    (xmmShufD (simdQuarterRoundRows (xmmShufD (xmmOfDwords c0.1 c1.1 c2.1 c3.1) 0x93)
      (xmmOfDwords c0.2.1 c1.2.1 c2.2.1 c3.2.1)
      (xmmShufD (xmmOfDwords c0.2.2.1 c1.2.2.1 c2.2.2.1 c3.2.2.1) 0x39)
      (xmmShufD (xmmOfDwords c0.2.2.2 c1.2.2.2 c2.2.2.2 c3.2.2.2) 0x4e)).2.2.1 0x93)
    (xmmShufD (simdQuarterRoundRows (xmmShufD (xmmOfDwords c0.1 c1.1 c2.1 c3.1) 0x93)
      (xmmOfDwords c0.2.1 c1.2.1 c2.2.1 c3.2.1)
      (xmmShufD (xmmOfDwords c0.2.2.1 c1.2.2.1 c2.2.2.1 c3.2.2.1) 0x39)
      (xmmShufD (xmmOfDwords c0.2.2.2 c1.2.2.2 c2.2.2.2 c3.2.2.2) 0x4e)).2.2.2 0x4e) = _
  simp only [xmmShufD_93, xmmShufD_39, xmmShufD_4e, getDword_xmmOfDwords_0,
    getDword_xmmOfDwords_1, getDword_xmmOfDwords_2, getDword_xmmOfDwords_3]
  rw [simdQuarterRoundRows_eq]
  simp only [xmmShufD_93, xmmShufD_39, xmmShufD_4e, getDword_xmmOfDwords_0,
    getDword_xmmOfDwords_1, getDword_xmmOfDwords_2, getDword_xmmOfDwords_3]
  have hc0 := qr32_toNat (getDword r0 0) (getDword r1 0) (getDword r2 0) (getDword r3 0)
  have hc1 := qr32_toNat (getDword r0 1) (getDword r1 1) (getDword r2 1) (getDword r3 1)
  have hc2 := qr32_toNat (getDword r0 2) (getDword r1 2) (getDword r2 2) (getDword r3 2)
  have hc3 := qr32_toNat (getDword r0 3) (getDword r1 3) (getDword r2 3) (getDword r3 3)
  dsimp only [chachaDoubleRound, stateOfRows]
  rw [← hc0, ← hc1, ← hc2, ← hc3]
  have hd0 := qr32_toNat c0.1 c1.2.1 c2.2.2.1 c3.2.2.2
  have hd1 := qr32_toNat c1.1 c2.2.1 c3.2.2.1 c0.2.2.2
  have hd2 := qr32_toNat c2.1 c3.2.1 c0.2.2.1 c1.2.2.2
  have hd3 := qr32_toNat c3.1 c0.2.1 c1.2.2.1 c2.2.2.2
  rw [← hd0, ← hd1, ← hd2, ← hd3]
  simp only [getDword_xmmOfDwords_0, getDword_xmmOfDwords_1,
    getDword_xmmOfDwords_2, getDword_xmmOfDwords_3]

theorem stateOfRows_simdRoundsRows (n : Nat) (r0 r1 r2 r3 : Ymm) :
    let res := simdRoundsRows n (r0, r1, r2, r3)
    stateOfRows res.1 res.2.1 res.2.2.1 res.2.2.2 =
      chacha20Rounds n (stateOfRows r0 r1 r2 r3) := by
  induction n generalizing r0 r1 r2 r3 with
  | zero => rfl
  | succ k ih =>
    simp only [simdRoundsRows, chacha20Rounds]
    rw [ih]
    have h1 := stateOfRows_simdDoubleRoundRows r0 r1 r2 r3
    dsimp only at h1
    rw [h1]

theorem stateOfRows_addRows (a0 a1 a2 a3 b0 b1 b2 b3 : Ymm) :
    stateOfRows (xmmAdd32 a0 b0) (xmmAdd32 a1 b1) (xmmAdd32 a2 b2) (xmmAdd32 a3 b3) =
      chachaAddState (stateOfRows a0 a1 a2 a3) (stateOfRows b0 b1 b2 b3) := by
  simp only [stateOfRows, xmmAdd32, chachaAddState, getDword_xmmOfDwords_0,
    getDword_xmmOfDwords_1, getDword_xmmOfDwords_2, getDword_xmmOfDwords_3, add32_bv_toNat]

/-! ### Step Composition Helpers & 10-Double-Round Machine-Code Execution Proof -/

private theorem execN_step {rr wr : List MemRange} {code : List UInt8}
    {n : Nat} {st st1 st2 : SimdState}
    (h1 : stepSimd rr wr code st = some (.inl st1))
    (h2 : execSimdN rr wr code n st1 = some st2) :
    execSimdN rr wr code (n + 1) st = some st2 := by
  simp only [execSimdN, h1]; exact h2

private theorem exec_step {rr wr : List MemRange} {code : List UInt8}
    {fuel : Nat} {st st1 stFin : SimdState}
    (h1 : stepSimd rr wr code st = some (.inl st1))
    (h2 : execSimd rr wr code fuel st1 = some stFin) :
    execSimd rr wr code (fuel + 1) st = some stFin := by
  simp only [execSimd, h1]; exact h2

private theorem exec_ret {rr wr : List MemRange} {code : List UInt8}
    {fuel : Nat} {st stFin : SimdState}
    (h1 : stepSimd rr wr code st = some (.inr stFin)) :
    execSimd rr wr code (fuel + 1) st = some stFin := by
  simp only [execSimd, h1]

/-- Column half-round + row-1-fixed diagonal permute (15 instructions: `0x06a..0x0b5`). -/
private theorem columnHalfRound_exec (rr wr : List MemRange) (regs : RegFile) (ymms : YmmFile)
    (flags : X86Flags) (mem : Mem) :
    let (c0, c1, c2, c3) := simdQuarterRoundRows (ymms .ymm0) (ymms .ymm1) (ymms .ymm2) (ymms .ymm3)
    ∃ ymms',
      execSimdN rr wr chacha20SimdBytes 15
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x06a } =
      some { regs := regs, ymms := ymms', flags := flags, mem := mem, pc := 0x0b5 } ∧
      ymms' .ymm0 = xmmShufD c0 0x93 ∧
      ymms' .ymm1 = c1 ∧
      ymms' .ymm2 = xmmShufD c2 0x39 ∧
      ymms' .ymm3 = xmmShufD c3 0x4e ∧
      (∀ r : YmmReg, r ≠ .ymm0 → r ≠ .ymm1 → r ≠ .ymm2 → r ≠ .ymm3 → ymms' r = ymms r) := by
  let a1 := xmmAdd32 (ymms .ymm0) (ymms .ymm1)
  let d1 := xmmRotl32 (xmmXor128 (ymms .ymm3) a1) 16
  let c1v := xmmAdd32 (ymms .ymm2) d1
  let b1 := xmmRotl32 (xmmXor128 (ymms .ymm1) c1v) 12
  let a2 := xmmAdd32 a1 b1
  let d2x := xmmXor128 d1 a2
  let a2s := xmmShufD a2 0x93
  let d2 := xmmRotl32 d2x 8
  let c2v := xmmAdd32 c1v d2
  let d2s := xmmShufD d2 0x4e
  let b2x := xmmXor128 b1 c2v
  let c2s := xmmShufD c2v 0x39
  let b2 := xmmRotl32 b2x 7
  let y1  := updateYmm ymms .ymm0 a1
  let y2  := updateYmm y1   .ymm3 (xmmXor128 (ymms .ymm3) a1)
  let y3  := updateYmm y2   .ymm3 d1
  let y4  := updateYmm y3   .ymm2 c1v
  let y5  := updateYmm y4   .ymm1 (xmmXor128 (ymms .ymm1) c1v)
  let y6  := updateYmm y5   .ymm1 b1
  let y7  := updateYmm y6   .ymm0 a2
  let y8  := updateYmm y7   .ymm3 d2x
  let y9  := updateYmm y8   .ymm0 a2s
  let y10 := updateYmm y9   .ymm3 d2
  let y11 := updateYmm y10  .ymm2 c2v
  let y12 := updateYmm y11  .ymm3 d2s
  let y13 := updateYmm y12  .ymm1 b2x
  let y14 := updateYmm y13  .ymm2 c2s
  let y15 := updateYmm y14  .ymm1 b2
  refine ⟨y15, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · apply execN_step (by simp only [stepSimd, dec_0x06a]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x06e]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x072]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x079]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x07d]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x081]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x088]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x08c]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x090]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x095]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x09c]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0a0]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0a5]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0a9]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0ae]; rfl)
    rfl
  · intro r h0 h1 h2 h3
    cases r <;> first | exact False.elim (h0 rfl) | exact False.elim (h1 rfl) |
      exact False.elim (h2 rfl) | exact False.elim (h3 rfl) | rfl

/-- Diagonal half-round + row-1-fixed inverse permute (15 instructions: `0x0b5..0x100`). -/
private theorem diagonalHalfRound_exec (rr wr : List MemRange) (regs : RegFile) (ymms : YmmFile)
    (flags : X86Flags) (mem : Mem) :
    let (d0, d1, d2, d3) := simdQuarterRoundRows (ymms .ymm0) (ymms .ymm1) (ymms .ymm2) (ymms .ymm3)
    ∃ ymms',
      execSimdN rr wr chacha20SimdBytes 15
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x0b5 } =
      some { regs := regs, ymms := ymms', flags := flags, mem := mem, pc := 0x100 } ∧
      ymms' .ymm0 = xmmShufD d0 0x39 ∧
      ymms' .ymm1 = d1 ∧
      ymms' .ymm2 = xmmShufD d2 0x93 ∧
      ymms' .ymm3 = xmmShufD d3 0x4e ∧
      (∀ r : YmmReg, r ≠ .ymm0 → r ≠ .ymm1 → r ≠ .ymm2 → r ≠ .ymm3 → ymms' r = ymms r) := by
  let a1 := xmmAdd32 (ymms .ymm0) (ymms .ymm1)
  let d1 := xmmRotl32 (xmmXor128 (ymms .ymm3) a1) 16
  let c1v := xmmAdd32 (ymms .ymm2) d1
  let b1 := xmmRotl32 (xmmXor128 (ymms .ymm1) c1v) 12
  let a2 := xmmAdd32 a1 b1
  let d2x := xmmXor128 d1 a2
  let a2s := xmmShufD a2 0x39
  let d2 := xmmRotl32 d2x 8
  let c2v := xmmAdd32 c1v d2
  let d2s := xmmShufD d2 0x4e
  let b2x := xmmXor128 b1 c2v
  let c2s := xmmShufD c2v 0x93
  let b2 := xmmRotl32 b2x 7
  let y1  := updateYmm ymms .ymm0 a1
  let y2  := updateYmm y1   .ymm3 (xmmXor128 (ymms .ymm3) a1)
  let y3  := updateYmm y2   .ymm3 d1
  let y4  := updateYmm y3   .ymm2 c1v
  let y5  := updateYmm y4   .ymm1 (xmmXor128 (ymms .ymm1) c1v)
  let y6  := updateYmm y5   .ymm1 b1
  let y7  := updateYmm y6   .ymm0 a2
  let y8  := updateYmm y7   .ymm3 d2x
  let y9  := updateYmm y8   .ymm0 a2s
  let y10 := updateYmm y9   .ymm3 d2
  let y11 := updateYmm y10  .ymm2 c2v
  let y12 := updateYmm y11  .ymm3 d2s
  let y13 := updateYmm y12  .ymm1 b2x
  let y14 := updateYmm y13  .ymm2 c2s
  let y15 := updateYmm y14  .ymm1 b2
  refine ⟨y15, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · apply execN_step (by simp only [stepSimd, dec_0x0b5]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0b9]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0bd]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0c4]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0c8]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0cc]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0d3]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0d7]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0db]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0e0]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0e7]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0eb]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0f0]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0f4]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x0f9]; rfl)
    rfl
  · intro r h0 h1 h2 h3
    cases r <;> first | exact False.elim (h0 rfl) | exact False.elim (h1 rfl) |
      exact False.elim (h2 rfl) | exact False.elim (h3 rfl) | rfl

/-- One complete iteration of `.L_round_loop` (32 instructions: `0x06a..0x103`). -/
private theorem roundLoop_one_iter (rr wr : List MemRange) (regs : RegFile) (ymms : YmmFile)
    (flags : X86Flags) (mem : Mem) (k : Nat) (hk : k < 10)
    (hrax : regs .rax = BitVec.ofNat 64 (k + 1)) :
    let res := simdDoubleRoundRows (ymms .ymm0) (ymms .ymm1) (ymms .ymm2) (ymms .ymm3)
    ∃ ymms' flags',
      execSimdN rr wr chacha20SimdBytes 32
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x06a } =
      some { regs := updateReg regs .rax (BitVec.ofNat 64 k)
             ymms := ymms'
             flags := flags'
             mem := mem
             pc := if k = 0 then 0x109 else 0x06a } ∧
      ymms' .ymm0 = res.1 ∧
      ymms' .ymm1 = res.2.1 ∧
      ymms' .ymm2 = res.2.2.1 ∧
      ymms' .ymm3 = res.2.2.2 ∧
      (∀ r : YmmReg, r ≠ .ymm0 → r ≠ .ymm1 → r ≠ .ymm2 → r ≠ .ymm3 → ymms' r = ymms r) := by
  rcases columnHalfRound_exec rr wr regs ymms flags mem with
    ⟨ymms1, hcol, hc0, hc1, hc2, hc3, hcp⟩
  rcases diagonalHalfRound_exec rr wr regs ymms1 flags mem with
    ⟨ymms2, hdiag, hd0, hd1, hd2, hd3, hdp⟩
  have h30 : execSimdN rr wr chacha20SimdBytes 30
      { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x06a } =
      some { regs := regs, ymms := ymms2, flags := flags, mem := mem, pc := 0x100 } :=
    execSimdN_append rr wr chacha20SimdBytes 15 15 _ _ _ hcol hdiag
  have hext : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k + 1)) = BitVec.ofNat 32 (k + 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ofNat, show i < 64 by omega]
  have hsub_val :
      BitVec.zeroExtend 64
        (BitVec.extractLsb' 0 32 (regs .rax) - BitVec.signExtend 32 0x01#8) =
      BitVec.ofNat 64 k := by
    rw [hrax]
    have hse : BitVec.signExtend 32 0x01#8 = 1#32 := rfl
    rw [hse, hext]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hzf :
      (BitVec.extractLsb' 0 32 (regs .rax) == BitVec.signExtend 32 0x01#8) = decide (k = 0) := by
    rw [hrax]
    have hse : BitVec.signExtend 32 0x01#8 = 1#32 := rfl
    rw [hse, hext]
    cases hk0 : decide (k = 0)
    · have hne : k ≠ 0 := of_decide_eq_false hk0
      simp only [beq_eq_false_iff_ne]
      intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at htn
      omega
    · have hzero : k = 0 := of_decide_eq_true hk0
      subst hzero
      rfl
  have hbt : branchTarget32 0x109 0xffffff61#32 = 0x06a := rfl
  refine ⟨ymms2, flagsOfSub32 (BitVec.extractLsb' 0 32 (regs .rax)) (BitVec.signExtend 32 0x01#8),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htail : execSimdN rr wr chacha20SimdBytes 2
        { regs := regs, ymms := ymms2, flags := flags, mem := mem, pc := 0x100 } =
        some { regs := updateReg regs .rax (BitVec.ofNat 64 k)
               ymms := ymms2
               flags := flagsOfSub32 (BitVec.extractLsb' 0 32 (regs .rax)) (BitVec.signExtend 32 0x01#8)
               mem := mem
               pc := if k = 0 then 0x109 else 0x06a } := by
      have hs1 : stepSimd rr wr chacha20SimdBytes
          { regs := regs, ymms := ymms2, flags := flags, mem := mem, pc := 0x100 } =
          some (.inl { regs := updateReg regs .rax (BitVec.ofNat 64 k)
                       ymms := ymms2
                       flags := flagsOfSub32 (BitVec.extractLsb' 0 32 (regs .rax)) (BitVec.signExtend 32 0x01#8)
                       mem := mem
                       pc := 0x103 }) := by
        unfold stepSimd; rw [dec_0x100]; dsimp only; rw [hsub_val]
      have hs2 : stepSimd rr wr chacha20SimdBytes
          { regs := updateReg regs .rax (BitVec.ofNat 64 k)
            ymms := ymms2
            flags := flagsOfSub32 (BitVec.extractLsb' 0 32 (regs .rax)) (BitVec.signExtend 32 0x01#8)
            mem := mem
            pc := 0x103 } =
          some (.inl { regs := updateReg regs .rax (BitVec.ofNat 64 k)
                       ymms := ymms2
                       flags := flagsOfSub32 (BitVec.extractLsb' 0 32 (regs .rax)) (BitVec.signExtend 32 0x01#8)
                       mem := mem
                       pc := if k = 0 then 0x109 else 0x06a }) := by
        unfold stepSimd; rw [dec_0x103]; dsimp only [evalCond, flagsOfSub32]
        congr 3
        simp only [hzf, hbt]; by_cases hk0 : k = 0 <;> simp [hk0]
      exact execN_step hs1 (execN_step hs2 rfl)
    exact execSimdN_append rr wr chacha20SimdBytes 30 2 _ _ _ h30 htail
  · dsimp only [simdDoubleRoundRows, simdQuarterRoundRows]; rw [hd0, hc0, hc1, hc2, hc3]
  · dsimp only [simdDoubleRoundRows, simdQuarterRoundRows]; rw [hd1, hc0, hc1, hc2, hc3]
  · dsimp only [simdDoubleRoundRows, simdQuarterRoundRows]; rw [hd2, hc0, hc1, hc2, hc3]
  · dsimp only [simdDoubleRoundRows, simdQuarterRoundRows]; rw [hd3, hc0, hc1, hc2, hc3]
  · intro r h0 h1 h2 h3
    rw [hdp r h0 h1 h2 h3, hcp r h0 h1 h2 h3]

/-- `n`-iteration induction on `.L_round_loop` (`1 ≤ n ≤ 10`): executes `32 * n` steps from
`pc = 0x06a` with `rax = n` and exits at `pc = 0x109` with `simdRoundsRows n`. -/
private theorem roundLoop_n_iters (rr wr : List MemRange) (n : Nat) (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    (regs : RegFile) (ymms : YmmFile) (flags : X86Flags) (mem : Mem)
    (hrax : regs .rax = BitVec.ofNat 64 n) :
    let res := simdRoundsRows n (ymms .ymm0, ymms .ymm1, ymms .ymm2, ymms .ymm3)
    ∃ ymms' flags',
      execSimdN rr wr chacha20SimdBytes (32 * n)
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x06a } =
      some { regs := updateReg regs .rax 0#64
             ymms := ymms'
             flags := flags'
             mem := mem
             pc := 0x109 } ∧
      ymms' .ymm0 = res.1 ∧
      ymms' .ymm1 = res.2.1 ∧
      ymms' .ymm2 = res.2.2.1 ∧
      ymms' .ymm3 = res.2.2.2 ∧
      (∀ r : YmmReg, r ≠ .ymm0 → r ≠ .ymm1 → r ≠ .ymm2 → r ≠ .ymm3 → ymms' r = ymms r) := by
  induction n generalizing regs ymms flags with
  | zero => omega
  | succ k ih =>
    rcases roundLoop_one_iter rr wr regs ymms flags mem k (by omega) hrax with
      ⟨ymms1, flags1, hstep1, h10, h11, h12, h13, h1p⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, Nat.mul_one, simdRoundsRows] at hstep1 ⊢
      exact ⟨ymms1, flags1, hstep1, h10, h11, h12, h13, h1p⟩
    · simp only [hk0, ↓reduceIte] at hstep1
      have hupd : updateReg (updateReg regs .rax (BitVec.ofNat 64 k)) .rax 0#64 =
          updateReg regs .rax 0#64 := by
        funext r; cases r <;> rfl
      rcases ih (by omega) (by omega) (updateReg regs .rax (BitVec.ofNat 64 k)) ymms1 flags1
          (by simp) with ⟨ymms2, flags2, hrest, h20, h21, h22, h23, h2p⟩
      rw [hupd] at hrest
      have hcomb : execSimdN rr wr chacha20SimdBytes (32 + 32 * k)
          { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x06a } =
          some { regs := updateReg regs .rax 0#64
                 ymms := ymms2
                 flags := flags2
                 mem := mem
                 pc := 0x109 } :=
        execSimdN_append rr wr chacha20SimdBytes 32 (32 * k) _ _ _ hstep1 hrest
      have hmul : 32 * (k + 1) = 32 + 32 * k := by omega
      rw [hmul]
      refine ⟨ymms2, flags2, hcomb, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [simdRoundsRows] at h20 ⊢; rw [h20, h10, h11, h12, h13]
      · simp only [simdRoundsRows] at h21 ⊢; rw [h21, h10, h11, h12, h13]
      · simp only [simdRoundsRows] at h22 ⊢; rw [h22, h10, h11, h12, h13]
      · simp only [simdRoundsRows] at h23 ⊢; rw [h23, h10, h11, h12, h13]
      · intro r h0 h1 h2 h3
        rw [h2p r h0 h1 h2 h3, h1p r h0 h1 h2 h3]

/-- Full ChaCha20 20-round block computation (`0x055..0x119`, 329 instructions): copies
`xmm4..xmm7 -> xmm0..xmm3`, runs 10 double-rounds, adds initial state `xmm4..xmm7` ->
`xmm0..xmm3`, landing at `pc = 0x119` with `stateOfRows xmm0..xmm3 = chachaAddState (chacha20Rounds 10 init) init`. -/
private theorem blockCore_exec (rr wr : List MemRange) (regs : RegFile) (ymms : YmmFile)
    (flags : X86Flags) (mem : Mem) :
    let init := stateOfRows (ymms .ymm4) (ymms .ymm5) (ymms .ymm6) (ymms .ymm7)
    let outSt := chachaAddState (chacha20Rounds 10 init) init
    ∃ ymms' flags',
      execSimdN rr wr chacha20SimdBytes 329
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x055 } =
      some { regs := updateReg regs .rax 0#64
             ymms := ymms'
             flags := flags'
             mem := mem
             pc := 0x119 } ∧
      stateOfRows (ymms' .ymm0) (ymms' .ymm1) (ymms' .ymm2) (ymms' .ymm3) = outSt ∧
      ymms' .ymm4 = ymms .ymm4 ∧
      ymms' .ymm5 = ymms .ymm5 ∧
      ymms' .ymm6 = ymms .ymm6 ∧
      ymms' .ymm7 = ymms .ymm7 := by
  let ymms0 := updateYmm (updateYmm (updateYmm (updateYmm ymms
    .ymm0 (xmmLow128 (ymms .ymm4)))
    .ymm1 (xmmLow128 (ymms .ymm5)))
    .ymm2 (xmmLow128 (ymms .ymm6)))
    .ymm3 (xmmLow128 (ymms .ymm7))
  have hcopy : execSimdN rr wr chacha20SimdBytes 5
      { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x055 } =
      some { regs := updateReg regs .rax 10#64
             ymms := ymms0
             flags := flags
             mem := mem
             pc := 0x06a } := by
    apply execN_step (by simp only [stepSimd, dec_0x055]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x059]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x05d]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x061]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x065]; rfl)
    rfl
  rcases roundLoop_n_iters rr wr 10 (by omega) (by omega)
      (updateReg regs .rax 10#64) ymms0 flags mem (by simp) with
    ⟨ymms1, flags1, hloop, h10, h11, h12, h13, h1p⟩
  have hupd : updateReg (updateReg regs .rax 10#64) .rax 0#64 = updateReg regs .rax 0#64 := by
    funext r; cases r <;> rfl
  rw [hupd] at hloop
  have hadd : execSimdN rr wr chacha20SimdBytes 4
      { regs := updateReg regs .rax 0#64, ymms := ymms1, flags := flags1, mem := mem, pc := 0x109 } =
      some { regs := updateReg regs .rax 0#64
             ymms := updateYmm (updateYmm (updateYmm (updateYmm ymms1
               .ymm0 (xmmAdd32 (ymms1 .ymm0) (ymms1 .ymm4)))
               .ymm1 (xmmAdd32 (ymms1 .ymm1) (ymms1 .ymm5)))
               .ymm2 (xmmAdd32 (ymms1 .ymm2) (ymms1 .ymm6)))
               .ymm3 (xmmAdd32 (ymms1 .ymm3) (ymms1 .ymm7))
             flags := flags1
             mem := mem
             pc := 0x119 } := by
    apply execN_step (by simp only [stepSimd, dec_0x109]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x10d]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x111]; rfl)
    apply execN_step (by simp only [stepSimd, dec_0x115]; rfl)
    rfl
  have h325 := execSimdN_append rr wr chacha20SimdBytes 5 320 _ _ _ hcopy hloop
  have h329 := execSimdN_append rr wr chacha20SimdBytes 325 4 _ _ _ h325 hadd
  have hy4 : ymms1 .ymm4 = ymms .ymm4 := by
    rw [h1p .ymm4 (by decide) (by decide) (by decide) (by decide)]; rfl
  have hy5 : ymms1 .ymm5 = ymms .ymm5 := by
    rw [h1p .ymm5 (by decide) (by decide) (by decide) (by decide)]; rfl
  have hy6 : ymms1 .ymm6 = ymms .ymm6 := by
    rw [h1p .ymm6 (by decide) (by decide) (by decide) (by decide)]; rfl
  have hy7 : ymms1 .ymm7 = ymms .ymm7 := by
    rw [h1p .ymm7 (by decide) (by decide) (by decide) (by decide)]; rfl
  refine ⟨_, flags1, h329, ?_, ?_, ?_, ?_, ?_⟩
  · have hlow : stateOfRows (xmmLow128 (ymms .ymm4)) (xmmLow128 (ymms .ymm5))
        (xmmLow128 (ymms .ymm6)) (xmmLow128 (ymms .ymm7)) =
        stateOfRows (ymms .ymm4) (ymms .ymm5) (ymms .ymm6) (ymms .ymm7) := by
      simp only [stateOfRows, xmmLow128, getDword_xmmOfDwords_0, getDword_xmmOfDwords_1,
        getDword_xmmOfDwords_2, getDword_xmmOfDwords_3]
    have hrounds := stateOfRows_simdRoundsRows 10
      (xmmLow128 (ymms .ymm4)) (xmmLow128 (ymms .ymm5))
      (xmmLow128 (ymms .ymm6)) (xmmLow128 (ymms .ymm7))
    dsimp only at hrounds
    rw [hlow] at hrounds
    have h0_eq : ymms0 .ymm0 = xmmLow128 (ymms .ymm4) := rfl
    have h1_eq : ymms0 .ymm1 = xmmLow128 (ymms .ymm5) := rfl
    have h2_eq : ymms0 .ymm2 = xmmLow128 (ymms .ymm6) := rfl
    have h3_eq : ymms0 .ymm3 = xmmLow128 (ymms .ymm7) := rfl
    rw [h0_eq, h1_eq, h2_eq, h3_eq] at h10 h11 h12 h13
    have hst1 : stateOfRows (ymms1 .ymm0) (ymms1 .ymm1) (ymms1 .ymm2) (ymms1 .ymm3) =
        chacha20Rounds 10 (stateOfRows (ymms .ymm4) (ymms .ymm5) (ymms .ymm6) (ymms .ymm7)) := by
      rw [h10, h11, h12, h13]; exact hrounds
    change stateOfRows (xmmAdd32 (ymms1 .ymm0) (ymms1 .ymm4))
      (xmmAdd32 (ymms1 .ymm1) (ymms1 .ymm5))
      (xmmAdd32 (ymms1 .ymm2) (ymms1 .ymm6))
      (xmmAdd32 (ymms1 .ymm3) (ymms1 .ymm7)) = _
    rw [stateOfRows_addRows, hst1, hy4, hy5, hy6, hy7]
  · exact hy4
  · exact hy5
  · exact hy6
  · exact hy7

/-! ### Bit-Level Memory Reading, Setup (`0x00a..0x055`), Serialization & XOR Lemmas -/

private theorem extractLsb'_0_32_or_shl32 (lo hi : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt
  simp [hiLt, show i < 64 by omega, show ¬(32 ≤ i) by omega]

private theorem extractLsb'_32_32_or_shl32 (lo hi : BitVec 32) :
    BitVec.extractLsb' 32 32 (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt
  have hge : lo.getLsbD (32 + i) = false := BitVec.getLsbD_of_ge lo (32 + i) (by omega)
  simp [hiLt, hge, show 32 + i < 64 by omega, show 32 ≤ 32 + i by omega,
        show 32 + i - 32 = i by omega]

private theorem extractLsb'_0_32_readU64 (m : Mem) (a : BitVec 64) :
    BitVec.extractLsb' 0 32 (readU64 m a) = readU32 m a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h40 : i < 40 := by omega
  have h48 : i < 48 := by omega
  have h56 : i < 56 := by omega
  have h64 : i < 64 := by omega
  simp only [readU64, readU32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, Nat.zero_add,
    hi, h40, h48, h56, h64, decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_false]
  by_cases h8 : i < 8
  · simp [hi, h64, h40, h48, h56, h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [hi, h64, h40, h48, h56, h8, h16, show i < 24 by omega,
            show i - 8 < 32 by omega, show i - 8 < 64 by omega]
    · by_cases h24 : i < 24
      · simp [hi, h64, h40, h48, h56, h8, h16, h24,
              show i - 8 < 32 by omega, show i - 8 < 64 by omega,
              show i - 16 < 32 by omega, show i - 16 < 64 by omega]
      · simp [hi, h64, h40, h48, h56, h8, h16, h24,
              show i - 8 < 32 by omega, show i - 8 < 64 by omega,
              show i - 16 < 32 by omega, show i - 16 < 64 by omega,
              show i - 24 < 32 by omega, show i - 24 < 64 by omega]

private theorem extractLsb'_32_32_readU64 (m : Mem) (a : BitVec 64) :
    BitVec.extractLsb' 32 32 (readU64 m a) = readU32 m (a + 4#64) := by
  have ha5 : a + 4#64 + 1#64 = a + 5#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have ha6 : a + 4#64 + 2#64 = a + 6#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have ha7 : a + 4#64 + 3#64 = a + 7#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h64 : 32 + i < 64 := by omega
  have hn8 : ¬(32 + i < 8) := by omega
  have hn16 : ¬(32 + i < 16) := by omega
  have hn24 : ¬(32 + i < 24) := by omega
  have hn32 : ¬(32 + i < 32) := by omega
  have hz0 : (m a).toBitVec.getLsbD (32 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hz1 : (m (a + 1#64)).toBitVec.getLsbD (32 + i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hz2 : (m (a + 2#64)).toBitVec.getLsbD (32 + i - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hz3 : (m (a + 3#64)).toBitVec.getLsbD (32 + i - 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [readU64, readU32, ha5, ha6, ha7, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    hi, h64, hn8, hn16, hn24, hn32, decide_true, decide_false, Bool.not_false,
    show 32 + i - 8 < 64 by omega, show 32 + i - 16 < 64 by omega,
    show 32 + i - 24 < 64 by omega, show 32 + i - 32 = i by omega,
    hz0, hz1, hz2, hz3, Bool.true_and, Bool.and_false, Bool.false_or, Bool.or_false]
  by_cases h8 : i < 8
  · simp [hi, h64, hn8, hn16, hn24, hn32, hz0, hz1, hz2, hz3, h8,
          show i < 16 by omega, show i < 24 by omega,
          show 32 + i < 40 by omega, show 32 + i < 48 by omega, show 32 + i < 56 by omega]
  · by_cases h16 : i < 16
    · simp [hi, h64, hn8, hn16, hn24, hn32, hz0, hz1, hz2, hz3, h8, h16, show i < 24 by omega,
            show ¬(32 + i < 40) by omega, show 32 + i < 48 by omega, show 32 + i < 56 by omega,
            show 32 + i - 40 = i - 8 by omega, show i - 8 < 32 by omega, show i - 8 < 64 by omega]
    · by_cases h24 : i < 24
      · simp [hi, h64, hn8, hn16, hn24, hn32, hz0, hz1, hz2, hz3, h8, h16, h24,
              show ¬(32 + i < 40) by omega, show ¬(32 + i < 48) by omega, show 32 + i < 56 by omega,
              show 32 + i - 40 = i - 8 by omega, show 32 + i - 48 = i - 16 by omega,
              show i - 8 < 32 by omega, show i - 8 < 64 by omega,
              show i - 16 < 32 by omega, show i - 16 < 64 by omega]
      · simp [hi, h64, hn8, hn16, hn24, hn32, hz0, hz1, hz2, hz3, h8, h16, h24,
              show ¬(32 + i < 40) by omega, show ¬(32 + i < 48) by omega, show ¬(32 + i < 56) by omega,
              show 32 + i - 40 = i - 8 by omega, show 32 + i - 48 = i - 16 by omega,
              show 32 + i - 56 = i - 24 by omega,
              show i - 8 < 32 by omega, show i - 8 < 64 by omega,
              show i - 16 < 32 by omega, show i - 16 < 64 by omega,
              show i - 24 < 32 by omega, show i - 24 < 64 by omega]

private theorem readMemBytesAux_getD (m : Mem) (base : BitVec 64) (off len idx : Nat)
    (hidx : idx < len) :
    (readMemBytesAux m base off len).getD idx 0 = (m (base + BitVec.ofNat 64 (off + idx))).toNat := by
  induction len generalizing off idx with
  | zero => omega
  | succ k ih =>
    cases idx with
    | zero => simp [readMemBytesAux]
    | succ j =>
      simp only [readMemBytesAux, List.getD_cons_succ]
      rw [ih (off + 1) j (by omega)]
      have heq : off + 1 + j = off + (j + 1) := by omega
      rw [heq]

private theorem readMemBytesAux_length (m : Mem) (base : BitVec 64) (off len : Nat) :
    (readMemBytesAux m base off len).length = len := by
  induction len generalizing off with
  | zero => rfl
  | succ k ih => simp [readMemBytesAux, ih]

private theorem readMemBytes_length (m : Mem) (base : BitVec 64) (len : Nat) :
    (readMemBytes m base len).length = len :=
  readMemBytesAux_length m base 0 len

private theorem readU32_toNat_eq_bytes (b0 b1 b2 b3 : UInt8) :
    (BitVec.zeroExtend 32 b0.toBitVec |||
     (BitVec.zeroExtend 32 b1.toBitVec <<< 8#32) |||
     (BitVec.zeroExtend 32 b2.toBitVec <<< 16#32) |||
     (BitVec.zeroExtend 32 b3.toBitVec <<< 24#32)).toNat =
    b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have htb : ∀ (b : UInt8) (j : Nat), Nat.testBit b.toNat j = b.toBitVec.getLsbD j := by
    intro b j; rw [← BitVec.testBit_toNat]; rfl
  have hlhs : (BitVec.zeroExtend 32 b0.toBitVec |||
      (BitVec.zeroExtend 32 b1.toBitVec <<< 8#32) |||
      (BitVec.zeroExtend 32 b2.toBitVec <<< 16#32) |||
      (BitVec.zeroExtend 32 b3.toBitVec <<< 24#32)).toNat =
      b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.testBit_toNat]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      Nat.testBit_or, Nat.testBit_shiftLeft, htb]
    by_cases hi : i < 32
    · by_cases h8 : i < 8
      · simp [hi, h8, show i < 16 by omega, show i < 24 by omega,
              show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
      · by_cases h16 : i < 16
        · simp [hi, h8, h16, show i < 24 by omega, show 8 ≤ i by omega,
                show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show i - 8 < 32 by omega]
        · by_cases h24 : i < 24
          · simp [hi, h8, h16, h24, show 8 ≤ i by omega, show 16 ≤ i by omega,
                  show ¬(24 ≤ i) by omega, show i - 8 < 32 by omega, show i - 16 < 32 by omega]
          · simp [hi, h8, h16, h24, show 8 ≤ i by omega, show 16 ≤ i by omega,
                  show 24 ≤ i by omega, show i - 8 < 32 by omega, show i - 16 < 32 by omega,
                  show i - 24 < 32 by omega]
    · have hz0 : b0.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
      have hz1 : b1.toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      have hz2 : b2.toBitVec.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      have hz3 : b3.toBitVec.getLsbD (i - 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hi, hz0, hz1, hz2, hz3]
  rw [hlhs]
  have hdisj : ∀ (x y s : Nat), x < 2 ^ s → (x ||| (y <<< s)) = x + (y <<< s) := by
    intro x y s hx
    rw [Nat.shiftLeft_eq]
    have hmul : y * 2 ^ s = 2 ^ s * y := Nat.mul_comm y (2 ^ s)
    rw [hmul, Nat.or_comm]
    have := Nat.two_pow_add_eq_or_of_lt hx y
    omega
  have ha1 : b0.toNat ||| (b1.toNat <<< 8) = b0.toNat + (b1.toNat <<< 8) :=
    hdisj b0.toNat b1.toNat 8 (by omega)
  have ha2 : (b0.toNat + (b1.toNat <<< 8)) ||| (b2.toNat <<< 16) =
      b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) := by
    apply hdisj _ b2.toNat 16
    rw [Nat.shiftLeft_eq]; omega
  have ha3 : (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16)) ||| (b3.toNat <<< 24) =
      b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24) := by
    apply hdisj _ b3.toNat 24
    simp only [Nat.shiftLeft_eq]; omega
  rw [ha1, ha2, ha3]

private theorem readU32_toNat_eq_readLe32 (m : Mem) (base : BitVec 64) (off len : Nat)
    (hoff : off + 4 ≤ len) :
    (readU32 m (base + BitVec.ofNat 64 off)).toNat =
      NobleRfc8439Sem.readLe32 (readMemBytes m base len) off := by
  have hadd : ∀ k : Nat, (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 (off + k) := by
    intro k; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold readU32 NobleRfc8439Sem.readLe32 NobleRfc8439Sem.byteAt readMemBytes
  rw [hadd 1, hadd 2, hadd 3, readU32_toNat_eq_bytes]
  rw [readMemBytesAux_getD m base 0 len off (by omega),
      readMemBytesAux_getD m base 0 len (off + 1) (by omega),
      readMemBytesAux_getD m base 0 len (off + 2) (by omega),
      readMemBytesAux_getD m base 0 len (off + 3) (by omega)]
  simp only [Nat.zero_add]
  have hm : ∀ b : UInt8, b.toNat % 256 = b.toNat := fun b => Nat.mod_eq_of_lt b.toBitVec.isLt
  rw [hm, hm, hm, hm]

/-- Clean System V AMD64 buffer & stack preconditions for `noble_chacha20_block`. -/
structure ChaCha20AbiPre (ctx io rsp0 : BitVec 64) : Prop where
  ctx_noWrap   : ctx.toNat + 256 ≤ 2 ^ 64
  io_noWrap    : io.toNat + 2048 ≤ 2 ^ 64
  stack_ge     : 64 ≤ rsp0.toNat
  ctx_io_disj  : ctx.toNat + 256 ≤ io.toNat ∨ io.toNat + 2048 ≤ ctx.toNat
  ctx_stk_disj : ctx.toNat + 256 ≤ rsp0.toNat - 64 ∨ rsp0.toNat ≤ ctx.toNat
  io_stk_disj  : io.toNat + 2048 ≤ rsp0.toNat - 64 ∨ rsp0.toNat ≤ io.toNat

private theorem inRangeSpanB_sub (base : BitVec 64) (off w len : Nat)
    (hlen : len < 2 ^ 64) (hnoWrap : base.toNat + len ≤ 2 ^ 64) (hbound : off + w ≤ len) :
    inRangeSpanB (base + BitVec.ofNat 64 off) w (base, BitVec.ofNat 64 len) = true := by
  simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
  have hbase : base.toNat < 2 ^ 64 := base.isLt
  have h1 : (BitVec.ofNat 64 w).toNat = w := Nat.mod_eq_of_lt (by omega)
  have h2 : (BitVec.ofNat 64 len).toNat = len := Nat.mod_eq_of_lt (by omega)
  have h3 : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  have hdiff : (base + BitVec.ofNat 64 off - base).toNat = off := by
    have : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, h3]
      omega
    rw [this, h3]
  have hrem : (BitVec.ofNat 64 len - BitVec.ofNat 64 w).toNat = len - w := by
    rw [BitVec.toNat_sub, h1, h2]; omega
  rw [h1, h2, hdiff, hrem]
  exact ⟨by omega, by omega⟩

private theorem inAnyRangeSpanB_mem {addr : BitVec 64} {w : Nat} {r : MemRange} {rs : List MemRange}
    (hmem : r ∈ rs) (hspan : inRangeSpanB addr w r = true) :
    inAnyRangeSpanB addr w rs = true := by
  induction rs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.mem_cons] at hmem
    simp only [inAnyRangeSpanB]
    rcases hmem with rfl | htl
    · rw [hspan]; rfl
    · rw [ih htl]; exact Bool.or_true _

/-- Executing `.L_setup` (`0x00a..0x055`, 15 instructions) loads `xmm4..xmm7` with the exact
RFC 8439 §2.3 initial state matrix `chachaInitState key ctr nonce`. -/
private theorem setup_exec (rr wr : List MemRange) (ctx : BitVec 64)
    (hctx_noWrap : ctx.toNat + 256 ≤ 2 ^ 64)
    (hctx_rr : (ctx, 48#64) ∈ rr)
    (regs : RegFile) (ymms : YmmFile) (flags : X86Flags) (mem : Mem)
    (hrdi : regs .rdi = ctx) :
    let key := readMemBytes mem ctx 32
    let nonce := readMemBytes mem (ctx + 32#64) 12
    let ctr := (readU32 mem (ctx + 44#64)).toNat
    ∃ regs' ymms' flags',
      execSimdN rr wr chacha20SimdBytes 15
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x00a } =
      some { regs := regs', ymms := ymms', flags := flags', mem := mem, pc := 0x055 } ∧
      stateOfRows (ymms' .ymm4) (ymms' .ymm5) (ymms' .ymm6) (ymms' .ymm7) =
        chachaInitState key ctr nonce ∧
      ymms' .ymm4 = xmmOfDwords 0x61707865#32 0x3320646e#32 0x79622d32#32 0x6b206574#32 ∧
      ymms' .ymm5 = readU128 mem ctx ∧
      ymms' .ymm6 = readU128 mem (ctx + 16#64) ∧
      ymms' .ymm7 = xmmOfDwords (readU32 mem (ctx + 44#64))
                                (readU32 mem (ctx + 32#64))
                                (readU32 mem (ctx + 36#64))
                                (readU32 mem (ctx + 40#64)) ∧
      (∀ r : Gpr, r ≠ .rax → r ≠ .r10 → regs' r = regs r) := by
  have hmem_span : ∀ off w, off + w ≤ 48 → inAnyRangeSpanB (ctx + BitVec.ofNat 64 off) w rr = true :=
    fun off w hb => inAnyRangeSpanB_mem hctx_rr (inRangeSpanB_sub ctx off w 48 (by omega) (by omega) hb)
  have hspan0 : inAnyRangeSpanB ctx 16 rr = true := by
    simpa [BitVec.add_zero] using hmem_span 0 16 (by omega)
  have hspan16 : inAnyRangeSpanB (ctx + 16#64) 16 rr = true := by
    simpa using hmem_span 16 16 (by omega)
  have hspan44 : inAnyRangeSpanB (ctx + 44#64) 4 rr = true := by
    simpa using hmem_span 44 4 (by omega)
  have hspan32 : inAnyRangeSpanB (ctx + 32#64) 4 rr = true := by
    simpa using hmem_span 32 4 (by omega)
  have hspan36 : inAnyRangeSpanB (ctx + 36#64) 8 rr = true := by
    simpa using hmem_span 36 8 (by omega)
  have hse0  : BitVec.signExtend 64 0x00#8 = 0#64  := rfl
  have hse10 : BitVec.signExtend 64 0x10#8 = 16#64 := rfl
  have hse2c : BitVec.signExtend 64 0x2c#8 = 44#64 := rfl
  have hse20 : BitVec.signExtend 64 0x20#8 = 32#64 := rfl
  have hse24 : BitVec.signExtend 64 0x24#8 = 36#64 := rfl
  let v_ctr  := BitVec.zeroExtend 64 (readU32 mem (ctx + 44#64))
  let v_n0   := BitVec.zeroExtend 64 (readU32 mem (ctx + 32#64))
  let v_n0s  := v_n0 <<< 32
  let v_or   := v_ctr ||| v_n0s
  let v_n12  := readU64 mem (ctx + 36#64)
  let r1 := updateReg regs .rax v_ctr
  let r2 := updateReg r1   .r10 v_n0
  let r3 := updateReg r2   .r10 v_n0s
  let r4 := updateReg r3   .rax v_or
  let r5 := updateReg r4   .r10 v_n12
  let r6 := updateReg r5   .rax 0x3320646e61707865#64
  let r7 := updateReg r6   .r10 0x6b20657479622d32#64
  let y1 := updateYmm ymms .ymm5 (readU128 mem ctx)
  let y2 := updateYmm y1   .ymm6 (readU128 mem (ctx + 16#64))
  let y3 := updateYmm y2   .ymm7 (xmmMovQ v_or)
  let y4 := updateYmm y3   .ymm0 (xmmMovQ v_n12)
  let y5 := updateYmm y4   .ymm7 (xmmUnpckLqDq (xmmMovQ v_or) (xmmMovQ v_n12))
  let y6 := updateYmm y5   .ymm4 (xmmMovQ 0x3320646e61707865#64)
  let y7 := updateYmm y6   .ymm0 (xmmMovQ 0x6b20657479622d32#64)
  let y8 := updateYmm y7   .ymm4 (xmmUnpckLqDq (xmmMovQ 0x3320646e61707865#64) (xmmMovQ 0x6b20657479622d32#64))
  have h4 : xmmUnpckLqDq (xmmMovQ 0x3320646e61707865#64) (xmmMovQ 0x6b20657479622d32#64) =
      xmmOfDwords 0x61707865#32 0x3320646e#32 0x79622d32#32 0x6b206574#32 := rfl
  have h7 : xmmUnpckLqDq (xmmMovQ v_or) (xmmMovQ v_n12) =
      xmmOfDwords (readU32 mem (ctx + 44#64)) (readU32 mem (ctx + 32#64))
                  (readU32 mem (ctx + 36#64)) (readU32 mem (ctx + 40#64)) := by
    unfold xmmUnpckLqDq xmmMovQ
    simp only [v_or, v_ctr, v_n0s, v_n0, v_n12, getDword_xmmOfDwords_0, getDword_xmmOfDwords_1,
      extractLsb'_0_32_or_shl32, extractLsb'_32_32_or_shl32,
      extractLsb'_0_32_readU64, extractLsb'_32_32_readU64]
    have h40 : ctx + 36#64 + 4#64 = ctx + 40#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [h40]
  have hsteps : execSimdN rr wr chacha20SimdBytes 15
      { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x00a } =
      some { regs := r7, ymms := y8, flags := flagsOfTest v_or, mem := mem, pc := 0x055 } := by
    have hs1 : stepSimd rr wr chacha20SimdBytes
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x00a } =
        some (.inl { regs := regs, ymms := y1, flags := flags, mem := mem, pc := 0x00e }) := by
      unfold stepSimd; rw [dec_0x00a]; dsimp only; rw [hrdi, hse0, BitVec.add_zero, hspan0]; rfl
    have hs2 : stepSimd rr wr chacha20SimdBytes
        { regs := regs, ymms := y1, flags := flags, mem := mem, pc := 0x00e } =
        some (.inl { regs := regs, ymms := y2, flags := flags, mem := mem, pc := 0x013 }) := by
      unfold stepSimd; rw [dec_0x00e]; dsimp only; rw [hrdi, hse10, hspan16]; rfl
    have hs3 : stepSimd rr wr chacha20SimdBytes
        { regs := regs, ymms := y2, flags := flags, mem := mem, pc := 0x013 } =
        some (.inl { regs := r1, ymms := y2, flags := flags, mem := mem, pc := 0x016 }) := by
      unfold stepSimd; rw [dec_0x013]; dsimp only; rw [hrdi, hse2c, hspan44]; rfl
    have hs4 : stepSimd rr wr chacha20SimdBytes
        { regs := r1, ymms := y2, flags := flags, mem := mem, pc := 0x016 } =
        some (.inl { regs := r2, ymms := y2, flags := flags, mem := mem, pc := 0x01a }) := by
      unfold stepSimd; rw [dec_0x016]; dsimp only [r1]
      rw [updateReg_ne _ _ (by decide), hrdi, hse20, hspan32]; rfl
    let f_shl := flagsOfShl64 (BitVec.zeroExtend 64 v_n0) 32 flags
    have hs5 : stepSimd rr wr chacha20SimdBytes
        { regs := r2, ymms := y2, flags := flags, mem := mem, pc := 0x01a } =
        some (.inl { regs := r3, ymms := y2, flags := f_shl, mem := mem, pc := 0x01e }) := by
      unfold stepSimd; rw [dec_0x01a]; dsimp only [r2]; rw [updateReg_eq]; rfl
    have hs6 : stepSimd rr wr chacha20SimdBytes
        { regs := r3, ymms := y2, flags := f_shl, mem := mem, pc := 0x01e } =
        some (.inl { regs := r4, ymms := y2, flags := flagsOfTest v_or, mem := mem, pc := 0x021 }) := by
      unfold stepSimd; rw [dec_0x01e]; dsimp only [r3, r2, r1]
      rw [updateReg_eq, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq]
    have hs7 : stepSimd rr wr chacha20SimdBytes
        { regs := r4, ymms := y2, flags := flagsOfTest v_or, mem := mem, pc := 0x021 } =
        some (.inl { regs := r4, ymms := y3, flags := flagsOfTest v_or, mem := mem, pc := 0x026 }) := by
      unfold stepSimd; rw [dec_0x021]; dsimp only [r4]; rw [updateReg_eq]
    have hs8 : stepSimd rr wr chacha20SimdBytes
        { regs := r4, ymms := y3, flags := flagsOfTest v_or, mem := mem, pc := 0x026 } =
        some (.inl { regs := r5, ymms := y3, flags := flagsOfTest v_or, mem := mem, pc := 0x02a }) := by
      unfold stepSimd; rw [dec_0x026]; dsimp only [r4, r3, r2, r1]
      rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
          updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrdi, hse24, hspan36]; rfl
    have hs9 : stepSimd rr wr chacha20SimdBytes
        { regs := r5, ymms := y3, flags := flagsOfTest v_or, mem := mem, pc := 0x02a } =
        some (.inl { regs := r5, ymms := y4, flags := flagsOfTest v_or, mem := mem, pc := 0x02f }) := by
      unfold stepSimd; rw [dec_0x02a]; dsimp only [r5]; rw [updateReg_eq]
    have hs10 : stepSimd rr wr chacha20SimdBytes
        { regs := r5, ymms := y4, flags := flagsOfTest v_or, mem := mem, pc := 0x02f } =
        some (.inl { regs := r5, ymms := y5, flags := flagsOfTest v_or, mem := mem, pc := 0x033 }) := by
      unfold stepSimd; rw [dec_0x02f]; dsimp only [y4, y3]
      rw [updateYmm_eq, updateYmm_ne _ _ (by decide), updateYmm_eq]
    have hs11 : stepSimd rr wr chacha20SimdBytes
        { regs := r5, ymms := y5, flags := flagsOfTest v_or, mem := mem, pc := 0x033 } =
        some (.inl { regs := r6, ymms := y5, flags := flagsOfTest v_or, mem := mem, pc := 0x03d }) := by
      unfold stepSimd; rw [dec_0x033]
    have hs12 : stepSimd rr wr chacha20SimdBytes
        { regs := r6, ymms := y5, flags := flagsOfTest v_or, mem := mem, pc := 0x03d } =
        some (.inl { regs := r6, ymms := y6, flags := flagsOfTest v_or, mem := mem, pc := 0x042 }) := by
      unfold stepSimd; rw [dec_0x03d]; dsimp only [r6]; rw [updateReg_eq]
    have hs13 : stepSimd rr wr chacha20SimdBytes
        { regs := r6, ymms := y6, flags := flagsOfTest v_or, mem := mem, pc := 0x042 } =
        some (.inl { regs := r7, ymms := y6, flags := flagsOfTest v_or, mem := mem, pc := 0x04c }) := by
      unfold stepSimd; rw [dec_0x042]
    have hs14 : stepSimd rr wr chacha20SimdBytes
        { regs := r7, ymms := y6, flags := flagsOfTest v_or, mem := mem, pc := 0x04c } =
        some (.inl { regs := r7, ymms := y7, flags := flagsOfTest v_or, mem := mem, pc := 0x051 }) := by
      unfold stepSimd; rw [dec_0x04c]; dsimp only [r7]; rw [updateReg_eq]
    have hs15 : stepSimd rr wr chacha20SimdBytes
        { regs := r7, ymms := y7, flags := flagsOfTest v_or, mem := mem, pc := 0x051 } =
        some (.inl { regs := r7, ymms := y8, flags := flagsOfTest v_or, mem := mem, pc := 0x055 }) := by
      unfold stepSimd; rw [dec_0x051]; dsimp only [y7, y6]
      rw [updateYmm_eq, updateYmm_ne _ _ (by decide), updateYmm_eq]
    exact execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4 (execN_step hs5
      (execN_step hs6 (execN_step hs7 (execN_step hs8 (execN_step hs9 (execN_step hs10
      (execN_step hs11 (execN_step hs12 (execN_step hs13 (execN_step hs14
      (execN_step hs15 rfl))))))))))))))
  refine ⟨r7, y8, flagsOfTest v_or, hsteps, ?_, h4, rfl, rfl, h7, ?_⟩
  · have hn4 : ctx + 32#64 + 4#64 = ctx + 36#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hn8 : ctx + 32#64 + 8#64 = ctx + 40#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hk20 : ctx + 16#64 + 4#64 = ctx + 20#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hk24 : ctx + 16#64 + 8#64 = ctx + 24#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hk28 : ctx + 16#64 + 12#64 = ctx + 28#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hctr_mod : (readU32 mem (ctx + 44#64)).toNat % mask32 = (readU32 mem (ctx + 44#64)).toNat :=
      Nat.mod_eq_of_lt (readU32 mem (ctx + 44#64)).isLt
    change stateOfRows
      (xmmUnpckLqDq (xmmMovQ 0x3320646e61707865#64) (xmmMovQ 0x6b20657479622d32#64))
      (readU128 mem ctx) (readU128 mem (ctx + 16#64))
      (xmmUnpckLqDq (xmmMovQ v_or) (xmmMovQ v_n12)) = _
    rw [h4, h7]
    simp only [stateOfRows, chachaInitState, readU128, getDword_xmmOfDwords_0,
      getDword_xmmOfDwords_1, getDword_xmmOfDwords_2, getDword_xmmOfDwords_3,
      hk20, hk24, hk28, hctr_mod]
    have h0  := readU32_toNat_eq_readLe32 mem ctx 0  32 (by omega)
    have h4k := readU32_toNat_eq_readLe32 mem ctx 4  32 (by omega)
    have h8k := readU32_toNat_eq_readLe32 mem ctx 8  32 (by omega)
    have h12 := readU32_toNat_eq_readLe32 mem ctx 12 32 (by omega)
    have h16 := readU32_toNat_eq_readLe32 mem ctx 16 32 (by omega)
    have h20 := readU32_toNat_eq_readLe32 mem ctx 20 32 (by omega)
    have h24 := readU32_toNat_eq_readLe32 mem ctx 24 32 (by omega)
    have h28 := readU32_toNat_eq_readLe32 mem ctx 28 32 (by omega)
    have hn0 := readU32_toNat_eq_readLe32 mem (ctx + 32#64) 0 12 (by omega)
    have hn1 := readU32_toNat_eq_readLe32 mem (ctx + 32#64) 4 12 (by omega)
    have hn2 := readU32_toNat_eq_readLe32 mem (ctx + 32#64) 8 12 (by omega)
    simp only [BitVec.add_zero] at h0 hn0
    rw [hn4] at hn1; rw [hn8] at hn2
    rw [h0, h4k, h8k, h12, h16, h20, h24, h28, hn0, hn1, hn2]
    rfl
  · intro r hrax hr10
    cases r <;> first | exact False.elim (hrax rfl) | exact False.elim (hr10 rfl) | rfl

/-! ### Memory Serialization & XOR Bridges -/

private theorem bv32_extract_byte_toNat (w : BitVec 32) (shift : Nat) :
    (UInt8.ofBitVec (BitVec.extractLsb' shift 8 w)).toNat = (w.toNat >>> shift) % 256 := by
  have h1 : (UInt8.ofBitVec (BitVec.extractLsb' shift 8 w)).toNat = (BitVec.extractLsb' shift 8 w).toNat := rfl
  rw [h1]
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  rw [h256, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, BitVec.testBit_toNat]

private theorem readMemBytesAux_eq_of_mem_eq (m1 m2 : Mem) (base : BitVec 64) (off len : Nat)
    (h : ∀ k, k < len → m1 (base + BitVec.ofNat 64 (off + k)) = m2 (base + BitVec.ofNat 64 (off + k))) :
    readMemBytesAux m1 base off len = readMemBytesAux m2 base off len := by
  induction len generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [readMemBytesAux]
    congr 1
    · have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0; rw [h0]
    · apply ih (off + 1)
      intro j hj
      have hj' := h (j + 1) (by omega)
      have heq : off + 1 + j = off + (j + 1) := by omega
      rw [heq]; exact hj'

private theorem writeU32_mem_eq (m : Mem) (addr : BitVec 64) (w : BitVec 32)
    (hnoWrap : addr.toNat + 4 ≤ 2 ^ 64) :
    readMemBytes (writeU32 m addr w) addr 4 = writeLe32 w.toNat := by
  have hne : ∀ (i j : Nat), i < 4 → j < 4 → i ≠ j →
      addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    omega
  have h01 : addr ≠ addr + 1#64 := by simpa [BitVec.add_zero] using hne 0 1 (by omega) (by omega) (by omega)
  have h02 : addr ≠ addr + 2#64 := by simpa [BitVec.add_zero] using hne 0 2 (by omega) (by omega) (by omega)
  have h03 : addr ≠ addr + 3#64 := by simpa [BitVec.add_zero] using hne 0 3 (by omega) (by omega) (by omega)
  have h12 : addr + 1#64 ≠ addr + 2#64 := hne 1 2 (by omega) (by omega) (by omega)
  have h13 : addr + 1#64 ≠ addr + 3#64 := hne 1 3 (by omega) (by omega) (by omega)
  have h23 : addr + 2#64 ≠ addr + 3#64 := hne 2 3 (by omega) (by omega) (by omega)
  simp only [readMemBytes, readMemBytesAux, writeU32, writeU8Bv, writeU8, writeLe32,
    BitVec.add_zero, beq_self_eq_true, Bool.cond_true,
    beq_false_of_ne h01, beq_false_of_ne h02, beq_false_of_ne h03,
    beq_false_of_ne h12, beq_false_of_ne h13, beq_false_of_ne h23,
    beq_false_of_ne h01.symm, beq_false_of_ne h02.symm, beq_false_of_ne h03.symm,
    beq_false_of_ne h12.symm, beq_false_of_ne h13.symm, beq_false_of_ne h23.symm,
    Bool.cond_false, bv32_extract_byte_toNat, Nat.shiftRight_zero]

private theorem writeU32_preserves_outside (m : Mem) (addr a : BitVec 64) (w : BitVec 32)
    (h0 : a ≠ addr) (h1 : a ≠ addr + 1#64) (h2 : a ≠ addr + 2#64) (h3 : a ≠ addr + 3#64) :
    writeU32 m addr w a = m a := by
  simp only [writeU32, writeU8Bv, writeU8, beq_false_of_ne h0, beq_false_of_ne h1,
    beq_false_of_ne h2, beq_false_of_ne h3, Bool.cond_false]

private theorem writeU128_preserves_outside (m : Mem) (addr a : BitVec 64) (v : Ymm)
    (hne : ∀ k, k < 16 → a ≠ addr + BitVec.ofNat 64 k) :
    writeU128 m addr v a = m a := by
  have hadd : ∀ i j, (addr + BitVec.ofNat 64 i) + BitVec.ofNat 64 j =
      addr + BitVec.ofNat 64 (i + j) := by
    intro i j; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold writeU128
  rw [writeU32_preserves_outside _ _ a _
        (hne 12 (by omega)) (by rw [hadd]; exact hne 13 (by omega))
        (by rw [hadd]; exact hne 14 (by omega)) (by rw [hadd]; exact hne 15 (by omega)),
      writeU32_preserves_outside _ _ a _
        (hne 8 (by omega)) (by rw [hadd]; exact hne 9 (by omega))
        (by rw [hadd]; exact hne 10 (by omega)) (by rw [hadd]; exact hne 11 (by omega)),
      writeU32_preserves_outside _ _ a _
        (hne 4 (by omega)) (by rw [hadd]; exact hne 5 (by omega))
        (by rw [hadd]; exact hne 6 (by omega)) (by rw [hadd]; exact hne 7 (by omega)),
      writeU32_preserves_outside _ _ a _
        (by simpa [BitVec.add_zero] using hne 0 (by omega))
        (hne 1 (by omega)) (hne 2 (by omega)) (hne 3 (by omega))]

private theorem readMemBytesAux_split (m : Mem) (base : BitVec 64) (off a b : Nat) :
    readMemBytesAux m base off (a + b) =
      readMemBytesAux m base off a ++ readMemBytesAux m base (off + a) b := by
  induction a generalizing off with
  | zero => simp [readMemBytesAux]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [readMemBytesAux, List.cons_append]
    congr 1
    rw [ih (off + 1)]
    have heq : off + 1 + k = off + (k + 1) := by omega
    rw [heq]

private theorem readMemBytesAux_shift_base (m : Mem) (base : BitVec 64) (off k len : Nat) :
    readMemBytesAux m base (off + k) len =
      readMemBytesAux m (base + BitVec.ofNat 64 off) k len := by
  induction len generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [readMemBytesAux]
    have haddr : base + BitVec.ofNat 64 (off + k) =
        (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [haddr]
    congr 1
    have h1 : off + k + 1 = off + (k + 1) := by omega
    rw [h1, ih (k + 1)]

private theorem readMemBytes_writeU128 (m : Mem) (addr : BitVec 64) (v : Ymm)
    (hnoWrap : addr.toNat + 16 ≤ 2 ^ 64) :
    readMemBytes (writeU128 m addr v) addr 16 =
      writeLe32 (getDword v 0).toNat ++ writeLe32 (getDword v 1).toNat ++
      writeLe32 (getDword v 2).toNat ++ writeLe32 (getDword v 3).toNat := by
  have hne : ∀ (a b : Nat), a < 16 → b < 16 → a ≠ b →
      addr + BitVec.ofNat 64 a ≠ addr + BitVec.ofNat 64 b := by
    intro a b ha hb hab heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn; omega
  have hadd : ∀ (i j : Nat), (addr + BitVec.ofNat 64 i) + BitVec.ofNat 64 j =
      addr + BitVec.ofNat 64 (i + j) := by
    intro i j; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let m0 := writeU32 m addr (getDword v 0)
  let m1 := writeU32 m0 (addr + 4#64) (getDword v 1)
  let m2 := writeU32 m1 (addr + 8#64) (getDword v 2)
  let m3 := writeU32 m2 (addr + 12#64) (getDword v 3)
  change readMemBytes m3 addr 16 = _
  have h16 : (16 : Nat) = 4 + (4 + (4 + 4)) := rfl
  unfold readMemBytes
  rw [h16, readMemBytesAux_split, readMemBytesAux_split, readMemBytesAux_split]
  simp only [Nat.zero_add]
  have hpart3 : readMemBytesAux m3 addr 12 4 = writeLe32 (getDword v 3).toNat := by
    have hs : readMemBytesAux m3 addr (12 + 0) 4 = readMemBytes m3 (addr + 12#64) 4 :=
      readMemBytesAux_shift_base m3 addr 12 0 4
    simpa [m3] using hs.trans (writeU32_mem_eq m2 (addr + 12#64) (getDword v 3)
      (by simp [BitVec.toNat_add]; omega))
  have hpart2 : readMemBytesAux m3 addr 8 4 = writeLe32 (getDword v 2).toNat := by
    have heq : readMemBytesAux m3 addr 8 4 = readMemBytesAux m2 addr 8 4 := by
      apply readMemBytesAux_eq_of_mem_eq; intro k hk
      exact writeU32_preserves_outside m2 (addr + 12#64) _ (getDword v 3)
        (hne (8 + k) 12 (by omega) (by omega) (by omega))
        (by rw [hadd]; exact hne (8 + k) 13 (by omega) (by omega) (by omega))
        (by rw [hadd]; exact hne (8 + k) 14 (by omega) (by omega) (by omega))
        (by rw [hadd]; exact hne (8 + k) 15 (by omega) (by omega) (by omega))
    rw [heq]
    have hs : readMemBytesAux m2 addr (8 + 0) 4 = readMemBytes m2 (addr + 8#64) 4 :=
      readMemBytesAux_shift_base m2 addr 8 0 4
    simpa [m2] using hs.trans (writeU32_mem_eq m1 (addr + 8#64) (getDword v 2)
      (by simp [BitVec.toNat_add]; omega))
  have hpart1 : readMemBytesAux m3 addr 4 4 = writeLe32 (getDword v 1).toNat := by
    have heq : readMemBytesAux m3 addr 4 4 = readMemBytesAux m1 addr 4 4 := by
      apply readMemBytesAux_eq_of_mem_eq; intro k hk
      dsimp only [m3]
      rw [writeU32_preserves_outside m2 (addr + 12#64) _ (getDword v 3)
            (hne (4 + k) 12 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne (4 + k) 13 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne (4 + k) 14 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne (4 + k) 15 (by omega) (by omega) (by omega))]
      dsimp only [m2]
      rw [writeU32_preserves_outside m1 (addr + 8#64) _ (getDword v 2)
            (hne (4 + k) 8 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne (4 + k) 9 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne (4 + k) 10 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne (4 + k) 11 (by omega) (by omega) (by omega))]
    rw [heq]
    have hs : readMemBytesAux m1 addr (4 + 0) 4 = readMemBytes m1 (addr + 4#64) 4 :=
      readMemBytesAux_shift_base m1 addr 4 0 4
    simpa [m1] using hs.trans (writeU32_mem_eq m0 (addr + 4#64) (getDword v 1)
      (by simp [BitVec.toNat_add]; omega))
  have hpart0 : readMemBytesAux m3 addr 0 4 = writeLe32 (getDword v 0).toNat := by
    have heq : readMemBytesAux m3 addr 0 4 = readMemBytesAux m0 addr 0 4 := by
      apply readMemBytesAux_eq_of_mem_eq; intro k hk
      simp only [Nat.zero_add]
      dsimp only [m3]
      rw [writeU32_preserves_outside m2 (addr + 12#64) _ (getDword v 3)
            (hne k 12 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne k 13 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne k 14 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne k 15 (by omega) (by omega) (by omega))]
      dsimp only [m2]
      rw [writeU32_preserves_outside m1 (addr + 8#64) _ (getDword v 2)
            (hne k 8 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne k 9 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne k 10 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne k 11 (by omega) (by omega) (by omega))]
      dsimp only [m1]
      rw [writeU32_preserves_outside m0 (addr + 4#64) _ (getDword v 1)
            (hne k 4 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne k 5 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne k 6 (by omega) (by omega) (by omega))
            (by rw [hadd]; exact hne k 7 (by omega) (by omega) (by omega))]
    rw [heq]
    exact writeU32_mem_eq m addr (getDword v 0) (by omega)
  rw [hpart0, hpart1, hpart2, hpart3]
  simp only [List.append_assoc]

/-- Storing 4 XMM rows to `dst + 0/16/32/48` writes the exact 64-byte `chachaSerialize` output. -/
private theorem readMemBytes_write4Rows (m : Mem) (dst : BitVec 64) (r0 r1 r2 r3 : Ymm)
    (hnoWrap : dst.toNat + 64 ≤ 2 ^ 64) :
    let m1 := writeU128 m dst r0
    let m2 := writeU128 m1 (dst + 16#64) r1
    let m3 := writeU128 m2 (dst + 32#64) r2
    let m4 := writeU128 m3 (dst + 48#64) r3
    readMemBytes m4 dst 64 = chachaSerialize (stateOfRows r0 r1 r2 r3) := by
  have hne : ∀ (a b : Nat), a < 64 → b < 64 → a ≠ b →
      dst + BitVec.ofNat 64 a ≠ dst + BitVec.ofNat 64 b := by
    intro a b ha hb hab heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn; omega
  have hadd : ∀ (i j : Nat), (dst + BitVec.ofNat 64 i) + BitVec.ofNat 64 j =
      dst + BitVec.ofNat 64 (i + j) := by
    intro i j; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  dsimp only
  let m1 := writeU128 m dst r0
  let m2 := writeU128 m1 (dst + 16#64) r1
  let m3 := writeU128 m2 (dst + 32#64) r2
  let m4 := writeU128 m3 (dst + 48#64) r3
  change readMemBytes m4 dst 64 = _
  have h64 : (64 : Nat) = 16 + (16 + (16 + 16)) := rfl
  unfold readMemBytes
  rw [h64, readMemBytesAux_split, readMemBytesAux_split, readMemBytesAux_split]
  simp only [Nat.zero_add]
  have hp3 : readMemBytesAux m4 dst 48 16 =
      writeLe32 (getDword r3 0).toNat ++ writeLe32 (getDword r3 1).toNat ++
      writeLe32 (getDword r3 2).toNat ++ writeLe32 (getDword r3 3).toNat := by
    have hs : readMemBytesAux m4 dst (48 + 0) 16 = readMemBytes m4 (dst + 48#64) 16 :=
      readMemBytesAux_shift_base m4 dst 48 0 16
    simpa [m4] using hs.trans (readMemBytes_writeU128 m3 (dst + 48#64) r3
      (by simp [BitVec.toNat_add]; omega))
  have hp2 : readMemBytesAux m4 dst 32 16 =
      writeLe32 (getDword r2 0).toNat ++ writeLe32 (getDword r2 1).toNat ++
      writeLe32 (getDword r2 2).toNat ++ writeLe32 (getDword r2 3).toNat := by
    have heq : readMemBytesAux m4 dst 32 16 = readMemBytesAux m3 dst 32 16 := by
      apply readMemBytesAux_eq_of_mem_eq; intro k hk
      exact writeU128_preserves_outside m3 (dst + 48#64) _ r3 (fun j hj => by
        rw [hadd]; exact hne (32 + k) (48 + j) (by omega) (by omega) (by omega))
    rw [heq]
    have hs : readMemBytesAux m3 dst (32 + 0) 16 = readMemBytes m3 (dst + 32#64) 16 :=
      readMemBytesAux_shift_base m3 dst 32 0 16
    simpa [m3] using hs.trans (readMemBytes_writeU128 m2 (dst + 32#64) r2
      (by simp [BitVec.toNat_add]; omega))
  have hp1 : readMemBytesAux m4 dst 16 16 =
      writeLe32 (getDword r1 0).toNat ++ writeLe32 (getDword r1 1).toNat ++
      writeLe32 (getDword r1 2).toNat ++ writeLe32 (getDword r1 3).toNat := by
    have heq : readMemBytesAux m4 dst 16 16 = readMemBytesAux m2 dst 16 16 := by
      apply readMemBytesAux_eq_of_mem_eq; intro k hk
      dsimp only [m4]
      rw [writeU128_preserves_outside m3 (dst + 48#64) _ r3 (fun j hj => by
            rw [hadd]; exact hne (16 + k) (48 + j) (by omega) (by omega) (by omega))]
      dsimp only [m3]
      rw [writeU128_preserves_outside m2 (dst + 32#64) _ r2 (fun j hj => by
            rw [hadd]; exact hne (16 + k) (32 + j) (by omega) (by omega) (by omega))]
    rw [heq]
    have hs : readMemBytesAux m2 dst (16 + 0) 16 = readMemBytes m2 (dst + 16#64) 16 :=
      readMemBytesAux_shift_base m2 dst 16 0 16
    simpa [m2] using hs.trans (readMemBytes_writeU128 m1 (dst + 16#64) r1
      (by simp [BitVec.toNat_add]; omega))
  have hp0 : readMemBytesAux m4 dst 0 16 =
      writeLe32 (getDword r0 0).toNat ++ writeLe32 (getDword r0 1).toNat ++
      writeLe32 (getDword r0 2).toNat ++ writeLe32 (getDword r0 3).toNat := by
    have heq : readMemBytesAux m4 dst 0 16 = readMemBytesAux m1 dst 0 16 := by
      apply readMemBytesAux_eq_of_mem_eq; intro k hk
      simp only [Nat.zero_add]
      dsimp only [m4]
      rw [writeU128_preserves_outside m3 (dst + 48#64) _ r3 (fun j hj => by
            rw [hadd]; exact hne k (48 + j) (by omega) (by omega) (by omega))]
      dsimp only [m3]
      rw [writeU128_preserves_outside m2 (dst + 32#64) _ r2 (fun j hj => by
            rw [hadd]; exact hne k (32 + j) (by omega) (by omega) (by omega))]
      dsimp only [m2]
      rw [writeU128_preserves_outside m1 (dst + 16#64) _ r1 (fun j hj => by
            rw [hadd]; exact hne k (16 + j) (by omega) (by omega) (by omega))]
    rw [heq]
    exact readMemBytes_writeU128 m dst r0 (by omega)
  rw [hp0, hp1, hp2, hp3]
  simp only [chachaSerialize, stateOfRows, List.append_assoc]

/-! ============================================================================
    SECTION 6: End-to-End ABI Proofs (`op=1`, `op=2`, Fail-Closed Paths),
               SysV Callee-Saved Preservation, Non-Vacuity & RFC 8439 KATs
    ============================================================================ -/

/-- System V AMD64 callee-saved registers (`rbx, rbp, r12..r15`) plus `rsp` preservation. -/
def sysvCalleeSavedPreserved (r0 r1 : RegFile) : Prop :=
  r1 .rbx = r0 .rbx ∧ r1 .rbp = r0 .rbp ∧
  r1 .r12 = r0 .r12 ∧ r1 .r13 = r0 .r13 ∧
  r1 .r14 = r0 .r14 ∧ r1 .r15 = r0 .r15 ∧
  r1 .rsp = r0 .rsp

private theorem vzeroupperFile_extractUpper_zero (ymms : YmmFile) (r : YmmReg) :
    BitVec.extractLsb' 128 128 (vzeroupperFile ymms r) = 0#128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  exact vzeroupperFile_upper_zero ymms r (128 + i) (by omega) (by omega)

private theorem sysvCalleeSavedPreserved_trans {r0 r1 r2 : RegFile}
    (h1 : sysvCalleeSavedPreserved r0 r1) (h2 : sysvCalleeSavedPreserved r1 r2) :
    sysvCalleeSavedPreserved r0 r2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

private theorem execSimdN_then_execSimd (rr wr : List MemRange) (code : List UInt8)
    (n f : Nat) (st0 st1 stFin : SimdState)
    (h1 : execSimdN rr wr code n st0 = some st1)
    (h2 : execSimd rr wr code f st1 = some stFin) :
    execSimd rr wr code (n + f) st0 = some stFin := by
  induction n generalizing st0 with
  | zero =>
    simp only [execSimdN, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | succ k ih =>
    simp only [execSimdN] at h1
    cases hs : stepSimd rr wr code st0 with
    | none => simp [hs] at h1
    | some res =>
      cases res with
      | inr _ => simp [hs] at h1
      | inl st' =>
        simp only [hs] at h1
        have hadd : k + 1 + f = (k + f) + 1 := by omega
        rw [hadd]
        simp only [execSimd, hs]
        exact ih st' h1

private theorem execSimd_ret {rr wr : List MemRange} {code : List UInt8}
    {st stFin : SimdState} (h : stepSimd rr wr code st = some (.inr stFin)) :
    execSimd rr wr code 1 st = some stFin := by
  simp [execSimd, h]

private theorem stepSimd_mono {rr1 rr2 wr1 wr2 : List MemRange} {code : List UInt8}
    {st : SimdState} {res : SimdState ⊕ SimdState}
    (hrr : ∀ a w, inAnyRangeSpanB a w rr1 = true → inAnyRangeSpanB a w rr2 = true)
    (hwr : ∀ a w, inAnyRangeSpanB a w wr1 = true → inAnyRangeSpanB a w wr2 = true)
    (hstep : stepSimd rr1 wr1 code st = some res) :
    stepSimd rr2 wr2 code st = some res := by
  unfold stepSimd at hstep ⊢
  cases hdec : decodeSimdAt code st.pc with
  | none => simp [hdec] at hstep
  | some p =>
    rcases p with ⟨inst, nextPc⟩
    simp only [hdec] at hstep ⊢
    cases inst with
    | loadU8Zero _ _ | loadU32Disp8 _ _ _ | loadU64Disp8 _ _ _ | vmovdquLoad128 _ _ _ =>
      simp only at hstep ⊢
      split at hstep
      · rename_i hin; rw [hrr _ _ hin]; simpa using hstep
      · simp at hstep
    | storeU8Zero _ _ | vmovdquStore128 _ _ _ =>
      simp only at hstep ⊢
      split at hstep
      · rename_i hin; rw [hwr _ _ hin]; simpa using hstep
      · simp at hstep
    | _ => exact hstep

private theorem execSimd_mono {rr1 rr2 wr1 wr2 : List MemRange} {code : List UInt8}
    {fuel : Nat} {st0 stFin : SimdState}
    (hrr : ∀ a w, inAnyRangeSpanB a w rr1 = true → inAnyRangeSpanB a w rr2 = true)
    (hwr : ∀ a w, inAnyRangeSpanB a w wr1 = true → inAnyRangeSpanB a w wr2 = true)
    (hexec : execSimd rr1 wr1 code fuel st0 = some stFin) :
    execSimd rr2 wr2 code fuel st0 = some stFin := by
  induction fuel generalizing st0 with
  | zero => simp [execSimd] at hexec
  | succ k ih =>
    simp only [execSimd] at hexec ⊢
    cases hs : stepSimd rr1 wr1 code st0 with
    | none => simp [hs] at hexec
    | some res =>
      have hs2 := stepSimd_mono hrr hwr hs
      rw [hs2]
      cases res with
      | inr stF => simpa [hs] using hexec
      | inl stN => simp only [hs] at hexec; exact ih hexec

/-- **Theorem (`chacha20Simd_op1_refines_rfc8439`)**:
End-to-end machine-code verification of `op = 1` (RFC 8439 §2.3.2 64-byte ChaCha20 block).
For ALL arbitrary 32-byte keys, 12-byte nonces, 32-bit counters, AND arbitrary initial memory
`mem0` (including arbitrary `stackMem0`), registers `regs0`, vector file `ymms0`, and flags:
executing the verbatim 534-byte `chacha20SimdBytes` for 355 steps halts cleanly with:
  - `rax = 64` (exact drop-in `libnoble_crypto.so` ABI return code)
  - `io[0..64) = NobleRfc8439Sem.chacha20Block key ctr nonce`
  - exact memory frame preservation outside `io[0..64)` (`ctx` 100% read-only, zero stack writes!)
  - exact System V AMD64 callee-saved register + `rsp` preservation
  - `vzeroupper` (upper 128 bits of all 16 YMM registers cleared to zero). -/
theorem chacha20Simd_op1_refines_rfc8439
    (ctx io rsp0 : BitVec 64) (pre : ChaCha20AbiPre ctx io rsp0)
    (regs0 : RegFile) (ymms0 : YmmFile) (flags0 : X86Flags) (mem0 : Mem)
    (hrdi : regs0 .rdi = ctx) (hrsi : regs0 .rsi = io)
    (hrdx : regs0 .rdx = 1#64) (hrsp : regs0 .rsp = rsp0) :
    let rr : List MemRange := [(ctx, 48#64)]
    let wr : List MemRange := [(io, 64#64)]
    let st0 : SimdState := { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 }
    let key := readMemBytes mem0 ctx 32
    let nonce := readMemBytes mem0 (ctx + 32#64) 12
    let ctr := (readU32 mem0 (ctx + 44#64)).toNat
    ∃ stFin : SimdState,
      execSimd rr wr chacha20SimdBytes 355 st0 = some stFin ∧
      stFin.regs .rax = 64#64 ∧
      readMemBytes stFin.mem io 64 = chacha20Block key ctr nonce ∧
      memFramePreserved mem0 stFin.mem wr ∧
      sysvCalleeSavedPreserved regs0 stFin.regs ∧
      (∀ r : YmmReg, BitVec.extractLsb' 128 128 (stFin.ymms r) = 0#128) := by
  dsimp only
  let rr : List MemRange := [(ctx, 48#64)]
  let wr : List MemRange := [(io, 64#64)]
  let st0 : SimdState := { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 }
  let key := readMemBytes mem0 ctx 32
  let nonce := readMemBytes mem0 (ctx + 32#64) 12
  let ctr := (readU32 mem0 (ctx + 44#64)).toNat
  -- Steps 1..2: `cmp rdx, 1; jne 0x13b` (not taken)
  have h12 : execSimdN rr wr chacha20SimdBytes 2 st0 =
      some { regs := regs0, ymms := ymms0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x00a } := by
    have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
    have hs1 : stepSimd rr wr chacha20SimdBytes st0 =
        some (.inl { regs := regs0, ymms := ymms0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x004 }) := by
      unfold stepSimd; dsimp only [st0]; rw [dec_0x000]; dsimp only; rw [hrdx, hse1]
    have hs2 : stepSimd rr wr chacha20SimdBytes
        { regs := regs0, ymms := ymms0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x004 } =
        some (.inl { regs := regs0, ymms := ymms0, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x00a }) := by
      unfold stepSimd; rw [dec_0x004]; dsimp only; rfl
    exact execN_step hs1 (execN_step hs2 rfl)
  -- Steps 3..17: `.L_setup` (15 steps)
  rcases setup_exec rr wr ctx pre.ctx_noWrap (by simp [rr]) regs0 ymms0 (flagsOfSub 1#64 1#64) mem0 hrdi with
    ⟨regs1, ymms1, flags1, hsetup, hinit, _, _, _, _, hregs1⟩
  -- Steps 18..346: `.L_block_core` (329 steps)
  rcases blockCore_exec rr wr regs1 ymms1 flags1 mem0 with
    ⟨ymms2, flags2, hcore, hworked, _⟩
  -- Compose steps 1..346 -> pc = 0x119
  have h346 : execSimdN rr wr chacha20SimdBytes 346 st0 =
      some { regs := updateReg regs1 .rax 0#64, ymms := ymms2, flags := flags2, mem := mem0, pc := 0x119 } :=
    execSimdN_append rr wr chacha20SimdBytes 17 329 _ _ _
      (execSimdN_append rr wr chacha20SimdBytes 2 15 _ _ _ h12 hsetup) hcore
  -- Steps 347..355: `cmp rdx, 1; jne 0x171; 4x vmovdqu [rsi+off]; vzeroupper; mov eax, 64; ret`
  have hwr_span : ∀ off, off + 16 ≤ 64 → inAnyRangeSpanB (io + BitVec.ofNat 64 off) 16 wr = true :=
    fun off hb => inAnyRangeSpanB_mem (by simp [wr])
      (inRangeSpanB_sub io off 16 64 (by omega) (by have := pre.io_noWrap; omega) hb)
  have hsp0 : inAnyRangeSpanB io 16 wr = true := by simpa [BitVec.add_zero] using hwr_span 0 (by omega)
  have hsp16 : inAnyRangeSpanB (io + 16#64) 16 wr = true := by simpa using hwr_span 16 (by omega)
  have hsp32 : inAnyRangeSpanB (io + 32#64) 16 wr = true := by simpa using hwr_span 32 (by omega)
  have hsp48 : inAnyRangeSpanB (io + 48#64) 16 wr = true := by simpa using hwr_span 48 (by omega)
  let regs2 := updateReg regs1 .rax 0#64
  have hregs2_rdx : regs2 .rdx = 1#64 := by
    dsimp only [regs2]; rw [updateReg_ne _ _ (by decide), hregs1 .rdx (by decide) (by decide), hrdx]
  have hregs2_rsi : regs2 .rsi = io := by
    dsimp only [regs2]; rw [updateReg_ne _ _ (by decide), hregs1 .rsi (by decide) (by decide), hrsi]
  let m1 := writeU128 mem0 io (ymms2 .ymm0)
  let m2 := writeU128 m1 (io + 16#64) (ymms2 .ymm1)
  let m3 := writeU128 m2 (io + 32#64) (ymms2 .ymm2)
  let m4 := writeU128 m3 (io + 48#64) (ymms2 .ymm3)
  let regsFin := updateReg regs2 .rax 64#64
  let ymmsFin := vzeroupperFile ymms2
  let stFin : SimdState :=
    { regs := regsFin, ymms := ymmsFin, flags := flagsOfSub 1#64 1#64, mem := m4, pc := 0x13b }
  have htail : execSimd rr wr chacha20SimdBytes 9
      { regs := regs2, ymms := ymms2, flags := flags2, mem := mem0, pc := 0x119 } = some stFin := by
    have hse0 : BitVec.signExtend 64 0x00#8 = 0#64 := rfl
    have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
    have hse10 : BitVec.signExtend 64 0x10#8 = 16#64 := rfl
    have hse20 : BitVec.signExtend 64 0x20#8 = 32#64 := rfl
    have hse30 : BitVec.signExtend 64 0x30#8 = 48#64 := rfl
    have hs1 : stepSimd rr wr chacha20SimdBytes
        { regs := regs2, ymms := ymms2, flags := flags2, mem := mem0, pc := 0x119 } =
        some (.inl { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x11d }) := by
      unfold stepSimd; rw [dec_0x119]; dsimp only; rw [hregs2_rdx, hse1]
    have hs2 : stepSimd rr wr chacha20SimdBytes
        { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x11d } =
        some (.inl { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x11f }) := by
      unfold stepSimd; rw [dec_0x11d]; dsimp only; rfl
    have hs3 : stepSimd rr wr chacha20SimdBytes
        { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := mem0, pc := 0x11f } =
        some (.inl { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := m1, pc := 0x123 }) := by
      unfold stepSimd; rw [dec_0x11f]; dsimp only; rw [hregs2_rsi, hse0]; simp only [BitVec.add_zero, hsp0]; rfl
    have hs4 : stepSimd rr wr chacha20SimdBytes
        { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := m1, pc := 0x123 } =
        some (.inl { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := m2, pc := 0x128 }) := by
      unfold stepSimd; rw [dec_0x123]; dsimp only; rw [hregs2_rsi, hse10]; simp only [hsp16]; rfl
    have hs5 : stepSimd rr wr chacha20SimdBytes
        { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := m2, pc := 0x128 } =
        some (.inl { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := m3, pc := 0x12d }) := by
      unfold stepSimd; rw [dec_0x128]; dsimp only; rw [hregs2_rsi, hse20]; simp only [hsp32]; rfl
    have hs6 : stepSimd rr wr chacha20SimdBytes
        { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := m3, pc := 0x12d } =
        some (.inl { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := m4, pc := 0x132 }) := by
      unfold stepSimd; rw [dec_0x12d]; dsimp only; rw [hregs2_rsi, hse30]; simp only [hsp48]; rfl
    have hs7 : stepSimd rr wr chacha20SimdBytes
        { regs := regs2, ymms := ymms2, flags := flagsOfSub 1#64 1#64, mem := m4, pc := 0x132 } =
        some (.inl { regs := regs2, ymms := ymmsFin, flags := flagsOfSub 1#64 1#64, mem := m4, pc := 0x135 }) := by
      unfold stepSimd; rw [dec_0x132]
    have hs8 : stepSimd rr wr chacha20SimdBytes
        { regs := regs2, ymms := ymmsFin, flags := flagsOfSub 1#64 1#64, mem := m4, pc := 0x135 } =
        some (.inl { regs := regsFin, ymms := ymmsFin, flags := flagsOfSub 1#64 1#64, mem := m4, pc := 0x13a }) := by
      unfold stepSimd; rw [dec_0x135]; rfl
    have hs9 : stepSimd rr wr chacha20SimdBytes
        { regs := regsFin, ymms := ymmsFin, flags := flagsOfSub 1#64 1#64, mem := m4, pc := 0x13a } =
        some (.inr stFin) := by
      unfold stepSimd; rw [dec_0x13a]
    have h8 : execSimdN rr wr chacha20SimdBytes 8
        { regs := regs2, ymms := ymms2, flags := flags2, mem := mem0, pc := 0x119 } =
        some { regs := regsFin, ymms := ymmsFin, flags := flagsOfSub 1#64 1#64, mem := m4, pc := 0x13a } :=
      execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4
        (execN_step hs5 (execN_step hs6 (execN_step hs7 (execN_step hs8 rfl)))))))
    exact execSimdN_then_execSimd rr wr chacha20SimdBytes 8 1 _ _ _ h8 (execSimd_ret hs9)
  have hexec : execSimd rr wr chacha20SimdBytes 355 st0 = some stFin :=
    execSimdN_then_execSimd rr wr chacha20SimdBytes 346 9 _ _ _ h346 htail
  refine ⟨stFin, hexec, ?_, ?_, execSimd_preserves_frame hexec, ?_, ?_⟩
  · dsimp only [stFin, regsFin]; exact updateReg_eq _ _ _
  · dsimp only [stFin, m4, m3, m2, m1]
    have hser := readMemBytes_write4Rows mem0 io (ymms2 .ymm0) (ymms2 .ymm1) (ymms2 .ymm2) (ymms2 .ymm3)
      (by have := pre.io_noWrap; omega)
    dsimp only at hser
    rw [hser, hworked, hinit]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [stFin, regsFin, regs2];
       rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
           hregs1 _ (by decide) (by decide)])
  · intro r; exact vzeroupperFile_extractUpper_zero ymms2 r

/-- **Theorem (`chacha20Simd_invalid_op_fails_closed`)**:
Any invalid opcode (`op ≠ 1 ∧ op ≠ 2`) halts in 6 steps with `rax = -44`, ZERO memory
reads (`rr = []`), ZERO memory writes (`wr = []`, `stFin.mem = mem0`), and exact System V
callee-saved + `rsp` preservation. -/
theorem chacha20Simd_invalid_op_fails_closed
    (regs0 : RegFile) (ymms0 : YmmFile) (flags0 : X86Flags) (mem0 : Mem)
    (hne1 : regs0 .rdx ≠ 1#64) (hne2 : regs0 .rdx ≠ 2#64) :
    let st0 : SimdState := { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 }
    ∃ stFin : SimdState,
      execSimd [] [] chacha20SimdBytes 6 st0 = some stFin ∧
      stFin.regs .rax = 0xffffffffffffffd4#64 ∧
      stFin.mem = mem0 ∧
      sysvCalleeSavedPreserved regs0 stFin.regs := by
  dsimp only
  let st0 : SimdState := { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 }
  have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
  have hse2 : BitVec.signExtend 64 0x02#8 = 2#64 := rfl
  have hse_m44 : BitVec.signExtend 64 0xffffffd4#32 = 0xffffffffffffffd4#64 := rfl
  have hbt1 : branchTarget32 0x00a 0x00000131#32 = 0x13b := rfl
  have hbt2 : branchTarget8 0x141 0x1d#8 = 0x15e := rfl
  let f1 := flagsOfSub (regs0 .rdx) 1#64
  let f2 := flagsOfSub (regs0 .rdx) 2#64
  let stFin : SimdState :=
    { regs := updateReg regs0 .rax 0xffffffffffffffd4#64, ymms := ymms0, flags := f2, mem := mem0, pc := 0x166 }
  have hs1 : stepSimd [] [] chacha20SimdBytes st0 =
      some (.inl { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x004 }) := by
    unfold stepSimd; dsimp only [st0]; rw [dec_0x000]; dsimp only; rw [hse1]
  have hs2 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x004 } =
      some (.inl { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x13b }) := by
    unfold stepSimd; rw [dec_0x004]; dsimp only [evalCond, f1, flagsOfSub]
    simp only [beq_false_of_ne hne1, Bool.not_false, ↓reduceIte, hbt1]
  have hs3 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x13b } =
      some (.inl { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x13f }) := by
    unfold stepSimd; rw [dec_0x13b]; dsimp only; rw [hse2]
  have hs4 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x13f } =
      some (.inl { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x15e }) := by
    unfold stepSimd; rw [dec_0x13f]; dsimp only [evalCond, f2, flagsOfSub]
    simp only [beq_false_of_ne hne2, Bool.not_false, ↓reduceIte, hbt2]
  have hs5 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x15e } =
      some (.inl { regs := updateReg regs0 .rax 0xffffffffffffffd4#64, ymms := ymms0, flags := f2, mem := mem0, pc := 0x165 }) := by
    unfold stepSimd; rw [dec_0x15e]; dsimp only; rw [hse_m44]
  have hs6 : stepSimd [] [] chacha20SimdBytes
      { regs := updateReg regs0 .rax 0xffffffffffffffd4#64, ymms := ymms0, flags := f2, mem := mem0, pc := 0x165 } =
      some (.inr stFin) := by
    unfold stepSimd; rw [dec_0x165]
  have h5 : execSimdN [] [] chacha20SimdBytes 5 st0 =
      some { regs := updateReg regs0 .rax 0xffffffffffffffd4#64, ymms := ymms0, flags := f2, mem := mem0, pc := 0x165 } :=
    execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4 (execN_step hs5 rfl))))
  refine ⟨stFin, execSimdN_then_execSimd [] [] chacha20SimdBytes 5 1 _ _ _ h5 (execSimd_ret hs6),
    ?_, rfl, ?_⟩
  · dsimp only [stFin]; exact updateReg_eq _ _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [stFin]; exact updateReg_ne _ _ (by decide))

/-- **Theorem (`chacha20Simd_bad_len_fails_closed`)**:
For `op = 2` and any out-of-range length `1024 < (regs0 .rcx).toNat` (which covers BOTH
`len > 1024` AND every negative signed 64-bit `int64_t` length!), execution halts in 8 steps
with `rax = -1`, ZERO memory reads/writes (`rr = []`, `wr = []`, `stFin.mem = mem0`), and
exact System V callee-saved + `rsp` preservation. -/
theorem chacha20Simd_bad_len_fails_closed
    (regs0 : RegFile) (ymms0 : YmmFile) (flags0 : X86Flags) (mem0 : Mem)
    (hrdx : regs0 .rdx = 2#64) (hbad : 1024 < (regs0 .rcx).toNat) :
    let st0 : SimdState := { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 }
    ∃ stFin : SimdState,
      execSimd [] [] chacha20SimdBytes 8 st0 = some stFin ∧
      stFin.regs .rax = 0xffffffffffffffff#64 ∧
      stFin.mem = mem0 ∧
      sysvCalleeSavedPreserved regs0 stFin.regs := by
  dsimp only
  let st0 : SimdState := { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 }
  have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
  have hse2 : BitVec.signExtend 64 0x02#8 = 2#64 := rfl
  have hse400 : BitVec.signExtend 64 0x00000400#32 = 1024#64 := rfl
  have hse_m1 : BitVec.signExtend 64 0xffffffff#32 = 0xffffffffffffffff#64 := rfl
  have hbt1 : branchTarget32 0x00a 0x00000131#32 = 0x13b := rfl
  have hbt_ja : branchTarget8 0x14a 0x1c#8 = 0x166 := rfl
  let f1 := flagsOfSub 2#64 1#64
  let f2 := flagsOfSub 2#64 2#64
  let f3 := flagsOfSub (regs0 .rcx) 1024#64
  have hja : evalCond .ugt f3 = true := by
    dsimp only [evalCond, f3, flagsOfSub]
    have hne : regs0 .rcx ≠ 1024#64 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hnotlt : ¬((regs0 .rcx).toNat < (1024#64 : BitVec 64).toNat) := by simp; omega
    rw [beq_false_of_ne hne, decide_eq_false hnotlt]; rfl
  let stFin : SimdState :=
    { regs := updateReg regs0 .rax 0xffffffffffffffff#64, ymms := ymms0, flags := f3, mem := mem0, pc := 0x16e }
  have hs1 : stepSimd [] [] chacha20SimdBytes st0 =
      some (.inl { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x004 }) := by
    unfold stepSimd; dsimp only [st0]; rw [dec_0x000]; dsimp only; rw [hrdx, hse1]
  have hs2 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x004 } =
      some (.inl { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x13b }) := by
    unfold stepSimd; rw [dec_0x004]; dsimp only; rfl
  have hs3 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x13b } =
      some (.inl { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x13f }) := by
    unfold stepSimd; rw [dec_0x13b]; dsimp only; rw [hrdx, hse2]
  have hs4 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x13f } =
      some (.inl { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x141 }) := by
    unfold stepSimd; rw [dec_0x13f]; dsimp only; rfl
  have hs5 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x141 } =
      some (.inl { regs := regs0, ymms := ymms0, flags := f3, mem := mem0, pc := 0x148 }) := by
    unfold stepSimd; rw [dec_0x141]; dsimp only; rw [hse400]
  have hs6 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f3, mem := mem0, pc := 0x148 } =
      some (.inl { regs := regs0, ymms := ymms0, flags := f3, mem := mem0, pc := 0x166 }) := by
    unfold stepSimd; rw [dec_0x148]; dsimp only; rw [hja, hbt_ja]; rfl
  have hs7 : stepSimd [] [] chacha20SimdBytes
      { regs := regs0, ymms := ymms0, flags := f3, mem := mem0, pc := 0x166 } =
      some (.inl { regs := updateReg regs0 .rax 0xffffffffffffffff#64, ymms := ymms0, flags := f3, mem := mem0, pc := 0x16d }) := by
    unfold stepSimd; rw [dec_0x166]; dsimp only; rw [hse_m1]
  have hs8 : stepSimd [] [] chacha20SimdBytes
      { regs := updateReg regs0 .rax 0xffffffffffffffff#64, ymms := ymms0, flags := f3, mem := mem0, pc := 0x16d } =
      some (.inr stFin) := by
    unfold stepSimd; rw [dec_0x16d]
  have h7 : execSimdN [] [] chacha20SimdBytes 7 st0 =
      some { regs := updateReg regs0 .rax 0xffffffffffffffff#64, ymms := ymms0, flags := f3, mem := mem0, pc := 0x16d } :=
    execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4
      (execN_step hs5 (execN_step hs6 (execN_step hs7 rfl))))))
  refine ⟨stFin, execSimdN_then_execSimd [] [] chacha20SimdBytes 7 1 _ _ _ h7 (execSimd_ret hs8),
    ?_, rfl, ?_⟩
  · dsimp only [stFin]; exact updateReg_eq _ _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [stFin]; exact updateReg_ne _ _ (by decide))

/-! ### `op = 2` (RFC 8439 §2.4 ChaCha20 XOR Stream) Helpers & Universal Proof -/

private theorem readMemBytesAux_len (m : Mem) (base : BitVec 64) (off len : Nat) :
    (readMemBytesAux m base off len).length = len := by
  induction len generalizing off with
  | zero => rfl
  | succ k ih => simp [readMemBytesAux, ih]

private theorem readMemBytes_len (m : Mem) (base : BitVec 64) (len : Nat) :
    (readMemBytes m base len).length = len :=
  readMemBytesAux_len m base 0 len

private theorem readMemBytesAux_take (m : Mem) (base : BitVec 64) (off k n : Nat) (h : k ≤ n) :
    (readMemBytesAux m base off n).take k = readMemBytesAux m base off k := by
  induction k generalizing off n with
  | zero => simp [readMemBytesAux]
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [readMemBytesAux, List.take_succ_cons]
      congr 1
      exact ih (off + 1) n' (by omega)

private theorem readMemBytes_take (m : Mem) (base : BitVec 64) (k n : Nat) (h : k ≤ n) :
    (readMemBytes m base n).take k = readMemBytes m base k :=
  readMemBytesAux_take m base 0 k n h

private theorem readMemBytes_split (m : Mem) (base : BitVec 64) (a b : Nat) :
    readMemBytes m base (a + b) = readMemBytes m base a ++ readMemBytes m (base + BitVec.ofNat 64 a) b := by
  unfold readMemBytes
  rw [readMemBytesAux_split, Nat.zero_add]
  congr 1
  have := readMemBytesAux_shift_base m base a 0 b
  simpa only [Nat.add_zero] using this

private theorem xorByteLists_append (a1 a2 b1 b2 : List Nat) (hlen : a1.length = b1.length) :
    xorByteLists (a1 ++ a2) (b1 ++ b2) = xorByteLists a1 b1 ++ xorByteLists a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, xorByteLists]
      congr 1
      exact ih ys (by simpa using hlen)

private theorem xorByteLists_take_right (xs ys : List Nat) :
    xorByteLists xs (ys.take xs.length) = xorByteLists xs ys := by
  induction xs generalizing ys with
  | nil => simp [xorByteLists]
  | cons x xs ih =>
    cases ys with
    | nil => simp [xorByteLists]
    | cons y ys =>
      simp only [List.length_cons, List.take_succ_cons, xorByteLists]
      congr 1
      exact ih ys

private theorem chacha20Block_len_local (key : List Nat) (ctr : Nat) (nonce : List Nat) :
    (chacha20Block key ctr nonce).length = 64 := by
  unfold chacha20Block chachaSerialize writeLe32
  rfl

private theorem chacha20Keystream_split64 (key : List Nat) (ctr : Nat) (nonce : List Nat)
    (n : Nat) (hn : 64 ≤ n) :
    chacha20Keystream key ctr nonce n =
      chacha20Block key ctr nonce ++ chacha20Keystream key (ctr + 1) nonce (n - 64) := by
  unfold chacha20Keystream
  dsimp only
  have hdiv : (n + 63) / 64 = ((n - 64) + 63) / 64 + 1 := by omega
  rw [hdiv, chacha20KeystreamAux.eq_def]
  dsimp only
  rw [List.take_append, chacha20Block_len_local]
  rw [List.take_of_length_le (by rw [chacha20Block_len_local]; omega)]

private theorem chacha20Xor_split64 (key : List Nat) (ctr : Nat) (nonce msg1 msg2 : List Nat)
    (h1 : msg1.length = 64) :
    chacha20Xor key ctr nonce (msg1 ++ msg2) =
      xorByteLists msg1 (chacha20Block key ctr nonce) ++ chacha20Xor key (ctr + 1) nonce msg2 := by
  unfold chacha20Xor
  rw [List.length_append, h1]
  have hks := chacha20Keystream_split64 key ctr nonce (64 + msg2.length) (by omega)
  have hsub : 64 + msg2.length - 64 = msg2.length := by omega
  rw [hks, hsub]
  exact xorByteLists_append msg1 msg2 _ _ (by rw [h1, chacha20Block_len_local])

private theorem chacha20Xor_lt64 (key : List Nat) (ctr : Nat) (nonce msg : List Nat)
    (h1 : 1 ≤ msg.length) (h2 : msg.length ≤ 64) :
    chacha20Xor key ctr nonce msg =
      xorByteLists msg ((chacha20Block key ctr nonce).take msg.length) := by
  unfold chacha20Xor chacha20Keystream
  dsimp only
  have hdiv : (msg.length + 63) / 64 = 1 := by omega
  rw [hdiv]
  have hks1 : chacha20KeystreamAux key nonce ctr 1 = chacha20Block key ctr nonce := by
    simp [chacha20KeystreamAux]
  rw [hks1]

private theorem xorByteLists_writeLe32 (a b : BitVec 32) :
    writeLe32 (a ^^^ b).toNat = xorByteLists (writeLe32 a.toNat) (writeLe32 b.toNat) := by
  have hbyte : ∀ s : Nat,
      ((a ^^^ b).toNat >>> s) % 256 = (((a.toNat >>> s) % 256) % 256) ^^^ (((b.toNat >>> s) % 256) % 256) := by
    intro s
    have h256 : (256 : Nat) = 2 ^ 8 := rfl
    apply Nat.eq_of_testBit_eq; intro i
    simp only [h256, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftRight,
      BitVec.testBit_toNat, BitVec.getLsbD_xor]
    by_cases hi : i < 8 <;> simp [hi]
  simp only [writeLe32, xorByteLists]
  exact congrArg (fun x => x :: _) (hbyte 0) |>.trans <|
    congrArg (_ :: ·) (congrArg (fun x => x :: _) (hbyte 8) |>.trans <|
      congrArg (_ :: ·) (congrArg (fun x => x :: _) (hbyte 16) |>.trans <|
        congrArg (_ :: ·) (congrArg (fun x => [x]) (hbyte 24))))

private theorem writeLe32_readU32 (m : Mem) (addr : BitVec 64) :
    writeLe32 (readU32 m addr).toNat = readMemBytes m addr 4 := by
  unfold readU32
  rw [readU32_toNat_eq_bytes]
  have h0 : (m addr).toNat < 256 := (m addr).toBitVec.isLt
  have h1 : (m (addr + 1#64)).toNat < 256 := (m (addr + 1#64)).toBitVec.isLt
  have h2 : (m (addr + 2#64)).toNat < 256 := (m (addr + 2#64)).toBitVec.isLt
  have h3 : (m (addr + 3#64)).toNat < 256 := (m (addr + 3#64)).toBitVec.isLt
  have ha1 : BitVec.ofNat 64 (0 + 1) = 1#64 := rfl
  have ha2 : BitVec.ofNat 64 (0 + 1 + 1) = 2#64 := rfl
  have ha3 : BitVec.ofNat 64 (0 + 1 + 1 + 1) = 3#64 := rfl
  simp only [writeLe32, readMemBytes, readMemBytesAux, BitVec.add_zero, ha1, ha2, ha3,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h8  : (2 : Nat) ^ 8  = 256 := rfl
  have h16 : (2 : Nat) ^ 16 = 65536 := rfl
  have h24 : (2 : Nat) ^ 24 = 16777216 := rfl
  rw [h8, h16, h24]
  refine congrArg (· :: _) (by omega) |>.trans (congrArg (_ :: ·) (
    congrArg (· :: _) (by omega) |>.trans (congrArg (_ :: ·) (
      congrArg (· :: _) (by omega) |>.trans (congrArg (_ :: ·) (
        congrArg (fun x => [x]) (by omega)))))))

private theorem readMemBytes_writeU128_xor (m0 m : Mem) (src dst : BitVec 64) (v : Ymm)
    (hdst_noWrap : dst.toNat + 16 ≤ 2 ^ 64)
    (hsrc_noWrap : src.toNat + 16 ≤ 2 ^ 64) :
    readMemBytes (writeU128 m dst (xmmXor128 (readU128 m0 src) v)) dst 16 =
      xorByteLists (readMemBytes m0 src 16)
        (writeLe32 (getDword v 0).toNat ++ writeLe32 (getDword v 1).toNat ++
         writeLe32 (getDword v 2).toNat ++ writeLe32 (getDword v 3).toNat) := by
  rw [readMemBytes_writeU128 m dst _ hdst_noWrap]
  have hx0 : getDword (xmmXor128 (readU128 m0 src) v) 0 = getDword (readU128 m0 src) 0 ^^^ getDword v 0 := by
    unfold xmmXor128; exact getDword_xmmOfDwords_0 _ _ _ _
  have hx1 : getDword (xmmXor128 (readU128 m0 src) v) 1 = getDword (readU128 m0 src) 1 ^^^ getDword v 1 := by
    unfold xmmXor128; exact getDword_xmmOfDwords_1 _ _ _ _
  have hx2 : getDword (xmmXor128 (readU128 m0 src) v) 2 = getDword (readU128 m0 src) 2 ^^^ getDword v 2 := by
    unfold xmmXor128; exact getDword_xmmOfDwords_2 _ _ _ _
  have hx3 : getDword (xmmXor128 (readU128 m0 src) v) 3 = getDword (readU128 m0 src) 3 ^^^ getDword v 3 := by
    unfold xmmXor128; exact getDword_xmmOfDwords_3 _ _ _ _
  rw [hx0, hx1, hx2, hx3]
  simp only [readU128, getDword_xmmOfDwords_0, getDword_xmmOfDwords_1,
    getDword_xmmOfDwords_2, getDword_xmmOfDwords_3]
  rw [xorByteLists_writeLe32, xorByteLists_writeLe32, xorByteLists_writeLe32, xorByteLists_writeLe32]
  rw [writeLe32_readU32, writeLe32_readU32, writeLe32_readU32, writeLe32_readU32]
  have h16 : (16 : Nat) = 4 + (4 + (4 + 4)) := rfl
  have hadd : ∀ a b : Nat, (src + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = src + BitVec.ofNat 64 (a + b) := by
    intro a b; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [h16, readMemBytes_split, readMemBytes_split, readMemBytes_split]
  simp only [hadd]
  have hwl : ∀ w, (writeLe32 w).length = 4 := fun _ => rfl
  simp only [List.append_assoc]
  rw [xorByteLists_append _ _ _ _ (by rw [readMemBytes_len, hwl])]
  rw [xorByteLists_append _ _ _ _ (by rw [readMemBytes_len, hwl])]
  rw [xorByteLists_append _ _ _ _ (by rw [readMemBytes_len, hwl])]

/-- Storing 4 XORed XMM rows (`vmovdqu xmm8, [src+off]; vpxor xmmK, xmm8, xmmK; vmovdqu [dst+off], xmmK`)
produces exact `xorByteLists (readMemBytes mem src 64) (chachaSerialize (stateOfRows r0 r1 r2 r3))`. -/
private theorem readMemBytes_write4Rows_xor (m : Mem) (src dst : BitVec 64) (r0 r1 r2 r3 : Ymm)
    (hsrc_noWrap : src.toNat + 64 ≤ 2 ^ 64)
    (hdst_noWrap : dst.toNat + 64 ≤ 2 ^ 64) :
    let m1 := writeU128 m  dst          (xmmXor128 (readU128 m  src)          r0)
    let m2 := writeU128 m1 (dst + 16#64) (xmmXor128 (readU128 m  (src + 16#64)) r1)
    let m3 := writeU128 m2 (dst + 32#64) (xmmXor128 (readU128 m  (src + 32#64)) r2)
    let m4 := writeU128 m3 (dst + 48#64) (xmmXor128 (readU128 m  (src + 48#64)) r3)
    readMemBytes m4 dst 64 = xorByteLists (readMemBytes m src 64) (chachaSerialize (stateOfRows r0 r1 r2 r3)) := by
  dsimp only
  let v0 := xmmXor128 (readU128 m src) r0
  let v1 := xmmXor128 (readU128 m (src + 16#64)) r1
  let v2 := xmmXor128 (readU128 m (src + 32#64)) r2
  let v3 := xmmXor128 (readU128 m (src + 48#64)) r3
  let m1 := writeU128 m  dst           v0
  let m2 := writeU128 m1 (dst + 16#64) v1
  let m3 := writeU128 m2 (dst + 32#64) v2
  let m4 := writeU128 m3 (dst + 48#64) v3
  have hne : ∀ (a b : Nat), a < 64 → b < 64 → a ≠ b →
      dst + BitVec.ofNat 64 a ≠ dst + BitVec.ofNat 64 b := by
    intro a b ha hb hab heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn; omega
  have haddD : ∀ (i j : Nat), (dst + BitVec.ofNat 64 i) + BitVec.ofNat 64 j = dst + BitVec.ofNat 64 (i + j) := by
    intro i j; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have haddS : ∀ (i j : Nat), (src + BitVec.ofNat 64 i) + BitVec.ofNat 64 j = src + BitVec.ofNat 64 (i + j) := by
    intro i j; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  change readMemBytes m4 dst 64 = _
  have hl16 : ∀ r : Ymm,
      (writeLe32 (getDword r 0).toNat ++ writeLe32 (getDword r 1).toNat ++
       writeLe32 (getDword r 2).toNat ++ writeLe32 (getDword r 3).toNat).length = 16 := fun _ => rfl
  have hsplit64 : ∀ (mm : Mem) (base : BitVec 64), base.toNat + 64 ≤ 2 ^ 64 →
      readMemBytes mm base 64 =
      readMemBytes mm base 16 ++ readMemBytes mm (base + 16#64) 16 ++
      readMemBytes mm (base + 32#64) 16 ++ readMemBytes mm (base + 48#64) 16 := by
    intro mm base hnw
    have haddB : ∀ (i j : Nat), (base + BitVec.ofNat 64 i) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
      intro i j; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h1 := readMemBytes_split mm base 16 48
    have h2 := readMemBytes_split mm (base + 16#64) 16 32
    have h3 := readMemBytes_split mm (base + 32#64) 16 16
    rw [haddB 16 16] at h2; rw [haddB 32 16] at h3
    change readMemBytes mm base (16 + 48) = _
    rw [h1]
    change _ ++ readMemBytes mm (base + 16#64) (16 + 32) = _
    rw [h2]
    change _ ++ (_ ++ readMemBytes mm (base + 32#64) (16 + 16)) = _
    rw [h3]
    simp only [List.append_assoc]
  rw [hsplit64 m src hsrc_noWrap, hsplit64 m4 dst hdst_noWrap]
  have hp3 : readMemBytes m4 (dst + 48#64) 16 =
      xorByteLists (readMemBytes m (src + 48#64) 16)
        (writeLe32 (getDword r3 0).toNat ++ writeLe32 (getDword r3 1).toNat ++
         writeLe32 (getDword r3 2).toNat ++ writeLe32 (getDword r3 3).toNat) :=
    readMemBytes_writeU128_xor m m3 (src + 48#64) (dst + 48#64) r3
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
  have hp2 : readMemBytes m4 (dst + 32#64) 16 =
      xorByteLists (readMemBytes m (src + 32#64) 16)
        (writeLe32 (getDword r2 0).toNat ++ writeLe32 (getDword r2 1).toNat ++
         writeLe32 (getDword r2 2).toNat ++ writeLe32 (getDword r2 3).toNat) := by
    have heq : readMemBytes m4 (dst + 32#64) 16 = readMemBytes m3 (dst + 32#64) 16 := by
      unfold readMemBytes; apply readMemBytesAux_eq_of_mem_eq; intro k hk
      simp only [Nat.zero_add, haddD]
      exact writeU128_preserves_outside m3 (dst + 48#64) _ v3 (fun j hj => by
        rw [haddD]; exact hne (32 + k) (48 + j) (by omega) (by omega) (by omega))
    rw [heq]
    exact readMemBytes_writeU128_xor m m2 (src + 32#64) (dst + 32#64) r2
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
  have hp1 : readMemBytes m4 (dst + 16#64) 16 =
      xorByteLists (readMemBytes m (src + 16#64) 16)
        (writeLe32 (getDword r1 0).toNat ++ writeLe32 (getDword r1 1).toNat ++
         writeLe32 (getDword r1 2).toNat ++ writeLe32 (getDword r1 3).toNat) := by
    have heq : readMemBytes m4 (dst + 16#64) 16 = readMemBytes m2 (dst + 16#64) 16 := by
      unfold readMemBytes; apply readMemBytesAux_eq_of_mem_eq; intro k hk
      simp only [Nat.zero_add, haddD]
      dsimp only [m4]
      rw [writeU128_preserves_outside m3 (dst + 48#64) _ v3 (fun j hj => by
            rw [haddD]; exact hne (16 + k) (48 + j) (by omega) (by omega) (by omega))]
      dsimp only [m3]
      rw [writeU128_preserves_outside m2 (dst + 32#64) _ v2 (fun j hj => by
            rw [haddD]; exact hne (16 + k) (32 + j) (by omega) (by omega) (by omega))]
    rw [heq]
    exact readMemBytes_writeU128_xor m m1 (src + 16#64) (dst + 16#64) r1
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
  have hp0 : readMemBytes m4 dst 16 =
      xorByteLists (readMemBytes m src 16)
        (writeLe32 (getDword r0 0).toNat ++ writeLe32 (getDword r0 1).toNat ++
         writeLe32 (getDword r0 2).toNat ++ writeLe32 (getDword r0 3).toNat) := by
    have heq : readMemBytes m4 dst 16 = readMemBytes m1 dst 16 := by
      unfold readMemBytes; apply readMemBytesAux_eq_of_mem_eq; intro k hk
      simp only [Nat.zero_add]
      dsimp only [m4]
      rw [writeU128_preserves_outside m3 (dst + 48#64) _ v3 (fun j hj => by
            rw [haddD]; exact hne k (48 + j) (by omega) (by omega) (by omega))]
      dsimp only [m3]
      rw [writeU128_preserves_outside m2 (dst + 32#64) _ v2 (fun j hj => by
            rw [haddD]; exact hne k (32 + j) (by omega) (by omega) (by omega))]
      dsimp only [m2]
      rw [writeU128_preserves_outside m1 (dst + 16#64) _ v1 (fun j hj => by
            rw [haddD]; exact hne k (16 + j) (by omega) (by omega) (by omega))]
    rw [heq]
    exact readMemBytes_writeU128_xor m m src dst r0 (by omega) (by omega)
  rw [hp0, hp1, hp2, hp3]
  let k0 := writeLe32 (getDword r0 0).toNat ++ writeLe32 (getDword r0 1).toNat ++
            writeLe32 (getDword r0 2).toNat ++ writeLe32 (getDword r0 3).toNat
  let k1 := writeLe32 (getDword r1 0).toNat ++ writeLe32 (getDword r1 1).toNat ++
            writeLe32 (getDword r1 2).toNat ++ writeLe32 (getDword r1 3).toNat
  let k2 := writeLe32 (getDword r2 0).toNat ++ writeLe32 (getDword r2 1).toNat ++
            writeLe32 (getDword r2 2).toNat ++ writeLe32 (getDword r2 3).toNat
  let k3 := writeLe32 (getDword r3 0).toNat ++ writeLe32 (getDword r3 1).toNat ++
            writeLe32 (getDword r3 2).toNat ++ writeLe32 (getDword r3 3).toNat
  have hser : chachaSerialize (stateOfRows r0 r1 r2 r3) = ((k0 ++ k1) ++ k2) ++ k3 := by
    simp only [chachaSerialize, stateOfRows, k0, k1, k2, k3, List.append_assoc]
  rw [hser]
  have h3a : (readMemBytes m src 16 ++ readMemBytes m (src + 16#64) 16 ++ readMemBytes m (src + 32#64) 16).length =
      ((k0 ++ k1) ++ k2).length := by
    simp only [List.length_append, readMemBytes_len, k0, k1, k2, hl16]
  have h2a : (readMemBytes m src 16 ++ readMemBytes m (src + 16#64) 16).length = (k0 ++ k1).length := by
    simp only [List.length_append, readMemBytes_len, k0, k1, hl16]
  have h1a : (readMemBytes m src 16).length = k0.length := by
    simp only [readMemBytes_len, k0, hl16]
  rw [xorByteLists_append _ _ _ _ h3a, xorByteLists_append _ _ _ _ h2a, xorByteLists_append _ _ _ _ h1a]

/-- Exact byte-tail XOR loop (`.L_tail_loop`, `0x1ec..0x209`, 9 instructions per byte) for `1 ≤ k < 64`. -/
private theorem tailLoop_exec (rr wr : List MemRange) (k : Nat) (hk1 : 1 ≤ k) (hk64 : k < 64)
    (src ks dst : BitVec 64)
    (hsrc_noWrap : src.toNat + k ≤ 2 ^ 64)
    (hks_noWrap : ks.toNat + k ≤ 2 ^ 64)
    (hdst_noWrap : dst.toNat + k ≤ 2 ^ 64)
    (hdisj_src : dst.toNat + k ≤ src.toNat ∨ src.toNat + k ≤ dst.toNat)
    (hdisj_ks  : dst.toNat + k ≤ ks.toNat  ∨ ks.toNat + k ≤ dst.toNat)
    (hrr_src : ∀ j, j < k → inAnyRangeSpanB (src + BitVec.ofNat 64 j) 1 rr = true)
    (hrr_ks  : ∀ j, j < k → inAnyRangeSpanB (ks  + BitVec.ofNat 64 j) 1 rr = true)
    (hwr_dst : ∀ j, j < k → inAnyRangeSpanB (dst + BitVec.ofNat 64 j) 1 wr = true)
    (regs : RegFile) (ymms : YmmFile) (flags : X86Flags) (mem : Mem)
    (hrdi : regs .rdi = ks) (hrsi : regs .rsi = src)
    (hr9 : regs .r9 = dst) (hr8 : regs .r8 = BitVec.ofNat 64 k) :
    ∃ regs' flags' mem',
      execSimdN rr wr chacha20SimdBytes (9 * k)
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x1ec } =
      some { regs := regs', ymms := ymms, flags := flags', mem := mem', pc := 0x20b } ∧
      readMemBytes mem' dst k = xorByteLists (readMemBytes mem src k) (readMemBytes mem ks k) ∧
      (∀ a : BitVec 64, (∀ j, j < k → a ≠ dst + BitVec.ofNat 64 j) → mem' a = mem a) ∧
      (∀ r : Gpr, r ≠ .rax → r ≠ .r11 → r ≠ .rdi → r ≠ .rsi → r ≠ .r9 → r ≠ .r8 → regs' r = regs r) := by
  induction k generalizing src ks dst regs flags mem with
  | zero => omega
  | succ k' ih =>
    have hsp_ks0 : inAnyRangeSpanB ks 1 rr = true := by simpa [BitVec.add_zero] using hrr_ks 0 (by omega)
    have hsp_src0 : inAnyRangeSpanB src 1 rr = true := by simpa [BitVec.add_zero] using hrr_src 0 (by omega)
    have hsp_dst0 : inAnyRangeSpanB dst 1 wr = true := by simpa [BitVec.add_zero] using hwr_dst 0 (by omega)
    let bKs : UInt8 := mem ks
    let bSrc : UInt8 := mem src
    let vKs : BitVec 64 := BitVec.zeroExtend 64 bKs.toBitVec
    let vSrc : BitVec 64 := BitVec.zeroExtend 64 bSrc.toBitVec
    let vXor32 : BitVec 32 := BitVec.extractLsb' 0 32 vKs ^^^ BitVec.extractLsb' 0 32 vSrc
    let vXor : BitVec 64 := BitVec.zeroExtend 64 vXor32
    let bXor : UInt8 := UInt8.ofBitVec (BitVec.extractLsb' 0 8 vXor)
    have hbXor_toNat : bXor.toNat = (bSrc.toNat % 256) ^^^ (bKs.toNat % 256) := by
      have h1 : bXor.toNat = (BitVec.extractLsb' 0 8 vXor).toNat := rfl
      have hS : bSrc.toNat % 256 = bSrc.toNat := Nat.mod_eq_of_lt bSrc.toBitVec.isLt
      have hK : bKs.toNat % 256 = bKs.toNat := Nat.mod_eq_of_lt bKs.toBitVec.isLt
      rw [h1, hS, hK]
      apply Nat.eq_of_testBit_eq; intro i
      rw [BitVec.testBit_toNat, Nat.testBit_xor]
      simp only [vXor, vXor32, vKs, vSrc, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
        BitVec.getLsbD_xor, Nat.zero_add]
      by_cases hi : i < 8
      · simp only [hi, show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and,
          UInt8.toNat, BitVec.testBit_toNat, Bool.xor_comm]
      · simp only [hi, decide_false, Bool.false_and]
        have hge : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hltS : Nat.testBit bSrc.toNat i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bSrc.toBitVec.isLt hge)
        have hltK : Nat.testBit bKs.toNat i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bKs.toBitVec.isLt hge)
        rw [hltS, hltK]; rfl
    let r1 := updateReg regs .rax vKs
    let r2 := updateReg r1   .r11 vSrc
    let r3 := updateReg r2   .rax vXor
    let r4 := updateReg r3   .rdi (ks + 1#64)
    let r5 := updateReg r4   .rsi (src + 1#64)
    let r6 := updateReg r5   .r9  (dst + 1#64)
    let r7 := updateReg r6   .r8  (BitVec.ofNat 64 k')
    let m1 := writeU8 mem dst bXor
    let fl1 := flagsOfSub (BitVec.ofNat 64 (k' + 1)) 1#64
    have hse1 : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
    have hsub : BitVec.ofNat 64 (k' + 1) - 1#64 = BitVec.ofNat 64 k' := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hzf : (BitVec.ofNat 64 (k' + 1) == 1#64) = decide (k' = 0) := by
      cases hk0 : decide (k' = 0)
      · have hne : k' ≠ 0 := of_decide_eq_false hk0
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; simp at this; omega
      · have hz : k' = 0 := of_decide_eq_true hk0; subst hz; rfl
    have hbt : branchTarget8 0x20b 0xe1#8 = 0x1ec := rfl
    have h9 : execSimdN rr wr chacha20SimdBytes 9
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x1ec } =
        some { regs := r7, ymms := ymms, flags := fl1, mem := m1,
               pc := if k' = 0 then 0x20b else 0x1ec } := by
      have hs1 : stepSimd rr wr chacha20SimdBytes
          { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x1ec } =
          some (.inl { regs := r1, ymms := ymms, flags := flags, mem := mem, pc := 0x1ef }) := by
        unfold stepSimd; rw [dec_0x1ec]; dsimp only; rw [hrdi]; simp only [hsp_ks0]; rfl
      have hs2 : stepSimd rr wr chacha20SimdBytes
          { regs := r1, ymms := ymms, flags := flags, mem := mem, pc := 0x1ef } =
          some (.inl { regs := r2, ymms := ymms, flags := flags, mem := mem, pc := 0x1f3 }) := by
        unfold stepSimd; rw [dec_0x1ef]; dsimp only [r1]
        rw [updateReg_ne _ _ (by decide), hrsi]; simp only [hsp_src0]; rfl
      have hs3 : stepSimd rr wr chacha20SimdBytes
          { regs := r2, ymms := ymms, flags := flags, mem := mem, pc := 0x1f3 } =
          some (.inl { regs := r3, ymms := ymms, flags := flagsOfXor32 vXor32, mem := mem, pc := 0x1f6 }) := by
        unfold stepSimd; rw [dec_0x1f3]; dsimp only [r2, r1]
        rw [updateReg_eq, updateReg_ne _ _ (by decide), updateReg_eq]
      have hs4 : stepSimd rr wr chacha20SimdBytes
          { regs := r3, ymms := ymms, flags := flagsOfXor32 vXor32, mem := mem, pc := 0x1f6 } =
          some (.inl { regs := r3, ymms := ymms, flags := flagsOfXor32 vXor32, mem := m1, pc := 0x1f9 }) := by
        unfold stepSimd; rw [dec_0x1f6]; dsimp only [r3, r2, r1]
        rw [updateReg_eq, updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            updateReg_ne _ _ (by decide), hr9]
        simp only [hsp_dst0]; rfl
      have hs5 : stepSimd rr wr chacha20SimdBytes
          { regs := r3, ymms := ymms, flags := flagsOfXor32 vXor32, mem := m1, pc := 0x1f9 } =
          some (.inl { regs := r4, ymms := ymms, flags := flagsOfAdd64 ks 1#64, mem := m1, pc := 0x1fd }) := by
        unfold stepSimd; rw [dec_0x1f9]; dsimp only; rw [hse1]; dsimp only [r3, r2, r1]
        rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrdi]
      have hs6 : stepSimd rr wr chacha20SimdBytes
          { regs := r4, ymms := ymms, flags := flagsOfAdd64 ks 1#64, mem := m1, pc := 0x1fd } =
          some (.inl { regs := r5, ymms := ymms, flags := flagsOfAdd64 src 1#64, mem := m1, pc := 0x201 }) := by
        unfold stepSimd; rw [dec_0x1fd]; dsimp only; rw [hse1]; dsimp only [r4, r3, r2, r1]
        rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            updateReg_ne _ _ (by decide), hrsi]
      have hs7 : stepSimd rr wr chacha20SimdBytes
          { regs := r5, ymms := ymms, flags := flagsOfAdd64 src 1#64, mem := m1, pc := 0x201 } =
          some (.inl { regs := r6, ymms := ymms, flags := flagsOfAdd64 dst 1#64, mem := m1, pc := 0x205 }) := by
        unfold stepSimd; rw [dec_0x201]; dsimp only; rw [hse1]; dsimp only [r5, r4, r3, r2, r1]
        rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hr9]
      have hs8 : stepSimd rr wr chacha20SimdBytes
          { regs := r6, ymms := ymms, flags := flagsOfAdd64 dst 1#64, mem := m1, pc := 0x205 } =
          some (.inl { regs := r7, ymms := ymms, flags := fl1, mem := m1, pc := 0x209 }) := by
        unfold stepSimd; rw [dec_0x205]; dsimp only; rw [hse1]; dsimp only [r6, r5, r4, r3, r2, r1]
        rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hr8]
        dsimp only [r7, fl1]; rw [hsub]
      have hs9 : stepSimd rr wr chacha20SimdBytes
          { regs := r7, ymms := ymms, flags := fl1, mem := m1, pc := 0x209 } =
          some (.inl { regs := r7, ymms := ymms, flags := fl1, mem := m1,
                       pc := if k' = 0 then 0x20b else 0x1ec }) := by
        unfold stepSimd; rw [dec_0x209]; dsimp only [evalCond, fl1, flagsOfSub]
        congr 3; simp only [hzf, hbt]; by_cases h0 : k' = 0 <;> simp [h0]
      exact execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4
        (execN_step hs5 (execN_step hs6 (execN_step hs7 (execN_step hs8 (execN_step hs9 rfl))))))))
    have hr7_pres : ∀ r : Gpr, r ≠ .rax → r ≠ .r11 → r ≠ .rdi → r ≠ .rsi → r ≠ .r9 → r ≠ .r8 → r7 r = regs r := by
      intro r h1 h2 h3 h4 h5 h6
      dsimp only [r7, r6, r5, r4, r3, r2, r1]
      rw [updateReg_ne _ _ h6, updateReg_ne _ _ h5, updateReg_ne _ _ h4, updateReg_ne _ _ h3,
          updateReg_ne _ _ h1, updateReg_ne _ _ h2, updateReg_ne _ _ h1]
    cases k' with
    | zero =>
      simp only [↓reduceIte] at h9
      refine ⟨r7, fl1, m1, h9, ?_, ?_, hr7_pres⟩
      · simp only [readMemBytes, readMemBytesAux, xorByteLists, BitVec.add_zero, m1, writeU8,
          beq_self_eq_true, Bool.cond_true, hbXor_toNat]
        rfl
      · intro a ha
        have hne0 : a ≠ dst := by simpa [BitVec.add_zero] using ha 0 (by omega)
        simp [m1, writeU8, beq_false_of_ne hne0]
    | succ k'' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at h9
      have hshift : ∀ (base : BitVec 64) (j : Nat),
          (base + 1#64) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by
        intro base j; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have htn1 : ∀ (base : BitVec 64), base.toNat + 1 < 2 ^ 64 → (base + 1#64).toNat = base.toNat + 1 := by
        intro base hb; simp [BitVec.toNat_add]; omega
      have hsrc1 : (src + 1#64).toNat = src.toNat + 1 := htn1 src (by omega)
      have hks1  : (ks + 1#64).toNat  = ks.toNat + 1  := htn1 ks (by omega)
      have hdst1 : (dst + 1#64).toNat = dst.toNat + 1 := htn1 dst (by omega)
      rcases ih (by omega) (by omega) (src + 1#64) (ks + 1#64) (dst + 1#64)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j hj => by rw [hshift]; exact hrr_src (j + 1) (by omega))
        (fun j hj => by rw [hshift]; exact hrr_ks (j + 1) (by omega))
        (fun j hj => by rw [hshift]; exact hwr_dst (j + 1) (by omega))
        r7 fl1 m1
        (by dsimp only [r7, r6, r5, r4]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq])
        (by dsimp only [r7, r6, r5]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq])
        (by dsimp only [r7, r6]; rw [updateReg_ne _ _ (by decide), updateReg_eq])
        (by dsimp only [r7]; exact updateReg_eq _ _ _) with
        ⟨regs', flags', mem', hrec, hread, hpres, hregs'⟩
      have hstep_tot : 9 * (k'' + 1 + 1) = 9 + 9 * (k'' + 1) := by omega
      rw [hstep_tot]
      refine ⟨regs', flags', mem', execSimdN_append rr wr chacha20SimdBytes 9 (9 * (k'' + 1)) _ _ _ h9 hrec,
        ?_, ?_, ?_⟩
      · have hsplit1 : ∀ (m : Mem) (b : BitVec 64),
            readMemBytes m b (k'' + 1 + 1) = [(m b).toNat] ++ readMemBytes m (b + 1#64) (k'' + 1) := by
          intro m b
          have h := readMemBytes_split m b 1 (k'' + 1)
          have h1 : 1 + (k'' + 1) = k'' + 1 + 1 := by omega
          rw [h1] at h; rw [h]
          simp [readMemBytes, readMemBytesAux, BitVec.add_zero]
        rw [hsplit1 mem' dst, hsplit1 mem src, hsplit1 mem ks]
        have hd0 : mem' dst = bXor := by
          rw [hpres dst (fun j hj heq => by
            have htn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hdst1] at htn; omega)]
          simp [m1, writeU8]
        have hsrc_eq : readMemBytes m1 (src + 1#64) (k'' + 1) = readMemBytes mem (src + 1#64) (k'' + 1) := by
          unfold readMemBytes; apply readMemBytesAux_eq_of_mem_eq; intro j hj
          simp only [Nat.zero_add, hshift]
          have hne : src + BitVec.ofNat 64 (j + 1) ≠ dst := by
            intro heq; have htn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn; omega
          simp [m1, writeU8, beq_false_of_ne hne]
        have hks_eq : readMemBytes m1 (ks + 1#64) (k'' + 1) = readMemBytes mem (ks + 1#64) (k'' + 1) := by
          unfold readMemBytes; apply readMemBytesAux_eq_of_mem_eq; intro j hj
          simp only [Nat.zero_add, hshift]
          have hne : ks + BitVec.ofNat 64 (j + 1) ≠ dst := by
            intro heq; have htn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn; omega
          simp [m1, writeU8, beq_false_of_ne hne]
        rw [hd0, hread, hsrc_eq, hks_eq]
        simp only [List.singleton_append, xorByteLists, hbXor_toNat]
        rfl
      · intro a ha
        rw [hpres a (fun j hj => by rw [hshift]; exact ha (j + 1) (by omega))]
        have hne0 : a ≠ dst := by simpa [BitVec.add_zero] using ha 0 (by omega)
        simp [m1, writeU8, beq_false_of_ne hne0]
      · intro r h1 h2 h3 h4 h5 h6
        rw [hregs' r h1 h2 h3 h4 h5 h6, hr7_pres r h1 h2 h3 h4 h5 h6]

/-- Strong-induction block loop for `op = 2` starting at `pc = 0x055` with `1 ≤ rem`,
`pos + rem = len ≤ 1024`, handling all full 64-byte SIMD blocks (with modular 32-bit
counter increment `vpaddd xmm7, xmm7, [1,0,0,0]`) and any `< 64`-byte stack-scratch tail. -/
private theorem op2BlockLoop_exec
    (ctx io rsp0 : BitVec 64) (pre : ChaCha20AbiPre ctx io rsp0)
    (key nonce : List Nat) (len : Nat) (hlen : len ≤ 1024)
    (n0 n1 n2 : BitVec 32)
    (rem : Nat) :
    ∀ (pos blk ctr : Nat) (regs : RegFile) (ymms : YmmFile) (flags : X86Flags) (mem : Mem),
    1 ≤ rem → pos + rem = len →
    regs .rdx = 2#64 →
    regs .rcx = BitVec.ofNat 64 len →
    regs .rsi = io + BitVec.ofNat 64 pos →
    regs .r9  = (io + 1024#64) + BitVec.ofNat 64 pos →
    regs .r8  = BitVec.ofNat 64 rem →
    regs .rsp = rsp0 →
    stateOfRows (ymms .ymm4) (ymms .ymm5) (ymms .ymm6) (ymms .ymm7) =
      chachaInitState key (ctr + blk) nonce →
    ymms .ymm7 = xmmOfDwords (BitVec.ofNat 32 (ctr + blk)) n0 n1 n2 →
    let rr : List MemRange := [(io, BitVec.ofNat 64 len), (rsp0 - 64#64, 64#64)]
    let wr : List MemRange := [((io + 1024#64) + BitVec.ofNat 64 pos, BitVec.ofNat 64 rem), (rsp0 - 64#64, 64#64)]
    ∃ fuel stFin,
      execSimd rr wr chacha20SimdBytes fuel
        { regs := regs, ymms := ymms, flags := flags, mem := mem, pc := 0x055 } = some stFin ∧
      stFin.regs .rax = BitVec.ofNat 64 len ∧
      readMemBytes stFin.mem ((io + 1024#64) + BitVec.ofNat 64 pos) rem =
        chacha20Xor key (ctr + blk) nonce (readMemBytes mem (io + BitVec.ofNat 64 pos) rem) ∧
      sysvCalleeSavedPreserved regs stFin.regs ∧
      (∀ r : YmmReg, BitVec.extractLsb' 128 128 (stFin.ymms r) = 0#128) := by
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pos blk ctr regs ymms flags mem hrem1 hsum hrdx hrcx hrsi hr9 hr8 hrsp hst_init hymm7
    dsimp only
    let rr : List MemRange := [(io, BitVec.ofNat 64 len), (rsp0 - 64#64, 64#64)]
    let wr : List MemRange := [((io + 1024#64) + BitVec.ofNat 64 pos, BitVec.ofNat 64 rem), (rsp0 - 64#64, 64#64)]
    let srcPtr := io + BitVec.ofNat 64 pos
    let dstPtr := (io + 1024#64) + BitVec.ofNat 64 pos
    -- Run `.L_block_core` (329 steps) -> pc = 0x119
    rcases blockCore_exec rr wr regs ymms flags mem with ⟨ymms1, flags1, hcore, hworked, hymms1_pres⟩
    let regs1 := updateReg regs .rax 0#64
    have h1_rdx : regs1 .rdx = 2#64 := by dsimp only [regs1]; rw [updateReg_ne _ _ (by decide), hrdx]
    have h1_rcx : regs1 .rcx = BitVec.ofNat 64 len := by dsimp only [regs1]; rw [updateReg_ne _ _ (by decide), hrcx]
    have h1_rsi : regs1 .rsi = srcPtr := by dsimp only [regs1]; rw [updateReg_ne _ _ (by decide), hrsi]
    have h1_r9  : regs1 .r9  = dstPtr := by dsimp only [regs1]; rw [updateReg_ne _ _ (by decide), hr9]
    have h1_r8  : regs1 .r8  = BitVec.ofNat 64 rem := by dsimp only [regs1]; rw [updateReg_ne _ _ (by decide), hr8]
    have h1_rsp : regs1 .rsp = rsp0 := by dsimp only [regs1]; rw [updateReg_ne _ _ (by decide), hrsp]
    have h1_sysv : sysvCalleeSavedPreserved regs regs1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact updateReg_ne _ _ (by decide)
    -- `0x119`: cmp rdx, 1; `0x11d`: jne 0x171; `0x171`: cmp r8, 64; `0x175`: jb 0x1d2
    have hse1  : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
    have hse40 : BitVec.signExtend 64 0x40#8 = 64#64 := rfl
    have hbt_op2 : branchTarget8 0x11f 0x52#8 = 0x171 := rfl
    have hbt_jb  : branchTarget8 0x177 0x5b#8 = 0x1d2 := rfl
    let fl_cmp := flagsOfSub (BitVec.ofNat 64 rem) 64#64
    have hcf : fl_cmp.cf = decide (rem < 64) := by
      dsimp only [fl_cmp, flagsOfSub]
      have h1 : (BitVec.ofNat 64 rem).toNat = rem := Nat.mod_eq_of_lt (by omega)
      have h2 : (64#64 : BitVec 64).toNat = 64 := rfl
      rw [h1, h2]
    have hdisp : execSimdN rr wr chacha20SimdBytes 4
        { regs := regs1, ymms := ymms1, flags := flags1, mem := mem, pc := 0x119 } =
        some { regs := regs1, ymms := ymms1, flags := fl_cmp, mem := mem,
               pc := if rem < 64 then 0x1d2 else 0x177 } := by
      have hs1 : stepSimd rr wr chacha20SimdBytes
          { regs := regs1, ymms := ymms1, flags := flags1, mem := mem, pc := 0x119 } =
          some (.inl { regs := regs1, ymms := ymms1, flags := flagsOfSub 2#64 1#64, mem := mem, pc := 0x11d }) := by
        unfold stepSimd; rw [dec_0x119]; dsimp only; rw [h1_rdx, hse1]
      have hs2 : stepSimd rr wr chacha20SimdBytes
          { regs := regs1, ymms := ymms1, flags := flagsOfSub 2#64 1#64, mem := mem, pc := 0x11d } =
          some (.inl { regs := regs1, ymms := ymms1, flags := flagsOfSub 2#64 1#64, mem := mem, pc := 0x171 }) := by
        unfold stepSimd; rw [dec_0x11d]; dsimp only; rfl
      have hs3 : stepSimd rr wr chacha20SimdBytes
          { regs := regs1, ymms := ymms1, flags := flagsOfSub 2#64 1#64, mem := mem, pc := 0x171 } =
          some (.inl { regs := regs1, ymms := ymms1, flags := fl_cmp, mem := mem, pc := 0x175 }) := by
        unfold stepSimd; rw [dec_0x171]; dsimp only; rw [h1_r8, hse40]
      have hs4 : stepSimd rr wr chacha20SimdBytes
          { regs := regs1, ymms := ymms1, flags := fl_cmp, mem := mem, pc := 0x175 } =
          some (.inl { regs := regs1, ymms := ymms1, flags := fl_cmp, mem := mem,
                       pc := if rem < 64 then 0x1d2 else 0x177 }) := by
        unfold stepSimd; rw [dec_0x175]; dsimp only [evalCond]
        apply congrArg Option.some; apply congrArg Sum.inl
        simp only [SimdState.mk.injEq]
        refine ⟨trivial, trivial, trivial, trivial, ?_⟩
        simp only [hcf, hbt_jb]; by_cases hlt : rem < 64 <;> simp [hlt]
      exact execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4 rfl)))
    have h333 := execSimdN_append rr wr chacha20SimdBytes 329 4 _ _ _ hcore hdisp
    have hdst_tn : dstPtr.toNat = io.toNat + 1024 + pos := by
      dsimp only [dstPtr]; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; have := pre.io_noWrap; omega
    have hsrc_tn : srcPtr.toNat = io.toNat + pos := by
      dsimp only [srcPtr]; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; have := pre.io_noWrap; omega
    have hblk_ser : chachaSerialize (stateOfRows (ymms1 .ymm0) (ymms1 .ymm1) (ymms1 .ymm2) (ymms1 .ymm3)) =
        chacha20Block key (ctr + blk) nonce := by
      rw [hworked, hst_init]; rfl
    by_cases hlt64 : rem < 64
    · -- Branch B: `1 ≤ rem < 64` (stack scratch + byte tail loop)
      simp only [hlt64, ↓reduceIte] at h333
      let stkBase := rsp0 - 64#64
      have hstk_tn : stkBase.toNat = rsp0.toNat - 64 := by
        dsimp only [stkBase]; rw [BitVec.toNat_sub]; have := pre.stack_ge; simp; omega
      have hstk_add : stkBase + 64#64 = rsp0 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hstk_tn]; have := pre.stack_ge; have := rsp0.isLt; simp; omega
      have hstk_wr : ∀ off, off + 16 ≤ 64 → inAnyRangeSpanB (stkBase + BitVec.ofNat 64 off) 16 wr = true :=
        fun off hb => inAnyRangeSpanB_mem (by simp [wr, stkBase])
          (inRangeSpanB_sub stkBase off 16 64 (by omega) (by have := rsp0.isLt; omega) hb)
      have hsp_s0  : inAnyRangeSpanB stkBase 16 wr = true := by simpa [BitVec.add_zero] using hstk_wr 0 (by omega)
      have hsp_s16 : inAnyRangeSpanB (stkBase + 16#64) 16 wr = true := by simpa using hstk_wr 16 (by omega)
      have hsp_s32 : inAnyRangeSpanB (stkBase + 32#64) 16 wr = true := by simpa using hstk_wr 32 (by omega)
      have hsp_s48 : inAnyRangeSpanB (stkBase + 48#64) 16 wr = true := by simpa using hstk_wr 48 (by omega)
      let r_sp := updateReg regs1 .rsp stkBase
      let r_di := updateReg r_sp  .rdi stkBase
      let ms1 := writeU128 mem stkBase (ymms1 .ymm0)
      let ms2 := writeU128 ms1 (stkBase + 16#64) (ymms1 .ymm1)
      let ms3 := writeU128 ms2 (stkBase + 32#64) (ymms1 .ymm2)
      let ms4 := writeU128 ms3 (stkBase + 48#64) (ymms1 .ymm3)
      have hstk_setup : execSimdN rr wr chacha20SimdBytes 6
          { regs := regs1, ymms := ymms1, flags := fl_cmp, mem := mem, pc := 0x1d2 } =
          some { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := ms4, pc := 0x1ec } := by
        have hse0  : BitVec.signExtend 64 0x00#8 = 0#64  := rfl
        have hse10 : BitVec.signExtend 64 0x10#8 = 16#64 := rfl
        have hse20 : BitVec.signExtend 64 0x20#8 = 32#64 := rfl
        have hse30 : BitVec.signExtend 64 0x30#8 = 48#64 := rfl
        have hr_di_rdi : r_di .rdi = stkBase := updateReg_eq _ _ _
        have hs1 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := ymms1, flags := fl_cmp, mem := mem, pc := 0x1d2 } =
            some (.inl { regs := r_sp, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := mem, pc := 0x1d6 }) := by
          unfold stepSimd; rw [dec_0x1d2]; dsimp only; rw [h1_rsp, hse40]
        have hs2 : stepSimd rr wr chacha20SimdBytes
            { regs := r_sp, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := mem, pc := 0x1d6 } =
            some (.inl { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := mem, pc := 0x1d9 }) := by
          unfold stepSimd; rw [dec_0x1d6]; dsimp only [r_sp]; rw [updateReg_eq]
        have hs3 : stepSimd rr wr chacha20SimdBytes
            { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := mem, pc := 0x1d9 } =
            some (.inl { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := ms1, pc := 0x1dd }) := by
          unfold stepSimd; rw [dec_0x1d9]; dsimp only; rw [hr_di_rdi, hse0]; simp only [BitVec.add_zero, hsp_s0]; rfl
        have hs4 : stepSimd rr wr chacha20SimdBytes
            { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := ms1, pc := 0x1dd } =
            some (.inl { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := ms2, pc := 0x1e2 }) := by
          unfold stepSimd; rw [dec_0x1dd]; dsimp only; rw [hr_di_rdi, hse10]; simp only [hsp_s16]; rfl
        have hs5 : stepSimd rr wr chacha20SimdBytes
            { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := ms2, pc := 0x1e2 } =
            some (.inl { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := ms3, pc := 0x1e7 }) := by
          unfold stepSimd; rw [dec_0x1e2]; dsimp only; rw [hr_di_rdi, hse20]; simp only [hsp_s32]; rfl
        have hs6 : stepSimd rr wr chacha20SimdBytes
            { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := ms3, pc := 0x1e7 } =
            some (.inl { regs := r_di, ymms := ymms1, flags := flagsOfSub rsp0 64#64, mem := ms4, pc := 0x1ec }) := by
          unfold stepSimd; rw [dec_0x1e7]; dsimp only; rw [hr_di_rdi, hse30]; simp only [hsp_s48]; rfl
        exact execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4 (execN_step hs5 (execN_step hs6 rfl)))))
      have hsrc_add : ∀ j, j < rem → srcPtr + BitVec.ofNat 64 j = io + BitVec.ofNat 64 (pos + j) := by
        intro j hj; apply BitVec.eq_of_toNat_eq; simp [srcPtr, BitVec.toNat_add, BitVec.toNat_ofNat]; have := pre.io_noWrap; omega
      rcases tailLoop_exec rr wr rem hrem1 hlt64 srcPtr stkBase dstPtr
        (by have := pre.io_noWrap; omega)
        (by have := rsp0.isLt; omega)
        (by have := pre.io_noWrap; omega)
        (by omega)
        (by have := pre.io_stk_disj; omega)
        (fun j hj => by
          rw [hsrc_add j hj]
          exact inAnyRangeSpanB_mem (by simp [rr])
            (inRangeSpanB_sub io (pos + j) 1 len (by omega) (by have := pre.io_noWrap; omega) (by omega)))
        (fun j hj => inAnyRangeSpanB_mem (by simp [rr, stkBase])
          (inRangeSpanB_sub stkBase j 1 64 (by omega) (by have := rsp0.isLt; omega) (by omega)))
        (fun j hj => inAnyRangeSpanB_mem (by simp [wr, dstPtr])
          (inRangeSpanB_sub dstPtr j 1 rem (by omega) (by have := pre.io_noWrap; omega) (by omega)))
        r_di ymms1 (flagsOfSub rsp0 64#64) ms4
        (updateReg_eq _ _ _)
        (by dsimp only [r_di, r_sp]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), h1_rsi])
        (by dsimp only [r_di, r_sp]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), h1_r9])
        (by dsimp only [r_di, r_sp]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), h1_r8]) with
        ⟨regs_t, flags_t, mem_t, htail, hread_t, _, hregs_t⟩
      -- Epilogue: `0x20b`: add rsp, 64; `0x20f`: vzeroupper; `0x212`: mov rax, rcx; `0x215`: ret
      have hrt_rsp : regs_t .rsp = stkBase := by
        rw [hregs_t .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [r_di, r_sp]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
      have hrt_rcx : regs_t .rcx = BitVec.ofNat 64 len := by
        rw [hregs_t .rcx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [r_di, r_sp]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), h1_rcx]
      let r_sp2 := updateReg regs_t .rsp rsp0
      let r_fin := updateReg r_sp2  .rax (BitVec.ofNat 64 len)
      let y_fin := vzeroupperFile ymms1
      let stFin : SimdState :=
        { regs := r_fin, ymms := y_fin, flags := flagsOfAdd64 stkBase 64#64, mem := mem_t, pc := 0x216 }
      have hepi : execSimd rr wr chacha20SimdBytes 4
          { regs := regs_t, ymms := ymms1, flags := flags_t, mem := mem_t, pc := 0x20b } = some stFin := by
        have hs1 : stepSimd rr wr chacha20SimdBytes
            { regs := regs_t, ymms := ymms1, flags := flags_t, mem := mem_t, pc := 0x20b } =
            some (.inl { regs := r_sp2, ymms := ymms1, flags := flagsOfAdd64 stkBase 64#64, mem := mem_t, pc := 0x20f }) := by
          unfold stepSimd; rw [dec_0x20b]; dsimp only; rw [hrt_rsp, hse40, hstk_add]
        have hs2 : stepSimd rr wr chacha20SimdBytes
            { regs := r_sp2, ymms := ymms1, flags := flagsOfAdd64 stkBase 64#64, mem := mem_t, pc := 0x20f } =
            some (.inl { regs := r_sp2, ymms := y_fin, flags := flagsOfAdd64 stkBase 64#64, mem := mem_t, pc := 0x212 }) := by
          unfold stepSimd; rw [dec_0x20f]
        have hs3 : stepSimd rr wr chacha20SimdBytes
            { regs := r_sp2, ymms := y_fin, flags := flagsOfAdd64 stkBase 64#64, mem := mem_t, pc := 0x212 } =
            some (.inl { regs := r_fin, ymms := y_fin, flags := flagsOfAdd64 stkBase 64#64, mem := mem_t, pc := 0x215 }) := by
          unfold stepSimd; rw [dec_0x212]; dsimp only [r_sp2]; rw [updateReg_ne _ _ (by decide), hrt_rcx]
        have hs4 : stepSimd rr wr chacha20SimdBytes
            { regs := r_fin, ymms := y_fin, flags := flagsOfAdd64 stkBase 64#64, mem := mem_t, pc := 0x215 } =
            some (.inr stFin) := by
          unfold stepSimd; rw [dec_0x215]
        exact execSimdN_then_execSimd rr wr chacha20SimdBytes 3 1 _ _ _
          (execN_step hs1 (execN_step hs2 (execN_step hs3 rfl))) (execSimd_ret hs4)
      have hpre_epi := execSimdN_append rr wr chacha20SimdBytes 339 (9 * rem) _ _ _
        (execSimdN_append rr wr chacha20SimdBytes 333 6 _ _ _ h333 hstk_setup) htail
      refine ⟨339 + 9 * rem + 4, stFin,
        execSimdN_then_execSimd rr wr chacha20SimdBytes (339 + 9 * rem) 4 _ _ _ hpre_epi hepi,
        by dsimp only [stFin, r_fin]; exact updateReg_eq _ _ _, ?_, ?_, fun r => vzeroupperFile_extractUpper_zero ymms1 r⟩
      · -- Output equals `chacha20Xor key (ctr + blk) nonce (readMemBytes mem srcPtr rem)`
        dsimp only [stFin]
        rw [hread_t]
        have hms4_src : readMemBytes ms4 srcPtr rem = readMemBytes mem srcPtr rem := by
          unfold readMemBytes; apply readMemBytesAux_eq_of_mem_eq; intro j hj
          simp only [Nat.zero_add]
          have hdisj : ∀ (off k : Nat), off + 16 ≤ 64 → k < 16 →
              srcPtr + BitVec.ofNat 64 j ≠ (stkBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 k := by
            intro off k hoff hk heq
            have htn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrc_tn, hstk_tn] at htn
            have := pre.io_noWrap; have := pre.io_stk_disj; have := pre.stack_ge; have := rsp0.isLt; omega
          dsimp only [ms4]
          rw [writeU128_preserves_outside ms3 (stkBase + 48#64) _ _ (fun k hk => hdisj 48 k (by omega) hk)]
          dsimp only [ms3]
          rw [writeU128_preserves_outside ms2 (stkBase + 32#64) _ _ (fun k hk => hdisj 32 k (by omega) hk)]
          dsimp only [ms2]
          rw [writeU128_preserves_outside ms1 (stkBase + 16#64) _ _ (fun k hk => hdisj 16 k (by omega) hk)]
          dsimp only [ms1]
          rw [writeU128_preserves_outside mem stkBase _ _ (fun k hk => by
            simpa [BitVec.add_zero] using hdisj 0 k (by omega) hk)]
        have hms4_ks : readMemBytes ms4 stkBase rem = (chacha20Block key (ctr + blk) nonce).take rem := by
          rw [← readMemBytes_take ms4 stkBase rem 64 (by omega)]
          have h4 := readMemBytes_write4Rows mem stkBase (ymms1 .ymm0) (ymms1 .ymm1) (ymms1 .ymm2) (ymms1 .ymm3)
            (by have := rsp0.isLt; omega)
          dsimp only at h4
          rw [h4, hblk_ser]
        rw [hms4_src, hms4_ks]
        have hxor := chacha20Xor_lt64 key (ctr + blk) nonce (readMemBytes mem srcPtr rem)
          (by rw [readMemBytes_len]; omega) (by rw [readMemBytes_len]; omega)
        rw [readMemBytes_len] at hxor
        exact hxor.symm
      · -- SysV callee-saved + rsp preservation
        have hcs : ∀ r : Gpr, r ≠ .rax → r ≠ .r11 → r ≠ .rdi → r ≠ .rsi → r ≠ .r9 → r ≠ .r8 → r ≠ .rsp →
            r_fin r = regs r := by
          intro r h1 h2 h3 h4 h5 h6 h7
          dsimp only [r_fin, r_sp2]
          rw [updateReg_ne _ _ h1, updateReg_ne _ _ h7, hregs_t r h1 h2 h3 h4 h5 h6]
          dsimp only [r_di, r_sp, regs1]
          rw [updateReg_ne _ _ h3, updateReg_ne _ _ h7, updateReg_ne _ _ h1]
        refine ⟨hcs .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hcs .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hcs .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hcs .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hcs .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hcs .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                ?_⟩
        dsimp only [stFin, r_fin, r_sp2]
        rw [updateReg_ne _ _ (by decide), updateReg_eq, hrsp]
    · -- Branch A: `64 ≤ rem` (full 64-byte SIMD XOR block)
      have hge64 : 64 ≤ rem := by omega
      simp only [hlt64, ↓reduceIte] at h333
      have hsrc_sp : ∀ off, off + 16 ≤ 64 → inAnyRangeSpanB (srcPtr + BitVec.ofNat 64 off) 16 rr = true := by
        intro off hb
        have heq : srcPtr + BitVec.ofNat 64 off = io + BitVec.ofNat 64 (pos + off) := by
          apply BitVec.eq_of_toNat_eq; simp [srcPtr, BitVec.toNat_add, BitVec.toNat_ofNat]; have := pre.io_noWrap; omega
        rw [heq]
        exact inAnyRangeSpanB_mem (by simp [rr])
          (inRangeSpanB_sub io (pos + off) 16 len (by omega) (by have := pre.io_noWrap; omega) (by omega))
      have hdst_sp : ∀ off, off + 16 ≤ 64 → inAnyRangeSpanB (dstPtr + BitVec.ofNat 64 off) 16 wr = true :=
        fun off hb => inAnyRangeSpanB_mem (by simp [wr, dstPtr])
          (inRangeSpanB_sub dstPtr off 16 rem (by omega) (by have := pre.io_noWrap; omega) (by omega))
      have hsr0  : inAnyRangeSpanB srcPtr 16 rr = true := by simpa [BitVec.add_zero] using hsrc_sp 0 (by omega)
      have hsr16 : inAnyRangeSpanB (srcPtr + 16#64) 16 rr = true := by simpa using hsrc_sp 16 (by omega)
      have hsr32 : inAnyRangeSpanB (srcPtr + 32#64) 16 rr = true := by simpa using hsrc_sp 32 (by omega)
      have hsr48 : inAnyRangeSpanB (srcPtr + 48#64) 16 rr = true := by simpa using hsrc_sp 48 (by omega)
      have hdw0  : inAnyRangeSpanB dstPtr 16 wr = true := by simpa [BitVec.add_zero] using hdst_sp 0 (by omega)
      have hdw16 : inAnyRangeSpanB (dstPtr + 16#64) 16 wr = true := by simpa using hdst_sp 16 (by omega)
      have hdw32 : inAnyRangeSpanB (dstPtr + 32#64) 16 wr = true := by simpa using hdst_sp 32 (by omega)
      have hdw48 : inAnyRangeSpanB (dstPtr + 48#64) 16 wr = true := by simpa using hdst_sp 48 (by omega)
      -- Disjointness: writing `dstPtr + [0..64)` never modifies `srcPtr + [0..64)` since `dstPtr = srcPtr + 1024`
      have hdisj_byte : ∀ (aOff bOff i j : Nat), aOff + 16 ≤ 64 → bOff + 16 ≤ 64 → i < 16 → j < 16 →
          (srcPtr + BitVec.ofNat 64 aOff) + BitVec.ofNat 64 i ≠
          (dstPtr + BitVec.ofNat 64 bOff) + BitVec.ofNat 64 j := by
        intro aOff bOff i j ha hb hi hj heq
        have htn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrc_tn, hdst_tn] at htn
        have := pre.io_noWrap; omega
      have hread_pres : ∀ (m : Mem) (aOff bOff : Nat) (v : Ymm), aOff + 16 ≤ 64 → bOff + 16 ≤ 64 →
          readU128 (writeU128 m (dstPtr + BitVec.ofNat 64 bOff) v) (srcPtr + BitVec.ofNat 64 aOff) =
          readU128 m (srcPtr + BitVec.ofNat 64 aOff) := by
        intro m aOff bOff v ha hb
        have hru : ∀ k, k < 16 →
            writeU128 m (dstPtr + BitVec.ofNat 64 bOff) v ((srcPtr + BitVec.ofNat 64 aOff) + BitVec.ofNat 64 k) =
            m ((srcPtr + BitVec.ofNat 64 aOff) + BitVec.ofNat 64 k) :=
          fun k hk => writeU128_preserves_outside m (dstPtr + BitVec.ofNat 64 bOff) _ v
            (fun j hj => hdisj_byte aOff bOff k j ha hb hk hj)
        have hru32 : ∀ d, d + 4 ≤ 16 →
            readU32 (writeU128 m (dstPtr + BitVec.ofNat 64 bOff) v) ((srcPtr + BitVec.ofNat 64 aOff) + BitVec.ofNat 64 d) =
            readU32 m ((srcPtr + BitVec.ofNat 64 aOff) + BitVec.ofNat 64 d) := by
          intro d hd
          have hadd : ∀ i, ((srcPtr + BitVec.ofNat 64 aOff) + BitVec.ofNat 64 d) + BitVec.ofNat 64 i =
              (srcPtr + BitVec.ofNat 64 aOff) + BitVec.ofNat 64 (d + i) := by
            intro i; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, hsrc_tn]; have := pre.io_noWrap; omega
          unfold readU32
          have h0 := hru d (by omega)
          have h1 := hru (d + 1) (by omega); rw [← hadd 1] at h1
          have h2 := hru (d + 2) (by omega); rw [← hadd 2] at h2
          have h3 := hru (d + 3) (by omega); rw [← hadd 3] at h3
          rw [h0, h1, h2, h3]
        unfold readU128
        have h0 := hru32 0 (by omega); simp only [BitVec.add_zero] at h0
        rw [h0, hru32 4 (by omega), hru32 8 (by omega), hru32 12 (by omega)]
      let v0 := xmmXor128 (readU128 mem srcPtr) (ymms1 .ymm0)
      let v1 := xmmXor128 (readU128 mem (srcPtr + 16#64)) (ymms1 .ymm1)
      let v2 := xmmXor128 (readU128 mem (srcPtr + 32#64)) (ymms1 .ymm2)
      let v3 := xmmXor128 (readU128 mem (srcPtr + 48#64)) (ymms1 .ymm3)
      let mx1 := writeU128 mem dstPtr v0
      let mx2 := writeU128 mx1 (dstPtr + 16#64) v1
      let mx3 := writeU128 mx2 (dstPtr + 32#64) v2
      let mx4 := writeU128 mx3 (dstPtr + 48#64) v3
      let yx1  := updateYmm ymms1 .ymm8 (readU128 mem srcPtr)
      let yx2  := updateYmm yx1   .ymm0 v0
      let yx3  := updateYmm yx2   .ymm8 (readU128 mem (srcPtr + 16#64))
      let yx4  := updateYmm yx3   .ymm1 v1
      let yx5  := updateYmm yx4   .ymm8 (readU128 mem (srcPtr + 32#64))
      let yx6  := updateYmm yx5   .ymm2 v2
      let yx7  := updateYmm yx6   .ymm8 (readU128 mem (srcPtr + 48#64))
      let yx8  := updateYmm yx7   .ymm3 v3
      have hxor12 : execSimdN rr wr chacha20SimdBytes 12
          { regs := regs1, ymms := ymms1, flags := fl_cmp, mem := mem, pc := 0x177 } =
          some { regs := regs1, ymms := yx8, flags := fl_cmp, mem := mx4, pc := 0x1b1 } := by
        have hse0  : BitVec.signExtend 64 0x00#8 = 0#64  := rfl
        have hse10 : BitVec.signExtend 64 0x10#8 = 16#64 := rfl
        have hse20 : BitVec.signExtend 64 0x20#8 = 32#64 := rfl
        have hse30 : BitVec.signExtend 64 0x30#8 = 48#64 := rfl
        have hrm1 : readU128 mx1 (srcPtr + 16#64) = readU128 mem (srcPtr + 16#64) := by
          simpa [BitVec.add_zero] using hread_pres mem 16 0 v0 (by omega) (by omega)
        have hrm2 : readU128 mx2 (srcPtr + 32#64) = readU128 mem (srcPtr + 32#64) := by
          rw [hread_pres mx1 32 16 v1 (by omega) (by omega)]
          simpa [BitVec.add_zero] using hread_pres mem 32 0 v0 (by omega) (by omega)
        have hrm3 : readU128 mx3 (srcPtr + 48#64) = readU128 mem (srcPtr + 48#64) := by
          rw [hread_pres mx2 48 32 v2 (by omega) (by omega),
              hread_pres mx1 48 16 v1 (by omega) (by omega)]
          simpa [BitVec.add_zero] using hread_pres mem 48 0 v0 (by omega) (by omega)
        have hyx2_0 : yx2 .ymm0 = v0 := updateYmm_eq _ _ _
        have hyx4_1 : yx4 .ymm1 = v1 := updateYmm_eq _ _ _
        have hyx6_2 : yx6 .ymm2 = v2 := updateYmm_eq _ _ _
        have hyx8_3 : yx8 .ymm3 = v3 := updateYmm_eq _ _ _
        have hs1 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := ymms1, flags := fl_cmp, mem := mem, pc := 0x177 } =
            some (.inl { regs := regs1, ymms := yx1, flags := fl_cmp, mem := mem, pc := 0x17b }) := by
          unfold stepSimd; rw [dec_0x177]; dsimp only; rw [h1_rsi, hse0]; simp only [BitVec.add_zero, hsr0]; rfl
        have hs2 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx1, flags := fl_cmp, mem := mem, pc := 0x17b } =
            some (.inl { regs := regs1, ymms := yx2, flags := fl_cmp, mem := mem, pc := 0x17f }) := by
          unfold stepSimd; rw [dec_0x17b]; dsimp only [yx1]
          rw [updateYmm_eq, updateYmm_ne _ _ (by decide)]
        have hs3 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx2, flags := fl_cmp, mem := mem, pc := 0x17f } =
            some (.inl { regs := regs1, ymms := yx2, flags := fl_cmp, mem := mx1, pc := 0x184 }) := by
          unfold stepSimd; rw [dec_0x17f]; dsimp only; rw [h1_r9, hse0]; simp only [BitVec.add_zero, hdw0]
          rw [hyx2_0]; rfl
        have hs4 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx2, flags := fl_cmp, mem := mx1, pc := 0x184 } =
            some (.inl { regs := regs1, ymms := yx3, flags := fl_cmp, mem := mx1, pc := 0x189 }) := by
          unfold stepSimd; rw [dec_0x184]; dsimp only; rw [h1_rsi, hse10]; simp only [hsr16, hrm1]; rfl
        have hs5 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx3, flags := fl_cmp, mem := mx1, pc := 0x189 } =
            some (.inl { regs := regs1, ymms := yx4, flags := fl_cmp, mem := mx1, pc := 0x18d }) := by
          unfold stepSimd; rw [dec_0x189]; dsimp only [yx3, yx2, yx1]
          rw [updateYmm_eq, updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide)]
        have hs6 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx4, flags := fl_cmp, mem := mx1, pc := 0x18d } =
            some (.inl { regs := regs1, ymms := yx4, flags := fl_cmp, mem := mx2, pc := 0x193 }) := by
          unfold stepSimd; rw [dec_0x18d]; dsimp only; rw [h1_r9, hse10]; simp only [hdw16]
          rw [hyx4_1]; rfl
        have hs7 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx4, flags := fl_cmp, mem := mx2, pc := 0x193 } =
            some (.inl { regs := regs1, ymms := yx5, flags := fl_cmp, mem := mx2, pc := 0x198 }) := by
          unfold stepSimd; rw [dec_0x193]; dsimp only; rw [h1_rsi, hse20]; simp only [hsr32, hrm2]; rfl
        have hs8 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx5, flags := fl_cmp, mem := mx2, pc := 0x198 } =
            some (.inl { regs := regs1, ymms := yx6, flags := fl_cmp, mem := mx2, pc := 0x19c }) := by
          unfold stepSimd; rw [dec_0x198]; dsimp only [yx5, yx4, yx3, yx2, yx1]
          rw [updateYmm_eq, updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide)]
        have hs9 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx6, flags := fl_cmp, mem := mx2, pc := 0x19c } =
            some (.inl { regs := regs1, ymms := yx6, flags := fl_cmp, mem := mx3, pc := 0x1a2 }) := by
          unfold stepSimd; rw [dec_0x19c]; dsimp only; rw [h1_r9, hse20]; simp only [hdw32]
          rw [hyx6_2]; rfl
        have hs10 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx6, flags := fl_cmp, mem := mx3, pc := 0x1a2 } =
            some (.inl { regs := regs1, ymms := yx7, flags := fl_cmp, mem := mx3, pc := 0x1a7 }) := by
          unfold stepSimd; rw [dec_0x1a2]; dsimp only; rw [h1_rsi, hse30]; simp only [hsr48, hrm3]; rfl
        have hs11 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx7, flags := fl_cmp, mem := mx3, pc := 0x1a7 } =
            some (.inl { regs := regs1, ymms := yx8, flags := fl_cmp, mem := mx3, pc := 0x1ab }) := by
          unfold stepSimd; rw [dec_0x1a7]; dsimp only [yx7, yx6, yx5, yx4, yx3, yx2, yx1]
          rw [updateYmm_eq, updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide)]
        have hs12 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx8, flags := fl_cmp, mem := mx3, pc := 0x1ab } =
            some (.inl { regs := regs1, ymms := yx8, flags := fl_cmp, mem := mx4, pc := 0x1b1 }) := by
          unfold stepSimd; rw [dec_0x1ab]; dsimp only; rw [h1_r9, hse30]; simp only [hdw48]
          rw [hyx8_3]; rfl
        exact execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4
          (execN_step hs5 (execN_step hs6 (execN_step hs7 (execN_step hs8
            (execN_step hs9 (execN_step hs10 (execN_step hs11 (execN_step hs12 rfl)))))))))))
      -- Advance pointers & decrement rem: `0x1b1..0x1bd` (4 steps)
      have hsrc_next : srcPtr + 64#64 = io + BitVec.ofNat 64 (pos + 64) := by
        apply BitVec.eq_of_toNat_eq; simp [srcPtr, BitVec.toNat_add, BitVec.toNat_ofNat]; have := pre.io_noWrap; omega
      have hdst_next : dstPtr + 64#64 = (io + 1024#64) + BitVec.ofNat 64 (pos + 64) := by
        apply BitVec.eq_of_toNat_eq; simp [dstPtr, BitVec.toNat_add, BitVec.toNat_ofNat]; have := pre.io_noWrap; omega
      have hrem_sub : BitVec.ofNat 64 rem - 64#64 = BitVec.ofNat 64 (rem - 64) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      let r_a1 := updateReg regs1 .rsi (io + BitVec.ofNat 64 (pos + 64))
      let r_a2 := updateReg r_a1  .r9  ((io + 1024#64) + BitVec.ofNat 64 (pos + 64))
      let r_a3 := updateReg r_a2  .r8  (BitVec.ofNat 64 (rem - 64))
      let fl_sub := flagsOfSub (BitVec.ofNat 64 rem) 64#64
      have hzf_sub : fl_sub.zf = decide (rem = 64) := by
        dsimp only [fl_sub, flagsOfSub]
        cases h64 : decide (rem = 64)
        · have hne : rem ≠ 64 := of_decide_eq_false h64
          rw [beq_eq_false_iff_ne]; intro heq
          have := congrArg BitVec.toNat heq; simp at this; omega
        · have heq : rem = 64 := of_decide_eq_true h64; subst heq; rfl
      have hbt_done : branchTarget8 0x1bf 0x50#8 = 0x20f := rfl
      have hadv : execSimdN rr wr chacha20SimdBytes 4
          { regs := regs1, ymms := yx8, flags := fl_cmp, mem := mx4, pc := 0x1b1 } =
          some { regs := r_a3, ymms := yx8, flags := fl_sub, mem := mx4,
                 pc := if rem = 64 then 0x20f else 0x1bf } := by
        have hs1 : stepSimd rr wr chacha20SimdBytes
            { regs := regs1, ymms := yx8, flags := fl_cmp, mem := mx4, pc := 0x1b1 } =
            some (.inl { regs := r_a1, ymms := yx8, flags := flagsOfAdd64 srcPtr 64#64, mem := mx4, pc := 0x1b5 }) := by
          unfold stepSimd; rw [dec_0x1b1]; dsimp only; rw [h1_rsi, hse40, hsrc_next]
        have hs2 : stepSimd rr wr chacha20SimdBytes
            { regs := r_a1, ymms := yx8, flags := flagsOfAdd64 srcPtr 64#64, mem := mx4, pc := 0x1b5 } =
            some (.inl { regs := r_a2, ymms := yx8, flags := flagsOfAdd64 dstPtr 64#64, mem := mx4, pc := 0x1b9 }) := by
          unfold stepSimd; rw [dec_0x1b5]; dsimp only; rw [hse40]; dsimp only [r_a1]; rw [updateReg_ne _ _ (by decide), h1_r9, hdst_next]
        have hs3 : stepSimd rr wr chacha20SimdBytes
            { regs := r_a2, ymms := yx8, flags := flagsOfAdd64 dstPtr 64#64, mem := mx4, pc := 0x1b9 } =
            some (.inl { regs := r_a3, ymms := yx8, flags := fl_sub, mem := mx4, pc := 0x1bd }) := by
          unfold stepSimd; rw [dec_0x1b9]; dsimp only; rw [hse40]; dsimp only [r_a2, r_a1]
          rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), h1_r8]; dsimp only [r_a3, fl_sub]; rw [hrem_sub]
        have hs4 : stepSimd rr wr chacha20SimdBytes
            { regs := r_a3, ymms := yx8, flags := fl_sub, mem := mx4, pc := 0x1bd } =
            some (.inl { regs := r_a3, ymms := yx8, flags := fl_sub, mem := mx4,
                         pc := if rem = 64 then 0x20f else 0x1bf }) := by
          unfold stepSimd; rw [dec_0x1bd]; dsimp only [evalCond]
          apply congrArg Option.some; apply congrArg Sum.inl
          simp only [SimdState.mk.injEq]
          refine ⟨trivial, trivial, trivial, trivial, ?_⟩
          simp only [hzf_sub, hbt_done]; by_cases h64 : rem = 64 <;> simp [h64]
        exact execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4 rfl)))
      have h349 := execSimdN_append rr wr chacha20SimdBytes 345 4 _ _ _
        (execSimdN_append rr wr chacha20SimdBytes 333 12 _ _ _ h333 hxor12) hadv
      have hmx4_blk : readMemBytes mx4 dstPtr 64 =
          xorByteLists (readMemBytes mem srcPtr 64) (chacha20Block key (ctr + blk) nonce) := by
        have h4 := readMemBytes_write4Rows_xor mem srcPtr dstPtr (ymms1 .ymm0) (ymms1 .ymm1) (ymms1 .ymm2) (ymms1 .ymm3)
          (by have := pre.io_noWrap; omega) (by have := pre.io_noWrap; omega)
        dsimp only at h4
        rw [← hblk_ser]; exact h4
      have hra3_sysv : sysvCalleeSavedPreserved regs r_a3 := by
        refine sysvCalleeSavedPreserved_trans h1_sysv ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (dsimp only [r_a3, r_a2, r_a1];
           rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)])
      by_cases heq64 : rem = 64
      · -- Exact end of `op = 2` (`rem = 64`): `vzeroupper; mov rax, rcx; ret`
        simp only [heq64, ↓reduceIte] at h349
        have hra3_rcx : r_a3 .rcx = BitVec.ofNat 64 len := by
          dsimp only [r_a3, r_a2, r_a1]
          rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), h1_rcx]
        let r_fin := updateReg r_a3 .rax (BitVec.ofNat 64 len)
        let y_fin := vzeroupperFile yx8
        let stFin : SimdState := { regs := r_fin, ymms := y_fin, flags := fl_sub, mem := mx4, pc := 0x216 }
        have hepi : execSimd rr wr chacha20SimdBytes 3
            { regs := r_a3, ymms := yx8, flags := fl_sub, mem := mx4, pc := 0x20f } = some stFin := by
          have hs1 : stepSimd rr wr chacha20SimdBytes
              { regs := r_a3, ymms := yx8, flags := fl_sub, mem := mx4, pc := 0x20f } =
              some (.inl { regs := r_a3, ymms := y_fin, flags := fl_sub, mem := mx4, pc := 0x212 }) := by
            unfold stepSimd; rw [dec_0x20f]
          have hs2 : stepSimd rr wr chacha20SimdBytes
              { regs := r_a3, ymms := y_fin, flags := fl_sub, mem := mx4, pc := 0x212 } =
              some (.inl { regs := r_fin, ymms := y_fin, flags := fl_sub, mem := mx4, pc := 0x215 }) := by
            unfold stepSimd; rw [dec_0x212]; dsimp only; rw [hra3_rcx]
          have hs3 : stepSimd rr wr chacha20SimdBytes
              { regs := r_fin, ymms := y_fin, flags := fl_sub, mem := mx4, pc := 0x215 } =
              some (.inr stFin) := by
            unfold stepSimd; rw [dec_0x215]
          exact execSimdN_then_execSimd rr wr chacha20SimdBytes 2 1 _ _ _
            (execN_step hs1 (execN_step hs2 rfl)) (execSimd_ret hs3)
        refine ⟨352, stFin, execSimdN_then_execSimd rr wr chacha20SimdBytes 349 3 _ _ _ h349 hepi,
          by dsimp only [stFin, r_fin]; exact updateReg_eq _ _ _, ?_, ?_, fun r => vzeroupperFile_extractUpper_zero yx8 r⟩
        · dsimp only [stFin]
          rw [heq64, hmx4_blk]
          have hxor := chacha20Xor_lt64 key (ctr + blk) nonce (readMemBytes mem srcPtr 64)
            (by rw [readMemBytes_len]; omega) (by rw [readMemBytes_len]; omega)
          rw [readMemBytes_len, List.take_of_length_le (by rw [chacha20Block_len_local]; omega)] at hxor
          exact hxor.symm
        · refine sysvCalleeSavedPreserved_trans hra3_sysv ?_
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [stFin, r_fin]; exact updateReg_ne _ _ (by decide))
      · -- More bytes remain (`rem > 64`): increment counter `vpaddd xmm7, xmm7, [1,0,0,0]`, jump to `0x055`, recurse!
        simp only [heq64, ↓reduceIte] at h349
        let r_c1 := updateReg r_a3 .rax 1#64
        let y_c1 := updateYmm yx8  .ymm0 (xmmMovQ 1#64)
        let y_c2 := updateYmm y_c1 .ymm7 (xmmAdd32 (ymms .ymm7) (xmmMovQ 1#64))
        have hyx8_4 : yx8 .ymm4 = ymms .ymm4 := by
          dsimp only [yx8, yx7, yx6, yx5, yx4, yx3, yx2, yx1]
          rw [updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), hymms1_pres.1]
        have hyx8_5 : yx8 .ymm5 = ymms .ymm5 := by
          dsimp only [yx8, yx7, yx6, yx5, yx4, yx3, yx2, yx1]
          rw [updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), hymms1_pres.2.1]
        have hyx8_6 : yx8 .ymm6 = ymms .ymm6 := by
          dsimp only [yx8, yx7, yx6, yx5, yx4, yx3, yx2, yx1]
          rw [updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), hymms1_pres.2.2.1]
        have hyx8_7 : yx8 .ymm7 = ymms .ymm7 := by
          dsimp only [yx8, yx7, yx6, yx5, yx4, yx3, yx2, yx1]
          rw [updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide),
              updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), hymms1_pres.2.2.2]
        have hbt_loop : branchTarget32 0x1d2 0xfffffe83#32 = 0x055 := rfl
        have hinc : execSimdN rr wr chacha20SimdBytes 4
            { regs := r_a3, ymms := yx8, flags := fl_sub, mem := mx4, pc := 0x1bf } =
            some { regs := r_c1, ymms := y_c2, flags := fl_sub, mem := mx4, pc := 0x055 } := by
          have hs1 : stepSimd rr wr chacha20SimdBytes
              { regs := r_a3, ymms := yx8, flags := fl_sub, mem := mx4, pc := 0x1bf } =
              some (.inl { regs := r_c1, ymms := yx8, flags := fl_sub, mem := mx4, pc := 0x1c4 }) := by
            unfold stepSimd; rw [dec_0x1bf]; dsimp only; rfl
          have hs2 : stepSimd rr wr chacha20SimdBytes
              { regs := r_c1, ymms := yx8, flags := fl_sub, mem := mx4, pc := 0x1c4 } =
              some (.inl { regs := r_c1, ymms := y_c1, flags := fl_sub, mem := mx4, pc := 0x1c9 }) := by
            unfold stepSimd; rw [dec_0x1c4]; dsimp only [r_c1]; rw [updateReg_eq]
          have hs3 : stepSimd rr wr chacha20SimdBytes
              { regs := r_c1, ymms := y_c1, flags := fl_sub, mem := mx4, pc := 0x1c9 } =
              some (.inl { regs := r_c1, ymms := y_c2, flags := fl_sub, mem := mx4, pc := 0x1cd }) := by
            unfold stepSimd; rw [dec_0x1c9]; dsimp only [y_c1]
            rw [updateYmm_eq, updateYmm_ne _ _ (by decide), hyx8_7]
          have hs4 : stepSimd rr wr chacha20SimdBytes
              { regs := r_c1, ymms := y_c2, flags := fl_sub, mem := mx4, pc := 0x1cd } =
              some (.inl { regs := r_c1, ymms := y_c2, flags := fl_sub, mem := mx4, pc := 0x055 }) := by
            unfold stepSimd; rw [dec_0x1cd]; dsimp only; rw [hbt_loop]
          exact execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4 rfl)))
        -- Show `vpaddd xmm7, xmm7, [1,0,0,0]` increments lane 0 mod 2^32 and preserves lanes 1..3!
        have hymm7_next : y_c2 .ymm7 = xmmOfDwords (BitVec.ofNat 32 (ctr + (blk + 1))) n0 n1 n2 := by
          dsimp only [y_c2]; rw [updateYmm_eq, hymm7]
          have hmov1 : xmmMovQ 1#64 = xmmOfDwords 1#32 0#32 0#32 0#32 := rfl
          rw [hmov1]
          unfold xmmAdd32
          simp only [getDword_xmmOfDwords_0, getDword_xmmOfDwords_1, getDword_xmmOfDwords_2,
            getDword_xmmOfDwords_3, BitVec.add_zero]
          have hlane0 : BitVec.ofNat 32 (ctr + blk) + 1#32 = BitVec.ofNat 32 (ctr + (blk + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hlane0]
        have hinit_next : stateOfRows (y_c2 .ymm4) (y_c2 .ymm5) (y_c2 .ymm6) (y_c2 .ymm7) =
            chachaInitState key (ctr + (blk + 1)) nonce := by
          have hy4 : y_c2 .ymm4 = ymms .ymm4 := by
            dsimp only [y_c2, y_c1]; rw [updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), hyx8_4]
          have hy5 : y_c2 .ymm5 = ymms .ymm5 := by
            dsimp only [y_c2, y_c1]; rw [updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), hyx8_5]
          have hy6 : y_c2 .ymm6 = ymms .ymm6 := by
            dsimp only [y_c2, y_c1]; rw [updateYmm_ne _ _ (by decide), updateYmm_ne _ _ (by decide), hyx8_6]
          rw [hy4, hy5, hy6, hymm7_next]
          have hprev := hst_init
          rw [hymm7] at hprev
          -- Extract all 16 fields from `hprev` and show only `s12` changes to `(ctr + (blk + 1)) % mask32`
          have hs0  := congrArg ChaChaState.s0  hprev
          have hs1  := congrArg ChaChaState.s1  hprev
          have hs2  := congrArg ChaChaState.s2  hprev
          have hs3  := congrArg ChaChaState.s3  hprev
          have hs4  := congrArg ChaChaState.s4  hprev
          have hs5  := congrArg ChaChaState.s5  hprev
          have hs6  := congrArg ChaChaState.s6  hprev
          have hs7  := congrArg ChaChaState.s7  hprev
          have hs8  := congrArg ChaChaState.s8  hprev
          have hs9  := congrArg ChaChaState.s9  hprev
          have hs10 := congrArg ChaChaState.s10 hprev
          have hs11 := congrArg ChaChaState.s11 hprev
          have hs13 := congrArg ChaChaState.s13 hprev
          have hs14 := congrArg ChaChaState.s14 hprev
          have hs15 := congrArg ChaChaState.s15 hprev
          simp only [stateOfRows, chachaInitState, getDword_xmmOfDwords_0, getDword_xmmOfDwords_1,
            getDword_xmmOfDwords_2, getDword_xmmOfDwords_3] at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs13 hs14 hs15 ⊢
          rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs13, hs14, hs15]
          rfl
        -- Apply strong IH to `rem - 64`
        let wr_sub : List MemRange :=
          [((io + 1024#64) + BitVec.ofNat 64 (pos + 64), BitVec.ofNat 64 (rem - 64)), (rsp0 - 64#64, 64#64)]
        rcases ih (rem - 64) (by omega) (pos + 64) (blk + 1) ctr r_c1 y_c2 fl_sub mx4
          (by omega) (by omega)
          (by dsimp only [r_c1, r_a3, r_a2, r_a1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), h1_rdx])
          (by dsimp only [r_c1, r_a3, r_a2, r_a1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), h1_rcx])
          (by dsimp only [r_c1, r_a3, r_a2, r_a1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq])
          (by dsimp only [r_c1, r_a3, r_a2]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq])
          (by dsimp only [r_c1, r_a3]; rw [updateReg_ne _ _ (by decide), updateReg_eq])
          (by dsimp only [r_c1, r_a3, r_a2, r_a1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), h1_rsp])
          hinit_next hymm7_next with
          ⟨fuel_sub, stFin, hexec_sub, hrax_fin, hread_sub, hsysv_sub, hvzu_fin⟩
        -- Lift `wr_sub ⊆ wr` via `execSimd_mono` (purely on `BitVec.ofNat 64 w`, zero extra bounds!)
        have hwr_mono : ∀ a w, inAnyRangeSpanB a w wr_sub = true → inAnyRangeSpanB a w wr = true := by
          intro a w hsub
          simp only [wr_sub, wr, inAnyRangeSpanB, Bool.or_eq_true, Bool.false_eq_true, or_false] at hsub ⊢
          rcases hsub with h1 | h2
          · left
            simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at h1 ⊢
            rcases h1 with ⟨hwle, hdiff⟩
            have hrem64_tn : (BitVec.ofNat 64 (rem - 64)).toNat = rem - 64 := Nat.mod_eq_of_lt (by omega)
            have hrem_tn : (BitVec.ofNat 64 rem).toNat = rem := Nat.mod_eq_of_lt (by omega)
            rw [hrem64_tn] at hwle
            have hsub1 : (BitVec.ofNat 64 (rem - 64) - BitVec.ofNat 64 w).toNat = (rem - 64) - (BitVec.ofNat 64 w).toNat := by
              rw [BitVec.toNat_sub, hrem64_tn]; omega
            have hsub2 : (BitVec.ofNat 64 rem - BitVec.ofNat 64 w).toNat = rem - (BitVec.ofNat 64 w).toNat := by
              rw [BitVec.toNat_sub, hrem_tn]; omega
            rw [hsub1] at hdiff
            have hdiff_eq : a - dstPtr = (a - ((io + 1024#64) + BitVec.ofNat 64 (pos + 64))) + 64#64 := by
              rw [← hdst_next]
              have hcancel : (a - (dstPtr + 64#64)) + 64#64 = a - dstPtr := by
                have h1 : (a - (dstPtr + 64#64)) + (dstPtr + 64#64) = a := BitVec.sub_add_cancel a (dstPtr + 64#64)
                have h2 : ((a - (dstPtr + 64#64)) + 64#64) + dstPtr = a := by
                  rw [BitVec.add_assoc, BitVec.add_comm 64#64 dstPtr]; exact h1
                have h3 : (((a - (dstPtr + 64#64)) + 64#64) + dstPtr) - dstPtr = a - dstPtr :=
                  congrArg (· - dstPtr) h2
                rw [BitVec.add_sub_cancel] at h3
                exact h3
              exact hcancel.symm
            have hdiff_tn : (a - dstPtr).toNat = (a - ((io + 1024#64) + BitVec.ofNat 64 (pos + 64))).toNat + 64 := by
              rw [hdiff_eq, BitVec.toNat_add]
              have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
              rw [h64, Nat.mod_eq_of_lt (by omega)]
            rw [hrem_tn, hsub2, hdiff_tn]
            exact ⟨by omega, by omega⟩
          · exact Or.inr h2
        have hexec_sub_wr : execSimd rr wr chacha20SimdBytes fuel_sub
            { regs := r_c1, ymms := y_c2, flags := fl_sub, mem := mx4, pc := 0x055 } = some stFin :=
          execSimd_mono (fun _ _ h => h) hwr_mono hexec_sub
        have h353 := execSimdN_append rr wr chacha20SimdBytes 349 4 _ _ _ h349 hinc
        -- Frame preservation from `hexec_sub`: `stFin.mem` agrees with `mx4` on `dstPtr + [0..64)`!
        have hframe_sub : memFramePreserved mx4 stFin.mem wr_sub := execSimd_preserves_frame hexec_sub
        have hblk0_eq : readMemBytes stFin.mem dstPtr 64 = readMemBytes mx4 dstPtr 64 := by
          unfold readMemBytes; apply readMemBytesAux_eq_of_mem_eq; intro k hk
          simp only [Nat.zero_add]
          apply hframe_sub
          intro r hr
          simp only [wr_sub, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
            intro hle
            have htn : (dstPtr + BitVec.ofNat 64 k - ((io + 1024#64) + BitVec.ofNat 64 (pos + 64))).toNat =
                2 ^ 64 - (64 - k) := by
              rw [← hdst_next]
              have h1 : (dstPtr + BitVec.ofNat 64 k) - (dstPtr + 64#64) =
                  BitVec.ofNat 64 k - 64#64 := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
                have := pre.io_noWrap; omega
              rw [h1, BitVec.toNat_sub]; simp; omega
            have hrem64_tn : (BitVec.ofNat 64 (rem - 64)).toNat = rem - 64 := Nat.mod_eq_of_lt (by omega)
            rw [htn, hrem64_tn] at hle
            omega
          · simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
            intro hle
            have htn_dstk : (dstPtr + BitVec.ofNat 64 k).toNat = io.toNat + 1024 + pos + k := by
              rw [BitVec.toNat_add, hdst_tn]; simp; have := pre.io_noWrap; omega
            have hstk_tn : (rsp0 - 64#64).toNat = rsp0.toNat - 64 := by
              rw [BitVec.toNat_sub]; have := pre.stack_ge; simp; omega
            rw [BitVec.toNat_sub, htn_dstk, hstk_tn] at hle
            have := pre.io_stk_disj; have := pre.io_noWrap; have := pre.stack_ge; have := rsp0.isLt
            simp at hle; omega
        -- Also `mx4` agrees with `mem` on `srcPtr + 64 .. +rem` since `dstPtr..dstPtr+64` is disjoint from `io..io+len`!
        have hsrc_tail_eq : readMemBytes mx4 (io + BitVec.ofNat 64 (pos + 64)) (rem - 64) =
            readMemBytes mem (io + BitVec.ofNat 64 (pos + 64)) (rem - 64) := by
          unfold readMemBytes; apply readMemBytesAux_eq_of_mem_eq; intro k hk
          simp only [Nat.zero_add]
          have hdisj : ∀ (off j : Nat), off + 16 ≤ 64 → j < 16 →
              (io + BitVec.ofNat 64 (pos + 64)) + BitVec.ofNat 64 k ≠
              (dstPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 j := by
            intro off j hoff hj heq
            have htn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hdst_tn] at htn
            have := pre.io_noWrap; omega
          dsimp only [mx4]
          rw [writeU128_preserves_outside mx3 (dstPtr + 48#64) _ _ (fun j hj => hdisj 48 j (by omega) hj)]
          dsimp only [mx3]
          rw [writeU128_preserves_outside mx2 (dstPtr + 32#64) _ _ (fun j hj => hdisj 32 j (by omega) hj)]
          dsimp only [mx2]
          rw [writeU128_preserves_outside mx1 (dstPtr + 16#64) _ _ (fun j hj => hdisj 16 j (by omega) hj)]
          dsimp only [mx1]
          rw [writeU128_preserves_outside mem dstPtr _ _ (fun j hj => by
            simpa [BitVec.add_zero] using hdisj 0 j (by omega) hj)]
        refine ⟨353 + fuel_sub, stFin,
          execSimdN_then_execSimd rr wr chacha20SimdBytes 353 fuel_sub _ _ _ h353 hexec_sub_wr,
          hrax_fin, ?_, ?_, hvzu_fin⟩
        · have hrem_split : 64 + (rem - 64) = rem := by omega
          have hlhs := readMemBytes_split stFin.mem dstPtr 64 (rem - 64)
          have hrhs := readMemBytes_split mem srcPtr 64 (rem - 64)
          rw [hrem_split] at hlhs hrhs
          rw [hlhs, hrhs, hdst_next, hsrc_next, hblk0_eq, hmx4_blk, hread_sub, hsrc_tail_eq]
          have hctr_assoc : ctr + (blk + 1) = (ctr + blk) + 1 := by omega
          rw [hctr_assoc]
          exact (chacha20Xor_split64 key (ctr + blk) nonce
            (readMemBytes mem srcPtr 64) (readMemBytes mem (io + BitVec.ofNat 64 (pos + 64)) (rem - 64))
            (readMemBytes_len mem srcPtr 64)).symm
        · refine sysvCalleeSavedPreserved_trans hra3_sysv (sysvCalleeSavedPreserved_trans ?_ hsysv_sub)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact updateReg_ne _ _ (by decide)

/-- **Theorem (`chacha20Simd_op2_refines_rfc8439`)**:
End-to-end machine-code verification of `op = 2` (RFC 8439 §2.4 ChaCha20 XOR stream)
for ALL lengths `0 ≤ len ≤ 1024`, ALL arbitrary 32-byte keys, 12-byte nonces, 32-bit
counters (including `0xFFFFFFFF -> 0x00000000` counter wraparound!), AND arbitrary initial
memory `mem0` (including arbitrary `stackMem0`), registers `regs0`, vector file `ymms0`,
and flags:
  - Halts cleanly with `rax = len`
  - Writes exact `NobleRfc8439Sem.chacha20Xor key ctr nonce (readMemBytes mem0 io len)` to
    `io[1024 .. 1024 + len)`
  - Preserves ALL memory outside `io[1024 .. 1024 + len) ∪ [rsp0 - 64 .. rsp0)` (`ctx` and
    input `io[0 .. len)` are 100% unmodified!)
  - Preserves all System V AMD64 callee-saved registers (`rbx, rbp, r12..r15`) and `rsp`! -/
theorem chacha20Simd_op2_refines_rfc8439
    (ctx io rsp0 : BitVec 64) (pre : ChaCha20AbiPre ctx io rsp0)
    (len : Nat) (hlen : len ≤ 1024)
    (regs0 : RegFile) (ymms0 : YmmFile) (flags0 : X86Flags) (mem0 : Mem)
    (hrdi : regs0 .rdi = ctx) (hrsi : regs0 .rsi = io)
    (hrdx : regs0 .rdx = 2#64) (hrcx : regs0 .rcx = BitVec.ofNat 64 len)
    (hrsp : regs0 .rsp = rsp0) :
    let rr : List MemRange := [(ctx, 48#64), (io, BitVec.ofNat 64 len), (rsp0 - 64#64, 64#64)]
    let wr : List MemRange := [(io + 1024#64, BitVec.ofNat 64 len), (rsp0 - 64#64, 64#64)]
    let st0 : SimdState := { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 }
    let key := readMemBytes mem0 ctx 32
    let nonce := readMemBytes mem0 (ctx + 32#64) 12
    let ctr := (readU32 mem0 (ctx + 44#64)).toNat
    ∃ fuel stFin,
      execSimd rr wr chacha20SimdBytes fuel st0 = some stFin ∧
      stFin.regs .rax = BitVec.ofNat 64 len ∧
      readMemBytes stFin.mem (io + 1024#64) len =
        chacha20Xor key ctr nonce (readMemBytes mem0 io len) ∧
      memFramePreserved mem0 stFin.mem wr ∧
      sysvCalleeSavedPreserved regs0 stFin.regs ∧
      (len > 0 → ∀ r : YmmReg, BitVec.extractLsb' 128 128 (stFin.ymms r) = 0#128) := by
  dsimp only
  let rr : List MemRange := [(ctx, 48#64), (io, BitVec.ofNat 64 len), (rsp0 - 64#64, 64#64)]
  let wr : List MemRange := [(io + 1024#64, BitVec.ofNat 64 len), (rsp0 - 64#64, 64#64)]
  let st0 : SimdState := { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 }
  let key := readMemBytes mem0 ctx 32
  let nonce := readMemBytes mem0 (ctx + 32#64) 12
  let ctr := (readU32 mem0 (ctx + 44#64)).toNat
  have hse1   : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
  have hse2   : BitVec.signExtend 64 0x02#8 = 2#64 := rfl
  have hse400 : BitVec.signExtend 64 0x00000400#32 = 1024#64 := rfl
  let f1 := flagsOfSub 2#64 1#64
  let f2 := flagsOfSub 2#64 2#64
  let f3 := flagsOfSub (BitVec.ofNat 64 len) 1024#64
  let f4 := flagsOfTest (BitVec.ofNat 64 len)
  have hnotja : evalCond .ugt f3 = false := by
    dsimp only [evalCond, f3, flagsOfSub]
    have hlen_tn : (BitVec.ofNat 64 len).toNat = len := Nat.mod_eq_of_lt (by omega)
    by_cases h1024 : len = 1024
    · subst h1024; rfl
    · have hlt : (BitVec.ofNat 64 len).toNat < (1024#64 : BitVec 64).toNat := by simp [hlen_tn]; omega
      rw [decide_eq_true hlt]; rfl
  have h7 : execSimdN rr wr chacha20SimdBytes 7 st0 =
      some { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x14d } := by
    have hs1 : stepSimd rr wr chacha20SimdBytes st0 =
        some (.inl { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x004 }) := by
      unfold stepSimd; dsimp only [st0]; rw [dec_0x000]; dsimp only; rw [hrdx, hse1]
    have hs2 : stepSimd rr wr chacha20SimdBytes
        { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x004 } =
        some (.inl { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x13b }) := by
      unfold stepSimd; rw [dec_0x004]; dsimp only; rfl
    have hs3 : stepSimd rr wr chacha20SimdBytes
        { regs := regs0, ymms := ymms0, flags := f1, mem := mem0, pc := 0x13b } =
        some (.inl { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x13f }) := by
      unfold stepSimd; rw [dec_0x13b]; dsimp only; rw [hrdx, hse2]
    have hs4 : stepSimd rr wr chacha20SimdBytes
        { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x13f } =
        some (.inl { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x141 }) := by
      unfold stepSimd; rw [dec_0x13f]; dsimp only; rfl
    have hs5 : stepSimd rr wr chacha20SimdBytes
        { regs := regs0, ymms := ymms0, flags := f2, mem := mem0, pc := 0x141 } =
        some (.inl { regs := regs0, ymms := ymms0, flags := f3, mem := mem0, pc := 0x148 }) := by
      unfold stepSimd; rw [dec_0x141]; dsimp only; rw [hrcx, hse400]
    have hs6 : stepSimd rr wr chacha20SimdBytes
        { regs := regs0, ymms := ymms0, flags := f3, mem := mem0, pc := 0x148 } =
        some (.inl { regs := regs0, ymms := ymms0, flags := f3, mem := mem0, pc := 0x14a }) := by
      unfold stepSimd; rw [dec_0x148]; dsimp only; rw [hnotja]; rfl
    have hs7 : stepSimd rr wr chacha20SimdBytes
        { regs := regs0, ymms := ymms0, flags := f3, mem := mem0, pc := 0x14a } =
        some (.inl { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x14d }) := by
      unfold stepSimd; rw [dec_0x14a]; dsimp only; rw [hrcx, BitVec.and_self]
    exact execN_step hs1 (execN_step hs2 (execN_step hs3 (execN_step hs4
      (execN_step hs5 (execN_step hs6 (execN_step hs7 rfl))))))
  cases len with
  | zero =>
    -- `len = 0`: `je 0x16e; xor eax, eax; ret` (10 steps, zero memory writes!)
    let stFin : SimdState :=
      { regs := updateReg regs0 .rax 0#64, ymms := ymms0, flags := flagsOfXor32 0#32, mem := mem0, pc := 0x171 }
    have h3 : execSimd rr wr chacha20SimdBytes 3
        { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x14d } = some stFin := by
      have hs8 : stepSimd rr wr chacha20SimdBytes
          { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x14d } =
          some (.inl { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x16e }) := by
        unfold stepSimd; rw [dec_0x14d]; dsimp only; rfl
      have hs9 : stepSimd rr wr chacha20SimdBytes
          { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x16e } =
          some (.inl { regs := updateReg regs0 .rax 0#64, ymms := ymms0, flags := flagsOfXor32 0#32, mem := mem0, pc := 0x170 }) := by
        unfold stepSimd; rw [dec_0x16e]; dsimp only; simp [BitVec.xor_self]
      have hs10 : stepSimd rr wr chacha20SimdBytes
          { regs := updateReg regs0 .rax 0#64, ymms := ymms0, flags := flagsOfXor32 0#32, mem := mem0, pc := 0x170 } =
          some (.inr stFin) := by
        unfold stepSimd; rw [dec_0x170]
      exact execSimdN_then_execSimd rr wr chacha20SimdBytes 2 1 _ _ _
        (execN_step hs8 (execN_step hs9 rfl)) (execSimd_ret hs10)
    have hexec := execSimdN_then_execSimd rr wr chacha20SimdBytes 7 3 _ _ _ h7 h3
    refine ⟨10, stFin, hexec, by dsimp only [stFin]; exact updateReg_eq _ _ _, ?_, execSimd_preserves_frame hexec, ?_, fun h => by omega⟩
    · rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [stFin]; exact updateReg_ne _ _ (by decide))
  | succ len' =>
    -- `1 ≤ len' + 1 ≤ 1024`: `mov r8, rcx; lea r9, [rsi+0x400]; jmp 0x00a; setup; op2BlockLoop`
    let r_p1 := updateReg regs0 .r8 (BitVec.ofNat 64 (len' + 1))
    let r_p2 := updateReg r_p1  .r9 (io + 1024#64)
    have hnz : (BitVec.ofNat 64 (len' + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have h4p : execSimdN rr wr chacha20SimdBytes 4
        { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x14d } =
        some { regs := r_p2, ymms := ymms0, flags := f4, mem := mem0, pc := 0x00a } := by
      have hbt_setup : branchTarget32 0x15e 0xfffffeac#32 = 0x00a := rfl
      have hs8 : stepSimd rr wr chacha20SimdBytes
          { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x14d } =
          some (.inl { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x14f }) := by
        unfold stepSimd; rw [dec_0x14d]; dsimp only [evalCond, f4, flagsOfTest]; simp [hnz]
      have hs9 : stepSimd rr wr chacha20SimdBytes
          { regs := regs0, ymms := ymms0, flags := f4, mem := mem0, pc := 0x14f } =
          some (.inl { regs := r_p1, ymms := ymms0, flags := f4, mem := mem0, pc := 0x152 }) := by
        unfold stepSimd; rw [dec_0x14f]; dsimp only; rw [hrcx]
      have hs10 : stepSimd rr wr chacha20SimdBytes
          { regs := r_p1, ymms := ymms0, flags := f4, mem := mem0, pc := 0x152 } =
          some (.inl { regs := r_p2, ymms := ymms0, flags := f4, mem := mem0, pc := 0x159 }) := by
        unfold stepSimd; rw [dec_0x152]; dsimp only; rw [hse400]; dsimp only [r_p1]; rw [updateReg_ne _ _ (by decide), hrsi]
      have hs11 : stepSimd rr wr chacha20SimdBytes
          { regs := r_p2, ymms := ymms0, flags := f4, mem := mem0, pc := 0x159 } =
          some (.inl { regs := r_p2, ymms := ymms0, flags := f4, mem := mem0, pc := 0x00a }) := by
        unfold stepSimd; rw [dec_0x159]; dsimp only; rw [hbt_setup]
      exact execN_step hs8 (execN_step hs9 (execN_step hs10 (execN_step hs11 rfl)))
    have hrp2_rdi : r_p2 .rdi = ctx := by
      dsimp only [r_p2, r_p1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrdi]
    rcases setup_exec rr wr ctx pre.ctx_noWrap (by simp [rr]) r_p2 ymms0 f4 mem0 hrp2_rdi with
      ⟨regs1, ymms1, flags1, hsetup, hinit, _, _, _, hymm7, hregs1⟩
    have h26 := execSimdN_append rr wr chacha20SimdBytes 11 15 _ _ _
      (execSimdN_append rr wr chacha20SimdBytes 7 4 _ _ _ h7 h4p) hsetup
    have hctr_bv : BitVec.ofNat 32 (ctr + 0) = readU32 mem0 (ctx + 44#64) := by
      simp only [Nat.add_zero, ctr]
      apply BitVec.eq_of_toNat_eq; simp
    rcases op2BlockLoop_exec ctx io rsp0 pre key nonce (len' + 1) hlen
      (readU32 mem0 (ctx + 32#64)) (readU32 mem0 (ctx + 36#64)) (readU32 mem0 (ctx + 40#64))
      (len' + 1) 0 0 ctr regs1 ymms1 flags1 mem0 (by omega) (by omega)
      (by rw [hregs1 .rdx (by decide) (by decide)]; dsimp only [r_p2, r_p1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrdx])
      (by rw [hregs1 .rcx (by decide) (by decide)]; dsimp only [r_p2, r_p1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrcx])
      (by rw [hregs1 .rsi (by decide) (by decide)]; dsimp only [r_p2, r_p1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrsi]; simp [BitVec.add_zero])
      (by rw [hregs1 .r9  (by decide) (by decide)]; dsimp only [r_p2]; rw [updateReg_eq]; simp [BitVec.add_zero])
      (by rw [hregs1 .r8  (by decide) (by decide)]; dsimp only [r_p2, r_p1]; rw [updateReg_ne _ _ (by decide), updateReg_eq])
      (by rw [hregs1 .rsp (by decide) (by decide)]; dsimp only [r_p2, r_p1]; rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), hrsp])
      (by rw [Nat.add_zero]; exact hinit)
      (by rw [hctr_bv]; exact hymm7) with
      ⟨fuel_loop, stFin, hexec_loop, hrax_fin, hread_fin, hsysv_loop, hvzu_fin⟩
    have hexec_loop_lift : execSimd rr wr chacha20SimdBytes fuel_loop
        { regs := regs1, ymms := ymms1, flags := flags1, mem := mem0, pc := 0x055 } = some stFin :=
      execSimd_mono
        (fun a w h => by
          dsimp only [rr]
          unfold inAnyRangeSpanB
          rw [h]; exact Bool.or_true _)
        (fun a w h => by
          have h0 : (io + 1024#64) + BitVec.ofNat 64 0 = io + 1024#64 := BitVec.add_zero _
          rw [h0] at h; exact h)
        hexec_loop
    have hexec := execSimdN_then_execSimd rr wr chacha20SimdBytes 26 fuel_loop _ _ _ h26 hexec_loop_lift
    refine ⟨26 + fuel_loop, stFin, hexec, hrax_fin, ?_, execSimd_preserves_frame hexec, ?_, fun _ => hvzu_fin⟩
    · have h0 : io + BitVec.ofNat 64 0 = io := BitVec.add_zero _
      have h0b : (io + 1024#64) + BitVec.ofNat 64 0 = io + 1024#64 := BitVec.add_zero _
      rw [h0, h0b, Nat.add_zero] at hread_fin
      exact hread_fin
    · refine sysvCalleeSavedPreserved_trans ?_ hsysv_loop
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [hregs1 _ (by decide) (by decide)]; dsimp only [r_p2, r_p1];
         rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)])

/-! ### Constructive Non-Vacuity & Official RFC 8439 §2.3.2 / §2.4.2 Pure-Kernel KATs -/

/-- **Theorem (`chacha20Simd_abiPre_non_vacuous`)**:
Constructive non-vacuity witness showing `ChaCha20AbiPre` is satisfiable on concrete
non-overlapping 64-bit addresses (`ctx = 0x10000`, `io = 0x20000`, `rsp0 = 0x80000`). -/
theorem chacha20Simd_abiPre_non_vacuous :
    ChaCha20AbiPre 0x10000#64 0x20000#64 0x80000#64 :=
  { ctx_noWrap   := by decide
    io_noWrap    := by decide
    stack_ge     := by decide
    ctx_io_disj  := Or.inl (by decide)
    ctx_stk_disj := Or.inl (by decide)
    io_stk_disj  := Or.inl (by decide) }

/-- Official IETF RFC 8439 §2.4.2 12-byte nonce (`00:00:00:00:00:00:00:4a:00:00:00:00`). -/
def rfc242Nonce : List Nat :=
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00]

/-- Official IETF RFC 8439 §2.4.2 114-byte plaintext (`"Ladies and Gentlemen of the class of '99: ..."`). -/
def rfc242Plaintext : List Nat :=
  [0x4c, 0x61, 0x64, 0x69, 0x65, 0x73, 0x20, 0x61, 0x6e, 0x64, 0x20, 0x47, 0x65, 0x6e, 0x74, 0x6c,
   0x65, 0x6d, 0x65, 0x6e, 0x20, 0x6f, 0x66, 0x20, 0x74, 0x68, 0x65, 0x20, 0x63, 0x6c, 0x61, 0x73,
   0x73, 0x20, 0x6f, 0x66, 0x20, 0x27, 0x39, 0x39, 0x3a, 0x20, 0x49, 0x66, 0x20, 0x49, 0x20, 0x63,
   0x6f, 0x75, 0x6c, 0x64, 0x20, 0x6f, 0x66, 0x66, 0x65, 0x72, 0x20, 0x79, 0x6f, 0x75, 0x20, 0x6f,
   0x6e, 0x6c, 0x79, 0x20, 0x6f, 0x6e, 0x65, 0x20, 0x74, 0x69, 0x70, 0x20, 0x66, 0x6f, 0x72, 0x20,
   0x74, 0x68, 0x65, 0x20, 0x66, 0x75, 0x74, 0x75, 0x72, 0x65, 0x2c, 0x20, 0x73, 0x75, 0x6e, 0x73,
   0x63, 0x72, 0x65, 0x65, 0x6e, 0x20, 0x77, 0x6f, 0x75, 0x6c, 0x64, 0x20, 0x62, 0x65, 0x20, 0x69,
   0x74, 0x2e]

/-- Official IETF RFC 8439 §2.4.2 114-byte expected ciphertext. -/
def rfc242ExpectedCiphertext : List Nat :=
  [0x6e, 0x2e, 0x35, 0x9a, 0x25, 0x68, 0xf9, 0x80, 0x41, 0xba, 0x07, 0x28, 0xdd, 0x0d, 0x69, 0x81,
   0xe9, 0x7e, 0x7a, 0xec, 0x1d, 0x43, 0x60, 0xc2, 0x0a, 0x27, 0xaf, 0xcc, 0xfd, 0x9f, 0xae, 0x0b,
   0xf9, 0x1b, 0x65, 0xc5, 0x52, 0x47, 0x33, 0xab, 0x8f, 0x59, 0x3d, 0xab, 0xcd, 0x62, 0xb3, 0x57,
   0x16, 0x39, 0xd6, 0x24, 0xe6, 0x51, 0x52, 0xab, 0x8f, 0x53, 0x0c, 0x35, 0x9f, 0x08, 0x61, 0xd8,
   0x07, 0xca, 0x0d, 0xbf, 0x50, 0x0d, 0x6a, 0x61, 0x56, 0xa3, 0x8e, 0x08, 0x8a, 0x22, 0xb6, 0x5e,
   0x52, 0xbc, 0x51, 0x4d, 0x16, 0xcc, 0xf8, 0x06, 0x81, 0x8c, 0xe9, 0x1a, 0xb7, 0x79, 0x37, 0x36,
   0x5a, 0xf9, 0x0b, 0xbf, 0x74, 0xa3, 0x5b, 0xe6, 0xb4, 0x0b, 0x8e, 0xed, 0xf2, 0x78, 0x5e, 0x42,
   0x87, 0x4d]

/-- **Theorem (`rfc8439_2_4_2_chacha20_xor_vector`)**:
Pure-kernel exact match on all 114 ciphertext bytes of IETF RFC 8439 §2.4.2 (1 full 64-byte
block + 50-byte partial tail). -/
theorem rfc8439_2_4_2_chacha20_xor_vector :
    chacha20Xor rfc232Key 1 rfc242Nonce rfc242Plaintext = rfc242ExpectedCiphertext := rfl

/-- **Theorem (`chacha20Simd_rfc8439_2_3_2_kat`)**:
Machine-code instantiation on the official IETF RFC 8439 §2.3.2 64-byte block test vector:
executing `chacha20SimdBytes` with `op = 1` produces the exact 64 expected bytes of
`rfc232ExpectedBlock` and returns `64`. -/
theorem chacha20Simd_rfc8439_2_3_2_kat
    (ctx io rsp0 : BitVec 64) (pre : ChaCha20AbiPre ctx io rsp0)
    (regs0 : RegFile) (ymms0 : YmmFile) (flags0 : X86Flags) (mem0 : Mem)
    (hrdi : regs0 .rdi = ctx) (hrsi : regs0 .rsi = io)
    (hrdx : regs0 .rdx = 1#64) (hrsp : regs0 .rsp = rsp0)
    (hkey : readMemBytes mem0 ctx 32 = rfc232Key)
    (hnonce : readMemBytes mem0 (ctx + 32#64) 12 = rfc232Nonce)
    (hctr : (readU32 mem0 (ctx + 44#64)).toNat = 1) :
    ∃ stFin : SimdState,
      execSimd [(ctx, 48#64)] [(io, 64#64)] chacha20SimdBytes 355
        { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 } = some stFin ∧
      stFin.regs .rax = 64#64 ∧
      readMemBytes stFin.mem io 64 = rfc232ExpectedBlock := by
  rcases chacha20Simd_op1_refines_rfc8439 ctx io rsp0 pre regs0 ymms0 flags0 mem0 hrdi hrsi hrdx hrsp with
    ⟨stFin, hexec, hrax, hout, _, _, _⟩
  rw [hkey, hnonce, hctr, rfc8439_2_3_2_chacha20_block_vector] at hout
  exact ⟨stFin, hexec, hrax, hout⟩

/-- **Theorem (`chacha20Simd_rfc8439_2_4_2_kat`)**:
Machine-code instantiation on the official IETF RFC 8439 §2.4.2 114-byte encryption test vector
(exercising BOTH the 64-byte SIMD XOR path + counter increment AND the 50-byte stack-scratch
tail loop!): executing `chacha20SimdBytes` with `op = 2, len = 114` produces the exact 114
ciphertext bytes of `rfc242ExpectedCiphertext` and returns `114`. -/
theorem chacha20Simd_rfc8439_2_4_2_kat
    (ctx io rsp0 : BitVec 64) (pre : ChaCha20AbiPre ctx io rsp0)
    (regs0 : RegFile) (ymms0 : YmmFile) (flags0 : X86Flags) (mem0 : Mem)
    (hrdi : regs0 .rdi = ctx) (hrsi : regs0 .rsi = io)
    (hrdx : regs0 .rdx = 2#64) (hrcx : regs0 .rcx = 114#64) (hrsp : regs0 .rsp = rsp0)
    (hkey : readMemBytes mem0 ctx 32 = rfc232Key)
    (hnonce : readMemBytes mem0 (ctx + 32#64) 12 = rfc242Nonce)
    (hctr : (readU32 mem0 (ctx + 44#64)).toNat = 1)
    (hpt : readMemBytes mem0 io 114 = rfc242Plaintext) :
    ∃ fuel stFin,
      execSimd [(ctx, 48#64), (io, 114#64), (rsp0 - 64#64, 64#64)]
               [(io + 1024#64, 114#64), (rsp0 - 64#64, 64#64)]
        chacha20SimdBytes fuel
        { regs := regs0, ymms := ymms0, flags := flags0, mem := mem0, pc := 0 } = some stFin ∧
      stFin.regs .rax = 114#64 ∧
      readMemBytes stFin.mem (io + 1024#64) 114 = rfc242ExpectedCiphertext := by
  rcases chacha20Simd_op2_refines_rfc8439 ctx io rsp0 pre 114 (by omega) regs0 ymms0 flags0 mem0
      hrdi hrsi hrdx hrcx hrsp with
    ⟨fuel, stFin, hexec, hrax, hout, _, _, _⟩
  rw [hkey, hnonce, hctr, hpt, rfc8439_2_4_2_chacha20_xor_vector] at hout
  exact ⟨fuel, stFin, hexec, hrax, hout⟩

end NobleChaCha20SimdByteProof
