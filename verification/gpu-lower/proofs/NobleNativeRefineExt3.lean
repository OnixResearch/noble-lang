import NobleNativeRefineExt2

/-!
# Full `NobleNativeRefine` Coverage + Verified AVX2 SIMD & E-Graph Superoptimizer (`NobleNativeRefineExt3`)

Pure Lean 4.35 (`0 sorry`, `0 axiom`, `0 native_decide`, `0 bv_decide`;
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`) extension over
`NobleNativeRefineExt2` delivering:

1. **AVX2 256-Bit 4×u64 SIMD Semantics & Lane-Equivalence Refinement (`vpaddq`, `vpxor`, `vpshufb`, `vmovdqu`):**
   - Exact 4×u64 lane algebra (`getLane64`, `ofLane64Fn`, `vpaddq256`, `vpxor256`, `vpshufb256`).
   - Proved lane-wise theorems (`getLane64_vpaddq256`, `getLane64_vpxor256`,
     `getLane64_vpshufb256_bswap64` proving our exact 32-byte `vpshufb` shuffle mask implements
     4-lane `bswap64`!).
   - Heap-level 4-lane vectorization refinement (`avx2_vpaddq_refines_scalar4`,
     `avx2_vpxor_refines_scalar4`, `avx2_vpshufb_bswap64_refines_scalar4`) proving one 256-bit
     `vmovdqu` + `vpaddq`/`vpxor`/`vpshufb` + `vmovdqu` produces the byte-exact same `Buf` as
     4 sequential scalar `u64` loop iterations!
2. **Exact x86-64 AVX2 + Extended Scalar Byte Codec (`Ext3Inst`, `encodeExt3Only`, `decodeExt3Inst`):**
   - Adds VEX 256-bit `vpaddq` (`VEX.256.66.0F.WIG D4 /r`), `vpxor` (`VEX.256.66.0F.WIG EF /r`),
     and `vpshufb` (`VEX.256.66.0F38.WIG 00 /r`) atop `Ext2Inst` (`bswap64`/`bswap32`, 32-bit
     ALU, `rol64`, `imul-imm32`, `vmovdqu`, `vzeroupper`, `callRel32`), with factored top-level
     `private theorem` roundtrips (8 MiB `nanoda_bin` stack safe) and bit-exact `llvm-mc 21.1.8`
     encoding parity.
3. **Compositional Multi-Function `call_sw` Validator & Closed-Form Concrete Fuel Bounds:**
   - `concreteFuelBound`, `concreteInclusiveSteps`, `concretePeakStack` (ZERO existential `∃ fuel`
     or `∃ peakFn`!).
   - `call_sw_chain_compose_sound`: proves compositional multi-callee `call_sw` execution
     preserving System V callee-saved registers (`rbx, rbp, r12..r15`), tolerating arbitrary
     caller-saved `havoc`, composing `ExtHeapFootprint` and read-only region preservation, and
     composing exact non-existential stack headroom & inclusive step counts across arbitrary callee
     chains and non-zero caller frames.
4. **E-Graph & Fact-Guided MIR Rewrite Certificate Soundness (`checkMirRewriteWitness_sound`):**
   - Formalizes strength reduction (`mul x 2^k -> shl x k`, `udiv x 2^k -> shr x k`,
     `urem x 2^k -> band x (2^k - 1)` for `1 ≤ k < 64`), algebraic identities (`x ^ x = 0`,
     `x - x = 0`, `x + 0 = x`, `x & 0 = 0`, `x | 0 = x`, double negation `-(-x) = x`,
     `~~x = x`, `bswap64(bswap64(x)) = x`), copy propagation, pure Loop-Invariant Code Motion
     (`licmHoist`), and guard-dominated fact-justified dead-branch elision.
   - Proves `checkMirRewriteWitness_sound`: any witness accepted by `checkMirRewriteWitness`
     preserves exact operational semantics on every concrete environment satisfying the pinned facts.
5. **Explicit Fail-Closed Negative Counterexamples:**
   - Wrong `bswap` endianness (`bswap32` vs `bswap64` & omitted `bswap64`),
   - Clobbered callee-saved register across `call_sw`,
   - Invalid shift/mul strength-reduction overflow (`k = 64` wrap & non-power-of-2 multiplier `3`),
   - Corrupted AVX2 lane (32-bit carry break vs 64-bit `vpaddq` & corrupted `vpshufb` mask),
   - Unjustified dead-branch elision under insufficient fact bounds.

Zero core types (`Region`, `Layout`, `Call`, `Cpu`, `Mem`, `X86Flags`, `Gpr`, `AluOp`, `ShiftOp`,
`CondCode`, `RegFile`, `Buf`, `FinalMem`, `Returned`, `ImageBound`) are re-declared here.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace NobleNativeExt3

open X86_64RegAllocSem (Gpr RegFile Mem X86Flags CondCode AluOp ShiftOp X86Inst
  readMem64Le applyRel32)
open X86_64ScalarSuperoptSem (W Address Width Inst)
open NobleNative (Layout Region Call Cpu Buf w total entry arith
  locate loadBytes writeBytes callerVisibleMem writeBytes_size
  writeBytes_get_of_lt writeBytes_get_of_le writeBytes_get_written)
open NobleNativeExt (ExtAlu32Op ExtDispKind ExtHeapFootprint ExtYmmFile
  bswap32 bswap64 rol64 imulImm32 evalAlu32 bswap64_involution
  locateIdx locateIdx_snd regionsWritable encodeVex256
  ymmIsExt ymmLow3 ymmEnc ymmOfExtLow3 loadBytes256 writeBytes256)
open X86_64Avx2Sem (Ymm YmmReg getLane8 ofLaneFn getLane8_ofLaneFn avx2Pshufb)
open NobleNativeExt2 (Ext2Alu32Op evalExt2Alu32 Ext2Inst encodeExt2Only decodeExt2Inst
  decodeExt2Inst_encodeExt2Only CalleeRegionContract CalleeRegionCertified Ext2State
  findCallee2ByPC stepExt2Inst Ext2Prog derivedInclusiveBound derivedPeakStack ext2StepFuel
  validateBoundExt2 validateBound_run witness2Spec witness2Bytes witness4Callee)

/-! ============================================================================
    SECTION 1: 4×u64 AVX2 Lane Algebra & Vector-vs-Scalar Refinement Theorems
    ============================================================================ -/

/-- Extract 64-bit little-endian lane `k ∈ {0, 1, 2, 3}` from a 256-bit `Ymm` register. -/
def getLane64 (v : Ymm) (k : Nat) : W :=
  (v >>> (k * 64)).setWidth 64

/-- Construct a 256-bit `Ymm` register from 4 independent 64-bit lanes `f 0, f 1, f 2, f 3`. -/
def ofLane64Fn (f : Nat → W) : Ymm :=
  (f 0).setWidth 256 |||
  ((f 1).setWidth 256 <<< 64) |||
  ((f 2).setWidth 256 <<< 128) |||
  ((f 3).setWidth 256 <<< 192)

/-- Exact bit extraction from `getLane64`. -/
private theorem getLsbD_getLane64 (v : Ymm) (k i : Nat) (hi : i < 64) :
    (getLane64 v k).getLsbD i = v.getLsbD (k * 64 + i) := by
  simp only [getLane64, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true,
    Bool.true_and]

/-- Helper: bit extraction of `(x.setWidth 256 <<< s)` for any 64-bit `x` and shift `s`. -/
private theorem getLsbD_laneShift (x : W) (s b : Nat) (hb : b < 256) :
    ((x.setWidth 256 <<< s)).getLsbD b =
      if s ≤ b ∧ b < s + 64 then x.getLsbD (b - s) else false := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hge : s ≤ b
  · have hnot : ¬ (b < s) := by omega
    simp only [hnot, decide_false, Bool.not_false, Bool.true_and, hb, decide_true]
    rw [BitVec.getLsbD_setWidth]
    by_cases hlt : b < s + 64
    · have h1 : b - s < 256 := by omega
      have h2 : b - s < 64 := by omega
      simp [hge, hlt, h1, h2]
    · have h2 : ¬ (b - s < 64) := by omega
      simp [hge, hlt, BitVec.getLsbD_of_ge x (b - s) (by omega)]
  · have hlt : b < s := by omega
    simp [hlt, hge]

/-- Exact lane-extraction roundtrip for `ofLane64Fn`. -/
theorem getLane64_ofLane64Fn (f : Nat → W) (k : Nat) (hk : k < 4) :
    getLane64 (ofLane64Fn f) k = f k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_getLane64 _ k i hi]
  unfold ofLane64Fn
  simp only [BitVec.getLsbD_or]
  have hb : k * 64 + i < 256 := by omega
  have h0 : ((f 0).setWidth 256).getLsbD (k * 64 + i) =
      if k = 0 then (f 0).getLsbD i else false := by
    rw [BitVec.getLsbD_setWidth]
    by_cases hk0 : k = 0
    · subst hk0; simp [show i < 256 by omega]
    · have hge : 64 ≤ k * 64 + i := by omega
      simp [hk0, BitVec.getLsbD_of_ge (f 0) (k * 64 + i) hge]
  rw [h0, getLsbD_laneShift (f 1) 64 _ hb, getLsbD_laneShift (f 2) 128 _ hb,
      getLsbD_laneShift (f 3) 192 _ hb]
  match k with
  | 0 => simp [show ¬(64 ≤ i) by omega, show ¬(128 ≤ i) by omega, show ¬(192 ≤ i) by omega]
  | 1 => simp [show 64 ≤ 64 + i ∧ 64 + i < 128 by omega, show ¬(128 ≤ 64 + i) by omega, show ¬(192 ≤ 64 + i) by omega]
  | 2 => simp [show ¬(128 + i < 128) by omega, show 128 ≤ 128 + i ∧ 128 + i < 192 by omega, show ¬(192 ≤ 128 + i) by omega]
  | 3 => simp [show ¬(192 + i < 128) by omega, show ¬(192 + i < 192) by omega, show 192 ≤ 192 + i ∧ 192 + i < 256 by omega]
  | k + 4 => omega

/-- Exact byte-lane to 64-bit-lane correspondence: byte `b < 8` of `getLane64 v k` equals
    `getLane8 v (k * 8 + b)`. -/
theorem getLane8_of_getLane64 (v : Ymm) (k b : Nat) (_hk : k < 4) (hb : b < 8) :
    ((getLane64 v k >>> (b * 8)).setWidth 8) = getLane8 v (k * 8 + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLane64, getLane8, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show b * 8 + i < 64 by omega]
  congr 1; omega

/-- 256-bit AVX2 `vpaddq`: 4 independent 64-bit wrapping additions (`k ∈ 0..3`). -/
def vpaddq256 (a b : Ymm) : Ymm :=
  ofLane64Fn (fun k => getLane64 a k + getLane64 b k)

/-- 256-bit AVX2 `vpxor`: bitwise XOR across all 256 bits (4 independent 64-bit XORs). -/
def vpxor256 (a b : Ymm) : Ymm := a ^^^ b

/-- 256-bit AVX2 `vpshufb`: two independent 128-bit in-lane byte shuffles. -/
def vpshufb256 (tbl idx : Ymm) : Ymm := avx2Pshufb tbl idx true

/-- **Lane-Equivalence Theorem 1 (`vpaddq`):** lane `k < 4` of `vpaddq256 a b` equals
    exact 64-bit wrapping addition `getLane64 a k + getLane64 b k`. -/
theorem getLane64_vpaddq256 (a b : Ymm) (k : Nat) (hk : k < 4) :
    getLane64 (vpaddq256 a b) k = getLane64 a k + getLane64 b k :=
  getLane64_ofLane64Fn _ k hk

/-- **Lane-Equivalence Theorem 2 (`vpxor`):** lane `k < 4` of `vpxor256 a b` equals
    exact 64-bit bitwise XOR `getLane64 a k ^^^ getLane64 b k`. -/
theorem getLane64_vpxor256 (a b : Ymm) (k : Nat) (_hk : k < 4) :
    getLane64 (vpxor256 a b) k = getLane64 a k ^^^ getLane64 b k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vpxor256, BitVec.getLsbD_xor, getLsbD_getLane64 _ k i hi]

/-- Exact byte-lane characterization of 256-bit `vpshufb256`. -/
theorem getLane8_vpshufb256 (tbl idx : Ymm) (j : Nat) (hj : j < 32) :
    getLane8 (vpshufb256 tbl idx) j =
      let ctrl := getLane8 idx j
      if ctrl.getLsbD 7 then 0#8
      else getLane8 tbl ((if j < 16 then 0 else 16) + (ctrl &&& 0x0F#8).toNat) := by
  unfold vpshufb256 avx2Pshufb
  rw [getLane8_ofLaneFn _ j hj]
  rfl

/-- Exact 32-byte AVX2 `vpshufb` shuffle mask used in `crates/noble-lower/src/shared_ra/simd_kit.rs`
    to perform 4×u64 `bswap64` in one 256-bit instruction:
    - Low 128-bit lane:  `[7,6,5,4,3,2,1,0, 15,14,13,12,11,10,9,8]`
    - High 128-bit lane: `[7,6,5,4,3,2,1,0, 15,14,13,12,11,10,9,8]` -/
def bswap64Mask256 : Ymm :=
  ofLane64Fn (fun k =>
    if k % 2 == 0 then 0x0001020304050607#64 else 0x08090A0B0C0D0E0F#64)

private theorem bswap64Mask256_lane8 (j : Nat) (hj : j < 32) :
    getLane8 bswap64Mask256 j =
      BitVec.ofNat 8 ((((j % 16) / 8) * 8) + (7 - (j % 8))) := by
  let q := j / 8
  let r := j % 8
  have hq : q < 4 := by omega
  have hr : r < 8 := by omega
  have hjEq : j = q * 8 + r := by omega
  rw [hjEq, ← getLane8_of_getLane64 bswap64Mask256 q r hq hr]
  unfold bswap64Mask256
  rw [getLane64_ofLane64Fn _ q hq]
  match q, r with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6 | 3, 7 => decide
  | _ + 4, _ | _, _ + 8 => omega

private theorem getLsbD_shl_ext8 (v : W) (src sh i : Nat) (hsh : sh < 64) (hi : i < 64) :
    ((BitVec.zeroExtend 64 (BitVec.extractLsb' src 8 v)) <<< BitVec.ofNat 64 sh).getLsbD i =
      if sh ≤ i ∧ i < sh + 8 then v.getLsbD (src + (i - sh)) else false := by
  have hshToNat : (BitVec.ofNat 64 sh).toNat = sh := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sh < 2 ^ 64 by omega)]
  change ((BitVec.zeroExtend 64 (BitVec.extractLsb' src 8 v)) <<< (BitVec.ofNat 64 sh).toNat).getLsbD i = _
  rw [hshToNat, BitVec.getLsbD_shiftLeft]
  by_cases hge : sh ≤ i
  · simp only [show ¬(i < sh) by omega, decide_false, Bool.not_false, Bool.true_and, hi, decide_true]
    rw [BitVec.getLsbD_setWidth]
    simp only [show i - sh < 64 by omega, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb']
    by_cases hlt : i < sh + 8
    · simp [hge, hlt, show i - sh < 8 by omega]
    · simp [hge, hlt, show ¬(i - sh < 8) by omega]
  · simp [show i < sh by omega, hge]

private theorem getLsbD_bswap64_byte (x : W) (b i : Nat) (hb : b < 8) (hi : i < 8) :
    (bswap64 x).getLsbD (b * 8 + i) = x.getLsbD ((7 - b) * 8 + i) := by
  have hbi : b * 8 + i < 64 := by omega
  unfold bswap64
  simp only [BitVec.getLsbD_or]
  rw [getLsbD_shl_ext8 x 0 56 _ (by omega) hbi,
      getLsbD_shl_ext8 x 8 48 _ (by omega) hbi,
      getLsbD_shl_ext8 x 16 40 _ (by omega) hbi,
      getLsbD_shl_ext8 x 24 32 _ (by omega) hbi,
      getLsbD_shl_ext8 x 32 24 _ (by omega) hbi,
      getLsbD_shl_ext8 x 40 16 _ (by omega) hbi,
      getLsbD_shl_ext8 x 48 8 _ (by omega) hbi]
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hbi, Bool.true_and, BitVec.getLsbD_extractLsb']
  match b with
  | 0 => simp [show ¬(56 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(8 ≤ i) by omega, hi]
  | 1 => simp [show ¬(56 ≤ 8 + i) by omega, show ¬(48 ≤ 8 + i) by omega, show ¬(40 ≤ 8 + i) by omega, show ¬(32 ≤ 8 + i) by omega, show ¬(24 ≤ 8 + i) by omega, show ¬(16 ≤ 8 + i) by omega, show 8 ≤ 8 + i ∧ 8 + i < 16 by omega, show ¬(8 + i < 8) by omega]
  | 2 => simp [show ¬(56 ≤ 16 + i) by omega, show ¬(48 ≤ 16 + i) by omega, show ¬(40 ≤ 16 + i) by omega, show ¬(32 ≤ 16 + i) by omega, show ¬(24 ≤ 16 + i) by omega, show 16 ≤ 16 + i ∧ 16 + i < 24 by omega, show ¬(16 + i < 16) by omega, show ¬(16 + i < 8) by omega]
  | 3 => simp [show ¬(56 ≤ 24 + i) by omega, show ¬(48 ≤ 24 + i) by omega, show ¬(40 ≤ 24 + i) by omega, show ¬(32 ≤ 24 + i) by omega, show 24 ≤ 24 + i ∧ 24 + i < 32 by omega, show ¬(24 + i < 24) by omega, show ¬(24 + i < 16) by omega, show ¬(24 + i < 8) by omega]
  | 4 => simp [show ¬(56 ≤ 32 + i) by omega, show ¬(48 ≤ 32 + i) by omega, show ¬(40 ≤ 32 + i) by omega, show 32 ≤ 32 + i ∧ 32 + i < 40 by omega, show ¬(32 + i < 32) by omega, show ¬(32 + i < 24) by omega, show ¬(32 + i < 16) by omega, show ¬(32 + i < 8) by omega]
  | 5 => simp [show ¬(56 ≤ 40 + i) by omega, show ¬(48 ≤ 40 + i) by omega, show 40 ≤ 40 + i ∧ 40 + i < 48 by omega, show ¬(40 + i < 40) by omega, show ¬(40 + i < 32) by omega, show ¬(40 + i < 24) by omega, show ¬(40 + i < 16) by omega, show ¬(40 + i < 8) by omega]
  | 6 => simp [show ¬(56 ≤ 48 + i) by omega, show 48 ≤ 48 + i ∧ 48 + i < 56 by omega, show ¬(48 + i < 48) by omega, show ¬(48 + i < 40) by omega, show ¬(48 + i < 32) by omega, show ¬(48 + i < 24) by omega, show ¬(48 + i < 16) by omega, show ¬(48 + i < 8) by omega]
  | 7 => simp [show 56 ≤ 56 + i ∧ 56 + i < 64 by omega, show ¬(56 + i < 56) by omega, show ¬(56 + i < 48) by omega, show ¬(56 + i < 40) by omega, show ¬(56 + i < 32) by omega, show ¬(56 + i < 24) by omega, show ¬(56 + i < 16) by omega, show ¬(56 + i < 8) by omega]
  | b + 8 => omega

/-- **Lane-Equivalence Theorem 3 (`vpshufb` 4×u64 `bswap64`):**
    Executing `vpshufb256 v bswap64Mask256` computes exact `bswap64` on ALL 4 `u64` lanes
    simultaneously! -/
theorem getLane64_vpshufb256_bswap64 (v : Ymm) (k : Nat) (hk : k < 4) :
    getLane64 (vpshufb256 v bswap64Mask256) k = bswap64 (getLane64 v k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  let b := bit / 8
  let i := bit % 8
  have hb : b < 8 := by omega
  have hi : i < 8 := by omega
  have hbitEq : bit = b * 8 + i := by omega
  rw [hbitEq, getLsbD_getLane64 _ k (b * 8 + i) (by omega)]
  have hj : k * 8 + b < 32 := by omega
  have h1 : (vpshufb256 v bswap64Mask256).getLsbD (k * 64 + (b * 8 + i)) =
      (getLane8 (vpshufb256 v bswap64Mask256) (k * 8 + b)).getLsbD i := by
    simp only [getLane8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    congr 1; omega
  rw [h1, getLane8_vpshufb256 v bswap64Mask256 (k * 8 + b) hj, bswap64Mask256_lane8 (k * 8 + b) hj]
  have hctrlVal : (((k * 8 + b) % 16) / 8) * 8 + (7 - (k * 8 + b) % 8) < 16 := by omega
  have hctrl_msb : (BitVec.ofNat 8 ((((k * 8 + b) % 16) / 8) * 8 + (7 - (k * 8 + b) % 8))).getLsbD 7 = false := by
    have hlt16 : ∀ n, n < 16 → (BitVec.ofNat 8 n).getLsbD 7 = false := by
      intro n hn
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
      | n + 16 => omega
    exact hlt16 _ hctrlVal
  have hctrl_lo : (BitVec.ofNat 8 ((((k * 8 + b) % 16) / 8) * 8 + (7 - (k * 8 + b) % 8)) &&& 0x0F#8).toNat =
      (((k * 8 + b) % 16) / 8) * 8 + (7 - (k * 8 + b) % 8) := by
    have hlt16 : ∀ n, n < 16 → (BitVec.ofNat 8 n &&& 0x0F#8).toNat = n := by
      intro n hn
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
      | n + 16 => omega
    exact hlt16 _ hctrlVal
  simp only [hctrl_msb, Bool.false_eq_true, ↓reduceIte, hctrl_lo]
  rw [getLsbD_bswap64_byte (getLane64 v k) b i hb hi]
  rw [getLsbD_getLane64 v k ((7 - b) * 8 + i) (by omega)]
  simp only [getLane8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1
  have hidx : (if k * 8 + b < 16 then 0 else 16) +
      (((k * 8 + b) % 16) / 8 * 8 + (7 - (k * 8 + b) % 8)) = k * 8 + (7 - b) := by
    split <;> omega
  rw [hidx]; omega

/-! ### Heap-Level 4-Lane Vectorization Refinement (`vmovdqu` vs 4 Scalar Iterations) -/

/-- Execute 4 sequential scalar 64-bit binary loop iterations (`k = 0, 1, 2, 3`):
    load 8 bytes at `oA + 8*k`, load 8 bytes at `oB + 8*k`, write `op a b` at `oD + 8*k`. -/
def scalar4BinLoop (op : W → W → W) (oA oB oD : Nat) (h0 : Buf) : Option Buf :=
  let step (k : Nat) (h : Buf) : Option Buf :=
    match loadBytes h (oA + 8 * k) 8, loadBytes h (oB + 8 * k) 8 with
    | some va, some vb => some (writeBytes (oD + 8 * k) (op va vb) 8 h)
    | _, _ => none
  step 0 h0 >>= step 1 >>= step 2 >>= step 3

/-- Execute 4 sequential scalar 64-bit unary loop iterations (`k = 0, 1, 2, 3`). -/
def scalar4UnaryLoop (op : W → W) (oA oD : Nat) (h0 : Buf) : Option Buf :=
  let step (k : Nat) (h : Buf) : Option Buf :=
    match loadBytes h (oA + 8 * k) 8 with
    | some va => some (writeBytes (oD + 8 * k) (op va) 8 h)
    | none => none
  step 0 h0 >>= step 1 >>= step 2 >>= step 3

/-- Execute 1 AVX2 256-bit binary vector step (`vmovdquLoad` × 2 + `vop` + `vmovdquStore`). -/
def avx2BinStep (vop : Ymm → Ymm → Ymm) (oA oB oD : Nat) (h0 : Buf) : Option Buf :=
  match loadBytes256 h0 oA, loadBytes256 h0 oB with
  | some vA, some vB => some (writeBytes256 oD (vop vA vB) h0)
  | _, _ => none

/-- Execute 1 AVX2 256-bit unary vector step (`vmovdquLoad` + `vop` + `vmovdquStore`). -/
def avx2UnaryStep (vop : Ymm → Ymm) (oA oD : Nat) (h0 : Buf) : Option Buf :=
  match loadBytes256 h0 oA with
  | some vA => some (writeBytes256 oD (vop vA) h0)
  | none => none

private theorem loadBytes_congr_window (h1 h2 : Buf) (o n : Nat)
    (hsz1 : o + n ≤ h1.size) (hsz2 : o + n ≤ h2.size)
    (heq : ∀ j, o ≤ j → j < o + n → h1[j]? = h2[j]?) :
    loadBytes h1 o n = loadBytes h2 o n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold loadBytes
    have hj : h1[o + n]? = h2[o + n]? := heq (o + n) (by omega) (by omega)
    rw [hj, ih (by omega) (by omega) (fun j h1' h2' => heq j h1' (by omega))]

private theorem loadBytes256Aux_bytes (h : Buf) (o : Nat) :
    ∀ (m : Nat) (acc : Ymm), m ≤ 32 →
      NobleNativeExt.loadBytes256Aux h o m = some acc →
      (∀ j, j < m → ∃ b : UInt8, h[o + j]? = some (some b) ∧
        ∀ i, i < 8 → acc.getLsbD (8 * j + i) = b.toBitVec.getLsbD i) ∧
      (∀ bit, 8 * m ≤ bit → bit < 256 → acc.getLsbD bit = false)
  | 0, acc, _, hl => by
    simp only [NobleNativeExt.loadBytes256Aux, Option.some.injEq] at hl; subst hl
    exact ⟨fun j hj => by omega, fun bit _ _ => by simp⟩
  | m + 1, acc, hm, hl => by
    simp only [NobleNativeExt.loadBytes256Aux] at hl
    cases hget : h[o + m]? with
    | none => rw [hget] at hl; cases hl
    | some ob =>
      cases ob with
      | none => rw [hget] at hl; cases hl
      | some b =>
        cases hprev : NobleNativeExt.loadBytes256Aux h o m with
        | none => rw [hget, hprev] at hl; cases hl
        | some prev =>
          rw [hget, hprev] at hl
          simp only [Option.some.injEq] at hl; subst hl
          obtain ⟨ihBytes, ihZero⟩ := loadBytes256Aux_bytes h o m prev (by omega) hprev
          have hterm : ∀ bit, bit < 256 →
              ((BitVec.zeroExtend 256 b.toBitVec <<< (8 * m))).getLsbD bit =
                if 8 * m ≤ bit ∧ bit < 8 * m + 8 then b.toBitVec.getLsbD (bit - 8 * m) else false := by
            intro bit hbit
            rw [BitVec.getLsbD_shiftLeft]
            by_cases hge : 8 * m ≤ bit
            · simp only [show ¬(bit < 8 * m) by omega, decide_false, Bool.not_false,
                Bool.true_and, hbit, decide_true, BitVec.getLsbD_setWidth,
                show bit - 8 * m < 256 by omega]
              by_cases hlt : bit < 8 * m + 8
              · simp [hge, hlt]
              · simp [hge, hlt, BitVec.getLsbD_of_ge b.toBitVec (bit - 8 * m) (by omega)]
            · simp [show bit < 8 * m by omega, hge]
          constructor
          · intro j hj
            by_cases hjm : j = m
            · refine ⟨b, hjm ▸ hget, fun i hi => ?_⟩
              have h256 : 8 * j + i < 256 := by omega
              rw [hjm, BitVec.getLsbD_or, ihZero (8 * m + i) (by omega) (by omega),
                  hterm (8 * m + i) (by omega)]
              simp [show 8 * m ≤ 8 * m + i ∧ 8 * m + i < 8 * m + 8 by omega]
            · obtain ⟨bj, hbj, hbits⟩ := ihBytes j (by omega)
              refine ⟨bj, hbj, fun i hi => ?_⟩
              have h256 : 8 * j + i < 256 := by omega
              rw [BitVec.getLsbD_or, hbits i hi, hterm (8 * j + i) h256]
              simp [show ¬(8 * m ≤ 8 * j + i) by omega]
          · intro bit hlo hhi
            rw [BitVec.getLsbD_or, ihZero bit (by omega) hhi, hterm bit hhi]
            simp [show ¬(bit < 8 * m + 8) by omega]

private theorem loadBytes_from_bytes (h : Buf) (o : Nat) (wTarget : W) :
    ∀ (n : Nat), n ≤ 8 →
      (∀ j, j < n → ∃ b : UInt8, h[o + j]? = some (some b) ∧
        ∀ i, i < 8 → wTarget.getLsbD (8 * j + i) = b.toBitVec.getLsbD i) →
      ∃ acc, loadBytes h o n = some acc ∧
        ∀ bit, bit < 64 → acc.getLsbD bit = (decide (bit < 8 * n) && wTarget.getLsbD bit)
  | 0, _, _ => ⟨0#64, rfl, fun bit _ => by simp⟩
  | n + 1, hn, hbytes => by
    obtain ⟨prev, hprev, hprevBits⟩ := loadBytes_from_bytes h o wTarget n (by omega)
      (fun j hj => hbytes j (by omega))
    obtain ⟨b, hb, hbbits⟩ := hbytes n (by omega)
    have hload : loadBytes h o (n + 1) =
        some (prev ||| (BitVec.setWidth 64 b.toBitVec <<< (8 * n))) := by
      unfold loadBytes
      simp [hb, hprev]
    refine ⟨prev ||| (BitVec.setWidth 64 b.toBitVec <<< (8 * n)), hload, ?_⟩
    intro bit hbit
    rw [BitVec.getLsbD_or, hprevBits bit hbit, BitVec.getLsbD_shiftLeft]
    by_cases hlt : bit < 8 * n
    · simp [hlt, show bit < 8 * (n + 1) by omega]
    · have hge : 8 * n ≤ bit := by omega
      simp only [hlt, decide_false, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and,
        hbit, decide_true, BitVec.getLsbD_setWidth, show bit - 8 * n < 64 by omega]
      by_cases hlt1 : bit < 8 * (n + 1)
      · have hr : bit - 8 * n < 8 := by omega
        have heq := hbbits (bit - 8 * n) hr
        rw [show 8 * n + (bit - 8 * n) = bit by omega] at heq
        simp [hlt1, heq]
      · simp [hlt1, BitVec.getLsbD_of_ge b.toBitVec (bit - 8 * n) (by omega)]

private theorem loadBytes_of_loadBytes256_lane (h : Buf) (o : Nat) (v : Ymm)
    (hl : loadBytes256 h o = some v) (k : Nat) (hk : k < 4) :
    loadBytes h (o + 8 * k) 8 = some (getLane64 v k) := by
  obtain ⟨hbytes32, _⟩ := loadBytes256Aux_bytes h o 32 v (Nat.le_refl _) hl
  obtain ⟨acc, hacc, hbits⟩ := loadBytes_from_bytes h (o + 8 * k) (getLane64 v k) 8 (Nat.le_refl _) (by
    intro j hj
    obtain ⟨b, hb, hbb⟩ := hbytes32 (8 * k + j) (by omega)
    refine ⟨b, by simpa [Nat.add_assoc] using hb, fun i hi => ?_⟩
    rw [getLsbD_getLane64 v k (8 * j + i) (by omega)]
    have hidx : k * 64 + (8 * j + i) = 8 * (8 * k + j) + i := by omega
    rw [hidx]
    exact hbb i hi)
  rw [hacc]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  rw [hbits bit hbit, decide_eq_true (show bit < 8 * 8 by omega), Bool.true_and]

private theorem uint8_ofBitVec_getLane8_eq (v : Ymm) (q r : Nat) (hq : q < 4) (hr : r < 8) :
    UInt8.ofBitVec (getLane8 v (8 * q + r)) = ((getLane64 v q >>> (8 * r)).toNat).toUInt8 := by
  have h1 : (getLane64 v q >>> (8 * r)).setWidth 8 = getLane8 v (8 * q + r) := by
    have := getLane8_of_getLane64 v q r hq hr
    simpa [Nat.mul_comm] using this
  apply UInt8.eq_of_toBitVec_eq
  rw [UInt8.toBitVec_ofBitVec, ← h1]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.toUInt8, UInt8.ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem writeBytes_get?_lt (i : Nat) (v : W) (n : Nat) (buf : Buf) (j : Nat)
    (hlt : j < i) : (writeBytes i v n buf)[j]? = buf[j]? :=
  writeBytes_get_of_lt i v n buf j hlt

private theorem writeBytes_get?_ge (i : Nat) (v : W) (n : Nat) (buf : Buf) (j : Nat)
    (hle : i + n ≤ j) : (writeBytes i v n buf)[j]? = buf[j]? :=
  writeBytes_get_of_le i v n buf j hle

private theorem writeBytes256_eq_four_writeBytes (o : Nat) (v : Ymm) (h : Buf)
    (hsz : o + 32 ≤ h.size) :
    writeBytes256 o v h =
      writeBytes (o + 24) (getLane64 v 3) 8
        (writeBytes (o + 16) (getLane64 v 2) 8
          (writeBytes (o + 8) (getLane64 v 1) 8
            (writeBytes o (getLane64 v 0) 8 h))) := by
  have hs0 : (writeBytes o (getLane64 v 0) 8 h).size = h.size := writeBytes_size _ _ _ _
  have hs1 : (writeBytes (o + 8) (getLane64 v 1) 8 (writeBytes o (getLane64 v 0) 8 h)).size = h.size :=
    (writeBytes_size _ _ _ _).trans hs0
  have hs2 : (writeBytes (o + 16) (getLane64 v 2) 8
      (writeBytes (o + 8) (getLane64 v 1) 8 (writeBytes o (getLane64 v 0) 8 h))).size = h.size :=
    (writeBytes_size _ _ _ _).trans hs1
  have hs3 : (writeBytes (o + 24) (getLane64 v 3) 8
      (writeBytes (o + 16) (getLane64 v 2) 8
        (writeBytes (o + 8) (getLane64 v 1) 8 (writeBytes o (getLane64 v 0) 8 h)))).size = h.size :=
    (writeBytes_size _ _ _ _).trans hs2
  have hsL : (writeBytes256 o v h).size = h.size := NobleNativeExt.writeBytes256_size o v h
  apply Array.ext
  · exact hsL.trans hs3.symm
  · intro j hjL hjR
    suffices (writeBytes256 o v h)[j]? =
        (writeBytes (o + 24) (getLane64 v 3) 8
          (writeBytes (o + 16) (getLane64 v 2) 8
            (writeBytes (o + 8) (getLane64 v 1) 8
              (writeBytes o (getLane64 v 0) 8 h))))[j]? by
      rw [Array.getElem?_eq_getElem hjL, Array.getElem?_eq_getElem hjR] at this
      exact Option.some.inj this
    by_cases hlt : j < o
    · unfold writeBytes256
      rw [NobleNativeExt.writeBytes256Aux_get_of_lt o v 32 h j hlt,
          writeBytes_get?_lt _ _ _ _ j (by omega),
          writeBytes_get?_lt _ _ _ _ j (by omega),
          writeBytes_get?_lt _ _ _ _ j (by omega),
          writeBytes_get?_lt _ _ _ _ j hlt]
    · by_cases hge : o + 32 ≤ j
      · unfold writeBytes256
        rw [NobleNativeExt.writeBytes256Aux_get_of_le o v 32 h j hge,
            writeBytes_get?_ge _ _ _ _ j (by omega),
            writeBytes_get?_ge _ _ _ _ j (by omega),
            writeBytes_get?_ge _ _ _ _ j (by omega),
            writeBytes_get?_ge _ _ _ _ j (by omega)]
      · have hkin : j - o < 32 := by omega
        have hjEq : j = o + (j - o) := by omega
        unfold writeBytes256
        rw [hjEq, NobleNativeExt.writeBytes256Aux_get_written o v 32 h (j - o) hkin hsz]
        by_cases hc0 : j - o < 8
        · rw [writeBytes_get?_lt _ _ _ _ _ (by omega),
              writeBytes_get?_lt _ _ _ _ _ (by omega),
              writeBytes_get?_lt _ _ _ _ _ (by omega),
              writeBytes_get_written o (getLane64 v 0) 8 h (j - o) hc0 (by omega),
              ← uint8_ofBitVec_getLane8_eq v 0 (j - o) (by omega) hc0]
          simp only [Nat.mul_zero, Nat.zero_add]
        · by_cases hc1 : j - o < 16
          · rw [writeBytes_get?_lt _ _ _ _ _ (by omega),
                writeBytes_get?_lt _ _ _ _ _ (by omega),
                show o + (j - o) = (o + 8) + (j - o - 8) by omega,
                writeBytes_get_written (o + 8) (getLane64 v 1) 8 _ (j - o - 8) (by omega) (by omega),
                ← uint8_ofBitVec_getLane8_eq v 1 (j - o - 8) (by omega) (by omega)]
            simp only [show 8 * 1 + (j - o - 8) = j - o by omega]
          · by_cases hc2 : j - o < 24
            · rw [writeBytes_get?_lt _ _ _ _ _ (by omega),
                  show o + (j - o) = (o + 16) + (j - o - 16) by omega,
                  writeBytes_get_written (o + 16) (getLane64 v 2) 8 _ (j - o - 16) (by omega) (by omega),
                  ← uint8_ofBitVec_getLane8_eq v 2 (j - o - 16) (by omega) (by omega)]
              simp only [show 8 * 2 + (j - o - 16) = j - o by omega]
            · rw [show o + (j - o) = (o + 24) + (j - o - 24) by omega,
                  writeBytes_get_written (o + 24) (getLane64 v 3) 8 _ (j - o - 24) (by omega) (by omega),
                  ← uint8_ofBitVec_getLane8_eq v 3 (j - o - 24) (by omega) (by omega)]
              simp only [show 8 * 3 + (j - o - 24) = j - o by omega]

/-- Disjointness predicate for 32-byte non-overlapping buffer windows. -/
def disjoint32 (a b : Nat) : Prop := a + 32 ≤ b ∨ b + 32 ≤ a

private theorem writeBytes_preserves_loadBytes (h : Buf) (oW oR nW nR : Nat) (v : W)
    (hdisj : oW + nW ≤ oR ∨ oR + nR ≤ oW) (hsz : oR + nR ≤ h.size) :
    loadBytes (writeBytes oW v nW h) oR nR = loadBytes h oR nR := by
  have hszW : (writeBytes oW v nW h).size = h.size := writeBytes_size oW v nW h
  apply loadBytes_congr_window _ _ oR nR (by omega) hsz
  intro j hlo hhi
  rcases hdisj with hle | hge
  · exact writeBytes_get_of_le oW v nW h j (by omega)
  · exact writeBytes_get_of_lt oW v nW h j (by omega)

/-- **Master 4×u64 Binary Vectorization Refinement Theorem:**
    For ANY lane-wise 64-bit operation `(op, vop)` satisfying `∀ a b k < 4, getLane64 (vop a b) k = op (getLane64 a k) (getLane64 b k)`,
    whenever source windows `[oA, oA+32)` and `[oB, oB+32)` are disjoint from `[oD, oD+32)` and in-bounds,
    1 AVX2 256-bit `vmovdqu` + `vop` + `vmovdqu` produces the **EXACT byte-for-byte identical `Buf`**
    as 4 sequential scalar `u64` iterations! -/
theorem avx2_bin_refines_scalar4 (op : W → W → W) (vop : Ymm → Ymm → Ymm)
    (hlane : ∀ a b k, k < 4 → getLane64 (vop a b) k = op (getLane64 a k) (getLane64 b k))
    (oA oB oD : Nat) (h0 : Buf) {vA vB : Ymm}
    (hA : loadBytes256 h0 oA = some vA) (hB : loadBytes256 h0 oB = some vB)
    (hszA : oA + 32 ≤ h0.size) (hszB : oB + 32 ≤ h0.size) (hszD : oD + 32 ≤ h0.size)
    (hdisjA : disjoint32 oD oA) (hdisjB : disjoint32 oD oB) :
    avx2BinStep vop oA oB oD h0 = scalar4BinLoop op oA oB oD h0 := by
  have hlA := fun k hk => loadBytes_of_loadBytes256_lane h0 oA vA hA k hk
  have hlB := fun k hk => loadBytes_of_loadBytes256_lane h0 oB vB hB k hk
  have hA0 := hlA 0 (by omega)
  have hB0 := hlB 0 (by omega)
  have hA1 := hlA 1 (by omega)
  have hB1 := hlB 1 (by omega)
  have hA2 := hlA 2 (by omega)
  have hB2 := hlB 2 (by omega)
  have hA3 := hlA 3 (by omega)
  have hB3 := hlB 3 (by omega)
  let h1 := writeBytes (oD + 0) (op (getLane64 vA 0) (getLane64 vB 0)) 8 h0
  let h2 := writeBytes (oD + 8) (op (getLane64 vA 1) (getLane64 vB 1)) 8 h1
  let h3 := writeBytes (oD + 16) (op (getLane64 vA 2) (getLane64 vB 2)) 8 h2
  have hsz1 : h1.size = h0.size := writeBytes_size _ _ _ _
  have hsz2 : h2.size = h0.size := (writeBytes_size _ _ _ _).trans hsz1
  have hsz3 : h3.size = h0.size := (writeBytes_size _ _ _ _).trans hsz2
  have hdisjStepA : ∀ m k, m < 4 → k < 4 → (oD + 8 * m) + 8 ≤ oA + 8 * k ∨ (oA + 8 * k) + 8 ≤ oD + 8 * m := by
    intro m k hm hk
    rcases hdisjA with h | h
    · left; omega
    · right; omega
  have hdisjStepB : ∀ m k, m < 4 → k < 4 → (oD + 8 * m) + 8 ≤ oB + 8 * k ∨ (oB + 8 * k) + 8 ≤ oD + 8 * m := by
    intro m k hm hk
    rcases hdisjB with h | h
    · left; omega
    · right; omega
  have h1A1 : loadBytes h1 (oA + 8 * 1) 8 = some (getLane64 vA 1) := by
    rw [writeBytes_preserves_loadBytes h0 (oD + 0) (oA + 8 * 1) 8 8 _ (hdisjStepA 0 1 (by omega) (by omega)) (by omega)]
    exact hA1
  have h1B1 : loadBytes h1 (oB + 8 * 1) 8 = some (getLane64 vB 1) := by
    rw [writeBytes_preserves_loadBytes h0 (oD + 0) (oB + 8 * 1) 8 8 _ (hdisjStepB 0 1 (by omega) (by omega)) (by omega)]
    exact hB1
  have h2A2 : loadBytes h2 (oA + 8 * 2) 8 = some (getLane64 vA 2) := by
    rw [writeBytes_preserves_loadBytes h1 (oD + 8) (oA + 8 * 2) 8 8 _ (hdisjStepA 1 2 (by omega) (by omega)) (by omega),
        writeBytes_preserves_loadBytes h0 (oD + 0) (oA + 8 * 2) 8 8 _ (hdisjStepA 0 2 (by omega) (by omega)) (by omega)]
    exact hA2
  have h2B2 : loadBytes h2 (oB + 8 * 2) 8 = some (getLane64 vB 2) := by
    rw [writeBytes_preserves_loadBytes h1 (oD + 8) (oB + 8 * 2) 8 8 _ (hdisjStepB 1 2 (by omega) (by omega)) (by omega),
        writeBytes_preserves_loadBytes h0 (oD + 0) (oB + 8 * 2) 8 8 _ (hdisjStepB 0 2 (by omega) (by omega)) (by omega)]
    exact hB2
  have h3A3 : loadBytes h3 (oA + 8 * 3) 8 = some (getLane64 vA 3) := by
    rw [writeBytes_preserves_loadBytes h2 (oD + 16) (oA + 8 * 3) 8 8 _ (hdisjStepA 2 3 (by omega) (by omega)) (by omega),
        writeBytes_preserves_loadBytes h1 (oD + 8) (oA + 8 * 3) 8 8 _ (hdisjStepA 1 3 (by omega) (by omega)) (by omega),
        writeBytes_preserves_loadBytes h0 (oD + 0) (oA + 8 * 3) 8 8 _ (hdisjStepA 0 3 (by omega) (by omega)) (by omega)]
    exact hA3
  have h3B3 : loadBytes h3 (oB + 8 * 3) 8 = some (getLane64 vB 3) := by
    rw [writeBytes_preserves_loadBytes h2 (oD + 16) (oB + 8 * 3) 8 8 _ (hdisjStepB 2 3 (by omega) (by omega)) (by omega),
        writeBytes_preserves_loadBytes h1 (oD + 8) (oB + 8 * 3) 8 8 _ (hdisjStepB 1 3 (by omega) (by omega)) (by omega),
        writeBytes_preserves_loadBytes h0 (oD + 0) (oB + 8 * 3) 8 8 _ (hdisjStepB 0 3 (by omega) (by omega)) (by omega)]
    exact hB3
  simp only [Nat.mul_zero, Nat.add_zero] at hA0 hB0
  simp only [avx2BinStep, scalar4BinLoop, hA, hB, Nat.mul_zero, Nat.add_zero, hA0, hB0, Bind.bind, Option.bind]
  change some (writeBytes256 oD (vop vA vB) h0) = _
  rw [show writeBytes oD (op (getLane64 vA 0) (getLane64 vB 0)) 8 h0 = h1 from by simp [h1]]
  rw [h1A1, h1B1]; dsimp only
  rw [show writeBytes (oD + 8 * 1) (op (getLane64 vA 1) (getLane64 vB 1)) 8 h1 = h2 from by simp [h2]]
  rw [h2A2, h2B2]; dsimp only
  rw [show writeBytes (oD + 8 * 2) (op (getLane64 vA 2) (getLane64 vB 2)) 8 h2 = h3 from by simp [h3]]
  rw [h3A3, h3B3]
  rw [writeBytes256_eq_four_writeBytes oD (vop vA vB) h0 hszD,
      hlane vA vB 0 (by omega), hlane vA vB 1 (by omega),
      hlane vA vB 2 (by omega), hlane vA vB 3 (by omega)]
  rfl

/-- Concrete corollary: AVX2 `vpaddq` refines 4 sequential scalar `u64` additions! -/
theorem avx2_vpaddq_refines_scalar4 (oA oB oD : Nat) (h0 : Buf) {vA vB : Ymm}
    (hA : loadBytes256 h0 oA = some vA) (hB : loadBytes256 h0 oB = some vB)
    (hszA : oA + 32 ≤ h0.size) (hszB : oB + 32 ≤ h0.size) (hszD : oD + 32 ≤ h0.size)
    (hdisjA : disjoint32 oD oA) (hdisjB : disjoint32 oD oB) :
    avx2BinStep vpaddq256 oA oB oD h0 = scalar4BinLoop (· + ·) oA oB oD h0 :=
  avx2_bin_refines_scalar4 (· + ·) vpaddq256 getLane64_vpaddq256 oA oB oD h0 hA hB hszA hszB hszD hdisjA hdisjB

/-- Concrete corollary: AVX2 `vpxor` refines 4 sequential scalar `u64` XORs! -/
theorem avx2_vpxor_refines_scalar4 (oA oB oD : Nat) (h0 : Buf) {vA vB : Ymm}
    (hA : loadBytes256 h0 oA = some vA) (hB : loadBytes256 h0 oB = some vB)
    (hszA : oA + 32 ≤ h0.size) (hszB : oB + 32 ≤ h0.size) (hszD : oD + 32 ≤ h0.size)
    (hdisjA : disjoint32 oD oA) (hdisjB : disjoint32 oD oB) :
    avx2BinStep vpxor256 oA oB oD h0 = scalar4BinLoop (· ^^^ ·) oA oB oD h0 :=
  avx2_bin_refines_scalar4 (· ^^^ ·) vpxor256 getLane64_vpxor256 oA oB oD h0 hA hB hszA hszB hszD hdisjA hdisjB

/-- Concrete corollary: AVX2 `vpshufb` with `bswap64Mask256` refines 4 sequential scalar `bswap64` iterations! -/
theorem avx2_vpshufb_bswap64_refines_scalar4 (oA oD : Nat) (h0 : Buf) {vA : Ymm}
    (hA : loadBytes256 h0 oA = some vA) (hszA : oA + 32 ≤ h0.size) (hszD : oD + 32 ≤ h0.size)
    (hdisjA : disjoint32 oD oA) :
    avx2UnaryStep (fun v => vpshufb256 v bswap64Mask256) oA oD h0 =
      scalar4UnaryLoop bswap64 oA oD h0 := by
  have hlA := fun k hk => loadBytes_of_loadBytes256_lane h0 oA vA hA k hk
  have hA0 := hlA 0 (by omega)
  have hA1 := hlA 1 (by omega)
  have hA2 := hlA 2 (by omega)
  have hA3 := hlA 3 (by omega)
  let h1 := writeBytes (oD + 0) (bswap64 (getLane64 vA 0)) 8 h0
  let h2 := writeBytes (oD + 8) (bswap64 (getLane64 vA 1)) 8 h1
  let h3 := writeBytes (oD + 16) (bswap64 (getLane64 vA 2)) 8 h2
  have hsz1 : h1.size = h0.size := writeBytes_size _ _ _ _
  have hsz2 : h2.size = h0.size := (writeBytes_size _ _ _ _).trans hsz1
  have hsz3 : h3.size = h0.size := (writeBytes_size _ _ _ _).trans hsz2
  have hdisjStepA : ∀ m k, m < 4 → k < 4 → (oD + 8 * m) + 8 ≤ oA + 8 * k ∨ (oA + 8 * k) + 8 ≤ oD + 8 * m := by
    intro m k hm hk
    rcases hdisjA with h | h
    · left; omega
    · right; omega
  have h1A1 : loadBytes h1 (oA + 8 * 1) 8 = some (getLane64 vA 1) := by
    rw [writeBytes_preserves_loadBytes h0 (oD + 0) (oA + 8 * 1) 8 8 _ (hdisjStepA 0 1 (by omega) (by omega)) (by omega)]
    exact hA1
  have h2A2 : loadBytes h2 (oA + 8 * 2) 8 = some (getLane64 vA 2) := by
    rw [writeBytes_preserves_loadBytes h1 (oD + 8) (oA + 8 * 2) 8 8 _ (hdisjStepA 1 2 (by omega) (by omega)) (by omega),
        writeBytes_preserves_loadBytes h0 (oD + 0) (oA + 8 * 2) 8 8 _ (hdisjStepA 0 2 (by omega) (by omega)) (by omega)]
    exact hA2
  have h3A3 : loadBytes h3 (oA + 8 * 3) 8 = some (getLane64 vA 3) := by
    rw [writeBytes_preserves_loadBytes h2 (oD + 16) (oA + 8 * 3) 8 8 _ (hdisjStepA 2 3 (by omega) (by omega)) (by omega),
        writeBytes_preserves_loadBytes h1 (oD + 8) (oA + 8 * 3) 8 8 _ (hdisjStepA 1 3 (by omega) (by omega)) (by omega),
        writeBytes_preserves_loadBytes h0 (oD + 0) (oA + 8 * 3) 8 8 _ (hdisjStepA 0 3 (by omega) (by omega)) (by omega)]
    exact hA3
  simp only [Nat.mul_zero, Nat.add_zero] at hA0
  simp only [avx2UnaryStep, scalar4UnaryLoop, hA, Nat.mul_zero, Nat.add_zero, hA0, Bind.bind, Option.bind]
  change some (writeBytes256 oD (vpshufb256 vA bswap64Mask256) h0) = _
  rw [show writeBytes oD (bswap64 (getLane64 vA 0)) 8 h0 = h1 from by simp [h1]]
  rw [h1A1]; dsimp only
  rw [show writeBytes (oD + 8 * 1) (bswap64 (getLane64 vA 1)) 8 h1 = h2 from by simp [h2]]
  rw [h2A2]; dsimp only
  rw [show writeBytes (oD + 8 * 2) (bswap64 (getLane64 vA 2)) 8 h2 = h3 from by simp [h3]]
  rw [h3A3]
  rw [writeBytes256_eq_four_writeBytes oD (vpshufb256 vA bswap64Mask256) h0 hszD,
      getLane64_vpshufb256_bswap64 vA 0 (by omega),
      getLane64_vpshufb256_bswap64 vA 1 (by omega),
      getLane64_vpshufb256_bswap64 vA 2 (by omega),
      getLane64_vpshufb256_bswap64 vA 3 (by omega)]
  rfl

/-! ============================================================================
    SECTION 2: Extended x86-64 AVX2 + Scalar Byte Codec (`Ext3Inst`)
    ============================================================================ -/

/-- Extended instruction set unifying `Ext2Inst` (`bswap64`/`bswap32`, 32-bit ALU, `rol64`,
    `imul-imm32`, `vmovdqu`, `vpcmpeqb`, `vpmovmskb`, `vzeroupper`, `callRel32`, base `Inst`)
    with AVX2 256-bit `vpaddq`, `vpxor`, and `vpshufb`. -/
inductive Ext3Inst where
  | ext2    (inst : Ext2Inst)
  | vpaddq  (dst src1 src2 : YmmReg)
  | vpxor   (dst src1 src2 : YmmReg)
  | vpshufb (dst src1 src2 : YmmReg)
  deriving DecidableEq, Repr

/-- Exact x86-64 VEX 256-bit encoder for `Ext3Inst` new AVX2 ops (verified bit-exact against
    `llvm-mc 21.1.8 --triple=x86_64 --show-encoding`). -/
def encodeExt3Only : Ext3Inst → Option (List UInt8)
  | .ext2 i => encodeExt2Only i
  | .vpaddq dst src1 src2 =>
    let vex := encodeVex256 (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 1
    some (vex ++ [(0xD4 : UInt8), (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2])
  | .vpxor dst src1 src2 =>
    let vex := encodeVex256 (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 1
    some (vex ++ [(0xEF : UInt8), (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2])
  | .vpshufb dst src1 src2 =>
    let b1 : UInt8 := (if ymmIsExt dst then 0x00 else 0x80) ||| 0x40 |||
      (if ymmIsExt src2 then 0x00 else 0x20) ||| 0x02
    let vvvvInv : UInt8 := (0x0F : UInt8) - (ymmEnc src1 &&& 0x0F)
    let b2 : UInt8 := (vvvvInv <<< 3) ||| 0x04 ||| 0x01
    some [(0xC4 : UInt8), b1, b2, 0x00, (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2]

private def decodeYmmFromUInt8 (n : UInt8) : Option YmmReg :=
  match n.toNat with
  | 0 => some .ymm0 | 1 => some .ymm1 | 2 => some .ymm2 | 3 => some .ymm3
  | 4 => some .ymm4 | 5 => some .ymm5 | 6 => some .ymm6 | 7 => some .ymm7
  | 8 => some .ymm8 | 9 => some .ymm9 | 10 => some .ymm10 | 11 => some .ymm11
  | 12 => some .ymm12 | 13 => some .ymm13 | 14 => some .ymm14 | 15 => some .ymm15
  | _ => none

private theorem decodeYmmFromUInt8_enc (y : YmmReg) : decodeYmmFromUInt8 (ymmEnc y) = some y := by
  cases y <;> decide

/-- Prefix-free decoder for new `Ext3Inst` AVX2 VEX encodings (`vpaddq`, `vpxor`, `vpshufb`). -/
def decodeExt3Only : List UInt8 → Option (Ext3Inst × Nat)
  | 0xC5 :: b1 :: op :: modrm :: _ =>
    if (b1 &&& 0x07) == 0x05 && (modrm &&& 0xC0) == 0xC0 then
      let rExt := (b1 &&& 0x80) == 0
      let src1Byte : UInt8 := (0x0F : UInt8) - ((b1 >>> 3) &&& 0x0F)
      match ymmOfExtLow3 rExt ((modrm >>> 3) &&& 7),
            ymmOfExtLow3 false (modrm &&& 7),
            decodeYmmFromUInt8 src1Byte with
      | some dst, some src2, some src1 =>
        if op == 0xD4 then some (.vpaddq dst src1 src2, 4)
        else if op == 0xEF then some (.vpxor dst src1 src2, 4)
        else none
      | _, _, _ => none
    else none
  | 0xC4 :: b1 :: b2 :: op :: modrm :: _ =>
    if (b1 &&& 0x40) != 0 && (b2 &&& 0x87) == 0x05 && (modrm &&& 0xC0) == 0xC0 then
      let map := b1 &&& 0x1F
      let rExt := (b1 &&& 0x80) == 0
      let bExt := (b1 &&& 0x20) == 0
      let src1Byte : UInt8 := (0x0F : UInt8) - ((b2 >>> 3) &&& 0x0F)
      match ymmOfExtLow3 rExt ((modrm >>> 3) &&& 7),
            ymmOfExtLow3 bExt (modrm &&& 7),
            decodeYmmFromUInt8 src1Byte with
      | some dst, some src2, some src1 =>
        if map == 1 && bExt && op == 0xD4 then some (.vpaddq dst src1 src2, 5)
        else if map == 1 && bExt && op == 0xEF then some (.vpxor dst src1 src2, 5)
        else if map == 2 && op == 0x00 then some (.vpshufb dst src1 src2, 5)
        else none
      | _, _, _ => none
    else none
  | _ => none

/-- Full prefix-free decoder for `Ext3Inst` (`vpaddq`, `vpxor`, `vpshufb`, plus all `Ext2Inst`). -/
def decodeExt3Inst (bs : List UInt8) : Option (Ext3Inst × Nat) :=
  match decodeExt3Only bs with
  | some p => some p
  | none => (decodeExt2Inst bs).map fun (i, len) => (.ext2 i, len)

/-! ### Factored Top-Level Decode Roundtrip Theorems (Strict 8 MiB `nanoda_bin` Stack Safe) -/

private theorem vex2_byte_props (rExt : Bool) (src1 : YmmReg) :
    let vvvvInv : UInt8 := (0x0F : UInt8) - (ymmEnc src1 &&& 0x0F)
    let b1 : UInt8 := (if rExt then (0x00 : UInt8) else 0x80) ||| ((vvvvInv <<< 3) ||| 0x04 ||| (1 &&& 0x03))
    (b1 &&& 0x07) = 0x05 ∧
    ((b1 &&& 0x80) == 0) = rExt ∧
    ((0x0F : UInt8) - ((b1 >>> 3) &&& 0x0F)) = ymmEnc src1 := by
  cases rExt <;> cases src1 <;> decide

private theorem vex3_map1_b1_props (rExt : Bool) :
    let b1 : UInt8 := (if rExt then (0x00 : UInt8) else 0x80) ||| 0x41
    (b1 &&& 0x40) != 0 ∧
    (b1 &&& 0x1F) = 0x01 ∧
    ((b1 &&& 0x80) == 0) = rExt ∧
    ((b1 &&& 0x20) == 0) = true := by
  cases rExt <;> decide

private theorem vex3_map2_b1_props (rExt bExt : Bool) :
    let b1 : UInt8 := (if rExt then (0x00 : UInt8) else 0x80) ||| 0x40 |||
      (if bExt then (0x00 : UInt8) else 0x20) ||| 0x02
    (b1 &&& 0x40) != 0 ∧
    (b1 &&& 0x1F) = 0x02 ∧
    ((b1 &&& 0x80) == 0) = rExt ∧
    ((b1 &&& 0x20) == 0) = bExt := by
  cases rExt <;> cases bExt <;> decide

private theorem vex3_b2_props (src1 : YmmReg) :
    let vvvvInv : UInt8 := (0x0F : UInt8) - (ymmEnc src1 &&& 0x0F)
    let b2 : UInt8 := (vvvvInv <<< 3) ||| 0x04 ||| 0x01
    (b2 &&& 0x87) = 0x05 ∧
    ((0x0F : UInt8) - ((b2 >>> 3) &&& 0x0F)) = ymmEnc src1 := by
  cases src1 <;> decide

private theorem ymmLow3_lt8 (y : YmmReg) : (ymmLow3 y).toNat < 8 := by
  cases y <;> decide

private theorem modrm_rr_props_u8 (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    let m : UInt8 := (0xC0 : UInt8) ||| (a <<< 3) ||| b
    (m &&& 0xC0) = 0xC0 ∧ ((m >>> 3) &&& 7) = a ∧ (m &&& 7) = b := by
  have ha' : a = UInt8.ofNat a.toNat := (@UInt8.ofNat_toNat a).symm
  have hb' : b = UInt8.ofNat b.toNat := (@UInt8.ofNat_toNat b).symm
  rw [ha', hb']
  generalize a.toNat = na at ha; generalize b.toNat = nb at hb
  match na, nb with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 7 => decide
  | _ + 8, _ | _, _ + 8 => omega

private theorem modrm_rr_props (dst src2 : YmmReg) :
    let m : UInt8 := (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2
    (m &&& 0xC0) = 0xC0 ∧
    ((m >>> 3) &&& 7) = ymmLow3 dst ∧
    (m &&& 7) = ymmLow3 src2 :=
  modrm_rr_props_u8 (ymmLow3 dst) (ymmLow3 src2) (ymmLow3_lt8 dst) (ymmLow3_lt8 src2)

private theorem ymm_of_ext_low3_self (y : YmmReg) :
    ymmOfExtLow3 (ymmIsExt y) (ymmLow3 y) = some y := by
  cases y <;> decide

private theorem decodeExt3Only_vpaddq (dst src1 src2 : YmmReg) (rest : List UInt8) :
    decodeExt3Only ((encodeVex256 (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 1 ++
      [(0xD4 : UInt8), (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2]) ++ rest) =
      some (.vpaddq dst src1 src2, if ymmIsExt src2 then 5 else 4) := by
  cases hs2 : ymmIsExt src2 with
  | false =>
    have hbp := vex2_byte_props (ymmIsExt dst) src1
    have hmr := modrm_rr_props dst src2
    have hsrc2 : ymmOfExtLow3 false (ymmLow3 src2) = some src2 := by
      rw [← hs2]; exact ymm_of_ext_low3_self src2
    simp only [encodeVex256, Bool.not_false, ↓reduceIte,
      List.cons_append, List.nil_append, decodeExt3Only]
    simp only [hbp.1, hbp.2.1, hbp.2.2, hmr.1, hmr.2.1, hmr.2.2, decodeYmmFromUInt8_enc,
      beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, ymm_of_ext_low3_self, hsrc2]
  | true =>
    have hb1 := vex3_map1_b1_props (ymmIsExt dst)
    have hb2 := vex3_b2_props src1
    have hmr := modrm_rr_props dst src2
    have hsrc2 : ymmOfExtLow3 true (ymmLow3 src2) = some src2 := by
      rw [← hs2]; exact ymm_of_ext_low3_self src2
    simp only [encodeVex256, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, decodeExt3Only]
    have hpp : ((1 : UInt8) &&& 0x03) = 0x01 := rfl
    simp only [hpp, hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2, hb2.1, hb2.2, hmr.1, hmr.2.1, hmr.2.2,
      decodeYmmFromUInt8_enc, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      ymm_of_ext_low3_self, hsrc2]

private theorem decodeExt3Only_vpxor (dst src1 src2 : YmmReg) (rest : List UInt8) :
    decodeExt3Only ((encodeVex256 (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 1 ++
      [(0xEF : UInt8), (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2]) ++ rest) =
      some (.vpxor dst src1 src2, if ymmIsExt src2 then 5 else 4) := by
  cases hs2 : ymmIsExt src2 with
  | false =>
    have hbp := vex2_byte_props (ymmIsExt dst) src1
    have hmr := modrm_rr_props dst src2
    have hsrc2 : ymmOfExtLow3 false (ymmLow3 src2) = some src2 := by
      rw [← hs2]; exact ymm_of_ext_low3_self src2
    simp only [encodeVex256, Bool.not_false, ↓reduceIte,
      List.cons_append, List.nil_append, decodeExt3Only]
    simp only [hbp.1, hbp.2.1, hbp.2.2, hmr.1, hmr.2.1, hmr.2.2, decodeYmmFromUInt8_enc,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, ymm_of_ext_low3_self, hsrc2,
      show ((0xEF : UInt8) == 0xD4) = false from rfl, Bool.false_eq_true]
  | true =>
    have hb1 := vex3_map1_b1_props (ymmIsExt dst)
    have hb2 := vex3_b2_props src1
    have hmr := modrm_rr_props dst src2
    have hsrc2 : ymmOfExtLow3 true (ymmLow3 src2) = some src2 := by
      rw [← hs2]; exact ymm_of_ext_low3_self src2
    simp only [encodeVex256, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, decodeExt3Only]
    have hpp : ((1 : UInt8) &&& 0x03) = 0x01 := rfl
    simp only [hpp, hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2, hb2.1, hb2.2, hmr.1, hmr.2.1, hmr.2.2,
      decodeYmmFromUInt8_enc, beq_self_eq_true, Bool.and_self, Bool.true_and, ↓reduceIte,
      ymm_of_ext_low3_self, hsrc2, show ((0xEF : UInt8) == 0xD4) = false from rfl, Bool.false_eq_true]

private theorem decodeExt3Only_vpshufb (dst src1 src2 : YmmReg) (rest : List UInt8) :
    decodeExt3Only (
      [0xC4,
       (if ymmIsExt dst then (0x00 : UInt8) else 0x80) ||| 0x40 |||
         (if ymmIsExt src2 then (0x00 : UInt8) else 0x20) ||| 0x02,
       (((0x0F : UInt8) - (ymmEnc src1 &&& 0x0F)) <<< 3) ||| 0x04 ||| 0x01,
       0x00,
       (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2] ++ rest) =
      some (.vpshufb dst src1 src2, 5) := by
  have hb1 := vex3_map2_b1_props (ymmIsExt dst) (ymmIsExt src2)
  have hb2 := vex3_b2_props src1
  have hmr := modrm_rr_props dst src2
  simp only [List.cons_append, List.nil_append, decodeExt3Only]
  simp only [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2, hb2.1, hb2.2, hmr.1, hmr.2.1, hmr.2.2,
    decodeYmmFromUInt8_enc, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    ymm_of_ext_low3_self, show ((2 : UInt8) == 1) = false from rfl, Bool.false_and,
    Bool.false_eq_true]

private theorem decodeExt3Only_not_vex_head (b0 : UInt8) (tail : List UInt8)
    (h5 : b0 ≠ 0xC5) (h4 : b0 ≠ 0xC4) :
    decodeExt3Only (b0 :: tail) = none := by
  unfold decodeExt3Only
  split
  · next b1 op modrm rest heq =>
    have := List.cons.inj heq
    exact False.elim (h5 this.1)
  · next b1 b2 op modrm rest heq =>
    have := List.cons.inj heq
    exact False.elim (h4 this.1)
  · rfl

private theorem rex_imul_not_vex (rE bE : Bool) :
    let rex : UInt8 := (0x48 : UInt8) ||| (if rE then 0x04 else 0) ||| (if bE then 0x01 else 0)
    rex ≠ 0xC5 ∧ rex ≠ 0xC4 := by
  cases rE <;> cases bE <;> decide

private theorem alu32_head_not_vex (op : ExtAlu32Op) (sE dE : Bool) :
    (if sE || dE then
      ((0x40 : UInt8) ||| (if sE then 0x04 else 0) ||| (if dE then 0x01 else 0))
     else NobleNativeExt.alu32Opcode op) ≠ 0xC5 ∧
    (if sE || dE then
      ((0x40 : UInt8) ||| (if sE then 0x04 else 0) ||| (if dE then 0x01 else 0))
     else NobleNativeExt.alu32Opcode op) ≠ 0xC4 := by
  cases op <;> cases sE <;> cases dE <;> decide

private theorem vex2_pp2_not_pp1 (rE : Bool) :
    (((if rE then (0x00 : UInt8) else 0x80) ||| (((0x0F : UInt8) - (0 &&& 0x0F)) <<< 3 ||| 0x04 ||| (2 &&& 0x03))) &&& 0x07 == 0x05) = false := by
  cases rE <;> decide

private theorem vex3_pp2_not_pp1 :
    (((((0x0F : UInt8) - (0 &&& 0x0F)) <<< 3 ||| 0x04 ||| (2 &&& 0x03)) &&& 0x87) == 0x05) = false := by
  decide

private theorem decodeExt3Only_vex_pp2_none (rE bE : Bool) (tail : List UInt8) :
    decodeExt3Only (encodeVex256 rE bE 0 2 ++ tail) = none := by
  cases bE with
  | false =>
    cases tail with
    | nil => cases rE <;> rfl
    | cons a tail1 =>
      cases tail1 with
      | nil => cases rE <;> rfl
      | cons b tail2 =>
        simp only [encodeVex256, Bool.not_false, ↓reduceIte, List.cons_append, List.nil_append,
          decodeExt3Only, vex2_pp2_not_pp1 rE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | true =>
    cases tail with
    | nil => cases rE <;> rfl
    | cons a tail1 =>
      cases tail1 with
      | nil => cases rE <;> rfl
      | cons b tail2 =>
        simp only [encodeVex256, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, decodeExt3Only, vex3_pp2_not_pp1, Bool.and_false, Bool.false_and,
          ↓reduceIte]

private theorem decodeExt3Only_vex_pp1_op_none (rE bE : Bool) (vvvv : UInt8) (op modrm : UInt8)
    (rest : List UInt8) (hD4 : op ≠ 0xD4) (hEF : op ≠ 0xEF) :
    decodeExt3Only (encodeVex256 rE bE vvvv 1 ++ [op, modrm] ++ rest) = none := by
  have hD4b : (op == 0xD4) = false := beq_false_of_ne hD4
  have hEFb : (op == 0xEF) = false := beq_false_of_ne hEF
  cases bE <;> cases rE <;>
    simp only [encodeVex256, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, decodeExt3Only]
  · split
    · split <;> simp [hD4b, hEFb]
    · rfl
  · split
    · split <;> simp [hD4b, hEFb]
    · rfl
  · have hm : (((0x80 : UInt8) ||| 0x41) &&& 0x1F == 2) = false := by decide
    split
    · split <;> simp only [hD4b, hEFb, hm, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · rfl
  · have hm : (((0x00 : UInt8) ||| 0x41) &&& 0x1F == 2) = false := by decide
    split
    · split <;> simp only [hD4b, hEFb, hm, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · rfl

private theorem decodeExt3Only_encodeExt2Only_none (i : Ext2Inst) (bs rest : List UInt8)
    (henc : encodeExt2Only i = some bs) :
    decodeExt3Only (bs ++ rest) = none := by
  cases i with
  | base _ => cases henc
  | imulRegImm32 dst src imm =>
    cases henc
    have hnv := rex_imul_not_vex dst.isExt src.isExt
    exact decodeExt3Only_not_vex_head _ _ hnv.1 hnv.2
  | imulMemImm32 dst base disp imm =>
    cases henc
    have hnv := rex_imul_not_vex dst.isExt base.isExt
    exact decodeExt3Only_not_vex_head _ _ hnv.1 hnv.2
  | rol64Imm8 r imm =>
    cases henc
    cases r.isExt <;> exact decodeExt3Only_not_vex_head _ _ (by decide) (by decide)
  | rol64Cl r =>
    cases henc
    cases r.isExt <;> exact decodeExt3Only_not_vex_head _ _ (by decide) (by decide)
  | alu32RR op dst src =>
    have hnv := alu32_head_not_vex op src.isExt dst.isExt
    simp only [encodeExt2Only] at henc
    split at henc
    · next h =>
      cases henc
      simp only [h] at hnv
      exact decodeExt3Only_not_vex_head _ _ hnv.1 hnv.2
    · next h =>
      cases henc
      simp only [h] at hnv
      exact decodeExt3Only_not_vex_head _ _ hnv.1 hnv.2
  | shl32Imm8 r imm =>
    simp only [encodeExt2Only] at henc
    cases h : r.isExt <;> simp only [h, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at henc <;>
      subst henc <;> exact decodeExt3Only_not_vex_head _ _ (by decide) (by decide)
  | shr32Imm8 r imm =>
    simp only [encodeExt2Only] at henc
    cases h : r.isExt <;> simp only [h, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at henc <;>
      subst henc <;> exact decodeExt3Only_not_vex_head _ _ (by decide) (by decide)
  | shl32Cl r =>
    simp only [encodeExt2Only] at henc
    cases h : r.isExt <;> simp only [h, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at henc <;>
      subst henc <;> exact decodeExt3Only_not_vex_head _ _ (by decide) (by decide)
  | shr32Cl r =>
    simp only [encodeExt2Only] at henc
    cases h : r.isExt <;> simp only [h, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at henc <;>
      subst henc <;> exact decodeExt3Only_not_vex_head _ _ (by decide) (by decide)
  | bswap32 r =>
    simp only [encodeExt2Only] at henc
    cases h : r.isExt <;> simp only [h, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at henc <;>
      subst henc <;> exact decodeExt3Only_not_vex_head _ _ (by decide) (by decide)
  | bswap64 r =>
    cases henc
    cases r.isExt <;> exact decodeExt3Only_not_vex_head _ _ (by decide) (by decide)
  | vmovdquLoad dst base disp =>
    cases henc
    simpa [List.append_assoc] using decodeExt3Only_vex_pp2_none (ymmIsExt dst) base.isExt _
  | vmovdquStore base disp src =>
    cases henc
    simpa [List.append_assoc] using decodeExt3Only_vex_pp2_none (ymmIsExt src) base.isExt _
  | vpcmpeqb dst src1 src2 =>
    cases henc
    exact decodeExt3Only_vex_pp1_op_none (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 0x74 _ rest
      (by decide) (by decide)
  | vpmovmskb dst src =>
    cases henc
    exact decodeExt3Only_vex_pp1_op_none dst.isExt (ymmIsExt src) 0 0xD7 _ rest
      (by decide) (by decide)
  | vzeroupper =>
    cases henc
    cases rest with
    | nil => rfl
    | cons _ _ => rfl
  | callRel32 rel =>
    cases henc
    exact decodeExt3Only_not_vex_head _ _ (by decide) (by decide)

/-- **Universal Roundtrip Theorem for ALL `Ext3Inst` (`vpaddq`, `vpxor`, `vpshufb`, AND every `.ext2`):**
    handles BOTH new AVX2 instructions AND `.ext2 _` via `decodeExt2Inst_encodeExt2Only`! -/
theorem decodeExt3Inst_roundtrip (inst : Ext3Inst) (bs rest : List UInt8)
    (hnoRbpZero : ∀ i d b disp, inst = .ext2 i →
      (i = .imulMemImm32 d b disp 0 ∨ (∃ imm, i = .imulMemImm32 d b disp imm) ∨
       (∃ y, i = .vmovdquLoad y b disp) ∨ (∃ y, i = .vmovdquStore b disp y)) →
      ¬ (b.low3 = 5 ∧ disp = .zero))
    (henc : encodeExt3Only inst = some bs) :
    decodeExt3Inst (bs ++ rest) = some (inst, bs.length) := by
  cases inst with
  | ext2 i =>
    have hnone : decodeExt3Only (bs ++ rest) = none :=
      decodeExt3Only_encodeExt2Only_none i bs rest henc
    have hdec2 : decodeExt2Inst (bs ++ rest) = some (i, bs.length) :=
      decodeExt2Inst_encodeExt2Only rest (fun d b disp h => hnoRbpZero i d b disp rfl h) henc
    simp only [decodeExt3Inst, hnone, hdec2, Option.map_some]
  | vpaddq dst src1 src2 =>
    simp only [encodeExt3Only, Option.some.injEq] at henc; subst henc
    simp only [decodeExt3Inst, decodeExt3Only_vpaddq]
    cases ymmIsExt src2 <;> simp [encodeVex256]
  | vpxor dst src1 src2 =>
    simp only [encodeExt3Only, Option.some.injEq] at henc; subst henc
    simp only [decodeExt3Inst, decodeExt3Only_vpxor]
    cases ymmIsExt src2 <;> simp [encodeVex256]
  | vpshufb dst src1 src2 =>
    simp only [encodeExt3Only, Option.some.injEq] at henc; subst henc
    simp only [decodeExt3Inst, decodeExt3Only_vpshufb]
    rfl

/-- Backwards-compatible specialization of `decodeExt3Inst_roundtrip` for new AVX2 ops. -/
theorem decodeExt3Inst_avx2_roundtrip (inst : Ext3Inst) (bs rest : List UInt8)
    (hnew : match inst with | .vpaddq .. | .vpxor .. | .vpshufb .. => True | .ext2 _ => False)
    (henc : encodeExt3Only inst = some bs) :
    decodeExt3Inst (bs ++ rest) = some (inst, bs.length) :=
  decodeExt3Inst_roundtrip inst bs rest
    (fun _ _ _ _ heq _ => by subst heq; exact False.elim hnew) henc

/-- Bit-exact `llvm-mc 21.1.8` parity check for `vpaddq`, `vpxor`, `vpshufb`, `bswap`, `rol`, `imul-imm32`. -/
theorem ext3_llvm_mc_21_1_8_encoding_parity :
    encodeExt3Only (.vpaddq .ymm2 .ymm0 .ymm1) = some [0xC5, 0xFD, 0xD4, 0xD1] ∧
    encodeExt3Only (.vpaddq .ymm10 .ymm8 .ymm9) = some [0xC4, 0x41, 0x3D, 0xD4, 0xD1] ∧
    encodeExt3Only (.vpxor .ymm2 .ymm0 .ymm1) = some [0xC5, 0xFD, 0xEF, 0xD1] ∧
    encodeExt3Only (.vpshufb .ymm2 .ymm0 .ymm1) = some [0xC4, 0xE2, 0x7D, 0x00, 0xD1] ∧
    encodeExt3Only (.ext2 (.bswap64 .rax)) = some [0x48, 0x0F, 0xC8] ∧
    encodeExt3Only (.ext2 (.bswap32 .rax)) = some [0x0F, 0xC8] ∧
    encodeExt3Only (.ext2 (.rol64Imm8 .rax 13)) = some [0x48, 0xC1, 0xC0, 0x0D] ∧
    encodeExt3Only (.ext2 (.imulRegImm32 .rax .rsi 0x12345678#32)) =
      some [0x48, 0x69, 0xC6, 0x78, 0x56, 0x34, 0x12] := by
  decide

/-! ============================================================================
    SECTION 3: `Ext3Inst` Execution, Direct AVX2 Refinement & Compositional
    Arbitrary-Chain `call_sw` Validator with YMM Havoc, `stackMem0`, 16B Align
    ============================================================================ -/

/-- Callee contract alias for `Ext3` linked programs. -/
abbrev Ext3Callee := CalleeRegionContract

/-- Closed-form program representation for `Ext3` with explicit caller layout and callee table. -/
structure Ext3Prog where
  layout    : Layout
  codeBytes : List UInt8
  callees   : List Ext3Callee

/-- Decode a complete raw x86-64 `Ext3Inst` byte buffer into `(pc, inst, len)` triples. -/
def decodeExt3ProgLoop : Nat → Nat → List UInt8 → Option (List (Nat × Ext3Inst × Nat))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, pc, bs =>
    match decodeExt3Inst bs with
    | none => none
    | some (inst, len) =>
      if len == 0 || bs.length < len then none
      else
        (decodeExt3ProgLoop fuel (pc + len) (bs.drop len)).map fun rest =>
          (pc, inst, len) :: rest

def decodeExt3Prog (bs : List UInt8) : Option (List (Nat × Ext3Inst × Nat)) :=
  decodeExt3ProgLoop bs.length 0 bs

/-- Closed-form inclusive instruction bound across an arbitrary sequence of `call_sw` invocations
    (ZERO existential `∃ N`!). -/
def callChainInclusiveSteps (S : Nat) : List Ext3Callee → Nat
  | [] => 0
  | c :: rest => (1 + c.stepBoundFn S + 1) + callChainInclusiveSteps S rest

/-- Closed-form concrete fuel bound for an `Ext3Prog` (ZERO existential `∃ fuel`!):
    combines decoded instruction count with `callChainInclusiveSteps S P.callees`. -/
def concreteFuelBound (P : Ext3Prog) (S : Nat) : Nat :=
  match decodeExt3Prog P.codeBytes with
  | none => callChainInclusiveSteps S P.callees
  | some decoded => decoded.length + callChainInclusiveSteps S P.callees

theorem callChainInclusiveSteps_le_concreteFuelBound (P : Ext3Prog) (S : Nat) :
    callChainInclusiveSteps S P.callees ≤ concreteFuelBound P S := by
  unfold concreteFuelBound
  cases decodeExt3Prog P.codeBytes with
  | none => exact Nat.le_refl _
  | some decoded => dsimp only; omega

/-- Closed-form non-existential peak stack bound across a caller frame `callerFrame` and
    an arbitrary chain of `call_sw` callees (`max_i (callerFrame + 8 + c_i.peakStackFn S)`). -/
def callChainPeakStack (callerFrame S : Nat) : List Ext3Callee → Nat
  | [] => callerFrame
  | c :: rest => max (callerFrame + 8 + c.peakStackFn S) (callChainPeakStack callerFrame S rest)

/-- Exact single `call_sw` step with:
    - caller frame `L` and explicit System V 16-byte stack alignment `(st.cpu.r .rsp).toNat % 16 == 0`,
    - concrete stack headroom check `L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat`,
    - arbitrary caller-saved GPR `havoc` AND full volatile System V `ymm0..ymm15` havoc (`ymmHavoc`),
    - concrete inclusive step charge `1 + c.stepBoundFn S + 1`. -/
def stepCallSwContract (L : Layout) (a : Call) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile)
    (callIdx : Nat) (st : Ext2State) (nextPC : Nat) (c : Ext3Callee) :
    Option (Ext2State × Nat) :=
  if st.cpu.ok && (st.cpu.r .rsp == a.sp - w L.frame) &&
     decide ((st.cpu.r .rsp).toNat % 16 == 0) &&
     decide (L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat) &&
     c.calleeSavedPreserved && c.framePreserved &&
     decide (c.arity ≤ 4) && regionsWritable a.regions c.writableRegions then
    match c.execSpec (st.cpu.r .rdi) (st.cpu.r .rsi) (st.cpu.r .rdx) (st.cpu.r .rcx) st.cpu.heap with
    | none => none
    | some (rv, h') =>
      let r' : RegFile := fun q =>
        if q == .rax then rv
        else if q.isSysVPreserved then st.cpu.r q
        else havoc callIdx q
      some ({ cpu := { st.cpu with pc := nextPC, r := r', flags := none, heap := h', ok := true },
              ymm := ymmHavoc callIdx },
            1 + c.stepBoundFn S + 1)
  else none

/-- Exact single-step operational semantics for `Ext3Inst`, directly unifying:
    - AVX2 256-bit `vpaddq`, `vpxor`, `vpshufb` (Section 1 `vpaddq256`/`vpxor256`/`vpshufb256`),
    - `callRel32` via `stepCallSwContract` (with volatile System V `ymm0..15` havoc & 16-byte align),
    - all `Ext2Inst` scalar & `vmovdqu` instructions (`stepExt2Inst`). -/
def stepExt3Inst (L : Layout) (a : Call) (callees : List Ext3Callee) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (callIdx : Nat)
    (st : Ext2State) (nextPC : Nat) : Ext3Inst → Ext2State × Nat × Nat
  | .ext2 (.callRel32 rel) =>
    match applyRel32 nextPC rel with
    | none => ({ st with cpu := { st.cpu with ok := false } }, 1, callIdx)
    | some target =>
      match findCallee2ByPC callees 0 target with
      | none => ({ st with cpu := { st.cpu with ok := false } }, 1, callIdx)
      | some (_, c) =>
        match stepCallSwContract L a S havoc ymmHavoc callIdx st nextPC c with
        | none => ({ st with cpu := { st.cpu with ok := false } }, 1, callIdx)
        | some (st', cost) => (st', cost, callIdx + 1)
  | .ext2 i => stepExt2Inst L a callees S havoc callIdx st nextPC i
  | .vpaddq dst src1 src2 =>
    let res := vpaddq256 (st.ymm src1) (st.ymm src2)
    ({ cpu := { st.cpu with pc := nextPC },
       ymm := fun q => if q == dst then res else st.ymm q }, 1, callIdx)
  | .vpxor dst src1 src2 =>
    let res := vpxor256 (st.ymm src1) (st.ymm src2)
    ({ cpu := { st.cpu with pc := nextPC },
       ymm := fun q => if q == dst then res else st.ymm q }, 1, callIdx)
  | .vpshufb dst src1 src2 =>
    let res := vpshufb256 (st.ymm src1) (st.ymm src2)
    ({ cpu := { st.cpu with pc := nextPC },
       ymm := fun q => if q == dst then res else st.ymm q }, 1, callIdx)

/-- Execute a straight-line sequence of `Ext3Inst` instructions via `stepExt3Inst`. -/
def execExt3List (L : Layout) (a : Call) (callees : List Ext3Callee) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) :
    Nat → Ext2State → List Ext3Inst → Ext2State × Nat × Nat
  | callIdx, st, [] => (st, 0, callIdx)
  | callIdx, st, inst :: rest =>
    let (st1, c1, idx1) := stepExt3Inst L a callees S havoc ymmHavoc callIdx st (st.cpu.pc + 1) inst
    let (st2, c2, idx2) := execExt3List L a callees S havoc ymmHavoc idx1 st1 rest
    (st2, c1 + c2, idx2)

/-- **Direct Machine-to-Scalar AVX2 `vpaddq` Refinement Theorem:**
    Executing the 4-instruction `Ext3Inst` sequence
    `[vmovdquLoad ymm0 [rA], vmovdquLoad ymm1 [rB], vpaddq ymm2 ymm0 ymm1, vmovdquStore [rD] ymm2]`
    through `stepExt3Inst` directly refines `scalar4BinLoop (· + ·)` via Section 1's
    `avx2_vpaddq_refines_scalar4`! -/
theorem stepExt3_vpaddq_refines_scalar4
    (L : Layout) (a : Call) (callees : List Ext3Callee) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (callIdx : Nat)
    (st : Ext2State) (rA rB rD : Gpr) {oA oB oD : Nat} {wrA wrB : Bool} {vA vB : Ymm}
    (hlocA : locate a.regions 0 (st.cpu.r rA).toNat 32 = some (oA, wrA))
    (hlocB : locate a.regions 0 (st.cpu.r rB).toNat 32 = some (oB, wrB))
    (hlocD : locate a.regions 0 (st.cpu.r rD).toNat 32 = some (oD, true))
    (hA : loadBytes256 st.cpu.heap oA = some vA)
    (hB : loadBytes256 st.cpu.heap oB = some vB)
    (hszA : oA + 32 ≤ st.cpu.heap.size)
    (hszB : oB + 32 ≤ st.cpu.heap.size)
    (hszD : oD + 32 ≤ st.cpu.heap.size)
    (hdisjA : disjoint32 oD oA) (hdisjB : disjoint32 oD oB) :
    let res := execExt3List L a callees S havoc ymmHavoc callIdx st
      [.ext2 (.vmovdquLoad .ymm0 rA .zero),
       .ext2 (.vmovdquLoad .ymm1 rB .zero),
       .vpaddq .ymm2 .ymm0 .ymm1,
       .ext2 (.vmovdquStore rD .zero .ymm2)]
    res.1.cpu.ok = st.cpu.ok ∧
    res.2.1 = 4 ∧
    some res.1.cpu.heap = scalar4BinLoop (· + ·) oA oB oD st.cpu.heap := by
  have hdisp0 : ExtDispKind.zero.toW = 0#64 := rfl
  simp only [execExt3List, stepExt3Inst, stepExt2Inst, hdisp0, BitVec.add_zero,
    hlocA, hlocB, hlocD, hA, hB]
  refine ⟨trivial, trivial, ?_⟩
  have hne10 : (YmmReg.ymm0 == YmmReg.ymm1) = false := rfl
  have href := avx2_vpaddq_refines_scalar4 oA oB oD st.cpu.heap hA hB hszA hszB hszD hdisjA hdisjB
  simp only [avx2BinStep, hA, hB] at href
  simpa [hne10] using href

/-- **Direct Machine-to-Scalar AVX2 `vpxor` Refinement Theorem:**
    Executing `[vmovdquLoad ymm0 [rA], vmovdquLoad ymm1 [rB], vpxor ymm2 ymm0 ymm1, vmovdquStore [rD] ymm2]`
    through `stepExt3Inst` directly refines `scalar4BinLoop (· ^^^ ·)` via `avx2_vpxor_refines_scalar4`! -/
theorem stepExt3_vpxor_refines_scalar4
    (L : Layout) (a : Call) (callees : List Ext3Callee) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (callIdx : Nat)
    (st : Ext2State) (rA rB rD : Gpr) {oA oB oD : Nat} {wrA wrB : Bool} {vA vB : Ymm}
    (hlocA : locate a.regions 0 (st.cpu.r rA).toNat 32 = some (oA, wrA))
    (hlocB : locate a.regions 0 (st.cpu.r rB).toNat 32 = some (oB, wrB))
    (hlocD : locate a.regions 0 (st.cpu.r rD).toNat 32 = some (oD, true))
    (hA : loadBytes256 st.cpu.heap oA = some vA)
    (hB : loadBytes256 st.cpu.heap oB = some vB)
    (hszA : oA + 32 ≤ st.cpu.heap.size)
    (hszB : oB + 32 ≤ st.cpu.heap.size)
    (hszD : oD + 32 ≤ st.cpu.heap.size)
    (hdisjA : disjoint32 oD oA) (hdisjB : disjoint32 oD oB) :
    let res := execExt3List L a callees S havoc ymmHavoc callIdx st
      [.ext2 (.vmovdquLoad .ymm0 rA .zero),
       .ext2 (.vmovdquLoad .ymm1 rB .zero),
       .vpxor .ymm2 .ymm0 .ymm1,
       .ext2 (.vmovdquStore rD .zero .ymm2)]
    res.1.cpu.ok = st.cpu.ok ∧
    res.2.1 = 4 ∧
    some res.1.cpu.heap = scalar4BinLoop (· ^^^ ·) oA oB oD st.cpu.heap := by
  have hdisp0 : ExtDispKind.zero.toW = 0#64 := rfl
  simp only [execExt3List, stepExt3Inst, stepExt2Inst, hdisp0, BitVec.add_zero,
    hlocA, hlocB, hlocD, hA, hB]
  refine ⟨trivial, trivial, ?_⟩
  have hne10 : (YmmReg.ymm0 == YmmReg.ymm1) = false := rfl
  have href := avx2_vpxor_refines_scalar4 oA oB oD st.cpu.heap hA hB hszA hszB hszD hdisjA hdisjB
  simp only [avx2BinStep, hA, hB] at href
  simpa [hne10] using href

/-- **Direct Machine-to-Scalar AVX2 `vpshufb` 4×u64 `bswap64` Refinement Theorem:**
    Executing `[vmovdquLoad ymm0 [rA], vpshufb ymm2 ymm0 ymm3, vmovdquStore [rD] ymm2]`
    with `st.ymm .ymm3 = bswap64Mask256` directly refines `scalar4UnaryLoop bswap64` via
    `avx2_vpshufb_bswap64_refines_scalar4`! -/
theorem stepExt3_vpshufb_bswap64_refines_scalar4
    (L : Layout) (a : Call) (callees : List Ext3Callee) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (callIdx : Nat)
    (st : Ext2State) (rA rD : Gpr) {oA oD : Nat} {wrA : Bool} {vA : Ymm}
    (hmask : st.ymm .ymm3 = bswap64Mask256)
    (hlocA : locate a.regions 0 (st.cpu.r rA).toNat 32 = some (oA, wrA))
    (hlocD : locate a.regions 0 (st.cpu.r rD).toNat 32 = some (oD, true))
    (hA : loadBytes256 st.cpu.heap oA = some vA)
    (hszA : oA + 32 ≤ st.cpu.heap.size)
    (hszD : oD + 32 ≤ st.cpu.heap.size)
    (hdisjA : disjoint32 oD oA) :
    let res := execExt3List L a callees S havoc ymmHavoc callIdx st
      [.ext2 (.vmovdquLoad .ymm0 rA .zero),
       .vpshufb .ymm2 .ymm0 .ymm3,
       .ext2 (.vmovdquStore rD .zero .ymm2)]
    res.1.cpu.ok = st.cpu.ok ∧
    res.2.1 = 3 ∧
    some res.1.cpu.heap = scalar4UnaryLoop bswap64 oA oD st.cpu.heap := by
  have hdisp0 : ExtDispKind.zero.toW = 0#64 := rfl
  simp only [execExt3List, stepExt3Inst, stepExt2Inst, hdisp0, BitVec.add_zero,
    hlocA, hlocD, hA]
  refine ⟨trivial, trivial, ?_⟩
  have hne30 : (YmmReg.ymm3 == YmmReg.ymm0) = false := rfl
  have href := avx2_vpshufb_bswap64_refines_scalar4 oA oD st.cpu.heap hA hszA hszD hdisjA
  simp only [avx2UnaryStep, hA] at href
  simpa [hne30, hmask] using href

/-- Transitivity of `ExtHeapFootprint` when composing `call_sw` invocations into a union
    allowed-write list `allowed`. -/
theorem extHeapFootprint_trans {rs : List Region} {allowed : List Nat} {h0 h1 h2 : Buf}
    (hf1 : ExtHeapFootprint rs allowed h0 h1)
    (hf2 : ExtHeapFootprint rs allowed h1 h2) :
    ExtHeapFootprint rs allowed h0 h2 :=
  ⟨hf2.1.trans hf1.1, fun o ridx wr hloc hcond => (hf2.2 o ridx wr hloc hcond).trans (hf1.2 o ridx wr hloc hcond)⟩

/-- Widening of `ExtHeapFootprint` from a callee's `c.writableRegions` to a caller's `allowed` list. -/
theorem extHeapFootprint_widen {rs : List Region} {sub sup : List Nat} {h0 h1 : Buf}
    (hsub : sub.all sup.contains = true)
    (hf : ExtHeapFootprint rs sub h0 h1) :
    ExtHeapFootprint rs sup h0 h1 :=
  ⟨hf.1, fun o ridx wr hloc hcond => by
    apply hf.2 o ridx wr hloc
    rcases hcond with hro | hnotSup
    · exact Or.inl hro
    · right
      intro hmem
      have hall := List.all_eq_true.mp hsub
      have hsupC : sup.contains ridx = true := hall ridx hmem
      have hsupMem : ridx ∈ sup := List.contains_iff_mem.mp hsupC
      exact hnotSup hsupMem⟩

/-- Execute an arbitrary-length chain of `call_sw` invocations (`List (Nat × Ext3Callee)`). -/
def execCallSwChain (P : Ext3Prog) (a : Call) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) :
    Nat → Ext2State → List (Nat × Ext3Callee) → Option (Ext2State × Nat)
  | _, st, [] => some (st, 0)
  | callIdx, st, (nextPC, c) :: rest =>
    match stepCallSwContract P.layout a S havoc ymmHavoc callIdx st nextPC c with
    | none => none
    | some (st1, ins1) =>
      match execCallSwChain P a S havoc ymmHavoc (callIdx + 1) st1 rest with
      | none => none
      | some (stFin, insRest) => some (stFin, ins1 + insRest)

/-- Spec-level execution trace for an arbitrary-length `call_sw` chain under SysV caller-saved
    register havoc. -/
inductive CallChainTraces (havoc : Nat → Gpr → W) :
    Nat → RegFile → Buf → List (Nat × Ext3Callee) → Buf → Prop where
  | nil (idx : Nat) (r : RegFile) (h : Buf) :
    CallChainTraces havoc idx r h [] h
  | cons (idx : Nat) (r : RegFile) (h0 h1 hFinal : Buf) (nextPC : Nat)
      (c : Ext3Callee) (rv : W) (rest : List (Nat × Ext3Callee)) :
    c.execSpec (r .rdi) (r .rsi) (r .rdx) (r .rcx) h0 = some (rv, h1) →
    CallChainTraces havoc (idx + 1)
      (fun q => if q == .rax then rv else if q.isSysVPreserved then r q else havoc idx q)
      h1 rest hFinal →
    CallChainTraces havoc idx r h0 ((nextPC, c) :: rest) hFinal

private theorem execCallSwChain_sound_aux
    (P : Ext3Prog) (a : Call) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile)
    (allowed : List Nat) (hFinal : Buf) :
    ∀ (chain : List (Nat × Ext3Callee)) (callIdx : Nat) (st0 : Ext2State),
      st0.cpu.ok = true →
      st0.cpu.r .rsp = a.sp - w P.layout.frame →
      (a.sp - w P.layout.frame).toNat % 16 = 0 →
      st0.cpu.heap.size = total a.regions →
      callChainPeakStack P.layout.frame S (chain.map Prod.snd) ≤ a.sp.toNat →
      (∀ p ∈ chain, CalleeRegionCertified a.regions p.2) →
      (∀ p ∈ chain, p.2.writableRegions.all allowed.contains = true) →
      CallChainTraces havoc callIdx st0.cpu.r st0.cpu.heap chain hFinal →
      ∃ stFin totalIns,
        execCallSwChain P a S havoc ymmHavoc callIdx st0 chain = some (stFin, totalIns) ∧
        totalIns = callChainInclusiveSteps S (chain.map Prod.snd) ∧
        stFin.cpu.ok = true ∧
        stFin.cpu.r .rsp = a.sp - w P.layout.frame ∧
        stFin.cpu.stack = st0.cpu.stack ∧
        (∀ r : Gpr, r.isSysVPreserved = true → stFin.cpu.r r = st0.cpu.r r) ∧
        (chain ≠ [] → stFin.cpu.flags = none ∧ stFin.ymm = ymmHavoc (callIdx + chain.length - 1)) ∧
        stFin.cpu.heap = hFinal ∧
        ExtHeapFootprint a.regions allowed st0.cpu.heap stFin.cpu.heap := by
  intro chain
  induction chain with
  | nil =>
    intro callIdx st0 hok0 hrsp0 _ _ _ _ _ htrace
    cases htrace with
    | nil =>
      refine ⟨st0, 0, rfl, rfl, hok0, hrsp0, rfl, fun _ _ => rfl, fun hne => False.elim (hne rfl),
        rfl, ExtHeapFootprint.refl _ _ _⟩
  | cons hd tl ih =>
    intro callIdx st0 hok0 hrsp0 halign hsz0 hpeak hcerts hallows htrace
    rcases hd with ⟨nextPC, c⟩
    cases htrace with
    | cons _ _ _ h1 _ _ _ rv _ hspec1 htraceRest =>
      have hcert1 : CalleeRegionCertified a.regions c := hcerts (nextPC, c) (List.Mem.head _)
      have hallow1 : c.writableRegions.all allowed.contains = true :=
        hallows (nextPC, c) (List.Mem.head _)
      have hpeak1 : P.layout.frame + 8 + c.peakStackFn S ≤ a.sp.toNat := by
        simp only [List.map_cons, callChainPeakStack] at hpeak; omega
      have hpeakRest : callChainPeakStack P.layout.frame S (tl.map Prod.snd) ≤ a.sp.toNat := by
        simp only [List.map_cons, callChainPeakStack] at hpeak; omega
      have hcond1 : (st0.cpu.ok && (st0.cpu.r .rsp == a.sp - w P.layout.frame) &&
          decide ((st0.cpu.r .rsp).toNat % 16 == 0) &&
          decide (P.layout.frame + 8 + c.peakStackFn S ≤ a.sp.toNat) &&
          c.calleeSavedPreserved && c.framePreserved &&
          decide (c.arity ≤ 4) && regionsWritable a.regions c.writableRegions) = true := by
        simp only [hok0, hrsp0, halign, beq_self_eq_true, decide_true, decide_eq_true hpeak1,
          hcert1.saved_ok, hcert1.frame_ok, decide_eq_true hcert1.arity_le4, hcert1.writable_ok,
          Bool.and_self]
      let r1 : RegFile := fun q =>
        if q == .rax then rv
        else if q.isSysVPreserved then st0.cpu.r q
        else havoc callIdx q
      let st1 : Ext2State :=
        { cpu := { st0.cpu with pc := nextPC, r := r1, flags := none, heap := h1, ok := true },
          ymm := ymmHavoc callIdx }
      have hstep1 : stepCallSwContract P.layout a S havoc ymmHavoc callIdx st0 nextPC c =
          some (st1, 1 + c.stepBoundFn S + 1) := by
        unfold stepCallSwContract
        rw [hcond1]; simp only [↓reduceIte, hspec1]; rfl
      have hr1_rsp : st1.cpu.r .rsp = a.sp - w P.layout.frame := by
        change (if (.rsp : Gpr) == .rax then rv else if Gpr.isSysVPreserved .rsp then st0.cpu.r .rsp else havoc callIdx .rsp) = _
        simpa [Gpr.isSysVPreserved] using hrsp0
      have hfp1 : ExtHeapFootprint a.regions allowed st0.cpu.heap h1 :=
        extHeapFootprint_widen hallow1 (hcert1.spec_footprint _ _ _ _ _ _ _ hsz0 hspec1)
      have hsz1 : st1.cpu.heap.size = total a.regions := hfp1.1.trans hsz0
      obtain ⟨stFin, insRest, hrunRest, hinsRest, hokFin, hrspFin, hstkFin, hsavedFin, hflagsYmmFin, hheapFin, hfpRest⟩ :=
        ih (callIdx + 1) st1 rfl hr1_rsp halign hsz1 hpeakRest
          (fun p hp => hcerts p (List.Mem.tail _ hp))
          (fun p hp => hallows p (List.Mem.tail _ hp))
          htraceRest
      refine ⟨stFin, (1 + c.stepBoundFn S + 1) + insRest, ?_, ?_, hokFin, hrspFin, hstkFin, ?_, ?_,
        hheapFin, extHeapFootprint_trans hfp1 hfpRest⟩
      · simp only [execCallSwChain, hstep1, hrunRest]
      · simp only [List.map_cons, callChainInclusiveSteps, hinsRest]
      · intro r hpres
        have h1eq : st1.cpu.r r = st0.cpu.r r := by
          have hne : (r == .rax) = false := by cases r <;> simp_all [Gpr.isSysVPreserved]
          change (if r == .rax then rv else if r.isSysVPreserved then st0.cpu.r r else havoc callIdx r) = st0.cpu.r r
          simp [hne, hpres]
        exact (hsavedFin r hpres).trans h1eq
      · intro _
        cases tl with
        | nil =>
          simp only [execCallSwChain, Option.some.injEq, Prod.mk.injEq] at hrunRest
          obtain ⟨rfl, _⟩ := hrunRest
          simp [st1]
        | cons hd2 tl2 =>
          have hne2 : (hd2 :: tl2) ≠ [] := List.cons_ne_nil _ _
          have hpair := hflagsYmmFin hne2
          have hidxEq : callIdx + 1 + (hd2 :: tl2).length - 1 = callIdx + ((nextPC, c) :: hd2 :: tl2).length - 1 := by
            simp only [List.length_cons]; omega
          rw [hidxEq] at hpair
          exact hpair

/-- **Compositional Arbitrary-Chain Multi-Function `call_sw` Theorem (`call_sw_compose_sound`):**
    For ANY `P : Ext3Prog`, ANY arbitrary chain `chain : List (Nat × Ext3Callee)` matching
    `P.callees`, required non-default `(stackMem0 : Mem)`, System V 16-byte stack alignment
    `(a.sp - w P.layout.frame).toNat % 16 = 0`, arbitrary SysV GPR `havoc`, and arbitrary
    volatile System V `ymm0..ymm15` `ymmHavoc`:
    1. Executes `execCallSwChain P a S havoc ymmHavoc 0 st0 chain` deterministically,
    2. Charges exact closed-form `callChainInclusiveSteps S P.callees ≤ concreteFuelBound P S`!
    3. Preserves ALL System V callee-saved GPRs (`rbx, rbp, r12..r15`), `rsp = a.sp - w P.layout.frame`
       (with 16-byte alignment), caller `stack` slots, AND `readMem64Le stackMem0 a.sp`!
    4. Clears flags AND havocs ALL volatile `ymm0..ymm15` on every non-empty chain!
    5. Composes `ExtHeapFootprint` into `allowed` and preserves EVERY read-only region byte-for-byte! -/
theorem call_sw_compose_sound
    (stackMem0 : Mem)
    {P : Ext3Prog} {a : Call} {S : Nat}
    {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {allowed : List Nat} {chain : List (Nat × Ext3Callee)}
    {st0 : Ext2State} {hFinal : Buf}
    (hstack0 : a.stackMem0 = stackMem0)
    (hchainEq : chain.map Prod.snd = P.callees)
    (hok0 : st0.cpu.ok = true)
    (hrsp0 : st0.cpu.r .rsp = a.sp - w P.layout.frame)
    (halign : (a.sp - w P.layout.frame).toNat % 16 = 0)
    (hsz0 : st0.cpu.heap.size = total a.regions)
    (hpeak : callChainPeakStack P.layout.frame S P.callees ≤ a.sp.toNat)
    (hcerts : ∀ c ∈ P.callees, CalleeRegionCertified a.regions c)
    (hallows : ∀ c ∈ P.callees, c.writableRegions.all allowed.contains = true)
    (htrace : CallChainTraces havoc 0 st0.cpu.r st0.cpu.heap chain hFinal) :
    ∃ stFin totalIns,
      execCallSwChain P a S havoc ymmHavoc 0 st0 chain = some (stFin, totalIns) ∧
      totalIns = callChainInclusiveSteps S P.callees ∧
      totalIns ≤ concreteFuelBound P S ∧
      stFin.cpu.ok = true ∧
      stFin.cpu.r .rsp = a.sp - w P.layout.frame ∧
      (stFin.cpu.r .rsp).toNat % 16 = 0 ∧
      stFin.cpu.stack = st0.cpu.stack ∧
      readMem64Le a.stackMem0 a.sp = readMem64Le stackMem0 a.sp ∧
      (∀ r : Gpr, r.isSysVPreserved = true → stFin.cpu.r r = st0.cpu.r r) ∧
      (chain ≠ [] → stFin.cpu.flags = none ∧ stFin.ymm = ymmHavoc (chain.length - 1)) ∧
      stFin.cpu.heap = hFinal ∧
      ExtHeapFootprint a.regions allowed st0.cpu.heap stFin.cpu.heap ∧
      (∀ p o, locate a.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem a stFin.cpu.heap p = callerVisibleMem a st0.cpu.heap p) := by
  have hpeak' : callChainPeakStack P.layout.frame S (chain.map Prod.snd) ≤ a.sp.toNat := by
    rwa [hchainEq]
  have hcerts' : ∀ p ∈ chain, CalleeRegionCertified a.regions p.2 := fun p hp =>
    hcerts p.2 (hchainEq ▸ List.mem_map_of_mem hp)
  have hallows' : ∀ p ∈ chain, p.2.writableRegions.all allowed.contains = true := fun p hp =>
    hallows p.2 (hchainEq ▸ List.mem_map_of_mem hp)
  obtain ⟨stFin, totalIns, hrun, hins, hokFin, hrspFin, hstkFin, hsavedFin, hfyFin, hheapFin, hfpFin⟩ :=
    execCallSwChain_sound_aux P a S havoc ymmHavoc allowed hFinal chain 0 st0
      hok0 hrsp0 halign hsz0 hpeak' hcerts' hallows' htrace
  rw [hchainEq] at hins
  refine ⟨stFin, totalIns, hrun, hins, hins ▸ callChainInclusiveSteps_le_concreteFuelBound P S,
    hokFin, hrspFin, hrspFin ▸ halign, hstkFin, by rw [hstack0], hsavedFin, ?_, hheapFin, hfpFin, ?_⟩
  · intro hne
    simpa [Nat.zero_add] using hfyFin hne
  · intro p o hloc
    have hli := locateIdx_snd a.regions 0 0 p.toNat 1
    cases h : locateIdx a.regions 0 0 p.toNat 1 with
    | none => rw [h] at hli; rw [hloc] at hli; cases hli
    | some q =>
      rcases q with ⟨ridx, o', wr'⟩
      rw [h] at hli; simp only [Option.map_some] at hli
      rw [hloc] at hli; cases hli
      exact hfpFin.preserves_callerVisibleMem h (Or.inl rfl)

/-! ============================================================================
    SECTION 4: E-Graph & Fact-Guided MIR Rewrite Certificate Soundness
    ============================================================================ -/

/-- Pure MIR binary ops modeled for rewrite certificate soundness. -/
inductive Mir3BinOp where
  | add | sub | mul | udiv | urem | band | bor | bxor | shl | shr | ult | ule | eq | ne
  deriving DecidableEq, Repr

/-- Pure MIR unary ops modeled for rewrite certificate soundness. -/
inductive Mir3UnaryOp where
  | neg | bitNot | bswap64
  deriving DecidableEq, Repr

/-- Pure MIR expressions over dense slot indices (`Nat`). -/
inductive Mir3Expr where
  | var   (slot : Nat)
  | lit   (v : W)
  | unary (op : Mir3UnaryOp) (e : Mir3Expr)
  | bin   (op : Mir3BinOp) (lhs rhs : Mir3Expr)
  deriving DecidableEq, Repr

/-- Value-pinned refinement facts anchored to dominating guards (mirrors `shared_ra::facts`). -/
inductive Mir3Fact where
  | range         (slot : Nat) (lo hi : W)
  | nonZero       (slot : Nat)
  | upperBoundVar (slot limit : Nat) (strict : Bool)
  deriving DecidableEq, Repr

/-- Structured MIR statements supporting LICM over bounded loops & fact-driven dead-branch elision. -/
inductive Mir3Stmt where
  | nop
  | assign     (dst : Nat) (e : Mir3Expr)
  | seq        (s1 s2 : Mir3Stmt)
  | ifNz       (cond : Mir3Expr) (thenBody elseBody : Mir3Stmt)
  | boundedFor (count : Nat) (iterSlot : Nat) (body : Mir3Stmt)
  deriving DecidableEq, Repr

/-- Closed enum of rewrite rules matching `crates/noble-lower/src/shared_ra/superopt.rs`. -/
inductive Mir3RewriteRule where
  | mulPow2ToShl    (k : Nat)
  | udivPow2ToShr   (k : Nat)
  | uremPow2ToBand  (k : Nat)
  | xorSelfZero
  | subSelfZero
  | addZeroRight
  | addZeroLeft
  | andZeroRight
  | orZeroRight
  | doubleNeg
  | doubleBitNot
  | doubleBswap64
  | licmHoist
  | deadBranchTrue  (factIdx : Nat)
  | deadBranchFalse (factIdx : Nat)
  | seqLeft         (inner : Mir3RewriteRule)
  | seqRight        (inner : Mir3RewriteRule)
  deriving DecidableEq, Repr

/-- Trapping 64-bit MIR binary evaluation: `udiv`/`urem` by `0` returns `none` (matching `mir.rs`!),
    while all total operations return `some v`. -/
def evalMir3BinOp : Mir3BinOp → W → W → Option W
  | .add,  x, y => some (x + y)
  | .sub,  x, y => some (x - y)
  | .mul,  x, y => some (x * y)
  | .udiv, x, y => if y == 0#64 then none else some (x / y)
  | .urem, x, y => if y == 0#64 then none else some (x % y)
  | .band, x, y => some (x &&& y)
  | .bor,  x, y => some (x ||| y)
  | .bxor, x, y => some (x ^^^ y)
  | .shl,  x, y => some (x <<< (y.toNat % 64))
  | .shr,  x, y => some (x >>> (y.toNat % 64))
  | .ult,  x, y => some (if x.toNat < y.toNat then 1#64 else 0#64)
  | .ule,  x, y => some (if x.toNat ≤ y.toNat then 1#64 else 0#64)
  | .eq,   x, y => some (if x == y then 1#64 else 0#64)
  | .ne,   x, y => some (if x != y then 1#64 else 0#64)

def evalMir3UnaryOp : Mir3UnaryOp → W → W
  | .neg,     x => 0#64 - x
  | .bitNot,  x => ~~~x
  | .bswap64, x => bswap64 x

def evalMir3Expr (env : Nat → W) : Mir3Expr → Option W
  | .var s       => some (env s)
  | .lit v       => some v
  | .unary op e  => (evalMir3Expr env e).map (evalMir3UnaryOp op)
  | .bin op a b  =>
    match evalMir3Expr env a, evalMir3Expr env b with
    | some va, some vb => evalMir3BinOp op va vb
    | _, _ => none

def updMir3 (env : Nat → W) (k : Nat) (v : W) : Nat → W :=
  fun i => if i == k then v else env i

def evalMir3Loop (iterSlot : Nat) (bodyEval : (Nat → W) → Option (Nat → W)) :
    Nat → Nat → (Nat → W) → Option (Nat → W)
  | 0, _, env => some env
  | rem + 1, cur, env =>
    match bodyEval (updMir3 env iterSlot (w cur)) with
    | none => none
    | some env1 => evalMir3Loop iterSlot bodyEval rem (cur + 1) env1

def evalMir3Stmt : Mir3Stmt → (Nat → W) → Option (Nat → W)
  | .nop, env => some env
  | .assign dst e, env => (evalMir3Expr env e).map (updMir3 env dst)
  | .seq s1 s2, env =>
    match evalMir3Stmt s1 env with
    | none => none
    | some env1 => evalMir3Stmt s2 env1
  | .ifNz cond t f, env =>
    match evalMir3Expr env cond with
    | none => none
    | some cv => if cv != 0#64 then evalMir3Stmt t env else evalMir3Stmt f env
  | .boundedFor count iterSlot body, env =>
    evalMir3Loop iterSlot (evalMir3Stmt body) count 0 env

/-- True iff `e` contains no potentially-trapping `udiv`/`urem` nodes (always evaluates to `some`). -/
def exprIsTotalPure : Mir3Expr → Bool
  | .var _ | .lit _ => true
  | .unary _ e => exprIsTotalPure e
  | .bin .udiv _ _ | .bin .urem _ _ => false
  | .bin _ a b => exprIsTotalPure a && exprIsTotalPure b

private theorem evalMir3Expr_total_some (e : Mir3Expr) (ht : exprIsTotalPure e = true)
    (env : Nat → W) : ∃ v, evalMir3Expr env e = some v := by
  induction e with
  | var s => exact ⟨env s, rfl⟩
  | lit v => exact ⟨v, rfl⟩
  | unary op a ih =>
    obtain ⟨v, hv⟩ := ih ht
    exact ⟨evalMir3UnaryOp op v, by simp [evalMir3Expr, hv]⟩
  | bin op a b iha ihb =>
    cases op with
    | udiv => cases ht
    | urem => cases ht
    | add | sub | mul | band | bor | bxor | shl | shr | ult | ule | eq | ne =>
      simp only [exprIsTotalPure, Bool.and_eq_true] at ht
      obtain ⟨va, hva⟩ := iha ht.1
      obtain ⟨vb, hvb⟩ := ihb ht.2
      simp only [evalMir3Expr, hva, hvb, evalMir3BinOp]
      exact ⟨_, rfl⟩

/-- Semantic truth of a value-pinned [`Mir3Fact`] in concrete environment `env`. -/
def factHolds (env : Nat → W) : Mir3Fact → Prop
  | .range s lo hi => lo.toNat ≤ (env s).toNat ∧ (env s).toNat ≤ hi.toNat
  | .nonZero s => env s ≠ 0#64
  | .upperBoundVar s lim true => (env s).toNat < (env lim).toNat
  | .upperBoundVar s lim false => (env s).toNat ≤ (env lim).toNat

def factsSat (facts : List Mir3Fact) (env : Nat → W) : Prop :=
  ∀ f ∈ facts, factHolds env f

/-- Slot read-set check (`exprReadsSlot e s = true` if `s` appears in `e`). -/
def exprReadsSlot : Mir3Expr → Nat → Bool
  | .var k, s => k == s
  | .lit _, _ => false
  | .unary _ e, s => exprReadsSlot e s
  | .bin _ a b, s => exprReadsSlot a s || exprReadsSlot b s

/-- Slot write-set check (`stmtWritesSlot st s = true` if `st` may assign to `s`). -/
def stmtWritesSlot : Mir3Stmt → Nat → Bool
  | .nop, _ => false
  | .assign d _, s => d == s
  | .seq s1 s2, s => stmtWritesSlot s1 s || stmtWritesSlot s2 s
  | .ifNz _ t f, s => stmtWritesSlot t s || stmtWritesSlot f s
  | .boundedFor _ iter body, s => (iter == s) || stmtWritesSlot body s

/-- True iff no slot read by `e` is written by `st` (or equal to `iterSlot`). -/
def exprInvariantUnder : Mir3Expr → Nat → Mir3Stmt → Bool
  | .var k, iter, body => (k != iter) && !stmtWritesSlot body k
  | .lit _, _, _ => true
  | .unary _ e, iter, body => exprInvariantUnder e iter body
  | .bin _ a b, iter, body => exprInvariantUnder a iter body && exprInvariantUnder b iter body

/-- Check whether `fact` proves `cond` is ALWAYS non-zero (`true`) or ALWAYS zero (`false`). -/
def factImpliesCond (fact : Mir3Fact) (cond : Mir3Expr) (expected : Bool) : Bool :=
  match fact, cond, expected with
  | .nonZero s, .var s', true => s == s'
  | .range s lo _, .var s', true => (s == s') && (0 < lo.toNat)
  | .range s lo hi, .var s', false => (s == s') && (lo == 0#64) && (hi == 0#64)
  | .range s _ hi, .bin .ult (.var s') (.lit lim), true => (s == s') && (hi.toNat < lim.toNat)
  | .range s lo _, .bin .ult (.var s') (.lit lim), false => (s == s') && (lim.toNat ≤ lo.toNat)
  | .range s _ hi, .bin .ule (.var s') (.lit lim), true => (s == s') && (hi.toNat ≤ lim.toNat)
  | .range s lo _, .bin .ule (.var s') (.lit lim), false => (s == s') && (lim.toNat < lo.toNat)
  | .upperBoundVar s lim true, .bin .ult (.var s') (.var lim'), true => (s == s') && (lim == lim')
  | .upperBoundVar s lim false, .bin .ule (.var s') (.var lim'), true => (s == s') && (lim == lim')
  | _, _, _ => false

/-- Decidable single-expression rewrite verifier (fail-closed: rejects invalid shift/overflow
    AND refuses to drop potentially-trapping `udiv`/`urem` subexpressions!). -/
def checkMirExprRewrite : Mir3RewriteRule → Mir3Expr → Mir3Expr → Bool
  | .mulPow2ToShl k, .bin .mul x (.lit c), .bin .shl x' (.lit sh) =>
    decide (1 ≤ k ∧ k < 64) && (x == x') && (c == (1#64 <<< k)) && (sh == w k)
  | .udivPow2ToShr k, .bin .udiv x (.lit c), .bin .shr x' (.lit sh) =>
    decide (1 ≤ k ∧ k < 64) && (x == x') && (c == (1#64 <<< k)) && (sh == w k)
  | .uremPow2ToBand k, .bin .urem x (.lit c), .bin .band x' (.lit m) =>
    decide (1 ≤ k ∧ k < 64) && (x == x') && (c == (1#64 <<< k)) && (m == (1#64 <<< k) - 1#64)
  | .xorSelfZero, .bin .bxor x y, .lit z => exprIsTotalPure x && (x == y) && (z == 0#64)
  | .subSelfZero, .bin .sub x y, .lit z => exprIsTotalPure x && (x == y) && (z == 0#64)
  | .addZeroRight, .bin .add x (.lit z), x' => (z == 0#64) && (x == x')
  | .addZeroLeft, .bin .add (.lit z) x, x' => (z == 0#64) && (x == x')
  | .andZeroRight, .bin .band x (.lit z), .lit z' => exprIsTotalPure x && (z == 0#64) && (z' == 0#64)
  | .orZeroRight, .bin .bor x (.lit z), x' => (z == 0#64) && (x == x')
  | .doubleNeg, .unary .neg (.unary .neg x), x' => x == x'
  | .doubleBitNot, .unary .bitNot (.unary .bitNot x), x' => x == x'
  | .doubleBswap64, .unary .bswap64 (.unary .bswap64 x), x' => x == x'
  | _, _, _ => false

/-- Decidable statement-level rewrite verifier covering expression rules, LICM hoisting,
    fact-justified dead-branch elision, and compositional `seq` congruence. -/
def checkMirRewriteRule (facts : List Mir3Fact) :
    Mir3RewriteRule → Mir3Stmt → Mir3Stmt → Bool
  | .licmHoist, .boundedFor count iter (.seq (.assign dst e) body),
      .seq (.assign dst' e') (.boundedFor count' iter' body') =>
    (0 < count) && (count == count') && (iter == iter') && (dst == dst') && (e == e') &&
    (body == body') && (dst != iter) && !exprReadsSlot e dst &&
    !stmtWritesSlot body dst && exprInvariantUnder e iter body
  | .deadBranchTrue fIdx, .ifNz cond t _, t' =>
    match facts[fIdx]? with
    | some f => (t == t') && factImpliesCond f cond true
    | none => false
  | .deadBranchFalse fIdx, .ifNz cond _ e, e' =>
    match facts[fIdx]? with
    | some f => (e == e') && factImpliesCond f cond false
    | none => false
  | .seqLeft inner, .seq a b, .seq a' b' =>
    (b == b') && checkMirRewriteRule facts inner a a'
  | .seqRight inner, .seq a b, .seq a' b' =>
    -- Only allow right-context rewrite when `a` does not mutate any slot mentioned in `facts`!
    let factsUntouched := facts.all fun f => match f with
      | .range s _ _ | .nonZero s => !stmtWritesSlot a s
      | .upperBoundVar s lim _ => !stmtWritesSlot a s && !stmtWritesSlot a lim
    (a == a') && factsUntouched && checkMirRewriteRule facts inner b b'
  | rule, .assign dst e1, .assign dst' e2 =>
    (dst == dst') && checkMirExprRewrite rule e1 e2
  | _, _, _ => false

/-- Decidable multi-step rewrite witness certificate checker (`s0 -> s1 -> ... -> sn`). -/
def checkMirRewriteWitness (facts : List Mir3Fact) :
    List (Mir3RewriteRule × Mir3Stmt) → Mir3Stmt → Mir3Stmt → Bool
  | [], cur, target => cur == target
  | (rule, next) :: rest, cur, target =>
    checkMirRewriteRule facts rule cur next && checkMirRewriteWitness facts rest next target

/-! ### Bitvector & Operational Soundness Lemmas for `checkMirRewriteWitness_sound` -/

private theorem bv64_pow2_toNat (k : Nat) (hk : k < 64) :
    (1#64 <<< k).toNat = 2 ^ k := by
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  simpa [Nat.shiftLeft_eq] using Nat.mod_eq_of_lt hlt

private theorem bv64_mul_pow2_eq_shl (x : W) (k : Nat) (hk : k < 64) :
    x * (1#64 <<< k) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv64_pow2_toNat k hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem bv64_udiv_pow2_eq_shr (x : W) (k : Nat) (hk : k < 64) :
    x / (1#64 <<< k) = x >>> k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, bv64_pow2_toNat k hk, Nat.shiftRight_eq_div_pow]

private theorem bv64_urem_pow2_eq_band (x : W) (k : Nat) (hk : k < 64) :
    x % (1#64 <<< k) = x &&& ((1#64 <<< k) - 1#64) := by
  have hmask : ((1#64 <<< k) - 1#64).toNat = 2 ^ k - 1 := by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
    rw [BitVec.toNat_sub, bv64_pow2_toNat k hk]
    simp only [BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv64_pow2_toNat k hk, BitVec.toNat_and, hmask]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat k).symm

private theorem bv64_pow2_ne_zero (k : Nat) (hk : k < 64) : (1#64 <<< k == 0#64) = false := by
  have h : (1#64 <<< k).toNat = 2 ^ k := bv64_pow2_toNat k hk
  have hpos : 0 < (1#64 <<< k).toNat := by rw [h]; exact Nat.two_pow_pos k
  cases heq : (1#64 <<< k == 0#64)
  · rfl
  · have : 1#64 <<< k = 0#64 := beq_iff_eq.mp heq
    rw [this] at hpos; simp at hpos

private theorem checkMirExprRewrite_sound {rule : Mir3RewriteRule} {e1 e2 : Mir3Expr}
    (hchk : checkMirExprRewrite rule e1 e2 = true) (env : Nat → W) :
    evalMir3Expr env e2 = evalMir3Expr env e1 := by
  cases rule with
  | mulPow2ToShl k =>
    cases e1 with
    | bin op x rhs =>
      cases op <;> try cases hchk
      cases rhs with
      | lit c =>
        cases e2 with
        | bin op2 x' rhs2 =>
          cases op2 <;> try cases hchk
          cases rhs2 with
          | lit sh =>
            simp only [checkMirExprRewrite, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
            obtain ⟨⟨⟨⟨_, hk⟩, rfl⟩, rfl⟩, rfl⟩ := hchk
            have hshMod : (w k).toNat % 64 = k := by
              simp only [w, BitVec.toNat_ofNat]
              have hlt : k < 2 ^ 64 := by omega
              rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hk]
            simp only [evalMir3Expr]
            cases evalMir3Expr env x with
            | none => rfl
            | some vx =>
              simp only [evalMir3BinOp, hshMod, Option.some.injEq]
              exact (bv64_mul_pow2_eq_shl vx k hk).symm
          | _ => cases hchk
        | _ => cases hchk
      | _ => cases hchk
    | _ => cases hchk
  | udivPow2ToShr k =>
    cases e1 with
    | bin op x rhs =>
      cases op <;> try cases hchk
      cases rhs with
      | lit c =>
        cases e2 with
        | bin op2 x' rhs2 =>
          cases op2 <;> try cases hchk
          cases rhs2 with
          | lit sh =>
            simp only [checkMirExprRewrite, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
            obtain ⟨⟨⟨⟨_, hk⟩, rfl⟩, rfl⟩, rfl⟩ := hchk
            have hshMod : (w k).toNat % 64 = k := by
              simp only [w, BitVec.toNat_ofNat]
              have hlt : k < 2 ^ 64 := by omega
              rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hk]
            simp only [evalMir3Expr]
            cases evalMir3Expr env x with
            | none => rfl
            | some vx =>
              simp only [evalMir3BinOp, hshMod, bv64_pow2_ne_zero k hk, Bool.false_eq_true,
                ↓reduceIte, Option.some.injEq]
              exact (bv64_udiv_pow2_eq_shr vx k hk).symm
          | _ => cases hchk
        | _ => cases hchk
      | _ => cases hchk
    | _ => cases hchk
  | uremPow2ToBand k =>
    cases e1 with
    | bin op x rhs =>
      cases op <;> try cases hchk
      cases rhs with
      | lit c =>
        cases e2 with
        | bin op2 x' rhs2 =>
          cases op2 <;> try cases hchk
          cases rhs2 with
          | lit m =>
            simp only [checkMirExprRewrite, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
            obtain ⟨⟨⟨⟨_, hk⟩, rfl⟩, rfl⟩, rfl⟩ := hchk
            simp only [evalMir3Expr]
            cases evalMir3Expr env x with
            | none => rfl
            | some vx =>
              simp only [evalMir3BinOp, bv64_pow2_ne_zero k hk, Bool.false_eq_true,
                ↓reduceIte, Option.some.injEq]
              exact (bv64_urem_pow2_eq_band vx k hk).symm
          | _ => cases hchk
        | _ => cases hchk
      | _ => cases hchk
    | _ => cases hchk
  | xorSelfZero =>
    cases e1 with
    | bin op x y =>
      cases op <;> try cases hchk
      cases e2 with
      | lit z =>
        simp only [checkMirExprRewrite, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨htot, rfl⟩, rfl⟩ := hchk
        obtain ⟨vx, hvx⟩ := evalMir3Expr_total_some x htot env
        simp [evalMir3Expr, hvx, evalMir3BinOp]
      | _ => cases hchk
    | _ => cases hchk
  | subSelfZero =>
    cases e1 with
    | bin op x y =>
      cases op <;> try cases hchk
      cases e2 with
      | lit z =>
        simp only [checkMirExprRewrite, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨htot, rfl⟩, rfl⟩ := hchk
        obtain ⟨vx, hvx⟩ := evalMir3Expr_total_some x htot env
        simp [evalMir3Expr, hvx, evalMir3BinOp]
      | _ => cases hchk
    | _ => cases hchk
  | addZeroRight =>
    cases e1 with
    | bin op x rhs =>
      cases op <;> try cases hchk
      cases rhs with
      | lit z =>
        simp only [checkMirExprRewrite, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        simp only [evalMir3Expr]
        cases evalMir3Expr env x <;> simp [evalMir3BinOp]
      | _ => cases hchk
    | _ => cases hchk
  | addZeroLeft =>
    cases e1 with
    | bin op lhs x =>
      cases op <;> try cases hchk
      cases lhs with
      | lit z =>
        simp only [checkMirExprRewrite, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        simp only [evalMir3Expr]
        cases evalMir3Expr env x <;> simp [evalMir3BinOp]
      | _ => cases hchk
    | _ => cases hchk
  | andZeroRight =>
    cases e1 with
    | bin op x rhs =>
      cases op <;> try cases hchk
      cases rhs with
      | lit z =>
        cases e2 with
        | lit z' =>
          simp only [checkMirExprRewrite, Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨⟨htot, rfl⟩, rfl⟩ := hchk
          obtain ⟨vx, hvx⟩ := evalMir3Expr_total_some x htot env
          simp [evalMir3Expr, hvx, evalMir3BinOp]
        | _ => cases hchk
      | _ => cases hchk
    | _ => cases hchk
  | orZeroRight =>
    cases e1 with
    | bin op x rhs =>
      cases op <;> try cases hchk
      cases rhs with
      | lit z =>
        simp only [checkMirExprRewrite, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        simp only [evalMir3Expr]
        cases evalMir3Expr env x <;> simp [evalMir3BinOp]
      | _ => cases hchk
    | _ => cases hchk
  | doubleNeg =>
    cases e1 with
    | unary op inner =>
      cases op <;> try cases hchk
      cases inner with
      | unary op2 x =>
        cases op2 <;> try cases hchk
        simp only [checkMirExprRewrite, beq_iff_eq] at hchk; subst hchk
        simp only [evalMir3Expr]
        cases evalMir3Expr env x with
        | none => rfl
        | some vx =>
          simp only [Option.map_some, evalMir3UnaryOp, Option.some.injEq]
          apply BitVec.eq_of_toNat_eq
          simp
      | _ => cases hchk
    | _ => cases hchk
  | doubleBitNot =>
    cases e1 with
    | unary op inner =>
      cases op <;> try cases hchk
      cases inner with
      | unary op2 x =>
        cases op2 <;> try cases hchk
        simp only [checkMirExprRewrite, beq_iff_eq] at hchk; subst hchk
        simp only [evalMir3Expr]
        cases evalMir3Expr env x with
        | none => rfl
        | some vx =>
          simp only [Option.map_some, evalMir3UnaryOp, Option.some.injEq]
          apply BitVec.eq_of_getLsbD_eq
          intro i hi; simp [hi]
      | _ => cases hchk
    | _ => cases hchk
  | doubleBswap64 =>
    cases e1 with
    | unary op inner =>
      cases op <;> try cases hchk
      cases inner with
      | unary op2 x =>
        cases op2 <;> try cases hchk
        simp only [checkMirExprRewrite, beq_iff_eq] at hchk; subst hchk
        simp only [evalMir3Expr]
        cases evalMir3Expr env x with
        | none => rfl
        | some vx =>
          simp [evalMir3UnaryOp, bswap64_involution]
      | _ => cases hchk
    | _ => cases hchk
  | licmHoist | deadBranchTrue _ | deadBranchFalse _ | seqLeft _ | seqRight _ => cases hchk

private theorem evalMir3Expr_congr {e : Mir3Expr} {env1 env2 : Nat → W}
    (h : ∀ s, exprReadsSlot e s = true → env1 s = env2 s) :
    evalMir3Expr env1 e = evalMir3Expr env2 e := by
  induction e with
  | var s =>
    simp only [evalMir3Expr]
    rw [h s (by simp [exprReadsSlot])]
  | lit _ => rfl
  | unary op a ih =>
    simp only [evalMir3Expr]
    rw [ih (fun s hs => h s hs)]
  | bin op a b iha ihb =>
    simp only [evalMir3Expr]
    rw [iha (fun s hs => h s (by simp [exprReadsSlot, hs])),
        ihb (fun s hs => h s (by simp [exprReadsSlot, hs]))]

private theorem evalMir3Stmt_preserves_unwritten (st : Mir3Stmt) (s : Nat)
    (hno : stmtWritesSlot st s = false) :
    ∀ env env', evalMir3Stmt st env = some env' → env' s = env s := by
  induction st with
  | nop =>
    intro env env' h
    simp only [evalMir3Stmt, Option.some.injEq] at h; subst h; rfl
  | assign d e =>
    intro env env' h
    simp only [stmtWritesSlot, beq_eq_false_iff_ne] at hno
    simp only [evalMir3Stmt] at h
    cases he : evalMir3Expr env e with
    | none => rw [he] at h; cases h
    | some v =>
      rw [he] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      have hne : (s == d) = false := beq_false_of_ne (Ne.symm hno)
      simp [updMir3, hne]
  | seq a b iha ihb =>
    intro env env' h
    simp only [stmtWritesSlot, Bool.or_eq_false_iff] at hno
    simp only [evalMir3Stmt] at h
    cases ha : evalMir3Stmt a env with
    | none => rw [ha] at h; cases h
    | some env1 =>
      rw [ha] at h
      exact (ihb hno.2 env1 env' h).trans (iha hno.1 env env1 ha)
  | ifNz c t f iht ihf =>
    intro env env' h
    simp only [stmtWritesSlot, Bool.or_eq_false_iff] at hno
    simp only [evalMir3Stmt] at h
    cases hc : evalMir3Expr env c with
    | none => rw [hc] at h; cases h
    | some cv =>
      rw [hc] at h
      dsimp only at h
      split at h
      · exact iht hno.1 env env' h
      · exact ihf hno.2 env env' h
  | boundedFor count iter body ih =>
    intro env env' h
    simp only [stmtWritesSlot, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    simp only [evalMir3Stmt] at h
    suffices ∀ rem cur e0 eFin,
        evalMir3Loop iter (evalMir3Stmt body) rem cur e0 = some eFin → eFin s = e0 s from
      this count 0 env env' h
    intro rem
    induction rem with
    | zero =>
      intro _ e0 eFin hl
      simp only [evalMir3Loop, Option.some.injEq] at hl; subst hl; rfl
    | succ rem ihR =>
      intro cur e0 eFin hl
      simp only [evalMir3Loop] at hl
      cases hb : evalMir3Stmt body (updMir3 e0 iter (w cur)) with
      | none => rw [hb] at hl; cases hl
      | some e1 =>
        rw [hb] at hl
        have h1 := ihR (cur + 1) e1 eFin hl
        have h2 := ih hno.2 (updMir3 e0 iter (w cur)) e1 hb
        have hne : (s == iter) = false := beq_false_of_ne (Ne.symm hno.1)
        rw [h1, h2]; simp [updMir3, hne]

private theorem exprInvariant_implies_preserved (e : Mir3Expr) (iter : Nat) (body : Mir3Stmt)
    (hinv : exprInvariantUnder e iter body = true) (s : Nat) (hr : exprReadsSlot e s = true) :
    s ≠ iter ∧ stmtWritesSlot body s = false := by
  induction e with
  | var k =>
    simp only [exprReadsSlot, beq_iff_eq] at hr; subst hr
    simp only [exprInvariantUnder, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hinv
    exact hinv
  | lit _ => cases hr
  | unary _ a ih => exact ih hinv hr
  | bin _ a b iha ihb =>
    simp only [exprInvariantUnder, Bool.and_eq_true] at hinv
    simp only [exprReadsSlot, Bool.or_eq_true] at hr
    rcases hr with ha | hb
    · exact iha hinv.1 ha
    · exact ihb hinv.2 hb

private theorem updMir3_idem (env : Nat → W) (d : Nat) (v : W) (h : env d = v) :
    updMir3 env d v = env := by
  funext i
  simp only [updMir3]
  by_cases hi : i = d
  · subst hi; simp [h]
  · have hne : (i == d) = false := beq_false_of_ne hi
    simp [hne]

/-- **LICM Soundness Lemma (Trapping `Option` Semantics):**
    Hoisting a loop-invariant `assign dst e` out of a non-empty `boundedFor count iter body`
    (`0 < count`) into the preheader preserves EXACT `Option` semantics (including traps if `e`
    traps on iteration 0!). -/
private theorem licm_hoist_sound (count iter dst : Nat) (e : Mir3Expr) (body : Mir3Stmt)
    (hpos : 0 < count) (hne : dst ≠ iter)
    (hself : exprReadsSlot e dst = false)
    (hbodyW : stmtWritesSlot body dst = false)
    (hinv : exprInvariantUnder e iter body = true)
    (env0 : Nat → W) :
    (match (evalMir3Expr env0 e).map (updMir3 env0 dst) with
     | none => none
     | some env1 => evalMir3Loop iter (evalMir3Stmt body) count 0 env1) =
      evalMir3Loop iter (evalMir3Stmt (.seq (.assign dst e) body)) count 0 env0 := by
  cases he0 : evalMir3Expr env0 e with
  | none =>
    cases count with
    | zero => omega
    | succ rem =>
      have hevalNone : evalMir3Expr (updMir3 env0 iter (w 0)) e = none := by
        rw [← he0]
        apply evalMir3Expr_congr
        intro s hs
        have hsi := (exprInvariant_implies_preserved e iter body hinv s hs).1
        simp [updMir3, beq_false_of_ne hsi]
      simp [evalMir3Loop, evalMir3Stmt, hevalNone]
  | some v0 =>
    simp only [Option.map_some]
    have hstep : ∀ rem cur (env : Nat → W),
        (∀ s, exprReadsSlot e s = true → env s = env0 s) →
        evalMir3Loop iter (evalMir3Stmt body) (rem + 1) cur (updMir3 env dst v0) =
          evalMir3Loop iter (evalMir3Stmt (.seq (.assign dst e) body)) (rem + 1) cur env := by
      intro rem
      induction rem with
      | zero =>
        intro cur env hagree
        simp only [evalMir3Loop, evalMir3Stmt]
        have hevalEq : evalMir3Expr (updMir3 env iter (w cur)) e = some v0 := by
          rw [← he0]
          apply evalMir3Expr_congr
          intro s hs
          have hsi := (exprInvariant_implies_preserved e iter body hinv s hs).1
          simp only [updMir3, beq_false_of_ne hsi, Bool.false_eq_true, ↓reduceIte]
          exact hagree s hs
        rw [hevalEq]; simp only [Option.map_some]
        have hcomm : updMir3 (updMir3 env dst v0) iter (w cur) =
            updMir3 (updMir3 env iter (w cur)) dst v0 := by
          funext i
          simp only [updMir3]
          by_cases h1 : i = iter
          · rw [h1, beq_self_eq_true, beq_false_of_ne (Ne.symm hne)]; simp
          · by_cases h2 : i = dst
            · rw [h2, beq_self_eq_true, beq_false_of_ne hne]; simp
            · simp [beq_false_of_ne h1, beq_false_of_ne h2]
        rw [hcomm]
      | succ rem ih =>
        intro cur env hagree
        simp only [evalMir3Loop, evalMir3Stmt]
        have hevalEq : evalMir3Expr (updMir3 env iter (w cur)) e = some v0 := by
          rw [← he0]
          apply evalMir3Expr_congr
          intro s hs
          have hsi := (exprInvariant_implies_preserved e iter body hinv s hs).1
          simp only [updMir3, beq_false_of_ne hsi, Bool.false_eq_true, ↓reduceIte]
          exact hagree s hs
        rw [hevalEq]; simp only [Option.map_some]
        have hcomm : updMir3 (updMir3 env dst v0) iter (w cur) =
            updMir3 (updMir3 env iter (w cur)) dst v0 := by
          funext i
          simp only [updMir3]
          by_cases h1 : i = iter
          · rw [h1, beq_self_eq_true, beq_false_of_ne (Ne.symm hne)]; simp
          · by_cases h2 : i = dst
            · rw [h2, beq_self_eq_true, beq_false_of_ne hne]; simp
            · simp [beq_false_of_ne h1, beq_false_of_ne h2]
        rw [hcomm]
        cases hbody : evalMir3Stmt body (updMir3 (updMir3 env iter (w cur)) dst v0) with
        | none => rfl
        | some env1 =>
          have hdst1 : env1 dst = v0 := by
            rw [evalMir3Stmt_preserves_unwritten body dst hbodyW _ _ hbody]
            simp [updMir3]
          have hagree1 : ∀ s, exprReadsSlot e s = true → env1 s = env0 s := by
            intro s hs
            have hpair := exprInvariant_implies_preserved e iter body hinv s hs
            have hsneDst : s ≠ dst := by
              intro heq; subst heq; rw [hs] at hself; cases hself
            rw [evalMir3Stmt_preserves_unwritten body s hpair.2 _ _ hbody]
            simp [updMir3, beq_false_of_ne hsneDst, beq_false_of_ne hpair.1]
            exact hagree s hs
          have hidem : updMir3 env1 dst v0 = env1 := updMir3_idem env1 dst v0 hdst1
          have hrec := ih (cur + 1) env1 hagree1
          rw [hidem] at hrec
          exact hrec
    cases count with
    | zero => omega
    | succ rem => exact hstep rem 0 env0 (fun _ _ => rfl)

private theorem factImpliesCond_sound {f : Mir3Fact} {cond : Mir3Expr} {expected : Bool}
    {env : Nat → W} (hsat : factHolds env f) (himp : factImpliesCond f cond expected = true) :
    ∃ cv, evalMir3Expr env cond = some cv ∧ (cv != 0#64) = expected := by
  cases f with
  | nonZero s =>
    cases cond with
    | var s' =>
      cases expected with
      | true =>
        simp only [factImpliesCond, beq_iff_eq] at himp; subst himp
        simp only [factHolds] at hsat
        refine ⟨env s, rfl, ?_⟩
        simp only [bne_iff_ne, ne_eq]
        exact hsat
      | false => simp [factImpliesCond] at himp
    | _ => simp [factImpliesCond] at himp
  | range s lo hi =>
    simp only [factHolds] at hsat
    cases cond with
    | var s' =>
      cases expected with
      | true =>
        simp only [factImpliesCond, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at himp
        obtain ⟨rfl, hpos⟩ := himp
        refine ⟨env s, rfl, ?_⟩
        simp only [bne_iff_ne, ne_eq]
        intro hz; rw [hz] at hsat; simp at hsat; omega
      | false =>
        simp only [factImpliesCond, Bool.and_eq_true, beq_iff_eq] at himp
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := himp
        have hz : env s = 0#64 := by
          apply BitVec.eq_of_toNat_eq; simp at hsat ⊢; omega
        exact ⟨0#64, by simp [evalMir3Expr, hz], rfl⟩
    | bin op a b =>
      cases op <;> try (simp [factImpliesCond] at himp)
      · cases a with
        | var s' =>
          cases b with
          | lit lim =>
            cases expected with
            | true =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at himp
              obtain ⟨rfl, hlt⟩ := himp
              have hlt' : (env s).toNat < lim.toNat := by omega
              exact ⟨1#64, by simp [evalMir3Expr, evalMir3BinOp, hlt'], rfl⟩
            | false =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at himp
              obtain ⟨rfl, hge⟩ := himp
              have hnot : ¬ ((env s).toNat < lim.toNat) := by omega
              exact ⟨0#64, by simp [evalMir3Expr, evalMir3BinOp, hnot], rfl⟩
          | _ => simp at himp
        | _ => simp at himp
      · cases a with
        | var s' =>
          cases b with
          | lit lim =>
            cases expected with
            | true =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at himp
              obtain ⟨rfl, hle⟩ := himp
              have hle' : (env s).toNat ≤ lim.toNat := by omega
              exact ⟨1#64, by simp [evalMir3Expr, evalMir3BinOp, hle'], rfl⟩
            | false =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at himp
              obtain ⟨rfl, hgt⟩ := himp
              have hnot : ¬ ((env s).toNat ≤ lim.toNat) := by omega
              exact ⟨0#64, by simp [evalMir3Expr, evalMir3BinOp, hnot], rfl⟩
          | _ => simp at himp
        | _ => simp at himp
    | _ => simp [factImpliesCond] at himp
  | upperBoundVar s lim strict =>
    simp only [factHolds] at hsat
    cases cond with
    | bin op a b =>
      cases op <;> try (simp [factImpliesCond] at himp)
      · cases a with
        | var s' =>
          cases b with
          | var lim' =>
            cases strict <;> cases expected <;> try (simp at himp)
            obtain ⟨rfl, rfl⟩ := himp
            exact ⟨1#64, by simp [evalMir3Expr, evalMir3BinOp, hsat], rfl⟩
          | _ => simp at himp
        | _ => simp at himp
      · cases a with
        | var s' =>
          cases b with
          | var lim' =>
            cases strict <;> cases expected <;> try (simp at himp)
            obtain ⟨rfl, rfl⟩ := himp
            exact ⟨1#64, by simp [evalMir3Expr, evalMir3BinOp, hsat], rfl⟩
          | _ => simp at himp
        | _ => simp at himp
    | _ => simp [factImpliesCond] at himp

/-- Single-step rewrite certificate soundness theorem under trapping `Option` semantics. -/
theorem checkMirRewriteRule_sound {facts : List Mir3Fact} {rule : Mir3RewriteRule}
    {s1 s2 : Mir3Stmt} (hchk : checkMirRewriteRule facts rule s1 s2 = true)
    {env : Nat → W} (hsat : factsSat facts env) :
    evalMir3Stmt s2 env = evalMir3Stmt s1 env := by
  induction rule generalizing s1 s2 env with
  | licmHoist =>
    cases s1 with
    | boundedFor count iter inner =>
      cases inner with
      | seq ass body =>
        cases ass with
        | assign dst e =>
          cases s2 with
          | seq ass' lp' =>
            cases ass' with
            | assign dst' e' =>
              cases lp' with
              | boundedFor count' iter' body' =>
                simp only [checkMirRewriteRule, Bool.and_eq_true, decide_eq_true_eq,
                  beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hchk
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpos, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne⟩, hself⟩, hbodyW⟩, hinv⟩ := hchk
                simp only [evalMir3Stmt]
                exact licm_hoist_sound count iter dst e body hpos hne hself hbodyW hinv env
              | _ => simp [checkMirRewriteRule] at hchk
            | _ => simp [checkMirRewriteRule] at hchk
          | _ => simp [checkMirRewriteRule] at hchk
        | _ => simp [checkMirRewriteRule] at hchk
      | _ => simp [checkMirRewriteRule] at hchk
    | _ => cases s2 <;> simp [checkMirRewriteRule, checkMirExprRewrite] at hchk
  | deadBranchTrue fIdx =>
    cases s1 with
    | ifNz cond t f =>
      simp only [checkMirRewriteRule] at hchk
      cases hf : facts[fIdx]? with
      | none => rw [hf] at hchk; cases hchk
      | some fact =>
        rw [hf] at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨rfl, himp⟩ := hchk
        have hmem : fact ∈ facts := List.mem_of_getElem? hf
        obtain ⟨cv, hcv, hnz⟩ := factImpliesCond_sound (hsat fact hmem) himp
        simp [evalMir3Stmt, hcv, hnz]
    | _ => cases s2 <;> simp [checkMirRewriteRule, checkMirExprRewrite] at hchk
  | deadBranchFalse fIdx =>
    cases s1 with
    | ifNz cond t f =>
      simp only [checkMirRewriteRule] at hchk
      cases hf : facts[fIdx]? with
      | none => rw [hf] at hchk; cases hchk
      | some fact =>
        rw [hf] at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨rfl, himp⟩ := hchk
        have hmem : fact ∈ facts := List.mem_of_getElem? hf
        obtain ⟨cv, hcv, hnz⟩ := factImpliesCond_sound (hsat fact hmem) himp
        simp [evalMir3Stmt, hcv, hnz]
    | _ => cases s2 <;> simp [checkMirRewriteRule, checkMirExprRewrite] at hchk
  | seqLeft inner ih =>
    cases s1 with
    | seq a b =>
      cases s2 with
      | seq a' b' =>
        simp only [checkMirRewriteRule, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨rfl, hsub⟩ := hchk
        simp only [evalMir3Stmt]
        rw [ih hsub hsat]
      | _ => simp [checkMirRewriteRule] at hchk
    | _ => cases s2 <;> simp [checkMirRewriteRule, checkMirExprRewrite] at hchk
  | seqRight inner ih =>
    cases s1 with
    | seq a b =>
      cases s2 with
      | seq a' b' =>
        simp only [checkMirRewriteRule, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨rfl, huntouched⟩, hsub⟩ := hchk
        simp only [evalMir3Stmt]
        cases ha : evalMir3Stmt a env with
        | none => rfl
        | some env1 =>
          have hsatA : factsSat facts env1 := by
            intro f hf
            have hall := List.all_eq_true.mp huntouched f hf
            have h0 := hsat f hf
            cases f with
            | range s lo hi =>
              simp only [Bool.not_eq_true'] at hall
              simpa [factHolds, evalMir3Stmt_preserves_unwritten a s hall env env1 ha] using h0
            | nonZero s =>
              simp only [Bool.not_eq_true'] at hall
              simpa [factHolds, evalMir3Stmt_preserves_unwritten a s hall env env1 ha] using h0
            | upperBoundVar s lim strict =>
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
              cases strict <;>
                simpa [factHolds, evalMir3Stmt_preserves_unwritten a s hall.1 env env1 ha,
                  evalMir3Stmt_preserves_unwritten a lim hall.2 env env1 ha] using h0
          exact ih hsub hsatA
      | _ => simp [checkMirRewriteRule] at hchk
    | _ => cases s2 <;> simp [checkMirRewriteRule, checkMirExprRewrite] at hchk
  | mulPow2ToShl _ | udivPow2ToShr _ | uremPow2ToBand _ | xorSelfZero | subSelfZero
  | addZeroRight | addZeroLeft | andZeroRight | orZeroRight | doubleNeg | doubleBitNot
  | doubleBswap64 =>
    cases s1 with
    | assign dst e1 =>
      cases s2 with
      | assign dst' e2 =>
        simp only [checkMirRewriteRule, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨rfl, he⟩ := hchk
        simp only [evalMir3Stmt, checkMirExprRewrite_sound he env]
      | _ => simp [checkMirRewriteRule] at hchk
    | _ => simp [checkMirRewriteRule] at hchk

/-- **Master E-Graph & Fact-Guided MIR Rewrite Certificate Soundness Theorem (`checkMirRewriteWitness_sound`):**
    For ANY rewrite witness sequence accepted by `checkMirRewriteWitness facts steps sPre sPost = true`,
    evaluating `sPost` produces the exact same `Option` result (final environment OR trap `none`)
    as `sPre` on EVERY concrete input environment `env` satisfying the pinned facts `factsSat facts env`! -/
theorem checkMirRewriteWitness_sound {facts : List Mir3Fact}
    {steps : List (Mir3RewriteRule × Mir3Stmt)} {sPre sPost : Mir3Stmt}
    (hchk : checkMirRewriteWitness facts steps sPre sPost = true)
    {env : Nat → W} (hsat : factsSat facts env) :
    evalMir3Stmt sPost env = evalMir3Stmt sPre env := by
  induction steps generalizing sPre with
  | nil =>
    simp only [checkMirRewriteWitness, beq_iff_eq] at hchk
    rw [hchk]
  | cons hd tl ih =>
    rcases hd with ⟨rule, mid⟩
    simp only [checkMirRewriteWitness, Bool.and_eq_true] at hchk
    have h1 := checkMirRewriteRule_sound hchk.1 hsat
    have h2 := ih hchk.2
    exact h2.trans h1

/-! ============================================================================
    SECTION 5: Constructive Positive Witnesses & Explicit Negative Counterexamples
    ============================================================================ -/

/-! ### Constructive Positive Witness A: Multi-Step E-Graph + LICM + Fact Dead-Branch Certificate -/

def ext3OptFacts : List Mir3Fact := [.range 1 0#64 63#64]

def ext3OptPre : Mir3Stmt :=
  .seq (.boundedFor 4 9 (.seq (.assign 2 (.bin .mul (.var 0) (.lit 8#64)))
                              (.assign 3 (.bin .add (.var 2) (.lit 0#64)))))
       (.ifNz (.bin .ult (.var 1) (.lit 64#64))
              (.assign 4 (.bin .bxor (.var 3) (.var 3)))
              (.assign 4 (.lit 99#64)))

def ext3OptStep1 : Mir3Stmt :=
  .seq (.seq (.assign 2 (.bin .mul (.var 0) (.lit 8#64)))
             (.boundedFor 4 9 (.assign 3 (.bin .add (.var 2) (.lit 0#64)))))
       (.ifNz (.bin .ult (.var 1) (.lit 64#64))
              (.assign 4 (.bin .bxor (.var 3) (.var 3)))
              (.assign 4 (.lit 99#64)))

def ext3OptStep2 : Mir3Stmt :=
  .seq (.seq (.assign 2 (.bin .shl (.var 0) (.lit 3#64)))
             (.boundedFor 4 9 (.assign 3 (.bin .add (.var 2) (.lit 0#64)))))
       (.ifNz (.bin .ult (.var 1) (.lit 64#64))
              (.assign 4 (.bin .bxor (.var 3) (.var 3)))
              (.assign 4 (.lit 99#64)))

def ext3OptStep3 : Mir3Stmt :=
  .seq (.seq (.assign 2 (.bin .shl (.var 0) (.lit 3#64)))
             (.boundedFor 4 9 (.assign 3 (.bin .add (.var 2) (.lit 0#64)))))
       (.assign 4 (.bin .bxor (.var 3) (.var 3)))

def ext3OptPost : Mir3Stmt :=
  .seq (.seq (.assign 2 (.bin .shl (.var 0) (.lit 3#64)))
             (.boundedFor 4 9 (.assign 3 (.bin .add (.var 2) (.lit 0#64)))))
       (.assign 4 (.lit 0#64))

def ext3OptWitnessSteps : List (Mir3RewriteRule × Mir3Stmt) :=
  [(.seqLeft .licmHoist, ext3OptStep1),
   (.seqLeft (.seqLeft (.mulPow2ToShl 3)), ext3OptStep2),
   (.seqRight (.deadBranchTrue 0), ext3OptStep3),
   (.seqRight .xorSelfZero, ext3OptPost)]

theorem ext3_opt_witness_validates :
    checkMirRewriteWitness ext3OptFacts ext3OptWitnessSteps ext3OptPre ext3OptPost = true := by
  decide

theorem ext3_opt_witness_e2e_sound (env : Nat → W) (hbound : (env 1).toNat ≤ 63) :
    evalMir3Stmt ext3OptPost env = evalMir3Stmt ext3OptPre env := by
  apply checkMirRewriteWitness_sound ext3_opt_witness_validates
  intro f hf
  simp only [ext3OptFacts, List.mem_singleton] at hf; subst hf
  exact ⟨Nat.zero_le _, hbound⟩

/-! ### Constructive Positive Witness B: Compositional 2-Callee `call_sw` Chain (Non-Zero Frame!) -/

def ext3CalleeB : CalleeRegionContract where
  calleeId := 2
  targetPC := 0x200
  arity := 2
  writableRegions := []
  peakStackFn := fun S => 96 + 4 * S
  stepBoundFn := fun S => 18 + 2 * S
  execSpec := fun a0 a1 _ _ h => some (rol64 a0 7 + a1, h)
  calleeSavedPreserved := true
  framePreserved := true

theorem ext3CalleeB_certified (rs : List Region) : CalleeRegionCertified rs ext3CalleeB where
  arity_le4 := by decide
  saved_ok := rfl
  frame_ok := rfl
  writable_ok := rfl
  spec_footprint := fun _ _ _ _ _ _ _ _ h => by cases h; exact ExtHeapFootprint.refl _ _ _

theorem ext3_two_callee_chain_bounds (S : Nat) :
    callChainInclusiveSteps S [witness4Callee, ext3CalleeB] = 34 + 6 * S ∧
    callChainPeakStack 32 S [witness4Callee, ext3CalleeB] = max (104 + 8 * S) (136 + 4 * S) := by
  simp only [callChainInclusiveSteps, callChainPeakStack, witness4Callee, ext3CalleeB]
  constructor <;> omega

/-! ### Fail-Closed Negative Counterexamples 1–5 -/

/-- **Negative Counterexample 1 (Wrong `bswap` Endianness):**
    (a) Replacing `bswap64` (`48 0F C8`) with `bswap32` (`0F C8`) on `loadBE64` is rejected
        fail-closed by `validateBoundExt2 = false`.
    (b) On concrete input `0x0102030405060708#64`, `bswap32 ≠ bswap64`! -/
def neg1WrongBswapBytes : List UInt8 :=
  [0x48, 0x8B, 0x07,
   0x0F, 0xC8,
   0x48, 0x89, 0xC1,
   0x0F, 0xC9,
   0x89, 0x0E,
   0xC3]

theorem neg1_wrong_bswap_endianness_rejected :
    validateBoundExt2 ⟨⟨[], [], 0⟩, neg1WrongBswapBytes, []⟩ witness2Spec = false ∧
    bswap32 0x0102030405060708#64 ≠ bswap64 0x0102030405060708#64 := by
  constructor
  · decide +kernel
  · decide

/-- **Negative Counterexample 2 (Clobbered Callee-Saved Reg & Unaligned Stack Across `call_sw`):**
    (a) A rogue callee contract that fails to preserve System V callee-saved registers
        (`calleeSavedPreserved = false`) is rejected fail-closed (`stepCallSwContract = none`)!
    (b) An unaligned `rsp` (`rsp % 16 ≠ 0`, e.g., `rsp = 0x1008`) at a `call_sw` site is rejected
        fail-closed! -/
def rogueClobberCallee : Ext3Callee :=
  { witness4Callee with calleeSavedPreserved := false }

theorem neg2_clobbered_callee_saved_rejected (a : Call) (ymm0 : ExtYmmFile) (S : Nat) :
    stepCallSwContract ⟨[], [], 0⟩ a S (fun _ _ => 0#64) (fun _ _ => 0#256) 0
      ⟨entry a, ymm0⟩ 5 rogueClobberCallee = none := by
  simp [stepCallSwContract, rogueClobberCallee]

theorem neg2b_unaligned_stack_call_sw_rejected (stackMem0 : Mem) (ymm0 : ExtYmmFile) :
    let a : Call := { regs := fun r => if r == .rsp then 0x1008#64 else 0#64,
                      stackMem0 := stackMem0, regions := [], heap0 := #[] }
    stepCallSwContract ⟨[], [], 0⟩ a 0 (fun _ _ => 0#64) (fun _ _ => 0#256) 0
      ⟨entry a, ymm0⟩ 5 ext3CalleeB = none := by
  simp [stepCallSwContract, entry]

/-- **Negative Counterexample 3 (Invalid Shift/Mul Strength-Reduction Overflow):**
    (a) Shift `k = 64` (`mul x (1 <<< 64)`) and non-pow2 `mul x 3` are BOTH rejected fail-closed
        by `checkMirExprRewrite = false`.
    (b) Concrete counterexamples prove semantic divergence: `1#64 * 3#64 ≠ 1#64 <<< 1` and
        x86 masked shift `evalMir3BinOp .shl 1#64 64#64 = some 1#64 ≠ some 0#64 = evalMir3BinOp .mul 1#64 (1#64 <<< 64)`! -/
theorem neg3_invalid_strength_reduce_overflow_rejected :
    checkMirExprRewrite (.mulPow2ToShl 64)
      (.bin .mul (.var 0) (.lit (1#64 <<< 64)))
      (.bin .shl (.var 0) (.lit 64#64)) = false ∧
    checkMirExprRewrite (.mulPow2ToShl 1)
      (.bin .mul (.var 0) (.lit 3#64))
      (.bin .shl (.var 0) (.lit 1#64)) = false ∧
    evalMir3BinOp .mul 1#64 (1#64 <<< 64) ≠ evalMir3BinOp .shl 1#64 64#64 ∧
    evalMir3BinOp .mul 1#64 3#64 ≠ evalMir3BinOp .shl 1#64 1#64 := by
  decide

/-- **Negative Counterexample 4 (Corrupted AVX2 Lane — 32-Bit Carry Break & Bad Shuffle Mask):**
    (a) Using 32-bit lane add (`vpaddd` semantics) instead of 64-bit `vpaddq` drops the carry from
        bit 31 to bit 32 on `0x00000000FFFFFFFF#64 + 1#64`: `0x0000000000000000#64 ≠ 0x0000000100000000#64`!
    (b) Corrupting byte 0 of `bswap64Mask256` breaks lane-0 `bswap64` equivalence! -/
def corruptedLaneAdd32 (a b : Ymm) : Ymm :=
  ofLane64Fn (fun k =>
    let x := getLane64 a k
    let y := getLane64 b k
    let lo := (x.setWidth 32 + y.setWidth 32).setWidth 64
    let hi := ((x >>> 32).setWidth 32 + (y >>> 32).setWidth 32).setWidth 64
    lo ||| (hi <<< 32))

def corruptedBswapMask256 : Ymm := bswap64Mask256 ^^^ 1#256

theorem neg4_corrupted_avx2_lane_diverges :
    let vA := ofLane64Fn (fun _ => 0x00000000FFFFFFFF#64)
    let vB := ofLane64Fn (fun _ => 0x0000000000000001#64)
    let vX := ofLane64Fn (fun _ => 0x0102030405060708#64)
    getLane64 (corruptedLaneAdd32 vA vB) 0 ≠ getLane64 (vpaddq256 vA vB) 0 ∧
    getLane64 (vpshufb256 vX corruptedBswapMask256) 0 ≠ bswap64 (getLane64 vX 0) := by
  dsimp only
  constructor
  · rw [corruptedLaneAdd32, getLane64_ofLane64Fn _ 0 (by omega), getLane64_vpaddq256 _ _ 0 (by omega),
        getLane64_ofLane64Fn _ 0 (by omega), getLane64_ofLane64Fn _ 0 (by omega)]
    decide
  · intro heq
    have hbyte := congrArg (fun x : W => (x >>> (0 * 8)).setWidth 8) heq
    rw [getLane8_of_getLane64 _ 0 0 (by omega) (by omega),
        getLane8_vpshufb256 _ _ 0 (by omega)] at hbyte
    have hctrl : getLane8 corruptedBswapMask256 0 = 0x06#8 := by
      unfold corruptedBswapMask256
      rw [X86_64Avx2Sem.getLane8_xor, bswap64Mask256_lane8 0 (by omega)]
      have h1 : getLane8 (1#256 : Ymm) 0 = 0x01#8 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [getLane8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          Nat.mul_zero, Nat.zero_add]
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
        | i + 8 => omega
      rw [h1]; decide
    have hvx6 : getLane8 (ofLane64Fn (fun _ => 0x0102030405060708#64)) 6 = 0x02#8 := by
      have h := getLane8_of_getLane64 (ofLane64Fn (fun _ => 0x0102030405060708#64)) 0 6 (by omega) (by omega)
      rw [getLane64_ofLane64Fn _ 0 (by omega)] at h
      rw [← h]; decide
    have hrhs : ((bswap64 (getLane64 (ofLane64Fn (fun _ => 0x0102030405060708#64)) 0) >>> (0 * 8)).setWidth 8) = 0x01#8 := by
      rw [getLane64_ofLane64Fn _ 0 (by omega)]; decide
    simp only [hctrl, show (0x06#8 : BitVec 8).getLsbD 7 = false from rfl, Bool.false_eq_true,
      ↓reduceIte, show (0 < 16) = True from propext ⟨fun _ => trivial, fun _ => by omega⟩,
      show (0x06#8 &&& 0x0F#8).toNat = 6 from rfl, Nat.zero_add, hvx6, hrhs] at hbyte
    exact (show (0x02#8 : BitVec 8) ≠ 0x01#8 by decide) hbyte

/-- **Negative Counterexample 5 (Unjustified Dead-Branch Elision):**
    Claiming `x < 10` is always true under weaker fact `range 0 20` is rejected fail-closed
    (`checkMirRewriteRule = false`) AND diverges on concrete input `env 0 = 15#64`! -/
theorem neg5_unjustified_dead_branch_rejected :
    let weakFacts : List Mir3Fact := [.range 0 0#64 20#64]
    let preStmt : Mir3Stmt := .ifNz (.bin .ult (.var 0) (.lit 10#64)) (.assign 1 (.lit 1#64)) (.assign 1 (.lit 2#64))
    let badPost : Mir3Stmt := .assign 1 (.lit 1#64)
    checkMirRewriteRule weakFacts (.deadBranchTrue 0) preStmt badPost = false ∧
    (evalMir3Stmt badPost (fun _ => 15#64)).map (fun e => e 1) ≠
      (evalMir3Stmt preStmt (fun _ => 15#64)).map (fun e => e 1) := by
  decide

/-- **Negative Counterexample 6 (Trapping `udiv`/`urem` by `0` Cannot Be Dropped):**
    `evalMir3BinOp .udiv x 0#64 = none` and `evalMir3BinOp .urem x 0#64 = none` (matching `mir.rs`),
    and rewriting `(x / 0) & 0 -> 0` is rejected fail-closed by `checkMirExprRewrite = false`! -/
theorem neg6_div_rem_by_zero_traps_and_cannot_be_dropped :
    evalMir3BinOp .udiv 42#64 0#64 = none ∧
    evalMir3BinOp .urem 42#64 0#64 = none ∧
    checkMirExprRewrite .andZeroRight
      (.bin .band (.bin .udiv (.var 0) (.lit 0#64)) (.lit 0#64))
      (.lit 0#64) = false ∧
    evalMir3Expr (fun _ => 42#64) (.bin .band (.bin .udiv (.var 0) (.lit 0#64)) (.lit 0#64)) ≠
      evalMir3Expr (fun _ => 42#64) (.lit 0#64) := by
  decide

end NobleNativeExt3
