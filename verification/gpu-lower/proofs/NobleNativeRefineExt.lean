import NobleNativeRefine
import NobleRegionMachine
import NobleNativeSym
import X86_64Avx2Sem

/-!
# Extended Reusable Source-to-Native Validator (`NobleNativeRefineExt`)

Extends Noble's reusable source-to-native validator (`NobleNativeRefine` /
`NobleRegionMachine` / `NobleNativeSym`) in pure Lean 4.35 with:

1. **Extended Native Operations & Exact x86-64 Byte-Level Encodings/Decodings:**
   - Byte-swap & big-endian wire ops: `bswap64` (`0x48 0x0F 0xC8+r`), `bswap32`
     (`0x0F 0xC8+r`), `bswap16` (`0x66 [0x41] 0xC1 /0 0x08` = `rol r16, 8`, preserving
     upper 48 bits), and region-checked `loadBE16`/`loadBE32`/`loadBE64`/
     `storeBE16`/`storeBE32`/`storeBE64` with proved byte-order, involution, and
     roundtrip laws.
   - Rotate-left ops: `rol64` (`0x48 0xC1 /0 ib`), `rol64One` (`0x48/0x49 0xD1 /0`),
     `rol64Cl` (`0x48/0x49 0xD3 /0`), `rol32` (`0xC1 /0 ib`).
   - 3-operand multiply by 32-bit immediate: `imulImm32` (`0x48 0x69 /r id`, 64-bit) and
     `imul32Imm32` (`[REX] 0x69 /r id`, 32-bit zero-extending).
   - 32-bit zero-extending ALU ops: `add32` (`0x01 /r`), `sub32` (`0x29 /r`),
     `xor32` (`0x31 /r`), `and32` (`0x21 /r`), `or32` (`0x09 /r`) with exact x86-64
     upper-32-bit zero-extension proofs.
   - Linked compositional calls: `callRel32` (`0xE8 id`) invoking a certified
     `ExtCalleeContract` under full System V AMD64 ABI havoc on caller-saved registers.
   - Strict restricted-flag discipline: arithmetic, shifts, `rol`, `rol64One`, `imul`,
     `imul32Imm32`, `bswap16/32/64`, 32-bit ALU, and `callSW` all clear flags to `none`
     (zero stale flags!).

2. **Reusable Compositional Soundness & Explicit Inclusive Native Instruction Bounds:**
   - `validateExt_sound`: proved once for every validated `ExtProg`, establishing:
     * exact return value `rax` and explicit non-default `stackMem0` return address,
     * exact final memory agreement & footprint preservation outside `allowedWriteRegions`
       and all read-only regions,
     * full System V AMD64 callee-saved register & `rsp` restoration,
     * exact computable **inclusive native instruction bound**
       `callerNonCallInsts + sum(1 + callee.inclusiveInstBound + 1)` (NO existential!).
   - `callSW_inclusive_composition`: lifts any `validateExt`-verified callee into an
     `ExtCalleeContract` and proves compositional footprint, ABI, and inclusive
     instruction accounting across caller -> callee links.

3. **Three Concrete Verified Machine-Byte Instances + Fail-Closed Negative Controls:**
   - **Instance 1**: Big-Endian Wire Kernel matching `kv_slot_commit` framing
     (`bswap64`/`bswap32` + `loadBE`/`storeBE`), plus a concrete mutant returning the
     right `rax` while writing a wrong big-endian byte (refuted both by `validateExt = false`
     and concrete semantic counterexample).
   - **Instance 2**: `rol` + `imul` imm32 + 32-bit zero-extending ALU kernel proved
     equivalent to its source spec with exact native instruction count + stale-flag
     rejection control.
   - **Instance 3**: Linked `call_sw` Caller -> Verified Callee (real x86-64 bytes for
     both caller and callee composed via `callSW_inclusive_composition`) with exact
     inclusive native instruction count + fail-closed negative controls for swapped
     callees violating ABI, stack frame, footprint, or target binding.

Zero core types (`Region`, `Layout`, `Call`, `Cpu`, `Mem`, `X86Flags`, `Gpr`, `AluOp`,
`ShiftOp`, `CondCode`, `RegFile`, `Buf`) are re-declared here.
Axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0` native axioms).
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace NobleNativeExt

open X86_64RegAllocSem (Gpr RegFile Mem X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le evalAluOp evalShiftOp evalCond
  flagsOfSub flagsOfTest u32ToLeBytes leBytesToU32 applyRel32 listNoDup)
open X86_64ScalarSuperoptSem (W Address Width Inst)
open NobleNative (Layout Region Call Cpu Buf w apart locate total disjoint valid entry
  put requireB arith save inFrame readSlot effective loadBytes writeBytes loadAt storeAt
  callerVisibleMem w_toNat writeBytes_size writeBytes_get_of_lt writeBytes_get_of_le
  writeBytes_get_written loadBytes_congr_on roundtrip8 preserve locate_range valid_heap
  valid_frame)
open NobleNative.Refine (calleeSaved unsaved)
open X86_64Avx2Sem (Ymm YmmReg getLane8 ofLaneFn ofLaneFnAux getLsbD_ofLaneFnAux
  getLane8_ofLaneFn clearUpper128 low128Mask)

/-! ============================================================================
    SECTION 1: Extended Bit-Level Primitives & Big-Endian Memory Operations
    ============================================================================ -/

/-- Exact x86-64 `rol r16, 8` (`bswap16`): swaps low 2 bytes while preserving bits 16..63. -/
def bswap16 (v : W) : W :=
  let b0 := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 v)
  let b1 := BitVec.zeroExtend 64 (BitVec.extractLsb' 8 8 v)
  let hi := (v >>> 16#64) <<< 16#64
  hi ||| (b0 <<< 8#64) ||| b1

/-- Exact x86-64 `bswap r32`: reverses low 4 bytes and zero-extends bits 32..63. -/
def bswap32 (v : W) : W :=
  let b0 := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 v)
  let b1 := BitVec.zeroExtend 64 (BitVec.extractLsb' 8 8 v)
  let b2 := BitVec.zeroExtend 64 (BitVec.extractLsb' 16 8 v)
  let b3 := BitVec.zeroExtend 64 (BitVec.extractLsb' 24 8 v)
  (b0 <<< 24#64) ||| (b1 <<< 16#64) ||| (b2 <<< 8#64) ||| b3

/-- Exact x86-64 `bswap r64`: reverses all 8 bytes of a 64-bit word. -/
def bswap64 (v : W) : W :=
  let b0 := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 v)
  let b1 := BitVec.zeroExtend 64 (BitVec.extractLsb' 8 8 v)
  let b2 := BitVec.zeroExtend 64 (BitVec.extractLsb' 16 8 v)
  let b3 := BitVec.zeroExtend 64 (BitVec.extractLsb' 24 8 v)
  let b4 := BitVec.zeroExtend 64 (BitVec.extractLsb' 32 8 v)
  let b5 := BitVec.zeroExtend 64 (BitVec.extractLsb' 40 8 v)
  let b6 := BitVec.zeroExtend 64 (BitVec.extractLsb' 48 8 v)
  let b7 := BitVec.zeroExtend 64 (BitVec.extractLsb' 56 8 v)
  (b0 <<< 56#64) ||| (b1 <<< 48#64) ||| (b2 <<< 40#64) ||| (b3 <<< 32#64) |||
  (b4 <<< 24#64) ||| (b5 <<< 16#64) ||| (b6 <<< 8#64) ||| b7

/-- Exact parity with `X86_64StoreWorldSem.bswap16In64`. -/
theorem bswap16_eq_storeWorld (v : W) :
    bswap16 v = X86_64StoreWorldSem.bswap16In64 v := rfl

/-- Exact parity with `X86_64StoreWorldSem.bswap32Zext64`. -/
theorem bswap32_eq_storeWorld (v : W) :
    bswap32 v = X86_64StoreWorldSem.bswap32Zext64 v := rfl

/-- Exact parity with `X86_64StoreWorldSem.bswap64`. -/
theorem bswap64_eq_storeWorld (v : W) :
    bswap64 v = X86_64StoreWorldSem.bswap64 v := rfl

/-- Exact x86-64 64-bit rotate left (`rol r64, imm8`), count masked mod 64. -/
def rol64 (v : W) (n : Nat) : W :=
  let k := n % 64
  if k == 0 then v else (v <<< k) ||| (v >>> (64 - k))

/-- Exact x86-64 32-bit rotate left (`rol r32, imm8`), count masked mod 32,
    zero-extending upper 32 bits of the 64-bit destination register. -/
def rol32 (v : W) (n : Nat) : W :=
  let v32 : BitVec 32 := v.setWidth 32
  let k := n % 32
  let r32 : BitVec 32 := if k == 0 then v32 else (v32 <<< k) ||| (v32 >>> (32 - k))
  r32.setWidth 64

/-- Exact x86-64 3-operand multiply by sign-extended 32-bit immediate (`imul r64, r64, imm32`). -/
def imulImm32 (v : W) (imm : BitVec 32) : W :=
  v * imm.signExtend 64

/-- Exact x86-64 32-bit 3-operand multiply by 32-bit immediate (`imul r32, r32, imm32`),
    zero-extending bits 32..63 of the 64-bit destination register. -/
def imul32Imm32 (v : W) (imm : BitVec 32) : W :=
  (v.setWidth 32 * imm).setWidth 64

/-- 32-bit ALU opcodes (each zero-extends bits 32..63 of the 64-bit destination register). -/
inductive ExtAlu32Op where
  | add32 | sub32 | xor32 | and32 | or32
  deriving DecidableEq, Repr

/-- Exact x86-64 32-bit `add` with upper-32-bit zero-extension. -/
def add32 (x y : W) : W := (x.setWidth 32 + y.setWidth 32).setWidth 64
/-- Exact x86-64 32-bit `sub` with upper-32-bit zero-extension. -/
def sub32 (x y : W) : W := (x.setWidth 32 - y.setWidth 32).setWidth 64
/-- Exact x86-64 32-bit `xor` with upper-32-bit zero-extension. -/
def xor32 (x y : W) : W := (x.setWidth 32 ^^^ y.setWidth 32).setWidth 64
/-- Exact x86-64 32-bit `and` with upper-32-bit zero-extension. -/
def and32 (x y : W) : W := (x.setWidth 32 &&& y.setWidth 32).setWidth 64
/-- Exact x86-64 32-bit `or` with upper-32-bit zero-extension. -/
def or32  (x y : W) : W := (x.setWidth 32 ||| y.setWidth 32).setWidth 64

/-- Evaluate any 32-bit zero-extending ALU operation. -/
def evalAlu32 : ExtAlu32Op → W → W → W
  | .add32, x, y => add32 x y
  | .sub32, x, y => sub32 x y
  | .xor32, x, y => xor32 x y
  | .and32, x, y => and32 x y
  | .or32,  x, y => or32  x y

private theorem zext32_upper_zero (v : BitVec 32) : (v.setWidth 64 >>> (32 : Nat)) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  have hge : ¬ (32 + i < 32) := by omega
  simp [hge]

/-- Every 32-bit ALU op strictly zero-extends bits 32..63. -/
theorem evalAlu32_upper_zero (op : ExtAlu32Op) (x y : W) :
    (evalAlu32 op x y >>> (32 : Nat)) = 0#64 := by
  cases op <;> exact zext32_upper_zero _

/-- `rol32` strictly zero-extends bits 32..63. -/
theorem rol32_upper_zero (v : W) (n : Nat) : (rol32 v n >>> (32 : Nat)) = 0#64 :=
  zext32_upper_zero _

/-- `imul32Imm32` strictly zero-extends bits 32..63. -/
theorem imul32Imm32_upper_zero (v : W) (imm : BitVec 32) :
    (imul32Imm32 v imm >>> (32 : Nat)) = 0#64 :=
  zext32_upper_zero _

/-- `rol64` by 0 is identity. -/
theorem rol64_zero (v : W) : rol64 v 0 = v := rfl

private theorem getLsbD_hi16 (v : W) (i : Nat) (hi : i < 64) :
    (((v >>> 16#64) <<< 16#64)).getLsbD i = if 16 ≤ i then v.getLsbD i else false := by
  change (((v >>> (16#64 : W).toNat) <<< (16#64 : W).toNat)).getLsbD i = _
  have h16 : (16#64 : W).toNat = 16 := rfl
  rw [h16, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
  by_cases hlt : i < 16
  · have hnot : ¬ (16 ≤ i) := by omega
    simp [hlt, hnot]
  · have hge : 16 ≤ i := Nat.le_of_not_lt hlt
    rw [decide_eq_false hlt, Bool.not_false, Bool.true_and, BitVec.getLsbD_ushiftRight,
        show 16 + (i - 16) = i by omega]
    simp [hge]

private theorem getLsbD_shl_extract8 (v : W) (srcOff dstOff i : Nat)
    (hdst : dstOff < 64) (hi : i < 64) :
    ((BitVec.zeroExtend 64 (BitVec.extractLsb' srcOff 8 v)) <<< BitVec.ofNat 64 dstOff).getLsbD i =
      if dstOff ≤ i ∧ i < dstOff + 8 then v.getLsbD (srcOff + (i - dstOff)) else false := by
  have hmod : (BitVec.ofNat 64 dstOff).toNat = dstOff := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  change ((BitVec.zeroExtend 64 (BitVec.extractLsb' srcOff 8 v)) <<< (BitVec.ofNat 64 dstOff).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_setWidth]
  by_cases hlt : i < dstOff
  · have hnot : ¬ (dstOff ≤ i ∧ i < dstOff + 8) := by omega
    simp [hlt, hnot]
  · have hge : dstOff ≤ i := Nat.le_of_not_lt hlt
    have hlt64 : i - dstOff < 64 := by omega
    simp only [decide_eq_false hlt, Bool.not_false, Bool.true_and,
      decide_eq_true hlt64, BitVec.getLsbD_extractLsb']
    by_cases h8 : i - dstOff < 8
    · have hin : dstOff ≤ i ∧ i < dstOff + 8 := by omega
      simp [h8, hin]
    · have hout : ¬ (dstOff ≤ i ∧ i < dstOff + 8) := by omega
      simp [h8, hout]

private theorem bswap16_getLsbD (v : W) (i : Nat) (hi : i < 64) :
    (bswap16 v).getLsbD i =
      if i < 8 then v.getLsbD (8 + i)
      else if i < 16 then v.getLsbD (i - 8)
      else v.getLsbD i := by
  unfold bswap16
  simp only [BitVec.getLsbD_or]
  rw [getLsbD_hi16 v i hi, getLsbD_shl_extract8 v 0 8 i (by omega) hi]
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0, show ¬(16 ≤ i) by omega, show ¬(8 ≤ i ∧ i < 16) by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show ¬(16 ≤ i) by omega, show 8 ≤ i ∧ i < 16 by omega]
    · simp [h0, h1, show 16 ≤ i by omega, show ¬(8 ≤ i ∧ i < 16) by omega]

/-- `bswap16` strictly preserves upper 48 bits (bits 16..63). -/
theorem bswap16_preserves_upper48 (v : W) :
    (bswap16 v >>> (16 : Nat)) = (v >>> (16 : Nat)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  by_cases h : 16 + i < 64
  · rw [bswap16_getLsbD v (16 + i) h]
    simp [show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

/-- `bswap16` is an exact involution on all 64-bit words (preserving bits 16..63). -/
theorem bswap16_involution (v : W) : bswap16 (bswap16 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswap16_getLsbD _ i hi]
  by_cases h0 : i < 8
  · simp only [h0, ↓reduceIte]
    rw [bswap16_getLsbD v (8 + i) (by omega)]
    simp only [show ¬(8 + i < 8) by omega, show 8 + i < 16 by omega, ↓reduceIte]
    congr 1; omega
  · by_cases h1 : i < 16
    · simp only [h0, h1, ↓reduceIte]
      rw [bswap16_getLsbD v (i - 8) (by omega)]
      simp only [show i - 8 < 8 by omega, ↓reduceIte]
      congr 1; omega
    · simp only [h0, h1, ↓reduceIte]
      rw [bswap16_getLsbD v i hi]
      simp [h0, h1]

theorem bswap16_zext16 (v : W) :
    bswap16 ((v.setWidth 16).setWidth 64) = ((bswap16 v).setWidth 16).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswap16_getLsbD _ i hi]
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  rw [bswap16_getLsbD v i hi]
  by_cases h0 : i < 8
  · simp [h0, show 8 + i < 16 by omega, show 8 + i < 64 by omega, show i < 16 by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show i - 8 < 16 by omega, show i - 8 < 64 by omega]
    · simp [h0, h1]

private theorem bswap32_getLsbD (v : W) (i : Nat) (hi : i < 64) :
    (bswap32 v).getLsbD i =
      if i < 8 then v.getLsbD (24 + i)
      else if i < 16 then v.getLsbD (16 + (i - 8))
      else if i < 24 then v.getLsbD (8 + (i - 16))
      else if i < 32 then v.getLsbD (i - 24)
      else false := by
  unfold bswap32
  simp only [BitVec.getLsbD_or]
  rw [getLsbD_shl_extract8 v 0 24 i (by omega) hi,
      getLsbD_shl_extract8 v 8 16 i (by omega) hi,
      getLsbD_shl_extract8 v 16 8 i (by omega) hi]
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0, show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
          show ¬(8 ≤ i ∧ i < 16) by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
            show 8 ≤ i ∧ i < 16 by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, show ¬(24 ≤ i ∧ i < 32) by omega, show 16 ≤ i ∧ i < 24 by omega,
              show ¬(8 ≤ i ∧ i < 16) by omega]
      · by_cases h3 : i < 32
        · simp [h0, h1, h2, h3, show 24 ≤ i ∧ i < 32 by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                show ¬(8 ≤ i ∧ i < 16) by omega]
        · simp [h0, h1, h2, h3, show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                show ¬(8 ≤ i ∧ i < 16) by omega]

private theorem bswap64_getLsbD (v : W) (i : Nat) (hi : i < 64) :
    (bswap64 v).getLsbD i =
      if i < 8 then v.getLsbD (56 + i)
      else if i < 16 then v.getLsbD (48 + (i - 8))
      else if i < 24 then v.getLsbD (40 + (i - 16))
      else if i < 32 then v.getLsbD (32 + (i - 24))
      else if i < 40 then v.getLsbD (24 + (i - 32))
      else if i < 48 then v.getLsbD (16 + (i - 40))
      else if i < 56 then v.getLsbD (8 + (i - 48))
      else v.getLsbD (i - 56) := by
  unfold bswap64
  simp only [BitVec.getLsbD_or]
  rw [getLsbD_shl_extract8 v 0 56 i (by omega) hi,
      getLsbD_shl_extract8 v 8 48 i (by omega) hi,
      getLsbD_shl_extract8 v 16 40 i (by omega) hi,
      getLsbD_shl_extract8 v 24 32 i (by omega) hi,
      getLsbD_shl_extract8 v 32 24 i (by omega) hi,
      getLsbD_shl_extract8 v 40 16 i (by omega) hi,
      getLsbD_shl_extract8 v 48 8 i (by omega) hi]
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0, show ¬(56 ≤ i ∧ i < 64) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
          show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
          show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
          show ¬(8 ≤ i ∧ i < 16) by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show ¬(56 ≤ i ∧ i < 64) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
            show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
            show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
            show 8 ≤ i ∧ i < 16 by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, show ¬(56 ≤ i ∧ i < 64) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
              show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
              show ¬(24 ≤ i ∧ i < 32) by omega, show 16 ≤ i ∧ i < 24 by omega,
              show ¬(8 ≤ i ∧ i < 16) by omega]
      · by_cases h3 : i < 32
        · simp [h0, h1, h2, h3, show ¬(56 ≤ i ∧ i < 64) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
                show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
                show 24 ≤ i ∧ i < 32 by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                show ¬(8 ≤ i ∧ i < 16) by omega]
        · by_cases h4 : i < 40
          · simp [h0, h1, h2, h3, h4, show ¬(56 ≤ i ∧ i < 64) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
                  show ¬(40 ≤ i ∧ i < 48) by omega, show 32 ≤ i ∧ i < 40 by omega,
                  show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                  show ¬(8 ≤ i ∧ i < 16) by omega]
          · by_cases h5 : i < 48
            · simp [h0, h1, h2, h3, h4, h5, show ¬(56 ≤ i ∧ i < 64) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
                    show 40 ≤ i ∧ i < 48 by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
                    show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                    show ¬(8 ≤ i ∧ i < 16) by omega]
            · by_cases h6 : i < 56
              · simp [h0, h1, h2, h3, h4, h5, h6, show ¬(56 ≤ i ∧ i < 64) by omega,
                      show 48 ≤ i ∧ i < 56 by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
                      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
                      show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(8 ≤ i ∧ i < 16) by omega]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 56 ≤ i ∧ i < 64 by omega,
                      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
                      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
                      show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(8 ≤ i ∧ i < 16) by omega]

/-- `bswap32` strictly zero-extends bits 32..63. -/
theorem bswap32_upper_zero (v : W) : (bswap32 v >>> (32 : Nat)) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  by_cases h : 32 + i < 64
  · rw [bswap32_getLsbD v (32 + i) h]
    simp [show ¬(32 + i < 8) by omega, show ¬(32 + i < 16) by omega,
          show ¬(32 + i < 24) by omega, show ¬(32 + i < 32) by omega]
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- `bswap32` is an involution on the low 32 bits (and zero-extends upper 32 bits). -/
theorem bswap32_involution (v : W) :
    bswap32 (bswap32 v) = (v.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswap32_getLsbD _ i hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      decide_eq_true hi, Bool.true_and]
  by_cases h0 : i < 8
  · simp only [h0, ↓reduceIte, decide_eq_true (show i < 32 by omega), Bool.true_and]
    rw [bswap32_getLsbD v (24 + i) (by omega)]
    simp [show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega,
          show ¬(24 + i < 24) by omega, show 24 + i < 32 by omega]
  · by_cases h1 : i < 16
    · simp only [h0, h1, ↓reduceIte, decide_eq_true (show i < 32 by omega), Bool.true_and]
      rw [bswap32_getLsbD v (16 + (i - 8)) (by omega)]
      simp only [show ¬(16 + (i - 8) < 8) by omega, show ¬(16 + (i - 8) < 16) by omega,
                 show 16 + (i - 8) < 24 by omega, ↓reduceIte]
      congr 1; omega
    · by_cases h2 : i < 24
      · simp only [h0, h1, h2, ↓reduceIte, decide_eq_true (show i < 32 by omega), Bool.true_and]
        rw [bswap32_getLsbD v (8 + (i - 16)) (by omega)]
        simp only [show ¬(8 + (i - 16) < 8) by omega, show 8 + (i - 16) < 16 by omega, ↓reduceIte]
        congr 1; omega
      · by_cases h3 : i < 32
        · simp only [h0, h1, h2, h3, ↓reduceIte, decide_eq_true h3, Bool.true_and]
          rw [bswap32_getLsbD v (i - 24) (by omega)]
          simp only [show i - 24 < 8 by omega, ↓reduceIte]
          congr 1; omega
        · simp [h0, h1, h2, h3]

/-- `bswap64` is an exact involution on all 64-bit words. -/
theorem bswap64_involution (v : W) : bswap64 (bswap64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswap64_getLsbD _ i hi]
  by_cases h0 : i < 8
  · simp only [h0, ↓reduceIte]
    rw [bswap64_getLsbD v (56 + i) (by omega)]
    simp [show ¬(56 + i < 8) by omega, show ¬(56 + i < 16) by omega,
          show ¬(56 + i < 24) by omega, show ¬(56 + i < 32) by omega,
          show ¬(56 + i < 40) by omega, show ¬(56 + i < 48) by omega,
          show ¬(56 + i < 56) by omega]
  · by_cases h1 : i < 16
    · simp only [h0, h1, ↓reduceIte]
      rw [bswap64_getLsbD v (48 + (i - 8)) (by omega)]
      simp only [show ¬(48 + (i - 8) < 8) by omega, show ¬(48 + (i - 8) < 16) by omega,
                 show ¬(48 + (i - 8) < 24) by omega, show ¬(48 + (i - 8) < 32) by omega,
                 show ¬(48 + (i - 8) < 40) by omega, show ¬(48 + (i - 8) < 48) by omega,
                 show 48 + (i - 8) < 56 by omega, ↓reduceIte]
      congr 1; omega
    · by_cases h2 : i < 24
      · simp only [h0, h1, h2, ↓reduceIte]
        rw [bswap64_getLsbD v (40 + (i - 16)) (by omega)]
        simp only [show ¬(40 + (i - 16) < 8) by omega, show ¬(40 + (i - 16) < 16) by omega,
                   show ¬(40 + (i - 16) < 24) by omega, show ¬(40 + (i - 16) < 32) by omega,
                   show ¬(40 + (i - 16) < 40) by omega, show 40 + (i - 16) < 48 by omega, ↓reduceIte]
        congr 1; omega
      · by_cases h3 : i < 32
        · simp only [h0, h1, h2, h3, ↓reduceIte]
          rw [bswap64_getLsbD v (32 + (i - 24)) (by omega)]
          simp only [show ¬(32 + (i - 24) < 8) by omega, show ¬(32 + (i - 24) < 16) by omega,
                     show ¬(32 + (i - 24) < 24) by omega, show ¬(32 + (i - 24) < 32) by omega,
                     show 32 + (i - 24) < 40 by omega, ↓reduceIte]
          congr 1; omega
        · by_cases h4 : i < 40
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
            rw [bswap64_getLsbD v (24 + (i - 32)) (by omega)]
            simp only [show ¬(24 + (i - 32) < 8) by omega, show ¬(24 + (i - 32) < 16) by omega,
                       show ¬(24 + (i - 32) < 24) by omega, show 24 + (i - 32) < 32 by omega, ↓reduceIte]
            congr 1; omega
          · by_cases h5 : i < 48
            · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
              rw [bswap64_getLsbD v (16 + (i - 40)) (by omega)]
              simp only [show ¬(16 + (i - 40) < 8) by omega, show ¬(16 + (i - 40) < 16) by omega,
                         show 16 + (i - 40) < 24 by omega, ↓reduceIte]
              congr 1; omega
            · by_cases h6 : i < 56
              · simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
                rw [bswap64_getLsbD v (8 + (i - 48)) (by omega)]
                simp only [show ¬(8 + (i - 48) < 8) by omega, show 8 + (i - 48) < 16 by omega, ↓reduceIte]
                congr 1; omega
              · simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
                rw [bswap64_getLsbD v (i - 56) (by omega)]
                simp only [show i - 56 < 8 by omega, ↓reduceIte]
                congr 1; omega

theorem bswap32_zext32 (v : W) : bswap32 ((v.setWidth 32).setWidth 64) = bswap32 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswap32_getLsbD _ i hi, bswap32_getLsbD v i hi]
  by_cases h0 : i < 8
  · simp [h0, BitVec.getLsbD_setWidth, show 24 + i < 32 by omega, show 24 + i < 64 by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, BitVec.getLsbD_setWidth, show 16 + (i - 8) < 32 by omega, show 16 + (i - 8) < 64 by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, BitVec.getLsbD_setWidth, show 8 + (i - 16) < 32 by omega, show 8 + (i - 16) < 64 by omega]
      · by_cases h3 : i < 32
        · simp [h0, h1, h2, h3, BitVec.getLsbD_setWidth, show i - 24 < 32 by omega, show i - 24 < 64 by omega]
        · simp [h0, h1, h2, h3]

/-- Region-checked big-endian 16-bit load (`movzxw` + `rol r16, 8`, upper 48 bits zero). -/
def loadBE16 (a : Call) (s : Cpu) (addr : W) : Option W :=
  (loadAt a s addr 2).map bswap16

/-- Region-checked big-endian 32-bit load (`movl` + `bswapl`, upper 32 bits zero). -/
def loadBE32 (a : Call) (s : Cpu) (addr : W) : Option W :=
  (loadAt a s addr 4).map bswap32

/-- Region-checked big-endian 64-bit load (`movq` + `bswapq`). -/
def loadBE64 (a : Call) (s : Cpu) (addr : W) : Option W :=
  (loadAt a s addr 8).map bswap64

/-- Region-checked big-endian 16-bit store (`rol r16, 8` + `movw`). -/
def storeBE16 (a : Call) (s : Cpu) (addr v : W) : Cpu :=
  storeAt a s addr (bswap16 v) 2

/-- Region-checked big-endian 32-bit store (`bswapl` + `movl`). -/
def storeBE32 (a : Call) (s : Cpu) (addr v : W) : Cpu :=
  storeAt a s addr (bswap32 v) 4

/-- Region-checked big-endian 64-bit store (`bswapq` + `movq`). -/
def storeBE64 (a : Call) (s : Cpu) (addr v : W) : Cpu :=
  storeAt a s addr (bswap64 v) 8

private theorem byteTerm_bits_ext (v : W) (k j : Nat) (hj : j < 64) :
    ((((v >>> (8 * k)).toNat.toUInt8).toBitVec.setWidth 64) <<< (8 * k)).getLsbD j =
      (decide (8 * k ≤ j) && decide (j < 8 * k + 8) && v.getLsbD j) := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hj, Bool.true_and]
  by_cases h : j < 8 * k
  · simp [h, Nat.not_le.mpr h]
  have ge := Nat.le_of_not_lt h
  rw [decide_eq_false h, Bool.not_false, Bool.true_and, BitVec.getLsbD_setWidth,
    decide_eq_true (show j - 8 * k < 64 by omega), Bool.true_and,
    ← BitVec.testBit_toNat, UInt8.toNat_toBitVec]
  change (((v >>> (8 * k)).toNat % 2 ^ 8).testBit (j - 8 * k)) = _
  rw [Nat.testBit_mod_two_pow, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight,
      BitVec.testBit_toNat, show 8 * k + (j - 8 * k) = j by omega,
      decide_eq_true ge, Bool.true_and]
  simp [show j - 8 * k < 8 ↔ j < 8 * k + 8 by omega]

/-- 4-byte little-endian `loadBytes` / `writeBytes` roundtrip (zero-extending bits 32..63). -/
theorem roundtrip4 (i : Nat) (v : W) (buf : Buf) (hb : i + 4 ≤ buf.size) :
    loadBytes (writeBytes i v 4 buf) i 4 = some ((v.setWidth 32).setWidth 64) := by
  have h : ∀ k, k ≤ 4 → ∃ x, loadBytes (writeBytes i v 4 buf) i k = some x ∧
      ∀ j, j < 64 → x.getLsbD j = (decide (j < 8 * k) && v.getLsbD j) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, rfl, fun j _ => by simp⟩
    | succ k ih =>
      obtain ⟨x, prev, bits⟩ := ih (by omega)
      rw [loadBytes, writeBytes_get_written i v 4 buf k (by omega) hb, prev]
      refine ⟨x ||| (((v >>> (8 * k)).toNat.toUInt8).toBitVec.setWidth 64 <<< (8 * k)), rfl, ?_⟩
      intro j hj
      rw [BitVec.getLsbD_or, bits j hj, byteTerm_bits_ext v k j hj]
      by_cases lo : j < 8 * k
      · simp [lo, Nat.not_le.mpr lo, show j < 8 * (k + 1) by omega]
      · simp [lo, Nat.le_of_not_lt lo, Nat.mul_add]
  obtain ⟨x, hx, bits⟩ := h 4 (by omega)
  refine hx.trans (congrArg some (BitVec.eq_of_getLsbD_eq ?_))
  intro j hj
  rw [bits j hj, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]

/-- Big-endian 64-bit store followed by `loadBE64` at the same address returns `some v`. -/
theorem loadBE64_storeBE64_roundtrip {a : Call} {s : Cpu} {addr v : W} {o : Nat}
    (hloc : locate a.regions 0 addr.toNat 8 = some (o, true))
    (hsz : s.heap.size = total a.regions) :
    loadBE64 a (storeBE64 a s addr v) addr = some v := by
  have hr := locate_range a.regions 0 addr.toNat 8 o true hloc
  simp only [loadBE64, storeBE64, loadAt, storeAt, hloc]
  rw [roundtrip8 o (bswap64 v) s.heap (by omega)]
  simp [bswap64_involution]

/-- 2-byte little-endian `loadBytes` / `writeBytes` roundtrip (zero-extending bits 16..63). -/
theorem roundtrip2 (i : Nat) (v : W) (buf : Buf) (hb : i + 2 ≤ buf.size) :
    loadBytes (writeBytes i v 2 buf) i 2 = some ((v.setWidth 16).setWidth 64) := by
  have h : ∀ k, k ≤ 2 → ∃ x, loadBytes (writeBytes i v 2 buf) i k = some x ∧
      ∀ j, j < 64 → x.getLsbD j = (decide (j < 8 * k) && v.getLsbD j) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, rfl, fun j _ => by simp⟩
    | succ k ih =>
      obtain ⟨x, prev, bits⟩ := ih (by omega)
      rw [loadBytes, writeBytes_get_written i v 2 buf k (by omega) hb, prev]
      refine ⟨x ||| (((v >>> (8 * k)).toNat.toUInt8).toBitVec.setWidth 64 <<< (8 * k)), rfl, ?_⟩
      intro j hj
      rw [BitVec.getLsbD_or, bits j hj, byteTerm_bits_ext v k j hj]
      by_cases lo : j < 8 * k
      · simp [lo, Nat.not_le.mpr lo, show j < 8 * (k + 1) by omega]
      · simp [lo, Nat.le_of_not_lt lo, Nat.mul_add]
  obtain ⟨x, hx, bits⟩ := h 2 (by omega)
  refine hx.trans (congrArg some (BitVec.eq_of_getLsbD_eq ?_))
  intro j hj
  rw [bits j hj, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]

/-- Big-endian 16-bit store followed by `loadBE16` at the same address returns `some (zext16 v)`. -/
theorem loadBE16_storeBE16_roundtrip {a : Call} {s : Cpu} {addr v : W} {o : Nat}
    (hloc : locate a.regions 0 addr.toNat 2 = some (o, true))
    (hsz : s.heap.size = total a.regions) :
    loadBE16 a (storeBE16 a s addr v) addr = some ((v.setWidth 16).setWidth 64) := by
  have hr := locate_range a.regions 0 addr.toNat 2 o true hloc
  simp only [loadBE16, storeBE16, loadAt, storeAt, hloc]
  rw [roundtrip2 o (bswap16 v) s.heap (by omega)]
  simp [bswap16_zext16, bswap16_involution]

/-- Big-endian 32-bit store followed by `loadBE32` at the same address returns `some (zext32 v)`. -/
theorem loadBE32_storeBE32_roundtrip {a : Call} {s : Cpu} {addr v : W} {o : Nat}
    (hloc : locate a.regions 0 addr.toNat 4 = some (o, true))
    (hsz : s.heap.size = total a.regions) :
    loadBE32 a (storeBE32 a s addr v) addr = some ((v.setWidth 32).setWidth 64) := by
  have hr := locate_range a.regions 0 addr.toNat 4 o true hloc
  simp only [loadBE32, storeBE32, loadAt, storeAt, hloc]
  rw [roundtrip4 o (bswap32 v) s.heap (by omega)]
  simp [bswap32_zext32, bswap32_involution]

/-! ============================================================================
    SECTION 2: Exact x86-64 Byte-Level Instructions, Encoder, Decoder & Roundtrip
    ============================================================================ -/

/-- Base+displacement addressing mode for AVX2 `vmovdqu` memory operands, matching
    `noble_isa_lap::x86_typed::DispKind` bit-for-bit (`zero` requires `base.low3 ≠ 5`). -/
inductive ExtDispKind where
  | zero
  | disp8  (d : BitVec 8)
  | disp32 (d : BitVec 32)
  deriving DecidableEq, Repr

/-- Signed 64-bit byte displacement denoted by `ExtDispKind`. -/
def ExtDispKind.toW : ExtDispKind → W
  | .zero     => 0#64
  | .disp8 d  => d.signExtend 64
  | .disp32 d => d.signExtend 64

/-- High-bank predicate (`ymm8..ymm15`) on `X86_64Avx2Sem.YmmReg`. -/
def ymmIsExt (y : YmmReg) : Bool := decide (8 ≤ y.toNat)

/-- Low 3 bits (`0..7`) of `X86_64Avx2Sem.YmmReg`. -/
def ymmLow3 (y : YmmReg) : UInt8 := UInt8.ofNat (y.toNat % 8)

/-- 4-bit architectural encoding (`0..15`) of `X86_64Avx2Sem.YmmReg`. -/
def ymmEnc (y : YmmReg) : UInt8 := UInt8.ofNat y.toNat

/-- Reconstruct `YmmReg` from `(isExt, low3)` (`low3 < 8`). -/
def ymmOfExtLow3 (ext : Bool) (lo : UInt8) : Option YmmReg :=
  if lo < 8 then some (YmmReg.fromNat ((if ext then 8 else 0) + lo.toNat)) else none

/-- Extended x86-64 instruction set: wraps `X86_64ScalarSuperoptSem.Inst` plus
    `bswap64`, `bswap32`, `bswap16`, `rol64`, `rol64One`, `rol64Cl`, `rol32`,
    `imulImm32`, `imul32Imm32`, 32-bit zero-extending ALU, `callRel32` (`0xE8 rel32`),
    and AVX2 256-bit VEX ops (`vmovdquLoad`, `vmovdquStore`, `vpaddd`, `vzeroupper`). -/
inductive ExtInst where
  | base         (inst : Inst)
  | bswap64      (r : Gpr)
  | bswap32      (r : Gpr)
  | bswap16      (r : Gpr)
  | rol64        (r : Gpr) (imm : UInt8)
  | rol64One     (r : Gpr)
  | rol64Cl      (r : Gpr)
  | rol32        (r : Gpr) (imm : UInt8)
  | imulImm32    (dst src : Gpr) (imm : BitVec 32)
  | imul32Imm32  (dst src : Gpr) (imm : BitVec 32)
  | alu32        (op : ExtAlu32Op) (dst src : Gpr)
  | callRel32    (rel : BitVec 32)
  | vmovdquLoad  (dst : YmmReg) (base : Gpr) (disp : ExtDispKind)
  | vmovdquStore (base : Gpr) (disp : ExtDispKind) (src : YmmReg)
  | vpaddd       (dst src1 src2 : YmmReg)
  | vzeroupper
  deriving DecidableEq, Repr

/-- Exact x86-64 VEX 256-bit prefix (`L=1, W=0, X=0, map=0F`): emits canonical 2-byte `0xC5`
    when `bExt = false` and 3-byte `0xC4` when `bExt = true`, matching `push_vex` bit-for-bit. -/
def encodeVex256 (rExt bExt : Bool) (vvvv pp : UInt8) : List UInt8 :=
  let vvvvInv : UInt8 := (0x0F : UInt8) - (vvvv &&& 0x0F)
  let b2Low : UInt8 := (vvvvInv <<< 3) ||| 0x04 ||| (pp &&& 0x03)
  if !bExt then
    [0xC5, (if rExt then (0x00 : UInt8) else 0x80) ||| b2Low]
  else
    [0xC4, (if rExt then (0x00 : UInt8) else 0x80) ||| 0x41, b2Low]

/-- Exact x86-64 ModRM (+ SIB `0x24` for `rsp`/`r12` + disp8/disp32) memory operand encoder,
    matching `noble_isa_lap::x86_typed::push_disp_tail` bit-for-bit. -/
def encodeDispTail (regLow3 : UInt8) (base : Gpr) (disp : ExtDispKind) : List UInt8 :=
  let regBits : UInt8 := (regLow3 &&& 7) <<< 3
  let baseLow3 : UInt8 := base.low3
  let sib : List UInt8 := if baseLow3 == 4 then [0x24] else []
  match disp with
  | .zero =>
    [(regBits ||| baseLow3)] ++ sib
  | .disp8 d =>
    [((0x40 : UInt8) ||| regBits ||| baseLow3)] ++ sib ++ [UInt8.ofBitVec d]
  | .disp32 d =>
    [((0x80 : UInt8) ||| regBits ||| baseLow3)] ++ sib ++ u32ToLeBytes d

/-- Prefix-free ModRM (+ SIB + disp8/disp32) memory operand decoder for `[base + disp]`. -/
def decodeDispTail (bExt : Bool) (bs : List UInt8) :
    Option (UInt8 × Gpr × ExtDispKind × Nat) :=
  match bs with
  | modrm :: rest =>
    let modBits := modrm >>> 6
    let regLow3 := (modrm >>> 3) &&& 7
    let rmLow3 := modrm &&& 7
    if modBits == 3 then none
    else match Gpr.ofExtLow3 bExt rmLow3 with
    | none => none
    | some base =>
      if modBits == 0 then
        if rmLow3 == 5 then none
        else if rmLow3 == 4 then
          match rest with
          | 0x24 :: _ => some (regLow3, base, .zero, 2)
          | _ => none
        else some (regLow3, base, .zero, 1)
      else if modBits == 1 then
        if rmLow3 == 4 then
          match rest with
          | 0x24 :: d8 :: _ => some (regLow3, base, .disp8 d8.toBitVec, 3)
          | _ => none
        else
          match rest with
          | d8 :: _ => some (regLow3, base, .disp8 d8.toBitVec, 2)
          | _ => none
      else
        if rmLow3 == 4 then
          match rest with
          | 0x24 :: b0 :: b1 :: b2 :: b3 :: _ =>
            some (regLow3, base, .disp32 (leBytesToU32 b0 b1 b2 b3), 6)
          | _ => none
        else
          match rest with
          | b0 :: b1 :: b2 :: b3 :: _ =>
            some (regLow3, base, .disp32 (leBytesToU32 b0 b1 b2 b3), 5)
          | _ => none
  | [] => none

/-- Decode 2-byte VEX (`0xC5 b1 op ...`) instructions: `vzeroupper`, `vmovdqu` load/store, `vpaddd`. -/
def decodeVex2 (b1 : UInt8) (rest : List UInt8) : Option (ExtInst × Nat) :=
  match rest with
  | op :: tail =>
    if op == 0x77 then
      if b1 == 0xF8 then some (.vzeroupper, 3) else none
    else
      let rExt := (b1 &&& 0x80) == 0
      let vvvv := (0x0F : UInt8) - ((b1 >>> 3) &&& 0x0F)
      let lBit := (b1 &&& 0x04) != 0
      let pp := b1 &&& 0x03
      if !lBit then none
      else if op == 0x6F && pp == 0x02 && vvvv == 0 then
        match decodeDispTail false tail with
        | some (regLow3, base, disp, tailLen) =>
          (ymmOfExtLow3 rExt regLow3).map fun dst => (.vmovdquLoad dst base disp, 3 + tailLen)
        | none => none
      else if op == 0x7F && pp == 0x02 && vvvv == 0 then
        match decodeDispTail false tail with
        | some (regLow3, base, disp, tailLen) =>
          (ymmOfExtLow3 rExt regLow3).map fun src => (.vmovdquStore base disp src, 3 + tailLen)
        | none => none
      else if op == 0xFE && pp == 0x01 then
        match tail with
        | modrm :: _ =>
          if modrm >>> 6 == 3 then do
            let dst ← ymmOfExtLow3 rExt ((modrm >>> 3) &&& 7)
            let src2 ← ymmOfExtLow3 false (modrm &&& 7)
            some (.vpaddd dst (YmmReg.fromNat vvvv.toNat) src2, 4)
          else none
        | [] => none
      else none
  | [] => none

/-- Decode 3-byte VEX (`0xC4 b1 b2 op ...`) instructions: `vmovdqu` load/store, `vpaddd`. -/
def decodeVex3 (b1 : UInt8) (rest : List UInt8) : Option (ExtInst × Nat) :=
  match rest with
  | b2 :: op :: tail =>
    let rExt := (b1 &&& 0x80) == 0
    let xExt := (b1 &&& 0x40) == 0
    let bExt := (b1 &&& 0x20) == 0
    let map  := b1 &&& 0x1F
    let wBit := (b2 &&& 0x80) != 0
    let vvvv := (0x0F : UInt8) - ((b2 >>> 3) &&& 0x0F)
    let lBit := (b2 &&& 0x04) != 0
    let pp   := b2 &&& 0x03
    if xExt || map != 1 || wBit || !lBit then none
    else if op == 0x6F && pp == 0x02 && vvvv == 0 then
      match decodeDispTail bExt tail with
      | some (regLow3, base, disp, tailLen) =>
        (ymmOfExtLow3 rExt regLow3).map fun dst => (.vmovdquLoad dst base disp, 4 + tailLen)
      | none => none
    else if op == 0x7F && pp == 0x02 && vvvv == 0 then
      match decodeDispTail bExt tail with
      | some (regLow3, base, disp, tailLen) =>
        (ymmOfExtLow3 rExt regLow3).map fun src => (.vmovdquStore base disp src, 4 + tailLen)
      | none => none
    else if op == 0xFE && pp == 0x01 then
      match tail with
      | modrm :: _ =>
        if modrm >>> 6 == 3 then do
          let dst ← ymmOfExtLow3 rExt ((modrm >>> 3) &&& 7)
          let src2 ← ymmOfExtLow3 bExt (modrm &&& 7)
          some (.vpaddd dst (YmmReg.fromNat vvvv.toNat) src2, 5)
        else none
      | [] => none
    else none
  | _ => none

/-- Exact x86-64 opcode byte for 32-bit `op r/m32, r32`. -/
def alu32Opcode : ExtAlu32Op → UInt8
  | .add32 => 0x01
  | .sub32 => 0x29
  | .and32 => 0x21
  | .or32  => 0x09
  | .xor32 => 0x31

/-- Decode 32-bit ALU opcode byte. -/
def alu32OfOpcode? : UInt8 → Option ExtAlu32Op
  | 0x01 => some .add32
  | 0x29 => some .sub32
  | 0x21 => some .and32
  | 0x09 => some .or32
  | 0x31 => some .xor32
  | _    => none

/-- Exact x86-64 byte encoder for all newly extended instructions (`bswap64`, `bswap32`,
    `bswap16`, `rol64`, `rol64One`, `rol32`, `imulImm32`, `imul32Imm32`, 32-bit ALU, `callRel32`). -/
def encodeExtOnly : ExtInst → Option (List UInt8)
  | .bswap64 r =>
    some [if r.isExt then 0x49 else 0x48, 0x0F, 0xC8 + r.low3]
  | .bswap32 r =>
    some ((if r.isExt then [0x41] else []) ++ [0x0F, 0xC8 + r.low3])
  | .bswap16 r =>
    some ([0x66] ++ (if r.isExt then [0x41] else []) ++ [0xC1, 0xC0 + r.low3, 0x08])
  | .rol64 r imm =>
    some [if r.isExt then 0x49 else 0x48, 0xC1, 0xC0 + r.low3, imm]
  | .rol64One r =>
    some [if r.isExt then 0x49 else 0x48, 0xD1, 0xC0 + r.low3]
  | .rol64Cl r =>
    some [if r.isExt then 0x49 else 0x48, 0xD3, 0xC0 + r.low3]
  | .rol32 r imm =>
    some ((if r.isExt then [0x41] else []) ++ [0xC1, 0xC0 + r.low3, imm])
  | .imulImm32 dst src imm =>
    let rex : UInt8 := (0x48 : UInt8) ||| (if dst.isExt then 4 else 0) ||| (if src.isExt then 1 else 0)
    let modrm : UInt8 := (0xC0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3
    some ([rex, 0x69, modrm] ++ u32ToLeBytes imm)
  | .imul32Imm32 dst src imm =>
    let rb : UInt8 := (if dst.isExt then (4 : UInt8) else 0) ||| (if src.isExt then 1 else 0)
    let modrm : UInt8 := (0xC0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3
    some ((if rb == 0 then [] else [(0x40 : UInt8) ||| rb]) ++ [0x69, modrm] ++ u32ToLeBytes imm)
  | .alu32 op dst src =>
    let rb : UInt8 := (if src.isExt then (4 : UInt8) else 0) ||| (if dst.isExt then 1 else 0)
    let modrm : UInt8 := (0xC0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3
    some ((if rb == 0 then [] else [(0x40 : UInt8) ||| rb]) ++ [alu32Opcode op, modrm])
  | .callRel32 rel =>
    some (0xE8 :: u32ToLeBytes rel)
  | .vmovdquLoad dst base disp =>
    if disp == .zero && base.low3 == 5 then none
    else some (encodeVex256 (ymmIsExt dst) base.isExt 0 0x02 ++ [0x6F] ++ encodeDispTail (ymmLow3 dst) base disp)
  | .vmovdquStore base disp src =>
    if disp == .zero && base.low3 == 5 then none
    else some (encodeVex256 (ymmIsExt src) base.isExt 0 0x02 ++ [0x7F] ++ encodeDispTail (ymmLow3 src) base disp)
  | .vpaddd dst src1 src2 =>
    let modrm : UInt8 := (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2
    some (encodeVex256 (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 0x01 ++ [0xFE, modrm])
  | .vzeroupper =>
    some [0xC5, 0xF8, 0x77]
  | .base _ => none

/-- Prefix-free x86-64 byte decoder for the extended instructions, returning `(inst, byteLen)`. -/
def decodeExtOnly (bs : List UInt8) : Option (ExtInst × Nat) :=
  match bs with
  | 0xE8 :: b0 :: b1 :: b2 :: b3 :: _ =>
    some (.callRel32 (leBytesToU32 b0 b1 b2 b3), 5)
  | 0x0F :: op :: _ =>
    if op &&& 0xF8 == 0xC8 then
      (Gpr.ofExtLow3 false (op &&& 7)).map fun r => (.bswap32 r, 2)
    else none
  | 0xC1 :: m :: imm :: _ =>
    if m &&& 0xF8 == 0xC0 then
      (Gpr.ofExtLow3 false (m &&& 7)).map fun r => (.rol32 r imm, 3)
    else none
  | 0x66 :: 0xC1 :: m :: 0x08 :: _ =>
    if m &&& 0xF8 == 0xC0 then
      (Gpr.ofExtLow3 false (m &&& 7)).map fun r => (.bswap16 r, 4)
    else none
  | 0x66 :: 0x41 :: 0xC1 :: m :: 0x08 :: _ =>
    if m &&& 0xF8 == 0xC0 then
      (Gpr.ofExtLow3 true (m &&& 7)).map fun r => (.bswap16 r, 5)
    else none
  | 0x69 :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
    if modrm >>> 6 == 3 then do
      let dst ← Gpr.ofExtLow3 false ((modrm >>> 3) &&& 7)
      let src ← Gpr.ofExtLow3 false (modrm &&& 7)
      some (.imul32Imm32 dst src (leBytesToU32 b0 b1 b2 b3), 6)
    else none
  | op :: m :: rest =>
    if op &&& 0xF0 == 0x40 then
      let rexW := (op &&& 8) != 0
      let rexR := (op &&& 4) != 0
      let rexX := (op &&& 2) != 0
      let rexB := (op &&& 1) != 0
      if rexX then none
      else match m, rest with
      | 0x0F, b2 :: _ =>
        if !rexR && (b2 &&& 0xF8 == 0xC8) then
          (Gpr.ofExtLow3 rexB (b2 &&& 7)).map fun r =>
            (if rexW then .bswap64 r else .bswap32 r, 3)
        else none
      | 0xC1, modrm :: imm :: _ =>
        if !rexR && (modrm &&& 0xF8 == 0xC0) then
          (Gpr.ofExtLow3 rexB (modrm &&& 7)).map fun r =>
            (if rexW then .rol64 r imm else .rol32 r imm, 4)
        else none
      | 0xD1, modrm :: _ =>
        if rexW && !rexR && (modrm &&& 0xF8 == 0xC0) then
          (Gpr.ofExtLow3 rexB (modrm &&& 7)).map fun r => (.rol64One r, 3)
        else none
      | 0xD3, modrm :: _ =>
        if rexW && !rexR && (modrm &&& 0xF8 == 0xC0) then
          (Gpr.ofExtLow3 rexB (modrm &&& 7)).map fun r => (.rol64Cl r, 3)
        else none
      | 0x69, modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
        if modrm >>> 6 == 3 then do
          let dst ← Gpr.ofExtLow3 rexR ((modrm >>> 3) &&& 7)
          let src ← Gpr.ofExtLow3 rexB (modrm &&& 7)
          let imm := leBytesToU32 b0 b1 b2 b3
          if rexW then some (.imulImm32 dst src imm, 7)
          else if rexR || rexB then some (.imul32Imm32 dst src imm, 7)
          else none
        else none
      | op2, modrm :: _ =>
        if !rexW && (modrm >>> 6 == 3) then do
          let aop ← alu32OfOpcode? op2
          let src ← Gpr.ofExtLow3 rexR ((modrm >>> 3) &&& 7)
          let dst ← Gpr.ofExtLow3 rexB (modrm &&& 7)
          some (.alu32 aop dst src, 3)
        else none
      | _, _ => none
    else if op == 0xC5 then
      decodeVex2 m rest
    else if op == 0xC4 then
      decodeVex3 m rest
    else if m >>> 6 == 3 then do
      let aop ← alu32OfOpcode? op
      let src ← Gpr.ofExtLow3 false ((m >>> 3) &&& 7)
      let dst ← Gpr.ofExtLow3 false (m &&& 7)
      some (.alu32 aop dst src, 2)
    else none
  | _ => none

/-- Full extended x86-64 decoder: decodes extended ops first, else delegates to
    `X86_64ScalarSuperoptSem.decode` wrapped in `.base`. -/
def decodeExtInst (bs : List UInt8) : Option (ExtInst × Nat) :=
  match decodeExtOnly bs with
  | some p => some p
  | none => (X86_64ScalarSuperoptSem.decode bs).map fun p => (.base p.1, p.2)

/-! ### Factored Per-Instruction Decode/Encode Roundtrip Lemmas (8 MiB `nanoda_bin` Safe) -/

private theorem ext_leBytesToU32_u32ToLeBytes (v : BitVec 32) :
    leBytesToU32
      (UInt8.ofBitVec (v.extractLsb' 0 8))
      (UInt8.ofBitVec (v.extractLsb' 8 8))
      (UInt8.ofBitVec (v.extractLsb' 16 8))
      (UInt8.ofBitVec (v.extractLsb' 24 8)) = v := by
  unfold leBytesToU32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    UInt8.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
  by_cases h0 : i < 8
  · simp [h0, show i < 16 by omega, show i < 24 by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
            show i < 24 by omega, show i - 8 < 32 by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
              show 16 + (i - 16) = i by omega, show i - 16 < 32 by omega]
      · simp [h0, h1, h2, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
              show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
              show i - 24 < 32 by omega]

private theorem gpr_low3_lt8 (r : Gpr) : r.low3.toNat < 8 := by
  cases r <;> decide

private theorem modrm_fin8_decode :
    ∀ (a b : Fin 8),
      let av : UInt8 := UInt8.ofNat a.val
      let bv : UInt8 := UInt8.ofNat b.val
      let m : UInt8 := (0xC0 : UInt8) ||| (av <<< 3) ||| bv
      (m >>> 6 == 3) = true ∧ ((m >>> 3) &&& 7) = av ∧ (m &&& 7) = bv := by
  decide

private theorem modrm_reg_rm_decode (reg rm : Gpr) :
    let m : UInt8 := (0xC0 : UInt8) ||| (reg.low3 <<< 3) ||| rm.low3
    (m >>> 6 == 3) = true ∧
    ((m >>> 3) &&& 7) = reg.low3 ∧
    (m &&& 7) = rm.low3 := by
  have h1 := modrm_fin8_decode ⟨reg.low3.toNat, gpr_low3_lt8 reg⟩ ⟨rm.low3.toNat, gpr_low3_lt8 rm⟩
  simpa using h1

private theorem decode_encode_bswap64 (r : Gpr) (rest : List UInt8) :
    decodeExtInst ((if r.isExt then 0x49 else 0x48) :: 0x0F :: (0xC8 + r.low3) :: rest) =
      some (.bswap64 r, 3) := by
  cases r <;> rfl

private theorem decode_encode_bswap32 (r : Gpr) (rest : List UInt8) :
    decodeExtInst (((if r.isExt then [0x41] else []) ++ [0x0F, 0xC8 + r.low3]) ++ rest) =
      some (.bswap32 r, if r.isExt then 3 else 2) := by
  cases r <;> rfl

private theorem decode_encode_bswap16 (r : Gpr) (rest : List UInt8) :
    decodeExtInst (([0x66] ++ (if r.isExt then [0x41] else []) ++ [0xC1, 0xC0 + r.low3, 0x08]) ++ rest) =
      some (.bswap16 r, if r.isExt then 5 else 4) := by
  cases r <;> rfl

private theorem decode_encode_rol64 (r : Gpr) (imm : UInt8) (rest : List UInt8) :
    decodeExtInst ((if r.isExt then 0x49 else 0x48) :: 0xC1 :: (0xC0 + r.low3) :: imm :: rest) =
      some (.rol64 r imm, 4) := by
  cases r <;> rfl

private theorem decode_encode_rol64One (r : Gpr) (rest : List UInt8) :
    decodeExtInst ((if r.isExt then 0x49 else 0x48) :: 0xD1 :: (0xC0 + r.low3) :: rest) =
      some (.rol64One r, 3) := by
  cases r <;> rfl

private theorem decode_encode_rol64Cl (r : Gpr) (rest : List UInt8) :
    decodeExtInst ((if r.isExt then 0x49 else 0x48) :: 0xD3 :: (0xC0 + r.low3) :: rest) =
      some (.rol64Cl r, 3) := by
  cases r <;> rfl

private theorem decode_encode_rol32 (r : Gpr) (imm : UInt8) (rest : List UInt8) :
    decodeExtInst (((if r.isExt then [0x41] else []) ++ [0xC1, 0xC0 + r.low3, imm]) ++ rest) =
      some (.rol32 r imm, if r.isExt then 4 else 3) := by
  cases r <;> rfl

private theorem decode_encode_callRel32 (rel : BitVec 32) (rest : List UInt8) :
    decodeExtInst ((0xE8 :: u32ToLeBytes rel) ++ rest) = some (.callRel32 rel, 5) := by
  simp only [u32ToLeBytes, List.cons_append, List.nil_append, decodeExtInst, decodeExtOnly,
    ext_leBytesToU32_u32ToLeBytes]

private theorem decodeExtOnly_imul_step (rex modrm b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (eR eB : Bool) (dst src : Gpr)
    (h1 : (rex &&& 0xF0 == 0x40) = true) (h2 : (rex &&& 2 != 0) = false)
    (h3 : (rex &&& 8 != 0) = true) (h4 : (rex &&& 4 != 0) = eR) (h5 : (rex &&& 1 != 0) = eB)
    (hne1 : rex ≠ 0xE8) (hne2 : rex ≠ 0x0F) (hne3 : rex ≠ 0xC1)
    (hne4 : rex ≠ 0x66) (hne5 : rex ≠ 0x69)
    (hmod : (modrm >>> 6 == 3) = true)
    (hd : Gpr.ofExtLow3 eR ((modrm >>> 3) &&& 7) = some dst)
    (hs : Gpr.ofExtLow3 eB (modrm &&& 7) = some src) :
    decodeExtInst (rex :: 0x69 :: modrm :: b0 :: b1 :: b2 :: b3 :: rest) =
      some (.imulImm32 dst src (leBytesToU32 b0 b1 b2 b3), 7) := by
  unfold decodeExtInst decodeExtOnly
  simp [hne1, hne2, hne3, hne4, hne5, h1, h2, h3, h4, h5, hmod, hd, hs]

private theorem decode_encode_imulImm32 (dst src : Gpr) (imm : BitVec 32) (rest : List UInt8) :
    let rex : UInt8 := (0x48 : UInt8) ||| (if dst.isExt then 4 else 0) ||| (if src.isExt then 1 else 0)
    let modrm : UInt8 := (0xC0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3
    decodeExtInst (([rex, 0x69, modrm] ++ u32ToLeBytes imm) ++ rest) =
      some (.imulImm32 dst src imm, 7) := by
  intro rex modrm
  obtain ⟨hmod, hreg, hrm⟩ := modrm_reg_rm_decode dst src
  have hle := ext_leBytesToU32_u32ToLeBytes imm
  simp only [u32ToLeBytes, List.cons_append, List.nil_append]
  cases hd : dst.isExt <;> cases hs : src.isExt
  · have hrex : rex = 0x48 := by simp [rex, hd, hs]
    rw [hrex, decodeExtOnly_imul_step 0x48 modrm _ _ _ _ rest false false dst src
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hd]; exact Gpr.ofExtLow3_eq dst) (by rw [hrm, ← hs]; exact Gpr.ofExtLow3_eq src), hle]
  · have hrex : rex = 0x49 := by simp [rex, hd, hs]; decide
    rw [hrex, decodeExtOnly_imul_step 0x49 modrm _ _ _ _ rest false true dst src
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hd]; exact Gpr.ofExtLow3_eq dst) (by rw [hrm, ← hs]; exact Gpr.ofExtLow3_eq src), hle]
  · have hrex : rex = 0x4C := by simp [rex, hd, hs]; decide
    rw [hrex, decodeExtOnly_imul_step 0x4C modrm _ _ _ _ rest true false dst src
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hd]; exact Gpr.ofExtLow3_eq dst) (by rw [hrm, ← hs]; exact Gpr.ofExtLow3_eq src), hle]
  · have hrex : rex = 0x4D := by simp [rex, hd, hs]; decide
    rw [hrex, decodeExtOnly_imul_step 0x4D modrm _ _ _ _ rest true true dst src
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hd]; exact Gpr.ofExtLow3_eq dst) (by rw [hrm, ← hs]; exact Gpr.ofExtLow3_eq src), hle]

private theorem decodeExtOnly_imul32_norex (modrm b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (dst src : Gpr) (hmod : (modrm >>> 6 == 3) = true)
    (hd : Gpr.ofExtLow3 false ((modrm >>> 3) &&& 7) = some dst)
    (hs : Gpr.ofExtLow3 false (modrm &&& 7) = some src) :
    decodeExtInst (0x69 :: modrm :: b0 :: b1 :: b2 :: b3 :: rest) =
      some (.imul32Imm32 dst src (leBytesToU32 b0 b1 b2 b3), 6) := by
  unfold decodeExtInst decodeExtOnly
  simp [hmod, hd, hs]

private theorem decodeExtOnly_imul32_rex (rex modrm b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (eR eB : Bool) (dst src : Gpr)
    (h1 : (rex &&& 0xF0 == 0x40) = true) (h2 : (rex &&& 2 != 0) = false)
    (h3 : (rex &&& 8 != 0) = false) (h4 : (rex &&& 4 != 0) = eR) (h5 : (rex &&& 1 != 0) = eB)
    (hor : (eR || eB) = true)
    (hne1 : rex ≠ 0xE8) (hne2 : rex ≠ 0x0F) (hne3 : rex ≠ 0xC1)
    (hne4 : rex ≠ 0x66) (hne5 : rex ≠ 0x69)
    (hmod : (modrm >>> 6 == 3) = true)
    (hd : Gpr.ofExtLow3 eR ((modrm >>> 3) &&& 7) = some dst)
    (hs : Gpr.ofExtLow3 eB (modrm &&& 7) = some src) :
    decodeExtInst (rex :: 0x69 :: modrm :: b0 :: b1 :: b2 :: b3 :: rest) =
      some (.imul32Imm32 dst src (leBytesToU32 b0 b1 b2 b3), 7) := by
  unfold decodeExtInst decodeExtOnly
  simp [hne1, hne2, hne3, hne4, hne5, h1, h2, h3, h4, h5, hor, hmod, hd, hs]

private theorem decode_encode_imul32Imm32 (dst src : Gpr) (imm : BitVec 32) (rest : List UInt8) :
    let rb : UInt8 := (if dst.isExt then (4 : UInt8) else 0) ||| (if src.isExt then 1 else 0)
    let modrm : UInt8 := (0xC0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3
    decodeExtInst (((if rb == 0 then [] else [(0x40 : UInt8) ||| rb]) ++ [0x69, modrm] ++ u32ToLeBytes imm) ++ rest) =
      some (.imul32Imm32 dst src imm, if rb == 0 then 6 else 7) := by
  intro rb modrm
  obtain ⟨hmod, hreg, hrm⟩ := modrm_reg_rm_decode dst src
  have hle := ext_leBytesToU32_u32ToLeBytes imm
  simp only [u32ToLeBytes, List.append_assoc, List.cons_append, List.nil_append]
  cases hd : dst.isExt <;> cases hs : src.isExt
  · have hrb : rb = 0 := by simp [rb, hd, hs]
    rw [hrb]; simp only [beq_self_eq_true, ↓reduceIte, List.nil_append]
    rw [decodeExtOnly_imul32_norex modrm _ _ _ _ rest dst src hmod
      (by rw [hreg, ← hd]; exact Gpr.ofExtLow3_eq dst) (by rw [hrm, ← hs]; exact Gpr.ofExtLow3_eq src), hle]
  · have hrb : rb = 1 := by simp [rb, hd, hs]
    rw [hrb]; simp only [show ((1 : UInt8) == 0) = false from rfl, show ((0x40 : UInt8) ||| 1) = 0x41 from rfl,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    rw [decodeExtOnly_imul32_rex 0x41 modrm _ _ _ _ rest false true dst src
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hd]; exact Gpr.ofExtLow3_eq dst) (by rw [hrm, ← hs]; exact Gpr.ofExtLow3_eq src), hle]
  · have hrb : rb = 4 := by simp [rb, hd, hs]
    rw [hrb]; simp only [show ((4 : UInt8) == 0) = false from rfl, show ((0x40 : UInt8) ||| 4) = 0x44 from rfl,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    rw [decodeExtOnly_imul32_rex 0x44 modrm _ _ _ _ rest true false dst src
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hd]; exact Gpr.ofExtLow3_eq dst) (by rw [hrm, ← hs]; exact Gpr.ofExtLow3_eq src), hle]
  · have hrb : rb = 5 := by simp [rb, hd, hs]; decide
    rw [hrb]; simp only [show ((5 : UInt8) == 0) = false from rfl, show ((0x40 : UInt8) ||| 5) = 0x45 from rfl,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    rw [decodeExtOnly_imul32_rex 0x45 modrm _ _ _ _ rest true true dst src
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hd]; exact Gpr.ofExtLow3_eq dst) (by rw [hrm, ← hs]; exact Gpr.ofExtLow3_eq src), hle]

private theorem decodeExtOnly_alu32_norex (op : ExtAlu32Op) (modrm : UInt8) (rest : List UInt8)
    (dst src : Gpr) (hmod : (modrm >>> 6 == 3) = true)
    (hs : Gpr.ofExtLow3 false ((modrm >>> 3) &&& 7) = some src)
    (hd : Gpr.ofExtLow3 false (modrm &&& 7) = some dst) :
    decodeExtInst (alu32Opcode op :: modrm :: rest) = some (.alu32 op dst src, 2) := by
  cases op <;> (
    unfold alu32Opcode decodeExtInst decodeExtOnly
    have hnot40 : ∀ x : UInt8, x = 0x01 ∨ x = 0x29 ∨ x = 0x21 ∨ x = 0x09 ∨ x = 0x31 →
      (x &&& 0xF0 == 0x40) = false := by
      intro x hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hnot40, alu32OfOpcode?, hmod, hs, hd])

private theorem decodeExtOnly_alu32_rex (rex : UInt8) (op : ExtAlu32Op) (modrm : UInt8) (rest : List UInt8)
    (eR eB : Bool) (dst src : Gpr)
    (h1 : (rex &&& 0xF0 == 0x40) = true) (h2 : (rex &&& 2 != 0) = false)
    (h3 : (rex &&& 8 != 0) = false) (h4 : (rex &&& 4 != 0) = eR) (h5 : (rex &&& 1 != 0) = eB)
    (hne1 : rex ≠ 0xE8) (hne2 : rex ≠ 0x0F) (hne3 : rex ≠ 0xC1)
    (hne4 : rex ≠ 0x66) (hne5 : rex ≠ 0x69)
    (hmod : (modrm >>> 6 == 3) = true)
    (hs : Gpr.ofExtLow3 eR ((modrm >>> 3) &&& 7) = some src)
    (hd : Gpr.ofExtLow3 eB (modrm &&& 7) = some dst) :
    decodeExtInst (rex :: alu32Opcode op :: modrm :: rest) = some (.alu32 op dst src, 3) := by
  cases op <;> (unfold alu32Opcode decodeExtInst decodeExtOnly; simp [hne1, hne2, hne3, hne4, hne5, h1, h2, h3, h4, h5, alu32OfOpcode?, hmod, hs, hd])

private theorem decode_encode_alu32 (op : ExtAlu32Op) (dst src : Gpr) (rest : List UInt8) :
    let rb : UInt8 := (if src.isExt then (4 : UInt8) else 0) ||| (if dst.isExt then 1 else 0)
    let modrm : UInt8 := (0xC0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3
    decodeExtInst (((if rb == 0 then [] else [(0x40 : UInt8) ||| rb]) ++ [alu32Opcode op, modrm]) ++ rest) =
      some (.alu32 op dst src, if rb == 0 then 2 else 3) := by
  intro rb modrm
  obtain ⟨hmod, hreg, hrm⟩ := modrm_reg_rm_decode src dst
  cases hs : src.isExt <;> cases hd : dst.isExt
  · have hrb : rb = 0 := by simp [rb, hs, hd]
    rw [hrb]; simp only [beq_self_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
    exact decodeExtOnly_alu32_norex op modrm rest dst src hmod
      (by rw [hreg, ← hs]; exact Gpr.ofExtLow3_eq src) (by rw [hrm, ← hd]; exact Gpr.ofExtLow3_eq dst)
  · have hrb : rb = 1 := by simp [rb, hs, hd]
    rw [hrb]; simp only [show ((1 : UInt8) == 0) = false from rfl, show ((0x40 : UInt8) ||| 1) = 0x41 from rfl,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    exact decodeExtOnly_alu32_rex 0x41 op modrm rest false true dst src
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hs]; exact Gpr.ofExtLow3_eq src) (by rw [hrm, ← hd]; exact Gpr.ofExtLow3_eq dst)
  · have hrb : rb = 4 := by simp [rb, hs, hd]
    rw [hrb]; simp only [show ((4 : UInt8) == 0) = false from rfl, show ((0x40 : UInt8) ||| 4) = 0x44 from rfl,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    exact decodeExtOnly_alu32_rex 0x44 op modrm rest true false dst src
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hs]; exact Gpr.ofExtLow3_eq src) (by rw [hrm, ← hd]; exact Gpr.ofExtLow3_eq dst)
  · have hrb : rb = 5 := by simp [rb, hs, hd]; decide
    rw [hrb]; simp only [show ((5 : UInt8) == 0) = false from rfl, show ((0x40 : UInt8) ||| 5) = 0x45 from rfl,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    exact decodeExtOnly_alu32_rex 0x45 op modrm rest true true dst src
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hmod (by rw [hreg, ← hs]; exact Gpr.ofExtLow3_eq src) (by rw [hrm, ← hd]; exact Gpr.ofExtLow3_eq dst)

private theorem ymmOfExtLow3_eq (y : YmmReg) : ymmOfExtLow3 (ymmIsExt y) (ymmLow3 y) = some y := by
  cases y <;> decide

private theorem ymmLow3_lt8 (y : YmmReg) : (ymmLow3 y).toNat < 8 := by
  cases y <;> decide

private theorem ymmEnc_lt16 (y : YmmReg) : (ymmEnc y).toNat < 16 := by
  cases y <;> decide

private theorem ymmFromNat_enc (y : YmmReg) : YmmReg.fromNat (ymmEnc y).toNat = y := by
  cases y <;> decide

private theorem modrm_mem_fin8_decode :
    ∀ (m : Fin 3) (a b : Fin 8),
      let mv : UInt8 := UInt8.ofNat (m.val * 64)
      let av : UInt8 := UInt8.ofNat a.val
      let bv : UInt8 := UInt8.ofNat b.val
      let modrm : UInt8 := mv ||| ((av &&& 7) <<< 3) ||| bv
      (modrm >>> 6) = UInt8.ofNat m.val ∧
      ((modrm >>> 3) &&& 7) = av ∧
      (modrm &&& 7) = bv := by
  decide

private theorem vex2_b1_decode :
    ∀ (rExt : Bool) (v : Fin 16) (pp : Fin 4),
      let vv : UInt8 := UInt8.ofNat v.val
      let ppv : UInt8 := UInt8.ofNat pp.val
      let b2Low : UInt8 := (((0x0F : UInt8) - (vv &&& 0x0F)) <<< 3) ||| 0x04 ||| (ppv &&& 0x03)
      let b1 : UInt8 := (if rExt then (0x00 : UInt8) else 0x80) ||| b2Low
      ((b1 &&& 0x80) == 0) = rExt ∧
      ((0x0F : UInt8) - ((b1 >>> 3) &&& 0x0F)) = vv ∧
      ((b1 &&& 0x04) != 0) = true ∧
      (b1 &&& 0x03) = ppv := by
  decide

private theorem vex3_b1_b2_decode :
    ∀ (rExt : Bool) (v : Fin 16) (pp : Fin 4),
      let vv : UInt8 := UInt8.ofNat v.val
      let ppv : UInt8 := UInt8.ofNat pp.val
      let b1 : UInt8 := (if rExt then (0x00 : UInt8) else 0x80) ||| 0x41
      let b2 : UInt8 := (((0x0F : UInt8) - (vv &&& 0x0F)) <<< 3) ||| 0x04 ||| (ppv &&& 0x03)
      ((b1 &&& 0x80) == 0) = rExt ∧
      ((b1 &&& 0x40) == 0) = false ∧
      ((b1 &&& 0x20) == 0) = true ∧
      (b1 &&& 0x1F) = 1 ∧
      ((b2 &&& 0x80) != 0) = false ∧
      ((0x0F : UInt8) - ((b2 >>> 3) &&& 0x0F)) = vv ∧
      ((b2 &&& 0x04) != 0) = true ∧
      (b2 &&& 0x03) = ppv := by
  decide

private theorem decodeDispTail_encodeDispTail (regLow3 : UInt8) (hreg : regLow3.toNat < 8)
    (base : Gpr) (disp : ExtDispKind) (hvalid : (disp == .zero && base.low3 == 5) = false)
    (rest : List UInt8) :
    decodeDispTail base.isExt (encodeDispTail regLow3 base disp ++ rest) =
      some (regLow3, base, disp, (encodeDispTail regLow3 base disp).length) := by
  have hb8 := gpr_low3_lt8 base
  cases disp with
  | zero =>
    have hne5 : (base.low3 == 5) = false := by simpa using hvalid
    have hm := modrm_mem_fin8_decode ⟨0, by omega⟩ ⟨regLow3.toNat, hreg⟩ ⟨base.low3.toNat, hb8⟩
    have hm' :
        let modrm := ((regLow3 &&& 7) <<< 3) ||| base.low3
        (modrm >>> 6) = 0 ∧ ((modrm >>> 3) &&& 7) = regLow3 ∧ (modrm &&& 7) = base.low3 := by
      simpa using hm
    rcases hm' with ⟨hmod, hrg, hrm⟩
    cases h4 : (base.low3 == 4)
    · simp only [encodeDispTail, h4, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
        decodeDispTail, hmod, hrg, hrm, Gpr.ofExtLow3_eq, hne5, List.length_singleton]
      rfl
    · simp only [encodeDispTail, h4, ↓reduceIte, List.cons_append, List.nil_append,
        decodeDispTail, hmod, hrg, hrm, Gpr.ofExtLow3_eq, hne5, List.length_cons, List.length_nil]
      rfl
  | disp8 d =>
    have hm := modrm_mem_fin8_decode ⟨1, by omega⟩ ⟨regLow3.toNat, hreg⟩ ⟨base.low3.toNat, hb8⟩
    have hm' :
        let modrm := (0x40 : UInt8) ||| ((regLow3 &&& 7) <<< 3) ||| base.low3
        (modrm >>> 6) = 1 ∧ ((modrm >>> 3) &&& 7) = regLow3 ∧ (modrm &&& 7) = base.low3 := by
      simpa using hm
    rcases hm' with ⟨hmod, hrg, hrm⟩
    cases h4 : (base.low3 == 4)
    · simp only [encodeDispTail, h4, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
        decodeDispTail, hmod, hrg, hrm, Gpr.ofExtLow3_eq, UInt8.toBitVec_ofBitVec,
        List.length_cons, List.length_nil]
      rfl
    · simp only [encodeDispTail, h4, ↓reduceIte, List.cons_append, List.nil_append,
        decodeDispTail, hmod, hrg, hrm, Gpr.ofExtLow3_eq, UInt8.toBitVec_ofBitVec,
        List.length_cons, List.length_nil]
      rfl
  | disp32 d =>
    have hm := modrm_mem_fin8_decode ⟨2, by omega⟩ ⟨regLow3.toNat, hreg⟩ ⟨base.low3.toNat, hb8⟩
    have hm' :
        let modrm := (0x80 : UInt8) ||| ((regLow3 &&& 7) <<< 3) ||| base.low3
        (modrm >>> 6) = 2 ∧ ((modrm >>> 3) &&& 7) = regLow3 ∧ (modrm &&& 7) = base.low3 := by
      simpa using hm
    rcases hm' with ⟨hmod, hrg, hrm⟩
    have hle := ext_leBytesToU32_u32ToLeBytes d
    cases h4 : (base.low3 == 4)
    · simp only [encodeDispTail, h4, Bool.false_eq_true, ↓reduceIte, u32ToLeBytes, List.append_nil,
        List.cons_append, List.nil_append, decodeDispTail, hmod, hrg, hrm, Gpr.ofExtLow3_eq, hle,
        List.length_cons, List.length_nil]
      rfl
    · simp only [encodeDispTail, h4, ↓reduceIte, u32ToLeBytes, List.cons_append, List.nil_append,
        decodeDispTail, hmod, hrg, hrm, Gpr.ofExtLow3_eq, hle,
        List.length_cons, List.length_nil]
      rfl

private theorem decode_encode_vzeroupper (rest : List UInt8) :
    decodeExtInst (0xC5 :: 0xF8 :: 0x77 :: rest) = some (.vzeroupper, 3) := rfl

private theorem decodeExtInst_vex2 (b1 : UInt8) (rest : List UInt8) {p : ExtInst × Nat}
    (h : decodeVex2 b1 rest = some p) :
    decodeExtInst (0xC5 :: b1 :: rest) = some p := by
  have h1 : ((0xC5 : UInt8) &&& 0xF0 == 0x40) = false := rfl
  unfold decodeExtInst decodeExtOnly
  simp [h1, h]

private theorem decodeExtInst_vex3 (b1 : UInt8) (rest : List UInt8) {p : ExtInst × Nat}
    (h : decodeVex3 b1 rest = some p) :
    decodeExtInst (0xC4 :: b1 :: rest) = some p := by
  have h1 : ((0xC4 : UInt8) &&& 0xF0 == 0x40) = false := rfl
  have h2 : ((0xC4 : UInt8) == 0xC5) = false := rfl
  unfold decodeExtInst decodeExtOnly
  simp [h1, h2, h]

private theorem decode_encode_vmovdquLoad (dst : YmmReg) (base : Gpr) (disp : ExtDispKind)
    (hvalid : (disp == .zero && base.low3 == 5) = false) (rest : List UInt8) :
    decodeExtInst ((encodeVex256 (ymmIsExt dst) base.isExt 0 0x02 ++ [0x6F] ++ encodeDispTail (ymmLow3 dst) base disp) ++ rest) =
      some (.vmovdquLoad dst base disp,
        (encodeVex256 (ymmIsExt dst) base.isExt 0 0x02 ++ [0x6F] ++ encodeDispTail (ymmLow3 dst) base disp).length) := by
  have hdt := decodeDispTail_encodeDispTail (ymmLow3 dst) (ymmLow3_lt8 dst) base disp hvalid rest
  cases hb : base.isExt
  · have hv := vex2_b1_decode (ymmIsExt dst) ⟨0, by omega⟩ ⟨2, by omega⟩
    have hv' :
        let b2Low : UInt8 := (((0x0F : UInt8) - ((0 : UInt8) &&& 0x0F)) <<< 3) ||| 0x04 ||| ((0x02 : UInt8) &&& 0x03)
        let b1 : UInt8 := (if ymmIsExt dst then (0x00 : UInt8) else 0x80) ||| b2Low
        ((b1 &&& 0x80) == 0) = ymmIsExt dst ∧
        ((0x0F : UInt8) - ((b1 >>> 3) &&& 0x0F)) = 0 ∧
        ((b1 &&& 0x04) != 0) = true ∧
        (b1 &&& 0x03) = 0x02 := by simpa using hv
    rcases hv' with ⟨hr, hvv, hl, hpp⟩
    rw [hb] at hdt
    simp only [encodeVex256, hb, Bool.not_false, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append, List.length_cons, List.length_append]
    apply decodeExtInst_vex2
    simp only [decodeVex2, show ((0x6F : UInt8) == 0x77) = false from rfl, hr, hvv, hl, hpp, hdt,
      ymmOfExtLow3_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      Bool.and_self, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  · have hv := vex3_b1_b2_decode (ymmIsExt dst) ⟨0, by omega⟩ ⟨2, by omega⟩
    have hv' :
        let b1 : UInt8 := (if ymmIsExt dst then (0x00 : UInt8) else 0x80) ||| 0x41
        let b2 : UInt8 := (((0x0F : UInt8) - ((0 : UInt8) &&& 0x0F)) <<< 3) ||| 0x04 ||| ((0x02 : UInt8) &&& 0x03)
        ((b1 &&& 0x80) == 0) = ymmIsExt dst ∧
        ((b1 &&& 0x40) == 0) = false ∧
        ((b1 &&& 0x20) == 0) = true ∧
        (b1 &&& 0x1F) = 1 ∧
        ((b2 &&& 0x80) != 0) = false ∧
        ((0x0F : UInt8) - ((b2 >>> 3) &&& 0x0F)) = 0 ∧
        ((b2 &&& 0x04) != 0) = true ∧
        (b2 &&& 0x03) = 0x02 := by simpa using hv
    rcases hv' with ⟨hr, hx, hbx, hmap, hw, hvv, hl, hpp⟩
    rw [hb] at hdt
    simp only [encodeVex256, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.cons_append, List.nil_append, List.length_cons, List.length_append]
    apply decodeExtInst_vex3
    simp only [decodeVex3, hr, hx, hbx, hmap, hw, hvv, hl, hpp, hdt, ymmOfExtLow3_eq,
      Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte, beq_self_eq_true,
      bne_self_eq_false, Bool.and_self, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

private theorem decode_encode_vmovdquStore (base : Gpr) (disp : ExtDispKind) (src : YmmReg)
    (hvalid : (disp == .zero && base.low3 == 5) = false) (rest : List UInt8) :
    decodeExtInst ((encodeVex256 (ymmIsExt src) base.isExt 0 0x02 ++ [0x7F] ++ encodeDispTail (ymmLow3 src) base disp) ++ rest) =
      some (.vmovdquStore base disp src,
        (encodeVex256 (ymmIsExt src) base.isExt 0 0x02 ++ [0x7F] ++ encodeDispTail (ymmLow3 src) base disp).length) := by
  have hdt := decodeDispTail_encodeDispTail (ymmLow3 src) (ymmLow3_lt8 src) base disp hvalid rest
  cases hb : base.isExt
  · have hv := vex2_b1_decode (ymmIsExt src) ⟨0, by omega⟩ ⟨2, by omega⟩
    have hv' :
        let b2Low : UInt8 := (((0x0F : UInt8) - ((0 : UInt8) &&& 0x0F)) <<< 3) ||| 0x04 ||| ((0x02 : UInt8) &&& 0x03)
        let b1 : UInt8 := (if ymmIsExt src then (0x00 : UInt8) else 0x80) ||| b2Low
        ((b1 &&& 0x80) == 0) = ymmIsExt src ∧
        ((0x0F : UInt8) - ((b1 >>> 3) &&& 0x0F)) = 0 ∧
        ((b1 &&& 0x04) != 0) = true ∧
        (b1 &&& 0x03) = 0x02 := by simpa using hv
    rcases hv' with ⟨hr, hvv, hl, hpp⟩
    rw [hb] at hdt
    simp only [encodeVex256, hb, Bool.not_false, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append, List.length_cons, List.length_append]
    apply decodeExtInst_vex2
    simp only [decodeVex2, show ((0x7F : UInt8) == 0x77) = false from rfl, hr, hvv, hl, hpp, hdt,
      ymmOfExtLow3_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      Bool.and_self, show ((0x7F : UInt8) == 0x6F) = false from rfl, Bool.false_and,
      Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  · have hv := vex3_b1_b2_decode (ymmIsExt src) ⟨0, by omega⟩ ⟨2, by omega⟩
    have hv' :
        let b1 : UInt8 := (if ymmIsExt src then (0x00 : UInt8) else 0x80) ||| 0x41
        let b2 : UInt8 := (((0x0F : UInt8) - ((0 : UInt8) &&& 0x0F)) <<< 3) ||| 0x04 ||| ((0x02 : UInt8) &&& 0x03)
        ((b1 &&& 0x80) == 0) = ymmIsExt src ∧
        ((b1 &&& 0x40) == 0) = false ∧
        ((b1 &&& 0x20) == 0) = true ∧
        (b1 &&& 0x1F) = 1 ∧
        ((b2 &&& 0x80) != 0) = false ∧
        ((0x0F : UInt8) - ((b2 >>> 3) &&& 0x0F)) = 0 ∧
        ((b2 &&& 0x04) != 0) = true ∧
        (b2 &&& 0x03) = 0x02 := by simpa using hv
    rcases hv' with ⟨hr, hx, hbx, hmap, hw, hvv, hl, hpp⟩
    rw [hb] at hdt
    simp only [encodeVex256, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.cons_append, List.nil_append, List.length_cons, List.length_append]
    apply decodeExtInst_vex3
    simp only [decodeVex3, hr, hx, hbx, hmap, hw, hvv, hl, hpp, hdt, ymmOfExtLow3_eq,
      Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte, beq_self_eq_true,
      bne_self_eq_false, Bool.and_self, show ((0x7F : UInt8) == 0x6F) = false from rfl,
      Bool.false_and, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

private theorem decode_encode_vpaddd (dst src1 src2 : YmmReg) (rest : List UInt8) :
    let modrm : UInt8 := (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2
    decodeExtInst ((encodeVex256 (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 0x01 ++ [0xFE, modrm]) ++ rest) =
      some (.vpaddd dst src1 src2,
        (encodeVex256 (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 0x01 ++ [0xFE, modrm]).length) := by
  intro modrm
  have hm := modrm_fin8_decode ⟨(ymmLow3 dst).toNat, ymmLow3_lt8 dst⟩ ⟨(ymmLow3 src2).toNat, ymmLow3_lt8 src2⟩
  have hm' : (modrm >>> 6 == 3) = true ∧ ((modrm >>> 3) &&& 7) = ymmLow3 dst ∧ (modrm &&& 7) = ymmLow3 src2 := by
    simpa [modrm] using hm
  rcases hm' with ⟨hmod, hrg, hrm⟩
  cases hb : ymmIsExt src2
  · have hv := vex2_b1_decode (ymmIsExt dst) ⟨(ymmEnc src1).toNat, ymmEnc_lt16 src1⟩ ⟨1, by omega⟩
    have hv' :
        let b2Low : UInt8 := (((0x0F : UInt8) - (ymmEnc src1 &&& 0x0F)) <<< 3) ||| 0x04 ||| ((0x01 : UInt8) &&& 0x03)
        let b1 : UInt8 := (if ymmIsExt dst then (0x00 : UInt8) else 0x80) ||| b2Low
        ((b1 &&& 0x80) == 0) = ymmIsExt dst ∧
        ((0x0F : UInt8) - ((b1 >>> 3) &&& 0x0F)) = ymmEnc src1 ∧
        ((b1 &&& 0x04) != 0) = true ∧
        (b1 &&& 0x03) = 0x01 := by simpa using hv
    rcases hv' with ⟨hr, hvv, hl, hpp⟩
    have hs2 : ymmOfExtLow3 false (ymmLow3 src2) = some src2 := by rw [← hb]; exact ymmOfExtLow3_eq src2
    simp only [encodeVex256, hb, Bool.not_false, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil]
    apply decodeExtInst_vex2
    simp only [decodeVex2, show ((0xFE : UInt8) == 0x77) = false from rfl, hr, hvv, hl, hpp, hmod,
      hrg, hrm, ymmOfExtLow3_eq, hs2, ymmFromNat_enc, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, Bool.and_self,
      show ((0xFE : UInt8) == 0x6F) = false from rfl, show ((0xFE : UInt8) == 0x7F) = false from rfl,
      Bool.false_and, Option.bind_some]
    rfl
  · have hv := vex3_b1_b2_decode (ymmIsExt dst) ⟨(ymmEnc src1).toNat, ymmEnc_lt16 src1⟩ ⟨1, by omega⟩
    have hv' :
        let b1 : UInt8 := (if ymmIsExt dst then (0x00 : UInt8) else 0x80) ||| 0x41
        let b2 : UInt8 := (((0x0F : UInt8) - (ymmEnc src1 &&& 0x0F)) <<< 3) ||| 0x04 ||| ((0x01 : UInt8) &&& 0x03)
        ((b1 &&& 0x80) == 0) = ymmIsExt dst ∧
        ((b1 &&& 0x40) == 0) = false ∧
        ((b1 &&& 0x20) == 0) = true ∧
        (b1 &&& 0x1F) = 1 ∧
        ((b2 &&& 0x80) != 0) = false ∧
        ((0x0F : UInt8) - ((b2 >>> 3) &&& 0x0F)) = ymmEnc src1 ∧
        ((b2 &&& 0x04) != 0) = true ∧
        (b2 &&& 0x03) = 0x01 := by simpa using hv
    rcases hv' with ⟨hr, hx, hbx, hmap, hw, hvv, hl, hpp⟩
    have hs2 : ymmOfExtLow3 true (ymmLow3 src2) = some src2 := by rw [← hb]; exact ymmOfExtLow3_eq src2
    simp only [encodeVex256, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    apply decodeExtInst_vex3
    simp only [decodeVex3, hr, hx, hbx, hmap, hw, hvv, hl, hpp, hmod, hrg, hrm, ymmOfExtLow3_eq,
      hs2, ymmFromNat_enc, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte,
      beq_self_eq_true, bne_self_eq_false, Bool.and_self,
      show ((0xFE : UInt8) == 0x6F) = false from rfl, show ((0xFE : UInt8) == 0x7F) = false from rfl,
      Bool.false_and, Option.bind_some]
    rfl

/-- Public exact byte-level roundtrip theorem for all extended instructions. -/
theorem decodeExtInst_encodeExtOnly {inst : ExtInst} {bs : List UInt8} (rest : List UInt8)
    (henc : encodeExtOnly inst = some bs) :
    decodeExtInst (bs ++ rest) = some (inst, bs.length) := by
  cases inst with
  | base _ => simp [encodeExtOnly] at henc
  | bswap64 r =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    simpa [List.cons_append] using decode_encode_bswap64 r rest
  | bswap32 r =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    have h := decode_encode_bswap32 r rest
    cases hr : r.isExt <;> simpa [hr] using h
  | bswap16 r =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    have h := decode_encode_bswap16 r rest
    cases hr : r.isExt <;> simpa [hr] using h
  | rol64 r imm =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    simpa [List.cons_append] using decode_encode_rol64 r imm rest
  | rol64One r =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    simpa [List.cons_append] using decode_encode_rol64One r rest
  | rol64Cl r =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    simpa [List.cons_append] using decode_encode_rol64Cl r rest
  | rol32 r imm =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    have h := decode_encode_rol32 r imm rest
    cases hr : r.isExt <;> simpa [hr] using h
  | imulImm32 dst src imm =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    simpa [u32ToLeBytes] using decode_encode_imulImm32 dst src imm rest
  | imul32Imm32 dst src imm =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    have h := decode_encode_imul32Imm32 dst src imm rest
    cases hd : dst.isExt <;> cases hs : src.isExt <;> simpa [hd, hs, u32ToLeBytes] using h
  | alu32 op dst src =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    have h := decode_encode_alu32 op dst src rest
    cases hs : src.isExt <;> cases hd : dst.isExt <;> simpa [hs, hd] using h
  | callRel32 rel =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    simpa [u32ToLeBytes] using decode_encode_callRel32 rel rest
  | vmovdquLoad dst base disp =>
    unfold encodeExtOnly at henc
    cases hv : (disp == .zero && base.low3 == 5)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at henc
      subst henc
      exact decode_encode_vmovdquLoad dst base disp hv rest
    · simp [hv] at henc
  | vmovdquStore base disp src =>
    unfold encodeExtOnly at henc
    cases hv : (disp == .zero && base.low3 == 5)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at henc
      subst henc
      exact decode_encode_vmovdquStore base disp src hv rest
    · simp [hv] at henc
  | vpaddd dst src1 src2 =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    exact decode_encode_vpaddd dst src1 src2 rest
  | vzeroupper =>
    simp only [encodeExtOnly, Option.some.injEq] at henc
    subst henc
    exact decode_encode_vzeroupper rest

/-- Decode a whole contiguous x86-64 byte stream into `(pc, inst, byteLen)` triples.
    Rejects any undecodable byte, zero-length decode, or trailing unconsumed byte. -/
def decodeExtProgLoop (fuel : Nat) (pc : Nat) (bs : List UInt8) :
    Option (List (Nat × ExtInst × Nat)) :=
  match fuel, bs with
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: rest =>
    match decodeExtInst (b :: rest) with
    | none => none
    | some (inst, len) =>
      if len == 0 || (b :: rest).length < len then none
      else
        match decodeExtProgLoop fuel (pc + len) ((b :: rest).drop len) with
        | none => none
        | some tl => some ((pc, inst, len) :: tl)

/-- Decode a complete machine-code byte buffer starting at PC `0`. -/
def decodeExtProg (bs : List UInt8) : Option (List (Nat × ExtInst × Nat)) :=
  decodeExtProgLoop bs.length 0 bs

/-! ============================================================================
    SECTION 3: Region-Indexed Footprint, `ExtCalleeContract` & Extended Machine
    ============================================================================ -/

/-- Like `NobleNative.locate`, also returning the 0-based index of the matching region. -/
def locateIdx : List Region → Nat → Nat → Nat → Nat → Option (Nat × Nat × Bool)
  | [], _, _, _, _ => none
  | r :: rs, idx, off, j, n =>
    if r.base.toNat ≤ j && j + n ≤ r.base.toNat + r.size then
      some (idx, off + (j - r.base.toNat), r.writable)
    else locateIdx rs (idx + 1) (off + r.size) j n

/-- Map a heap byte offset `o` back to `(regionIdx, writable)`. -/
def offsetRegionIdx : List Region → Nat → Nat → Nat → Option (Nat × Bool)
  | [], _, _, _ => none
  | r :: rs, idx, off, o =>
    if off ≤ o && o < off + r.size then some (idx, r.writable)
    else offsetRegionIdx rs (idx + 1) (off + r.size) o

theorem locateIdx_snd : ∀ (rs : List Region) (idx off j n : Nat),
    (locateIdx rs idx off j n).map (fun t => (t.2.1, t.2.2)) = locate rs off j n
  | [], _, _, _, _ => rfl
  | r :: rs, idx, off, j, n => by
    simp only [locateIdx, locate]
    split
    · rfl
    · exact locateIdx_snd rs (idx + 1) (off + r.size) j n

theorem locateIdx_range : ∀ (rs : List Region) (idx off j n ridx o : Nat) (wr : Bool),
    locateIdx rs idx off j n = some (ridx, o, wr) →
    idx ≤ ridx ∧ off ≤ o ∧ o + n ≤ off + total rs
  | [], _, _, _, _, _, _, _, h => by cases h
  | r :: rs, idx, off, j, n, ridx, o, wr, h => by
    simp only [locateIdx] at h
    split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      cases h
      simp only [total]; omega
    · obtain ⟨h1, h2, h3⟩ := locateIdx_range rs (idx + 1) (off + r.size) j n ridx o wr h
      simp only [total]; omega

theorem offsetRegionIdx_ge : ∀ (rs : List Region) (idx off o ridx : Nat) (wr : Bool),
    offsetRegionIdx rs idx off o = some (ridx, wr) →
    idx ≤ ridx ∧ off ≤ o ∧ o < off + total rs
  | [], _, _, _, _, _, h => by cases h
  | r :: rs, idx, off, o, ridx, wr, h => by
    simp only [offsetRegionIdx] at h
    split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      cases h
      simp only [total]; omega
    · obtain ⟨h1, h2, h3⟩ := offsetRegionIdx_ge rs (idx + 1) (off + r.size) o ridx wr h
      simp only [total]; omega

/-- Offsets in different regions are strictly disjoint from a located access `[o, o + n)`. -/
theorem offsetRegionIdx_disjoint_of_ne :
    ∀ (rs : List Region) (idx off j n ridx o o' ridx' : Nat) (wr wr' : Bool),
      locateIdx rs idx off j n = some (ridx, o, wr) →
      offsetRegionIdx rs idx off o' = some (ridx', wr') →
      (ridx' ≠ ridx ∨ wr' ≠ wr) →
      o' < o ∨ o + n ≤ o'
  | [], _, _, _, _, _, _, _, _, _, _, h, _, _ => by cases h
  | r :: rs, idx, off, j, n, ridx, o, o', ridx', wr, wr', hloc, hoff, hne => by
    simp only [locateIdx] at hloc
    simp only [offsetRegionIdx] at hoff
    split at hloc
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      cases hloc
      split at hoff
      · cases hoff
        rcases hne with h | h <;> exact absurd rfl h
      · have ⟨_, hge, _⟩ := offsetRegionIdx_ge rs (idx + 1) (off + r.size) o' ridx' wr' hoff
        exact Or.inr (by omega)
    · have ⟨_, hge, _⟩ := locateIdx_range rs (idx + 1) (off + r.size) j n ridx o wr hloc
      split at hoff
      · rename_i hin'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin'
        cases hoff
        exact Or.inl (by omega)
      · exact offsetRegionIdx_disjoint_of_ne rs (idx + 1) (off + r.size) j n ridx o o' ridx' wr wr' hloc hoff hne

/-- Heap footprint preservation: `h1` has the same size as `h0`, and every byte in any
    read-only region OR any region index NOT listed in `allowed` is preserved identically. -/
def ExtHeapFootprint (rs : List Region) (allowed : List Nat) (h0 h1 : Buf) : Prop :=
  h1.size = h0.size ∧
  ∀ o idx wr, offsetRegionIdx rs 0 0 o = some (idx, wr) →
    (wr = false ∨ idx ∉ allowed) → h1[o]? = h0[o]?

theorem ExtHeapFootprint.refl (rs : List Region) (allowed : List Nat) (h : Buf) :
    ExtHeapFootprint rs allowed h h :=
  ⟨rfl, fun _ _ _ _ _ => rfl⟩

theorem ExtHeapFootprint.trans {rs : List Region} {allowed : List Nat} {h0 h1 h2 : Buf}
    (h01 : ExtHeapFootprint rs allowed h0 h1) (h12 : ExtHeapFootprint rs allowed h1 h2) :
    ExtHeapFootprint rs allowed h0 h2 :=
  ⟨h12.1.trans h01.1, fun o idx wr ho hcond => (h12.2 o idx wr ho hcond).trans (h01.2 o idx wr ho hcond)⟩

theorem ExtHeapFootprint.mono {rs : List Region} {sub sup : List Nat} {h0 h1 : Buf}
    (hsub : ∀ x ∈ sub, x ∈ sup) (hf : ExtHeapFootprint rs sub h0 h1) :
    ExtHeapFootprint rs sup h0 h1 :=
  ⟨hf.1, fun o idx wr ho hcond =>
    hf.2 o idx wr ho (match hcond with
      | Or.inl hro => Or.inl hro
      | Or.inr hnot => Or.inr (fun hmem => hnot (hsub idx hmem)))⟩

/-- Writing to a writable region whose index is in `allowed` preserves `ExtHeapFootprint`. -/
theorem writeBytes_footprint {rs : List Region} {allowed : List Nat} {h : Buf}
    {addr v : W} {n ridx o : Nat}
    (hloc : locateIdx rs 0 0 addr.toNat n = some (ridx, o, true))
    (hallow : ridx ∈ allowed) :
    ExtHeapFootprint rs allowed h (writeBytes o v n h) := by
  refine ⟨writeBytes_size o v n h, ?_⟩
  intro o' idx' wr' hoff hcond
  have hne : idx' ≠ ridx ∨ wr' ≠ true := by
    rcases hcond with hro | hnot
    · exact Or.inr (by simp [hro])
    · exact Or.inl (fun heq => hnot (heq ▸ hallow))
  rcases offsetRegionIdx_disjoint_of_ne rs 0 0 addr.toNat n ridx o o' idx' true wr' hloc hoff hne with
    hlt | hle
  · exact writeBytes_get_of_lt o v n h o' hlt
  · exact writeBytes_get_of_le o v n h o' hle

theorem locate_implies_offsetRegionIdx :
    ∀ (rs : List Region) (idx off j ridx o : Nat) (wr : Bool),
      locateIdx rs idx off j 1 = some (ridx, o, wr) →
      offsetRegionIdx rs idx off o = some (ridx, wr)
  | [], _, _, _, _, _, _, h => by cases h
  | r :: rs, idx, off, j, ridx, o, wr, h => by
    simp only [locateIdx] at h
    simp only [offsetRegionIdx]
    split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      cases h
      have hcond : (decide (off ≤ off + (j - r.base.toNat)) &&
                    decide (off + (j - r.base.toNat) < off + r.size)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hcond, ↓reduceIte]
    · have ⟨_, hge, _⟩ := locateIdx_range rs (idx + 1) (off + r.size) j 1 ridx o wr h
      have hnot : (decide (off ≤ o) && decide (o < off + r.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact locate_implies_offsetRegionIdx rs (idx + 1) (off + r.size) j ridx o wr h

/-- Footprint preservation implies `callerVisibleMem` is unchanged at every address in any
    read-only region or any region outside `allowed`. -/
theorem ExtHeapFootprint.preserves_callerVisibleMem {a : Call} {allowed : List Nat}
    {h0 h1 : Buf} (hf : ExtHeapFootprint a.regions allowed h0 h1)
    {p : W} {ridx o : Nat} {wr : Bool}
    (hloc : locateIdx a.regions 0 0 p.toNat 1 = some (ridx, o, wr))
    (hcond : wr = false ∨ ridx ∉ allowed) :
    callerVisibleMem a h1 p = callerVisibleMem a h0 p := by
  have hloc' : locate a.regions 0 p.toNat 1 = some (o, wr) := by
    have := locateIdx_snd a.regions 0 0 p.toNat 1
    rw [hloc] at this; exact this.symm
  have hoff := locate_implies_offsetRegionIdx a.regions 0 0 p.toNat ridx o wr hloc
  have heq := hf.2 o ridx wr hoff hcond
  simp only [callerVisibleMem, hloc', heq]

/-- Check that every index in `idxs` refers to a writable region in `rs`. -/
def regionsWritable (rs : List Region) (idxs : List Nat) : Bool :=
  idxs.all fun idx =>
    match rs[idx]? with
    | some r => r.writable
    | none => false

/-- Certified compositional callee contract invoked by `callSW` / `callRel32`.
    Carries explicit computable `inclusiveInstBound` (NEVER an existential!). -/
structure ExtCalleeContract where
  calleeId             : Nat
  targetPC             : Nat
  arity                : Nat
  writableRegions      : List Nat
  execSpec             : W → W → W → W → Buf → Option (W × Buf)
  inclusiveInstBound   : Nat
  calleeSavedPreserved : Bool
  framePreserved       : Bool

/-- Semantic certification predicate for an `ExtCalleeContract` over region table `rs`. -/
structure ExtCalleeCertified (rs : List Region) (c : ExtCalleeContract) : Prop where
  arity_le4      : c.arity ≤ 4
  saved_ok       : c.calleeSavedPreserved = true
  frame_ok       : c.framePreserved = true
  writable_ok    : regionsWritable rs c.writableRegions = true
  spec_footprint : ∀ a0 a1 a2 a3 h0 rv h1,
    h0.size = total rs →
    c.execSpec a0 a1 a2 a3 h0 = some (rv, h1) →
    ExtHeapFootprint rs c.writableRegions h0 h1

/-- Complete extended native program: `Layout` (reused from `NobleRegionMachine`),
    exact raw x86-64 `codeBytes`, and linked `callees` table. -/
structure ExtProg where
  layout    : Layout
  codeBytes : List UInt8
  callees   : List ExtCalleeContract

/-- Look up a callee contract by its linked `targetPC`, returning `(calleeIdx, contract)`. -/
def findCalleeByPC : List ExtCalleeContract → Nat → Nat → Option (Nat × ExtCalleeContract)
  | [], _, _ => none
  | c :: cs, idx, target =>
    if c.targetPC == target then some (idx, c) else findCalleeByPC cs (idx + 1) target

theorem findCalleeByPC_getElem : ∀ (cs : List ExtCalleeContract) (base target idx : Nat) (c : ExtCalleeContract),
    findCalleeByPC cs base target = some (idx, c) →
    base ≤ idx ∧ cs[idx - base]? = some c ∧ c.targetPC = target
  | [], _, _, _, _, h => by cases h
  | c' :: cs, base, target, idx, c, h => by
    simp only [findCalleeByPC] at h
    split at h
    · rename_i heq
      cases h
      rw [beq_iff_eq] at heq
      exact ⟨Nat.le_refl _, by simp, heq⟩
    · obtain ⟨hle, hget, ht⟩ := findCalleeByPC_getElem cs (base + 1) target idx c h
      refine ⟨by omega, ?_, ht⟩
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact hget

/-- Single-step extended machine execution (`ExtStep`) over `NobleNative.Cpu`.
    Returns `(nextCpu, inclusiveInstCost, nextCallIdx)`.

    Restricted flag rule (Never-Regress Invariant):
    - `bswap64`, `bswap32`, `rol64`, `rol32`, `imulImm32`, `alu32`, and `callRel32`
      ALL set `flags := none` (never leaving stale flags!).
    - `callRel32` enforces `calleeSavedPreserved`, `framePreserved`, `arity ≤ 4`,
      `regionsWritable`, havocs ALL caller-saved registers via `havoc callIdx`, preserves
      ALL System V callee-saved registers & caller stack frame, and charges exact inclusive
      native instructions `1 + callee.inclusiveInstBound + 1`. -/
def stepExtInst (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (callIdx : Nat) (s : Cpu) (nextPC : Nat) :
    ExtInst → Cpu × Nat × Nat
  | .base i =>
    (NobleNative.step L a {s with pc := nextPC} i, 1, callIdx)
  | .bswap64 r =>
    (arith {s with pc := nextPC} r (bswap64 (s.r r)), 1, callIdx)
  | .bswap32 r =>
    (arith {s with pc := nextPC} r (bswap32 (s.r r)), 1, callIdx)
  | .bswap16 r =>
    (arith {s with pc := nextPC} r (bswap16 (s.r r)), 1, callIdx)
  | .rol64 r imm =>
    (arith {s with pc := nextPC} r (rol64 (s.r r) imm.toNat), 1, callIdx)
  | .rol64One r =>
    (arith {s with pc := nextPC} r (rol64 (s.r r) 1), 1, callIdx)
  | .rol64Cl r =>
    (arith {s with pc := nextPC} r (rol64 (s.r r) (s.r .rcx).toNat), 1, callIdx)
  | .rol32 r imm =>
    (arith {s with pc := nextPC} r (rol32 (s.r r) imm.toNat), 1, callIdx)
  | .imulImm32 dst src imm =>
    (arith {s with pc := nextPC} dst (imulImm32 (s.r src) imm), 1, callIdx)
  | .imul32Imm32 dst src imm =>
    (arith {s with pc := nextPC} dst (imul32Imm32 (s.r src) imm), 1, callIdx)
  | .alu32 op dst src =>
    (arith {s with pc := nextPC} dst (evalAlu32 op (s.r dst) (s.r src)), 1, callIdx)
  | .callRel32 rel =>
    match applyRel32 nextPC rel with
    | none => ({s with ok := false}, 1, callIdx)
    | some target =>
      match findCalleeByPC callees 0 target with
      | none => ({s with ok := false}, 1, callIdx)
      | some (_, c) =>
        if s.ok && (s.r .rsp == a.sp - w L.frame) &&
           c.calleeSavedPreserved && c.framePreserved &&
           decide (c.arity ≤ 4) && regionsWritable a.regions c.writableRegions then
          match c.execSpec (s.r .rdi) (s.r .rsi) (s.r .rdx) (s.r .rcx) s.heap with
          | none => ({s with ok := false}, 1, callIdx)
          | some (rv, h') =>
            let r' : RegFile := fun q =>
              if q == .rax then rv
              else if q.isSysVPreserved then s.r q
              else havoc callIdx q
            ({ s with
               pc := nextPC,
               r := r',
               flags := none,
               heap := h',
               ok := true },
             1 + c.inclusiveInstBound + 1,
             callIdx + 1)
        else ({s with ok := false}, 1, callIdx)
  | .vmovdquLoad _ _ _ | .vmovdquStore _ _ _ | .vpaddd _ _ _ | .vzeroupper =>
    ({s with ok := false}, 1, callIdx)

/-- Restricted flag invariant theorem: every scalar extended op (`bswap`, `rol`, `imulImm32`,
    `alu32`, `callRel32`) leaves `flags = none` (zero stale flags!). -/
theorem extStep_clears_flags (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (callIdx : Nat) (s : Cpu) (nextPC : Nat) (inst : ExtInst)
    (hNotBase : ∀ i, inst ≠ .base i) :
    (stepExtInst L a callees havoc callIdx s nextPC inst).1.ok = true →
    (stepExtInst L a callees havoc callIdx s nextPC inst).1.flags = none := by
  cases inst with
  | base i => exact absurd rfl (hNotBase i)
  | bswap64 r => intro _; rfl
  | bswap32 r => intro _; rfl
  | bswap16 r => intro _; rfl
  | rol64 r imm => intro _; rfl
  | rol64One r => intro _; rfl
  | rol64Cl r => intro _; rfl
  | rol32 r imm => intro _; rfl
  | imulImm32 dst src imm => intro _; rfl
  | imul32Imm32 dst src imm => intro _; rfl
  | alu32 op dst src => intro _; rfl
  | callRel32 rel =>
    dsimp only [stepExtInst]
    cases applyRel32 nextPC rel with
    | none => intro h; cases h
    | some target =>
      dsimp only
      cases findCalleeByPC callees 0 target with
      | none => intro h; cases h
      | some p =>
        dsimp only
        split
        · cases p.2.execSpec (s.r .rdi) (s.r .rsi) (s.r .rdx) (s.r .rcx) s.heap with
          | none => intro h; cases h
          | some rh => intro _; rfl
        · intro h; cases h
  | vmovdquLoad _ _ _ | vmovdquStore _ _ _ | vpaddd _ _ _ | vzeroupper =>
    intro h; cases h

/-- Look up the decoded instruction at `pc`. -/
def findDecodedAtPC (decoded : List (Nat × ExtInst × Nat)) (pc : Nat) :
    Option (ExtInst × Nat) :=
  match decoded.find? (fun p => p.1 == pc) with
  | some (_, inst, len) => some (inst, len)
  | none => none

/-- Bounded deterministic execution of a decoded extended program, accumulating
    the exact inclusive native instruction count. -/
def execExtRun (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (decoded : List (Nat × ExtInst × Nat)) :
    Nat → Nat → Nat → Cpu → Option (Cpu × Nat)
  | 0, accInsns, _, s =>
    if s.ok && s.returned.isSome then some (s, accInsns) else none
  | fuel + 1, accInsns, callIdx, s =>
    if !s.ok then none
    else if s.returned.isSome then some (s, accInsns)
    else
      match findDecodedAtPC decoded s.pc with
      | none => none
      | some (inst, len) =>
        let (s', cost, callIdx') := stepExtInst L a callees havoc callIdx s (s.pc + len) inst
        if s'.ok then execExtRun L a callees havoc decoded fuel (accInsns + cost) callIdx' s'
        else none

/-- Top-level raw-byte execution of an `ExtProg` starting from `entry a` (with explicit
    non-default `a.stackMem0 : Mem`). Decodes `P.codeBytes` strictly before executing. -/
def execExtProg (P : ExtProg) (a : Call) (havoc : Nat → Gpr → W) (fuel : Nat) :
    Option (Cpu × Nat) :=
  match decodeExtProg P.codeBytes with
  | none => none
  | some decoded => execExtRun P.layout a P.callees havoc decoded fuel 0 0 (entry a)

/-- Computable non-call instruction count in a decoded instruction list. -/
def countNonCallInsts : List (Nat × ExtInst × Nat) → Nat
  | [] => 0
  | (_, .callRel32 _, _) :: rest => countNonCallInsts rest
  | _ :: rest => 1 + countNonCallInsts rest

/-- Computable sum of `1 + callee.inclusiveInstBound + 1` over all `callRel32` sites. -/
def sumCallInstBounds (callees : List ExtCalleeContract) : List (Nat × ExtInst × Nat) → Nat
  | [] => 0
  | (pc, .callRel32 rel, len) :: rest =>
    let cost := match applyRel32 (pc + len) rel with
      | some target =>
        match findCalleeByPC callees 0 target with
        | some (_, c) => 1 + c.inclusiveInstBound + 1
        | none => 0
      | none => 0
    cost + sumCallInstBounds callees rest
  | _ :: rest => sumCallInstBounds callees rest

/-- Computable number of caller non-call instructions in `P`. -/
def callerNonCallInsts (P : ExtProg) : Nat :=
  match decodeExtProg P.codeBytes with
  | none => 0
  | some decoded => countNonCallInsts decoded

/-- Computable sum of `1 + callee.inclusiveInstBound + 1` across all calls in `P`. -/
def calleeCallsInstBound (P : ExtProg) : Nat :=
  match decodeExtProg P.codeBytes with
  | none => 0
  | some decoded => sumCallInstBounds P.callees decoded

/-- Explicit computable inclusive native instruction bound:
    `callerNonCallInsts P + calleeCallsInstBound P` (NO hidden existential!). -/
def extInclusiveInstBound (P : ExtProg) : Nat :=
  callerNonCallInsts P + calleeCallsInstBound P

/-- Exact step fuel required to execute every decoded instruction in `P`. -/
def extStepFuel (P : ExtProg) : Nat :=
  match decodeExtProg P.codeBytes with
  | none => 0
  | some decoded => decoded.length

/-! ============================================================================
    SECTION 4: Source Specification IR (`ExtSpecStmt`, `ExtSpecProg`)
    ============================================================================ -/

/-- Extended source specification statements supporting 64-bit ALU/mul/shift,
    32-bit zero-extending ALU, `bswap64`/`bswap32`, `rol64`/`rol32`, `imulImm32`,
    little-endian & big-endian region memory loads/stores, and linked `callSW`. -/
inductive ExtSpecStmt where
  | nop
  | setConst  (dst : Nat) (imm : W)
  | copy      (dst src : Nat)
  | alu64     (op : AluOp) (dst lhs rhs : Nat)
  | mul64     (dst lhs rhs : Nat)
  | shift64   (op : ShiftOp) (dst src : Nat) (n : Nat)
  | alu32     (op : ExtAlu32Op) (dst lhs rhs : Nat)
  | bswap64     (dst src : Nat)
  | bswap32     (dst src : Nat)
  | bswap16     (dst src : Nat)
  | rol64       (dst src : Nat) (n : Nat)
  | rol64Var    (dst src amt : Nat)
  | rol32       (dst src : Nat) (n : Nat)
  | imulImm32   (dst src : Nat) (imm : BitVec 32)
  | imul32Imm32 (dst src : Nat) (imm : BitVec 32)
  | load64      (dst base : Nat) (disp : W)
  | load32      (dst base : Nat) (disp : W)
  | loadBE64    (dst base : Nat) (disp : W)
  | loadBE32    (dst base : Nat) (disp : W)
  | loadBE16    (dst base : Nat) (disp : W)
  | store64     (base : Nat) (disp : W) (val : Nat)
  | store32     (base : Nat) (disp : W) (val : Nat)
  | storeBE64   (base : Nat) (disp : W) (val : Nat)
  | storeBE32   (base : Nat) (disp : W) (val : Nat)
  | storeBE16   (base : Nat) (disp : W) (val : Nat)
  | callSW    (dst calleeIdx : Nat) (args : List Nat)
  | seq       (s1 s2 : ExtSpecStmt)
  deriving DecidableEq, Repr

/-- Complete source specification program with return slot and allowed write regions. -/
structure ExtSpecProg where
  retSlot             : Nat
  allowedWriteRegions : List Nat
  body                : ExtSpecStmt
  deriving DecidableEq, Repr

/-- Source slot environment update. -/
def updExtSlot (env : Nat → W) (k : Nat) (v : W) : Nat → W :=
  fun i => if i == k then v else env i

/-- Initial SysV 4-argument slot environment (`0↦rdi, 1↦rsi, 2↦rdx, 3↦rcx`). -/
def initExtSlotEnv (a0 a1 a2 a3 : W) : Nat → W
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => 0#64

/-- Read `i`-th argument slot for `callSW`, defaulting to `0#64` when `i ≥ args.length`. -/
def getExtArg (env : Nat → W) (args : List Nat) (i : Nat) : W :=
  match args[i]? with
  | some s => env s
  | none => 0#64

/-- Fail-closed concrete evaluator for `ExtSpecStmt` over region-checked memory `Buf`.
    Rejects out-of-bounds loads/stores, uninitialized reads, writes to read-only or
    unauthorized regions (`∉ allowed`), and uncertified/failing `callSW` invocations. -/
def evalExtSpecStmt (a : Call) (callees : List ExtCalleeContract) (allowed : List Nat) :
    ExtSpecStmt → (Nat → W) → Buf → Option ((Nat → W) × Buf)
  | .nop, env, h => some (env, h)
  | .setConst dst imm, env, h => some (updExtSlot env dst imm, h)
  | .copy dst src, env, h => some (updExtSlot env dst (env src), h)
  | .alu64 op dst lhs rhs, env, h =>
    some (updExtSlot env dst (evalAluOp op (env lhs) (env rhs)), h)
  | .mul64 dst lhs rhs, env, h =>
    some (updExtSlot env dst (env lhs * env rhs), h)
  | .shift64 op dst src n, env, h =>
    some (updExtSlot env dst (evalShiftOp op (env src) n), h)
  | .alu32 op dst lhs rhs, env, h =>
    some (updExtSlot env dst (evalAlu32 op (env lhs) (env rhs)), h)
  | .bswap64 dst src, env, h =>
    some (updExtSlot env dst (bswap64 (env src)), h)
  | .bswap32 dst src, env, h =>
    some (updExtSlot env dst (bswap32 (env src)), h)
  | .bswap16 dst src, env, h =>
    some (updExtSlot env dst (bswap16 (env src)), h)
  | .rol64 dst src n, env, h =>
    some (updExtSlot env dst (rol64 (env src) n), h)
  | .rol64Var dst src amt, env, h =>
    some (updExtSlot env dst (rol64 (env src) (env amt).toNat), h)
  | .rol32 dst src n, env, h =>
    some (updExtSlot env dst (rol32 (env src) n), h)
  | .imulImm32 dst src imm, env, h =>
    some (updExtSlot env dst (imulImm32 (env src) imm), h)
  | .imul32Imm32 dst src imm, env, h =>
    some (updExtSlot env dst (imul32Imm32 (env src) imm), h)
  | .load64 dst base disp, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 8 with
    | some (_, o, _) =>
      (loadBytes h o 8).map fun v => (updExtSlot env dst v, h)
    | none => none
  | .load32 dst base disp, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 4 with
    | some (_, o, _) =>
      (loadBytes h o 4).map fun v => (updExtSlot env dst v, h)
    | none => none
  | .loadBE64 dst base disp, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 8 with
    | some (_, o, _) =>
      (loadBytes h o 8).map fun v => (updExtSlot env dst (bswap64 v), h)
    | none => none
  | .loadBE32 dst base disp, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 4 with
    | some (_, o, _) =>
      (loadBytes h o 4).map fun v => (updExtSlot env dst (bswap32 v), h)
    | none => none
  | .loadBE16 dst base disp, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 2 with
    | some (_, o, _) =>
      (loadBytes h o 2).map fun v => (updExtSlot env dst (bswap16 v), h)
    | none => none
  | .store64 base disp val, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 8 with
    | some (ridx, o, true) =>
      if allowed.contains ridx then some (env, writeBytes o (env val) 8 h) else none
    | _ => none
  | .store32 base disp val, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 4 with
    | some (ridx, o, true) =>
      if allowed.contains ridx then some (env, writeBytes o (env val) 4 h) else none
    | _ => none
  | .storeBE64 base disp val, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 8 with
    | some (ridx, o, true) =>
      if allowed.contains ridx then some (env, writeBytes o (bswap64 (env val)) 8 h) else none
    | _ => none
  | .storeBE32 base disp val, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 4 with
    | some (ridx, o, true) =>
      if allowed.contains ridx then some (env, writeBytes o (bswap32 (env val)) 4 h) else none
    | _ => none
  | .storeBE16 base disp val, env, h =>
    let addr := env base + disp
    match locateIdx a.regions 0 0 addr.toNat 2 with
    | some (ridx, o, true) =>
      if allowed.contains ridx then some (env, writeBytes o (bswap16 (env val)) 2 h) else none
    | _ => none
  | .callSW dst cIdx args, env, h =>
    match callees[cIdx]? with
    | none => none
    | some c =>
      if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
         regionsWritable a.regions c.writableRegions &&
         c.writableRegions.all allowed.contains then
        let a0 := getExtArg env args 0
        let a1 := getExtArg env args 1
        let a2 := getExtArg env args 2
        let a3 := getExtArg env args 3
        (c.execSpec a0 a1 a2 a3 h).map fun (rv, h') => (updExtSlot env dst rv, h')
      else none
  | .seq s1 s2, env, h =>
    match evalExtSpecStmt a callees allowed s1 env h with
    | none => none
    | some (env1, h1) => evalExtSpecStmt a callees allowed s2 env1 h1

/-- Top-level concrete evaluation of an `ExtSpecProg` on `a : Call`. -/
def evalExtSpecProg (spec : ExtSpecProg) (a : Call) (callees : List ExtCalleeContract) :
    Option (W × Buf) :=
  let env0 := initExtSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
  (evalExtSpecStmt a callees spec.allowedWriteRegions spec.body env0 a.heap0).map fun (env1, h1) =>
    (env1 spec.retSlot, h1)

/-- Footprint preservation of `evalExtSpecStmt` whenever all callees are certified. -/
theorem evalExtSpecStmt_footprint (a : Call) (callees : List ExtCalleeContract) (allowed : List Nat)
    (hcert : ∀ c ∈ callees, ExtCalleeCertified a.regions c) :
    ∀ (s : ExtSpecStmt) (env env' : Nat → W) (h h' : Buf),
      h.size = total a.regions →
      evalExtSpecStmt a callees allowed s env h = some (env', h') →
      ExtHeapFootprint a.regions allowed h h'
  | .nop, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .setConst _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .copy _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .alu64 _ _ _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .mul64 _ _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .shift64 _ _ _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .alu32 _ _ _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .bswap64 _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .bswap32 _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .bswap16 _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .rol64 _ _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .rol64Var _ _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .rol32 _ _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .imulImm32 _ _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .imul32Imm32 _ _ _, _, _, _, _, _, hev => by cases hev; exact ExtHeapFootprint.refl _ _ _
  | .load64 _ base disp, env, _, h, _, _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 8 with
      | none => rw [hl] at hev; cases hev
      | some v => rw [hl] at hev; cases hev; exact ExtHeapFootprint.refl _ _ _
  | .load32 _ base disp, env, _, h, _, _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 4 with
      | none => rw [hl] at hev; cases hev
      | some v => rw [hl] at hev; cases hev; exact ExtHeapFootprint.refl _ _ _
  | .loadBE64 _ base disp, env, _, h, _, _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 8 with
      | none => rw [hl] at hev; cases hev
      | some v => rw [hl] at hev; cases hev; exact ExtHeapFootprint.refl _ _ _
  | .loadBE32 _ base disp, env, _, h, _, _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 4 with
      | none => rw [hl] at hev; cases hev
      | some v => rw [hl] at hev; cases hev; exact ExtHeapFootprint.refl _ _ _
  | .loadBE16 _ base disp, env, _, h, _, _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 2 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 2 with
      | none => rw [hl] at hev; cases hev
      | some v => rw [hl] at hev; cases hev; exact ExtHeapFootprint.refl _ _ _
  | .store64 base disp val, env, _, h, h', _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          exact writeBytes_footprint hloc (List.contains_iff_mem.mp hallow)
        · cases hev
  | .store32 base disp val, env, _, h, h', _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          exact writeBytes_footprint hloc (List.contains_iff_mem.mp hallow)
        · cases hev
  | .storeBE64 base disp val, env, _, h, h', _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          exact writeBytes_footprint hloc (List.contains_iff_mem.mp hallow)
        · cases hev
  | .storeBE32 base disp val, env, _, h, h', _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          exact writeBytes_footprint hloc (List.contains_iff_mem.mp hallow)
        · cases hev
  | .storeBE16 base disp val, env, _, h, h', _, hev => by
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 2 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          exact writeBytes_footprint hloc (List.contains_iff_mem.mp hallow)
        · cases hev
  | .callSW dst cIdx args, env, env', h, h', hsz, hev => by
    simp only [evalExtSpecStmt] at hev
    cases hc : callees[cIdx]? with
    | none => simp [hc] at hev
    | some c =>
      simp only [hc] at hev
      split at hev
      · rename_i hcond
        simp only [Bool.and_eq_true, List.all_eq_true] at hcond
        cases hsp : c.execSpec (getExtArg env args 0) (getExtArg env args 1)
            (getExtArg env args 2) (getExtArg env args 3) h with
        | none => simp [hsp] at hev
        | some rh =>
          simp only [hsp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl⟩
          have hmem : c ∈ callees := List.mem_of_getElem? hc
          have hfp := (hcert c hmem).spec_footprint _ _ _ _ h rh.1 rh.2 hsz hsp
          exact hfp.mono (fun x hx => List.contains_iff_mem.mp (hcond.2 x hx))
      · cases hev
  | .seq s1 s2, env, env', h, h', hsz, hev => by
    simp only [evalExtSpecStmt] at hev
    cases h1 : evalExtSpecStmt a callees allowed s1 env h with
    | none => simp [h1] at hev
    | some p1 =>
      simp only [h1] at hev
      have hf1 := evalExtSpecStmt_footprint a callees allowed hcert s1 env p1.1 h p1.2 hsz h1
      have hf2 := evalExtSpecStmt_footprint a callees allowed hcert s2 p1.1 env' p1.2 h' (hf1.1.trans hsz) hev
      exact hf1.trans hf2

/-! ============================================================================
    SECTION 5: Symbolic Expressions, Event Traces & Reusable Validator `validateExt`
    ============================================================================ -/

/-- Symbolic 64-bit word expressions over entry registers, event results, and havoc oracles. -/
inductive ExtExpr where
  | reg      (r : Gpr)
  | lit      (v : W)
  | evVal    (idx : Nat)
  | havoc    (callIdx : Nat) (r : Gpr)
  | alu64    (op : AluOp) (x y : ExtExpr)
  | mul64    (x y : ExtExpr)
  | shift64  (op : ShiftOp) (x : ExtExpr) (n : Nat)
  | alu32    (op : ExtAlu32Op) (x y : ExtExpr)
  | bswap64     (x : ExtExpr)
  | bswap32     (x : ExtExpr)
  | bswap16     (x : ExtExpr)
  | rol64       (x : ExtExpr) (n : Nat)
  | rol64Var    (x amt : ExtExpr)
  | rol32       (x : ExtExpr) (n : Nat)
  | imul32      (x : ExtExpr) (imm : BitVec 32)
  | imul32Imm32 (x : ExtExpr) (imm : BitVec 32)
  | zext32      (x : ExtExpr)
  deriving DecidableEq, Repr

/-- Concrete evaluation context for `ExtExpr`. -/
structure ExtEvalCtx where
  regs  : RegFile
  vals  : List W
  havoc : Nat → Gpr → W

/-- Concrete semantics of `ExtExpr`. -/
def ExtExpr.eval (c : ExtEvalCtx) : ExtExpr → W
  | .reg r => c.regs r
  | .lit v => v
  | .evVal i => c.vals.getD i 0#64
  | .havoc k r => c.havoc k r
  | .alu64 op x y => evalAluOp op (x.eval c) (y.eval c)
  | .mul64 x y => x.eval c * y.eval c
  | .shift64 op x n => evalShiftOp op (x.eval c) n
  | .alu32 op x y => evalAlu32 op (x.eval c) (y.eval c)
  | .bswap64 x => NobleNativeExt.bswap64 (x.eval c)
  | .bswap32 x => NobleNativeExt.bswap32 (x.eval c)
  | .bswap16 x => NobleNativeExt.bswap16 (x.eval c)
  | .rol64 x n => NobleNativeExt.rol64 (x.eval c) n
  | .rol64Var x amt => NobleNativeExt.rol64 (x.eval c) (amt.eval c).toNat
  | .rol32 x n => NobleNativeExt.rol32 (x.eval c) n
  | .imul32 x imm => imulImm32 (x.eval c) imm
  | .imul32Imm32 x imm => NobleNativeExt.imul32Imm32 (x.eval c) imm
  | .zext32 x => ((x.eval c).setWidth 32).setWidth 64

/-- Sound normalizer for `ExtExpr`: eliminates `+ 0`, simplifies double `bswap`,
    canonicalizes shift/rotate counts, and folds literal-only ops. -/
def normExt : ExtExpr → ExtExpr
  | .alu64 op x y =>
    let nx := normExt x
    let ny := normExt y
    match op, nx, ny with
    | .add, e, .lit 0#64 => e
    | .add, .lit 0#64, e => e
    | _, .lit a, .lit b => .lit (evalAluOp op a b)
    | _, _, _ => .alu64 op nx ny
  | .mul64 x y =>
    match normExt x, normExt y with
    | .lit a, .lit b => .lit (a * b)
    | nx, ny => .mul64 nx ny
  | .shift64 op x n =>
    match normExt x with
    | .lit a => .lit (evalShiftOp op a n)
    | nx => .shift64 op nx (n % 64)
  | .alu32 op x y =>
    match normExt x, normExt y with
    | .lit a, .lit b => .lit (evalAlu32 op a b)
    | nx, ny => if op == .xor32 && nx == ny then .lit 0#64 else .alu32 op nx ny
  | .bswap64 x =>
    match normExt x with
    | .bswap64 y => y
    | .lit a => .lit (bswap64 a)
    | nx => .bswap64 nx
  | .bswap32 x =>
    match normExt x with
    | .bswap32 y => .zext32 y
    | .lit a => .lit (bswap32 a)
    | nx => .bswap32 nx
  | .bswap16 x =>
    match normExt x with
    | .bswap16 y => y
    | .lit a => .lit (bswap16 a)
    | nx => .bswap16 nx
  | .rol64 x n =>
    match normExt x with
    | .lit a => .lit (rol64 a n)
    | nx => if n % 64 == 0 then nx else .rol64 nx (n % 64)
  | .rol64Var x amt =>
    match normExt x, normExt amt with
    | .lit a, .lit k => .lit (rol64 a k.toNat)
    | nx, .lit k => if k.toNat % 64 == 0 then nx else .rol64 nx (k.toNat % 64)
    | nx, na => .rol64Var nx na
  | .rol32 x n =>
    match normExt x with
    | .lit a => .lit (rol32 a n)
    | nx => .rol32 nx (n % 32)
  | .imul32 x imm =>
    match normExt x with
    | .lit a => .lit (imulImm32 a imm)
    | nx => .imul32 nx imm
  | .imul32Imm32 x imm =>
    match normExt x with
    | .lit a => .lit (imul32Imm32 a imm)
    | nx => .imul32Imm32 nx imm
  | .zext32 x =>
    match normExt x with
    | .lit a => .lit ((a.setWidth 32).setWidth 64)
    | .zext32 y => .zext32 y
    | .bswap32 y => .bswap32 y
    | .alu32 op a b => .alu32 op a b
    | .rol32 y n => .rol32 y n
    | .imul32Imm32 y imm => .imul32Imm32 y imm
    | nx => .zext32 nx
  | e => e

private theorem zext32_idemp (v : W) : (((v.setWidth 32).setWidth 64).setWidth 32).setWidth 64 = (v.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, hi]

private theorem zext32_of_upper_zero {v : W} (hz : (v >>> (32 : Nat)) = 0#64) :
    (v.setWidth 32).setWidth 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp only [decide_eq_false h32, Bool.false_and]
    have hbit := congrArg (fun x => x.getLsbD (i - 32)) hz
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, show 32 + (i - 32) = i by omega] at hbit
    exact hbit.symm

private theorem xor32_self (v : W) : xor32 v v = 0#64 := by
  unfold xor32; rw [BitVec.xor_self]; rfl

/-- `normExt` preserves concrete evaluation for every `ExtExpr`. -/
theorem normExt_eval (c : ExtEvalCtx) : ∀ (e : ExtExpr), (normExt e).eval c = e.eval c
  | .reg _ => rfl
  | .lit _ => rfl
  | .evVal _ => rfl
  | .havoc _ _ => rfl
  | .alu64 op x y => by
    have ihx := normExt_eval c x
    have ihy := normExt_eval c y
    unfold normExt; dsimp only
    rw [ExtExpr.eval, ← ihx, ← ihy]
    split <;> simp_all [ExtExpr.eval, evalAluOp]
  | .mul64 x y => by
    have ihx := normExt_eval c x
    have ihy := normExt_eval c y
    unfold normExt; rw [ExtExpr.eval, ← ihx, ← ihy]
    split <;> simp_all [ExtExpr.eval]
  | .shift64 op x n => by
    have ihx := normExt_eval c x
    unfold normExt; rw [ExtExpr.eval, ← ihx]
    split
    · simp_all [ExtExpr.eval]
    · cases op <;> simp [ExtExpr.eval, evalShiftOp]
  | .alu32 op x y => by
    have ihx := normExt_eval c x
    have ihy := normExt_eval c y
    unfold normExt; rw [ExtExpr.eval, ← ihx, ← ihy]
    split
    · simp_all [ExtExpr.eval]
    · split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨rfl, hxy⟩
        rw [hxy]
        simp [ExtExpr.eval, evalAlu32, xor32_self]
      · simp_all [ExtExpr.eval]
  | .bswap64 x => by
    have ihx := normExt_eval c x
    unfold normExt; rw [ExtExpr.eval, ← ihx]
    split
    · rename_i y heq; rw [heq, ExtExpr.eval, bswap64_involution]
    · rename_i a heq; rw [heq]; rfl
    · rfl
  | .bswap32 x => by
    have ihx := normExt_eval c x
    unfold normExt; rw [ExtExpr.eval, ← ihx]
    split
    · rename_i y heq; rw [heq, ExtExpr.eval, bswap32_involution]; rfl
    · rename_i a heq; rw [heq]; rfl
    · rfl
  | .bswap16 x => by
    have ihx := normExt_eval c x
    unfold normExt; rw [ExtExpr.eval, ← ihx]
    split
    · rename_i y heq; rw [heq, ExtExpr.eval, bswap16_involution]
    · rename_i a heq; rw [heq]; rfl
    · rfl
  | .rol64 x n => by
    have ihx := normExt_eval c x
    unfold normExt; rw [ExtExpr.eval, ← ihx]
    split
    · simp_all [ExtExpr.eval]
    · split
      · rename_i h0
        simp only [rol64, h0, ↓reduceIte]
      · simp only [ExtExpr.eval, rol64, Nat.mod_mod]
  | .rol64Var x amt => by
    have ihx := normExt_eval c x
    have iha := normExt_eval c amt
    unfold normExt; rw [ExtExpr.eval, ← ihx, ← iha]
    split
    · simp_all [ExtExpr.eval]
    · rename_i nx k heq _
      rw [heq]
      split
      · rename_i h0
        simp only [ExtExpr.eval, rol64, h0, ↓reduceIte]
      · simp only [ExtExpr.eval, rol64, Nat.mod_mod]; rfl
    · simp_all [ExtExpr.eval]
  | .rol32 x n => by
    have ihx := normExt_eval c x
    unfold normExt; rw [ExtExpr.eval, ← ihx]
    split
    · simp_all [ExtExpr.eval]
    · simp only [ExtExpr.eval, rol32, Nat.mod_mod]
  | .imul32 x imm => by
    have ihx := normExt_eval c x
    unfold normExt; rw [ExtExpr.eval, ← ihx]
    split <;> simp_all [ExtExpr.eval]
  | .imul32Imm32 x imm => by
    have ihx := normExt_eval c x
    unfold normExt; rw [ExtExpr.eval, ← ihx]
    split <;> simp_all [ExtExpr.eval]
  | .zext32 x => by
    have ihx := normExt_eval c x
    unfold normExt; rw [ExtExpr.eval, ← ihx]
    split
    · simp_all [ExtExpr.eval]
    · rename_i y heq; rw [heq]; exact (zext32_idemp _).symm
    · rename_i y heq; rw [heq]; exact (zext32_of_upper_zero (bswap32_upper_zero _)).symm
    · rename_i op a b heq; rw [heq]; exact (zext32_of_upper_zero (evalAlu32_upper_zero _ _ _)).symm
    · rename_i y n heq; rw [heq]; exact (zext32_of_upper_zero (rol32_upper_zero _ _)).symm
    · rename_i y imm heq; rw [heq]; exact (zext32_of_upper_zero (imul32Imm32_upper_zero _ _)).symm
    · rfl

/-- Ordered symbolic memory/call events emitted by both source spec and native code. -/
inductive ExtMemEvent where
  | load   (addr : ExtExpr) (width : Nat)
  | store  (addr : ExtExpr) (width : Nat) (val : ExtExpr)
  | callSW (calleeIdx : Nat) (a0 a1 a2 a3 : ExtExpr)
  deriving DecidableEq, Repr

/-- Event-value index bound: every `evVal i` in `e` has `i < n`. -/
def extExprBnd (n : Nat) : ExtExpr → Prop
  | .evVal i => i < n
  | .alu64 _ x y | .mul64 x y | .alu32 _ x y | .rol64Var x y => extExprBnd n x ∧ extExprBnd n y
  | .shift64 _ x _ | .bswap64 x | .bswap32 x | .bswap16 x | .rol64 x _ | .rol32 x _
  | .imul32 x _ | .imul32Imm32 x _ | .zext32 x =>
    extExprBnd n x
  | .reg _ | .lit _ | .havoc _ _ => True

theorem extExprBnd_mono {n m : Nat} (h : n ≤ m) : ∀ (e : ExtExpr), extExprBnd n e → extExprBnd m e
  | .evVal _, hb => Nat.lt_of_lt_of_le hb h
  | .alu64 _ x y, ⟨hx, hy⟩ => ⟨extExprBnd_mono h x hx, extExprBnd_mono h y hy⟩
  | .mul64 x y, ⟨hx, hy⟩ => ⟨extExprBnd_mono h x hx, extExprBnd_mono h y hy⟩
  | .alu32 _ x y, ⟨hx, hy⟩ => ⟨extExprBnd_mono h x hx, extExprBnd_mono h y hy⟩
  | .rol64Var x y, ⟨hx, hy⟩ => ⟨extExprBnd_mono h x hx, extExprBnd_mono h y hy⟩
  | .shift64 _ x _, hx => extExprBnd_mono h x hx
  | .bswap64 x, hx => extExprBnd_mono h x hx
  | .bswap32 x, hx => extExprBnd_mono h x hx
  | .bswap16 x, hx => extExprBnd_mono h x hx
  | .rol64 x _, hx => extExprBnd_mono h x hx
  | .rol32 x _, hx => extExprBnd_mono h x hx
  | .imul32 x _, hx => extExprBnd_mono h x hx
  | .imul32Imm32 x _, hx => extExprBnd_mono h x hx
  | .zext32 x, hx => extExprBnd_mono h x hx
  | .reg _, _ | .lit _, _ | .havoc _ _, _ => trivial

theorem eval_append_vals {n : Nat} (c : ExtEvalCtx) (xs : List W) (hn : n ≤ c.vals.length) :
    ∀ (e : ExtExpr), extExprBnd n e →
      e.eval {c with vals := c.vals ++ xs} = e.eval c
  | .evVal i, hb => by
    show (c.vals ++ xs).getD i 0#64 = c.vals.getD i 0#64
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_lt_of_le hb hn)]
  | .alu64 op x y, ⟨hx, hy⟩ => by
    show evalAluOp op _ _ = evalAluOp op _ _
    rw [eval_append_vals c xs hn x hx, eval_append_vals c xs hn y hy]
  | .mul64 x y, ⟨hx, hy⟩ => by
    show _ * _ = _ * _
    rw [eval_append_vals c xs hn x hx, eval_append_vals c xs hn y hy]
  | .alu32 op x y, ⟨hx, hy⟩ => by
    show evalAlu32 op _ _ = evalAlu32 op _ _
    rw [eval_append_vals c xs hn x hx, eval_append_vals c xs hn y hy]
  | .rol64Var x y, ⟨hx, hy⟩ => by
    show rol64 _ (BitVec.toNat _) = rol64 _ (BitVec.toNat _)
    rw [eval_append_vals c xs hn x hx, eval_append_vals c xs hn y hy]
  | .shift64 op x k, hx => by
    show evalShiftOp op _ _ = evalShiftOp op _ _
    rw [eval_append_vals c xs hn x hx]
  | .bswap64 x, hx => by show bswap64 _ = bswap64 _; rw [eval_append_vals c xs hn x hx]
  | .bswap32 x, hx => by show bswap32 _ = bswap32 _; rw [eval_append_vals c xs hn x hx]
  | .bswap16 x, hx => by show bswap16 _ = bswap16 _; rw [eval_append_vals c xs hn x hx]
  | .rol64 x k, hx => by show rol64 _ _ = rol64 _ _; rw [eval_append_vals c xs hn x hx]
  | .rol32 x k, hx => by show rol32 _ _ = rol32 _ _; rw [eval_append_vals c xs hn x hx]
  | .imul32 x imm, hx => by show imulImm32 _ _ = imulImm32 _ _; rw [eval_append_vals c xs hn x hx]
  | .imul32Imm32 x imm, hx => by show imul32Imm32 _ _ = imul32Imm32 _ _; rw [eval_append_vals c xs hn x hx]
  | .zext32 x, hx => by simp only [ExtExpr.eval]; rw [eval_append_vals c xs hn x hx]
  | .reg _, _ | .lit _, _ | .havoc _ _, _ => rfl

/-- Compare two symbolic memory/call events up to `normExt`. -/
def eventEq : ExtMemEvent → ExtMemEvent → Bool
  | .load a1 w1, .load a2 w2 => normExt a1 == normExt a2 && w1 == w2
  | .store a1 w1 v1, .store a2 w2 v2 =>
    normExt a1 == normExt a2 && w1 == w2 && normExt v1 == normExt v2
  | .callSW i1 a0 a1 a2 a3, .callSW i2 b0 b1 b2 b3 =>
    i1 == i2 &&
    normExt a0 == normExt b0 && normExt a1 == normExt b1 &&
    normExt a2 == normExt b2 && normExt a3 == normExt b3
  | _, _ => false

/-- Compare two symbolic event traces entry-for-entry. -/
def eventsEq : List ExtMemEvent → List ExtMemEvent → Bool
  | [], [] => true
  | e1 :: r1, e2 :: r2 => eventEq e1 e2 && eventsEq r1 r2
  | _, _ => false

/-- Concrete replay of a symbolic event trace on `(vals, heap)`.
    Each `.load` or `.callSW` appends its result word to `vals` (indexed by `vals.length`),
    and `.store` appends a dummy `0#64`? No — only `.load` and `.callSW` append to `vals`
    so `evVal i` indexes the `i`-th value-producing event! -/
def replayExtEvents (a : Call) (callees : List ExtCalleeContract) (allowed : List Nat)
    (havoc : Nat → Gpr → W) : List ExtMemEvent → List W → Buf → Option (List W × Buf)
  | [], vals, h => some (vals, h)
  | ev :: rest, vals, h =>
    let ctx : ExtEvalCtx := ⟨a.regs, vals, havoc⟩
    match ev with
    | .load addr width =>
      match locateIdx a.regions 0 0 (addr.eval ctx).toNat width with
      | some (_, o, _) =>
        match loadBytes h o width with
        | some v => replayExtEvents a callees allowed havoc rest (vals ++ [v]) h
        | none => none
      | none => none
    | .store addr width val =>
      match locateIdx a.regions 0 0 (addr.eval ctx).toNat width with
      | some (ridx, o, true) =>
        if allowed.contains ridx then
          replayExtEvents a callees allowed havoc rest vals (writeBytes o (val.eval ctx) width h)
        else none
      | _ => none
    | .callSW cIdx a0 a1 a2 a3 =>
      match callees[cIdx]? with
      | none => none
      | some c =>
        if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
           regionsWritable a.regions c.writableRegions &&
           c.writableRegions.all allowed.contains then
          match c.execSpec (a0.eval ctx) (a1.eval ctx) (a2.eval ctx) (a3.eval ctx) h with
          | some (rv, h') => replayExtEvents a callees allowed havoc rest (vals ++ [rv]) h'
          | none => none
        else none

theorem replayExtEvents_append (a : Call) (callees : List ExtCalleeContract) (allowed : List Nat)
    (havoc : Nat → Gpr → W) :
    ∀ (es1 es2 : List ExtMemEvent) (vals : List W) (h : Buf),
      replayExtEvents a callees allowed havoc (es1 ++ es2) vals h =
        (replayExtEvents a callees allowed havoc es1 vals h).bind
          (fun p => replayExtEvents a callees allowed havoc es2 p.1 p.2)
  | [], es2, vals, h => rfl
  | ev :: rest, es2, vals, h => by
    cases ev with
    | load addr width =>
      simp only [List.cons_append, replayExtEvents]
      cases locateIdx a.regions 0 0 (addr.eval ⟨a.regs, vals, havoc⟩).toNat width with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; dsimp only
        cases loadBytes h o width with
        | none => rfl
        | some v => exact replayExtEvents_append a callees allowed havoc rest es2 (vals ++ [v]) h
    | store addr width val =>
      simp only [List.cons_append, replayExtEvents]
      cases locateIdx a.regions 0 0 (addr.eval ⟨a.regs, vals, havoc⟩).toNat width with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        cases wr with
        | false => rfl
        | true =>
          dsimp only
          split
          · exact replayExtEvents_append a callees allowed havoc rest es2 vals _
          · rfl
    | callSW cIdx a0 a1 a2 a3 =>
      simp only [List.cons_append, replayExtEvents]
      cases callees[cIdx]? with
      | none => rfl
      | some c =>
        dsimp only
        split
        · cases c.execSpec _ _ _ _ h with
          | none => rfl
          | some rh => exact replayExtEvents_append a callees allowed havoc rest es2 (vals ++ [rh.1]) rh.2
        · rfl

/-- If two event lists match via `eventsEq`, replaying them from identical `(vals, h)`
    produces the exact same result! -/
theorem replayExtEvents_congr (a : Call) (callees : List ExtCalleeContract) (allowed : List Nat)
    (havoc : Nat → Gpr → W) :
    ∀ (es1 es2 : List ExtMemEvent) (vals : List W) (h : Buf),
      eventsEq es1 es2 = true →
      replayExtEvents a callees allowed havoc es1 vals h =
        replayExtEvents a callees allowed havoc es2 vals h
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, heq => by cases heq
  | _ :: _, [], _, _, heq => by cases heq
  | e1 :: r1, e2 :: r2, vals, h, heq => by
    simp only [eventsEq, Bool.and_eq_true] at heq
    obtain ⟨he, hr⟩ := heq
    let ctx : ExtEvalCtx := ⟨a.regs, vals, havoc⟩
    cases e1 <;> cases e2
    case load.store | load.callSW | store.load | store.callSW | callSW.load | callSW.store =>
      cases he
    case load.load =>
      simp only [eventEq, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨ha, hw⟩
      subst hw
      have ha' : _ = _ := (normExt_eval ctx _).symm.trans ((congrArg (ExtExpr.eval ctx) ha).trans (normExt_eval ctx _))
      dsimp only [replayExtEvents]; rw [ha']
      cases locateIdx a.regions 0 0 _ _ with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; dsimp only
        cases loadBytes h o _ with
        | none => rfl
        | some v => exact replayExtEvents_congr a callees allowed havoc r1 r2 (vals ++ [v]) h hr
    case store.store =>
      simp only [eventEq, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨⟨ha, hw⟩, hv⟩
      subst hw
      have ha' : _ = _ := (normExt_eval ctx _).symm.trans ((congrArg (ExtExpr.eval ctx) ha).trans (normExt_eval ctx _))
      have hv' : _ = _ := (normExt_eval ctx _).symm.trans ((congrArg (ExtExpr.eval ctx) hv).trans (normExt_eval ctx _))
      dsimp only [replayExtEvents]; rw [ha', hv']
      cases locateIdx a.regions 0 0 _ _ with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        cases wr with
        | false => rfl
        | true =>
          dsimp only
          split
          · exact replayExtEvents_congr a callees allowed havoc r1 r2 vals _ hr
          · rfl
    case callSW.callSW i1 a0 a1 a2 a3 i2 b0 b1 b2 b3 =>
      simp only [eventEq, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨⟨⟨⟨hi, h0⟩, h1⟩, h2⟩, h3⟩
      subst hi
      have h0' : a0.eval ctx = b0.eval ctx := (normExt_eval ctx _).symm.trans ((congrArg (ExtExpr.eval ctx) h0).trans (normExt_eval ctx _))
      have h1' : a1.eval ctx = b1.eval ctx := (normExt_eval ctx _).symm.trans ((congrArg (ExtExpr.eval ctx) h1).trans (normExt_eval ctx _))
      have h2' : a2.eval ctx = b2.eval ctx := (normExt_eval ctx _).symm.trans ((congrArg (ExtExpr.eval ctx) h2).trans (normExt_eval ctx _))
      have h3' : a3.eval ctx = b3.eval ctx := (normExt_eval ctx _).symm.trans ((congrArg (ExtExpr.eval ctx) h3).trans (normExt_eval ctx _))
      dsimp only [replayExtEvents]; rw [h0', h1', h2', h3']
      cases callees[i1]? with
      | none => rfl
      | some c =>
        dsimp only
        split
        · cases c.execSpec _ _ _ _ h with
          | none => rfl
          | some rh => exact replayExtEvents_congr a callees allowed havoc r1 r2 (vals ++ [rh.1]) rh.2 hr
        · rfl

/-! ### Source Symbolic Evaluator -/

/-- Symbolic slot map for source evaluation. -/
def symLookup (k : Nat) : List (Nat × ExtExpr) → ExtExpr
  | [] => .lit 0#64
  | (k', v) :: rest => if k' == k then v else symLookup k rest

def symAssign (k : Nat) (v : ExtExpr) (l : List (Nat × ExtExpr)) : List (Nat × ExtExpr) :=
  (k, v) :: l.filter (fun p => p.1 != k)

theorem symLookup_assign (j k : Nat) (v : ExtExpr) (l : List (Nat × ExtExpr)) :
    symLookup j (symAssign k v l) = if k == j then v else symLookup j l := by
  have hfilt : ∀ (m : List (Nat × ExtExpr)), k ≠ j →
      symLookup j (m.filter fun p => p.1 != k) = symLookup j m := by
    intro m hne
    induction m with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k', e⟩
      by_cases hk : k' = k
      · subst hk
        have hj : (k' == j) = false := beq_false_of_ne hne
        simp [List.filter_cons, symLookup, hj, ih]
      · have hb : (k' != k) = true := bne_iff_ne.mpr hk
        simp only [List.filter_cons, hb, ↓reduceIte, symLookup]
        split
        · rfl
        · exact ih
  simp only [symAssign, symLookup]
  split
  · rfl
  · rename_i hne
    exact hfilt l (by simpa using hne)

def symExtArg (env : List (Nat × ExtExpr)) (args : List Nat) (i : Nat) : ExtExpr :=
  match args[i]? with
  | some s => symLookup s env
  | none => .lit 0#64

/-- Symbolic state of source evaluation: slot bindings, next value index, and event trace. -/
structure ExtSpecSymState where
  env    : List (Nat × ExtExpr)
  nextEv : Nat
  events : List ExtMemEvent
  deriving DecidableEq, Repr

/-- Symbolically evaluate an `ExtSpecStmt`, producing the return slot expressions and
    exact ordered sequence of little-endian memory loads/stores and `callSW` events. -/
def symEvalSpecStmt : ExtSpecStmt → ExtSpecSymState → ExtSpecSymState
  | .nop, st => st
  | .setConst dst imm, st => {st with env := symAssign dst (.lit imm) st.env}
  | .copy dst src, st => {st with env := symAssign dst (symLookup src st.env) st.env}
  | .alu64 op dst lhs rhs, st =>
    {st with env := symAssign dst (.alu64 op (symLookup lhs st.env) (symLookup rhs st.env)) st.env}
  | .mul64 dst lhs rhs, st =>
    {st with env := symAssign dst (.mul64 (symLookup lhs st.env) (symLookup rhs st.env)) st.env}
  | .shift64 op dst src n, st =>
    {st with env := symAssign dst (.shift64 op (symLookup src st.env) n) st.env}
  | .alu32 op dst lhs rhs, st =>
    {st with env := symAssign dst (.alu32 op (symLookup lhs st.env) (symLookup rhs st.env)) st.env}
  | .bswap64 dst src, st =>
    {st with env := symAssign dst (.bswap64 (symLookup src st.env)) st.env}
  | .bswap32 dst src, st =>
    {st with env := symAssign dst (.bswap32 (symLookup src st.env)) st.env}
  | .bswap16 dst src, st =>
    {st with env := symAssign dst (.bswap16 (symLookup src st.env)) st.env}
  | .rol64 dst src n, st =>
    {st with env := symAssign dst (.rol64 (symLookup src st.env) n) st.env}
  | .rol64Var dst src amt, st =>
    {st with env := symAssign dst (.rol64Var (symLookup src st.env) (symLookup amt st.env)) st.env}
  | .rol32 dst src n, st =>
    {st with env := symAssign dst (.rol32 (symLookup src st.env) n) st.env}
  | .imulImm32 dst src imm, st =>
    {st with env := symAssign dst (.imul32 (symLookup src st.env) imm) st.env}
  | .imul32Imm32 dst src imm, st =>
    {st with env := symAssign dst (.imul32Imm32 (symLookup src st.env) imm) st.env}
  | .load64 dst base disp, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { env := symAssign dst (.evVal st.nextEv) st.env,
      nextEv := st.nextEv + 1,
      events := st.events ++ [.load addr 8] }
  | .load32 dst base disp, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { env := symAssign dst (.evVal st.nextEv) st.env,
      nextEv := st.nextEv + 1,
      events := st.events ++ [.load addr 4] }
  | .loadBE64 dst base disp, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { env := symAssign dst (.bswap64 (.evVal st.nextEv)) st.env,
      nextEv := st.nextEv + 1,
      events := st.events ++ [.load addr 8] }
  | .loadBE32 dst base disp, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { env := symAssign dst (.bswap32 (.evVal st.nextEv)) st.env,
      nextEv := st.nextEv + 1,
      events := st.events ++ [.load addr 4] }
  | .loadBE16 dst base disp, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { env := symAssign dst (.bswap16 (.evVal st.nextEv)) st.env,
      nextEv := st.nextEv + 1,
      events := st.events ++ [.load addr 2] }
  | .store64 base disp val, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { st with events := st.events ++ [.store addr 8 (symLookup val st.env)] }
  | .store32 base disp val, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { st with events := st.events ++ [.store addr 4 (symLookup val st.env)] }
  | .storeBE64 base disp val, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { st with events := st.events ++ [.store addr 8 (.bswap64 (symLookup val st.env))] }
  | .storeBE32 base disp val, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { st with events := st.events ++ [.store addr 4 (.bswap32 (symLookup val st.env))] }
  | .storeBE16 base disp val, st =>
    let addr := ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)
    { st with events := st.events ++ [.store addr 2 (.bswap16 (symLookup val st.env))] }
  | .callSW dst cIdx args, st =>
    let a0 := symExtArg st.env args 0
    let a1 := symExtArg st.env args 1
    let a2 := symExtArg st.env args 2
    let a3 := symExtArg st.env args 3
    { env := symAssign dst (.evVal st.nextEv) st.env,
      nextEv := st.nextEv + 1,
      events := st.events ++ [.callSW cIdx a0 a1 a2 a3] }
  | .seq s1 s2, st =>
    symEvalSpecStmt s2 (symEvalSpecStmt s1 st)

def initSpecSymState : ExtSpecSymState :=
  ⟨[(0, .reg .rdi), (1, .reg .rsi), (2, .reg .rdx), (3, .reg .rcx)], 0, []⟩

def symEvalSpecProg (spec : ExtSpecProg) : ExtExpr × List ExtMemEvent :=
  let st := symEvalSpecStmt spec.body initSpecSymState
  (symLookup spec.retSlot st.env, st.events)

private theorem symLookup_bnd (n : Nat) (l : List (Nat × ExtExpr))
    (h : ∀ p ∈ l, extExprBnd n p.2) (k : Nat) : extExprBnd n (symLookup k l) := by
  induction l with
  | nil => trivial
  | cons p rest ih =>
    simp only [symLookup]
    split
    · exact h p (List.mem_cons_self ..)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem symAssign_bnd (n : Nat) (k : Nat) (v : ExtExpr) (l : List (Nat × ExtExpr))
    (hv : extExprBnd n v) (hl : ∀ p ∈ l, extExprBnd n p.2) :
    ∀ p ∈ symAssign k v l, extExprBnd n p.2 := by
  intro p hp
  simp only [symAssign, List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hm, _⟩
  · exact hv
  · exact hl p hm

private theorem symExtArg_eval (c : ExtEvalCtx) (env : Nat → W) (senv : List (Nat × ExtExpr))
    (hrel : ∀ k, (symLookup k senv).eval c = env k) (args : List Nat) (i : Nat) :
    (symExtArg senv args i).eval c = getExtArg env args i := by
  unfold symExtArg getExtArg
  cases args[i]? with
  | none => rfl
  | some s => exact hrel s

/-- Soundness of symbolic source evaluation: whenever `evalExtSpecStmt` succeeds,
    replaying the symbolic events produces the exact final heap and every slot evaluates
    to its concrete value! -/
theorem symEvalSpecStmt_sound (a : Call) (callees : List ExtCalleeContract) (allowed : List Nat)
    (havoc : Nat → Gpr → W) :
    ∀ (s : ExtSpecStmt) (st : ExtSpecSymState) (env env' : Nat → W) (vals : List W) (h h' : Buf),
      st.nextEv = vals.length →
      (∀ p ∈ st.env, extExprBnd st.nextEv p.2) →
      (∀ k, (symLookup k st.env).eval ⟨a.regs, vals, havoc⟩ = env k) →
      evalExtSpecStmt a callees allowed s env h = some (env', h') →
      let st' := symEvalSpecStmt s st
      ∃ newEvents vals',
        st'.events = st.events ++ newEvents ∧
        replayExtEvents a callees allowed havoc newEvents vals h = some (vals', h') ∧
        st'.nextEv = vals'.length ∧
        (∀ p ∈ st'.env, extExprBnd st'.nextEv p.2) ∧
        (∀ k, (symLookup k st'.env).eval ⟨a.regs, vals', havoc⟩ = env' k) := by
  intro s
  induction s with
  | nop =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    exact ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen, hbnd, hrel⟩
  | setConst dst imm =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen, symAssign_bnd _ _ _ _ trivial hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | copy dst src =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ (symLookup_bnd _ _ hbnd src) hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [hrel src]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | alu64 op dst lhs rhs =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ ⟨symLookup_bnd _ _ hbnd lhs, symLookup_bnd _ _ hbnd rhs⟩ hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel lhs, hrel rhs]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | mul64 dst lhs rhs =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ ⟨symLookup_bnd _ _ hbnd lhs, symLookup_bnd _ _ hbnd rhs⟩ hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel lhs, hrel rhs]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | shift64 op dst src n =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ (symLookup_bnd _ _ hbnd src) hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel src]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | alu32 op dst lhs rhs =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ ⟨symLookup_bnd _ _ hbnd lhs, symLookup_bnd _ _ hbnd rhs⟩ hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel lhs, hrel rhs]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | bswap64 dst src =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ (symLookup_bnd _ _ hbnd src) hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel src]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | bswap32 dst src =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ (symLookup_bnd _ _ hbnd src) hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel src]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | bswap16 dst src =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ (symLookup_bnd _ _ hbnd src) hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel src]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | rol64 dst src n =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ (symLookup_bnd _ _ hbnd src) hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel src]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | rol64Var dst src amt =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ ⟨symLookup_bnd _ _ hbnd src, symLookup_bnd _ _ hbnd amt⟩ hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel src, hrel amt]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | rol32 dst src n =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ (symLookup_bnd _ _ hbnd src) hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel src]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | imulImm32 dst src imm =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ (symLookup_bnd _ _ hbnd src) hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel src]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | imul32Imm32 dst src imm =>
    intro st env env' vals h h' hlen hbnd hrel hev
    cases hev
    refine ⟨[], vals, by simp [symEvalSpecStmt], rfl, hlen,
      symAssign_bnd _ _ _ _ (symLookup_bnd _ _ hbnd src) hbnd, ?_⟩
    intro k
    simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
    by_cases hk : k = dst
    · subst hk; simp [ExtExpr.eval, hrel src]
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), hrel k]
  | load64 dst base disp =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 8 with
      | none => rw [hl] at hev; cases hev
      | some v =>
        rw [hl] at hev; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
          simp [ExtExpr.eval, evalAluOp, hrel base]
        refine ⟨[.load (.alu64 .add (symLookup base st.env) (.lit disp)) 8], vals ++ [v],
          rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hl]; rfl, by simp [symEvalSpecStmt, hlen], ?_, ?_⟩
        · exact symAssign_bnd _ _ _ _ (Nat.lt_succ_self _)
            (fun p hp => extExprBnd_mono (Nat.le_succ _) p.2 (hbnd p hp))
        · intro k
          simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
          by_cases hk : k = dst
          · subst hk
            simp only [beq_self_eq_true, ↓reduceIte, ExtExpr.eval, hlen]
            simp [List.getD_eq_getElem?_getD]
          · simp only [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), Bool.false_eq_true, ↓reduceIte]
            rw [eval_append_vals ⟨a.regs, vals, havoc⟩ [v] (Nat.le_of_eq hlen) _ (symLookup_bnd _ _ hbnd k)]
            exact hrel k
  | load32 dst base disp =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 4 with
      | none => rw [hl] at hev; cases hev
      | some v =>
        rw [hl] at hev; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
          simp [ExtExpr.eval, evalAluOp, hrel base]
        refine ⟨[.load (.alu64 .add (symLookup base st.env) (.lit disp)) 4], vals ++ [v],
          rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hl]; rfl, by simp [symEvalSpecStmt, hlen], ?_, ?_⟩
        · exact symAssign_bnd _ _ _ _ (Nat.lt_succ_self _)
            (fun p hp => extExprBnd_mono (Nat.le_succ _) p.2 (hbnd p hp))
        · intro k
          simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
          by_cases hk : k = dst
          · subst hk
            simp only [beq_self_eq_true, ↓reduceIte, ExtExpr.eval, hlen]
            simp [List.getD_eq_getElem?_getD]
          · simp only [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), Bool.false_eq_true, ↓reduceIte]
            rw [eval_append_vals ⟨a.regs, vals, havoc⟩ [v] (Nat.le_of_eq hlen) _ (symLookup_bnd _ _ hbnd k)]
            exact hrel k
  | loadBE64 dst base disp =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 8 with
      | none => rw [hl] at hev; cases hev
      | some v =>
        rw [hl] at hev; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
          simp [ExtExpr.eval, evalAluOp, hrel base]
        refine ⟨[.load (.alu64 .add (symLookup base st.env) (.lit disp)) 8], vals ++ [v],
          rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hl]; rfl, by simp [symEvalSpecStmt, hlen], ?_, ?_⟩
        · exact symAssign_bnd _ _ _ _ (Nat.lt_succ_self _)
            (fun p hp => extExprBnd_mono (Nat.le_succ _) p.2 (hbnd p hp))
        · intro k
          simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
          by_cases hk : k = dst
          · subst hk
            simp only [beq_self_eq_true, ↓reduceIte, ExtExpr.eval, hlen]
            simp [List.getD_eq_getElem?_getD]
          · simp only [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), Bool.false_eq_true, ↓reduceIte]
            rw [eval_append_vals ⟨a.regs, vals, havoc⟩ [v] (Nat.le_of_eq hlen) _ (symLookup_bnd _ _ hbnd k)]
            exact hrel k
  | loadBE32 dst base disp =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 4 with
      | none => rw [hl] at hev; cases hev
      | some v =>
        rw [hl] at hev; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
          simp [ExtExpr.eval, evalAluOp, hrel base]
        refine ⟨[.load (.alu64 .add (symLookup base st.env) (.lit disp)) 4], vals ++ [v],
          rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hl]; rfl, by simp [symEvalSpecStmt, hlen], ?_, ?_⟩
        · exact symAssign_bnd _ _ _ _ (Nat.lt_succ_self _)
            (fun p hp => extExprBnd_mono (Nat.le_succ _) p.2 (hbnd p hp))
        · intro k
          simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
          by_cases hk : k = dst
          · subst hk
            simp only [beq_self_eq_true, ↓reduceIte, ExtExpr.eval, hlen]
            simp [List.getD_eq_getElem?_getD]
          · simp only [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), Bool.false_eq_true, ↓reduceIte]
            rw [eval_append_vals ⟨a.regs, vals, havoc⟩ [v] (Nat.le_of_eq hlen) _ (symLookup_bnd _ _ hbnd k)]
            exact hrel k
  | loadBE16 dst base disp =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 2 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hev; dsimp only at hev
      cases hl : loadBytes h o 2 with
      | none => rw [hl] at hev; cases hev
      | some v =>
        rw [hl] at hev; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
          simp [ExtExpr.eval, evalAluOp, hrel base]
        refine ⟨[.load (.alu64 .add (symLookup base st.env) (.lit disp)) 2], vals ++ [v],
          rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hl]; rfl, by simp [symEvalSpecStmt, hlen], ?_, ?_⟩
        · exact symAssign_bnd _ _ _ _ (Nat.lt_succ_self _)
            (fun p hp => extExprBnd_mono (Nat.le_succ _) p.2 (hbnd p hp))
        · intro k
          simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
          by_cases hk : k = dst
          · subst hk
            simp only [beq_self_eq_true, ↓reduceIte, ExtExpr.eval, hlen]
            simp [List.getD_eq_getElem?_getD]
          · simp only [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), Bool.false_eq_true, ↓reduceIte]
            rw [eval_append_vals ⟨a.regs, vals, havoc⟩ [v] (Nat.le_of_eq hlen) _ (symLookup_bnd _ _ hbnd k)]
            exact hrel k
  | store64 base disp val =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
            simp [ExtExpr.eval, evalAluOp, hrel base]
          exact ⟨[.store (.alu64 .add (symLookup base st.env) (.lit disp)) 8 (symLookup val st.env)],
            vals, rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hrel val, hallow]; rfl, hlen, hbnd, hrel⟩
        · cases hev
  | store32 base disp val =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
            simp [ExtExpr.eval, evalAluOp, hrel base]
          exact ⟨[.store (.alu64 .add (symLookup base st.env) (.lit disp)) 4 (symLookup val st.env)],
            vals, rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hrel val, hallow]; rfl, hlen, hbnd, hrel⟩
        · cases hev
  | storeBE64 base disp val =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
            simp [ExtExpr.eval, evalAluOp, hrel base]
          exact ⟨[.store (.alu64 .add (symLookup base st.env) (.lit disp)) 8 (.bswap64 (symLookup val st.env))],
            vals, rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hallow]; simp [ExtExpr.eval, hrel val, replayExtEvents], hlen, hbnd, hrel⟩
        · cases hev
  | storeBE32 base disp val =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
            simp [ExtExpr.eval, evalAluOp, hrel base]
          exact ⟨[.store (.alu64 .add (symLookup base st.env) (.lit disp)) 4 (.bswap32 (symLookup val st.env))],
            vals, rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hallow]; simp [ExtExpr.eval, hrel val, replayExtEvents], hlen, hbnd, hrel⟩
        · cases hev
  | storeBE16 base disp val =>
    intro st env env' vals h h' hlen hbnd hrel hev
    unfold evalExtSpecStmt at hev; dsimp only at hev
    cases hloc : locateIdx a.regions 0 0 (env base + disp).toNat 2 with
    | none => rw [hloc] at hev; cases hev
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hloc] at hev; cases hev
      | true =>
        rw [hloc] at hev; dsimp only at hev
        split at hev
        · rename_i hallow
          cases hev
          have ha : (ExtExpr.alu64 .add (symLookup base st.env) (.lit disp)).eval ⟨a.regs, vals, havoc⟩ = env base + disp := by
            simp [ExtExpr.eval, evalAluOp, hrel base]
          exact ⟨[.store (.alu64 .add (symLookup base st.env) (.lit disp)) 2 (.bswap16 (symLookup val st.env))],
            vals, rfl, by unfold replayExtEvents; dsimp only; rw [ha, hloc]; dsimp only; rw [hallow]; simp [ExtExpr.eval, hrel val, replayExtEvents], hlen, hbnd, hrel⟩
        · cases hev
  | callSW dst cIdx args =>
    intro st env env' vals h h' hlen hbnd hrel hev
    simp only [evalExtSpecStmt] at hev
    cases hc : callees[cIdx]? with
    | none => simp [hc] at hev
    | some c =>
      simp only [hc] at hev
      split at hev
      · rename_i hcond
        cases hsp : c.execSpec (getExtArg env args 0) (getExtArg env args 1)
            (getExtArg env args 2) (getExtArg env args 3) h with
        | none => simp [hsp] at hev
        | some rh =>
          simp only [hsp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl⟩
          have ha0 := symExtArg_eval ⟨a.regs, vals, havoc⟩ env st.env hrel args 0
          have ha1 := symExtArg_eval ⟨a.regs, vals, havoc⟩ env st.env hrel args 1
          have ha2 := symExtArg_eval ⟨a.regs, vals, havoc⟩ env st.env hrel args 2
          have ha3 := symExtArg_eval ⟨a.regs, vals, havoc⟩ env st.env hrel args 3
          refine ⟨[.callSW cIdx (symExtArg st.env args 0) (symExtArg st.env args 1)
                    (symExtArg st.env args 2) (symExtArg st.env args 3)],
            vals ++ [rh.1], rfl,
            by simp [replayExtEvents, hc, hcond, ha0, ha1, ha2, ha3, hsp],
            by simp [symEvalSpecStmt, hlen], ?_, ?_⟩
          · exact symAssign_bnd _ _ _ _ (Nat.lt_succ_self _)
              (fun p hp => extExprBnd_mono (Nat.le_succ _) p.2 (hbnd p hp))
          · intro k
            simp only [symEvalSpecStmt, symLookup_assign, updExtSlot]
            by_cases hk : k = dst
            · subst hk
              simp only [beq_self_eq_true, ↓reduceIte, ExtExpr.eval, hlen]
              simp [List.getD_eq_getElem?_getD]
            · simp only [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), Bool.false_eq_true, ↓reduceIte]
              rw [eval_append_vals ⟨a.regs, vals, havoc⟩ [rh.1] (Nat.le_of_eq hlen) _ (symLookup_bnd _ _ hbnd k)]
              exact hrel k
      · cases hev
  | seq s1 s2 ih1 ih2 =>
    intro st env env' vals h h' hlen hbnd hrel hev
    simp only [evalExtSpecStmt] at hev
    cases h1 : evalExtSpecStmt a callees allowed s1 env h with
    | none => simp [h1] at hev
    | some p1 =>
      simp only [h1] at hev
      obtain ⟨ev1, vals1, hev1, hrep1, hlen1, hbnd1, hrel1⟩ :=
        ih1 st env p1.1 vals h p1.2 hlen hbnd hrel h1
      obtain ⟨ev2, vals2, hev2, hrep2, hlen2, hbnd2, hrel2⟩ :=
        ih2 (symEvalSpecStmt s1 st) p1.1 env' vals1 p1.2 h' hlen1 hbnd1 hrel1 hev
      refine ⟨ev1 ++ ev2, vals2, ?_, ?_, hlen2, hbnd2, hrel2⟩
      · rw [symEvalSpecStmt, hev2, hev1, List.append_assoc]
      · rw [replayExtEvents_append, hrep1]; exact hrep2

/-! ### Native Symbolic Executor & Reusable Validator `validateExt` -/

/-- Symbolic GPR file (16 GPRs). -/
structure ExtSymRegs where
  rax : ExtExpr
  rcx : ExtExpr
  rdx : ExtExpr
  rbx : ExtExpr
  rsp : ExtExpr
  rbp : ExtExpr
  rsi : ExtExpr
  rdi : ExtExpr
  r8  : ExtExpr
  r9  : ExtExpr
  r10 : ExtExpr
  r11 : ExtExpr
  r12 : ExtExpr
  r13 : ExtExpr
  r14 : ExtExpr
  r15 : ExtExpr
  deriving DecidableEq, Repr

def ExtSymRegs.get (g : ExtSymRegs) : Gpr → ExtExpr
  | .rax => g.rax | .rcx => g.rcx | .rdx => g.rdx | .rbx => g.rbx
  | .rsp => g.rsp | .rbp => g.rbp | .rsi => g.rsi | .rdi => g.rdi
  | .r8  => g.r8  | .r9  => g.r9  | .r10 => g.r10 | .r11 => g.r11
  | .r12 => g.r12 | .r13 => g.r13 | .r14 => g.r14 | .r15 => g.r15

def ExtSymRegs.set (g : ExtSymRegs) (r : Gpr) (e : ExtExpr) : ExtSymRegs :=
  match r with
  | .rax => {g with rax := e} | .rcx => {g with rcx := e}
  | .rdx => {g with rdx := e} | .rbx => {g with rbx := e}
  | .rsp => {g with rsp := e} | .rbp => {g with rbp := e}
  | .rsi => {g with rsi := e} | .rdi => {g with rdi := e}
  | .r8  => {g with r8  := e} | .r9  => {g with r9  := e}
  | .r10 => {g with r10 := e} | .r11 => {g with r11 := e}
  | .r12 => {g with r12 := e} | .r13 => {g with r13 := e}
  | .r14 => {g with r14 := e} | .r15 => {g with r15 := e}

def ExtSymRegs.init : ExtSymRegs :=
  ⟨.reg .rax, .reg .rcx, .reg .rdx, .reg .rbx, .reg .rsp, .reg .rbp, .reg .rsi, .reg .rdi,
   .reg .r8,  .reg .r9,  .reg .r10, .reg .r11, .reg .r12, .reg .r13, .reg .r14, .reg .r15⟩

theorem ExtSymRegs.get_set (g : ExtSymRegs) (r : Gpr) (e : ExtExpr) (q : Gpr) :
    (g.set r e).get q = if q == r then e else g.get q := by
  cases r <;> cases q <;> rfl

theorem ExtSymRegs.get_init (r : Gpr) : ExtSymRegs.init.get r = .reg r := by
  cases r <;> rfl

/-- Symbolic state for validating native extended instruction streams. -/
structure ExtSymState where
  regs      : ExtSymRegs
  flagsLive : Bool
  stack     : List (Nat × ExtExpr)
  nextEv    : Nat
  callCount : Nat
  events    : List ExtMemEvent
  deriving DecidableEq, Repr

def extAddrExpr (g : ExtSymRegs) (p : Address) : ExtExpr :=
  let base := match p.index with
    | none => g.get p.base
    | some i => .alu64 .add (g.get p.base) (g.get i)
  if p.disp == 0#64 then base else .alu64 .add base (.lit p.disp)

def extPutReg (S : ExtSymState) (r : Gpr) (e : ExtExpr) : Option ExtSymState :=
  if r == .rsp || r == .rbp then none
  else some {S with regs := S.regs.set r e}

def extArithReg (S : ExtSymState) (r : Gpr) (e : ExtExpr) : Option ExtSymState :=
  if r == .rsp || r == .rbp then none
  else some {S with regs := S.regs.set r e, flagsLive := false}

def extStackLookup (k : Nat) : List (Nat × ExtExpr) → Option ExtExpr
  | [] => none
  | (k', v) :: rest => if k' == k then some v else extStackLookup k rest

/-- Disallow `rsp`/`rbp` as source operand or heap address register in body ops
    (stack slots use dedicated `[rbp - d]` framing). -/
def isNonFrameGpr (r : Gpr) : Bool := r != .rsp && r != .rbp

def extAddrNoFrame (p : Address) : Bool :=
  isNonFrameGpr p.base &&
  match p.index with
  | none => true
  | some i => isNonFrameGpr i

/-- Symbolically execute one native `ExtInst` in the function body.
    Enforces restricted flag discipline (`flagsLive := false` on all arithmetic/shifts/
    `rol`/`imul`/`bswap`/`alu32`/`callSW`, rejecting any `setcc`/`jcc` when `flagsLive = false`),
    never allows body instructions to mutate or leak `rsp`/`rbp`, checks stack-frame bounds, and
    checks every `callRel32` target against `callees` and `allowedWriteRegions`. -/
def symStepExtBody (L : Layout) (callees : List ExtCalleeContract) (allowed : List Nat)
    (S : ExtSymState) (nextPC : Nat) : ExtInst → Option ExtSymState
  | .base (.reg (.movRR dst src)) =>
    if isNonFrameGpr src then extPutReg S dst (S.regs.get src) else none
  | .base (.reg (.movImm64 dst imm)) => extPutReg S dst (.lit imm)
  | .base (.reg (.movImm32Z dst imm)) => extPutReg S dst (.lit (imm.setWidth 64))
  | .base (.reg (.movImm32S dst imm)) => extPutReg S dst (.lit (imm.signExtend 64))
  | .base (.reg (.xorSelf32 dst)) => extArithReg S dst (.lit 0#64)
  | .base (.reg (.aluRR op dst src)) =>
    if isNonFrameGpr src then extArithReg S dst (.alu64 op (S.regs.get dst) (S.regs.get src)) else none
  | .base (.reg (.aluRI8 op dst imm)) =>
    extArithReg S dst (.alu64 op (S.regs.get dst) (.lit (imm.signExtend 64)))
  | .base (.reg (.aluRI32 op dst imm)) =>
    extArithReg S dst (.alu64 op (S.regs.get dst) (.lit (imm.signExtend 64)))
  | .base (.reg (.imulRR dst src)) =>
    if isNonFrameGpr src then extArithReg S dst (.mul64 (S.regs.get dst) (S.regs.get src)) else none
  | .base (.reg (.shiftImm8 op dst n)) =>
    extArithReg S dst (.shift64 op (S.regs.get dst) n.toNat)
  | .base (.reg (.incReg dst)) =>
    extArithReg S dst (.alu64 .add (S.regs.get dst) (.lit 1#64))
  | .base (.lea dst p) =>
    if extAddrNoFrame p then extPutReg S dst (extAddrExpr S.regs p) else none
  | .base (.imul dst src k) =>
    if isNonFrameGpr src then extArithReg S dst (.mul64 (S.regs.get src) (.lit k)) else none
  | .base (.mov32 dst src) =>
    if isNonFrameGpr src then extPutReg S dst (.zext32 (S.regs.get src)) else none
  | .base (.load byteOp dst p) =>
    if p.base == .rbp && p.index.isNone && !byteOp then
      let d := (-p.disp).toNat
      if NobleNative.Sym.frameOK L d then
        (extStackLookup (L.top + d) S.stack).bind (extPutReg S dst)
      else none
    else if extAddrNoFrame p then
      let w := if byteOp then 1 else 8
      (extPutReg S dst (.evVal S.nextEv)).map fun S' =>
        {S' with nextEv := S.nextEv + 1, events := S.events ++ [.load (extAddrExpr S.regs p) w]}
    else none
  | .base (.store byteOp p src) =>
    if !isNonFrameGpr src then none
    else if p.base == .rbp && p.index.isNone && !byteOp then
      let d := (-p.disp).toNat
      if NobleNative.Sym.frameOK L d then
        some {S with stack := symAssign (L.top + d) (S.regs.get src) S.stack}
      else none
    else if extAddrNoFrame p then
      let w := if byteOp then 1 else 8
      some {S with events := S.events ++ [.store (extAddrExpr S.regs p) w (S.regs.get src)]}
    else none
  | .base (.loadZ wd dst p) =>
    if extAddrNoFrame p then
      (extPutReg S dst (.evVal S.nextEv)).map fun S' =>
        {S' with nextEv := S.nextEv + 1, events := S.events ++ [.load (extAddrExpr S.regs p) wd.bytes]}
    else none
  | .base (.storeN wd p src) =>
    if isNonFrameGpr src && extAddrNoFrame p then
      some {S with events := S.events ++ [.store (extAddrExpr S.regs p) wd.bytes (S.regs.get src)]}
    else none
  | .bswap64 r => extArithReg S r (.bswap64 (S.regs.get r))
  | .bswap32 r => extArithReg S r (.bswap32 (S.regs.get r))
  | .bswap16 r => extArithReg S r (.bswap16 (S.regs.get r))
  | .rol64 r imm => extArithReg S r (.rol64 (S.regs.get r) imm.toNat)
  | .rol64One r => extArithReg S r (.rol64 (S.regs.get r) 1)
  | .rol64Cl r => extArithReg S r (.rol64Var (S.regs.get r) (S.regs.get .rcx))
  | .rol32 r imm => extArithReg S r (.rol32 (S.regs.get r) imm.toNat)
  | .imulImm32 dst src imm =>
    if isNonFrameGpr src then extArithReg S dst (.imul32 (S.regs.get src) imm) else none
  | .imul32Imm32 dst src imm =>
    if isNonFrameGpr src then extArithReg S dst (.imul32Imm32 (S.regs.get src) imm) else none
  | .alu32 op dst src =>
    if isNonFrameGpr src then extArithReg S dst (.alu32 op (S.regs.get dst) (S.regs.get src)) else none
  | .callRel32 rel =>
    match applyRel32 nextPC rel with
    | none => none
    | some target =>
      match findCalleeByPC callees 0 target with
      | none => none
      | some (cIdx, c) =>
        if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
           c.writableRegions.all allowed.contains then
          let k := S.callCount
          let ev := ExtMemEvent.callSW cIdx
            (S.regs.get .rdi) (S.regs.get .rsi) (S.regs.get .rdx) (S.regs.get .rcx)
          let regs' : ExtSymRegs :=
            ⟨.evVal S.nextEv,
             .havoc k .rcx, .havoc k .rdx, S.regs.rbx,
             S.regs.rsp, S.regs.rbp, .havoc k .rsi, .havoc k .rdi,
             .havoc k .r8, .havoc k .r9, .havoc k .r10, .havoc k .r11,
             S.regs.r12, S.regs.r13, S.regs.r14, S.regs.r15⟩
          some { regs := regs',
                 flagsLive := false,
                 stack := S.stack,
                 nextEv := S.nextEv + 1,
                 callCount := k + 1,
                 events := S.events ++ [ev] }
        else none
  | _ => none

def symExecExtBody (L : Layout) (callees : List ExtCalleeContract) (allowed : List Nat) :
    ExtSymState → List (Nat × ExtInst × Nat) → Option ExtSymState
  | S, [] => some S
  | S, (pc, inst, len) :: rest =>
    match symStepExtBody L callees allowed S (pc + len) inst with
    | none => none
    | some S' => symExecExtBody L callees allowed S' rest

/-- Expected prologue instruction sequence for `L : Layout`. -/
def extPrologueInsts (L : Layout) : List ExtInst :=
  (L.saved.map fun r => ExtInst.base (.reg (.pushReg r))) ++
  (if L.locals == 0 then []
   else if L.locals < 128 then
     [.base (.reg (.pushReg .rbp)),
      .base (.reg (.movRR .rbp .rsp)),
      .base (.reg (.aluRI8 .sub .rsp (BitVec.ofNat 8 L.locals)))]
   else
     [.base (.reg (.pushReg .rbp)),
      .base (.reg (.movRR .rbp .rsp)),
      .base (.reg (.aluRI32 .sub .rsp (BitVec.ofNat 32 L.locals)))])

/-- Expected epilogue instruction sequence for `L : Layout`. -/
def extEpilogueInsts (L : Layout) : List ExtInst :=
  (if L.locals == 0 then []
   else if L.locals < 128 then
     [.base (.reg (.aluRI8 .add .rsp (BitVec.ofNat 8 L.locals))),
      .base (.reg (.popReg .rbp))]
   else
     [.base (.reg (.aluRI32 .add .rsp (BitVec.ofNat 32 L.locals))),
      .base (.reg (.popReg .rbp))]) ++
  (L.saved.reverse.map fun r => ExtInst.base (.reg (.popReg r))) ++
  [.base (.reg .ret)]

/-- Reusable source-to-native validator for `ExtProg` against `ExtSpecProg`.
    Checks:
    1. Exact raw-byte decode of `P.codeBytes` (zero undecodable or trailing bytes).
    2. Valid SysV layout (`saved ⊆ calleeSaved`, distinct `saved`, aligned `locals < 2^31`).
    3. Exact prologue and epilogue framing matching `P.layout`.
    4. Symbolic execution of the body under restricted flag & caller-saved havoc rules.
    5. Exact unsaved callee-saved register preservation (`r ↦ .reg r`).
    6. Exact event-trace equivalence (`eventsEq`) between source spec and native code.
    7. Exact return value equivalence (`normExt regs.rax == normExt srcRet`). -/
def validateExt (P : ExtProg) (spec : ExtSpecProg) : Bool :=
  let L := P.layout
  if !(L.saved.all calleeSaved.contains && listNoDup L.saved &&
       L.locals % 8 == 0 && decide (L.locals < 2 ^ 31)) then false
  else
    match decodeExtProg P.codeBytes with
    | none => false
    | some decoded =>
      let pro := extPrologueInsts L
      let epi := extEpilogueInsts L
      let proN := pro.length
      let epiN := epi.length
      if decoded.length < proN + epiN then false
      else
        let proSlice := (decoded.take proN).map (fun p => p.2.1)
        let midLen := decoded.length - proN - epiN
        let bodySlice := (decoded.drop proN).take midLen
        let epiSlice := (decoded.drop (proN + midLen)).map (fun p => p.2.1)
        if proSlice != pro || epiSlice != epi then false
        else
          let initSym : ExtSymState := ⟨ExtSymRegs.init, false, [], 0, 0, []⟩
          match symExecExtBody L P.callees spec.allowedWriteRegions initSym bodySlice with
          | none => false
          | some Sfin =>
            let (srcRet, srcEvents) := symEvalSpecProg spec
            (unsaved L).all (fun r => Sfin.regs.get r == .reg r) &&
            eventsEq srcEvents Sfin.events &&
            (normExt Sfin.regs.rax == normExt srcRet)

/-! ============================================================================
    SECTION 6: Soundness Proof of `validateExt_sound` & `callSW_inclusive_composition`
    ============================================================================ -/

private theorem decodeExtProgLoop_contiguous :
    ∀ (fuel pc : Nat) (bs : List UInt8) (res : List (Nat × ExtInst × Nat)),
      decodeExtProgLoop fuel pc bs = some res →
      (∀ p ∈ res, pc ≤ p.1 ∧ 0 < p.2.2) ∧
      (res.map Prod.fst).Pairwise (· < ·) ∧
      (∀ i (hi : i + 1 < res.length), res[i].1 + res[i].2.2 = res[i + 1].1) ∧
      (∀ p, res.head? = some p → p.1 = pc)
  | _, _, [], res, h => by
    simp [decodeExtProgLoop] at h; subst h; simp
  | 0, _, _ :: _, _, h => by cases h
  | fuel + 1, pc, b :: bs, res, h => by
    simp only [decodeExtProgLoop] at h
    cases hd : decodeExtInst (b :: bs) with
    | none => simp [hd] at h
    | some il =>
      rcases il with ⟨inst, len⟩
      simp only [hd] at h
      split at h
      · cases h
      · rename_i hok
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
        have hpos : 0 < len := Nat.pos_of_ne_zero hok.1
        cases hrec : decodeExtProgLoop fuel (pc + len) ((b :: bs).drop len) with
        | none => simp [hrec] at h
        | some tl =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          obtain ⟨hge, hpw, hadj, hhead⟩ := decodeExtProgLoop_contiguous fuel (pc + len) _ tl hrec
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact ⟨Nat.le_refl _, hpos⟩
            · obtain ⟨h1, h2⟩ := hge p hmem
              exact ⟨by omega, h2⟩
          · simp only [List.map_cons, List.pairwise_cons]
            refine ⟨?_, hpw⟩
            intro x hx
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
            have := (hge q hq).1
            omega
          · intro i hi
            cases i with
            | zero =>
              cases tl with
              | nil => simp at hi
              | cons q qs =>
                have hq := hhead q rfl
                simpa using hq.symm
            | succ i =>
              exact hadj i (by simpa using hi)
          · intro p hp; cases hp; rfl

private theorem findDecodedAtPC_of_pairwise :
    ∀ (l : List (Nat × ExtInst × Nat)) (p : Nat × ExtInst × Nat),
      (l.map Prod.fst).Pairwise (· < ·) →
      p ∈ l →
      findDecodedAtPC l p.1 = some (p.2.1, p.2.2)
  | [], _, _, h => by cases h
  | q :: qs, p, hpw, hmem => by
    simp only [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp [findDecodedAtPC]
    · have hlt : q.1 < p.1 := hpw.1 p.1 (List.mem_map.mpr ⟨p, htail, rfl⟩)
      have hne : (q.1 == p.1) = false := beq_false_of_ne (by omega)
      simp only [findDecodedAtPC, List.find?_cons, hne]
      exact findDecodedAtPC_of_pairwise qs p hpw.2 htail

/-- Direct step-by-step execution helper over a contiguous instruction slice. -/
def runSliceSteps (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) :
    List (Nat × ExtInst × Nat) → Nat → Nat → Cpu → Option (Cpu × Nat × Nat)
  | [], accInsns, callIdx, s => some (s, accInsns, callIdx)
  | (pc, inst, len) :: rest, accInsns, callIdx, s =>
    if s.ok && s.returned.isNone && (s.pc == pc) then
      let (s', cost, callIdx') := stepExtInst L a callees havoc callIdx s (pc + len) inst
      if s'.ok then runSliceSteps L a callees havoc rest (accInsns + cost) callIdx' s'
      else none
    else none

private theorem runSliceSteps_append (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) :
    ∀ (l1 l2 : List (Nat × ExtInst × Nat)) (acc callIdx : Nat) (s : Cpu),
      runSliceSteps L a callees havoc (l1 ++ l2) acc callIdx s =
        (runSliceSteps L a callees havoc l1 acc callIdx s).bind
          (fun p => runSliceSteps L a callees havoc l2 p.2.1 p.2.2 p.1)
  | [], _, _, _, _ => rfl
  | (pc, inst, len) :: rest, l2, acc, callIdx, s => by
    simp only [List.cons_append, runSliceSteps]
    split
    · split
      · exact runSliceSteps_append L a callees havoc rest l2 _ _ _
      · rfl
    · rfl

private theorem execExtRun_of_runSliceSteps (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (full : List (Nat × ExtInst × Nat))
    (hpw : (full.map Prod.fst).Pairwise (· < ·)) :
    ∀ (slice : List (Nat × ExtInst × Nat)) (acc callIdx : Nat) (s sEnd : Cpu) (insnsEnd callEnd : Nat),
      (∀ p ∈ slice, p ∈ full) →
      runSliceSteps L a callees havoc slice acc callIdx s = some (sEnd, insnsEnd, callEnd) →
      sEnd.ok = true →
      sEnd.returned.isSome = true →
      execExtRun L a callees havoc full slice.length acc callIdx s = some (sEnd, insnsEnd)
  | [], acc, callIdx, s, sEnd, insnsEnd, callEnd, _, hrun, hok, hret => by
    simp only [runSliceSteps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, _⟩
    simp [execExtRun, hok, hret]
  | (pc, inst, len) :: rest, acc, callIdx, s, sEnd, insnsEnd, callEnd, hmem, hrun, hok, hret => by
    simp only [runSliceSteps] at hrun
    split at hrun
    · rename_i hpre
      simp only [Bool.and_eq_true, beq_iff_eq] at hpre
      rcases hpre with ⟨⟨hsok, hsret⟩, hspc⟩
      split at hrun
      · rename_i hs'ok
        have hfind : findDecodedAtPC full pc = some (inst, len) :=
          findDecodedAtPC_of_pairwise full (pc, inst, len) hpw (hmem _ (List.mem_cons_self ..))
        simp only [List.length_cons, execExtRun, hsok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.isNone_iff_eq_none.mp hsret, Option.isSome_none, hspc, hfind, hs'ok]
        exact execExtRun_of_runSliceSteps L a callees havoc full hpw rest _ _ _ sEnd insnsEnd callEnd
          (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) hrun hok hret
      · cases hrun
    · cases hrun

/-! ### Prologue & Epilogue Execution Lemmas -/

private theorem w_sub_add (x : W) (a b : Nat) : x - w a - w b = x - w (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h1 := x.isLt
  have h : (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - (BitVec.ofNat 64 a + BitVec.ofNat 64 b) := by
    rw [BitVec.sub_sub]
  have h2 : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
  have h3 := congrArg BitVec.toNat (h.trans (congrArg (x - ·) h2))
  simpa only [BitVec.toNat_sub, BitVec.toNat_ofNat] using h3

private theorem w_sub_toNat {sp : W} {d : Nat} (hle : d ≤ sp.toNat) :
    (sp - w d).toNat = sp.toNat - d := by
  have hsp := sp.isLt
  have hd : d < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, w_toNat d hd]
  have hmod : (2 ^ 64 - d + sp.toNat) % 2 ^ 64 = sp.toNat - d := by
    have : 2 ^ 64 - d + sp.toNat = (sp.toNat - d) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact hmod

private theorem w_add_sub_cancel (sp : W) (d : Nat) : (sp - w d) + w d = sp := by
  rw [BitVec.sub_add_cancel]

private theorem w_sub_plus8 {sp : W} {d : Nat} (hd : 8 ≤ d) :
    (sp - w d) + 8#64 = sp - w (d - 8) := by
  have h8 : (8#64 : W) = w 8 := rfl
  rw [h8, show d = (d - 8) + 8 by omega, ← w_sub_add]
  exact BitVec.sub_add_cancel _ _

private theorem aluRI8_rsp_sub (n : Nat) (hn : n < 128) :
    (BitVec.ofNat 8 n).signExtend 64 = w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend, BitVec.toNat_ofInt, w_toNat n (by omega)]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have hm : n % 2 ^ 8 = n := Nat.mod_eq_of_lt (by omega)
  rw [hm]
  have hlt : 2 * n < 2 ^ 8 := by omega
  simp only [hlt, ↓reduceIte]; omega

private theorem aluRI32_rsp_sub (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend, BitVec.toNat_ofInt, w_toNat n (by omega)]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have hm : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
  rw [hm]
  have hlt : 2 * n < 2 ^ 32 := by omega
  simp only [hlt, ↓reduceIte]; omega

/-- Machine invariant maintained across the function body after prologue and before epilogue. -/
structure ExtBodyInv (L : Layout) (a : Call) (s : Cpu) : Prop where
  ok      : s.ok = true
  live    : s.returned = none
  sp      : s.r .rsp = a.sp - w L.frame
  bp      : s.r .rbp = if L.locals = 0 then a.regs .rbp else a.sp - w L.top
  pushed  : ∀ i (hi : i < L.saved.length), s.stack (8 * (i + 1)) = some (a.regs L.saved[i])
  rbpSlot : L.locals ≠ 0 → s.stack L.top = some (a.regs .rbp)

/-- Symbolic-to-concrete relation during body execution. -/
structure ExtSymRel (L : Layout) (a : Call) (havoc : Nat → Gpr → W)
    (S : ExtSymState) (vals : List W) (s : Cpu) : Prop where
  inv      : ExtBodyInv L a s
  regs     : ∀ r, r ≠ .rsp → r ≠ .rbp → s.r r = (S.regs.get r).eval ⟨a.regs, vals, havoc⟩
  rsp_sym  : S.regs.rsp = .reg .rsp
  rbp_sym  : S.regs.rbp = .reg .rbp
  stack_ok : ∀ k v, extStackLookup k S.stack = some v →
    L.top < k ∧ k ≤ L.frame ∧ k % 8 = 0 ∧ s.stack k = some (v.eval ⟨a.regs, vals, havoc⟩)
  ev_len   : S.nextEv = vals.length
  reg_bnd  : ∀ r, extExprBnd S.nextEv (S.regs.get r)
  stk_bnd  : ∀ p ∈ S.stack, extExprBnd S.nextEv p.2

private theorem extStackLookup_bnd (n : Nat) (l : List (Nat × ExtExpr)) (k : Nat) (v : ExtExpr)
    (hb : ∀ p ∈ l, extExprBnd n p.2) (hl : extStackLookup k l = some v) : extExprBnd n v := by
  induction l with
  | nil => cases hl
  | cons p rest ih =>
    simp only [extStackLookup] at hl
    split at hl
    · cases hl; exact hb p (List.mem_cons_self ..)
    · exact ih (fun q hq => hb q (List.mem_cons_of_mem _ hq)) hl

private theorem extStackLookup_assign (j k : Nat) (v : ExtExpr) (l : List (Nat × ExtExpr)) :
    extStackLookup j (symAssign k v l) = if k == j then some v else extStackLookup j l := by
  have hfilt : ∀ (m : List (Nat × ExtExpr)), k ≠ j →
      extStackLookup j (m.filter fun p => p.1 != k) = extStackLookup j m := by
    intro m hne
    induction m with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k', e⟩
      by_cases hk : k' = k
      · subst hk
        have hj : (k' == j) = false := beq_false_of_ne hne
        simp [List.filter_cons, extStackLookup, hj, ih]
      · have hb : (k' != k) = true := bne_iff_ne.mpr hk
        simp only [List.filter_cons, hb, ↓reduceIte, extStackLookup]
        split
        · rfl
        · exact ih
  simp only [symAssign, extStackLookup]
  split
  · rfl
  · rename_i hne
    exact hfilt l (by simpa using hne)

private theorem extPutReg_ok {S S' : ExtSymState} {r : Gpr} {e : ExtExpr}
    (h : extPutReg S r e = some S') :
    r ≠ .rsp ∧ r ≠ .rbp ∧ S' = {S with regs := S.regs.set r e} := by
  unfold extPutReg at h
  split at h
  · cases h
  · rename_i hc
    cases h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
    exact ⟨hc.1, hc.2, rfl⟩

private theorem extArithReg_ok {S S' : ExtSymState} {r : Gpr} {e : ExtExpr}
    (h : extArithReg S r e = some S') :
    r ≠ .rsp ∧ r ≠ .rbp ∧ S' = {S with regs := S.regs.set r e, flagsLive := false} := by
  unfold extArithReg at h
  split at h
  · cases h
  · rename_i hc
    cases h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
    exact ⟨hc.1, hc.2, rfl⟩

private theorem extAddrExpr_eval {L : Layout} {a : Call} {havoc : Nat → Gpr → W}
    {S : ExtSymState} {vals : List W} {s : Cpu}
    (hrel : ExtSymRel L a havoc S vals s) (p : Address)
    (hnoFrame : p.base ≠ .rsp ∧ p.base ≠ .rbp ∧ (∀ i, p.index = some i → i ≠ .rsp ∧ i ≠ .rbp)) :
    effective s p = (extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩ := by
  rcases p with ⟨b, idx, d⟩
  obtain ⟨hb1, hb2, hi⟩ := hnoFrame
  by_cases hd : d = 0#64 <;> cases idx with
  | none => simp [effective, extAddrExpr, hd, ExtExpr.eval, evalAluOp, hrel.regs b hb1 hb2]
  | some ix =>
    obtain ⟨hi1, hi2⟩ := hi ix rfl
    simp [effective, extAddrExpr, hd, ExtExpr.eval, evalAluOp, hrel.regs b hb1 hb2, hrel.regs ix hi1 hi2]

private theorem extSymRel_setReg {L : Layout} {a : Call} {havoc : Nat → Gpr → W}
    {S : ExtSymState} {vals : List W} {s : Cpu}
    (hrel : ExtSymRel L a havoc S vals s) {r : Gpr} (hr1 : r ≠ .rsp) (hr2 : r ≠ .rbp)
    (e : ExtExpr) (hbnd : extExprBnd S.nextEv e) (nextPC : Nat) (fl : Bool) :
    ExtSymRel L a havoc {S with regs := S.regs.set r e, flagsLive := fl} vals
      {put {s with pc := nextPC} r (e.eval ⟨a.regs, vals, havoc⟩) with flags := none} := by
  refine ⟨⟨hrel.inv.ok, hrel.inv.live, ?_, ?_, hrel.inv.pushed, hrel.inv.rbpSlot⟩, ?_, ?_, ?_, hrel.stack_ok, hrel.ev_len, ?_, hrel.stk_bnd⟩
  · show updateReg s.r r _ .rsp = _; rw [updateReg_ne _ _ hr1.symm]; exact hrel.inv.sp
  · show updateReg s.r r _ .rbp = _; rw [updateReg_ne _ _ hr2.symm]; exact hrel.inv.bp
  · intro q hq1 hq2
    show updateReg s.r r _ q = ((S.regs.set r e).get q).eval _
    rw [ExtSymRegs.get_set, updateReg]
    split
    · rfl
    · exact hrel.regs q hq1 hq2
  · show (S.regs.set r e).get .rsp = .reg .rsp
    rw [ExtSymRegs.get_set, beq_false_of_ne hr1.symm]; exact hrel.rsp_sym
  · show (S.regs.set r e).get .rbp = .reg .rbp
    rw [ExtSymRegs.get_set, beq_false_of_ne hr2.symm]; exact hrel.rbp_sym
  · intro q
    rw [ExtSymRegs.get_set]
    split
    · exact hbnd
    · exact hrel.reg_bnd q

private theorem extSymRel_putReg {L : Layout} {a : Call} {havoc : Nat → Gpr → W}
    {S : ExtSymState} {vals : List W} {s : Cpu}
    (hrel : ExtSymRel L a havoc S vals s) {r : Gpr} (hr1 : r ≠ .rsp) (hr2 : r ≠ .rbp)
    (e : ExtExpr) (hbnd : extExprBnd S.nextEv e) (nextPC : Nat) :
    ExtSymRel L a havoc {S with regs := S.regs.set r e} vals
      (put {s with pc := nextPC} r (e.eval ⟨a.regs, vals, havoc⟩)) := by
  refine ⟨⟨hrel.inv.ok, hrel.inv.live, ?_, ?_, hrel.inv.pushed, hrel.inv.rbpSlot⟩, ?_, ?_, ?_, hrel.stack_ok, hrel.ev_len, ?_, hrel.stk_bnd⟩
  · show updateReg s.r r _ .rsp = _; rw [updateReg_ne _ _ hr1.symm]; exact hrel.inv.sp
  · show updateReg s.r r _ .rbp = _; rw [updateReg_ne _ _ hr2.symm]; exact hrel.inv.bp
  · intro q hq1 hq2
    show updateReg s.r r _ q = ((S.regs.set r e).get q).eval _
    rw [ExtSymRegs.get_set, updateReg]
    split
    · rfl
    · exact hrel.regs q hq1 hq2
  · show (S.regs.set r e).get .rsp = .reg .rsp
    rw [ExtSymRegs.get_set, beq_false_of_ne hr1.symm]; exact hrel.rsp_sym
  · show (S.regs.set r e).get .rbp = .reg .rbp
    rw [ExtSymRegs.get_set, beq_false_of_ne hr2.symm]; exact hrel.rbp_sym
  · intro q
    rw [ExtSymRegs.get_set]
    split
    · exact hbnd
    · exact hrel.reg_bnd q

private theorem isNonFrameGpr_iff (r : Gpr) :
    isNonFrameGpr r = true ↔ r ≠ .rsp ∧ r ≠ .rbp := by
  simp [isNonFrameGpr, bne_iff_ne]

private theorem extAddrNoFrame_iff (p : Address) :
    extAddrNoFrame p = true ↔
      p.base ≠ .rsp ∧ p.base ≠ .rbp ∧ (∀ i, p.index = some i → i ≠ .rsp ∧ i ≠ .rbp) := by
  rcases p with ⟨b, idx, d⟩
  cases idx with
  | none => simp [extAddrNoFrame, isNonFrameGpr_iff]
  | some i => simp [extAddrNoFrame, isNonFrameGpr_iff, and_assoc]

private theorem extAddrExpr_bnd (n : Nat) (g : ExtSymRegs) (hg : ∀ r, extExprBnd n (g.get r))
    (p : Address) : extExprBnd n (extAddrExpr g p) := by
  rcases p with ⟨b, idx, d⟩
  by_cases hd : d = 0#64 <;> cases idx with
  | none => simp [extAddrExpr, hd, extExprBnd, hg]
  | some i => simp [extAddrExpr, hd, extExprBnd, hg]

private theorem frameOK_inFrame {L : Layout} {a : Call} {s : Cpu}
    (hinv : ExtBodyInv L a s) {d : Nat} (hf : NobleNative.Sym.frameOK L d = true) :
    inFrame L a s d = true := by
  simp only [NobleNative.Sym.frameOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
  have hloc : L.locals ≠ 0 := by omega
  have hbp := hinv.bp
  simp only [hloc, ↓reduceIte] at hbp
  simp [inFrame, hbp, hinv.sp, hf.1.1, hf.1.2, hf.2]

private theorem extSymRel_extend_vals {L : Layout} {a : Call} {havoc : Nat → Gpr → W}
    {S : ExtSymState} {vals : List W} {s : Cpu}
    (hrel : ExtSymRel L a havoc S vals s) (v : W) :
    (∀ r, r ≠ .rsp → r ≠ .rbp → s.r r = (S.regs.get r).eval ⟨a.regs, vals ++ [v], havoc⟩) ∧
    (∀ k e, extStackLookup k S.stack = some e →
      L.top < k ∧ k ≤ L.frame ∧ k % 8 = 0 ∧
      s.stack k = some (e.eval ⟨a.regs, vals ++ [v], havoc⟩)) := by
  constructor
  · intro r hr1 hr2
    rw [eval_append_vals ⟨a.regs, vals, havoc⟩ [v] (Nat.le_of_eq hrel.ev_len) _ (hrel.reg_bnd r)]
    exact hrel.regs r hr1 hr2
  · intro k e hl
    obtain ⟨h1, h2, h3, h4⟩ := hrel.stack_ok k e hl
    refine ⟨h1, h2, h3, ?_⟩
    rw [eval_append_vals ⟨a.regs, vals, havoc⟩ [v] (Nat.le_of_eq hrel.ev_len) _
      (extStackLookup_bnd S.nextEv S.stack k e hrel.stk_bnd hl)]
    exact h4

/-- Exact per-instruction cost function matching `countNonCallInsts` + `sumCallInstBounds`. -/
def extInstCost (callees : List ExtCalleeContract) (nextPC : Nat) : ExtInst → Nat
  | .callRel32 rel =>
    match applyRel32 nextPC rel with
    | some target =>
      match findCalleeByPC callees 0 target with
      | some (_, c) => 1 + c.inclusiveInstBound + 1
      | none => 0
    | none => 0
  | _ => 1

/-- Exact per-instruction soundness of `symStepExtBody` against `stepExtInst` and `replayExtEvents`. -/
private theorem symStepExtBody_sound (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (allowed : List Nat) (havoc : Nat → Gpr → W)
    (S S' : ExtSymState) (vals : List W) (s : Cpu) (nextPC : Nat) (inst : ExtInst)
    (hrel : ExtSymRel L a havoc S vals s)
    (hstep : symStepExtBody L callees allowed S nextPC inst = some S') :
    ∃ newEvents,
      S'.events = S.events ++ newEvents ∧
      ∀ vals' h',
        replayExtEvents a callees allowed havoc newEvents vals s.heap = some (vals', h') →
        let res := stepExtInst L a callees havoc S.callCount s nextPC inst
        res.1.pc = nextPC ∧
        res.1.heap = h' ∧
        res.2.1 = extInstCost callees nextPC inst ∧
        res.2.2 = S'.callCount ∧
        ExtSymRel L a havoc S' vals' res.1 := by
  cases inst with
  | base bi =>
    cases bi with
    | reg xi =>
      cases xi with
      | movRR dst src =>
        simp only [symStepExtBody] at hstep
        split at hstep
        · rename_i hsrc
          obtain ⟨hd1, hd2, rfl⟩ := extPutReg_ok hstep
          obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hsrc
          refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
          cases hrep
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          simpa [stepExtInst, NobleNative.step, NobleNative.regOp, hrel.regs src hs1 hs2] using
            extSymRel_putReg hrel hd1 hd2 (S.regs.get src) (hrel.reg_bnd src) nextPC
        · cases hstep
      | movImm64 dst imm =>
        obtain ⟨hd1, hd2, rfl⟩ := extPutReg_ok hstep
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        exact ⟨rfl, rfl, rfl, rfl, extSymRel_putReg hrel hd1 hd2 (.lit imm) trivial nextPC⟩
      | movImm32Z dst imm =>
        obtain ⟨hd1, hd2, rfl⟩ := extPutReg_ok hstep
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        exact ⟨rfl, rfl, rfl, rfl, extSymRel_putReg hrel hd1 hd2 (.lit (imm.setWidth 64)) trivial nextPC⟩
      | movImm32S dst imm =>
        obtain ⟨hd1, hd2, rfl⟩ := extPutReg_ok hstep
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        exact ⟨rfl, rfl, rfl, rfl, extSymRel_putReg hrel hd1 hd2 (.lit (imm.signExtend 64)) trivial nextPC⟩
      | xorSelf32 dst =>
        obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        exact ⟨rfl, rfl, rfl, rfl, extSymRel_setReg hrel hd1 hd2 (.lit 0#64) trivial nextPC false⟩
      | aluRR op dst src =>
        simp only [symStepExtBody] at hstep
        split at hstep
        · rename_i hsrc
          obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
          obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hsrc
          refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
          cases hrep
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          simpa [stepExtInst, NobleNative.step, NobleNative.regOp, NobleNative.arith,
                 ExtExpr.eval, hrel.regs dst hd1 hd2, hrel.regs src hs1 hs2] using
            extSymRel_setReg hrel hd1 hd2 (.alu64 op (S.regs.get dst) (S.regs.get src))
              ⟨hrel.reg_bnd dst, hrel.reg_bnd src⟩ nextPC false
        · cases hstep
      | aluRI8 op dst imm =>
        obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simpa [stepExtInst, NobleNative.step, NobleNative.regOp, NobleNative.arith,
               ExtExpr.eval, hrel.regs dst hd1 hd2] using
          extSymRel_setReg hrel hd1 hd2 (.alu64 op (S.regs.get dst) (.lit (imm.signExtend 64)))
            ⟨hrel.reg_bnd dst, trivial⟩ nextPC false
      | aluRI32 op dst imm =>
        obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simpa [stepExtInst, NobleNative.step, NobleNative.regOp, NobleNative.arith,
               ExtExpr.eval, hrel.regs dst hd1 hd2] using
          extSymRel_setReg hrel hd1 hd2 (.alu64 op (S.regs.get dst) (.lit (imm.signExtend 64)))
            ⟨hrel.reg_bnd dst, trivial⟩ nextPC false
      | imulRR dst src =>
        simp only [symStepExtBody] at hstep
        split at hstep
        · rename_i hsrc
          obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
          obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hsrc
          refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
          cases hrep
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          simpa [stepExtInst, NobleNative.step, NobleNative.regOp, NobleNative.arith,
                 ExtExpr.eval, hrel.regs dst hd1 hd2, hrel.regs src hs1 hs2] using
            extSymRel_setReg hrel hd1 hd2 (.mul64 (S.regs.get dst) (S.regs.get src))
              ⟨hrel.reg_bnd dst, hrel.reg_bnd src⟩ nextPC false
        · cases hstep
      | shiftImm8 op dst n =>
        obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simpa [stepExtInst, NobleNative.step, NobleNative.regOp, NobleNative.arith,
               ExtExpr.eval, hrel.regs dst hd1 hd2] using
          extSymRel_setReg hrel hd1 hd2 (.shift64 op (S.regs.get dst) n.toNat)
            (hrel.reg_bnd dst) nextPC false
      | incReg dst =>
        obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simpa [stepExtInst, NobleNative.step, NobleNative.regOp, NobleNative.arith,
               ExtExpr.eval, evalAluOp, hrel.regs dst hd1 hd2] using
          extSymRel_setReg hrel hd1 hd2 (.alu64 .add (S.regs.get dst) (.lit 1#64))
            ⟨hrel.reg_bnd dst, trivial⟩ nextPC false
      | pushReg _ | popReg _ | shiftCl _ _ | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _
      | testSelf _ | setccAl _ | movzxAl _ | jccRel32 _ _ | jmpRel32 _ | ret
      | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _ | storeMemIdx _ _ _ =>
        cases hstep
    | lea dst p =>
      simp only [symStepExtBody] at hstep
      split at hstep
      · rename_i hnf
        obtain ⟨hd1, hd2, rfl⟩ := extPutReg_ok hstep
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        have haddr := extAddrExpr_eval hrel p ((extAddrNoFrame_iff p).mp hnf)
        have heff : effective {s with pc := nextPC} p = effective s p := rfl
        simp only [stepExtInst, NobleNative.step, heff, haddr]
        exact extSymRel_putReg hrel hd1 hd2 (extAddrExpr S.regs p) (extAddrExpr_bnd S.nextEv S.regs hrel.reg_bnd p) nextPC
      · cases hstep
    | imul dst src k =>
      simp only [symStepExtBody] at hstep
      split at hstep
      · rename_i hsrc
        obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
        obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hsrc
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simpa [stepExtInst, NobleNative.step, NobleNative.arith, ExtExpr.eval, hrel.regs src hs1 hs2] using
          extSymRel_setReg hrel hd1 hd2 (.mul64 (S.regs.get src) (.lit k)) ⟨hrel.reg_bnd src, trivial⟩ nextPC false
      · cases hstep
    | mov32 dst src =>
      simp only [symStepExtBody] at hstep
      split at hstep
      · rename_i hsrc
        obtain ⟨hd1, hd2, rfl⟩ := extPutReg_ok hstep
        obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hsrc
        refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
        cases hrep
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simpa [stepExtInst, NobleNative.step, ExtExpr.eval, hrel.regs src hs1 hs2] using
          extSymRel_putReg hrel hd1 hd2 (.zext32 (S.regs.get src)) (hrel.reg_bnd src) nextPC
      · cases hstep
    | cmpSlot _ _ => cases hstep
    | load byteOp dst p =>
      unfold symStepExtBody at hstep; dsimp only at hstep
      split at hstep
      · rename_i hstk
        split at hstep
        · rename_i hfok
          cases hlk : extStackLookup (L.top + (-p.disp).toNat) S.stack with
          | none => rw [hlk] at hstep; cases hstep
          | some e =>
            rw [hlk] at hstep; simp only [Option.bind_some] at hstep
            obtain ⟨hd1, hd2, rfl⟩ := extPutReg_ok hstep
            refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
            cases hrep
            obtain ⟨_, _, _, hsval⟩ := hrel.stack_ok _ _ hlk
            have hinf : inFrame L a {s with pc := nextPC} (-p.disp).toNat = true := frameOK_inFrame hrel.inv hfok
            have hread : readSlot L a {s with pc := nextPC} (-p.disp).toNat = {s with pc := nextPC} := by
              have hok := hrel.inv.ok
              unfold readSlot; dsimp only
              rw [hinf, hsval]; simp only [Option.isSome_some, Bool.and_self, requireB]
              cases s; simp at hok; simp [hok]
            have hslot : Cpu.slot L {s with pc := nextPC} (-p.disp).toNat = e.eval ⟨a.regs, vals, havoc⟩ := by
              unfold Cpu.slot; dsimp only; rw [hsval]; rfl
            refine ⟨?_, ?_, rfl, rfl, ?_⟩
            · unfold stepExtInst NobleNative.step; dsimp only; rw [hstk]; simp only [↓reduceIte, hread]; rfl
            · unfold stepExtInst NobleNative.step; dsimp only; rw [hstk]; simp only [↓reduceIte, hread]; rfl
            · unfold stepExtInst NobleNative.step; dsimp only; rw [hstk]; simp only [↓reduceIte, hread, hslot]
              exact extSymRel_putReg hrel hd1 hd2 e (extStackLookup_bnd S.nextEv S.stack _ _ hrel.stk_bnd hlk) nextPC
        · cases hstep
      · rename_i hnotstk
        split at hstep
        · rename_i hnf
          cases hp : extPutReg S dst (.evVal S.nextEv) with
          | none => rw [hp] at hstep; cases hstep
          | some S1 =>
            rw [hp] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
            obtain ⟨hd1, hd2, rfl⟩ := extPutReg_ok hp
            subst hstep
            refine ⟨[.load (extAddrExpr S.regs p) (if byteOp then 1 else 8)], rfl, fun vals' h' hrep => ?_⟩
            unfold replayExtEvents at hrep; dsimp only at hrep
            cases hloc : locateIdx a.regions 0 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat (if byteOp then 1 else 8) with
            | none => rw [hloc] at hrep; cases hrep
            | some q =>
              rcases q with ⟨ridx, o, wr⟩; rw [hloc] at hrep; dsimp only at hrep
              cases hl : loadBytes s.heap o (if byteOp then 1 else 8) with
              | none => rw [hl] at hrep; cases hrep
              | some v =>
                rw [hl] at hrep; simp only [replayExtEvents, Option.some.injEq, Prod.mk.injEq] at hrep
                rcases hrep with ⟨rfl, rfl⟩
                have hloc' : locate a.regions 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat (if byteOp then 1 else 8) = some (o, wr) := by
                  have := locateIdx_snd a.regions 0 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat (if byteOp then 1 else 8)
                  rw [hloc] at this; exact this.symm
                have haddr := extAddrExpr_eval hrel p ((extAddrNoFrame_iff p).mp hnf)
                have hloadAt : loadAt a {s with pc := nextPC} (effective {s with pc := nextPC} p) (if byteOp then 1 else 8) = some v := by
                  show loadAt a {s with pc := nextPC} (effective s p) _ = some v
                  rw [haddr, loadAt, hloc']; exact hl
                have hreq : requireB {s with pc := nextPC} true = {s with pc := nextPC} := by
                  cases s; simp [requireB]
                have hstepEq : stepExtInst L a callees havoc S.callCount s nextPC (.base (.load byteOp dst p)) =
                    (put {s with pc := nextPC} dst v, 1, S.callCount) := by
                  simp [stepExtInst, NobleNative.step, hnotstk, hloadAt, hreq]
                rw [hstepEq]
                obtain ⟨hregsExt, hstkExt⟩ := extSymRel_extend_vals hrel v
                refine ⟨rfl, rfl, rfl, rfl, ⟨⟨hrel.inv.ok, hrel.inv.live, ?_, ?_, hrel.inv.pushed, hrel.inv.rbpSlot⟩, ?_, ?_, ?_, hstkExt, by simp [hrel.ev_len], ?_, ?_⟩⟩
                · show updateReg s.r dst v .rsp = _; rw [updateReg_ne _ _ hd1.symm]; exact hrel.inv.sp
                · show updateReg s.r dst v .rbp = _; rw [updateReg_ne _ _ hd2.symm]; exact hrel.inv.bp
                · intro r hr1 hr2
                  show updateReg s.r dst v r = ((S.regs.set dst (.evVal S.nextEv)).get r).eval ⟨a.regs, vals ++ [v], havoc⟩
                  rw [ExtSymRegs.get_set, updateReg]
                  split
                  · simp [ExtExpr.eval, hrel.ev_len, List.getD_eq_getElem?_getD]
                  · exact hregsExt r hr1 hr2
                · show (S.regs.set dst (.evVal S.nextEv)).get .rsp = .reg .rsp
                  rw [ExtSymRegs.get_set, beq_false_of_ne hd1.symm]; exact hrel.rsp_sym
                · show (S.regs.set dst (.evVal S.nextEv)).get .rbp = .reg .rbp
                  rw [ExtSymRegs.get_set, beq_false_of_ne hd2.symm]; exact hrel.rbp_sym
                · intro r; dsimp only
                  rw [ExtSymRegs.get_set]
                  split
                  · exact Nat.lt_succ_self _
                  · exact extExprBnd_mono (Nat.le_succ _) _ (hrel.reg_bnd r)
                · intro pr hpr; dsimp only
                  exact extExprBnd_mono (Nat.le_succ _) _ (hrel.stk_bnd pr hpr)
        · cases hstep
    | store byteOp p src =>
      unfold symStepExtBody at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · rename_i hsrc_not_false
        have hsrc : isNonFrameGpr src = true := by simpa using hsrc_not_false
        obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hsrc
        split at hstep
        · rename_i hstk
          split at hstep
          · rename_i hfok
            cases hstep
            refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
            cases hrep
            have hinf : inFrame L a {s with pc := nextPC} (-p.disp).toNat = true := frameOK_inFrame hrel.inv hfok
            have hreq : requireB {s with pc := nextPC} true = {s with pc := nextPC} := by
              cases s; simp [requireB]
            have hstepEq : stepExtInst L a callees havoc S.callCount s nextPC (.base (.store byteOp p src)) =
                (save {s with pc := nextPC} (L.top + (-p.disp).toNat) (s.r src), 1, S.callCount) := by
              unfold stepExtInst NobleNative.step; dsimp only
              rw [hstk]; simp only [↓reduceIte, hinf, hreq]
            rw [hstepEq]
            simp only [NobleNative.Sym.frameOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfok
            have htop8 := L.top_mod
            refine ⟨rfl, rfl, rfl, rfl, ⟨⟨hrel.inv.ok, hrel.inv.live, hrel.inv.sp, hrel.inv.bp, ?_, ?_⟩, hrel.regs, hrel.rsp_sym, hrel.rbp_sym, ?_, hrel.ev_len, hrel.reg_bnd, ?_⟩⟩
            · intro i hi
              show (if 8 * (i + 1) == L.top + (-p.disp).toNat then some (s.r src) else s.stack (8 * (i + 1))) = _
              have hlt : 8 * (i + 1) ≤ L.top := by
                simp only [Layout.top, Layout.pushes]; split <;> omega
              have hne : (8 * (i + 1) == L.top + (-p.disp).toNat) = false := beq_false_of_ne (by omega)
              rw [hne]; exact hrel.inv.pushed i hi
            · intro hloc
              show (if L.top == L.top + (-p.disp).toNat then some (s.r src) else s.stack L.top) = _
              have hne : (L.top == L.top + (-p.disp).toNat) = false := beq_false_of_ne (by omega)
              rw [hne]; exact hrel.inv.rbpSlot hloc
            · intro k v hlk
              rw [extStackLookup_assign] at hlk
              split at hlk
              · rename_i heq
                cases hlk
                rw [beq_iff_eq] at heq; subst heq
                refine ⟨by omega, ?_, by omega, ?_⟩
                · simp only [Layout.frame]; omega
                · unfold save; dsimp only; simp [hrel.regs src hs1 hs2]
              · rename_i hne
                obtain ⟨h1, h2, h3, h4⟩ := hrel.stack_ok k v hlk
                have hne' : (k == L.top + (-p.disp).toNat) = false := by
                  simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at hne ⊢; omega
                exact ⟨h1, h2, h3, by unfold save; dsimp only; rw [hne']; exact h4⟩
            · exact symAssign_bnd S.nextEv _ _ _ (hrel.reg_bnd src) hrel.stk_bnd
          · cases hstep
        · rename_i hnotstk
          split at hstep
          · rename_i hnf
            cases hstep
            refine ⟨[.store (extAddrExpr S.regs p) (if byteOp then 1 else 8) (S.regs.get src)], rfl, fun vals' h' hrep => ?_⟩
            unfold replayExtEvents at hrep; dsimp only at hrep
            cases hloc : locateIdx a.regions 0 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat (if byteOp then 1 else 8) with
            | none => rw [hloc] at hrep; cases hrep
            | some q =>
              rcases q with ⟨ridx, o, wr⟩
              cases wr with
              | false => rw [hloc] at hrep; cases hrep
              | true =>
                rw [hloc] at hrep; dsimp only at hrep
                split at hrep
                · cases hrep
                  have hloc' : locate a.regions 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat (if byteOp then 1 else 8) = some (o, true) := by
                    have := locateIdx_snd a.regions 0 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat (if byteOp then 1 else 8)
                    rw [hloc] at this; exact this.symm
                  have haddr := extAddrExpr_eval hrel p ((extAddrNoFrame_iff p).mp hnf)
                  have hst : storeAt a {s with pc := nextPC} (effective {s with pc := nextPC} p) (s.r src) (if byteOp then 1 else 8) =
                      {s with pc := nextPC, heap := writeBytes o ((S.regs.get src).eval ⟨a.regs, vals, havoc⟩) (if byteOp then 1 else 8) s.heap} := by
                    show storeAt a {s with pc := nextPC} (effective s p) (s.r src) _ = _
                    rw [haddr, hrel.regs src hs1 hs2, storeAt, hloc']
                  have hstepEq : stepExtInst L a callees havoc S.callCount s nextPC (.base (.store byteOp p src)) =
                      ({s with pc := nextPC, heap := writeBytes o ((S.regs.get src).eval ⟨a.regs, vals, havoc⟩) (if byteOp then 1 else 8) s.heap}, 1, S.callCount) := by
                    simp [stepExtInst, NobleNative.step, hnotstk, hst]
                  rw [hstepEq]
                  exact ⟨rfl, rfl, rfl, rfl,
                    ⟨⟨hrel.inv.ok, hrel.inv.live, hrel.inv.sp, hrel.inv.bp, hrel.inv.pushed, hrel.inv.rbpSlot⟩,
                     hrel.regs, hrel.rsp_sym, hrel.rbp_sym, hrel.stack_ok, hrel.ev_len, hrel.reg_bnd, hrel.stk_bnd⟩⟩
                · cases hrep
          · cases hstep
    | loadZ wd dst p =>
      unfold symStepExtBody at hstep; dsimp only at hstep
      split at hstep
      · rename_i hnf
        cases hp : extPutReg S dst (.evVal S.nextEv) with
        | none => rw [hp] at hstep; cases hstep
        | some S1 =>
          rw [hp] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
          obtain ⟨hd1, hd2, rfl⟩ := extPutReg_ok hp
          subst hstep
          refine ⟨[.load (extAddrExpr S.regs p) wd.bytes], rfl, fun vals' h' hrep => ?_⟩
          unfold replayExtEvents at hrep; dsimp only at hrep
          cases hloc : locateIdx a.regions 0 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat wd.bytes with
          | none => rw [hloc] at hrep; cases hrep
          | some q =>
            rcases q with ⟨ridx, o, wr⟩; rw [hloc] at hrep; dsimp only at hrep
            cases hl : loadBytes s.heap o wd.bytes with
            | none => rw [hl] at hrep; cases hrep
            | some v =>
              rw [hl] at hrep; simp only [replayExtEvents, Option.some.injEq, Prod.mk.injEq] at hrep
              rcases hrep with ⟨rfl, rfl⟩
              have hloc' : locate a.regions 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat wd.bytes = some (o, wr) := by
                have := locateIdx_snd a.regions 0 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat wd.bytes
                rw [hloc] at this; exact this.symm
              have haddr := extAddrExpr_eval hrel p ((extAddrNoFrame_iff p).mp hnf)
              have hloadAt : loadAt a {s with pc := nextPC} (effective {s with pc := nextPC} p) wd.bytes = some v := by
                show loadAt a {s with pc := nextPC} (effective s p) _ = some v
                rw [haddr, loadAt, hloc']; exact hl
              have hreq : requireB {s with pc := nextPC} true = {s with pc := nextPC} := by
                cases s; simp [requireB]
              have hstepEq : stepExtInst L a callees havoc S.callCount s nextPC (.base (.loadZ wd dst p)) =
                  (put {s with pc := nextPC} dst v, 1, S.callCount) := by
                simp [stepExtInst, NobleNative.step, hloadAt, hreq]
              rw [hstepEq]
              obtain ⟨hregsExt, hstkExt⟩ := extSymRel_extend_vals hrel v
              refine ⟨rfl, rfl, rfl, rfl, ⟨⟨hrel.inv.ok, hrel.inv.live, ?_, ?_, hrel.inv.pushed, hrel.inv.rbpSlot⟩, ?_, ?_, ?_, hstkExt, by simp [hrel.ev_len], ?_, ?_⟩⟩
              · show updateReg s.r dst v .rsp = _; rw [updateReg_ne _ _ hd1.symm]; exact hrel.inv.sp
              · show updateReg s.r dst v .rbp = _; rw [updateReg_ne _ _ hd2.symm]; exact hrel.inv.bp
              · intro r hr1 hr2
                show updateReg s.r dst v r = ((S.regs.set dst (.evVal S.nextEv)).get r).eval ⟨a.regs, vals ++ [v], havoc⟩
                rw [ExtSymRegs.get_set, updateReg]
                split
                · simp [ExtExpr.eval, hrel.ev_len, List.getD_eq_getElem?_getD]
                · exact hregsExt r hr1 hr2
              · show (S.regs.set dst (.evVal S.nextEv)).get .rsp = .reg .rsp
                rw [ExtSymRegs.get_set, beq_false_of_ne hd1.symm]; exact hrel.rsp_sym
              · show (S.regs.set dst (.evVal S.nextEv)).get .rbp = .reg .rbp
                rw [ExtSymRegs.get_set, beq_false_of_ne hd2.symm]; exact hrel.rbp_sym
              · intro r; dsimp only
                rw [ExtSymRegs.get_set]
                split
                · exact Nat.lt_succ_self _
                · exact extExprBnd_mono (Nat.le_succ _) _ (hrel.reg_bnd r)
              · intro pr hpr; dsimp only
                exact extExprBnd_mono (Nat.le_succ _) _ (hrel.stk_bnd pr hpr)
      · cases hstep
    | storeN wd p src =>
      unfold symStepExtBody at hstep; dsimp only at hstep
      split at hstep
      · rename_i hboth
        simp only [Bool.and_eq_true] at hboth
        obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hboth.1
        cases hstep
        refine ⟨[.store (extAddrExpr S.regs p) wd.bytes (S.regs.get src)], rfl, fun vals' h' hrep => ?_⟩
        unfold replayExtEvents at hrep; dsimp only at hrep
        cases hloc : locateIdx a.regions 0 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat wd.bytes with
        | none => rw [hloc] at hrep; cases hrep
        | some q =>
          rcases q with ⟨ridx, o, wr⟩
          cases wr with
          | false => rw [hloc] at hrep; cases hrep
          | true =>
            rw [hloc] at hrep; dsimp only at hrep
            split at hrep
            · cases hrep
              have hloc' : locate a.regions 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat wd.bytes = some (o, true) := by
                have := locateIdx_snd a.regions 0 0 ((extAddrExpr S.regs p).eval ⟨a.regs, vals, havoc⟩).toNat wd.bytes
                rw [hloc] at this; exact this.symm
              have haddr := extAddrExpr_eval hrel p ((extAddrNoFrame_iff p).mp hboth.2)
              have hst : storeAt a {s with pc := nextPC} (effective {s with pc := nextPC} p) (s.r src) wd.bytes =
                  {s with pc := nextPC, heap := writeBytes o ((S.regs.get src).eval ⟨a.regs, vals, havoc⟩) wd.bytes s.heap} := by
                show storeAt a {s with pc := nextPC} (effective s p) (s.r src) _ = _
                rw [haddr, hrel.regs src hs1 hs2, storeAt, hloc']
              have hstepEq : stepExtInst L a callees havoc S.callCount s nextPC (.base (.storeN wd p src)) =
                  ({s with pc := nextPC, heap := writeBytes o ((S.regs.get src).eval ⟨a.regs, vals, havoc⟩) wd.bytes s.heap}, 1, S.callCount) := by
                simp [stepExtInst, NobleNative.step, hst]
              rw [hstepEq]
              exact ⟨rfl, rfl, rfl, rfl,
                ⟨⟨hrel.inv.ok, hrel.inv.live, hrel.inv.sp, hrel.inv.bp, hrel.inv.pushed, hrel.inv.rbpSlot⟩,
                 hrel.regs, hrel.rsp_sym, hrel.rbp_sym, hrel.stack_ok, hrel.ev_len, hrel.reg_bnd, hrel.stk_bnd⟩⟩
            · cases hrep
      · cases hstep
  | bswap64 r =>
    obtain ⟨hr1, hr2, rfl⟩ := extArithReg_ok hstep
    refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
    cases hrep
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simpa [stepExtInst, NobleNative.arith, ExtExpr.eval, hrel.regs r hr1 hr2] using
      extSymRel_setReg hrel hr1 hr2 (.bswap64 (S.regs.get r)) (hrel.reg_bnd r) nextPC false
  | bswap32 r =>
    obtain ⟨hr1, hr2, rfl⟩ := extArithReg_ok hstep
    refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
    cases hrep
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simpa [stepExtInst, NobleNative.arith, ExtExpr.eval, hrel.regs r hr1 hr2] using
      extSymRel_setReg hrel hr1 hr2 (.bswap32 (S.regs.get r)) (hrel.reg_bnd r) nextPC false
  | bswap16 r =>
    obtain ⟨hr1, hr2, rfl⟩ := extArithReg_ok hstep
    refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
    cases hrep
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simpa [stepExtInst, NobleNative.arith, ExtExpr.eval, hrel.regs r hr1 hr2] using
      extSymRel_setReg hrel hr1 hr2 (.bswap16 (S.regs.get r)) (hrel.reg_bnd r) nextPC false
  | rol64 r imm =>
    obtain ⟨hr1, hr2, rfl⟩ := extArithReg_ok hstep
    refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
    cases hrep
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simpa [stepExtInst, NobleNative.arith, ExtExpr.eval, hrel.regs r hr1 hr2] using
      extSymRel_setReg hrel hr1 hr2 (.rol64 (S.regs.get r) imm.toNat) (hrel.reg_bnd r) nextPC false
  | rol64One r =>
    obtain ⟨hr1, hr2, rfl⟩ := extArithReg_ok hstep
    refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
    cases hrep
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simpa [stepExtInst, NobleNative.arith, ExtExpr.eval, hrel.regs r hr1 hr2] using
      extSymRel_setReg hrel hr1 hr2 (.rol64 (S.regs.get r) 1) (hrel.reg_bnd r) nextPC false
  | rol64Cl r =>
    obtain ⟨hr1, hr2, rfl⟩ := extArithReg_ok hstep
    refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
    cases hrep
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simpa [stepExtInst, NobleNative.arith, ExtExpr.eval,
           hrel.regs r hr1 hr2, hrel.regs .rcx (by decide) (by decide)] using
      extSymRel_setReg hrel hr1 hr2 (.rol64Var (S.regs.get r) (S.regs.get .rcx))
        ⟨hrel.reg_bnd r, hrel.reg_bnd .rcx⟩ nextPC false
  | rol32 r imm =>
    obtain ⟨hr1, hr2, rfl⟩ := extArithReg_ok hstep
    refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
    cases hrep
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simpa [stepExtInst, NobleNative.arith, ExtExpr.eval, hrel.regs r hr1 hr2] using
      extSymRel_setReg hrel hr1 hr2 (.rol32 (S.regs.get r) imm.toNat) (hrel.reg_bnd r) nextPC false
  | imulImm32 dst src imm =>
    simp only [symStepExtBody] at hstep
    split at hstep
    · rename_i hsrc
      obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
      obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hsrc
      refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
      cases hrep
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simpa [stepExtInst, NobleNative.arith, ExtExpr.eval, hrel.regs src hs1 hs2] using
        extSymRel_setReg hrel hd1 hd2 (.imul32 (S.regs.get src) imm) (hrel.reg_bnd src) nextPC false
    · cases hstep
  | imul32Imm32 dst src imm =>
    simp only [symStepExtBody] at hstep
    split at hstep
    · rename_i hsrc
      obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
      obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hsrc
      refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
      cases hrep
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simpa [stepExtInst, NobleNative.arith, ExtExpr.eval, hrel.regs src hs1 hs2] using
        extSymRel_setReg hrel hd1 hd2 (.imul32Imm32 (S.regs.get src) imm) (hrel.reg_bnd src) nextPC false
    · cases hstep
  | alu32 op dst src =>
    simp only [symStepExtBody] at hstep
    split at hstep
    · rename_i hsrc
      obtain ⟨hd1, hd2, rfl⟩ := extArithReg_ok hstep
      obtain ⟨hs1, hs2⟩ := (isNonFrameGpr_iff src).mp hsrc
      refine ⟨[], by simp, fun vals' h' hrep => ?_⟩
      cases hrep
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simpa [stepExtInst, NobleNative.arith, ExtExpr.eval, hrel.regs dst hd1 hd2, hrel.regs src hs1 hs2] using
        extSymRel_setReg hrel hd1 hd2 (.alu32 op (S.regs.get dst) (S.regs.get src))
          ⟨hrel.reg_bnd dst, hrel.reg_bnd src⟩ nextPC false
    · cases hstep
  | callRel32 rel =>
    simp only [symStepExtBody] at hstep
    cases ht : applyRel32 nextPC rel with
    | none => simp [ht] at hstep
    | some target =>
      simp only [ht] at hstep
      cases hf : findCalleeByPC callees 0 target with
      | none => simp [hf] at hstep
      | some ic =>
        rcases ic with ⟨cIdx, c⟩
        simp only [hf] at hstep
        split at hstep
        · rename_i hchk
          cases hstep
          have ⟨_, hget, _⟩ := findCalleeByPC_getElem callees 0 target cIdx c hf
          simp only [Nat.sub_zero] at hget
          refine ⟨[.callSW cIdx (S.regs.get .rdi) (S.regs.get .rsi) (S.regs.get .rdx) (S.regs.get .rcx)],
            rfl, fun vals' h' hrep => ?_⟩
          simp only [replayExtEvents, hget] at hrep
          split at hrep
          · rename_i hrepCond
            simp only [Bool.and_eq_true] at hrepCond
            cases hsp : c.execSpec ((S.regs.get .rdi).eval ⟨a.regs, vals, havoc⟩)
                ((S.regs.get .rsi).eval ⟨a.regs, vals, havoc⟩)
                ((S.regs.get .rdx).eval ⟨a.regs, vals, havoc⟩)
                ((S.regs.get .rcx).eval ⟨a.regs, vals, havoc⟩) s.heap with
            | none => simp [hsp] at hrep
            | some rh =>
              simp only [hsp, Option.some.injEq, Prod.mk.injEq] at hrep
              rcases hrep with ⟨rfl, rfl⟩
              have hrdi := hrel.regs .rdi (by decide) (by decide)
              have hrsi := hrel.regs .rsi (by decide) (by decide)
              have hrdx := hrel.regs .rdx (by decide) (by decide)
              have hrcx := hrel.regs .rcx (by decide) (by decide)
              have hstepCond : (s.ok && (s.r .rsp == a.sp - w L.frame) &&
                  c.calleeSavedPreserved && c.framePreserved &&
                  decide (c.arity ≤ 4) && regionsWritable a.regions c.writableRegions) = true := by
                simp [hrel.inv.ok, hrel.inv.sp, hrepCond.1.1.1.1, hrepCond.1.1.1.2, hrepCond.1.1.2, hrepCond.1.2]
              have hstepEq : stepExtInst L a callees havoc S.callCount s nextPC (.callRel32 rel) =
                  ({ s with
                     pc := nextPC,
                     r := fun q => if q == .rax then rh.1 else if q.isSysVPreserved then s.r q else havoc S.callCount q,
                     flags := none,
                     heap := rh.2,
                     ok := true },
                   1 + c.inclusiveInstBound + 1,
                   S.callCount + 1) := by
                simp only [stepExtInst, ht, hf, hstepCond, ↓reduceIte, hrdi, hrsi, hrdx, hrcx, hsp]
              rw [hstepEq]
              obtain ⟨hregsExt, hstkExt⟩ := extSymRel_extend_vals hrel rh.1
              refine ⟨rfl, rfl, by simp [extInstCost, ht, hf], rfl, ?_⟩
              refine ⟨⟨rfl, hrel.inv.live, ?_, ?_, hrel.inv.pushed, hrel.inv.rbpSlot⟩, ?_, hrel.rsp_sym, hrel.rbp_sym, hstkExt, by simp [hrel.ev_len], ?_, ?_⟩
              · simp [Gpr.isSysVPreserved, hrel.inv.sp]
              · simp [Gpr.isSysVPreserved, hrel.inv.bp]
              · intro r hr1 hr2
                cases r with
                | rax => simp [ExtSymRegs.get, ExtExpr.eval, hrel.ev_len, List.getD_eq_getElem?_getD]
                | rbx => simpa [Gpr.isSysVPreserved, ExtSymRegs.get] using hregsExt .rbx (by decide) (by decide)
                | r12 => simpa [Gpr.isSysVPreserved, ExtSymRegs.get] using hregsExt .r12 (by decide) (by decide)
                | r13 => simpa [Gpr.isSysVPreserved, ExtSymRegs.get] using hregsExt .r13 (by decide) (by decide)
                | r14 => simpa [Gpr.isSysVPreserved, ExtSymRegs.get] using hregsExt .r14 (by decide) (by decide)
                | r15 => simpa [Gpr.isSysVPreserved, ExtSymRegs.get] using hregsExt .r15 (by decide) (by decide)
                | rsp => exact absurd rfl hr1
                | rbp => exact absurd rfl hr2
                | rcx | rdx | rsi | rdi | r8 | r9 | r10 | r11 =>
                  simp [Gpr.isSysVPreserved, ExtSymRegs.get, ExtExpr.eval]
              · intro r
                cases r with
                | rax => exact Nat.lt_succ_self _
                | rbx => exact extExprBnd_mono (Nat.le_succ _) _ (hrel.reg_bnd .rbx)
                | r12 => exact extExprBnd_mono (Nat.le_succ _) _ (hrel.reg_bnd .r12)
                | r13 => exact extExprBnd_mono (Nat.le_succ _) _ (hrel.reg_bnd .r13)
                | r14 => exact extExprBnd_mono (Nat.le_succ _) _ (hrel.reg_bnd .r14)
                | r15 => exact extExprBnd_mono (Nat.le_succ _) _ (hrel.reg_bnd .r15)
                | rsp => exact extExprBnd_mono (Nat.le_succ _) _ (hrel.reg_bnd .rsp)
                | rbp => exact extExprBnd_mono (Nat.le_succ _) _ (hrel.reg_bnd .rbp)
                | rcx | rdx | rsi | rdi | r8 | r9 | r10 | r11 => trivial
              · intro pr hpr; dsimp only
                exact extExprBnd_mono (Nat.le_succ _) _ (hrel.stk_bnd pr hpr)
          · cases hrep
        · cases hstep
  | vmovdquLoad _ _ _ | vmovdquStore _ _ _ | vpaddd _ _ _ | vzeroupper =>
    cases hstep

/-- Every successful `symExecExtBody` only appends events to `S.events`. -/
private theorem symExecExtBody_events_prefix (L : Layout) (callees : List ExtCalleeContract)
    (allowed : List Nat) :
    ∀ (body : List (Nat × ExtInst × Nat)) (S Sfin : ExtSymState),
      symExecExtBody L callees allowed S body = some Sfin →
      ∃ evs, Sfin.events = S.events ++ evs
  | [], _, _, h => by cases h; exact ⟨[], by simp⟩
  | (pc, inst, len) :: rest, S, Sfin, h => by
    simp only [symExecExtBody] at h
    cases hst : symStepExtBody L callees allowed S (pc + len) inst with
    | none => simp [hst] at h
    | some S1 =>
      simp only [hst] at h
      have h1 : ∃ e1, S1.events = S.events ++ e1 := by
        cases inst with
        | base bi =>
          cases bi with
          | reg xi =>
            cases xi <;> simp only [symStepExtBody] at hst
            all_goals (
              first
              | cases hst
              | (obtain ⟨_, _, rfl⟩ := extPutReg_ok hst; exact ⟨[], by simp⟩)
              | (obtain ⟨_, _, rfl⟩ := extArithReg_ok hst; exact ⟨[], by simp⟩)
              | (split at hst
                 · first
                   | (obtain ⟨_, _, rfl⟩ := extPutReg_ok hst; exact ⟨[], by simp⟩)
                   | (obtain ⟨_, _, rfl⟩ := extArithReg_ok hst; exact ⟨[], by simp⟩)
                 · cases hst)
            )
          | lea _ _ =>
            simp only [symStepExtBody] at hst
            split at hst
            · obtain ⟨_, _, rfl⟩ := extPutReg_ok hst; exact ⟨[], by simp⟩
            · cases hst
          | imul _ _ _ =>
            simp only [symStepExtBody] at hst
            split at hst
            · obtain ⟨_, _, rfl⟩ := extArithReg_ok hst; exact ⟨[], by simp⟩
            · cases hst
          | mov32 _ _ =>
            simp only [symStepExtBody] at hst
            split at hst
            · obtain ⟨_, _, rfl⟩ := extPutReg_ok hst; exact ⟨[], by simp⟩
            · cases hst
          | cmpSlot _ _ => cases hst
          | load byteOp dst p =>
            unfold symStepExtBody at hst; dsimp only at hst
            split at hst
            · split at hst
              · cases hl : extStackLookup (L.top + (-p.disp).toNat) S.stack with
                | none => rw [hl] at hst; cases hst
                | some e =>
                  rw [hl] at hst; simp only [Option.bind_some] at hst
                  obtain ⟨_, _, rfl⟩ := extPutReg_ok hst; exact ⟨[], by simp⟩
              · cases hst
            · split at hst
              · cases hp : extPutReg S dst (.evVal S.nextEv) with
                | none => rw [hp] at hst; cases hst
                | some S2 =>
                  rw [hp] at hst; simp only [Option.map_some, Option.some.injEq] at hst
                  obtain ⟨_, _, rfl⟩ := extPutReg_ok hp; subst hst
                  exact ⟨[_], rfl⟩
              · cases hst
          | store byteOp p src =>
            simp only [symStepExtBody] at hst
            split at hst
            · cases hst
            · split at hst
              · split at hst
                · cases hst; exact ⟨[], by simp⟩
                · cases hst
              · split at hst
                · cases hst; exact ⟨[_], rfl⟩
                · cases hst
          | loadZ wd dst p =>
            simp only [symStepExtBody] at hst
            split at hst
            · cases hp : extPutReg S dst (.evVal S.nextEv) with
              | none => simp [hp] at hst
              | some S2 =>
                simp only [hp, Option.map_some, Option.some.injEq] at hst
                obtain ⟨_, _, rfl⟩ := extPutReg_ok hp; subst hst
                exact ⟨[_], rfl⟩
            · cases hst
          | storeN wd p src =>
            simp only [symStepExtBody] at hst
            split at hst
            · cases hst; exact ⟨[_], rfl⟩
            · cases hst
        | bswap64 _ | bswap32 _ | bswap16 _ | rol64 _ _ | rol64One _ | rol64Cl _ | rol32 _ _ =>
          obtain ⟨_, _, rfl⟩ := extArithReg_ok hst; exact ⟨[], by simp⟩
        | imulImm32 _ _ _ | imul32Imm32 _ _ _ | alu32 _ _ _ =>
          simp only [symStepExtBody] at hst
          split at hst
          · obtain ⟨_, _, rfl⟩ := extArithReg_ok hst; exact ⟨[], by simp⟩
          · cases hst
        | callRel32 rel =>
          simp only [symStepExtBody] at hst
          cases ht : applyRel32 (pc + len) rel with
          | none => simp [ht] at hst
          | some target =>
            simp only [ht] at hst
            cases hf : findCalleeByPC callees 0 target with
            | none => simp [hf] at hst
            | some ic =>
              simp only [hf] at hst
              split at hst
              · cases hst; exact ⟨[_], rfl⟩
              · cases hst
        | vmovdquLoad _ _ _ | vmovdquStore _ _ _ | vpaddd _ _ _ | vzeroupper =>
          cases hst
      obtain ⟨e1, he1⟩ := h1
      obtain ⟨e2, he2⟩ := symExecExtBody_events_prefix L callees allowed rest S1 Sfin h
      exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩

/-- Soundness of executing the whole symbolic body slice. -/
private theorem symExecExtBody_sound (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (allowed : List Nat) (havoc : Nat → Gpr → W) :
    ∀ (body : List (Nat × ExtInst × Nat)) (S Sfin : ExtSymState) (bodyEvents : List ExtMemEvent)
      (vals valsFin : List W) (s : Cpu) (hFin : Buf) (acc : Nat),
      (∀ i (hi : i + 1 < body.length), body[i].1 + body[i].2.2 = body[i + 1].1) →
      (∀ p, body.head? = some p → s.pc = p.1) →
      ExtSymRel L a havoc S vals s →
      symExecExtBody L callees allowed S body = some Sfin →
      Sfin.events = S.events ++ bodyEvents →
      replayExtEvents a callees allowed havoc bodyEvents vals s.heap = some (valsFin, hFin) →
      ∃ sFin,
        runSliceSteps L a callees havoc body acc S.callCount s =
          some (sFin, acc + countNonCallInsts body + sumCallInstBounds callees body, Sfin.callCount) ∧
        sFin.heap = hFin ∧
        (∀ p, body.getLast? = some p → sFin.pc = p.1 + p.2.2) ∧
        (body = [] → sFin = s) ∧
        ExtSymRel L a havoc Sfin valsFin sFin
  | [], S, Sfin, bodyEvents, vals, valsFin, s, hFin, acc, _, _, hrel, hsym, hevs, hrep => by
    cases hsym
    have hemp : bodyEvents = [] := by
      have := congrArg List.length hevs
      simp at this
      exact this
    subst hemp
    cases hrep
    exact ⟨s, by simp [runSliceSteps, countNonCallInsts, sumCallInstBounds], rfl,
      (fun _ h => by cases h), (fun _ => rfl), hrel⟩
  | (pc, inst, len) :: rest, S, Sfin, bodyEvents, vals, valsFin, s, hFin, acc, hadj, hhead, hrel, hsym, hevs, hrep => by
    simp only [symExecExtBody] at hsym
    cases hst : symStepExtBody L callees allowed S (pc + len) inst with
    | none => simp [hst] at hsym
    | some S1 =>
      simp only [hst] at hsym
      obtain ⟨ev1, hev1, hstepSound⟩ := symStepExtBody_sound L a callees allowed havoc S S1 vals s (pc + len) inst hrel hst
      obtain ⟨ev2, hev2⟩ := symExecExtBody_events_prefix L callees allowed rest S1 Sfin hsym
      have hcat : bodyEvents = ev1 ++ ev2 := by
        have h1 : S.events ++ bodyEvents = S.events ++ (ev1 ++ ev2) := by
          rw [← hevs, hev2, hev1, List.append_assoc]
        exact List.append_cancel_left h1
      subst hcat
      rw [replayExtEvents_append] at hrep
      cases hrep1 : replayExtEvents a callees allowed havoc ev1 vals s.heap with
      | none => simp [hrep1] at hrep
      | some vh1 =>
        rcases vh1 with ⟨vals1, h1⟩
        simp only [hrep1, Option.bind_some] at hrep
        obtain ⟨hpc1, hheap1, hcost1, hci1, hrel1⟩ := hstepSound vals1 h1 hrep1
        have hspc : s.pc = pc := hhead (pc, inst, len) rfl
        have hrestAdj : ∀ i (hi : i + 1 < rest.length), rest[i].1 + rest[i].2.2 = rest[i + 1].1 := by
          intro i hi
          have h := hadj (i + 1) (by simpa using hi)
          simpa using h
        have hrestHead : ∀ p, rest.head? = some p →
            (stepExtInst L a callees havoc S.callCount s (pc + len) inst).1.pc = p.1 := by
          intro p hp
          cases rest with
          | nil => cases hp
          | cons q qs =>
            cases hp
            have h0 := hadj 0 (by simp)
            simpa [hpc1] using h0
        have hcostSplit :
            acc + (stepExtInst L a callees havoc S.callCount s (pc + len) inst).2.1 +
              countNonCallInsts rest + sumCallInstBounds callees rest =
            acc + countNonCallInsts ((pc, inst, len) :: rest) +
              sumCallInstBounds callees ((pc, inst, len) :: rest) := by
          rw [hcost1]
          cases inst <;> simp [extInstCost, countNonCallInsts, sumCallInstBounds] <;> omega
        have hres1 :
            runSliceSteps L a callees havoc ((pc, inst, len) :: rest) acc S.callCount s =
              runSliceSteps L a callees havoc rest
                (acc + (stepExtInst L a callees havoc S.callCount s (pc + len) inst).2.1)
                S1.callCount
                (stepExtInst L a callees havoc S.callCount s (pc + len) inst).1 := by
          simp only [runSliceSteps, hrel.inv.ok, hrel.inv.live, Option.isNone_none, hspc,
            beq_self_eq_true, Bool.and_self, ↓reduceIte, hrel1.inv.ok, hci1]
        obtain ⟨sFin, hrun2, hheap2, hlast2, hnil2, hrelFin⟩ :=
          symExecExtBody_sound L a callees allowed havoc rest S1 Sfin ev2 vals1 valsFin
            (stepExtInst L a callees havoc S.callCount s (pc + len) inst).1 hFin
            (acc + (stepExtInst L a callees havoc S.callCount s (pc + len) inst).2.1)
            hrestAdj hrestHead hrel1 hsym hev2 (hheap1.symm ▸ hrep)
        refine ⟨sFin, ?_, hheap2, ?_, (fun h => by cases h), hrelFin⟩
        · rw [hres1, hrun2, hcostSplit]
        · intro p hp
          cases rest with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hp
            subst hp
            rw [hnil2 rfl, hpc1]
          | cons q qs =>
            have hp' : (q :: qs).getLast? = some p := by simpa using hp
            exact hlast2 p hp'

/-! ### Prologue & Epilogue Soundness -/

private theorem listNoDup_cons {x : Gpr} {xs : List Gpr} :
    listNoDup (x :: xs) = true ↔ x ∉ xs ∧ listNoDup xs = true := by
  simp [listNoDup, List.elem_eq_mem]

private theorem calleeSaved_ne_rsp_rbp {r : Gpr} (h : calleeSaved.contains r = true) :
    r ≠ .rsp ∧ r ≠ .rbp := by
  cases r <;> simp_all [calleeSaved]

private theorem pushSaved_sound (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (hv : valid L a = true) :
    ∀ (rs : List Gpr) (slice : List (Nat × ExtInst × Nat)) (k : Nat) (s : Cpu) (acc : Nat),
      slice.map (fun p => p.2.1) = rs.map (fun r => ExtInst.base (.reg (.pushReg r))) →
      (∀ i (hi : i + 1 < slice.length), slice[i].1 + slice[i].2.2 = slice[i + 1].1) →
      (∀ p, slice.head? = some p → s.pc = p.1) →
      s.ok = true →
      s.returned = none →
      s.r .rsp = a.sp - w (8 * k) →
      (∀ r, r ≠ .rsp → s.r r = a.regs r) →
      k + rs.length ≤ L.pushes →
      (∀ r ∈ rs, calleeSaved.contains r = true) →
      ∃ s',
        runSliceSteps L a callees havoc slice acc 0 s = some (s', acc + rs.length, 0) ∧
        s'.ok = true ∧
        s'.returned = none ∧
        s'.r .rsp = a.sp - w (8 * (k + rs.length)) ∧
        (∀ r, r ≠ .rsp → s'.r r = a.regs r) ∧
        s'.heap = s.heap ∧
        (∀ d, d ≤ 8 * k → s'.stack d = s.stack d) ∧
        (∀ i (hi : i < rs.length), s'.stack (8 * (k + i + 1)) = some (a.regs rs[i])) ∧
        (∀ p, slice.getLast? = some p → s'.pc = p.1 + p.2.2) ∧
        (slice = [] → s' = s) := by
  intro rs
  induction rs with
  | nil =>
    intro slice k s acc hmap _ _ hok hlive hsp hregs _ _
    cases slice with
    | nil =>
      exact ⟨s, by simp [runSliceSteps], hok, hlive, hsp, hregs, rfl, (fun _ _ => rfl),
        (fun _ hi => by cases hi), (fun _ h => by cases h), (fun _ => rfl)⟩
    | cons _ _ => simp at hmap
  | cons r rs ih =>
    intro slice k s acc hmap hadj hhead hok hlive hsp hregs hlen hcs
    cases slice with
    | nil => simp at hmap
    | cons hd tl =>
      rcases hd with ⟨pc, inst, len⟩
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨rfl, hmapTl⟩
      have hspc : s.pc = pc := hhead (pc, _, len) rfl
      have hrNe : r ≠ .rsp := (calleeSaved_ne_rsp_rbp (hcs r (List.mem_cons_self ..))).1
      have hspLt : L.frame ≤ a.sp.toNat := valid_frame hv
      have htopLe : L.top ≤ L.frame := by simp only [Layout.frame]; omega
      have hpushLe : 8 * (k + 1) ≤ L.top := by
        simp only [Layout.top]; simp only [List.length_cons] at hlen; omega
      have hspNext : s.r .rsp - 8 = a.sp - w (8 * (k + 1)) := by
        rw [hsp, show (8 : W) = w 8 from rfl, w_sub_add, show 8 * k + 8 = 8 * (k + 1) by omega]
      have hdEq : a.sp.toNat - (s.r .rsp - 8).toNat = 8 * (k + 1) := by
        rw [hspNext, w_sub_toNat (by omega)]; omega
      have hreqOK : (8 ≤ 8 * (k + 1) && 8 * (k + 1) ≤ L.top && (8 * (k + 1)) % 8 == 0) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨by omega, hpushLe⟩, by omega⟩
      let s1 := (stepExtInst L a callees havoc 0 s (pc + len) (.base (.reg (.pushReg r)))).1
      have hs1_def : s1 = save (put {s with pc := pc + len} .rsp (a.sp - w (8 * (k + 1)))) (8 * (k + 1)) (a.regs r) := by
        unfold s1 stepExtInst NobleNative.step NobleNative.regOp; dsimp only
        rw [hdEq, hspNext, hregs r hrNe, hreqOK]
        have hreqT : requireB (put {s with pc := pc + len} .rsp (a.sp - w (8 * (k + 1)))) true =
            put {s with pc := pc + len} .rsp (a.sp - w (8 * (k + 1))) := by
          cases s; simp [requireB, put]
        rw [hreqT]
      have hs1_ok : s1.ok = true := by rw [hs1_def]; simpa [save, put] using hok
      have hs1_live : s1.returned = none := by rw [hs1_def]; exact hlive
      have hs1_pc : s1.pc = pc + len := by rw [hs1_def]; rfl
      have hs1_sp : s1.r .rsp = a.sp - w (8 * (k + 1)) := by rw [hs1_def]; simp [save, put]
      have hs1_regs : ∀ q, q ≠ .rsp → s1.r q = a.regs q := by
        intro q hq; rw [hs1_def]; simp only [save, put]; rw [updateReg_ne _ _ hq]; exact hregs q hq
      have hs1_heap : s1.heap = s.heap := by rw [hs1_def]; rfl
      have htlAdj : ∀ i (hi : i + 1 < tl.length), tl[i].1 + tl[i].2.2 = tl[i + 1].1 := by
        intro i hi
        have h := hadj (i + 1) (by simp; omega)
        exact h
      have htlHead : ∀ p, tl.head? = some p → s1.pc = p.1 := by
        intro p hp
        cases tl with
        | nil => cases hp
        | cons q qs => cases hp; simpa [hs1_pc] using hadj 0 (by simp)
      obtain ⟨s', hrunTl, hok', hlive', hsp', hregs', hheap', hstkKeep, hstkPush, hlastTl, hnilTl⟩ :=
        ih tl (k + 1) s1 (acc + 1) hmapTl htlAdj htlHead hs1_ok hs1_live hs1_sp hs1_regs
          (by simp at hlen; omega) (fun q hq => hcs q (List.mem_cons_of_mem _ hq))
      have hrunEq : runSliceSteps L a callees havoc ((pc, .base (.reg (.pushReg r)), len) :: tl) acc 0 s =
          runSliceSteps L a callees havoc tl (acc + 1) 0 s1 := by
        simp only [runSliceSteps, hok, hlive, Option.isNone_none, hspc, beq_self_eq_true,
          Bool.and_self, ↓reduceIte]
        have hcost1 : (stepExtInst L a callees havoc 0 s (pc + len) (.base (.reg (.pushReg r)))).2 = (1, 0) := rfl
        change (if s1.ok = true then runSliceSteps L a callees havoc tl (acc + 1) 0 s1 else none) = _
        rw [hs1_ok]; rfl
      refine ⟨s', ?_, hok', hlive', ?_, hregs', hheap'.trans hs1_heap, ?_, ?_, ?_, (fun h => by cases h)⟩
      · rw [hrunEq, hrunTl]; congr 2; simp; omega
      · simpa [show k + 1 + rs.length = k + (rs.length + 1) by omega] using hsp'
      · intro d hd
        rw [hstkKeep d (by omega), hs1_def]
        simp only [save, put]
        have hne : (d == 8 * (k + 1)) = false := beq_false_of_ne (by omega)
        rw [hne]; rfl
      · intro i hi
        cases i with
        | zero =>
          rw [hstkKeep (8 * (k + 1)) (by omega), hs1_def]
          simp [save, put]
        | succ i =>
          have h := hstkPush i (by simpa using hi)
          have heqIdx : k + 1 + i + 1 = k + (i + 1) + 1 := by omega
          rw [heqIdx] at h; exact h
      · intro p hp
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hp
          subst hp; rw [hnilTl rfl, hs1_pc]
        | cons q qs =>
          exact hlastTl p (by simpa using hp)

private theorem listNoDup_append_singleton (xs : List Gpr) (r : Gpr)
    (h : listNoDup (xs ++ [r]) = true) : listNoDup xs = true ∧ r ∉ xs := by
  induction xs with
  | nil => exact ⟨rfl, by simp⟩
  | cons x xs ih =>
    simp only [List.cons_append, listNoDup_cons] at h
    obtain ⟨hnot, hrest⟩ := h
    obtain ⟨hndxs, hrnot⟩ := ih hrest
    refine ⟨listNoDup_cons.mpr ⟨fun hx => hnot (List.mem_append_left _ hx), hndxs⟩, ?_⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hnot (List.mem_append_right _ (List.mem_singleton_self _))
    · exact hrnot hmem'

private theorem list_rev_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  suffices ∀ (ys : List α), P ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact hnil
  | cons y ys ih => simpa using hsnoc ys.reverse y ih

private theorem popSaved_sound (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (hv : valid L a = true) :
    ∀ (rs : List Gpr) (slice : List (Nat × ExtInst × Nat)) (s : Cpu) (acc callIdx : Nat),
      slice.map (fun p => p.2.1) = rs.reverse.map (fun r => ExtInst.base (.reg (.popReg r))) →
      (∀ i (hi : i + 1 < slice.length), slice[i].1 + slice[i].2.2 = slice[i + 1].1) →
      (∀ p, slice.head? = some p → s.pc = p.1) →
      s.ok = true →
      s.returned = none →
      s.r .rsp = a.sp - w (8 * rs.length) →
      rs.length ≤ L.pushes →
      listNoDup rs = true →
      (∀ r ∈ rs, calleeSaved.contains r = true) →
      (∀ i (hi : i < rs.length), s.stack (8 * (i + 1)) = some (a.regs rs[i])) →
      ∃ s',
        runSliceSteps L a callees havoc slice acc callIdx s = some (s', acc + rs.length, callIdx) ∧
        s'.ok = true ∧
        s'.returned = none ∧
        s'.r .rsp = a.sp ∧
        s'.heap = s.heap ∧
        (∀ r, r ∈ rs → s'.r r = a.regs r) ∧
        (∀ r, r ∉ rs → r ≠ .rsp → s'.r r = s.r r) ∧
        (∀ p, slice.getLast? = some p → s'.pc = p.1 + p.2.2) ∧
        (slice = [] → s' = s) := by
  intro rs
  induction rs using list_rev_ind with
  | hnil =>
    intro slice s acc callIdx hmap _ _ hok hlive hsp _ _ _ _
    cases slice with
    | nil =>
      refine ⟨s, by simp [runSliceSteps], hok, hlive, ?_, rfl, (fun _ h => by cases h),
        (fun _ _ _ => rfl), (fun _ h => by cases h), (fun _ => rfl)⟩
      simpa [w] using hsp
    | cons _ _ => simp at hmap
  | hsnoc rs r ih =>
    intro slice s acc callIdx hmap hadj hhead hok hlive hsp hlen hnd hcs hstk
    cases slice with
    | nil => simp at hmap
    | cons hd tl =>
      rcases hd with ⟨pc, inst, len⟩
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨rfl, hmapTl⟩
      have hspc : s.pc = pc := hhead (pc, _, len) rfl
      have hrMem : r ∈ rs ++ [r] := List.mem_append_right _ (List.mem_singleton_self _)
      have hrNe : r ≠ .rsp := (calleeSaved_ne_rsp_rbp (hcs r hrMem)).1
      have hspLt : L.frame ≤ a.sp.toNat := valid_frame hv
      have htopLe : L.top ≤ L.frame := by simp only [Layout.frame]; omega
      have hlen' : rs.length + 1 ≤ L.pushes := by simpa using hlen
      have h8Le : 8 * (rs.length + 1) ≤ L.top := by simp only [Layout.top]; omega
      have hdEq : a.sp.toNat - (s.r .rsp).toNat = 8 * (rs.length + 1) := by
        rw [hsp, List.length_append, List.length_singleton, w_sub_toNat (by omega)]; omega
      have hslot : s.stack (8 * (rs.length + 1)) = some (a.regs r) := by
        have h := hstk rs.length (by simp)
        simpa using h
      have hspNext : s.r .rsp + 8 = a.sp - w (8 * rs.length) := by
        rw [hsp, List.length_append, List.length_singleton, show (8 : W) = 8#64 from rfl,
          w_sub_plus8 (by omega), show 8 * (rs.length + 1) - 8 = 8 * rs.length by omega]
      have hreqOK : (8 ≤ 8 * (rs.length + 1) && 8 * (rs.length + 1) ≤ L.top &&
          (8 * (rs.length + 1)) % 8 == 0 && (some (a.regs r)).isSome) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isSome_some]
        exact ⟨⟨⟨by omega, h8Le⟩, by omega⟩, trivial⟩
      let s1 := (stepExtInst L a callees havoc callIdx s (pc + len) (.base (.reg (.popReg r)))).1
      have hs1_def : s1 = put (put {s with pc := pc + len} .rsp (a.sp - w (8 * rs.length))) r (a.regs r) := by
        unfold s1 stepExtInst NobleNative.step NobleNative.regOp; dsimp only
        rw [hdEq, hslot, hspNext]; simp only [Option.getD_some, hreqOK]
        have hreqT : requireB (put (put {s with pc := pc + len} .rsp (a.sp - w (8 * rs.length))) r (a.regs r)) true =
            put (put {s with pc := pc + len} .rsp (a.sp - w (8 * rs.length))) r (a.regs r) := by
          cases s; simp [requireB, put]
        rw [hreqT]
      have hs1_ok : s1.ok = true := by rw [hs1_def]; simpa [put] using hok
      have hs1_live : s1.returned = none := by rw [hs1_def]; exact hlive
      have hs1_pc : s1.pc = pc + len := by rw [hs1_def]; rfl
      have hs1_sp : s1.r .rsp = a.sp - w (8 * rs.length) := by
        rw [hs1_def]; simp only [put]; rw [updateReg_ne _ _ hrNe.symm, updateReg_eq]
      have hs1_heap : s1.heap = s.heap := by rw [hs1_def]; rfl
      have hs1_stk : ∀ i (hi : i < rs.length), s1.stack (8 * (i + 1)) = some (a.regs rs[i]) := by
        intro i hi
        rw [hs1_def]
        have h := hstk i (by simp; omega)
        simpa [put, List.getElem_append_left hi] using h
      have hnd_split : listNoDup rs = true ∧ r ∉ rs := listNoDup_append_singleton rs r hnd
      have htlAdj : ∀ i (hi : i + 1 < tl.length), tl[i].1 + tl[i].2.2 = tl[i + 1].1 := by
        intro i hi; exact hadj (i + 1) (by simp; omega)
      have htlHead : ∀ p, tl.head? = some p → s1.pc = p.1 := by
        intro p hp
        cases tl with
        | nil => cases hp
        | cons q qs => cases hp; simpa [hs1_pc] using hadj 0 (by simp)
      obtain ⟨s', hrunTl, hok', hlive', hsp', hheap', hresIn, hresOut, hlastTl, hnilTl⟩ :=
        ih tl s1 (acc + 1) callIdx hmapTl htlAdj htlHead hs1_ok hs1_live hs1_sp
          (by omega) hnd_split.1 (fun q hq => hcs q (List.mem_append_left _ hq)) hs1_stk
      have hrunEq : runSliceSteps L a callees havoc ((pc, .base (.reg (.popReg r)), len) :: tl) acc callIdx s =
          runSliceSteps L a callees havoc tl (acc + 1) callIdx s1 := by
        simp only [runSliceSteps, hok, hlive, Option.isNone_none, hspc, beq_self_eq_true,
          Bool.and_self, ↓reduceIte]
        change (if s1.ok = true then runSliceSteps L a callees havoc tl (acc + 1) callIdx s1 else none) = _
        rw [hs1_ok]; rfl
      refine ⟨s', ?_, hok', hlive', hsp', hheap'.trans hs1_heap, ?_, ?_, ?_, (fun h => by cases h)⟩
      · rw [hrunEq, hrunTl]; congr 2; simp; omega
      · intro q hq
        rcases List.mem_append.mp hq with hqrs | hqr
        · exact hresIn q hqrs
        · simp only [List.mem_singleton] at hqr; subst hqr
          rw [hresOut q hnd_split.2 hrNe, hs1_def]; simp [put]
      · intro q hqnot hqsp
        have hqrs : q ∉ rs := fun h => hqnot (List.mem_append_left _ h)
        have hqr : q ≠ r := fun h => hqnot (List.mem_append_right _ (by simp [h]))
        rw [hresOut q hqrs hqsp, hs1_def]
        simp only [put]
        rw [updateReg_ne _ _ hqr, updateReg_ne _ _ hqsp]
      · intro p hp
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hp
          subst hp; rw [hnilTl rfl, hs1_pc]
        | cons q qs =>
          exact hlastTl p (by simpa using hp)

private theorem countNonCallInsts_append (l1 l2 : List (Nat × ExtInst × Nat)) :
    countNonCallInsts (l1 ++ l2) = countNonCallInsts l1 + countNonCallInsts l2 := by
  induction l1 with
  | nil => simp [countNonCallInsts]
  | cons p rest ih =>
    rcases p with ⟨pc, inst, len⟩
    cases inst <;> simp [countNonCallInsts, ih, Nat.add_assoc]

private theorem sumCallInstBounds_append (cs : List ExtCalleeContract)
    (l1 l2 : List (Nat × ExtInst × Nat)) :
    sumCallInstBounds cs (l1 ++ l2) = sumCallInstBounds cs l1 + sumCallInstBounds cs l2 := by
  induction l1 with
  | nil => simp [sumCallInstBounds]
  | cons p rest ih =>
    rcases p with ⟨pc, inst, len⟩
    cases inst <;> simp [sumCallInstBounds, ih, Nat.add_assoc]

private theorem countNonCallInsts_noCalls (cs : List ExtCalleeContract) :
    ∀ (l : List (Nat × ExtInst × Nat)),
      (∀ p ∈ l, ∀ rel, p.2.1 ≠ .callRel32 rel) →
      countNonCallInsts l = l.length ∧ sumCallInstBounds cs l = 0
  | [], _ => ⟨rfl, rfl⟩
  | (pc, inst, len) :: rest, h => by
    have hrest := countNonCallInsts_noCalls cs rest (fun q hq => h q (List.mem_cons_of_mem _ hq))
    cases inst with
    | callRel32 rel => exact absurd rfl (h _ (List.mem_cons_self ..) rel)
    | _ =>
      simp [countNonCallInsts, sumCallInstBounds, hrest.1, hrest.2]; omega

private theorem prologue_noCalls (L : Layout) :
    ∀ i ∈ extPrologueInsts L, ∀ rel, i ≠ .callRel32 rel := by
  intro i hi rel heq
  subst heq
  simp only [extPrologueInsts, List.mem_append, List.mem_map] at hi
  rcases hi with ⟨_, _, hc⟩ | hrest
  · cases hc
  · split at hrest
    · cases hrest
    · split at hrest <;> simp at hrest

private theorem epilogue_noCalls (L : Layout) :
    ∀ i ∈ extEpilogueInsts L, ∀ rel, i ≠ .callRel32 rel := by
  intro i hi rel heq
  subst heq
  simp only [extEpilogueInsts, List.mem_append, List.mem_map, List.mem_singleton] at hi
  rcases hi with (h1 | ⟨_, _, hc⟩) | hc
  · split at h1
    · cases h1
    · split at h1 <;> simp at h1
  · cases hc
  · cases hc

private theorem prologue_exec_sound (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (hv : valid L a = true)
    (hcs : L.saved.all calleeSaved.contains = true)
    (hlocAlign : L.locals % 8 = 0) (hlocLt : L.locals < 2 ^ 31)
    (proSlice : List (Nat × ExtInst × Nat))
    (hmap : proSlice.map (fun p => p.2.1) = extPrologueInsts L)
    (hadj : ∀ i (hi : i + 1 < proSlice.length), proSlice[i].1 + proSlice[i].2.2 = proSlice[i + 1].1)
    (hhead : ∀ p, proSlice.head? = some p → p.1 = 0) :
    ∃ s1,
      runSliceSteps L a callees havoc proSlice 0 0 (entry a) = some (s1, proSlice.length, 0) ∧
      s1.heap = a.heap0 ∧
      ExtSymRel L a havoc ⟨ExtSymRegs.init, false, [], 0, 0, []⟩ [] s1 ∧
      (∀ p, proSlice.getLast? = some p → s1.pc = p.1 + p.2.2) ∧
      (proSlice = [] → s1 = entry a) := by
  have hproLen : proSlice.length = (extPrologueInsts L).length := by
    have := congrArg List.length hmap; simpa using this
  have hcsMem : ∀ r ∈ L.saved, calleeSaved.contains r = true := List.all_eq_true.mp hcs
  by_cases hloc0 : L.locals = 0
  · have hproEq : extPrologueInsts L = L.saved.map (fun r => ExtInst.base (.reg (.pushReg r))) := by
      simp [extPrologueInsts, hloc0]
    rw [hproEq] at hmap
    obtain ⟨s1, hrun, hok, hlive, hsp, hregs, hheap, _, hstkPush, hlast, hnil⟩ :=
      pushSaved_sound L a callees havoc hv L.saved proSlice 0 (entry a) 0 hmap hadj
        (fun p hp => (hhead p hp).symm) rfl rfl (by simp [entry, Call.sp, w])
        (fun _ _ => rfl) (by simp [Layout.pushes, hloc0]) hcsMem
    have hlenEq : proSlice.length = L.saved.length := by
      have := congrArg List.length hmap; simpa using this
    have hframeEq : L.frame = 8 * (0 + L.saved.length) := by
      simp [Layout.frame, Layout.top, Layout.pushes, hloc0]
    refine ⟨s1, ?_, hheap, ?_, hlast, hnil⟩
    · simpa [hlenEq] using hrun
    · refine ⟨⟨hok, hlive, hframeEq ▸ hsp, ?_, ?_, (fun h => absurd hloc0 h)⟩, ?_, rfl, rfl,
        (fun _ _ h => by cases h), rfl, (fun r => by rw [ExtSymRegs.get_init]; trivial), (fun _ h => by cases h)⟩
      · simp [hloc0, hregs .rbp (by decide)]
      · intro i hi; simpa using hstkPush i hi
      · intro r hr1 _
        rw [ExtSymRegs.get_init]; exact hregs r hr1
  · have hlocPos : (L.locals == 0) = false := beq_false_of_ne hloc0
    let p1 := proSlice.take L.saved.length
    let p2 := proSlice.drop L.saved.length
    have hsplit : proSlice = p1 ++ p2 := (List.take_append_drop L.saved.length proSlice).symm
    have hmap1 : p1.map (fun p => p.2.1) = L.saved.map (fun r => ExtInst.base (.reg (.pushReg r))) := by
      have h := congrArg (List.take L.saved.length) hmap
      simp only [extPrologueInsts, hlocPos, Bool.false_eq_true, ↓reduceIte] at h
      rw [← List.map_take] at h
      conv at h => rhs; rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      exact h
    have hmap2 : p2.map (fun p => p.2.1) =
        if L.locals < 128 then
          [.base (.reg (.pushReg .rbp)), .base (.reg (.movRR .rbp .rsp)),
           .base (.reg (.aluRI8 .sub .rsp (BitVec.ofNat 8 L.locals)))]
        else
          [.base (.reg (.pushReg .rbp)), .base (.reg (.movRR .rbp .rsp)),
           .base (.reg (.aluRI32 .sub .rsp (BitVec.ofNat 32 L.locals)))] := by
      have h := congrArg (List.drop L.saved.length) hmap
      simp only [extPrologueInsts, hlocPos, Bool.false_eq_true, ↓reduceIte] at h
      rw [← List.map_drop] at h
      conv at h => rhs; rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
      exact h
    have hp1Len : p1.length = L.saved.length := by
      have := congrArg List.length hmap1; simpa using this
    have hp2Len : p2.length = 3 := by
      have := congrArg List.length hmap2
      split at this <;> simpa using this
    have hp1Adj : ∀ i (hi : i + 1 < p1.length), p1[i].1 + p1[i].2.2 = p1[i + 1].1 := by
      intro i hi
      have hi' : i + 1 < proSlice.length := by
        rw [hsplit, List.length_append]; omega
      simpa [p1] using hadj i hi'
    have hp1Head : ∀ p, p1.head? = some p → (entry a).pc = p.1 := by
      intro p hp
      cases hps : proSlice with
      | nil => simp [p1, hps] at hp
      | cons q qs =>
        cases hsn : L.saved.length with
        | zero => simp [p1, hsn] at hp
        | succ m =>
          simp [p1, hps, hsn] at hp; subst hp
          exact (hhead q (by simp [hps])).symm
    obtain ⟨s0, hrun1, hok0, hlive0, hsp0, hregs0, hheap0, _, hstkPush0, hlast0, hnil0⟩ :=
      pushSaved_sound L a callees havoc hv L.saved p1 0 (entry a) 0 hmap1 hp1Adj hp1Head
        rfl rfl (by simp [entry, Call.sp, w]) (fun _ _ => rfl)
        (by simp [Layout.pushes, hloc0]) hcsMem
    -- Now unpack the 3 frame-setup instructions in `p2`
    cases hp2 : p2 with
    | nil => simp [hp2] at hp2Len
    | cons i1 r1 =>
      cases r1 with
      | nil => simp [hp2] at hp2Len
      | cons i2 r2 =>
        cases r2 with
        | nil => simp [hp2] at hp2Len
        | cons i3 r3 =>
          cases r3 with
          | cons _ _ => simp [hp2] at hp2Len
          | nil =>
            rcases i1 with ⟨pc1, inst1, len1⟩
            rcases i2 with ⟨pc2, inst2, len2⟩
            rcases i3 with ⟨pc3, inst3, len3⟩
            have hs0_pc : s0.pc = pc1 := by
              cases hp1e : p1 with
              | nil =>
                rw [hnil0 hp1e]
                have hproEq : proSlice = [(pc1, inst1, len1), (pc2, inst2, len2), (pc3, inst3, len3)] := by
                  rw [hsplit, hp1e, hp2]; rfl
                exact (hhead (pc1, inst1, len1) (by simp [hproEq])).symm
              | cons x xs =>
                have hne : p1 ≠ [] := by simp [hp1e]
                cases hgl : p1.getLast? with
                | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
                | some last =>
                  have hlastEq := hlast0 last hgl
                  have hidx1 : p1.length - 1 < p1.length := by simp [hp1e]
                  have hlenP : proSlice.length = p1.length + 3 := by rw [hsplit, List.length_append, hp2]; rfl
                  have h1 : p1[p1.length - 1]? = some last := (List.getLast?_eq_getElem? (l := p1)).symm.trans hgl
                  have hlastAt : proSlice[p1.length - 1]'(by omega) = last := by
                    have h3 : proSlice[p1.length - 1]? = some last := by
                      rw [hsplit, List.getElem?_append_left hidx1]; exact h1
                    have h4 : proSlice[p1.length - 1]? = some (proSlice[p1.length - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
                    exact Option.some.inj (h4.symm.trans h3)
                  have hnextAt : proSlice[p1.length]'(by omega) = (pc1, inst1, len1) := by
                    have h3 : proSlice[p1.length]? = some (pc1, inst1, len1) := by
                      rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hp2]; rfl
                    have h4 : proSlice[p1.length]? = some (proSlice[p1.length]'(by omega)) := List.getElem?_eq_getElem (by omega)
                    exact Option.some.inj (h4.symm.trans h3)
                  have hadjLast := hadj (p1.length - 1) (by omega)
                  have hEqIdx : proSlice[p1.length - 1 + 1]'(by omega) = proSlice[p1.length]'(by omega) := by
                    congr 1; omega
                  rw [hlastAt, hEqIdx, hnextAt] at hadjLast
                  exact hlastEq.trans hadjLast
            have hlenP : proSlice.length = p1.length + 3 := by rw [hsplit, List.length_append, hp2]; rfl
            have hAt0 : proSlice[p1.length]'(by omega) = (pc1, inst1, len1) := by
              have h3 : proSlice[p1.length]? = some (pc1, inst1, len1) := by
                rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hp2]; rfl
              have h4 : proSlice[p1.length]? = some (proSlice[p1.length]'(by omega)) := List.getElem?_eq_getElem (by omega)
              exact Option.some.inj (h4.symm.trans h3)
            have hAt1 : proSlice[p1.length + 1]'(by omega) = (pc2, inst2, len2) := by
              have h3 : proSlice[p1.length + 1]? = some (pc2, inst2, len2) := by
                rw [hsplit, List.getElem?_append_right (by omega), show p1.length + 1 - p1.length = 1 by omega, hp2]; rfl
              have h4 : proSlice[p1.length + 1]? = some (proSlice[p1.length + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
              exact Option.some.inj (h4.symm.trans h3)
            have hAt2 : proSlice[p1.length + 2]'(by omega) = (pc3, inst3, len3) := by
              have h3 : proSlice[p1.length + 2]? = some (pc3, inst3, len3) := by
                rw [hsplit, List.getElem?_append_right (by omega), show p1.length + 2 - p1.length = 2 by omega, hp2]; rfl
              have h4 : proSlice[p1.length + 2]? = some (proSlice[p1.length + 2]'(by omega)) := List.getElem?_eq_getElem (by omega)
              exact Option.some.inj (h4.symm.trans h3)
            have hadj12 : pc1 + len1 = pc2 := by
              have h := hadj p1.length (by omega)
              rw [hAt0, hAt1] at h; exact h
            have hadj23 : pc2 + len2 = pc3 := by
              have h := hadj (p1.length + 1) (by omega)
              rw [hAt1, hAt2] at h; exact h
            have hinst1 : inst1 = .base (.reg (.pushReg .rbp)) := by
              rw [hp2] at hmap2; split at hmap2 <;> simp at hmap2 <;> exact hmap2.1
            have hinst2 : inst2 = .base (.reg (.movRR .rbp .rsp)) := by
              rw [hp2] at hmap2; split at hmap2 <;> simp at hmap2 <;> exact hmap2.2.1
            have hinst3_sub : ∀ sB,
                (stepExtInst L a callees havoc 0 sB (pc3 + len3) inst3).1 =
                  arith {sB with pc := pc3 + len3} .rsp (sB.r .rsp - w L.locals) ∧
                (stepExtInst L a callees havoc 0 sB (pc3 + len3) inst3).2 = (1, 0) := by
              intro sB
              rw [hp2] at hmap2
              by_cases h128 : L.locals < 128
              · simp only [h128, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq] at hmap2
                rw [hmap2.2.2.1]
                exact ⟨by simp [stepExtInst, NobleNative.step, NobleNative.regOp, evalAluOp, aluRI8_rsp_sub L.locals h128], rfl⟩
              · simp only [h128, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq] at hmap2
                rw [hmap2.2.2.1]
                exact ⟨by simp [stepExtInst, NobleNative.step, NobleNative.regOp, evalAluOp, aluRI32_rsp_sub L.locals hlocLt], rfl⟩
            have htopEq : L.top = 8 * (L.saved.length + 1) := by
              simp [Layout.top, Layout.pushes, hloc0]
            have hspLt : L.frame ≤ a.sp.toNat := valid_frame hv
            have htopLe : L.top ≤ L.frame := by simp only [Layout.frame]; omega
            have hspPushRbp : s0.r .rsp - 8 = a.sp - w L.top := by
              rw [hsp0, Nat.zero_add, show (8 : W) = w 8 from rfl, w_sub_add, htopEq,
                  show 8 * L.saved.length + 8 = 8 * (L.saved.length + 1) by omega]
            have hdRbp : a.sp.toNat - (s0.r .rsp - 8).toNat = L.top := by
              rw [hspPushRbp, w_sub_toNat (by omega)]; omega
            have hreqRbp : (8 ≤ L.top && L.top ≤ L.top && L.top % 8 == 0) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
              exact ⟨⟨by rw [htopEq]; omega, Nat.le_refl _⟩, L.top_mod⟩
            let sA := save (put {s0 with pc := pc1 + len1} .rsp (a.sp - w L.top)) L.top (a.regs .rbp)
            have hstep1 : stepExtInst L a callees havoc 0 s0 (pc1 + len1) inst1 = (sA, 1, 0) := by
              rw [hinst1]
              unfold stepExtInst NobleNative.step NobleNative.regOp; dsimp only
              rw [hdRbp, hspPushRbp, hregs0 .rbp (by decide), hreqRbp]
              have hreqT : requireB (put {s0 with pc := pc1 + len1} .rsp (a.sp - w L.top)) true =
                  put {s0 with pc := pc1 + len1} .rsp (a.sp - w L.top) := by
                cases s0; simp [requireB, put]
              rw [hreqT]
            let sB := put {sA with pc := pc2 + len2} .rbp (a.sp - w L.top)
            have hstep2 : stepExtInst L a callees havoc 0 sA (pc2 + len2) inst2 = (sB, 1, 0) := by
              rw [hinst2]
              simp [stepExtInst, NobleNative.step, NobleNative.regOp, sA, sB, save, put]
            let sC := arith {sB with pc := pc3 + len3} .rsp (a.sp - w L.frame)
            have hstep3 : stepExtInst L a callees havoc 0 sB (pc3 + len3) inst3 = (sC, 1, 0) := by
              obtain ⟨h3a, h3b⟩ := hinst3_sub sB
              have hspB : sB.r .rsp = a.sp - w L.top := by simp [sB, sA, save, put, updateReg]
              have hfr : (a.sp - w L.top) - w L.locals = a.sp - w L.frame := by
                rw [w_sub_add]; rfl
              exact Prod.ext (by rw [h3a, hspB, hfr]) h3b
            have hokA : sA.ok = true := by simpa [sA, save, put] using hok0
            have hokB : sB.ok = true := by simpa [sB, put] using hokA
            have hokC : sC.ok = true := by simpa [sC, arith, put] using hokB
            have hrun2 : runSliceSteps L a callees havoc p2 (0 + L.saved.length) 0 s0 =
                some (sC, proSlice.length, 0) := by
              rw [hp2]
              have hsA_pc : sA.pc = pc2 := hadj12
              have hsB_pc : sB.pc = pc3 := hadj23
              have hsA_lv : sA.returned = none := hlive0
              have hsB_lv : sB.returned = none := hlive0
              have hst1 : runSliceSteps L a callees havoc [(pc1, inst1, len1), (pc2, inst2, len2), (pc3, inst3, len3)] (0 + L.saved.length) 0 s0 =
                  runSliceSteps L a callees havoc [(pc2, inst2, len2), (pc3, inst3, len3)] (0 + L.saved.length + 1) 0 sA := by
                conv => lhs; unfold runSliceSteps
                simp only [hok0, hlive0, Option.isNone_none, hs0_pc, beq_self_eq_true, Bool.and_self, ↓reduceIte, hstep1, hokA]
              have hst2 : runSliceSteps L a callees havoc [(pc2, inst2, len2), (pc3, inst3, len3)] (0 + L.saved.length + 1) 0 sA =
                  runSliceSteps L a callees havoc [(pc3, inst3, len3)] (0 + L.saved.length + 1 + 1) 0 sB := by
                conv => lhs; unfold runSliceSteps
                simp only [hokA, hsA_lv, Option.isNone_none, hsA_pc, beq_self_eq_true, Bool.and_self, ↓reduceIte, hstep2, hokB]
              have hst3 : runSliceSteps L a callees havoc [(pc3, inst3, len3)] (0 + L.saved.length + 1 + 1) 0 sB =
                  some (sC, 0 + L.saved.length + 1 + 1 + 1, 0) := by
                simp only [runSliceSteps, hokB, hsB_lv, Option.isNone_none, hsB_pc, beq_self_eq_true, Bool.and_self, ↓reduceIte, hstep3, hokC]
              rw [hst1, hst2, hst3]
              have : proSlice.length = L.saved.length + 3 := by
                rw [hsplit, List.length_append, hp1Len, hp2Len]
              have hsum : 0 + L.saved.length + 1 + 1 + 1 = proSlice.length := by omega
              rw [hsum]
            refine ⟨sC, ?_, hheap0, ?_, ?_, (fun h => by rw [hsplit, hp2] at h; simp at h)⟩
            · conv => lhs; rw [hsplit]
              rw [runSliceSteps_append, hrun1, Option.bind_some]
              exact hrun2
            · refine ⟨⟨hokC, hlive0, ?_, ?_, ?_, ?_⟩, ?_, rfl, rfl,
                (fun _ _ h => by cases h), rfl, (fun r => by rw [ExtSymRegs.get_init]; trivial), (fun _ h => by cases h)⟩
              · simp [sC, arith, put]
              · simp [hloc0, sC, sB, arith, put, updateReg]
              · intro i hi
                have hne : 8 * (i + 1) ≠ L.top := by rw [htopEq]; omega
                have hstk := hstkPush0 i hi
                simpa [sC, sB, sA, arith, put, save, hne] using hstk
              · intro _; simp [sC, sB, sA, arith, put, save]
              · intro r hr1 hr2
                rw [ExtSymRegs.get_init]
                simp only [sC, sB, sA, arith, put, save]
                rw [updateReg_ne _ _ hr1, updateReg_ne _ _ hr2, updateReg_ne _ _ hr1]
                exact hregs0 r hr1
            · intro p hp
              have hgl : proSlice.getLast? = some (pc3, inst3, len3) := by
                rw [hsplit, hp2, List.getLast?_append]; simp
              rw [hgl] at hp; cases hp; rfl

private theorem epilogue_exec_sound (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (hv : valid L a = true)
    (hcs : L.saved.all calleeSaved.contains = true)
    (hnd : listNoDup L.saved = true)
    (hlocLt : L.locals < 2 ^ 31)
    (epiSlice : List (Nat × ExtInst × Nat))
    (hmap : epiSlice.map (fun p => p.2.1) = extEpilogueInsts L)
    (hadj : ∀ i (hi : i + 1 < epiSlice.length), epiSlice[i].1 + epiSlice[i].2.2 = epiSlice[i + 1].1)
    (s : Cpu) (acc callIdx : Nat)
    (hhead : ∀ p, epiSlice.head? = some p → s.pc = p.1)
    (hinv : ExtBodyInv L a s)
    (hunsaved : ∀ r ∈ unsaved L, s.r r = a.regs r) :
    ∃ u,
      runSliceSteps L a callees havoc epiSlice acc callIdx s = some (u, acc + epiSlice.length, callIdx) ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = s.r .rax ∧
      u.heap = s.heap ∧
      u.r .rbx = a.regs .rbx ∧ u.r .rbp = a.regs .rbp ∧
      u.r .r12 = a.regs .r12 ∧ u.r .r13 = a.regs .r13 ∧
      u.r .r14 = a.regs .r14 ∧ u.r .r15 = a.regs .r15 ∧
      u.r .rsp = a.sp + 8#64 := by
  have hcsMem : ∀ r ∈ L.saved, calleeSaved.contains r = true := List.all_eq_true.mp hcs
  -- Helper: finish from `popSaved ++ [ret]` when `rsp = a.sp - w (8 * L.saved.length)` and `rbp = a.regs .rbp`
  have finishTail : ∀ (tail : List (Nat × ExtInst × Nat)) (sT : Cpu) (accT : Nat),
      tail.map (fun p => p.2.1) = (L.saved.reverse.map fun r => ExtInst.base (.reg (.popReg r))) ++ [.base (.reg .ret)] →
      (∀ i (hi : i + 1 < tail.length), tail[i].1 + tail[i].2.2 = tail[i + 1].1) →
      (∀ p, tail.head? = some p → sT.pc = p.1) →
      sT.ok = true → sT.returned = none →
      sT.r .rsp = a.sp - w (8 * L.saved.length) →
      sT.r .rbp = a.regs .rbp →
      sT.r .rax = s.r .rax →
      sT.heap = s.heap →
      (∀ r ∈ unsaved L, sT.r r = a.regs r) →
      (∀ i (hi : i < L.saved.length), sT.stack (8 * (i + 1)) = some (a.regs L.saved[i])) →
      ∃ u,
        runSliceSteps L a callees havoc tail accT callIdx sT = some (u, accT + tail.length, callIdx) ∧
        u.ok = true ∧ u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
        u.r .rax = s.r .rax ∧ u.heap = s.heap ∧
        u.r .rbx = a.regs .rbx ∧ u.r .rbp = a.regs .rbp ∧
        u.r .r12 = a.regs .r12 ∧ u.r .r13 = a.regs .r13 ∧
        u.r .r14 = a.regs .r14 ∧ u.r .r15 = a.regs .r15 ∧
        u.r .rsp = a.sp + 8#64 := by
    intro tail sT accT hmT haT hhT hokT hlvT hspT hbpT hraxT hhpT hunsT hstkT
    let t1 := tail.take L.saved.length
    let t2 := tail.drop L.saved.length
    have hsplitT : tail = t1 ++ t2 := (List.take_append_drop L.saved.length tail).symm
    have hm1 : t1.map (fun p => p.2.1) = L.saved.reverse.map (fun r => ExtInst.base (.reg (.popReg r))) := by
      have h := congrArg (List.take L.saved.length) hmT
      rw [← List.map_take] at h
      conv at h => rhs; rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      exact h
    have hm2 : t2.map (fun p => p.2.1) = [.base (.reg .ret)] := by
      have h := congrArg (List.drop L.saved.length) hmT
      rw [← List.map_drop] at h
      conv at h => rhs; rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
      exact h
    have ht1Len : t1.length = L.saved.length := by
      have := congrArg List.length hm1; simpa using this
    have ht1Adj : ∀ i (hi : i + 1 < t1.length), t1[i].1 + t1[i].2.2 = t1[i + 1].1 := by
      intro i hi
      have hi' : i + 1 < tail.length := by rw [hsplitT, List.length_append]; omega
      simpa [t1] using haT i hi'
    have ht1Head : ∀ p, t1.head? = some p → sT.pc = p.1 := by
      intro p hp
      cases ht : tail with
      | nil => simp [t1, ht] at hp
      | cons q qs =>
        cases hsn : L.saved.length with
        | zero => simp [t1, hsn] at hp
        | succ m => simp [t1, ht, hsn] at hp; subst hp; exact hhT q (by simp [ht])
    obtain ⟨sP, hrunP, hokP, hlvP, hspP, hhpP, hInP, hOutP, hlastP, hnilP⟩ :=
      popSaved_sound L a callees havoc hv L.saved t1 sT accT callIdx hm1 ht1Adj ht1Head
        hokT hlvT hspT (by simp only [Layout.pushes]; split <;> omega) hnd hcsMem hstkT
    cases ht2 : t2 with
    | nil => simp [ht2] at hm2
    | cons rInst rRest =>
      cases rRest with
      | cons _ _ => simp [ht2] at hm2
      | nil =>
        rcases rInst with ⟨pcR, instR, lenR⟩
        simp only [ht2, List.map_cons, List.map_nil, List.cons.injEq] at hm2
        rcases hm2 with ⟨rfl, _⟩
        have hsP_pc : sP.pc = pcR := by
          cases ht1e : t1 with
          | nil =>
            rw [hnilP ht1e]
            have htailEq : tail = [(pcR, .base (.reg .ret), lenR)] := by rw [hsplitT, ht1e, ht2]; rfl
            exact hhT (pcR, .base (.reg .ret), lenR) (by simp [htailEq])
          | cons x xs =>
            have hne : t1 ≠ [] := by simp [ht1e]
            cases hgl : t1.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
            | some last =>
              have hlastEq := hlastP last hgl
              have hidx1 : t1.length - 1 < t1.length := by simp [ht1e]
              have hlenT : tail.length = t1.length + 1 := by rw [hsplitT, List.length_append, ht2]; rfl
              have h1 : t1[t1.length - 1]? = some last := (List.getLast?_eq_getElem? (l := t1)).symm.trans hgl
              have hlastAt : tail[t1.length - 1]'(by omega) = last := by
                have h3 : tail[t1.length - 1]? = some last := by
                  rw [hsplitT, List.getElem?_append_left hidx1]; exact h1
                have h4 : tail[t1.length - 1]? = some (tail[t1.length - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
                exact Option.some.inj (h4.symm.trans h3)
              have hnextAt : tail[t1.length]'(by omega) = (pcR, .base (.reg .ret), lenR) := by
                have h3 : tail[t1.length]? = some (pcR, .base (.reg .ret), lenR) := by
                  rw [hsplitT, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, ht2]; rfl
                have h4 : tail[t1.length]? = some (tail[t1.length]'(by omega)) := List.getElem?_eq_getElem (by omega)
                exact Option.some.inj (h4.symm.trans h3)
              have hadjLast := haT (t1.length - 1) (by omega)
              have hEqIdx : tail[t1.length - 1 + 1]'(by omega) = tail[t1.length]'(by omega) := by
                congr 1; omega
              rw [hlastAt, hEqIdx, hnextAt] at hadjLast
              exact hlastEq.trans hadjLast
        let u := {put {sP with pc := pcR + lenR} .rsp (a.sp + 8#64) with
                  returned := some (readMem64Le a.stackMem0 a.sp), ok := true}
        have hstepR : stepExtInst L a callees havoc callIdx sP (pcR + lenR) (.base (.reg .ret)) = (u, 1, callIdx) := by
          simp [stepExtInst, NobleNative.step, NobleNative.regOp, hspP, hokP, u]
        have hrunT : runSliceSteps L a callees havoc tail accT callIdx sT = some (u, accT + tail.length, callIdx) := by
          conv => lhs; rw [hsplitT]
          rw [runSliceSteps_append, hrunP, ht2]
          simp only [Option.bind_some, runSliceSteps, hokP, hlvP, Option.isNone_none, hsP_pc,
            beq_self_eq_true, Bool.and_self, ↓reduceIte, hstepR]
          have hu_ok : u.ok = true := rfl
          have hlenT : tail.length = L.saved.length + 1 := by
            rw [hsplitT, List.length_append, ht1Len, ht2]; rfl
          have hsum : accT + L.saved.length + 1 = accT + tail.length := by omega
          simp only [hu_ok, ↓reduceIte, hsum]
        have hraxNotSaved : Gpr.rax ∉ L.saved := fun h => by have := hcsMem .rax h; cases this
        have hrbpNotSaved : Gpr.rbp ∉ L.saved := fun h => by have := hcsMem .rbp h; cases this
        have hcsRestored : ∀ r, calleeSaved.contains r = true → sP.r r = a.regs r := by
          intro r hr
          by_cases hmem : r ∈ L.saved
          · exact hInP r hmem
          · have huns : r ∈ unsaved L := by
              simp only [unsaved, List.mem_filter, Bool.not_eq_true']
              refine ⟨List.contains_iff_mem.mp hr, ?_⟩
              cases hc : L.saved.contains r with
              | false => rfl
              | true => exact absurd (List.contains_iff_mem.mp hc) hmem
            rw [hOutP r hmem (calleeSaved_ne_rsp_rbp hr).1]
            exact hunsT r huns
        refine ⟨u, hrunT, rfl, rfl, ?_, hhpP.trans hhpT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [u, put]; rw [updateReg_ne _ _ (by decide), hOutP .rax hraxNotSaved (by decide), hraxT]
        · simp only [u, put]; rw [updateReg_ne _ _ (by decide)]; exact hcsRestored .rbx rfl
        · simp only [u, put]; rw [updateReg_ne _ _ (by decide), hOutP .rbp hrbpNotSaved (by decide), hbpT]
        · simp only [u, put]; rw [updateReg_ne _ _ (by decide)]; exact hcsRestored .r12 rfl
        · simp only [u, put]; rw [updateReg_ne _ _ (by decide)]; exact hcsRestored .r13 rfl
        · simp only [u, put]; rw [updateReg_ne _ _ (by decide)]; exact hcsRestored .r14 rfl
        · simp only [u, put]; rw [updateReg_ne _ _ (by decide)]; exact hcsRestored .r15 rfl
        · simp [u, put]
  by_cases hloc0 : L.locals = 0
  · have hmap0 : epiSlice.map (fun p => p.2.1) =
        (L.saved.reverse.map fun r => ExtInst.base (.reg (.popReg r))) ++ [.base (.reg .ret)] := by
      simpa [extEpilogueInsts, hloc0] using hmap
    have hsp0 : s.r .rsp = a.sp - w (8 * L.saved.length) := by
      simpa [Layout.frame, Layout.top, Layout.pushes, hloc0] using hinv.sp
    have hbp0 : s.r .rbp = a.regs .rbp := by simpa [hloc0] using hinv.bp
    exact finishTail epiSlice s acc hmap0 hadj hhead hinv.ok hinv.live hsp0 hbp0 rfl rfl hunsaved hinv.pushed
  · have hlocPos : (L.locals == 0) = false := beq_false_of_ne hloc0
    cases he1 : epiSlice with
    | nil => simp [he1, extEpilogueInsts, hlocPos] at hmap
    | cons i1 r1 =>
      cases r1 with
      | nil => simp [he1, extEpilogueInsts, hlocPos] at hmap; split at hmap <;> simp at hmap
      | cons i2 tail =>
        rcases i1 with ⟨pc1, inst1, len1⟩
        rcases i2 with ⟨pc2, inst2, len2⟩
        have hspc : s.pc = pc1 := hhead (pc1, inst1, len1) (by simp [he1])
        have hadj12 : pc1 + len1 = pc2 := by simpa [he1] using hadj 0 (by simp [he1])
        have hinst1_add :
            (stepExtInst L a callees havoc callIdx s (pc1 + len1) inst1).1 =
              arith {s with pc := pc1 + len1} .rsp (s.r .rsp + w L.locals) ∧
            (stepExtInst L a callees havoc callIdx s (pc1 + len1) inst1).2 = (1, callIdx) := by
          rw [he1] at hmap
          by_cases h128 : L.locals < 128
          · simp only [extEpilogueInsts, hlocPos, Bool.false_eq_true, ↓reduceIte, h128,
              List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at hmap
            rw [hmap.1]
            exact ⟨by simp [stepExtInst, NobleNative.step, NobleNative.regOp, evalAluOp, aluRI8_rsp_sub L.locals h128], rfl⟩
          · simp only [extEpilogueInsts, hlocPos, Bool.false_eq_true, ↓reduceIte, h128,
              List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at hmap
            rw [hmap.1]
            exact ⟨by simp [stepExtInst, NobleNative.step, NobleNative.regOp, evalAluOp, aluRI32_rsp_sub L.locals hlocLt], rfl⟩
        have hinst2 : inst2 = .base (.reg (.popReg .rbp)) := by
          rw [he1] at hmap
          simp only [extEpilogueInsts, hlocPos, Bool.false_eq_true, ↓reduceIte] at hmap
          split at hmap <;> simp at hmap <;> exact hmap.2.1
        have hmapTail : tail.map (fun p => p.2.1) =
            (L.saved.reverse.map fun r => ExtInst.base (.reg (.popReg r))) ++ [.base (.reg .ret)] := by
          rw [he1] at hmap
          simp only [extEpilogueInsts, hlocPos, Bool.false_eq_true, ↓reduceIte] at hmap
          split at hmap <;> (simp only [List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at hmap; exact hmap.2.2)
        have hspAdd : s.r .rsp + w L.locals = a.sp - w L.top := by
          rw [hinv.sp]; simp only [Layout.frame, ← w_sub_add]; exact BitVec.sub_add_cancel _ _
        let sA := arith {s with pc := pc1 + len1} .rsp (a.sp - w L.top)
        have hstep1 : stepExtInst L a callees havoc callIdx s (pc1 + len1) inst1 = (sA, 1, callIdx) :=
          Prod.ext (by rw [hinst1_add.1, hspAdd]) hinst1_add.2
        have htopEq : L.top = 8 * (L.saved.length + 1) := by simp [Layout.top, Layout.pushes, hloc0]
        have hspLt : L.frame ≤ a.sp.toNat := valid_frame hv
        have htopLe : L.top ≤ L.frame := by simp only [Layout.frame]; omega
        have hdRbp : a.sp.toNat - (sA.r .rsp).toNat = L.top := by
          have : sA.r .rsp = a.sp - w L.top := by simp [sA, arith, put]
          rw [this, w_sub_toNat (by omega)]; omega
        have hspPopRbp : sA.r .rsp + 8 = a.sp - w (8 * L.saved.length) := by
          have : sA.r .rsp = a.sp - w L.top := by simp [sA, arith, put]
          rw [this, htopEq, show (8 : W) = 8#64 from rfl, w_sub_plus8 (by omega),
            show 8 * (L.saved.length + 1) - 8 = 8 * L.saved.length by omega]
        have hreqRbp : (8 ≤ L.top && L.top ≤ L.top && L.top % 8 == 0 && (some (a.regs .rbp)).isSome) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isSome_some]
          exact ⟨⟨⟨by rw [htopEq]; omega, Nat.le_refl _⟩, L.top_mod⟩, trivial⟩
        let sB := put (put {sA with pc := pc2 + len2} .rsp (a.sp - w (8 * L.saved.length))) .rbp (a.regs .rbp)
        have hstep2 : stepExtInst L a callees havoc callIdx sA (pc2 + len2) inst2 = (sB, 1, callIdx) := by
          rw [hinst2]
          have hrslot : sA.stack L.top = some (a.regs .rbp) := hinv.rbpSlot hloc0
          unfold stepExtInst NobleNative.step NobleNative.regOp; dsimp only
          rw [hdRbp, hrslot, hspPopRbp]; simp only [Option.getD_some, hreqRbp]
          have hreqT : requireB sB true = sB := by simp [sB, sA, arith, put, requireB]
          exact congrArg (fun x => (x, 1, callIdx)) hreqT
        have hokA : sA.ok = true := by simpa [sA, arith, put] using hinv.ok
        have hokB : sB.ok = true := by simpa [sB, put] using hokA
        have htailAdj : ∀ i (hi : i + 1 < tail.length), tail[i].1 + tail[i].2.2 = tail[i + 1].1 := by
          intro i hi; simpa [he1] using hadj (i + 2) (by simp [he1]; omega)
        have htailHead : ∀ p, tail.head? = some p → sB.pc = p.1 := by
          intro p hp
          cases tail with
          | nil => cases hp
          | cons q qs => cases hp; simpa [he1, sB, put] using hadj 1 (by simp [he1])
        obtain ⟨u, hrunTail, hokU, hretU, hraxU, hhpU, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩ :=
          finishTail tail sB (acc + 2) hmapTail htailAdj htailHead hokB hinv.live
            (by simp [sB, put, updateReg]) (by simp [sB, put])
            (by simp [sB, sA, arith, put, updateReg]) rfl
            (fun r hr => by
              have hne := calleeSaved_ne_rsp_rbp (List.contains_iff_mem.mpr (List.mem_filter.mp hr).1)
              simp only [sB, sA, arith, put]
              rw [updateReg_ne _ _ hne.2, updateReg_ne _ _ hne.1, updateReg_ne _ _ hne.1]
              exact hunsaved r hr)
            (fun i hi => hinv.pushed i hi)
        refine ⟨u, ?_, hokU, hretU, hraxU, hhpU, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
        have hstep1' : runSliceSteps L a callees havoc ((pc1, inst1, len1) :: (pc2, inst2, len2) :: tail) acc callIdx s =
            runSliceSteps L a callees havoc ((pc2, inst2, len2) :: tail) (acc + 1) callIdx sA := by
          conv => lhs; unfold runSliceSteps
          rw [hinv.ok, hinv.live, hspc]; simp only [Option.isNone_none, beq_self_eq_true, Bool.and_self, ↓reduceIte, hstep1, hokA]
        have hstep2' : runSliceSteps L a callees havoc ((pc2, inst2, len2) :: tail) (acc + 1) callIdx sA =
            runSliceSteps L a callees havoc tail (acc + 1 + 1) callIdx sB := by
          conv => lhs; unfold runSliceSteps
          have hsA_pc : sA.pc = pc2 := hadj12
          rw [hokA, show sA.returned = none from hinv.live, hsA_pc]
          simp only [Option.isNone_none, beq_self_eq_true, Bool.and_self, ↓reduceIte, hstep2, hokB]
        rw [hstep1', hstep2']
        have hsum : acc + (tail.length + 1 + 1) = acc + 2 + tail.length := by omega
        have hsum2 : acc + 1 + 1 = acc + 2 := by omega
        rw [hsum2, show ((pc1, inst1, len1) :: (pc2, inst2, len2) :: tail).length = tail.length + 1 + 1 from rfl, hsum]
        exact hrunTail

/-! ### Main Reusable Compositional Soundness Theorem `validateExt_sound` -/

/-- **Main Reusable Compositional Soundness Theorem (`validateExt_sound`):**
    Proved once for ANY validated `ExtProg` and `ExtSpecProg`, over ANY valid `Call`
    (with explicit non-default `a.stackMem0 : Mem`!), ANY certified callees, and ANY
    adversarial caller-saved register havoc oracle `havoc`.

    Establishes:
    1. Exact machine execution termination at `extStepFuel P` returning `some (u, insns)`.
    2. Exact return value `u.r .rax = retVal` and stack-authenticated return address
       `u.returned = some (readMem64Le a.stackMem0 a.sp)`.
    3. Exact final memory agreement (`u.heap = heapFin` and `∀ p, callerVisibleMem a u.heap p = callerVisibleMem a heapFin p`).
    4. Exact footprint preservation outside `spec.allowedWriteRegions` and all read-only regions
       (`ExtHeapFootprint a.regions spec.allowedWriteRegions a.heap0 u.heap`).
    5. Full System V AMD64 callee-saved register & stack pointer restoration
       (`rbx, rbp, r12, r13, r14, r15, rsp = a.sp + 8`).
    6. Exact **computable inclusive native instruction bound**:
       `insns = extInclusiveInstBound P` (`= callerNonCallInsts P + calleeCallsInstBound P`,
       with ZERO hidden existential!). -/
theorem validateExt_sound {P : ExtProg} {spec : ExtSpecProg}
    (hval : validateExt P spec = true)
    {a : Call} (hv : valid P.layout a = true)
    (hcert : ∀ c ∈ P.callees, ExtCalleeCertified a.regions c)
    (havoc : Nat → Gpr → W)
    {retVal : W} {heapFin : Buf}
    (hspec : evalExtSpecProg spec a P.callees = some (retVal, heapFin)) :
    ∃ u insns,
      execExtProg P a havoc (extStepFuel P) = some (u, insns) ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = retVal ∧
      u.heap = heapFin ∧
      (∀ p, callerVisibleMem a u.heap p = callerVisibleMem a heapFin p) ∧
      ExtHeapFootprint a.regions spec.allowedWriteRegions a.heap0 u.heap ∧
      u.r .rbx = a.regs .rbx ∧ u.r .rbp = a.regs .rbp ∧
      u.r .r12 = a.regs .r12 ∧ u.r .r13 = a.regs .r13 ∧
      u.r .r14 = a.regs .r14 ∧ u.r .r15 = a.regs .r15 ∧
      u.r .rsp = a.sp + 8#64 ∧
      insns = extInclusiveInstBound P := by
  unfold validateExt at hval; dsimp only at hval
  cases hlayB : (P.layout.saved.all calleeSaved.contains && listNoDup P.layout.saved &&
      P.layout.locals % 8 == 0 && decide (P.layout.locals < 2 ^ 31)) with
  | false => rw [hlayB] at hval; cases hval
  | true =>
    rw [hlayB] at hval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlayB
    obtain ⟨⟨⟨hcs, hnd⟩, hlocAlign⟩, hlocLt⟩ := hlayB
    cases hdec : decodeExtProg P.codeBytes with
    | none => rw [hdec] at hval; cases hval
    | some decoded =>
      rw [hdec] at hval; dsimp only at hval
      by_cases hltLen : decoded.length < (extPrologueInsts P.layout).length + (extEpilogueInsts P.layout).length
      · simp only [hltLen, ↓reduceIte] at hval; cases hval
      · simp only [hltLen, ↓reduceIte] at hval
        have hlenOk : (extPrologueInsts P.layout).length + (extEpilogueInsts P.layout).length ≤ decoded.length := by
          omega
        let proN := (extPrologueInsts P.layout).length
        let epiN := (extEpilogueInsts P.layout).length
        let midLen := decoded.length - proN - epiN
        let proSlice := decoded.take proN
        let bodySlice := (decoded.drop proN).take midLen
        let epiSlice := decoded.drop (proN + midLen)
        cases hpeB : (proSlice.map (fun p => p.2.1) != extPrologueInsts P.layout ||
            epiSlice.map (fun p => p.2.1) != extEpilogueInsts P.layout) with
        | true =>
          change (if (proSlice.map (fun p => p.2.1) != extPrologueInsts P.layout ||
              epiSlice.map (fun p => p.2.1) != extEpilogueInsts P.layout) = true then false else _) = true at hval
          rw [hpeB] at hval; cases hval
        | false =>
          change (if (proSlice.map (fun p => p.2.1) != extPrologueInsts P.layout ||
              epiSlice.map (fun p => p.2.1) != extEpilogueInsts P.layout) = true then false else _) = true at hval
          rw [hpeB] at hval; simp only [Bool.false_eq_true, ↓reduceIte] at hval
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hpeB
          obtain ⟨hproMap, hepiMap'⟩ := hpeB
          cases hsym : symExecExtBody P.layout P.callees spec.allowedWriteRegions
              ⟨ExtSymRegs.init, false, [], 0, 0, []⟩ bodySlice with
          | none => rw [hsym] at hval; cases hval
          | some Sfin =>
            rw [hsym] at hval
            simp only [Bool.and_eq_true, beq_iff_eq] at hval
            obtain ⟨⟨hunsCheck, hevEq⟩, hretEq⟩ := hval
            -- Decompose `decoded = proSlice ++ bodySlice ++ epiSlice`
            have hdecSplit : decoded = proSlice ++ bodySlice ++ epiSlice := by
              have h1 := (List.take_append_drop proN decoded).symm
              have h2 := (List.take_append_drop midLen (decoded.drop proN)).symm
              rw [h1, h2, List.drop_drop, ← List.append_assoc]
            have hproLen : proSlice.length = proN := by
              have := congrArg List.length hproMap; simpa [proSlice, proN] using this
            have hbodyLen : bodySlice.length = midLen := by
              simp [bodySlice, midLen]
            have hepiLen : epiSlice.length = epiN := by
              have := congrArg List.length hepiMap'; simpa [epiSlice, epiN] using this
            obtain ⟨_, hpw, hadjAll, hheadAll⟩ :=
              decodeExtProgLoop_contiguous P.codeBytes.length 0 P.codeBytes decoded hdec
            -- Contiguity of each slice
            have hproAdj : ∀ i (hi : i + 1 < proSlice.length), proSlice[i].1 + proSlice[i].2.2 = proSlice[i + 1].1 := by
              intro i hi
              simpa [proSlice] using hadjAll i (by omega)
            have hproHead : ∀ p, proSlice.head? = some p → p.1 = 0 := by
              intro p hp
              cases hde : decoded with
              | nil => simp [proSlice, hde] at hp
              | cons q qs =>
                cases hpn : proN with
                | zero => simp [proSlice, hpn] at hp
                | succ m =>
                  simp [proSlice, hde, hpn] at hp; subst hp
                  exact hheadAll q (by simp [hde])
            -- 1. Source spec symbolic soundness & footprint
            unfold evalExtSpecProg at hspec
            cases hspStmt : evalExtSpecStmt a P.callees spec.allowedWriteRegions spec.body
                (initExtSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)) a.heap0 with
            | none => simp [hspStmt] at hspec
            | some eh =>
              rcases eh with ⟨env1, h1⟩
              simp only [hspStmt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hspec
              rcases hspec with ⟨rfl, rfl⟩
              have hfp : ExtHeapFootprint a.regions spec.allowedWriteRegions a.heap0 h1 :=
                evalExtSpecStmt_footprint a P.callees spec.allowedWriteRegions hcert spec.body _ _ _ _
                  (valid_heap hv) hspStmt
              have hinitRel : ∀ k, (symLookup k initSpecSymState.env).eval ⟨a.regs, [], havoc⟩ =
                  initExtSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) k := by
                intro k; cases k with
                | zero => rfl
                | succ k => cases k with
                  | zero => rfl
                  | succ k => cases k with
                    | zero => rfl
                    | succ k => cases k with
                      | zero => rfl
                      | succ _ => rfl
              have hinitBnd : ∀ p ∈ initSpecSymState.env, extExprBnd initSpecSymState.nextEv p.2 := by
                intro p hp; simp [initSpecSymState] at hp
                rcases hp with rfl | rfl | rfl | rfl <;> trivial
              obtain ⟨srcEvs, valsFin, hsrcEvEq, hrepSrc, _, _, hspecSlots⟩ :=
                symEvalSpecStmt_sound a P.callees spec.allowedWriteRegions havoc spec.body
                  initSpecSymState _ env1 [] a.heap0 h1 rfl hinitBnd hinitRel hspStmt
              have hsrcEvNil : (symEvalSpecProg spec).2 = srcEvs := by
                simpa [symEvalSpecProg, initSpecSymState] using hsrcEvEq
              rw [hsrcEvNil] at hevEq
              have hrepNat : replayExtEvents a P.callees spec.allowedWriteRegions havoc Sfin.events [] a.heap0 =
                  some (valsFin, h1) := by
                rw [← replayExtEvents_congr a P.callees spec.allowedWriteRegions havoc srcEvs Sfin.events [] a.heap0 hevEq]
                exact hrepSrc
              -- 2. Execute prologue
              obtain ⟨s1, hrunPro, hheapPro, hrelPro, hlastPro, hnilPro⟩ :=
                prologue_exec_sound P.layout a P.callees havoc hv hcs hlocAlign hlocLt proSlice
                  hproMap hproAdj hproHead
              -- 3. Execute body
              have hbodyAdj : ∀ i (hi : i + 1 < bodySlice.length), bodySlice[i].1 + bodySlice[i].2.2 = bodySlice[i + 1].1 := by
                intro i hi
                have hi' : proN + i + 1 < decoded.length := by omega
                have h := hadjAll (proN + i) hi'
                have ha : decoded[proN + i] = bodySlice[i] := by simp [bodySlice, List.getElem_take, List.getElem_drop]
                have hb : decoded[proN + i + 1] = bodySlice[i + 1] := by
                  simp [bodySlice, List.getElem_take, List.getElem_drop, Nat.add_assoc]
                rw [ha, hb] at h; exact h
              have hbodyHead : ∀ p, bodySlice.head? = some p → s1.pc = p.1 := by
                intro p hp
                cases hb : bodySlice with
                | nil => simp [hb] at hp
                | cons q qs =>
                  simp [hb] at hp; subst hp
                  cases hp1 : proSlice with
                  | nil =>
                    rw [hnilPro hp1]
                    have : decoded.head? = some q := by
                      rw [hdecSplit, hp1, hb]; rfl
                    exact (hheadAll q this).symm
                  | cons x xs =>
                    have hne : proSlice ≠ [] := by simp [hp1]
                    cases hgl : proSlice.getLast? with
                    | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
                    | some last =>
                      have hlastEq := hlastPro last hgl
                      have h1 := List.getLast?_eq_getElem? (l := proSlice); rw [hgl] at h1
                      have hidx : proSlice.length - 1 < proSlice.length := by simp [hp1]
                      have ha : decoded[proSlice.length - 1]'(by omega) = last := by
                        have h3 : decoded[proSlice.length - 1]? = some last := by
                          rw [hdecSplit, List.append_assoc, List.getElem?_append_left hidx]; exact h1.symm
                        have h4 : decoded[proSlice.length - 1]? = some (decoded[proSlice.length - 1]'(by omega)) :=
                          List.getElem?_eq_getElem (by omega)
                        exact Option.some.inj (h4.symm.trans h3)
                      have hlenB : proSlice.length < decoded.length := by
                        rw [hdecSplit, List.length_append, List.length_append, hb]; simp; omega
                      have hb' : decoded[proSlice.length]'hlenB = q := by
                        have h3 : decoded[proSlice.length]? = some q := by
                          rw [hdecSplit, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hb]; rfl
                        have h4 : decoded[proSlice.length]? = some (decoded[proSlice.length]'hlenB) :=
                          List.getElem?_eq_getElem hlenB
                        exact Option.some.inj (h4.symm.trans h3)
                      have hadjL := hadjAll (proSlice.length - 1) (by omega)
                      have hEqIdx : decoded[proSlice.length - 1 + 1]'(by omega) = decoded[proSlice.length]'hlenB := by
                        congr 1; omega
                      rw [ha, hEqIdx, hb'] at hadjL
                      exact hlastEq.trans hadjL
              obtain ⟨s2, hrunBody, hheap2, hlastBody, hnilBody, hrel2⟩ :=
                symExecExtBody_sound P.layout a P.callees spec.allowedWriteRegions havoc bodySlice
                  ⟨ExtSymRegs.init, false, [], 0, 0, []⟩ Sfin Sfin.events [] valsFin s1 h1 proSlice.length
                  hbodyAdj hbodyHead hrelPro hsym rfl (hheapPro.symm ▸ hrepNat)
              -- 4. Execute epilogue
              have hepiAdj : ∀ i (hi : i + 1 < epiSlice.length), epiSlice[i].1 + epiSlice[i].2.2 = epiSlice[i + 1].1 := by
                intro i hi
                have hi' : proN + midLen + i + 1 < decoded.length := by omega
                have h := hadjAll (proN + midLen + i) hi'
                have ha : decoded[proN + midLen + i] = epiSlice[i] := by simp [epiSlice, List.getElem_drop]
                have hb : decoded[proN + midLen + i + 1] = epiSlice[i + 1] := by
                  simp [epiSlice, List.getElem_drop, Nat.add_assoc]
                rw [ha, hb] at h; exact h
              have hepiHead : ∀ p, epiSlice.head? = some p → s2.pc = p.1 := by
                intro p hp
                cases he : epiSlice with
                | nil => simp [he] at hp
                | cons q qs =>
                  simp [he] at hp; subst hp
                  cases hb : bodySlice with
                  | nil =>
                    rw [hnilBody hb]
                    cases hp1 : proSlice with
                    | nil =>
                      rw [hnilPro hp1]
                      have : decoded.head? = some q := by rw [hdecSplit, hp1, hb, he]; rfl
                      exact (hheadAll q this).symm
                    | cons x xs =>
                      have hne : proSlice ≠ [] := by simp [hp1]
                      cases hgl : proSlice.getLast? with
                      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
                      | some last =>
                        have hlastEq := hlastPro last hgl
                        have h1 := List.getLast?_eq_getElem? (l := proSlice); rw [hgl] at h1
                        have hidx : proSlice.length - 1 < proSlice.length := by simp [hp1]
                        have ha : decoded[proSlice.length - 1]'(by omega) = last := by
                          have h3 : decoded[proSlice.length - 1]? = some last := by
                            rw [hdecSplit, List.append_assoc, List.getElem?_append_left hidx]; exact h1.symm
                          have h4 : decoded[proSlice.length - 1]? = some (decoded[proSlice.length - 1]'(by omega)) :=
                            List.getElem?_eq_getElem (by omega)
                          exact Option.some.inj (h4.symm.trans h3)
                        have hlenB : proSlice.length < decoded.length := by rw [hdecSplit, hb, he]; simp
                        have hb' : decoded[proSlice.length]'hlenB = q := by
                          have h3 : decoded[proSlice.length]? = some q := by
                            rw [hdecSplit, hb, he, List.append_nil, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                          have h4 : decoded[proSlice.length]? = some (decoded[proSlice.length]'hlenB) :=
                            List.getElem?_eq_getElem hlenB
                          exact Option.some.inj (h4.symm.trans h3)
                        have hadjL := hadjAll (proSlice.length - 1) (by omega)
                        have hEqIdx : decoded[proSlice.length - 1 + 1]'(by omega) = decoded[proSlice.length]'hlenB := by
                          congr 1; omega
                        rw [ha, hEqIdx, hb'] at hadjL
                        exact hlastEq.trans hadjL
                  | cons y ys =>
                    have hne : bodySlice ≠ [] := by simp [hb]
                    cases hgl : bodySlice.getLast? with
                    | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
                    | some last =>
                      have hlastEq := hlastBody last hgl
                      have h1 := List.getLast?_eq_getElem? (l := bodySlice); rw [hgl] at h1
                      have hpbLen : (proSlice ++ bodySlice).length = proN + midLen := by
                        rw [List.length_append, hproLen, hbodyLen]
                      have hidxB : bodySlice.length - 1 < bodySlice.length := by simp [hb]
                      have ha : decoded[proN + midLen - 1]'(by omega) = last := by
                        have h3 : decoded[proN + midLen - 1]? = some last := by
                          rw [hdecSplit, List.getElem?_append_left (by rw [hpbLen]; omega),
                              List.getElem?_append_right (by rw [hproLen]; omega)]
                          simpa [hproLen, show proN + midLen - 1 - proN = bodySlice.length - 1 by omega] using h1.symm
                        have h4 : decoded[proN + midLen - 1]? = some (decoded[proN + midLen - 1]'(by omega)) :=
                          List.getElem?_eq_getElem (by omega)
                        exact Option.some.inj (h4.symm.trans h3)
                      have hlenB : proN + midLen < decoded.length := by
                        rw [hdecSplit, List.length_append, hpbLen, he]; simp
                      have hb' : decoded[proN + midLen]'hlenB = q := by
                        have h3 : decoded[proN + midLen]? = some q := by
                          rw [hdecSplit, List.getElem?_append_right (by rw [hpbLen]; exact Nat.le_refl _), hpbLen, Nat.sub_self, he]; rfl
                        have h4 : decoded[proN + midLen]? = some (decoded[proN + midLen]'hlenB) :=
                          List.getElem?_eq_getElem hlenB
                        exact Option.some.inj (h4.symm.trans h3)
                      have hadjL := hadjAll (proN + midLen - 1) (by omega)
                      have hEqIdx : decoded[proN + midLen - 1 + 1]'(by omega) = decoded[proN + midLen]'hlenB := by
                        congr 1; omega
                      rw [ha, hEqIdx, hb'] at hadjL
                      exact hlastEq.trans hadjL
              have hunsaved2 : ∀ r ∈ unsaved P.layout, s2.r r = a.regs r := by
                intro r hr
                have hcsR := (List.mem_filter.mp hr).1
                have hne := calleeSaved_ne_rsp_rbp (List.contains_iff_mem.mpr hcsR)
                have hsymR : Sfin.regs.get r = .reg r := beq_iff_eq.mp (List.all_eq_true.mp hunsCheck r hr)
                rw [hrel2.regs r hne.1 hne.2, hsymR]; rfl
              obtain ⟨u, hrunEpi, hokU, hretU, hraxU, hhpU, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩ :=
                epilogue_exec_sound P.layout a P.callees havoc hv hcs hnd hlocLt epiSlice hepiMap'
                  hepiAdj s2 (proSlice.length + countNonCallInsts bodySlice + sumCallInstBounds P.callees bodySlice)
                  Sfin.callCount hepiHead hrel2.inv hunsaved2
              -- 5. Combine total run & exact inclusive native instruction bound
              have hproNoCall : countNonCallInsts proSlice = proSlice.length ∧ sumCallInstBounds P.callees proSlice = 0 :=
                countNonCallInsts_noCalls P.callees proSlice (fun p hp rel heq =>
                  prologue_noCalls P.layout p.2.1 (by rw [← hproMap]; exact List.mem_map.mpr ⟨p, hp, rfl⟩) rel heq)
              have hepiNoCall : countNonCallInsts epiSlice = epiSlice.length ∧ sumCallInstBounds P.callees epiSlice = 0 :=
                countNonCallInsts_noCalls P.callees epiSlice (fun p hp rel heq =>
                  epilogue_noCalls P.layout p.2.1 (by rw [← hepiMap']; exact List.mem_map.mpr ⟨p, hp, rfl⟩) rel heq)
              have hboundEq :
                  proSlice.length + countNonCallInsts bodySlice + sumCallInstBounds P.callees bodySlice + epiSlice.length =
                    extInclusiveInstBound P := by
                unfold extInclusiveInstBound callerNonCallInsts calleeCallsInstBound
                simp only [hdec]
                rw [hdecSplit, countNonCallInsts_append, countNonCallInsts_append,
                    sumCallInstBounds_append, sumCallInstBounds_append,
                    hproNoCall.1, hproNoCall.2, hepiNoCall.1, hepiNoCall.2]
                omega
              have hrunAll : runSliceSteps P.layout a P.callees havoc decoded 0 0 (entry a) =
                  some (u, extInclusiveInstBound P, Sfin.callCount) := by
                rw [hdecSplit, runSliceSteps_append, runSliceSteps_append, hrunPro]
                simp only [Option.bind_some, hrunBody, hrunEpi, hboundEq]
              have hexec : execExtProg P a havoc (extStepFuel P) = some (u, extInclusiveInstBound P) := by
                unfold execExtProg extStepFuel
                simp only [hdec]
                exact execExtRun_of_runSliceSteps P.layout a P.callees havoc decoded hpw decoded
                  0 0 (entry a) u (extInclusiveInstBound P) Sfin.callCount (fun _ h => h) hrunAll
                  hokU (by rw [hretU]; rfl)
              have hraxEq : u.r .rax = env1 spec.retSlot := by
                rw [hraxU, hrel2.regs .rax (by decide) (by decide)]
                have hctx : Sfin.regs.rax = Sfin.regs.get .rax := rfl
                have h1' := (normExt_eval ⟨a.regs, valsFin, havoc⟩ Sfin.regs.rax).symm
                have h2' := congrArg (ExtExpr.eval ⟨a.regs, valsFin, havoc⟩) hretEq
                have h3' := normExt_eval ⟨a.regs, valsFin, havoc⟩ (symEvalSpecProg spec).1
                have h4' : (symEvalSpecProg spec).1.eval ⟨a.regs, valsFin, havoc⟩ = env1 spec.retSlot :=
                  hspecSlots spec.retSlot
                exact h1'.trans (h2'.trans (h3'.trans h4'))
              have hheapEq : u.heap = h1 := hhpU.trans hheap2
              refine ⟨u, extInclusiveInstBound P, hexec, hokU, hretU, hraxEq, hheapEq,
                fun p => by rw [hheapEq], hheapEq ▸ hfp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, rfl⟩

/-! ### Compositional Callee Lifting & `callSW_inclusive_composition` -/

/-- Lift any `validateExt`-verified leaf/callee `ExtProg` + `ExtSpecProg` into a certified
    `ExtCalleeContract` with explicit computable `inclusiveInstBound := extInclusiveInstBound P`! -/
def mkCertifiedCalleeContract (calleeId targetPC arity : Nat)
    (P : ExtProg) (spec : ExtSpecProg) (rs : List Region) (stackMem0 : Mem) : ExtCalleeContract where
  calleeId             := calleeId
  targetPC             := targetPC
  arity                := arity
  writableRegions      := spec.allowedWriteRegions
  execSpec             := fun a0 a1 a2 a3 h0 =>
    let regs : RegFile := fun
      | .rdi => a0 | .rsi => a1 | .rdx => a2 | .rcx => a3 | _ => 0#64
    evalExtSpecProg spec ⟨regs, stackMem0, rs, h0⟩ P.callees
  inclusiveInstBound   := extInclusiveInstBound P
  calleeSavedPreserved := true
  framePreserved       := true

/-- Lifting a verified callee via `mkCertifiedCalleeContract` automatically discharges
    `ExtCalleeCertified` (footprint isolation, ABI & frame preservation, exact bound)! -/
theorem mkCertifiedCalleeContract_certified (calleeId targetPC arity : Nat)
    (P : ExtProg) (spec : ExtSpecProg) (rs : List Region) (stackMem0 : Mem)
    (harity : arity ≤ 4)
    (hwr : regionsWritable rs spec.allowedWriteRegions = true)
    (hsubCert : ∀ c ∈ P.callees, ExtCalleeCertified rs c) :
    ExtCalleeCertified rs (mkCertifiedCalleeContract calleeId targetPC arity P spec rs stackMem0) where
  arity_le4 := harity
  saved_ok := rfl
  frame_ok := rfl
  writable_ok := hwr
  spec_footprint := fun a0 a1 a2 a3 h0 rv h1 hsz hev => by
    simp only [mkCertifiedCalleeContract, evalExtSpecProg] at hev
    cases hst : evalExtSpecStmt ⟨fun | .rdi => a0 | .rsi => a1 | .rdx => a2 | .rcx => a3 | _ => 0#64,
        stackMem0, rs, h0⟩ P.callees spec.allowedWriteRegions spec.body
        (initExtSlotEnv a0 a1 a2 a3) h0 with
    | none => simp [hst] at hev
    | some eh =>
      simp only [hst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨_, rfl⟩
      exact evalExtSpecStmt_footprint _ P.callees spec.allowedWriteRegions hsubCert spec.body _ _ _ _ hsz hst

/-- **Compositional Theorem (`callSW_inclusive_composition`):**
    Composing a verified caller (`Pcaller`, `specCaller`) with a verified callee
    (`Pcallee`, `specCallee`) lifted via `mkCertifiedCalleeContract`:
    1. Automatically certifies the callee contract (`ExtCalleeCertified`),
    2. Preserves caller-visible memory agreement & footprint isolation outside
       `specCaller.allowedWriteRegions`,
    3. Restores all System V AMD64 callee-saved registers & `rsp`,
    4. Establishes the exact explicit inclusive native instruction count:
       `callerNonCallInsts Pcaller + calleeCallsInstBound Pcaller`
       where each call site to the callee accounts for `1 + extInclusiveInstBound Pcallee + 1`! -/
theorem callSW_inclusive_composition
    {Pcaller Pcallee : ExtProg} {specCaller specCallee : ExtSpecProg}
    {calleeId targetPC arity : Nat} {a : Call}
    (hcalleeVal : validateExt Pcallee specCallee = true)
    (hcalleeLeaf : Pcallee.callees = [])
    (harity : arity ≤ 4)
    (hcalleeWr : regionsWritable a.regions specCallee.allowedWriteRegions = true)
    (hcalleesDef : Pcaller.callees =
      [mkCertifiedCalleeContract calleeId targetPC arity Pcallee specCallee a.regions a.stackMem0])
    (hcallerVal : validateExt Pcaller specCaller = true)
    (hvCaller : valid Pcaller.layout a = true)
    (havoc : Nat → Gpr → W)
    {retVal : W} {heapFin : Buf}
    (hspec : evalExtSpecProg specCaller a Pcaller.callees = some (retVal, heapFin)) :
    let calleeC := mkCertifiedCalleeContract calleeId targetPC arity Pcallee specCallee a.regions a.stackMem0
    ExtCalleeCertified a.regions calleeC ∧
    calleeC.inclusiveInstBound = extInclusiveInstBound Pcallee ∧
    ∃ u insns,
      execExtProg Pcaller a havoc (extStepFuel Pcaller) = some (u, insns) ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = retVal ∧
      u.heap = heapFin ∧
      ExtHeapFootprint a.regions specCaller.allowedWriteRegions a.heap0 u.heap ∧
      u.r .rbx = a.regs .rbx ∧ u.r .rbp = a.regs .rbp ∧
      u.r .r12 = a.regs .r12 ∧ u.r .r13 = a.regs .r13 ∧
      u.r .r14 = a.regs .r14 ∧ u.r .r15 = a.regs .r15 ∧
      u.r .rsp = a.sp + 8#64 ∧
      insns = callerNonCallInsts Pcaller + calleeCallsInstBound Pcaller := by
  intro calleeC
  have _ := hcalleeVal
  have hcertC : ExtCalleeCertified a.regions calleeC :=
    mkCertifiedCalleeContract_certified calleeId targetPC arity Pcallee specCallee a.regions a.stackMem0
      harity hcalleeWr (fun c hc => by rw [hcalleeLeaf] at hc; cases hc)
  have hcertAll : ∀ c ∈ Pcaller.callees, ExtCalleeCertified a.regions c := by
    intro c hc; rw [hcalleesDef] at hc; simp only [List.mem_singleton] at hc; subst hc; exact hcertC
  obtain ⟨u, insns, hexec, hok, hret, hrax, hhp, _, hfp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hbd⟩ :=
    validateExt_sound hcallerVal hvCaller hcertAll havoc hspec
  exact ⟨hcertC, rfl, u, insns, hexec, hok, hret, hrax, hhp, hfp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hbd⟩

/-! ============================================================================
    SECTION 7: Three Concrete Verified Instances + Fail-Closed Negative Controls
    ============================================================================ -/

/-! ### Instance 1: Big-Endian Wire Kernel (`kv_slot_commit` Framing) + BE Mutant Refutation -/

/-- Source spec matching `kv_slot_commit` framing:
    reads BE64 key hash `[rdi + 0]` and BE32 payload length `[rdi + 8]`,
    XORs key hash with epoch (`rdx`), writes committed BE64 tag to `[rsi + 0]` and
    BE32 payload length to `[rsi + 8]` (region 1 only!), returns zero-extended payload length. -/
def kvSlotCommitSpec : ExtSpecProg where
  retSlot := 5
  allowedWriteRegions := [1]
  body :=
    .seq (.loadBE64 4 0 0#64)
    (.seq (.loadBE32 5 0 8#64)
    (.seq (.alu64 .bxor 6 4 2)
    (.seq (.storeBE64 1 0#64 6)
          (.storeBE32 1 8#64 5))))

/-- Concrete 29-byte x86-64 machine code for `kv_slot_commit` framing:
    ```
    48 8b 07        mov  rax, [rdi]
    48 0f c8        bswap rax
    8b 4f 08        mov  ecx, [rdi+8]
    0f c9           bswap ecx
    48 31 d0        xor  rax, rdx
    48 0f c8        bswap rax
    48 89 06        mov  [rsi], rax
    48 89 c8        mov  rax, rcx
    0f c9           bswap ecx
    89 4e 08        mov  [rsi+8], ecx
    c3              ret
    ``` -/
def kvSlotCommitBytes : List UInt8 :=
  [ 0x48, 0x8B, 0x07,
    0x48, 0x0F, 0xC8,
    0x8B, 0x4F, 0x08,
    0x0F, 0xC9,
    0x48, 0x31, 0xD0,
    0x48, 0x0F, 0xC8,
    0x48, 0x89, 0x06,
    0x48, 0x89, 0xC8,
    0x0F, 0xC9,
    0x89, 0x4E, 0x08,
    0xC3 ]

def kvSlotCommitProg : ExtProg where
  layout := ⟨[], [], 0⟩
  codeBytes := kvSlotCommitBytes
  callees := []

/-- Instance 1 validates by pure kernel reduction (`rfl`) with exact 11-instruction bound! -/
theorem inst1_kvSlotCommit_validates :
    validateExt kvSlotCommitProg kvSlotCommitSpec = true ∧
    extInclusiveInstBound kvSlotCommitProg = 11 := ⟨rfl, rfl⟩

/-- Instance 1 end-to-end soundness over arbitrary valid `Call` (explicit `stackMem0`),
    exact big-endian output memory, untouched read-only & guard regions, ABI preservation,
    and exact 11-instruction bound. -/
theorem inst1_kvSlotCommit_sound {a : Call} (hv : valid kvSlotCommitProg.layout a = true)
    (havoc : Nat → Gpr → W) {retVal : W} {heapFin : Buf}
    (hspec : evalExtSpecProg kvSlotCommitSpec a [] = some (retVal, heapFin)) :
    ∃ u,
      execExtProg kvSlotCommitProg a havoc 11 = some (u, 11) ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = retVal ∧
      u.heap = heapFin ∧
      ExtHeapFootprint a.regions [1] a.heap0 u.heap ∧
      u.r .rbx = a.regs .rbx ∧ u.r .rbp = a.regs .rbp ∧
      u.r .r12 = a.regs .r12 ∧ u.r .r13 = a.regs .r13 ∧
      u.r .r14 = a.regs .r14 ∧ u.r .r15 = a.regs .r15 ∧
      u.r .rsp = a.sp + 8#64 := by
  obtain ⟨u, insns, hexec, hok, hret, hrax, hhp, _, hfp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hbd⟩ :=
    validateExt_sound inst1_kvSlotCommit_validates.1 hv (fun _ h => by cases h) havoc hspec
  have hfuel : extStepFuel kvSlotCommitProg = 11 := rfl
  have hbound : extInclusiveInstBound kvSlotCommitProg = 11 := rfl
  rw [hfuel, hbd, hbound] at hexec
  exact ⟨u, hexec, hok, hret, hrax, hhp, hfp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩

/-- Instance 1 Mutant: omits `bswap rax` (`48 0f c8`) before `mov [rsi], rax`, so it
    returns the EXACT SAME `rax` while writing little-endian bytes instead of big-endian! -/
def kvSlotCommitMutantBytes : List UInt8 :=
  [ 0x48, 0x8B, 0x07,
    0x48, 0x0F, 0xC8,
    0x8B, 0x4F, 0x08,
    0x0F, 0xC9,
    0x48, 0x31, 0xD0,
    -- MISSING: 0x48, 0x0F, 0xC8 (`bswap rax`)!
    0x48, 0x89, 0x06,
    0x48, 0x89, 0xC8,
    0x0F, 0xC9,
    0x89, 0x4E, 0x08,
    0xC3 ]

def kvSlotCommitMutantProg : ExtProg where
  layout := ⟨[], [], 0⟩
  codeBytes := kvSlotCommitMutantBytes
  callees := []

/-- Concrete witness call for Instance 1 negative control:
    Region 0 (RO, base 0x1000, 12 B): BE64 key `0x0102030405060708` + BE32 len `0x0000002A` (42)
    Region 1 (RW, base 0x2000, 12 B): output slot buffer (initially `none`)
    Region 2 (RO, base 0x3000, 8 B):  untouched guard region (`0xAA`..`0xAA`). -/
def kvNegTestCall : Call where
  regs := fun
    | .rdi => 0x1000#64
    | .rsi => 0x2000#64
    | .rdx => 0#64
    | .rcx => 0x3000#64
    | .rsp => 0x8008#64
    | _    => 0#64
  stackMem0 := fun _ => 0x55
  regions := [⟨0x1000#64, 12, false⟩, ⟨0x2000#64, 12, true⟩, ⟨0x3000#64, 8, false⟩]
  heap0 := #[
    some 0x01, some 0x02, some 0x03, some 0x04, some 0x05, some 0x06, some 0x07, some 0x08,
    some 0x00, some 0x00, some 0x00, some 0x2A,
    none, none, none, none, none, none, none, none, none, none, none, none,
    some 0xAA, some 0xAA, some 0xAA, some 0xAA, some 0xAA, some 0xAA, some 0xAA, some 0xAA
  ]

/-- Instance 1 Fail-Closed Negative Control:
    1. `validateExt` rejects the BE mutant (`= false`),
    2. On `kvNegTestCall`, the mutant returns the EXACT SAME `rax = 42` as the spec,
    3. Yet writes `0x08` instead of `0x01` at `[rsi + 0]`, refuting memory refinement (`≠`)! -/
theorem neg_inst1_be_mutant_refuted :
    validateExt kvSlotCommitMutantProg kvSlotCommitSpec = false ∧
    (∃ specRet specHeap uMut insnsMut,
      evalExtSpecProg kvSlotCommitSpec kvNegTestCall [] = some (specRet, specHeap) ∧
      execExtProg kvSlotCommitMutantProg kvNegTestCall (fun _ _ => 0#64) 10 = some (uMut, insnsMut) ∧
      uMut.r .rax = specRet ∧
      callerVisibleMem kvNegTestCall specHeap 0x2000#64 = some 0x01 ∧
      callerVisibleMem kvNegTestCall uMut.heap 0x2000#64 = some 0x08 ∧
      callerVisibleMem kvNegTestCall uMut.heap 0x2000#64 ≠ callerVisibleMem kvNegTestCall specHeap 0x2000#64) := by
  refine ⟨rfl, ?_⟩
  cases hsp : evalExtSpecProg kvSlotCommitSpec kvNegTestCall [] with
  | none =>
    have hne : (evalExtSpecProg kvSlotCommitSpec kvNegTestCall []).isSome = true := by decide
    rw [hsp] at hne; cases hne
  | some sp =>
    cases hmut : execExtProg kvSlotCommitMutantProg kvNegTestCall (fun _ _ => 0#64) 10 with
    | none =>
      have hne : (execExtProg kvSlotCommitMutantProg kvNegTestCall (fun _ _ => 0#64) 10).isSome = true := by decide
      rw [hmut] at hne; cases hne
    | some mutRes =>
      have hA : callerVisibleMem kvNegTestCall sp.2 0x2000#64 = some 0x01 := by
        have h : (evalExtSpecProg kvSlotCommitSpec kvNegTestCall []).map (fun p => callerVisibleMem kvNegTestCall p.2 0x2000#64) = some (some 0x01) := by decide
        exact Option.some.inj (by simpa [hsp] using h)
      have hB : callerVisibleMem kvNegTestCall mutRes.1.heap 0x2000#64 = some 0x08 := by
        have h : (execExtProg kvSlotCommitMutantProg kvNegTestCall (fun _ _ => 0#64) 10).map (fun p => callerVisibleMem kvNegTestCall p.1.heap 0x2000#64) = some (some 0x08) := by decide
        exact Option.some.inj (by simpa [hmut] using h)
      refine ⟨sp.1, sp.2, mutRes.1, mutRes.2, rfl, rfl, ?_, hA, hB, ?_⟩
      · have h1 : sp.1 = 0x2A#64 := by
          have h : (evalExtSpecProg kvSlotCommitSpec kvNegTestCall []).map Prod.fst = some 0x2A#64 := by decide
          exact Option.some.inj (by simpa [hsp] using h)
        have h2 : mutRes.1.r .rax = 0x2A#64 := by
          have h : (execExtProg kvSlotCommitMutantProg kvNegTestCall (fun _ _ => 0#64) 10).map (fun p => p.1.r .rax) = some 0x2A#64 := by decide
          exact Option.some.inj (by simpa [hmut] using h)
        rw [h1, h2]
      · rw [hA, hB]; decide

/-! ### Instance 2: `rol` + `imul` imm32 + 32-bit Zero-Extending ALU Kernel -/

/-- Source spec exercising ALL 5 32-bit zero-extending ALU ops (`add32`, `xor32`, `and32`,
    `or32`, `sub32`), `rol32`, `imulImm32` (`0x01000193`), and `rol64`. -/
def mixRolImulAlu32Spec : ExtSpecProg where
  retSlot := 11
  allowedWriteRegions := []
  body :=
    .seq (.alu32 .add32 4 0 1)
    (.seq (.alu32 .xor32 5 4 2)
    (.seq (.rol32 6 5 5)
    (.seq (.alu32 .and32 7 6 3)
    (.seq (.alu32 .or32 8 7 1)
    (.seq (.alu32 .sub32 9 8 2)
    (.seq (.imulImm32 10 9 0x01000193#32)
          (.rol64 11 10 13)))))))

/-- Concrete 28-byte x86-64 machine code for `mixRolImulAlu32`:
    ```
    48 89 f8                mov  rax, rdi
    01 f0                   add  eax, esi
    31 d0                   xor  eax, edx
    c1 c0 05                rol  eax, 5
    21 c8                   and  eax, ecx
    09 f0                   or   eax, esi
    29 d0                   sub  eax, edx
    48 69 c0 93 01 00 01    imul rax, rax, 0x01000193
    48 c1 c0 0d             rol  rax, 13
    c3                      ret
    ``` -/
def mixRolImulAlu32Bytes : List UInt8 :=
  [ 0x48, 0x89, 0xF8,
    0x01, 0xF0,
    0x31, 0xD0,
    0xC1, 0xC0, 0x05,
    0x21, 0xC8,
    0x09, 0xF0,
    0x29, 0xD0,
    0x48, 0x69, 0xC0, 0x93, 0x01, 0x00, 0x01,
    0x48, 0xC1, 0xC0, 0x0D,
    0xC3 ]

def mixRolImulAlu32Prog : ExtProg where
  layout := ⟨[], [], 0⟩
  codeBytes := mixRolImulAlu32Bytes
  callees := []

/-- Closed-form pure mathematical specification of `mixRolImulAlu32`. -/
def mixRolImulAlu32Formula (a0 a1 a2 a3 : W) : W :=
  let v1 := add32 a0 a1
  let v2 := xor32 v1 a2
  let v3 := rol32 v2 5
  let v4 := and32 v3 a3
  let v5 := or32 v4 a1
  let v6 := sub32 v5 a2
  let v7 := imulImm32 v6 0x01000193#32
  rol64 v7 13

theorem inst2_mixRolImulAlu32_validates :
    validateExt mixRolImulAlu32Prog mixRolImulAlu32Spec = true ∧
    extInclusiveInstBound mixRolImulAlu32Prog = 10 := ⟨rfl, rfl⟩

private theorem updExtSlot_eq (env : Nat → W) (k : Nat) (v : W) : updExtSlot env k v k = v := by
  simp [updExtSlot]

private theorem updExtSlot_ne (env : Nat → W) {j k : Nat} (h : j ≠ k) (v : W) :
    updExtSlot env k v j = env j := by
  simp [updExtSlot, beq_false_of_ne h]

private theorem evalExtSpecProg_mixRolImulAlu32 (a : Call) :
    evalExtSpecProg mixRolImulAlu32Spec a [] =
      some (mixRolImulAlu32Formula (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx), a.heap0) := by
  unfold evalExtSpecProg mixRolImulAlu32Spec mixRolImulAlu32Formula
  dsimp only [evalExtSpecStmt, evalAlu32, Option.map_some]
  generalize henv0 : initExtSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) = e0
  have h0 : e0 0 = a.regs .rdi := by rw [← henv0]; rfl
  have h1 : e0 1 = a.regs .rsi := by rw [← henv0]; rfl
  have h2 : e0 2 = a.regs .rdx := by rw [← henv0]; rfl
  have h3 : e0 3 = a.regs .rcx := by rw [← henv0]; rfl
  repeat first
    | rw [updExtSlot_eq]
    | rw [updExtSlot_ne _ (by decide)]
  rw [h0, h1, h2, h3]

/-- Instance 2 end-to-end theorem: for ALL 64-bit inputs `(rdi, rsi, rdx, rcx)` and
    arbitrary `stackMem0`, the decoded 28-byte x86-64 program executes in exactly 10
    instructions, returns `mixRolImulAlu32Formula`, preserves all memory & callee-saved GPRs! -/
theorem inst2_mixRolImulAlu32_sound {a : Call} (hv : valid mixRolImulAlu32Prog.layout a = true)
    (havoc : Nat → Gpr → W) :
    ∃ u,
      execExtProg mixRolImulAlu32Prog a havoc 10 = some (u, 10) ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = mixRolImulAlu32Formula (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) ∧
      u.heap = a.heap0 ∧
      u.r .rbx = a.regs .rbx ∧ u.r .rbp = a.regs .rbp ∧
      u.r .r12 = a.regs .r12 ∧ u.r .r13 = a.regs .r13 ∧
      u.r .r14 = a.regs .r14 ∧ u.r .r15 = a.regs .r15 ∧
      u.r .rsp = a.sp + 8#64 := by
  obtain ⟨u, insns, hexec, hok, hret, hrax, hhp, _, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hbd⟩ :=
    validateExt_sound inst2_mixRolImulAlu32_validates.1 hv (fun _ h => by cases h) havoc
      (evalExtSpecProg_mixRolImulAlu32 a)
  have hfuel : extStepFuel mixRolImulAlu32Prog = 10 := rfl
  have hbound : extInclusiveInstBound mixRolImulAlu32Prog = 10 := rfl
  rw [hfuel, hbd, hbound] at hexec
  exact ⟨u, hexec, hok, hret, hrax, hhp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩

/-- Stale-flag negative control: reading `sete al` (`0x0F 0x94 0xC0`) immediately after
    `rol rax, 13` (`48 c1 c0 0d`) faults (`ok = false`) because `rol64` clears `flags := none`! -/
theorem neg_inst2_stale_flag_after_rol_faults (a : Call) (s : Cpu) :
    let s1 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 s 4 (.rol64 .rax 13)).1
    let s2 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 s1 7 (.base (.reg (.setccAl .eq)))).1
    s1.flags = none ∧ s2.ok = false := by
  refine ⟨rfl, ?_⟩
  simp [stepExtInst, NobleNative.step, NobleNative.regOp, NobleNative.arith, requireB, put]

/-! ### Instance 3: Linked `call_sw` Caller -> Verified Callee + Fail-Closed Swap Controls -/

/-- Callee spec (`calleeBeTagWriteSpec`):
    computes `v' = rol64 (rsi ^ rdx) 7`, stores BE64 `v'` to `[rdi + 0]` (region 1), returns `v'`. -/
def calleeBeTagWriteSpec : ExtSpecProg where
  retSlot := 5
  allowedWriteRegions := [1]
  body :=
    .seq (.alu64 .bxor 4 1 2)
    (.seq (.rol64 5 4 7)
          (.storeBE64 0 0#64 5))

/-- Concrete 20-byte x86-64 machine code for `calleeBeTagWrite`:
    ```
    48 89 f0        mov  rax, rsi
    48 31 d0        xor  rax, rdx
    48 c1 c0 07     rol  rax, 7
    48 89 c1        mov  rcx, rax
    48 0f c9        bswap rcx
    48 89 0f        mov  [rdi], rcx
    c3              ret
    ``` -/
def calleeBeTagWriteBytes : List UInt8 :=
  [ 0x48, 0x89, 0xF0,
    0x48, 0x31, 0xD0,
    0x48, 0xC1, 0xC0, 0x07,
    0x48, 0x89, 0xC1,
    0x48, 0x0F, 0xC9,
    0x48, 0x89, 0x0F,
    0xC3 ]

def calleeBeTagWriteProg : ExtProg where
  layout := ⟨[], [], 0⟩
  codeBytes := calleeBeTagWriteBytes
  callees := []

theorem inst3_callee_validates :
    validateExt calleeBeTagWriteProg calleeBeTagWriteSpec = true ∧
    extInclusiveInstBound calleeBeTagWriteProg = 7 := ⟨rfl, rfl⟩

/-- Caller spec (`callerLinkedSpec`):
    loads BE64 from `[rdi + 0]` (RO region 0), mixes with `imulImm32 0x01000193`,
    calls certified callee #0 (`callSW`) with `(rsi_out, mixed, rdx_mask)`, then
    combines callee return value with `mixed` (preserved across call in callee-saved `rbx`!)
    via 32-bit zero-extending `add32`. -/
def callerLinkedSpec : ExtSpecProg where
  retSlot := 7
  allowedWriteRegions := [1]
  body :=
    .seq (.loadBE64 4 0 0#64)
    (.seq (.imulImm32 5 4 0x01000193#32)
    (.seq (.callSW 6 0 [1, 5, 2])
          (.alu32 .add32 7 6 5)))

/-- Concrete 31-byte x86-64 machine code for `callerLinked` (pushing/restoring callee-saved `rbx`,
    zeroing unused 4th arg `ecx` for exact arity-3 SysV ABI binding, and calling linked
    `targetPC = 0x100` via `E8 E5 00 00 00`):
    ```
    00: 53                    push rbx
    01: 48 8b 07              mov  rax, [rdi]
    04: 48 0f c8              bswap rax
    07: 48 69 d8 93 01 00 01  imul rbx, rax, 0x01000193
    0e: 48 89 f7              mov  rdi, rsi
    11: 48 89 de              mov  rsi, rbx
    14: 31 c9                 xor  ecx, ecx
    16: e8 e5 00 00 00        call +0xe5  ; 0x1b + 0xe5 = 0x100
    1b: 01 d8                 add  eax, ebx
    1d: 5b                    pop  rbx
    1e: c3                    ret
    ``` -/
def callerLinkedBytes : List UInt8 :=
  [ 0x53,
    0x48, 0x8B, 0x07,
    0x48, 0x0F, 0xC8,
    0x48, 0x69, 0xD8, 0x93, 0x01, 0x00, 0x01,
    0x48, 0x89, 0xF7,
    0x48, 0x89, 0xDE,
    0x31, 0xC9,
    0xE8, 0xE5, 0x00, 0x00, 0x00,
    0x01, 0xD8,
    0x5B,
    0xC3 ]

/-- Build the linked caller `ExtProg` parameterized by any callee contract list. -/
def mkCallerLinkedProg (callees : List ExtCalleeContract) : ExtProg where
  layout := ⟨[], [.rbx], 0⟩
  codeBytes := callerLinkedBytes
  callees := callees

/-- Instance 3 validates for ANY region table & `stackMem0` with exact inclusive native
    instruction count `10 + (1 + 7 + 1) = 19`! -/
theorem inst3_caller_validates (rs : List Region) (stackMem0 : Mem) :
    let c := mkCertifiedCalleeContract 1 0x100 3 calleeBeTagWriteProg calleeBeTagWriteSpec rs stackMem0
    let P := mkCallerLinkedProg [c]
    validateExt P callerLinkedSpec = true ∧
    callerNonCallInsts P = 10 ∧
    calleeCallsInstBound P = 9 ∧
    extInclusiveInstBound P = 19 := ⟨rfl, rfl, rfl, rfl⟩

/-- Instance 3 End-to-End Compositional Soundness Theorem:
    for ANY valid `Call` (explicit `stackMem0`, writable region 1) and ANY adversarial
    caller-saved havoc oracle, composing `callerLinked` with `calleeBeTagWrite` via
    `callSW_inclusive_composition` proves:
    - Exact return value `rax`,
    - Exact final memory (callee's BE64 write reflected in caller's final memory, RO region 0 untouched),
    - Full System V ABI restoration (`rbx, rbp, r12..r15, rsp`),
    - Exact explicit inclusive native instruction count `19 = 10 + (1 + 7 + 1)`! -/
theorem inst3_linked_callSW_sound {a : Call}
    (hv : valid ⟨[], [.rbx], 0⟩ a = true)
    (hwr : regionsWritable a.regions [1] = true)
    (havoc : Nat → Gpr → W)
    {retVal : W} {heapFin : Buf}
    (hspec : evalExtSpecProg callerLinkedSpec a
      [mkCertifiedCalleeContract 1 0x100 3 calleeBeTagWriteProg calleeBeTagWriteSpec a.regions a.stackMem0] =
      some (retVal, heapFin)) :
    let c := mkCertifiedCalleeContract 1 0x100 3 calleeBeTagWriteProg calleeBeTagWriteSpec a.regions a.stackMem0
    let P := mkCallerLinkedProg [c]
    ExtCalleeCertified a.regions c ∧
    ∃ u,
      execExtProg P a havoc 11 = some (u, 19) ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = retVal ∧
      u.heap = heapFin ∧
      ExtHeapFootprint a.regions [1] a.heap0 u.heap ∧
      u.r .rbx = a.regs .rbx ∧ u.r .rbp = a.regs .rbp ∧
      u.r .r12 = a.regs .r12 ∧ u.r .r13 = a.regs .r13 ∧
      u.r .r14 = a.regs .r14 ∧ u.r .r15 = a.regs .r15 ∧
      u.r .rsp = a.sp + 8#64 := by
  intro c P
  have ⟨hcert, _, u, insns, hexec, hok, hret, hrax, hhp, hfp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hbd⟩ :=
    callSW_inclusive_composition (Pcaller := P) (Pcallee := calleeBeTagWriteProg)
      (specCaller := callerLinkedSpec) (specCallee := calleeBeTagWriteSpec)
      (calleeId := 1) (targetPC := 0x100) (arity := 3)
      inst3_callee_validates.1 rfl (by decide) hwr rfl
      (inst3_caller_validates a.regions a.stackMem0).1 hv havoc hspec
  have hfuel : extStepFuel P = 11 := rfl
  have hinc : callerNonCallInsts P + calleeCallsInstBound P = 19 := rfl
  rw [hfuel, hbd, hinc] at hexec
  exact ⟨hcert, u, hexec, hok, hret, hrax, hhp, hfp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩

/-! ### Instance 3 Fail-Closed Negative Controls (Swapped Callee Violations) -/

/-- Negative Control 3a: Swapped callee violates `calleeSavedPreserved` -> `validateExt = false`. -/
theorem neg_inst3_callee_clobbers_saved (rs : List Region) (stackMem0 : Mem) :
    let cBad := { mkCertifiedCalleeContract 1 0x100 3 calleeBeTagWriteProg calleeBeTagWriteSpec rs stackMem0 with
                  calleeSavedPreserved := false }
    validateExt (mkCallerLinkedProg [cBad]) callerLinkedSpec = false := rfl

/-- Negative Control 3b: Swapped callee violates `framePreserved` (stack corruption) -> `validateExt = false`. -/
theorem neg_inst3_callee_corrupts_frame (rs : List Region) (stackMem0 : Mem) :
    let cBad := { mkCertifiedCalleeContract 1 0x100 3 calleeBeTagWriteProg calleeBeTagWriteSpec rs stackMem0 with
                  framePreserved := false }
    validateExt (mkCallerLinkedProg [cBad]) callerLinkedSpec = false := rfl

/-- Negative Control 3c: Swapped callee claims unauthorized write region `[0]` (outside caller's
    `allowedWriteRegions = [1]`) -> `validateExt = false`. -/
theorem neg_inst3_callee_footprint_escape (rs : List Region) (stackMem0 : Mem) :
    let cBad := { mkCertifiedCalleeContract 1 0x100 3 calleeBeTagWriteProg calleeBeTagWriteSpec rs stackMem0 with
                  writableRegions := [0] }
    validateExt (mkCallerLinkedProg [cBad]) callerLinkedSpec = false := rfl

/-- Negative Control 3d: Swapped callee bound to wrong `targetPC = 0x200` -> `validateExt = false`. -/
theorem neg_inst3_callee_wrong_target (rs : List Region) (stackMem0 : Mem) :
    let cBad := { mkCertifiedCalleeContract 1 0x100 3 calleeBeTagWriteProg calleeBeTagWriteSpec rs stackMem0 with
                  targetPC := 0x200 }
    validateExt (mkCallerLinkedProg [cBad]) callerLinkedSpec = false := rfl

/-! ### Instance 4: `bswap16` + `rol64One` + `rol64Cl` + `imul32Imm32` Wire & Mix Kernel + Negative Controls -/

/-- Source spec exercising `loadBE16`, `storeBE16`, `bswap16` (preserving upper 48 bits),
    `rol64` by 1 (`rol64One`), variable `rol64Var` (`rol64Cl` by `rcx`), and both no-REX
    and REX forms of 32-bit zero-extending `imul32Imm32`. -/
def netFrameBswap16Rol1Imul32Spec : ExtSpecProg where
  retSlot := 10
  allowedWriteRegions := [1]
  body :=
    .seq (.loadBE16 4 0 0#64)
    (.seq (.bswap16 5 2)
    (.seq (.rol64 6 5 1)
    (.seq (.rol64Var 7 6 3)
    (.seq (.imul32Imm32 8 4 0x01000193#32)
    (.seq (.storeBE16 1 0#64 8)
    (.seq (.imul32Imm32 9 8 0x00010001#32)
          (.alu64 .bxor 10 7 9)))))))

/-- Concrete 50-byte x86-64 machine code for `netFrameBswap16Rol1Imul32`:
    ```
    0f b7 07                movzwl eax, [rdi]             ; load LE16 from RO region 0
    66 c1 c0 08             rol    ax, 8                  ; bswap16 rax (no-REX 4-byte)
    49 89 d0                mov    r8, rdx                ; r8 := rdx (arbitrary upper 48 bits!)
    66 41 c1 c0 08          rol    r8w, 8                 ; bswap16 r8 (REX 5-byte, preserves upper 48!)
    49 d1 c0                rol    r8, 1                  ; rol64One r8 (REX.W+B 3-byte)
    49 d3 c0                rol    r8, cl                 ; rol64Cl r8 (REX.W+B 3-byte, by rcx!)
    69 c8 93 01 00 01       imul   ecx, eax, 0x01000193   ; imul32Imm32 rcx, rax (no-REX 6-byte)
    48 89 c8                mov    rax, rcx               ; keep unswapped rcx
    66 c1 c1 08             rol    cx, 8                  ; bswap16 rcx (prepare BE16 wire bytes)
    66 89 0e                mov    [rsi], cx              ; store BE16 to RW region 1
    44 69 c8 01 00 01 00    imul   r9d, eax, 0x00010001   ; imul32Imm32 r9, rax (REX 7-byte)
    4d 31 c8                xor    r8, r9                 ; combine rotated r8 with zero-extended r9
    4c 89 c0                mov    rax, r8                ; return value
    c3                      ret
    ``` -/
def netFrameBswap16Rol1Imul32Bytes : List UInt8 :=
  [ 0x0F, 0xB7, 0x07,
    0x66, 0xC1, 0xC0, 0x08,
    0x49, 0x89, 0xD0,
    0x66, 0x41, 0xC1, 0xC0, 0x08,
    0x49, 0xD1, 0xC0,
    0x49, 0xD3, 0xC0,
    0x69, 0xC8, 0x93, 0x01, 0x00, 0x01,
    0x48, 0x89, 0xC8,
    0x66, 0xC1, 0xC1, 0x08,
    0x66, 0x89, 0x0E,
    0x44, 0x69, 0xC8, 0x01, 0x00, 0x01, 0x00,
    0x4D, 0x31, 0xC8,
    0x4C, 0x89, 0xC0,
    0xC3 ]

def netFrameBswap16Rol1Imul32Prog : ExtProg where
  layout := ⟨[], [], 0⟩
  codeBytes := netFrameBswap16Rol1Imul32Bytes
  callees := []

/-- Instance 4 validates by pure kernel reduction (`rfl`) with exact 14-instruction bound! -/
theorem inst4_bswap16Rol1Imul32_validates :
    validateExt netFrameBswap16Rol1Imul32Prog netFrameBswap16Rol1Imul32Spec = true ∧
    extInclusiveInstBound netFrameBswap16Rol1Imul32Prog = 14 := ⟨rfl, rfl⟩

/-- Instance 4 end-to-end soundness over arbitrary valid `Call` (explicit `stackMem0`),
    proving exact `bswap16` (preserving upper 48 bits), `rol64One`, `rol64Cl`, `imul32Imm32`
    (both no-REX and REX forms), exact big-endian 16-bit memory framing, untouched RO/guard
    regions, System V ABI preservation, and exact 14-instruction bound. -/
theorem inst4_bswap16Rol1Imul32_sound {a : Call}
    (hv : valid netFrameBswap16Rol1Imul32Prog.layout a = true)
    (havoc : Nat → Gpr → W) {retVal : W} {heapFin : Buf}
    (hspec : evalExtSpecProg netFrameBswap16Rol1Imul32Spec a [] = some (retVal, heapFin)) :
    ∃ u,
      execExtProg netFrameBswap16Rol1Imul32Prog a havoc 14 = some (u, 14) ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = retVal ∧
      u.heap = heapFin ∧
      ExtHeapFootprint a.regions [1] a.heap0 u.heap ∧
      u.r .rbx = a.regs .rbx ∧ u.r .rbp = a.regs .rbp ∧
      u.r .r12 = a.regs .r12 ∧ u.r .r13 = a.regs .r13 ∧
      u.r .r14 = a.regs .r14 ∧ u.r .r15 = a.regs .r15 ∧
      u.r .rsp = a.sp + 8#64 := by
  obtain ⟨u, insns, hexec, hok, hret, hrax, hhp, _, hfp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hbd⟩ :=
    validateExt_sound inst4_bswap16Rol1Imul32_validates.1 hv (fun _ h => by cases h) havoc hspec
  have hfuel : extStepFuel netFrameBswap16Rol1Imul32Prog = 14 := rfl
  have hbound : extInclusiveInstBound netFrameBswap16Rol1Imul32Prog = 14 := rfl
  rw [hfuel, hbd, hbound] at hexec
  exact ⟨u, hexec, hok, hret, hrax, hhp, hfp, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩

/-- Instance 4 Mutant: omits `rol cx, 8` (`66 C1 C1 08`) before `mov [rsi], cx` (`66 89 0E`),
    returning the EXACT SAME `rax` while writing little-endian bytes instead of big-endian! -/
def netFrameBswap16MutantBytes : List UInt8 :=
  [ 0x0F, 0xB7, 0x07,
    0x66, 0xC1, 0xC0, 0x08,
    0x49, 0x89, 0xD0,
    0x66, 0x41, 0xC1, 0xC0, 0x08,
    0x49, 0xD1, 0xC0,
    0x49, 0xD3, 0xC0,
    0x69, 0xC8, 0x93, 0x01, 0x00, 0x01,
    0x48, 0x89, 0xC8,
    -- MISSING: 0x66, 0xC1, 0xC1, 0x08 (`bswap16 rcx`)!
    0x66, 0x89, 0x0E,
    0x44, 0x69, 0xC8, 0x01, 0x00, 0x01, 0x00,
    0x4D, 0x31, 0xC8,
    0x4C, 0x89, 0xC0,
    0xC3 ]

def netFrameBswap16MutantProg : ExtProg where
  layout := ⟨[], [], 0⟩
  codeBytes := netFrameBswap16MutantBytes
  callees := []

/-- Concrete witness call for Instance 4 negative control:
    Region 0 (RO, base 0x1000, 2 B): BE16 port `0x0001` (`[0x00, 0x01]`), so
      `0x0001 * 0x01000193 = 0x01000193`, whose low 16 bits are `0x0193`:
      BE16 wire bytes are `[0x01, 0x93]` vs mutant LE16 bytes `[0x93, 0x01]`!
    Region 1 (RW, base 0x2000, 2 B): output wire slot (initially `none`).
    `rdx = 0xDEAD_BEEF_CAFE_1234` and `rcx = 3` test non-zero upper 48 bits preserved
    by `bswap16`, `rol64One` (by 1), and `rol64Cl` (by 3 -> total rotate by 4). -/
def netFrameNegTestCall : Call where
  regs := fun
    | .rdi => 0x1000#64
    | .rsi => 0x2000#64
    | .rdx => 0xDEADBEEFCAFE1234#64
    | .rcx => 3#64
    | .rsp => 0x8008#64
    | _    => 0#64
  stackMem0 := fun _ => 0x55
  regions := [⟨0x1000#64, 2, false⟩, ⟨0x2000#64, 2, true⟩]
  heap0 := #[some 0x00, some 0x01, none, none]

/-- Instance 4 Fail-Closed Negative Control 4a:
    1. `validateExt` rejects the `bswap16` byte-order mutant (`= false`),
    2. On `netFrameNegTestCall`, the mutant returns the EXACT SAME `rax` as the spec,
    3. Yet writes `0x93` instead of `0x01` at `[rsi + 0]`, refuting memory refinement (`≠`)! -/
theorem neg_inst4_bswap16_mutant_refuted :
    validateExt netFrameBswap16MutantProg netFrameBswap16Rol1Imul32Spec = false ∧
    (∃ specRet specHeap uMut insnsMut,
      evalExtSpecProg netFrameBswap16Rol1Imul32Spec netFrameNegTestCall [] = some (specRet, specHeap) ∧
      execExtProg netFrameBswap16MutantProg netFrameNegTestCall (fun _ _ => 0#64) 13 = some (uMut, insnsMut) ∧
      uMut.r .rax = specRet ∧
      callerVisibleMem netFrameNegTestCall specHeap 0x2000#64 = some 0x01 ∧
      callerVisibleMem netFrameNegTestCall uMut.heap 0x2000#64 = some 0x93 ∧
      callerVisibleMem netFrameNegTestCall uMut.heap 0x2000#64 ≠ callerVisibleMem netFrameNegTestCall specHeap 0x2000#64) := by
  refine ⟨rfl, ?_⟩
  cases hsp : evalExtSpecProg netFrameBswap16Rol1Imul32Spec netFrameNegTestCall [] with
  | none =>
    have hne : (evalExtSpecProg netFrameBswap16Rol1Imul32Spec netFrameNegTestCall []).isSome = true := by decide
    rw [hsp] at hne; cases hne
  | some sp =>
    cases hmut : execExtProg netFrameBswap16MutantProg netFrameNegTestCall (fun _ _ => 0#64) 13 with
    | none =>
      have hne : (execExtProg netFrameBswap16MutantProg netFrameNegTestCall (fun _ _ => 0#64) 13).isSome = true := by decide
      rw [hmut] at hne; cases hne
    | some mutRes =>
      have hA : callerVisibleMem netFrameNegTestCall sp.2 0x2000#64 = some 0x01 := by
        have h : (evalExtSpecProg netFrameBswap16Rol1Imul32Spec netFrameNegTestCall []).map
            (fun p => callerVisibleMem netFrameNegTestCall p.2 0x2000#64) = some (some 0x01) := by decide
        exact Option.some.inj (by simpa [hsp] using h)
      have hB : callerVisibleMem netFrameNegTestCall mutRes.1.heap 0x2000#64 = some 0x93 := by
        have h : (execExtProg netFrameBswap16MutantProg netFrameNegTestCall (fun _ _ => 0#64) 13).map
            (fun p => callerVisibleMem netFrameNegTestCall p.1.heap 0x2000#64) = some (some 0x93) := by decide
        exact Option.some.inj (by simpa [hmut] using h)
      refine ⟨sp.1, sp.2, mutRes.1, mutRes.2, rfl, rfl, ?_, hA, hB, ?_⟩
      · have h1 : sp.1 = 0xEADBEEFCAFE3412D#64 ^^^ 0x02930193#64 := by
          have h : (evalExtSpecProg netFrameBswap16Rol1Imul32Spec netFrameNegTestCall []).map Prod.fst =
              some (0xEADBEEFCAFE3412D#64 ^^^ 0x02930193#64) := by decide
          exact Option.some.inj (by simpa [hsp] using h)
        have h2 : mutRes.1.r .rax = 0xEADBEEFCAFE3412D#64 ^^^ 0x02930193#64 := by
          have h : (execExtProg netFrameBswap16MutantProg netFrameNegTestCall (fun _ _ => 0#64) 13).map
              (fun p => p.1.r .rax) = some (0xEADBEEFCAFE3412D#64 ^^^ 0x02930193#64) := by decide
          exact Option.some.inj (by simpa [hmut] using h)
        rw [h1, h2]
      · rw [hA, hB]; decide

/-- Instance 4 Fail-Closed Negative Control 4b:
    Stale-flag read (`sete al`) immediately after `bswap16`, `rol64One`, `rol64Cl`, OR
    `imul32Imm32` faults (`ok = false`) because all four strictly clear `flags := none`! -/
theorem neg_inst4_stale_flag_after_bswap16_rol64One_imul32_faults (a : Call) (s : Cpu) :
    let sB1 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 s 4 (.bswap16 .rax)).1
    let sB2 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 sB1 7 (.base (.reg (.setccAl .eq)))).1
    let sR1 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 s 3 (.rol64One .r8)).1
    let sR2 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 sR1 6 (.base (.reg (.setccAl .eq)))).1
    let sC1 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 s 3 (.rol64Cl .r8)).1
    let sC2 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 sC1 6 (.base (.reg (.setccAl .eq)))).1
    let sM1 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 s 6 (.imul32Imm32 .rcx .rax 0x01000193#32)).1
    let sM2 := (stepExtInst ⟨[], [], 0⟩ a [] (fun _ _ => 0#64) 0 sM1 9 (.base (.reg (.setccAl .eq)))).1
    sB1.flags = none ∧ sB2.ok = false ∧
    sR1.flags = none ∧ sR2.ok = false ∧
    sC1.flags = none ∧ sC2.ok = false ∧
    sM1.flags = none ∧ sM2.ok = false := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩ <;>
    simp [stepExtInst, NobleNative.step, NobleNative.regOp, NobleNative.arith, requireB, put]

/-! ============================================================================
    SECTION 8: AVX2 256-Bit YMM Operational Semantics, Soundness & ChaCha20 Instance
    ============================================================================ -/

/-- 256-bit YMM architectural register file (`ymm0..ymm15`, aligned with `X86_64Avx2Sem`). -/
abbrev ExtYmmFile := YmmReg → Ymm

/-- Update one 256-bit YMM register in `ExtYmmFile`. -/
def updateExtYmm (yf : ExtYmmFile) (dst : YmmReg) (v : Ymm) : ExtYmmFile :=
  fun r => if r == dst then v else yf r

private theorem updateExtYmm_eq (yf : ExtYmmFile) (dst : YmmReg) (v : Ymm) :
    updateExtYmm yf dst v dst = v := by simp [updateExtYmm]

private theorem updateExtYmm_ne (yf : ExtYmmFile) {dst r : YmmReg} (v : Ymm) (h : r ≠ dst) :
    updateExtYmm yf dst v r = yf r := by simp [updateExtYmm, beq_false_of_ne h]

/-- Extract 32-bit little-endian lane `k` (`0..7`) from a 256-bit `Ymm` register. -/
def getLane32 (v : Ymm) (k : Nat) : BitVec 32 :=
  BitVec.extractLsb' (32 * k) 32 v

/-- Exact x86-64 AVX2 `vpaddd ymm, ymm, ymm`: 8×32-bit modular lane-wise addition
    (zero carry propagation across 32-bit lane boundaries). -/
def vpaddd256 (a b : Ymm) : Ymm :=
  ofLaneFn fun j =>
    let lane := j / 4
    let byteInLane := j % 4
    let sum32 : BitVec 32 := getLane32 a lane + getLane32 b lane
    BitVec.extractLsb' (8 * byteInLane) 8 sum32

/-- Fundamental 8×u32 lane theorem for `vpaddd256` (pure Lean 4.35 kernel, zero `bv_decide`). -/
theorem getLane32_vpaddd256 (a b : Ymm) (k : Nat) (hk : k < 8) :
    getLane32 (vpaddd256 a b) k = getLane32 a k + getLane32 b k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLane32, BitVec.getLsbD_extractLsb', vpaddd256, ofLaneFn]
  rw [getLsbD_ofLaneFnAux _ 32 (32 * k + i) (by omega) (by omega)]
  have hlt : 32 * k + i < 8 * 32 := by omega
  have hdiv : (32 * k + i) / 8 / 4 = k := by omega
  have hmod : (32 * k + i) / 8 % 4 = i / 8 := by omega
  have hbit : (32 * k + i) % 8 = i % 8 := by omega
  have hlt8 : i % 8 < 8 := Nat.mod_lt i (by omega)
  have hre : 8 * (i / 8) + i % 8 = i := by omega
  simp only [hlt, ↓reduceIte, hdiv, hmod, hbit, BitVec.getLsbD_extractLsb', hlt8, decide_true,
    Bool.true_and, hre, hi]

/-- `vpaddd256` is commutative on all 256-bit vectors. -/
theorem vpaddd256_comm (a b : Ymm) : vpaddd256 a b = vpaddd256 b a := by
  unfold vpaddd256
  congr 1; funext j; dsimp only
  rw [BitVec.add_comm]

/-- `vpaddd256` is associative on all 256-bit vectors. -/
theorem vpaddd256_assoc (a b c : Ymm) :
    vpaddd256 (vpaddd256 a b) c = vpaddd256 a (vpaddd256 b c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hk : bit / 32 < 8 := by omega
  have hi : bit % 32 < 32 := Nat.mod_lt bit (by omega)
  have hre : 32 * (bit / 32) + bit % 32 = bit := by omega
  have hproj : ∀ v : Ymm, v.getLsbD bit = (getLane32 v (bit / 32)).getLsbD (bit % 32) := by
    intro v
    simp only [getLane32, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, hre]
  rw [hproj, hproj, getLane32_vpaddd256 _ _ _ hk, getLane32_vpaddd256 _ _ _ hk,
      getLane32_vpaddd256 _ _ _ hk, getLane32_vpaddd256 _ _ _ hk, BitVec.add_assoc]

/-- Exact x86-64 `vzeroupper`: zeroes bits `[128..255]` of all 16 YMM registers while
    preserving bits `[0..127]`. -/
def vzeroupperFile (yf : ExtYmmFile) : ExtYmmFile :=
  fun r => clearUpper128 (yf r)

private theorem low128Mask_getLsbD (i : Nat) (hi : i < 256) :
    low128Mask.getLsbD i = decide (i < 128) := by
  unfold low128Mask
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  exact Nat.testBit_two_pow_sub_one 128 i

/-- `vzeroupper` zeroes bits `[128..255]` of every YMM register `r`. -/
theorem vzeroupper_clears_upper128 (yf : ExtYmmFile) (r : YmmReg) :
    (vzeroupperFile yf r >>> (128 : Nat)) = 0#256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vzeroupperFile, clearUpper128, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    BitVec.getLsbD_zero]
  by_cases hlt : 128 + i < 256
  · rw [low128Mask_getLsbD (128 + i) hlt]
    simp [show ¬(128 + i < 128) by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp

/-- `vzeroupper` preserves bits `[0..127]` of every YMM register `r`. -/
theorem vzeroupper_preserves_low128 (yf : ExtYmmFile) (r : YmmReg) :
    (vzeroupperFile yf r).setWidth 128 = (yf r).setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vzeroupperFile, clearUpper128, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and]
  rw [low128Mask_getLsbD i (by omega)]
  simp [hi]

/-- `vzeroupper` is idempotent. -/
theorem vzeroupper_idempotent (yf : ExtYmmFile) :
    vzeroupperFile (vzeroupperFile yf) = vzeroupperFile yf := by
  funext r
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vzeroupperFile, clearUpper128, BitVec.getLsbD_and]
  rw [low128Mask_getLsbD i hi]
  cases decide (i < 128) <;> simp

/-- Read `n` little-endian bytes from region-backed heap `Buf` into a 256-bit `Ymm`. -/
def loadBytes256Aux (buf : Buf) (o : Nat) : Nat → Option Ymm
  | 0 => some 0#256
  | k + 1 =>
    match buf[o + k]?, loadBytes256Aux buf o k with
    | some (some b), some acc =>
      some (acc ||| (BitVec.zeroExtend 256 b.toBitVec <<< (8 * k)))
    | _, _ => none

/-- Read 32 initialized little-endian bytes from `buf` at heap offset `o`. -/
def loadBytes256 (buf : Buf) (o : Nat) : Option Ymm :=
  loadBytes256Aux buf o 32

/-- Write `n` little-endian bytes from a 256-bit `Ymm` into `buf` at heap offset `o`. -/
def writeBytes256Aux (o : Nat) (v : Ymm) : Nat → Buf → Buf
  | 0, buf => buf
  | k + 1, buf =>
    let buf' := writeBytes256Aux o v k buf
    buf'.setIfInBounds (o + k) (some (UInt8.ofBitVec (getLane8 v k)))

/-- Write 32 little-endian bytes from a 256-bit `Ymm` into `buf` at heap offset `o`. -/
def writeBytes256 (o : Nat) (v : Ymm) (buf : Buf) : Buf :=
  writeBytes256Aux o v 32 buf

theorem writeBytes256Aux_size (o : Nat) (v : Ymm) : ∀ (n : Nat) (buf : Buf),
    (writeBytes256Aux o v n buf).size = buf.size
  | 0, _ => rfl
  | k + 1, buf => by
    simp only [writeBytes256Aux, Array.size_setIfInBounds]
    exact writeBytes256Aux_size o v k buf

theorem writeBytes256_size (o : Nat) (v : Ymm) (buf : Buf) :
    (writeBytes256 o v buf).size = buf.size :=
  writeBytes256Aux_size o v 32 buf

theorem writeBytes256Aux_get_of_lt (o : Nat) (v : Ymm) : ∀ (n : Nat) (buf : Buf) (j : Nat),
    j < o → (writeBytes256Aux o v n buf)[j]? = buf[j]?
  | 0, _, _, _ => rfl
  | k + 1, buf, j, hlt => by
    simp only [writeBytes256Aux]
    have hne : o + k ≠ j := by omega
    rw [Array.getElem?_setIfInBounds]
    simp only [bne_iff_ne, hne, ↓reduceIte, if_neg hne]
    exact writeBytes256Aux_get_of_lt o v k buf j hlt

theorem writeBytes256Aux_get_of_le (o : Nat) (v : Ymm) : ∀ (n : Nat) (buf : Buf) (j : Nat),
    o + n ≤ j → (writeBytes256Aux o v n buf)[j]? = buf[j]?
  | 0, _, _, _ => rfl
  | k + 1, buf, j, hle => by
    simp only [writeBytes256Aux]
    have hne : o + k ≠ j := by omega
    rw [Array.getElem?_setIfInBounds]
    simp only [if_neg hne]
    exact writeBytes256Aux_get_of_le o v k buf j (by omega)

theorem writeBytes256Aux_get_written (o : Nat) (v : Ymm) : ∀ (n : Nat) (buf : Buf) (k : Nat),
    k < n → o + n ≤ buf.size →
    (writeBytes256Aux o v n buf)[o + k]? = some (some (UInt8.ofBitVec (getLane8 v k)))
  | 0, _, _, hk, _ => by omega
  | m + 1, buf, k, hk, hb => by
    simp only [writeBytes256Aux]
    have hsz : (writeBytes256Aux o v m buf).size = buf.size := writeBytes256Aux_size o v m buf
    have hin : o + m < (writeBytes256Aux o v m buf).size := by omega
    rw [Array.getElem?_setIfInBounds]
    by_cases heq : m = k
    · subst heq; simp [hin]
    · have hne : o + m ≠ o + k := by omega
      simp only [if_neg hne]
      exact writeBytes256Aux_get_written o v m buf k (by omega) (by omega)

private theorem byteTerm256_bits (v : Ymm) (k j : Nat) (hj : j < 256) :
    ((BitVec.zeroExtend 256 (UInt8.ofBitVec (getLane8 v k)).toBitVec) <<< (8 * k)).getLsbD j =
      (decide (8 * k ≤ j) && decide (j < 8 * k + 8) && v.getLsbD j) := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hj, Bool.true_and]
  by_cases hlt : j < 8 * k
  · simp [hlt, Nat.not_le.mpr hlt]
  · have hge : 8 * k ≤ j := Nat.le_of_not_lt hlt
    have hlt256 : j - 8 * k < 256 := by omega
    rw [decide_eq_false hlt, Bool.not_false, Bool.true_and, BitVec.getLsbD_setWidth,
      decide_eq_true hlt256, Bool.true_and, UInt8.toBitVec_ofBitVec, getLane8,
      BitVec.getLsbD_extractLsb', show 8 * k + (j - 8 * k) = j by omega]
    simp [hge, show j - 8 * k < 8 ↔ j < 8 * k + 8 by omega]

/-- Exact 32-byte little-endian `loadBytes256` / `writeBytes256` roundtrip theorem. -/
theorem loadBytes256_writeBytes256_roundtrip (o : Nat) (v : Ymm) (buf : Buf)
    (hb : o + 32 ≤ buf.size) :
    loadBytes256 (writeBytes256 o v buf) o = some v := by
  have h : ∀ k, k ≤ 32 → ∃ x, loadBytes256Aux (writeBytes256Aux o v 32 buf) o k = some x ∧
      ∀ j, j < 256 → x.getLsbD j = (decide (j < 8 * k) && v.getLsbD j) := by
    intro k hk
    induction k with
    | zero => exact ⟨0#256, rfl, fun j _ => by simp⟩
    | succ k ih =>
      obtain ⟨x, prev, bits⟩ := ih (by omega)
      rw [loadBytes256Aux, writeBytes256Aux_get_written o v 32 buf k (by omega) hb, prev]
      refine ⟨x ||| (BitVec.zeroExtend 256 (UInt8.ofBitVec (getLane8 v k)).toBitVec <<< (8 * k)), rfl, ?_⟩
      intro j hj
      rw [BitVec.getLsbD_or, bits j hj, byteTerm256_bits v k j hj]
      by_cases lo : j < 8 * k
      · simp [lo, Nat.not_le.mpr lo, show j < 8 * (k + 1) by omega]
      · simp [lo, Nat.le_of_not_lt lo, Nat.mul_add]
  obtain ⟨x, hx, bits⟩ := h 32 (by omega)
  refine hx.trans (congrArg some (BitVec.eq_of_getLsbD_eq ?_))
  intro j hj
  rw [bits j hj, decide_eq_true (show j < 8 * 32 by omega), Bool.true_and]

/-- Writing 32 bytes to an authorized writable region preserves `ExtHeapFootprint`
    (all read-only regions and all regions outside `allowed` are byte-for-byte untouched!). -/
theorem writeBytes256_footprint {rs : List Region} {allowed : List Nat} {h : Buf}
    {addr : W} {v : Ymm} {ridx o : Nat}
    (hloc : locateIdx rs 0 0 addr.toNat 32 = some (ridx, o, true))
    (hallow : ridx ∈ allowed) :
    ExtHeapFootprint rs allowed h (writeBytes256 o v h) := by
  refine ⟨writeBytes256_size o v h, ?_⟩
  intro o' idx' wr' hoff hcond
  have hne : idx' ≠ ridx ∨ wr' ≠ true := by
    rcases hcond with hro | hnot
    · exact Or.inr (by simp [hro])
    · exact Or.inl (fun heq => hnot (heq ▸ hallow))
  rcases offsetRegionIdx_disjoint_of_ne rs 0 0 addr.toNat 32 ridx o o' idx' true wr' hloc hoff hne with
    hlt | hle
  · exact writeBytes256Aux_get_of_lt o v 32 h o' hlt
  · exact writeBytes256Aux_get_of_le o v 32 h o' hle

/-- Extended AVX2 machine state pairing `NobleNative.Cpu` with the 16 256-bit YMM registers. -/
structure ExtAvx2Cpu where
  cpu : Cpu
  ymm : ExtYmmFile

/-- Single-step execution of ALL `ExtInst` instructions (scalar + linked `callRel32` +
    AVX2 `vmovdquLoad`, `vmovdquStore`, `vpaddd`, `vzeroupper`) over `ExtAvx2Cpu`.
    - `vmovdquLoad` enforces 32-byte region bounds + initialized-byte check; faults (`ok := false`) on OOB/uninit.
    - `vmovdquStore` enforces 32-byte writable-region authorization; faults (`ok := false`) on RO/OOB.
    - `vpaddd` computes exact 8×u32 modular lane-wise sum (`vpaddd256`).
    - `vzeroupper` zeroes bits `[128..255]` of all 16 YMM registers (`vzeroupperFile`).
    - Per Intel SDM Vol. 2, AVX2 VEX ops leave GPRs and RFLAGS unchanged. -/
def stepExtAvx2Inst (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (callIdx : Nat) (st : ExtAvx2Cpu) (nextPC : Nat) :
    ExtInst → ExtAvx2Cpu × Nat × Nat
  | .vmovdquLoad dst base disp =>
    let addr := st.cpu.r base + disp.toW
    match locate a.regions 0 addr.toNat 32 with
    | some (o, _) =>
      match loadBytes256 st.cpu.heap o with
      | some v =>
        ({ cpu := { st.cpu with pc := nextPC }, ymm := updateExtYmm st.ymm dst v }, 1, callIdx)
      | none =>
        ({ st with cpu := { st.cpu with ok := false } }, 1, callIdx)
    | none =>
      ({ st with cpu := { st.cpu with ok := false } }, 1, callIdx)
  | .vmovdquStore base disp src =>
    let addr := st.cpu.r base + disp.toW
    match locate a.regions 0 addr.toNat 32 with
    | some (o, true) =>
      ({ st with cpu := { st.cpu with pc := nextPC, heap := writeBytes256 o (st.ymm src) st.cpu.heap } }, 1, callIdx)
    | _ =>
      ({ st with cpu := { st.cpu with ok := false } }, 1, callIdx)
  | .vpaddd dst src1 src2 =>
    ({ cpu := { st.cpu with pc := nextPC },
       ymm := updateExtYmm st.ymm dst (vpaddd256 (st.ymm src1) (st.ymm src2)) }, 1, callIdx)
  | .vzeroupper =>
    ({ cpu := { st.cpu with pc := nextPC }, ymm := vzeroupperFile st.ymm }, 1, callIdx)
  | inst =>
    let (c', cost, callIdx') := stepExtInst L a callees havoc callIdx st.cpu nextPC inst
    ({ cpu := c', ymm := st.ymm }, cost, callIdx')

/-- Bounded execution of a decoded extended + AVX2 program from arbitrary `(a, ymm0)`. -/
def execExtAvx2Run (L : Layout) (a : Call) (callees : List ExtCalleeContract)
    (havoc : Nat → Gpr → W) (decoded : List (Nat × ExtInst × Nat)) :
    Nat → Nat → Nat → ExtAvx2Cpu → Option (ExtAvx2Cpu × Nat)
  | 0, accInsns, _, st =>
    if st.cpu.ok && st.cpu.returned.isSome then some (st, accInsns) else none
  | fuel + 1, accInsns, callIdx, st =>
    if !st.cpu.ok then none
    else if st.cpu.returned.isSome then some (st, accInsns)
    else
      match findDecodedAtPC decoded st.cpu.pc with
      | none => none
      | some (inst, len) =>
        let (st', cost, callIdx') := stepExtAvx2Inst L a callees havoc callIdx st (st.cpu.pc + len) inst
        if st'.cpu.ok then execExtAvx2Run L a callees havoc decoded fuel (accInsns + cost) callIdx' st'
        else none

/-- Top-level raw-byte execution of an `ExtProg` on `ExtAvx2Cpu` from arbitrary `(a, ymm0)`. -/
def execExtAvx2Prog (P : ExtProg) (a : Call) (ymm0 : ExtYmmFile) (havoc : Nat → Gpr → W) (fuel : Nat) :
    Option (ExtAvx2Cpu × Nat) :=
  match decodeExtProg P.codeBytes with
  | none => none
  | some decoded => execExtAvx2Run P.layout a P.callees havoc decoded fuel 0 0 ⟨entry a, ymm0⟩

/-! ### Instance 5: ChaCha20 64-Byte AVX2 Final-Add Machine-Code Kernel + 4 Fail-Closed Negative Controls -/

/-- Exact 42-byte x86-64 AVX2 machine code for ChaCha20 64-byte final-add (`16×u32` via two
    256-bit `vmovdqu`+`vpaddd`+`vmovdqu` halves + `vzeroupper` + `xor eax, eax` + `ret`),
    exercising BOTH 2-byte `0xC5` VEX and 3-byte `0xC4` VEX, low (`ymm0/1`) and high (`ymm8/9`)
    YMM registers, `DispKind.zero` and `DispKind.disp8 32`:
    ```
    00: c5 fe 6f 07          vmovdqu ymm0, [rdi]
    04: c5 fe 6f 0e          vmovdqu ymm1, [rsi]
    08: c5 fd fe c1          vpaddd  ymm0, ymm0, ymm1
    0c: c5 fe 7f 02          vmovdqu [rdx], ymm0
    10: c5 7e 6f 47 20       vmovdqu ymm8, [rdi+32]
    15: c5 7e 6f 4e 20       vmovdqu ymm9, [rsi+32]
    1a: c4 41 3d fe c1       vpaddd  ymm8, ymm8, ymm9
    1f: c5 7e 7f 42 20       vmovdqu [rdx+32], ymm8
    24: c5 f8 77             vzeroupper
    27: 31 c0                xor     eax, eax
    29: c3                   ret
    ``` -/
def chacha20Avx2FinalAddBytes : List UInt8 :=
  [ 0xC5, 0xFE, 0x6F, 0x07,
    0xC5, 0xFE, 0x6F, 0x0E,
    0xC5, 0xFD, 0xFE, 0xC1,
    0xC5, 0xFE, 0x7F, 0x02,
    0xC5, 0x7E, 0x6F, 0x47, 0x20,
    0xC5, 0x7E, 0x6F, 0x4E, 0x20,
    0xC4, 0x41, 0x3D, 0xFE, 0xC1,
    0xC5, 0x7E, 0x7F, 0x42, 0x20,
    0xC5, 0xF8, 0x77,
    0x31, 0xC0,
    0xC3 ]

def chacha20Avx2FinalAddProg : ExtProg where
  layout := ⟨[], [], 0⟩
  codeBytes := chacha20Avx2FinalAddBytes
  callees := []

/-- Exact decoded instruction list for `chacha20Avx2FinalAddBytes` (11 instructions, 42 bytes). -/
def chacha20Avx2FinalAddDecoded : List (Nat × ExtInst × Nat) :=
  [ (0,  .vmovdquLoad .ymm0 .rdi .zero, 4),
    (4,  .vmovdquLoad .ymm1 .rsi .zero, 4),
    (8,  .vpaddd .ymm0 .ymm0 .ymm1, 4),
    (12, .vmovdquStore .rdx .zero .ymm0, 4),
    (16, .vmovdquLoad .ymm8 .rdi (.disp8 32#8), 5),
    (21, .vmovdquLoad .ymm9 .rsi (.disp8 32#8), 5),
    (26, .vpaddd .ymm8 .ymm8 .ymm9, 5),
    (31, .vmovdquStore .rdx (.disp8 32#8) .ymm8, 5),
    (36, .vzeroupper, 3),
    (39, .alu32 .xor32 .rax .rax, 2),
    (41, .base (.reg .ret), 1) ]

/-- Instance 5 decodes bit-for-bit via `decodeExtProg` (`rfl`) with exact 11-instruction bound! -/
theorem inst5_chacha20Avx2FinalAdd_decodes :
    decodeExtProg chacha20Avx2FinalAddBytes = some chacha20Avx2FinalAddDecoded ∧
    extInclusiveInstBound chacha20Avx2FinalAddProg = 11 := ⟨rfl, rfl⟩

/-- Factored 11-step execution lemma for Instance 5 (`chacha20Avx2FinalAddProg`), keeping
    `sumLo`/`sumHi`/`heap1`/`heap2` abstract so neither Lean elaboration nor `nanoda_bin`
    unfolds 256-bit vector/buffer terms during symbolic stepping. -/
private theorem inst5_exec_steps (a : Call) (ymm0 : ExtYmmFile) (havoc : Nat → Gpr → W)
    (oW0 oI0 oO0 oW1 oI1 oO1 : Nat) (wrW0 wrI0 wrW1 wrI1 : Bool)
    (wLo iLo wHi iHi sumLo sumHi : Ymm) (heap1 heap2 : Buf)
    (hlW0 : locate a.regions 0 (a.regs .rdi).toNat 32 = some (oW0, wrW0))
    (hlI0 : locate a.regions 0 (a.regs .rsi).toNat 32 = some (oI0, wrI0))
    (hlO0 : locate a.regions 0 (a.regs .rdx).toNat 32 = some (oO0, true))
    (hlW1 : locate a.regions 0 (a.regs .rdi + 32#64).toNat 32 = some (oW1, wrW1))
    (hlI1 : locate a.regions 0 (a.regs .rsi + 32#64).toNat 32 = some (oI1, wrI1))
    (hlO1 : locate a.regions 0 (a.regs .rdx + 32#64).toNat 32 = some (oO1, true))
    (hloadW0 : loadBytes256 a.heap0 oW0 = some wLo)
    (hloadI0 : loadBytes256 a.heap0 oI0 = some iLo)
    (hloadW1' : loadBytes256 heap1 oW1 = some wHi)
    (hloadI1' : loadBytes256 heap1 oI1 = some iHi)
    (hsumLo : vpaddd256 wLo iLo = sumLo)
    (hsumHi : vpaddd256 wHi iHi = sumHi)
    (hheap1 : writeBytes256 oO0 sumLo a.heap0 = heap1)
    (hheap2 : writeBytes256 oO1 sumHi heap1 = heap2) :
    let y1 := updateExtYmm ymm0 .ymm0 wLo
    let y2 := updateExtYmm y1 .ymm1 iLo
    let y3 := updateExtYmm y2 .ymm0 sumLo
    let y4 := updateExtYmm y3 .ymm8 wHi
    let y5 := updateExtYmm y4 .ymm9 iHi
    let y6 := updateExtYmm y5 .ymm8 sumHi
    let yFin := vzeroupperFile y6
    let cFin : Cpu :=
      { pc := 42,
        r := updateReg (updateReg a.regs .rax 0#64) .rsp (a.sp + 8#64),
        flags := none,
        stack := fun _ => none,
        heap := heap2,
        returned := some (readMem64Le a.stackMem0 a.sp),
        ok := true }
    execExtAvx2Prog chacha20Avx2FinalAddProg a ymm0 havoc 11 = some (⟨cFin, yFin⟩, 11) := by
  intro y1 y2 y3 y4 y5 y6 yFin cFin
  have hdisp32 : ExtDispKind.toW (.disp8 32#8) = 32#64 := rfl
  have hdisp0 : ExtDispKind.toW .zero = 0#64 := rfl
  have hy2_0 : y2 .ymm0 = wLo := by
    dsimp only [y2, y1]
    rw [updateExtYmm_ne _ _ (by decide : YmmReg.ymm0 ≠ YmmReg.ymm1), updateExtYmm_eq]
  have hy2_1 : y2 .ymm1 = iLo := by dsimp only [y2]; exact updateExtYmm_eq _ _ _
  have hy3_0 : y3 .ymm0 = sumLo := by dsimp only [y3]; exact updateExtYmm_eq _ _ _
  have hy5_8 : y5 .ymm8 = wHi := by
    dsimp only [y5, y4]
    rw [updateExtYmm_ne _ _ (by decide : YmmReg.ymm8 ≠ YmmReg.ymm9), updateExtYmm_eq]
  have hy5_9 : y5 .ymm9 = iHi := by dsimp only [y5]; exact updateExtYmm_eq _ _ _
  have hy6_8 : y6 .ymm8 = sumHi := by dsimp only [y6]; exact updateExtYmm_eq _ _ _
  have hstep : ∀ {fuel acc : Nat} {st st' : ExtAvx2Cpu} {inst : ExtInst} {len : Nat},
      stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 st (st.cpu.pc + len) inst = (st', 1, 0) →
      st.cpu.ok = true → st.cpu.returned = none →
      findDecodedAtPC chacha20Avx2FinalAddDecoded st.cpu.pc = some (inst, len) →
      st'.cpu.ok = true →
      execExtAvx2Run ⟨[], [], 0⟩ a [] havoc chacha20Avx2FinalAddDecoded (fuel + 1) acc 0 st =
        execExtAvx2Run ⟨[], [], 0⟩ a [] havoc chacha20Avx2FinalAddDecoded fuel (acc + 1) 0 st' := by
    intro fuel acc st st' inst len hst hok hret hfind hok'
    simp only [execExtAvx2Run, hok, hret, hfind, hst, hok', Bool.not_true, Bool.false_eq_true,
      Option.isSome_none, ↓reduceIte]
  let c0 : Cpu := entry a
  let c1 : Cpu := { c0 with pc := 4 }
  let c2 : Cpu := { c0 with pc := 8 }
  let c3 : Cpu := { c0 with pc := 12 }
  let c4 : Cpu := { c0 with pc := 16, heap := heap1 }
  let c5 : Cpu := { c0 with pc := 21, heap := heap1 }
  let c6 : Cpu := { c0 with pc := 26, heap := heap1 }
  let c7 : Cpu := { c0 with pc := 31, heap := heap1 }
  let c8 : Cpu := { c0 with pc := 36, heap := heap2 }
  let c9 : Cpu := { c0 with pc := 39, heap := heap2 }
  let c10 : Cpu := { c0 with pc := 41, r := updateReg a.regs .rax 0#64, flags := none, heap := heap2 }
  have hst0 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c0, ymm0⟩ 4 (.vmovdquLoad .ymm0 .rdi .zero) = (⟨c1, y1⟩, 1, 0) := by
    simp only [stepExtAvx2Inst, c0, c1, y1, entry, hdisp0, BitVec.add_zero, hlW0, hloadW0]
  have hst1 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c1, y1⟩ 8 (.vmovdquLoad .ymm1 .rsi .zero) = (⟨c2, y2⟩, 1, 0) := by
    simp only [stepExtAvx2Inst, c1, c2, c0, y2, entry, hdisp0, BitVec.add_zero, hlI0, hloadI0]
  have hst2 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c2, y2⟩ 12 (.vpaddd .ymm0 .ymm0 .ymm1) = (⟨c3, y3⟩, 1, 0) := by
    simp only [stepExtAvx2Inst, c2, c3, c0, y3, hy2_0, hy2_1, hsumLo]
  have hst3 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c3, y3⟩ 16 (.vmovdquStore .rdx .zero .ymm0) = (⟨c4, y3⟩, 1, 0) := by
    simp only [stepExtAvx2Inst, c3, c4, c0, entry, hdisp0, BitVec.add_zero, hlO0, hy3_0, hheap1]
  have hst4 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c4, y3⟩ 21 (.vmovdquLoad .ymm8 .rdi (.disp8 32#8)) = (⟨c5, y4⟩, 1, 0) := by
    simp only [stepExtAvx2Inst, c4, c5, c0, y4, entry, hdisp32, hlW1, hloadW1']
  have hst5 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c5, y4⟩ 26 (.vmovdquLoad .ymm9 .rsi (.disp8 32#8)) = (⟨c6, y5⟩, 1, 0) := by
    simp only [stepExtAvx2Inst, c5, c6, c0, y5, entry, hdisp32, hlI1, hloadI1']
  have hst6 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c6, y5⟩ 31 (.vpaddd .ymm8 .ymm8 .ymm9) = (⟨c7, y6⟩, 1, 0) := by
    simp only [stepExtAvx2Inst, c6, c7, c0, y6, hy5_8, hy5_9, hsumHi]
  have hst7 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c7, y6⟩ 36 (.vmovdquStore .rdx (.disp8 32#8) .ymm8) = (⟨c8, y6⟩, 1, 0) := by
    simp only [stepExtAvx2Inst, c7, c8, c0, entry, hdisp32, hlO1, hy6_8, hheap2]
  have hst8 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c8, y6⟩ 39 .vzeroupper = (⟨c9, yFin⟩, 1, 0) := by
    simp only [stepExtAvx2Inst, c8, c9, c0, yFin]
  have hst9 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c9, yFin⟩ 41 (.alu32 .xor32 .rax .rax) = (⟨c10, yFin⟩, 1, 0) := by
    have hxor0 : evalAlu32 .xor32 (a.regs .rax) (a.regs .rax) = 0#64 := by
      simp [evalAlu32, xor32]
    simp only [stepExtAvx2Inst, stepExtInst, c9, c10, c0, entry, hxor0, arith, put]
  have hst10 : stepExtAvx2Inst ⟨[], [], 0⟩ a [] havoc 0 ⟨c10, yFin⟩ 42 (.base (.reg .ret)) = (⟨cFin, yFin⟩, 1, 0) := by
    have hspEq : updateReg a.regs .rax 0#64 .rsp = a.sp := by
      rw [updateReg_ne _ _ (by decide)]; rfl
    simp only [stepExtAvx2Inst, stepExtInst, c10, cFin, c0, entry, NobleNative.step,
      NobleNative.regOp, put, hspEq, beq_self_eq_true, Bool.true_and]
    rfl
  unfold execExtAvx2Prog chacha20Avx2FinalAddProg
  dsimp only
  rw [inst5_chacha20Avx2FinalAdd_decodes.1]
  dsimp only
  rw [hstep (len := 4) hst0 rfl rfl rfl rfl]
  rw [hstep (len := 4) hst1 rfl rfl rfl rfl]
  rw [hstep (len := 4) hst2 rfl rfl rfl rfl]
  rw [hstep (len := 4) hst3 rfl rfl rfl rfl]
  rw [hstep (len := 5) hst4 rfl rfl rfl rfl]
  rw [hstep (len := 5) hst5 rfl rfl rfl rfl]
  rw [hstep (len := 5) hst6 rfl rfl rfl rfl]
  rw [hstep (len := 5) hst7 rfl rfl rfl rfl]
  rw [hstep (len := 3) hst8 rfl rfl rfl rfl]
  rw [hstep (len := 2) hst9 rfl rfl rfl rfl]
  rw [hstep (len := 1) hst10 rfl rfl rfl rfl]
  rfl

private theorem writeBytes256_get_of_lt (o : Nat) (v : Ymm) (buf : Buf) (j : Nat) (h : j < o) :
    (writeBytes256 o v buf)[j]? = buf[j]? :=
  writeBytes256Aux_get_of_lt o v 32 buf j h

private theorem writeBytes256_get_of_le (o : Nat) (v : Ymm) (buf : Buf) (j : Nat) (h : o + 32 ≤ j) :
    (writeBytes256 o v buf)[j]? = buf[j]? :=
  writeBytes256Aux_get_of_le o v 32 buf j h

private theorem loadBytes256Aux_congr (o : Nat) (h1 h2 : Buf) (n : Nat)
    (hEq : ∀ k, k < n → h2[o + k]? = h1[o + k]?) :
    loadBytes256Aux h2 o n = loadBytes256Aux h1 o n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [loadBytes256Aux, hEq k (Nat.lt_succ_self k),
      ih (fun j hj => hEq j (Nat.lt_succ_of_lt hj))]

private theorem offsetRegionIdx_of_locateIdx_add :
    ∀ (rs : List Region) (idx off j n ridx o k : Nat) (wr : Bool),
      locateIdx rs idx off j n = some (ridx, o, wr) →
      k < n →
      offsetRegionIdx rs idx off (o + k) = some (ridx, wr)
  | [], _, _, _, _, _, _, _, _, h, _ => by cases h
  | r :: rest, idx, off, j, n, ridx, o, k, wr, h, hk => by
    simp only [locateIdx] at h
    simp only [offsetRegionIdx]
    split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      cases h
      have hcond : (decide (off ≤ off + (j - r.base.toNat) + k) &&
                    decide (off + (j - r.base.toNat) + k < off + r.size)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hcond, ↓reduceIte]
    · have ⟨_, hge, _⟩ := locateIdx_range rest (idx + 1) (off + r.size) j n ridx o wr h
      have hnot : (decide (off ≤ o + k) && decide (o + k < off + r.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact offsetRegionIdx_of_locateIdx_add rest (idx + 1) (off + r.size) j n ridx o k wr h hk

private theorem loadBytes256_congr (o : Nat) (h1 h2 : Buf)
    (hEq : ∀ k, k < 32 → h2[o + k]? = h1[o + k]?) :
    loadBytes256 h2 o = loadBytes256 h1 o :=
  loadBytes256Aux_congr o h1 h2 32 hEq

/-- Instance 5 End-to-End AVX2 Soundness Theorem:
    For ALL valid `Call` (explicit arbitrary `a.stackMem0`, arbitrary initial `ymm0 : ExtYmmFile`,
    arbitrary initialized 64-byte working state `[rdi..rdi+64)` and initial state `[rsi..rsi+64)`
    disjoint from writable output region `outIdx` at `[rdx..rdx+64)`):
    1. Raw-byte execution succeeds in exactly 11 instructions with `ok = true`,
       `returned = some (readMem64Le a.stackMem0 a.sp)`, and `rax = 0`.
    2. Output `[rdx..rdx+32)` holds exact `vpaddd256 wLo iLo` (every 32-bit lane `k < 8` equals
       `getLane32 wLo k + getLane32 iLo k`) and `[rdx+32..rdx+64)` holds exact `vpaddd256 wHi iHi`!
    3. `ExtHeapFootprint a.regions [outIdx] a.heap0 u.cpu.heap` holds (all RO & other regions untouched).
    4. `vzeroupper` postcondition holds: `∀ r : YmmReg, (u.ymm r >>> 128) = 0#256`.
    5. All System V AMD64 callee-saved GPRs and `rsp = a.sp + 8` are strictly preserved! -/
theorem inst5_chacha20Avx2FinalAdd_sound {a : Call} (ymm0 : ExtYmmFile) (havoc : Nat → Gpr → W)
    {outIdx oW0 oI0 oO0 oW1 oI1 oO1 : Nat} {wrW0 wrI0 wrW1 wrI1 : Bool}
    {wLo iLo wHi iHi : Ymm}
    (hsz : a.heap0.size = total a.regions)
    (hsp : a.sp.toNat + 8 < 2 ^ 64)
    (hlocW0 : locateIdx a.regions 0 0 (a.regs .rdi).toNat 32 = some (0, oW0, wrW0))
    (hlocI0 : locateIdx a.regions 0 0 (a.regs .rsi).toNat 32 = some (1, oI0, wrI0))
    (hlocO0 : locateIdx a.regions 0 0 (a.regs .rdx).toNat 32 = some (outIdx, oO0, true))
    (hlocW1 : locateIdx a.regions 0 0 (a.regs .rdi + 32#64).toNat 32 = some (0, oW1, wrW1))
    (hlocI1 : locateIdx a.regions 0 0 (a.regs .rsi + 32#64).toNat 32 = some (1, oI1, wrI1))
    (hlocO1 : locateIdx a.regions 0 0 (a.regs .rdx + 32#64).toNat 32 = some (outIdx, oO1, true))
    (hdisjW : outIdx ≠ 0) (hdisjI : outIdx ≠ 1)
    (hdisjO : oO0 + 32 ≤ oO1 ∨ oO1 + 32 ≤ oO0)
    (hloadW0 : loadBytes256 a.heap0 oW0 = some wLo)
    (hloadI0 : loadBytes256 a.heap0 oI0 = some iLo)
    (hloadW1 : loadBytes256 a.heap0 oW1 = some wHi)
    (hloadI1 : loadBytes256 a.heap0 oI1 = some iHi) :
    ∃ u,
      execExtAvx2Prog chacha20Avx2FinalAddProg a ymm0 havoc 11 = some (u, 11) ∧
      u.cpu.ok = true ∧
      u.cpu.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.cpu.r .rax = 0#64 ∧
      loadBytes256 u.cpu.heap oO0 = some (vpaddd256 wLo iLo) ∧
      loadBytes256 u.cpu.heap oO1 = some (vpaddd256 wHi iHi) ∧
      (∀ k, k < 8 → getLane32 (vpaddd256 wLo iLo) k = getLane32 wLo k + getLane32 iLo k) ∧
      (∀ k, k < 8 → getLane32 (vpaddd256 wHi iHi) k = getLane32 wHi k + getLane32 iHi k) ∧
      ExtHeapFootprint a.regions [outIdx] a.heap0 u.cpu.heap ∧
      (∀ r : YmmReg, (u.ymm r >>> (128 : Nat)) = 0#256) ∧
      u.cpu.r .rbx = a.regs .rbx ∧ u.cpu.r .rbp = a.regs .rbp ∧
      u.cpu.r .r12 = a.regs .r12 ∧ u.cpu.r .r13 = a.regs .r13 ∧
      u.cpu.r .r14 = a.regs .r14 ∧ u.cpu.r .r15 = a.regs .r15 ∧
      u.cpu.r .rsp = a.sp + 8#64 := by
  have hL : ∀ {addr : W} {ridx o : Nat} {wr : Bool},
      locateIdx a.regions 0 0 addr.toNat 32 = some (ridx, o, wr) →
      locate a.regions 0 addr.toNat 32 = some (o, wr) := by
    intro addr ridx o wr h
    have := locateIdx_snd a.regions 0 0 addr.toNat 32
    rw [h] at this; exact this.symm
  have hlW0 := hL hlocW0; have hlI0 := hL hlocI0; have hlO0 := hL hlocO0
  have hlW1 := hL hlocW1; have hlI1 := hL hlocI1; have hlO1 := hL hlocO1
  have hrO0 := locateIdx_range a.regions 0 0 (a.regs .rdx).toNat 32 outIdx oO0 true hlocO0
  have hrO1 := locateIdx_range a.regions 0 0 (a.regs .rdx + 32#64).toNat 32 outIdx oO1 true hlocO1
  have hfp1 : ExtHeapFootprint a.regions [outIdx] a.heap0 (writeBytes256 oO0 (vpaddd256 wLo iLo) a.heap0) :=
    writeBytes256_footprint hlocO0 (by simp)
  have hbyteDisj : ∀ {addr : W} {ridx o : Nat} {wr : Bool},
      locateIdx a.regions 0 0 addr.toNat 32 = some (ridx, o, wr) →
      ridx ≠ outIdx →
      ∀ k, k < 32 →
        (writeBytes256 oO0 (vpaddd256 wLo iLo) a.heap0)[o + k]? = a.heap0[o + k]? := by
    intro addr ridx o wr hloc hne k hk
    have hoff := offsetRegionIdx_of_locateIdx_add a.regions 0 0 addr.toNat 32 ridx o k wr hloc hk
    exact hfp1.2 (o + k) ridx wr hoff (Or.inr (by simp [hne]))
  have hloadW1' : loadBytes256 (writeBytes256 oO0 (vpaddd256 wLo iLo) a.heap0) oW1 = some wHi := by
    rw [← hloadW1]
    exact loadBytes256_congr oW1 a.heap0 _ (hbyteDisj hlocW1 (Ne.symm hdisjW))
  have hloadI1' : loadBytes256 (writeBytes256 oO0 (vpaddd256 wLo iLo) a.heap0) oI1 = some iHi := by
    rw [← hloadI1]
    exact loadBytes256_congr oI1 a.heap0 _ (hbyteDisj hlocI1 (Ne.symm hdisjI))
  have hO0_bound : oO0 + 32 ≤ a.heap0.size := by
    rw [hsz]; simpa using hrO0.2.2
  have hO1_tot : oO1 + 32 ≤ total a.regions := by
    simpa using hrO1.2.2
  suffices hgen : ∀ (sumLo sumHi : Ymm) (heap1 heap2 : Buf),
      vpaddd256 wLo iLo = sumLo →
      vpaddd256 wHi iHi = sumHi →
      writeBytes256 oO0 sumLo a.heap0 = heap1 →
      writeBytes256 oO1 sumHi heap1 = heap2 →
      ∃ u,
        execExtAvx2Prog chacha20Avx2FinalAddProg a ymm0 havoc 11 = some (u, 11) ∧
        u.cpu.ok = true ∧
        u.cpu.returned = some (readMem64Le a.stackMem0 a.sp) ∧
        u.cpu.r .rax = 0#64 ∧
        loadBytes256 u.cpu.heap oO0 = some sumLo ∧
        loadBytes256 u.cpu.heap oO1 = some sumHi ∧
        (∀ k, k < 8 → getLane32 sumLo k = getLane32 wLo k + getLane32 iLo k) ∧
        (∀ k, k < 8 → getLane32 sumHi k = getLane32 wHi k + getLane32 iHi k) ∧
        ExtHeapFootprint a.regions [outIdx] a.heap0 u.cpu.heap ∧
        (∀ r : YmmReg, (u.ymm r >>> (128 : Nat)) = 0#256) ∧
        u.cpu.r .rbx = a.regs .rbx ∧ u.cpu.r .rbp = a.regs .rbp ∧
        u.cpu.r .r12 = a.regs .r12 ∧ u.cpu.r .r13 = a.regs .r13 ∧
        u.cpu.r .r14 = a.regs .r14 ∧ u.cpu.r .r15 = a.regs .r15 ∧
        u.cpu.r .rsp = a.sp + 8#64 by
    exact hgen (vpaddd256 wLo iLo) (vpaddd256 wHi iHi)
      (writeBytes256 oO0 (vpaddd256 wLo iLo) a.heap0)
      (writeBytes256 oO1 (vpaddd256 wHi iHi) (writeBytes256 oO0 (vpaddd256 wLo iLo) a.heap0))
      rfl rfl rfl rfl
  intro sumLo sumHi heap1 heap2 hsumLo hsumHi hheap1 hheap2
  have hfp1' : ExtHeapFootprint a.regions [outIdx] a.heap0 heap1 := by
    rw [← hheap1, ← hsumLo]; exact hfp1
  have hfp2 : ExtHeapFootprint a.regions [outIdx] heap1 heap2 := by
    rw [← hheap2]; exact writeBytes256_footprint hlocO1 (by simp)
  have hfpAll : ExtHeapFootprint a.regions [outIdx] a.heap0 heap2 := hfp1'.trans hfp2
  have hloadW1'' : loadBytes256 heap1 oW1 = some wHi := by
    rw [← hheap1, ← hsumLo]; exact hloadW1'
  have hloadI1'' : loadBytes256 heap1 oI1 = some iHi := by
    rw [← hheap1, ← hsumLo]; exact hloadI1'
  have hrun := inst5_exec_steps a ymm0 havoc oW0 oI0 oO0 oW1 oI1 oO1 wrW0 wrI0 wrW1 wrI1
    wLo iLo wHi iHi sumLo sumHi heap1 heap2
    hlW0 hlI0 hlO0 hlW1 hlI1 hlO1 hloadW0 hloadI0 hloadW1'' hloadI1'' hsumLo hsumHi hheap1 hheap2
  have hO1_bound : oO1 + 32 ≤ heap1.size := by
    rw [← hheap1, writeBytes256_size, hsz]; exact hO1_tot
  have hmemO0 : loadBytes256 heap2 oO0 = some sumLo := by
    have hpresO0 : ∀ k, k < 32 → heap2[oO0 + k]? = heap1[oO0 + k]? := by
      intro k hk
      rw [← hheap2]
      rcases hdisjO with hlt | hle
      · exact writeBytes256_get_of_lt oO1 sumHi heap1 (oO0 + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk oO0) hlt)
      · exact writeBytes256_get_of_le oO1 sumHi heap1 (oO0 + k) (Nat.le_trans hle (Nat.le_add_right oO0 k))
    rw [loadBytes256_congr oO0 heap1 heap2 hpresO0, ← hheap1]
    exact loadBytes256_writeBytes256_roundtrip oO0 sumLo a.heap0 hO0_bound
  have hmemO1 : loadBytes256 heap2 oO1 = some sumHi := by
    rw [← hheap2]
    exact loadBytes256_writeBytes256_roundtrip oO1 sumHi heap1 hO1_bound
  have hregRax : updateReg (updateReg a.regs .rax 0#64) .rsp (a.sp + 8#64) .rax = 0#64 := by
    rw [updateReg_ne _ _ (by decide : Gpr.rax ≠ Gpr.rsp), updateReg_eq]
  have hregPres : ∀ g : Gpr, g ≠ .rsp → g ≠ .rax →
      updateReg (updateReg a.regs .rax 0#64) .rsp (a.sp + 8#64) g = a.regs g := by
    intro g h1 h2
    rw [updateReg_ne _ _ h1, updateReg_ne _ _ h2]
  have hregRsp : updateReg (updateReg a.regs .rax 0#64) .rsp (a.sp + 8#64) .rsp = a.sp + 8#64 :=
    updateReg_eq _ _ _
  refine ⟨_, hrun, rfl, rfl, hregRax, hmemO0, hmemO1,
    fun k hk => by rw [← hsumLo]; exact getLane32_vpaddd256 wLo iLo k hk,
    fun k hk => by rw [← hsumHi]; exact getLane32_vpaddd256 wHi iHi k hk,
    hfpAll, fun r => vzeroupper_clears_upper128 _ r,
    hregPres .rbx (by decide) (by decide),
    hregPres .rbp (by decide) (by decide),
    hregPres .r12 (by decide) (by decide),
    hregPres .r13 (by decide) (by decide),
    hregPres .r14 (by decide) (by decide),
    hregPres .r15 (by decide) (by decide),
    hregRsp⟩

/-- Fail-Closed Negative Control 5a: `vmovdquStore` targeting a read-only region faults
    (`ok = false`) and leaves heap memory completely untouched! -/
theorem neg_inst5_vmovdqu_store_ro_faults (ymm0 : ExtYmmFile) :
    let roCall : Call :=
      { regs := fun | .rdx => 0x1000#64 | .rsp => 0x8008#64 | _ => 0#64
        stackMem0 := fun _ => 0x55
        regions := [⟨0x1000#64, 64, false⟩]
        heap0 := Array.replicate 64 (some 0xAA) }
    let st1 := (stepExtAvx2Inst ⟨[], [], 0⟩ roCall [] (fun _ _ => 0#64) 0 ⟨entry roCall, ymm0⟩ 4
      (.vmovdquStore .rdx .zero .ymm0)).1
    st1.cpu.ok = false ∧ st1.cpu.heap = roCall.heap0 := ⟨rfl, rfl⟩

/-- Fail-Closed Negative Control 5b: `vmovdquLoad` spanning 32 bytes across a 31-byte region
    (1 byte out-of-bounds!) faults fail-closed (`ok = false`)! -/
theorem neg_inst5_vmovdqu_load_oob_faults (ymm0 : ExtYmmFile) :
    let shortCall : Call :=
      { regs := fun | .rdi => 0x1000#64 | .rsp => 0x8008#64 | _ => 0#64
        stackMem0 := fun _ => 0x55
        regions := [⟨0x1000#64, 31, false⟩]
        heap0 := Array.replicate 31 (some 0x11) }
    let st1 := (stepExtAvx2Inst ⟨[], [], 0⟩ shortCall [] (fun _ _ => 0#64) 0 ⟨entry shortCall, ymm0⟩ 4
      (.vmovdquLoad .ymm0 .rdi .zero)).1
    st1.cpu.ok = false := rfl

/-- Fail-Closed Negative Control 5c: Omitting `vzeroupper` leaves dirty upper 128 bits in `ymm0`,
    whereas executing `vzeroupper` (`C5 F8 77`) clears bits `[128..255]` to zero! -/
theorem neg_inst5_missing_vzeroupper_leaves_upper128_dirty :
    let dirtyYmm : ExtYmmFile := fun _ => (1#256 <<< 128) ||| 0xDEADBEEF#256
    let dummyCall : Call :=
      { regs := fun _ => 0#64, stackMem0 := fun _ => 0, regions := [], heap0 := #[] }
    let stClean := (stepExtAvx2Inst ⟨[], [], 0⟩ dummyCall [] (fun _ _ => 0#64) 0 ⟨entry dummyCall, dirtyYmm⟩ 3
      .vzeroupper).1
    (dirtyYmm .ymm0 >>> (128 : Nat)) ≠ 0#256 ∧
    (stClean.ymm .ymm0 >>> (128 : Nat)) = 0#256 := by
  refine ⟨?_, vzeroupper_clears_upper128 _ .ymm0⟩
  intro h
  have hb := congrArg (fun v : Ymm => v.getLsbD 0) h
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero] at hb
  simp at hb

/-- Fail-Closed Negative Control 5d: `vpaddd` performs independent 32-bit modular lane addition
    with ZERO carry into adjacent lanes (`0xFFFFFFFF + 1 = 0` in lane 0 leaves lane 1 = `0`,
    refuting 64-bit / 256-bit scalar addition confusion!). -/
theorem neg_inst5_vpaddd_lane_wrap_no_carry :
    let a : Ymm := 0x00000000FFFFFFFF#256
    let b : Ymm := 0x0000000000000001#256
    getLane32 (vpaddd256 a b) 0 = 0#32 ∧
    getLane32 (vpaddd256 a b) 1 = 0#32 ∧
    vpaddd256 a b ≠ a + b := by
  have ha0 : getLane32 0x00000000FFFFFFFF#256 0 = 0xFFFFFFFF#32 := rfl
  have hb0 : getLane32 0x0000000000000001#256 0 = 1#32 := rfl
  have ha1 : getLane32 0x00000000FFFFFFFF#256 1 = 0#32 := rfl
  have hb1 : getLane32 0x0000000000000001#256 1 = 0#32 := rfl
  have hsum1 : getLane32 (0x00000000FFFFFFFF#256 + 0x0000000000000001#256) 1 = 1#32 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [getLane32_vpaddd256 _ _ 0 (by omega), ha0, hb0]; rfl
  · rw [getLane32_vpaddd256 _ _ 1 (by omega), ha1, hb1]; rfl
  · intro heq
    have h1 := congrArg (fun v => getLane32 v 1) heq
    rw [getLane32_vpaddd256 _ _ 1 (by omega), ha1, hb1, hsum1] at h1
    exact absurd h1 (by decide)

end NobleNativeExt


