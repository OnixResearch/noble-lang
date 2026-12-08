import X86_64StoreWorldSem
import X86_64RegAllocLinkedSem

/-!
# Verified Superoptimization & AVX2 256-Bit SIMD Companion Semantics (`X86_64RegAllocSuperoptSem`)

Pure Lean 4.35 companion module (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, strict 8 MiB `nanoda_bin` +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`) importing `X86_64RegAllocLinkedSem`
and `X86_64StoreWorldSem` **strictly read-only** (zero edits to SHA/BLAKE3-pinned base semantics!).

## Formalized Superoptimization Families
1. **Family A — Immediate-Operand & Compact x86-64 Encodings:**
   - Exact machine-byte decode + `StoreWorldStmt` refinement equivalence for:
     - `add/sub/and/or/xor r64, imm8/imm32` (`aluRI8` / `aluRI32`)
     - `cmp r64, imm8/imm32` + `setcc al` + `movzx` (`cmpRI8` / `cmpRI32`)
     - `mov r32, imm32` zero-extending 64-bit immediate load (`movImm32Z`)
     - `shl/shr r64, imm8` (`shiftImm8`) and 3-byte `shl/shr r64, 1` (`shiftOne`)
     - Direct `[base + 0/disp8/disp32]` memory loads & stores (`u8`/`u16`/`u32`/`u64`)
     - 3-operand `lea r64, [base + disp8/disp32]` (`leaDisp`)
     - 3-operand `imul r64, r64, imm8/imm32` (`imulRRI8` / `imulRRI32`)
     - 2–3 byte `mov r32, r32` zero-extending 32-bit mask (`mov32ZextRR`, exact `x & 0xFFFFFFFF`)
2. **Family B — Verified AVX2 256-Bit SIMD Vector Primitives:**
   - Explicit 256-bit `Ymm` register file (`Ymm0..Ymm15 : BitVec 256`, 32×u8 / 8×u32 / 4×u64 lanes).
   - Exact 2-byte (`0xC5`) and 3-byte (`0xC4`) VEX-prefix encoding & independent raw-byte decoding for
     `vmovdqu ymm, [mem]`, `vmovdqu [mem], ymm`, `vpaddd ymm, ymm, ymm`, `vpxor ymm, ymm, ymm`,
     and `vzeroupper` (`C5 F8 77`).
   - Vector-to-scalar `StoreWorldStmt` refinement equivalence theorems:
     - `simd_xor32_bytes_eq_scalar_loop` (exact 32-byte XOR loop equivalence, disjoint OR in-place)
     - `simd_add32_8x_eq_scalar_lanes` (exact 8×u32 lane-addition loop equivalence, disjoint OR in-place)
   - Concrete standalone System V AMD64 20-byte AVX2 kernels + 5 fail-closed negative controls.
-/

namespace X86_64RegAllocSuperoptSem

open NobleMemSem (Mem MemRange memFramePreserved inRange inAnyRangeSpanB
  readU8Bv readU16 readU32 readU64 writeU8Bv writeU16 writeU32 writeU64)
open X86_64CallLinkSem (ScalarBinOp LoadWidth evalScalarBinOp readLoadWidth
  SlotEnv updateSlot initSlotEnv)
open X86_64StoreWorldSem (StoreWidth MemRegionClass StoreWorldStmt StoreWorldProg World
  evalStoreWorldStmt evalStoreWorldProg evalSWForIter writeStoreWidth)
open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le writeMem64Le
  encodeInst decodePrefix wfInst decodePrefix_encodeInst
  evalAluOp evalShiftOp evalCond flagsOfSub flagsOfTest rexByte
  u32ToLeBytes leBytesToU32)
open X86_64RegAllocLinkedSem (LinkedX86Inst wfLinkedInst encodeLinkedInst
  decodeLinkedPrefix decodeExtPrefix decodeSibIdx encodeSibTail)

/-! ============================================================================
    SECTION 1: 256-Bit YMM Vector Register File & Pure-Kernel Lane Algebra
    ============================================================================ -/

/-- 256-bit AVX2 vector register (32×u8, 8×u32, or 4×u64 little-endian lanes). -/
abbrev Ymm := BitVec 256

/-- All 16 AVX2 architectural 256-bit vector registers (`ymm0..ymm15`). -/
inductive YmmReg where
  | ymm0 | ymm1 | ymm2  | ymm3  | ymm4  | ymm5  | ymm6  | ymm7
  | ymm8 | ymm9 | ymm10 | ymm11 | ymm12 | ymm13 | ymm14 | ymm15
  deriving DecidableEq, Repr

/-- Hardware 4-bit register encoding (`0..15`). -/
def YmmReg.enc : YmmReg → UInt8
  | .ymm0  => 0  | .ymm1  => 1  | .ymm2  => 2  | .ymm3  => 3
  | .ymm4  => 4  | .ymm5  => 5  | .ymm6  => 6  | .ymm7  => 7
  | .ymm8  => 8  | .ymm9  => 9  | .ymm10 => 10 | .ymm11 => 11
  | .ymm12 => 12 | .ymm13 => 13 | .ymm14 => 14 | .ymm15 => 15

/-- Decode a 4-bit hardware YMM register encoding (`0..15`). -/
def YmmReg.ofEnc? : UInt8 → Option YmmReg
  | 0  => some .ymm0  | 1  => some .ymm1  | 2  => some .ymm2  | 3  => some .ymm3
  | 4  => some .ymm4  | 5  => some .ymm5  | 6  => some .ymm6  | 7  => some .ymm7
  | 8  => some .ymm8  | 9  => some .ymm9  | 10 => some .ymm10 | 11 => some .ymm11
  | 12 => some .ymm12 | 13 => some .ymm13 | 14 => some .ymm14 | 15 => some .ymm15
  | _  => none

def YmmReg.low3 (r : YmmReg) : UInt8 := r.enc &&& 7
def YmmReg.isExt (r : YmmReg) : Bool := decide (r.enc.toNat ≥ 8)

def YmmReg.ofExtLow3 (ext : Bool) (low3 : UInt8) : Option YmmReg :=
  YmmReg.ofEnc? ((if ext then 8 else 0) + (low3 &&& 7))

theorem YmmReg.ofEnc?_enc (r : YmmReg) : YmmReg.ofEnc? r.enc = some r := by
  cases r <;> rfl

theorem YmmReg.ofExtLow3_eq (r : YmmReg) : YmmReg.ofExtLow3 r.isExt r.low3 = some r := by
  cases r <;> rfl

/-- Total 256-bit YMM register file. -/
abbrev YmmFile := YmmReg → Ymm

def updateYmm (ymms : YmmFile) (r : YmmReg) (v : Ymm) : YmmFile :=
  fun r' => if r' == r then v else ymms r'

@[simp] theorem updateYmm_eq (ymms : YmmFile) (r : YmmReg) (v : Ymm) :
    updateYmm ymms r v r = v := by
  simp [updateYmm]

theorem updateYmm_ne (ymms : YmmFile) {r r' : YmmReg} (v : Ymm) (h : r' ≠ r) :
    updateYmm ymms r v r' = ymms r' := by
  simp [updateYmm, beq_false_of_ne h]

/-- Extract 8-bit byte lane `j` (`0..31`, little-endian) from a 256-bit `Ymm`. -/
@[simp] def getByte (v : Ymm) (j : Nat) : BitVec 8 :=
  BitVec.extractLsb' (8 * j) 8 v

/-- Extract 32-bit dword lane `i` (`0..7`, little-endian) from a 256-bit `Ymm`. -/
@[simp] def getDword (v : Ymm) (i : Nat) : BitVec 32 :=
  BitVec.extractLsb' (32 * i) 32 v

/-- Extract 64-bit qword lane `q` (`0..3`, little-endian) from a 256-bit `Ymm`. -/
@[simp] def getQword (v : Ymm) (q : Nat) : BitVec 64 :=
  BitVec.extractLsb' (64 * q) 64 v

/-- Build the low `n` byte lanes of a 256-bit `Ymm` from a lane function. -/
def ofBytesAux (f : Nat → BitVec 8) : Nat → Ymm
  | 0 => 0#256
  | k + 1 => ofBytesAux f k ||| (BitVec.zeroExtend 256 (f k) <<< (8 * k))

/-- Construct a 256-bit `Ymm` from 32 little-endian byte lanes `f 0 .. f 31`. -/
def ofBytes (f : Nat → BitVec 8) : Ymm := ofBytesAux f 32

/-- Build the low `n` 32-bit dword lanes of a 256-bit `Ymm` from a lane function. -/
def ofDwordsAux (f : Nat → BitVec 32) : Nat → Ymm
  | 0 => 0#256
  | k + 1 => ofDwordsAux f k ||| (BitVec.zeroExtend 256 (f k) <<< (32 * k))

/-- Construct a 256-bit `Ymm` from 8 little-endian 32-bit dword lanes `f 0 .. f 7`. -/
def ofDwords (f : Nat → BitVec 32) : Ymm := ofDwordsAux f 8

private theorem getLsbD_ofBytesAux (f : Nat → BitVec 8) (n bit : Nat) (hn : n ≤ 32) (hbit : bit < 256) :
    (ofBytesAux f n).getLsbD bit =
      if bit < 8 * n then (f (bit / 8)).getLsbD (bit % 8) else false := by
  induction n with
  | zero => simp [ofBytesAux]
  | succ k ih =>
    unfold ofBytesAux
    rw [BitVec.getLsbD_or, ih (by omega), BitVec.getLsbD_shiftLeft]
    by_cases hlt : bit < 8 * k
    · have hlt' : bit < 8 * (k + 1) := by omega
      simp [hlt, hlt']
    · by_cases hcur : bit < 8 * (k + 1)
      · have hdiv : bit / 8 = k := by omega
        have hmod : bit % 8 = bit - 8 * k := by omega
        simp [hlt, hcur, hbit, show bit - 8 * k < 256 by omega, hdiv, hmod]
      · have hzero : (f k).getLsbD (bit - 8 * k) = false :=
          BitVec.getLsbD_of_ge (f k) (bit - 8 * k) (by omega)
        simp [hlt, hcur, hbit, show bit - 8 * k < 256 by omega, hzero]

theorem getByte_ofBytes (f : Nat → BitVec 8) (j : Nat) (hj : j < 32) :
    getByte (ofBytes f) j = f j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getByte, BitVec.getLsbD_extractLsb', ofBytes]
  rw [getLsbD_ofBytesAux f 32 (8 * j + i) (by omega) (by omega)]
  simp [hi, show 8 * j + i < 8 * 32 by omega,
        show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

private theorem getLsbD_ofDwordsAux (f : Nat → BitVec 32) (n bit : Nat) (hn : n ≤ 8) (hbit : bit < 256) :
    (ofDwordsAux f n).getLsbD bit =
      if bit < 32 * n then (f (bit / 32)).getLsbD (bit % 32) else false := by
  induction n with
  | zero => simp [ofDwordsAux]
  | succ k ih =>
    unfold ofDwordsAux
    rw [BitVec.getLsbD_or, ih (by omega), BitVec.getLsbD_shiftLeft]
    by_cases hlt : bit < 32 * k
    · have hlt' : bit < 32 * (k + 1) := by omega
      simp [hlt, hlt']
    · by_cases hcur : bit < 32 * (k + 1)
      · have hdiv : bit / 32 = k := by omega
        have hmod : bit % 32 = bit - 32 * k := by omega
        simp [hlt, hcur, hbit, show bit - 32 * k < 256 by omega, hdiv, hmod]
      · have hzero : (f k).getLsbD (bit - 32 * k) = false :=
          BitVec.getLsbD_of_ge (f k) (bit - 32 * k) (by omega)
        simp [hlt, hcur, hbit, show bit - 32 * k < 256 by omega, hzero]

theorem getDword_ofDwords (f : Nat → BitVec 32) (i : Nat) (hi : i < 8) :
    getDword (ofDwords f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [getDword, BitVec.getLsbD_extractLsb', ofDwords]
  rw [getLsbD_ofDwordsAux f 8 (32 * i + b) (by omega) (by omega)]
  simp [hb, show 32 * i + b < 32 * 8 by omega,
        show (32 * i + b) / 32 = i by omega, show (32 * i + b) % 32 = b by omega]

/-- Read 32 little-endian bytes from memory `m` starting at `addr` into a 256-bit `Ymm`. -/
def readYmm256 (m : Mem) (addr : BitVec 64) : Ymm :=
  ofBytes fun j => readU8Bv m (addr + BitVec.ofNat 64 j)

/-- Write the first `n` little-endian bytes of `v : Ymm` to memory `m` starting at `addr`. -/
def writeYmm256Aux (m : Mem) (addr : BitVec 64) (v : Ymm) : Nat → Mem
  | 0 => m
  | k + 1 => writeU8Bv (writeYmm256Aux m addr v k) (addr + BitVec.ofNat 64 k) (getByte v k)

/-- Write 32 little-endian bytes of `v : Ymm` to memory `m` starting at `addr`. -/
def writeYmm256 (m : Mem) (addr : BitVec 64) (v : Ymm) : Mem :=
  writeYmm256Aux m addr v 32

/-- 256-bit `vpxor`: bitwise XOR across all 256 bits (equivalently all 32 byte lanes). -/
@[simp] def vpxorVal (a b : Ymm) : Ymm := a ^^^ b

/-- 256-bit `vpaddd`: lane-wise 32-bit wrapping addition across 8 dword lanes. -/
def vpadddVal (a b : Ymm) : Ymm :=
  ofDwords fun i => getDword a i + getDword b i

/-- Mask retaining the low 128 bits (`xmm`) and clearing upper 128 bits (`vzeroupper`). -/
def low128Mask : Ymm := BitVec.ofNat 256 (2 ^ 128 - 1)

@[simp] def clearUpper128 (v : Ymm) : Ymm := v &&& low128Mask

/-- Architectural effect of `vzeroupper` (`C5 F8 77`): zeroes bits `[128..255]` of all 16 YMM regs. -/
def vzeroupperFile (ymms : YmmFile) : YmmFile :=
  fun r => clearUpper128 (ymms r)

theorem getByte_vpxor (a b : Ymm) (j : Nat) :
    getByte (vpxorVal a b) j = getByte a j ^^^ getByte b j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [getByte, vpxorVal, hi]

theorem getDword_vpaddd (a b : Ymm) (i : Nat) (hi : i < 8) :
    getDword (vpadddVal a b) i = getDword a i + getDword b i :=
  getDword_ofDwords _ i hi

theorem getByte_readYmm256 (m : Mem) (addr : BitVec 64) (j : Nat) (hj : j < 32) :
    getByte (readYmm256 m addr) j = readU8Bv m (addr + BitVec.ofNat 64 j) :=
  getByte_ofBytes _ j hj

private theorem getLsbD_zeroExtend_shl_byte32 (b : BitVec 8) (k bit : Nat)
    (hk : k < 32) (hbit : bit < 32) :
    (BitVec.zeroExtend 32 b <<< BitVec.ofNat 32 k).getLsbD bit =
      if k ≤ bit ∧ bit < k + 8 then b.getLsbD (bit - k) else false := by
  simp only [HShiftLeft.hShiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)]
  by_cases h : k ≤ bit ∧ bit < k + 8
  · have h1 : decide (bit < k) = false := decide_eq_false (by omega)
    simp [h, hbit, h1]
  · simp only [h, ↓reduceIte]
    by_cases hlt : bit < k
    · simp [decide_eq_true hlt]
    · have hge : 8 ≤ bit - k := by omega
      simp [hbit, show ¬(bit < k) by omega, BitVec.getLsbD_of_ge b (bit - k) hge]

/-- Pure-kernel bridge: dword lane `i < 8` of `readYmm256 m addr` equals `readU32 m (addr + 4*i)`! -/
theorem getDword_readYmm256 (m : Mem) (addr : BitVec 64) (i : Nat) (hi : i < 8) :
    getDword (readYmm256 m addr) i = readU32 m (addr + BitVec.ofNat 64 (4 * i)) := by
  have hadd : ∀ c : Nat, c < 4 →
      addr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 c =
      addr + BitVec.ofNat 64 (4 * i + c) := by
    intro c hc
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * i < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 4 * i + c < 2 ^ 64 by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [getDword, readYmm256, BitVec.getLsbD_extractLsb', ofBytes, readU32, BitVec.getLsbD_or]
  rw [getLsbD_ofBytesAux _ 32 (32 * i + b) (by omega) (by omega)]
  rw [getLsbD_zeroExtend_shl_byte32 _ 8 b (by omega) hb,
      getLsbD_zeroExtend_shl_byte32 _ 16 b (by omega) hb,
      getLsbD_zeroExtend_shl_byte32 _ 24 b (by omega) hb]
  have hlt256 : 32 * i + b < 8 * 32 := by omega
  simp only [hb, hlt256, ↓reduceIte, readU8Bv, BitVec.getLsbD_setWidth]
  have hsplit : b < 8 ∨ (8 ≤ b ∧ b < 16) ∨ (16 ≤ b ∧ b < 24) ∨ (24 ≤ b ∧ b < 32) := by omega
  rcases hsplit with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hdiv : (32 * i + b) / 8 = 4 * i := by omega
    have hmod : (32 * i + b) % 8 = b := by omega
    simp [hdiv, hmod, h0, show ¬(8 ≤ b ∧ b < 16) by omega,
          show ¬(16 ≤ b ∧ b < 24) by omega, show ¬(24 ≤ b) by omega]
  · have hdiv : (32 * i + b) / 8 = 4 * i + 1 := by omega
    have hmod : (32 * i + b) % 8 = b - 8 := by omega
    have ha1 := hadd 1 (by omega)
    simp [hdiv, hmod, h1, h2, ha1, show ¬(16 ≤ b ∧ b < 24) by omega,
          show ¬(24 ≤ b) by omega, show ¬(b < 8) by omega]
  · have hdiv : (32 * i + b) / 8 = 4 * i + 2 := by omega
    have hmod : (32 * i + b) % 8 = b - 16 := by omega
    have hge := BitVec.getLsbD_of_ge (m (addr + BitVec.ofNat 64 (4 * i))).toBitVec b (by omega)
    have ha2 := hadd 2 (by omega)
    simp [hdiv, hmod, h1, h2, hge, ha2, show ¬(8 ≤ b ∧ b < 16) by omega,
          show ¬(24 ≤ b) by omega]
  · have hdiv : (32 * i + b) / 8 = 4 * i + 3 := by omega
    have hmod : (32 * i + b) % 8 = b - 24 := by omega
    have hge := BitVec.getLsbD_of_ge (m (addr + BitVec.ofNat 64 (4 * i))).toBitVec b (by omega)
    have ha3 := hadd 3 (by omega)
    simp [hdiv, hmod, h1, hge, ha3, show ¬(8 ≤ b ∧ b < 16) by omega,
          show ¬(16 ≤ b ∧ b < 24) by omega]

theorem writeYmm256Aux_outside (m : Mem) (addr : BitVec 64) (v : Ymm) (n : Nat) (a : BitVec 64)
    (hout : ∀ k : Nat, k < n → a ≠ addr + BitVec.ofNat 64 k) :
    writeYmm256Aux m addr v n a = m a := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold writeYmm256Aux writeU8Bv NobleMemSem.writeU8
    have hne : (a == addr + BitVec.ofNat 64 k) = false := beq_false_of_ne (hout k (by omega))
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun j hj => hout j (by omega))

theorem writeYmm256_outside (m : Mem) (addr : BitVec 64) (v : Ymm) (a : BitVec 64)
    (hout : ∀ k : Nat, k < 32 → a ≠ addr + BitVec.ofNat 64 k) :
    writeYmm256 m addr v a = m a :=
  writeYmm256Aux_outside m addr v 32 a hout

private theorem addr_add_ne_of_lt {addr : BitVec 64} {j k : Nat}
    (hj : j < 32) (hk : k < 32) (hne : j ≠ k) :
    addr + BitVec.ofNat 64 j ≠ addr + BitVec.ofNat 64 k := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)] at hnat
  have := addr.isLt
  omega

theorem writeYmm256Aux_readByte (m : Mem) (addr : BitVec 64) (v : Ymm) (n j : Nat)
    (hn : n ≤ 32) (hj : j < n) :
    writeYmm256Aux m addr v n (addr + BitVec.ofNat 64 j) = UInt8.ofBitVec (getByte v j) := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold writeYmm256Aux writeU8Bv NobleMemSem.writeU8
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (addr + BitVec.ofNat 64 j == addr + BitVec.ofNat 64 k) = false :=
        beq_false_of_ne (addr_add_ne_of_lt (by omega) (by omega) hjk)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) (by omega)

theorem writeYmm256_readByte (m : Mem) (addr : BitVec 64) (v : Ymm) (j : Nat) (hj : j < 32) :
    writeYmm256 m addr v (addr + BitVec.ofNat 64 j) = UInt8.ofBitVec (getByte v j) :=
  writeYmm256Aux_readByte m addr v 32 j (by omega) hj

theorem writeYmm256_preserves_frame (m : Mem) (addr : BitVec 64) (v : Ymm)
    (writable : List MemRange)
    (hauth : inAnyRangeSpanB addr 32 writable = true) :
    memFramePreserved m (writeYmm256 m addr v) writable := by
  intro a hnotW
  apply writeYmm256_outside
  intro k hk heq
  subst heq
  rcases NobleMemSem.inAnyRangeSpanB_exists hauth with ⟨r, hrmem, hspan⟩
  exact hnotW r hrmem (NobleMemSem.span_byte_inRange_offset addr 32 k r (by decide) hk hspan)

theorem vzeroupper_clears_upper128 (ymms : YmmFile) (r : YmmReg) (bit : Nat) (hbit : bit < 256) :
    (vzeroupperFile ymms r).getLsbD bit =
      if bit < 128 then (ymms r).getLsbD bit else false := by
  unfold vzeroupperFile clearUpper128 low128Mask
  rw [BitVec.getLsbD_and]
  have hmask : (BitVec.ofNat 256 (2 ^ 128 - 1)).getLsbD bit = decide (bit < 128) := by
    rw [BitVec.getLsbD_ofNat]
    have hlt : 2 ^ 128 - 1 < 2 ^ 256 := by decide
    have htest : (2 ^ 128 - 1).testBit bit = decide (bit < 128) := by
      rw [Nat.testBit_two_pow_sub_one]
    simp [hbit, htest]
  rw [hmask]
  by_cases h : bit < 128 <;> simp [h]

/-! ============================================================================
    SECTION 2: Extended Superopt x86-64 + AVX2 Instruction Set,
               Exact Byte Encoder & Independent Prefix Decoder
    ============================================================================ -/

/-- Memory access width selector (`u8 | u16 | u32 | u64`). -/
inductive MemWidth where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

def MemWidth.toLoadWidth : MemWidth → LoadWidth
  | .u8  => .u8
  | .u16 => .u16
  | .u32 => .u32
  | .u64 => .u64

def MemWidth.toStoreWidth : MemWidth → StoreWidth
  | .u8  => .u8
  | .u16 => .u16
  | .u32 => .u32
  | .u64 => .u64

def MemWidth.byteWidth : MemWidth → Nat
  | .u8  => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

/-- Signed base+displacement addressing mode (`[base]`, `[base + disp8]`, `[base + disp32]`). -/
inductive DispKind where
  | zero
  | disp8  (d : BitVec 8)
  | disp32 (d : BitVec 32)
  deriving DecidableEq, Repr

@[simp] def DispKind.toBV64 : DispKind → BitVec 64
  | .zero     => 0#64
  | .disp8 d  => BitVec.signExtend 64 d
  | .disp32 d => BitVec.signExtend 64 d

/-- Superoptimized x86-64 + AVX2 instruction set strictly extending `LinkedX86Inst`:
- `.linked inst`: every base `X86Inst` (including `aluRI8/32`, `cmpRI8/32`, `movImm32Z/S`,
  `xorSelf32`, `shiftImm8`) and `LinkedX86Inst` extension.
- Family A (compact scalar / immediate / `[base + disp]`):
  - `loadMemDisp` / `storeMemDisp`: direct `[base + 0/disp8/disp32]` for `u8/u16/u32/u64`
  - `leaDisp`: 3-operand `lea dst, [base + disp]`
  - `imulRRI8` / `imulRRI32`: 3-operand `imul dst, src, imm8/imm32`
  - `mov32ZextRR`: 2–3 byte `mov dst32, src32` (exact `src &&& 0xFFFFFFFF`)
  - `shiftOne`: 3-byte `shl/shr dst, 1` (`REX.W D1 /4|/5`)
- Family B (AVX2 256-bit SIMD VEX `0xC5`/`0xC4`):
  - `vmovdquLoad` / `vmovdquLoadIdx` / `vmovdquStore` / `vmovdquStoreIdx`
  - `vpaddd` / `vpxor` / `vzeroupper`. -/
inductive SuperoptInst where
  | linked          (inst : LinkedX86Inst)
  | loadMemDisp     (w : MemWidth) (dst base : Gpr) (disp : DispKind)
  | storeMemDisp    (w : MemWidth) (base : Gpr) (disp : DispKind) (src : Gpr)
  | leaDisp         (dst base : Gpr) (disp : DispKind)
  | imulRRI8        (dst src : Gpr) (imm8 : BitVec 8)
  | imulRRI32       (dst src : Gpr) (imm32 : BitVec 32)
  | mov32ZextRR     (dst src : Gpr)
  | shiftOne        (op : ShiftOp) (dst : Gpr)
  | vmovdquLoad     (dst : YmmReg) (base : Gpr) (disp : DispKind)
  | vmovdquLoadIdx  (dst : YmmReg) (base idx : Gpr)
  | vmovdquStore    (base : Gpr) (disp : DispKind) (src : YmmReg)
  | vmovdquStoreIdx (base idx : Gpr) (src : YmmReg)
  | vpaddd          (dst src1 src2 : YmmReg)
  | vpxor           (dst src1 src2 : YmmReg)
  | vzeroupper
  deriving DecidableEq, Repr

/-- Well-formedness predicate ensuring unambiguous canonical encoding/decoding:
- `base ≠ .rbp` on direct `[base + disp]` memory ops (disjoint from `[rbp - off]` spills)
- `disp = .zero` is forbidden for `r13` (`low3 == 5` requires `disp8=0` in x86-64 ModRM!)
- `idx ≠ .rsp` on SIB indexed `vmovdqu`
- `wfLinkedInst` on `.linked`. -/
def wfDispBase (base : Gpr) (disp : DispKind) : Prop :=
  base ≠ .rbp ∧ (disp = .zero → base.low3 ≠ 5)

def wfSuperoptInst : SuperoptInst → Prop
  | .linked inst                 => wfLinkedInst inst
  | .loadMemDisp _ _ base disp   => wfDispBase base disp
  | .storeMemDisp _ base disp _  => wfDispBase base disp
  | .leaDisp _ base disp         => wfDispBase base disp
  | .vmovdquLoad _ base disp     => wfDispBase base disp
  | .vmovdquLoadIdx _ _ idx      => idx ≠ .rsp
  | .vmovdquStore base disp _    => wfDispBase base disp
  | .vmovdquStoreIdx _ idx _     => idx ≠ .rsp
  | _                            => True

/-- Encode ModRM (+ SIB `0x24` when `base.low3 == 4`) + displacement bytes for `[base + disp]`. -/
def encodeDispTail (regLow3 : UInt8) (base : Gpr) (disp : DispKind) : List UInt8 :=
  let sib : List UInt8 := if base.low3 == 4 then [0x24] else []
  match disp with
  | .zero =>
    [((regLow3 &&& 7) <<< 3) ||| base.low3] ++ sib
  | .disp8 d =>
    [(0x40 : UInt8) ||| ((regLow3 &&& 7) <<< 3) ||| base.low3] ++ sib ++ [UInt8.ofBitVec d]
  | .disp32 d =>
    [(0x80 : UInt8) ||| ((regLow3 &&& 7) <<< 3) ||| base.low3] ++ sib ++ u32ToLeBytes d

/-- Encode VEX ModRM + SIB (+ `disp8=0` if `base.low3 == 5`) for `[base + idx]` with YMM reg. -/
def encodeYmmSibTail (ymm : YmmReg) (base idx : Gpr) : List UInt8 :=
  let sib : UInt8 := (idx.low3 <<< 3) ||| base.low3
  if base.low3 == 5 then
    [(0x44 : UInt8) ||| (ymm.low3 <<< 3), sib, 0x00]
  else
    [(0x04 : UInt8) ||| (ymm.low3 <<< 3), sib]

/-- Encode 2-byte (`0xC5`) or 3-byte (`0xC4`) VEX prefix for `map=0F`, `W=0`, `L=1` (256-bit).
`pp = 0x01` for `66` (`vpaddd`/`vpxor`), `pp = 0x02` for `F3` (`vmovdqu`). -/
def encodeVex256 (rExt xExt bExt : Bool) (vvvv : UInt8) (pp : UInt8) : List UInt8 :=
  let vvvvInv : UInt8 := (0x0f : UInt8) - (vvvv &&& 0x0f)
  let b2 : UInt8 := (vvvvInv <<< 3) ||| 0x04 ||| (pp &&& 0x03)
  if !xExt && !bExt then
    [0xc5, (if rExt then 0x00 else 0x80) ||| b2]
  else
    let b1 : UInt8 :=
      (if rExt then 0x00 else 0x80) |||
      (if xExt then 0x00 else 0x40) |||
      (if bExt then 0x00 else 0x20) ||| 0x01
    [0xc4, b1, b2]

/-- Optional REX prefix for non-64-bit ops (`u8`/`u16`/`u32`): omitted when `r=false ∧ b=false`
(unless `forceRex = true`, required for `u8` byte stores from `spl/bpl/sil/dil`). -/
def optRexLow (rExt bExt forceRex : Bool) : List UInt8 :=
  if rExt || bExt || forceRex then [rexByte false rExt false bExt] else []

/-- Exact Intel SDM / AMD64 APM machine-code encoder for `SuperoptInst`. -/
def encodeSuperoptInst : SuperoptInst → List UInt8
  | .linked inst => encodeLinkedInst inst
  | .loadMemDisp .u8 dst base disp =>
    optRexLow dst.isExt base.isExt false ++ [0x0f, 0xb6] ++ encodeDispTail dst.low3 base disp
  | .loadMemDisp .u16 dst base disp =>
    optRexLow dst.isExt base.isExt false ++ [0x0f, 0xb7] ++ encodeDispTail dst.low3 base disp
  | .loadMemDisp .u32 dst base disp =>
    optRexLow dst.isExt base.isExt false ++ [0x8b] ++ encodeDispTail dst.low3 base disp
  | .loadMemDisp .u64 dst base disp =>
    [rexByte true dst.isExt false base.isExt, 0x8b] ++ encodeDispTail dst.low3 base disp
  | .storeMemDisp .u8 base disp src =>
    optRexLow src.isExt base.isExt (decide (src.enc.toNat ≥ 4)) ++ [0x88] ++ encodeDispTail src.low3 base disp
  | .storeMemDisp .u16 base disp src =>
    [0x66] ++ optRexLow src.isExt base.isExt false ++ [0x89] ++ encodeDispTail src.low3 base disp
  | .storeMemDisp .u32 base disp src =>
    optRexLow src.isExt base.isExt false ++ [0x89] ++ encodeDispTail src.low3 base disp
  | .storeMemDisp .u64 base disp src =>
    [rexByte true src.isExt false base.isExt, 0x89] ++ encodeDispTail src.low3 base disp
  | .leaDisp dst base disp =>
    [rexByte true dst.isExt false base.isExt, 0x8d] ++ encodeDispTail dst.low3 base disp
  | .imulRRI8 dst src imm8 =>
    [rexByte true dst.isExt false src.isExt, 0x6b,
     (0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3, UInt8.ofBitVec imm8]
  | .imulRRI32 dst src imm32 =>
    [rexByte true dst.isExt false src.isExt, 0x69,
     (0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3] ++ u32ToLeBytes imm32
  | .mov32ZextRR dst src =>
    optRexLow src.isExt dst.isExt false ++
      [(0x89 : UInt8), (0xc0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3]
  | .shiftOne op dst =>
    let modrm : UInt8 := (match op with | .shl => (0xe0 : UInt8) | .shr => (0xe8 : UInt8)) ||| dst.low3
    [rexByte true false false dst.isExt, 0xd1, modrm]
  | .vmovdquLoad dst base disp =>
    encodeVex256 dst.isExt false base.isExt 0 0x02 ++ [0x6f] ++ encodeDispTail dst.low3 base disp
  | .vmovdquLoadIdx dst base idx =>
    encodeVex256 dst.isExt idx.isExt base.isExt 0 0x02 ++ [0x6f] ++ encodeYmmSibTail dst base idx
  | .vmovdquStore base disp src =>
    encodeVex256 src.isExt false base.isExt 0 0x02 ++ [0x7f] ++ encodeDispTail src.low3 base disp
  | .vmovdquStoreIdx base idx src =>
    encodeVex256 src.isExt idx.isExt base.isExt 0 0x02 ++ [0x7f] ++ encodeYmmSibTail src base idx
  | .vpaddd dst src1 src2 =>
    encodeVex256 dst.isExt false src2.isExt src1.enc 0x01 ++
      [(0xfe : UInt8), (0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3]
  | .vpxor dst src1 src2 =>
    encodeVex256 dst.isExt false src2.isExt src1.enc 0x01 ++
      [(0xef : UInt8), (0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3]
  | .vzeroupper =>
    [0xc5, 0xf8, 0x77]

/-! ### Independent Raw-Byte Prefix Decoder for `SuperoptInst` -/

/-- Decode ModRM (+ optional SIB `0x24`) + displacement for `[base + disp]` (`base ≠ .rbp`).
Returns `(regLow3, base, disp, tailLen)`. -/
def decodeDispTail (bBit : Bool) (bs : List UInt8) : Option (UInt8 × Gpr × DispKind × Nat) :=
  match bs with
  | [] => none
  | modrm :: rest =>
    let mod_ := modrm >>> 6
    let regF := (modrm >>> 3) &&& 7
    let rmF  := modrm &&& 7
    if mod_ == 3 then none
    else
      match Gpr.ofExtLow3 bBit rmF with
      | none => none
      | some base =>
        if base == .rbp then none
        else
          let afterSib : Option (List UInt8 × Nat) :=
            if rmF == 4 then
              match rest with
              | 0x24 :: t => some (t, 1)
              | _ => none
            else some (rest, 0)
          match afterSib with
          | none => none
          | some (dBytes, sLen) =>
            if mod_ == 0 then
              if rmF == 5 then none
              else some (regF, base, .zero, 1 + sLen)
            else if mod_ == 1 then
              match dBytes with
              | d0 :: _ => some (regF, base, .disp8 d0.toBitVec, 2 + sLen)
              | [] => none
            else if mod_ == 2 then
              match dBytes with
              | d0 :: d1 :: d2 :: d3 :: _ =>
                some (regF, base, .disp32 (leBytesToU32 d0 d1 d2 d3), 5 + sLen)
              | _ => none
            else none

/-- Decode ModRM + SIB (+ `disp8=0` when `base.low3 == 5`) for YMM `[base + idx]`. -/
def decodeYmmSib (rExt xExt bExt : Bool) (bs : List UInt8) : Option (YmmReg × Gpr × Gpr × Nat) :=
  match bs with
  | modrm :: sib :: tail =>
    let mod_  := modrm >>> 6
    let regF  := (modrm >>> 3) &&& 7
    let rmF   := modrm &&& 7
    let idxF  := (sib >>> 3) &&& 7
    let baseF := sib &&& 7
    if rmF == 4 && mod_ == 0 && baseF != 5 then
      match YmmReg.ofExtLow3 rExt regF, Gpr.ofExtLow3 bExt baseF, Gpr.ofExtLow3 xExt idxF with
      | some y, some b, some i => if i != .rsp then some (y, b, i, 2) else none
      | _, _, _ => none
    else if rmF == 4 && mod_ == 1 && baseF == 5 then
      match tail with
      | 0x00 :: _ =>
        match YmmReg.ofExtLow3 rExt regF, Gpr.ofExtLow3 bExt baseF, Gpr.ofExtLow3 xExt idxF with
        | some y, some b, some i => if i != .rsp then some (y, b, i, 3) else none
        | _, _, _ => none
      | _ => none
    else none
  | _ => none

/-- Decode VEX 256-bit body given `(rExt, xExt, bExt, vvvv, pp, vexLen, tail)`. -/
def decodeVexBody (rExt xExt bExt : Bool) (vvvv pp : UInt8) (vexLen : Nat) (tail : List UInt8) :
    Option (SuperoptInst × Nat) :=
  match tail with
  | 0x6f :: rest =>
    if pp == 0x02 && vvvv == 0 then
      match decodeYmmSib rExt xExt bExt rest with
      | some (dst, base, idx, n) => some (.vmovdquLoadIdx dst base idx, vexLen + 1 + n)
      | none =>
        if !xExt then
          match decodeDispTail bExt rest with
          | some (regF, base, disp, n) =>
            match YmmReg.ofExtLow3 rExt regF with
            | some dst => some (.vmovdquLoad dst base disp, vexLen + 1 + n)
            | none => none
          | none => none
        else none
    else none
  | 0x7f :: rest =>
    if pp == 0x02 && vvvv == 0 then
      match decodeYmmSib rExt xExt bExt rest with
      | some (src, base, idx, n) => some (.vmovdquStoreIdx base idx src, vexLen + 1 + n)
      | none =>
        if !xExt then
          match decodeDispTail bExt rest with
          | some (regF, base, disp, n) =>
            match YmmReg.ofExtLow3 rExt regF with
            | some src => some (.vmovdquStore base disp src, vexLen + 1 + n)
            | none => none
          | none => none
        else none
    else none
  | 0xfe :: modrm :: _ =>
    if pp == 0x01 && !xExt && (modrm >>> 6) == 3 then
      match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7),
            YmmReg.ofEnc? vvvv,
            YmmReg.ofExtLow3 bExt (modrm &&& 7) with
      | some dst, some src1, some src2 => some (.vpaddd dst src1 src2, vexLen + 2)
      | _, _, _ => none
    else none
  | 0xef :: modrm :: _ =>
    if pp == 0x01 && !xExt && (modrm >>> 6) == 3 then
      match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7),
            YmmReg.ofEnc? vvvv,
            YmmReg.ofExtLow3 bExt (modrm &&& 7) with
      | some dst, some src1, some src2 => some (.vpxor dst src1 src2, vexLen + 2)
      | _, _, _ => none
    else none
  | _ => none

/-- Decode 2-byte (`0xC5`) or 3-byte (`0xC4`) VEX AVX2 instruction. -/
def decodeVexPrefix (bs : List UInt8) : Option (SuperoptInst × Nat) :=
  match bs with
  | 0xc5 :: 0xf8 :: 0x77 :: _ => some (.vzeroupper, 3)
  | 0xc5 :: b1 :: tail =>
    let rExt := (b1 &&& 0x80) == 0
    let lBit := (b1 &&& 0x04) != 0
    let pp   := b1 &&& 0x03
    let vvvv := (0x0f : UInt8) - ((b1 >>> 3) &&& 0x0f)
    if lBit then decodeVexBody rExt false false vvvv pp 2 tail else none
  | 0xc4 :: b1 :: b2 :: tail =>
    let rExt := (b1 &&& 0x80) == 0
    let xExt := (b1 &&& 0x40) == 0
    let bExt := (b1 &&& 0x20) == 0
    let map  := b1 &&& 0x1f
    let wBit := (b2 &&& 0x80) != 0
    let lBit := (b2 &&& 0x04) != 0
    let pp   := b2 &&& 0x03
    let vvvv := (0x0f : UInt8) - ((b2 >>> 3) &&& 0x0f)
    if map == 0x01 && !wBit && lBit && (xExt || bExt) then
      decodeVexBody rExt xExt bExt vvvv pp 3 tail
    else none
  | _ => none

/-- Decode REX.W (`0x48..0x4f`) superopt extensions (`loadMemDisp .u64`, `storeMemDisp .u64`,
`leaDisp`, `imulRRI8`, `imulRRI32`, `shiftOne`). Strictly disjoint from `decodeLinkedPrefix`. -/
def decodeSuperoptRexW (rex : UInt8) (tail : List UInt8) : Option (SuperoptInst × Nat) :=
  let rBit := (rex &&& 4) != 0
  let xBit := (rex &&& 2) != 0
  let bBit := (rex &&& 1) != 0
  if xBit then none
  else match tail with
  | 0x8b :: rest =>
    match decodeDispTail bBit rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.loadMemDisp .u64 dst base disp, 2 + n)
      | none => none
    | none => none
  | 0x89 :: rest =>
    match decodeDispTail bBit rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some src => some (.storeMemDisp .u64 base disp src, 2 + n)
      | none => none
    | none => none
  | 0x8d :: rest =>
    match decodeDispTail bBit rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.leaDisp dst base disp, 2 + n)
      | none => none
    | none => none
  | 0x6b :: modrm :: imm8 :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst, some src => some (.imulRRI8 dst src imm8.toBitVec, 4)
      | _, _ => none
    else none
  | 0x69 :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
    if (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst, some src => some (.imulRRI32 dst src (leBytesToU32 b0 b1 b2 b3), 7)
      | _, _ => none
    else none
  | 0xd1 :: modrm :: _ =>
    if !rBit then
      let hi := modrm &&& 0xf8
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst =>
        if hi == 0xe0 then some (.shiftOne .shl dst, 3)
        else if hi == 0xe8 then some (.shiftOne .shr dst, 3)
        else none
      | none => none
    else none
  | _ => none

/-- Decode non-REX.W memory/32-bit superopt extensions given `(hasRex, rBit, bBit, prefLen, tail)`. -/
def decodeSuperoptLowOps (hasRex rBit bBit : Bool) (prefLen : Nat) (tail : List UInt8) :
    Option (SuperoptInst × Nat) :=
  match tail with
  | 0x0f :: 0xb6 :: rest =>
    if hasRex == (rBit || bBit) then
      match decodeDispTail bBit rest with
      | some (regF, base, disp, n) =>
        match Gpr.ofExtLow3 rBit regF with
        | some dst => some (.loadMemDisp .u8 dst base disp, prefLen + 2 + n)
        | none => none
      | none => none
    else none
  | 0x0f :: 0xb7 :: rest =>
    if hasRex == (rBit || bBit) then
      match decodeDispTail bBit rest with
      | some (regF, base, disp, n) =>
        match Gpr.ofExtLow3 rBit regF with
        | some dst => some (.loadMemDisp .u16 dst base disp, prefLen + 2 + n)
        | none => none
      | none => none
    else none
  | 0x8b :: rest =>
    if hasRex == (rBit || bBit) then
      match decodeDispTail bBit rest with
      | some (regF, base, disp, n) =>
        match Gpr.ofExtLow3 rBit regF with
        | some dst => some (.loadMemDisp .u32 dst base disp, prefLen + 1 + n)
        | none => none
      | none => none
    else none
  | 0x88 :: rest =>
    match decodeDispTail bBit rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some src =>
        if hasRex == (rBit || bBit || decide (src.enc.toNat ≥ 4)) then
          some (.storeMemDisp .u8 base disp src, prefLen + 1 + n)
        else none
      | none => none
    | none => none
  | 0x89 :: modrm :: rest =>
    if hasRex == (rBit || bBit) then
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some src, some dst => some (.mov32ZextRR dst src, prefLen + 2)
        | _, _ => none
      else
        match decodeDispTail bBit (modrm :: rest) with
        | some (regF, base, disp, n) =>
          match Gpr.ofExtLow3 rBit regF with
          | some src => some (.storeMemDisp .u32 base disp src, prefLen + 1 + n)
          | none => none
        | none => none
    else none
  | _ => none

/-- Decode `0x66`-prefixed `storeMemDisp .u16`. -/
def decodeSuperopt66 (tail : List UInt8) : Option (SuperoptInst × Nat) :=
  match tail with
  | 0x89 :: rest =>
    match decodeDispTail false rest with
    | some (regF, base, disp, n) =>
      match Gpr.ofExtLow3 false regF with
      | some src => some (.storeMemDisp .u16 base disp src, 2 + n)
      | none => none
    | none => none
  | rex :: 0x89 :: rest =>
    if rex == 0x41 || rex == 0x44 || rex == 0x45 then
      let rBit := (rex &&& 4) != 0
      let bBit := (rex &&& 1) != 0
      match decodeDispTail bBit rest with
      | some (regF, base, disp, n) =>
        match Gpr.ofExtLow3 rBit regF with
        | some src => some (.storeMemDisp .u16 base disp src, 3 + n)
        | none => none
      | none => none
    else none
  | _ => none

private theorem decodeSuperopt66_40 (rest : List UInt8) :
    decodeSuperopt66 (0x40 :: 0x89 :: rest) = none := rfl

private theorem decodeSuperopt66_41 (rest : List UInt8) :
    decodeSuperopt66 (0x41 :: 0x89 :: rest) =
      match decodeDispTail true rest with
      | some (regF, base, disp, n) =>
        match Gpr.ofExtLow3 false regF with
        | some src => some (.storeMemDisp .u16 base disp src, 3 + n)
        | none => none
      | none => none := rfl

private theorem decodeSuperopt66_44 (rest : List UInt8) :
    decodeSuperopt66 (0x44 :: 0x89 :: rest) =
      match decodeDispTail false rest with
      | some (regF, base, disp, n) =>
        match Gpr.ofExtLow3 true regF with
        | some src => some (.storeMemDisp .u16 base disp src, 3 + n)
        | none => none
      | none => none := rfl

private theorem decodeSuperopt66_45 (rest : List UInt8) :
    decodeSuperopt66 (0x45 :: 0x89 :: rest) =
      match decodeDispTail true rest with
      | some (regF, base, disp, n) =>
        match Gpr.ofExtLow3 true regF with
        | some src => some (.storeMemDisp .u16 base disp src, 3 + n)
        | none => none
      | none => none := rfl

/-- Independent raw-byte decoder for ALL superopt extension instructions (Family A + Family B). -/
def decodeSuperoptExtPrefix (bs : List UInt8) : Option (SuperoptInst × Nat) :=
  match bs with
  | 0xc5 :: _ => decodeVexPrefix bs
  | 0xc4 :: _ => decodeVexPrefix bs
  | 0x66 :: tail => decodeSuperopt66 tail
  | 0x48 :: tail => decodeSuperoptRexW 0x48 tail
  | 0x49 :: tail => decodeSuperoptRexW 0x49 tail
  | 0x4c :: tail => decodeSuperoptRexW 0x4c tail
  | 0x4d :: tail => decodeSuperoptRexW 0x4d tail
  | 0x40 :: tail => decodeSuperoptLowOps true false false 1 tail
  | 0x41 :: tail => decodeSuperoptLowOps true false true  1 tail
  | 0x44 :: tail => decodeSuperoptLowOps true true  false 1 tail
  | 0x45 :: tail => decodeSuperoptLowOps true true  true  1 tail
  | _ => decodeSuperoptLowOps false false false 0 bs

/-- Master independent raw-byte prefix decoder for `SuperoptInst`. -/
def decodeSuperoptPrefix (bs : List UInt8) : Option (SuperoptInst × Nat) :=
  match decodeSuperoptExtPrefix bs with
  | some res => some res
  | none =>
    match decodeLinkedPrefix bs with
    | some (inst, len) => some (.linked inst, len)
    | none => none

/-- Decode the superopt instruction at byte offset `pc` in `code`. -/
def decodeSuperoptAt (code : List UInt8) (pc : Nat) : Option (SuperoptInst × Nat) :=
  match decodeSuperoptPrefix (code.drop pc) with
  | some (inst, len) => some (inst, pc + len)
  | none => none

/-! ### Factored Per-Instruction Decode Roundtrip Lemmas (8 MiB `nanoda_bin` Safe) -/

private theorem uint8_lt8_cases (x : UInt8) (hx : x.toNat < 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  have hof : x = UInt8.ofNat x.toNat := by simp
  rw [hof]
  match h : x.toNat with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | n + 8 => omega

private theorem leBytesToU32_u32ToLeBytes (v : BitVec 32) :
    match u32ToLeBytes v with
    | [b0, b1, b2, b3] => leBytesToU32 b0 b1 b2 b3 = v
    | _ => True := by
  dsimp only [u32ToLeBytes, leBytesToU32]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hsplit with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [hi, h0, show i < 16 by omega, show i < 24 by omega]
  · simp [hi, show ¬(i < 8) by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega,
          show 8 + (i - 8) = i by omega, h2, show i < 24 by omega]
  · simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i < 16) by omega,
          show i - 16 < 8 by omega, show i - 16 < 32 by omega, show 16 + (i - 16) = i by omega, h2]
  · simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show ¬(i < 16) by omega, show ¬(i < 24) by omega,
          show i - 24 < 8 by omega, show i - 24 < 32 by omega, show 24 + (i - 24) = i by omega]

private theorem leBytesToU32_extract (v : BitVec 32) :
    leBytesToU32 (UInt8.ofBitVec (v.extractLsb' 0 8))
                 (UInt8.ofBitVec (v.extractLsb' 8 8))
                 (UInt8.ofBitVec (v.extractLsb' 16 8))
                 (UInt8.ofBitVec (v.extractLsb' 24 8)) = v :=
  leBytesToU32_u32ToLeBytes v

private theorem decodeDispTail_encodeDispTail (reg : UInt8) (hreg : reg.toNat < 8)
    (base : Gpr) (disp : DispKind) (hwf : wfDispBase base disp) (rest : List UInt8) :
    decodeDispTail base.isExt (encodeDispTail reg base disp ++ rest) =
      some (reg, base, disp, (encodeDispTail reg base disp).length) := by
  rcases hwf with ⟨hneRbp, hne5⟩
  have hregMask : reg &&& 7 = reg := by
    rcases uint8_lt8_cases reg hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmodBits : ∀ (m : UInt8), (m = 0 ∨ m = 0x40 ∨ m = 0x80) →
      ∀ (r3 b3 : UInt8), r3.toNat < 8 → b3.toNat < 8 →
      (((m ||| (r3 <<< 3) ||| b3) >>> 6) = m >>> 6) ∧
      ((((m ||| (r3 <<< 3) ||| b3) >>> 3) &&& 7) = r3) ∧
      (((m ||| (r3 <<< 3) ||| b3) &&& 7) = b3) := by
    intro m hm r3 b3 hr3 hb3
    rcases hm with rfl | rfl | rfl <;>
      rcases uint8_lt8_cases r3 hr3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases uint8_lt8_cases b3 hb3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hb3lt : base.low3.toNat < 8 := by cases base <;> decide
  have hbaseNe : (base == .rbp) = false := beq_false_of_ne hneRbp
  cases disp with
  | zero =>
    have hlowNe5 : (base.low3 == 5) = false := beq_false_of_ne (hne5 rfl)
    have hmb := hmodBits 0 (Or.inl rfl) reg base.low3 hreg hb3lt
    simp only [show (0 : UInt8) ||| (reg <<< 3) = reg <<< 3 by
      apply UInt8.eq_of_toBitVec_eq; simp] at hmb
    unfold encodeDispTail
    rw [hregMask]
    cases h4 : (base.low3 == 4)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq,
        hbaseNe, h4, hlowNe5]
      rfl
    · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
        decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4, hlowNe5]
      rfl
  | disp8 d =>
    have hmb := hmodBits 0x40 (Or.inr (Or.inl rfl)) reg base.low3 hreg hb3lt
    unfold encodeDispTail
    rw [hregMask]
    cases h4 : (base.low3 == 4)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4,
        UInt8.toBitVec_ofBitVec]
      rfl
    · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
        decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4,
        UInt8.toBitVec_ofBitVec]
      rfl
  | disp32 d =>
    have hmb := hmodBits 0x80 (Or.inr (Or.inr rfl)) reg base.low3 hreg hb3lt
    unfold encodeDispTail u32ToLeBytes
    rw [hregMask]
    cases h4 : (base.low3 == 4)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4,
        leBytesToU32_extract]
      rfl
    · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
        decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4,
        leBytesToU32_extract]
      rfl

private theorem decodeYmmSib_encodeYmmSibTail (y : YmmReg) (b i : Gpr) (hi : i ≠ .rsp) (rest : List UInt8) :
    decodeYmmSib y.isExt i.isExt b.isExt (encodeYmmSibTail y b i ++ rest) =
      some (y, b, i, (encodeYmmSibTail y b i).length) := by
  unfold encodeYmmSibTail
  by_cases h5 : b.low3 == 5
  · simp only [h5, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    unfold decodeYmmSib
    have hrm : ((((0x44 : UInt8) ||| (y.low3 <<< 3)) &&& 7) == 4) = true := by cases y <;> decide
    have hmod1 : ((((0x44 : UInt8) ||| (y.low3 <<< 3)) >>> 6) == 1) = true := by cases y <;> decide
    have hmod0 : ((((0x44 : UInt8) ||| (y.low3 <<< 3)) >>> 6) == 0) = false := by cases y <;> decide
    have hreg : ((((0x44 : UInt8) ||| (y.low3 <<< 3)) >>> 3) &&& 7) = y.low3 := by cases y <;> decide
    have hsib : ((((i.low3 <<< 3) ||| b.low3) >>> 3) &&& 7) = i.low3 ∧
        (((i.low3 <<< 3) ||| b.low3) &&& 7) = b.low3 := by cases i <;> cases b <;> decide
    simp only [hrm, hmod0, hmod1, hreg, hsib.1, hsib.2, h5, Bool.and_false, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, YmmReg.ofExtLow3_eq, Gpr.ofExtLow3_eq,
      bne_iff_ne, ne_eq, hi, not_false_eq_true]
  · simp only [h5, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil]
    unfold decodeYmmSib
    have hrm : ((((0x04 : UInt8) ||| (y.low3 <<< 3)) &&& 7) == 4) = true := by cases y <;> decide
    have hmod0 : ((((0x04 : UInt8) ||| (y.low3 <<< 3)) >>> 6) == 0) = true := by cases y <;> decide
    have hreg : ((((0x04 : UInt8) ||| (y.low3 <<< 3)) >>> 3) &&& 7) = y.low3 := by cases y <;> decide
    have hsib : ((((i.low3 <<< 3) ||| b.low3) >>> 3) &&& 7) = i.low3 ∧
        (((i.low3 <<< 3) ||| b.low3) &&& 7) = b.low3 := by cases i <;> cases b <;> decide
    have hb5 : (b.low3 != 5) = true := by cases b <;> simp_all [Gpr.low3, Gpr.enc]
    simp only [hrm, hmod0, hreg, hsib.1, hsib.2, hb5, Bool.true_and, ↓reduceIte,
      YmmReg.ofExtLow3_eq, Gpr.ofExtLow3_eq, bne_iff_ne, ne_eq, hi, not_false_eq_true]

private theorem decodeYmmSib_encodeDispTail_none (rExt bExt : Bool) (reg : UInt8)
    (hreg : reg.toNat < 8) (base : Gpr) (disp : DispKind) (rest : List UInt8) :
    decodeYmmSib rExt false bExt (encodeDispTail reg base disp ++ rest) = none := by
  have hregMask : reg &&& 7 = reg := by
    rcases uint8_lt8_cases reg hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrm : ∀ (m : UInt8), (m = 0 ∨ m = 0x40 ∨ m = 0x80) →
      ∀ (r3 : UInt8), r3.toNat < 8 → ∀ (b : Gpr),
      ((m ||| (r3 <<< 3) ||| b.low3) &&& 7) = b.low3 ∧
      ((m ||| (r3 <<< 3) ||| b.low3) >>> 6) = m >>> 6 := by
    intro m hm r3 hr3 b
    rcases hm with rfl | rfl | rfl <;>
      rcases uint8_lt8_cases r3 hr3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> decide
  unfold encodeDispTail; rw [hregMask]
  cases disp with
  | zero =>
    have hm := hrm 0 (Or.inl rfl) reg hreg base
    simp only [show (0 : UInt8) ||| (reg <<< 3) = reg <<< 3 by
      apply UInt8.eq_of_toBitVec_eq; simp] at hm
    cases h4 : (base.low3 == 4)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      cases rest with
      | nil => rfl
      | cons s t =>
        simp [decodeYmmSib, hm.1, h4]
    · simp only [↓reduceIte, List.cons_append, List.nil_append, decodeYmmSib, hm.1, hm.2, h4]
      cases YmmReg.ofExtLow3 rExt (((reg <<< 3) ||| base.low3) >>> 3 &&& 7) <;> cases bExt <;> rfl
  | disp8 d =>
    have hm := hrm 0x40 (Or.inr (Or.inl rfl)) reg hreg base
    cases h4 : (base.low3 == 4)
    · simp [decodeYmmSib, hm.1, h4]
    · simp only [↓reduceIte, List.cons_append, List.nil_append, decodeYmmSib, hm.1, hm.2, h4]
      rfl
  | disp32 d =>
    have hm := hrm 0x80 (Or.inr (Or.inr rfl)) reg hreg base
    cases h4 : (base.low3 == 4)
    · simp [u32ToLeBytes, decodeYmmSib, hm.1, h4]
    · simp only [↓reduceIte, List.cons_append, List.nil_append, u32ToLeBytes, decodeYmmSib,
        hm.1, hm.2, h4]
      rfl

private theorem decodeSuperoptExtPrefix_vex (r x b : Bool) (v p : UInt8) (tail : List UInt8) :
    decodeSuperoptExtPrefix (encodeVex256 r x b v p ++ tail) =
      decodeVexPrefix (encodeVex256 r x b v p ++ tail) := by
  cases x <;> cases b <;> rfl

private theorem decodeVexPrefix_encodeVex256 (rExt xExt bExt : Bool) (src1 : YmmReg) (pp : UInt8)
    (hpp : pp = 0x01 ∨ pp = 0x02) (tail : List UInt8) :
    decodeVexPrefix (encodeVex256 rExt xExt bExt src1.enc pp ++ tail) =
      decodeVexBody rExt xExt bExt src1.enc pp (encodeVex256 rExt xExt bExt src1.enc pp).length tail := by
  rcases hpp with rfl | rfl <;> cases rExt <;> cases xExt <;> cases bExt <;> cases src1 <;> rfl

private theorem decodeSuperoptExtPrefix_vmovdquLoad (dst : YmmReg) (base : Gpr) (disp : DispKind)
    (hwf : wfDispBase base disp) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.vmovdquLoad dst base disp) ++ rest) =
      some (.vmovdquLoad dst base disp, (encodeSuperoptInst (.vmovdquLoad dst base disp)).length) := by
  unfold encodeSuperoptInst
  rw [List.append_assoc, List.append_assoc, decodeSuperoptExtPrefix_vex]
  have hv := decodeVexPrefix_encodeVex256 dst.isExt false base.isExt .ymm0 0x02 (Or.inr rfl)
    ([0x6f] ++ (encodeDispTail dst.low3 base disp ++ rest))
  change decodeVexPrefix (encodeVex256 dst.isExt false base.isExt YmmReg.ymm0.enc 0x02 ++
    ([0x6f] ++ (encodeDispTail dst.low3 base disp ++ rest))) = _
  rw [hv]
  have hdl : dst.low3.toNat < 8 := by cases dst <;> decide
  simp only [List.cons_append, List.nil_append, decodeVexBody, YmmReg.enc,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.not_false,
    decodeYmmSib_encodeDispTail_none dst.isExt base.isExt dst.low3 hdl base disp rest,
    decodeDispTail_encodeDispTail dst.low3 hdl base disp hwf rest,
    YmmReg.ofExtLow3_eq, List.length_append, List.length_cons, List.length_nil]

private theorem decodeSuperoptExtPrefix_vmovdquStore (base : Gpr) (disp : DispKind) (src : YmmReg)
    (hwf : wfDispBase base disp) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.vmovdquStore base disp src) ++ rest) =
      some (.vmovdquStore base disp src, (encodeSuperoptInst (.vmovdquStore base disp src)).length) := by
  unfold encodeSuperoptInst
  rw [List.append_assoc, List.append_assoc, decodeSuperoptExtPrefix_vex]
  have hv := decodeVexPrefix_encodeVex256 src.isExt false base.isExt .ymm0 0x02 (Or.inr rfl)
    ([0x7f] ++ (encodeDispTail src.low3 base disp ++ rest))
  change decodeVexPrefix (encodeVex256 src.isExt false base.isExt YmmReg.ymm0.enc 0x02 ++
    ([0x7f] ++ (encodeDispTail src.low3 base disp ++ rest))) = _
  rw [hv]
  have hsl : src.low3.toNat < 8 := by cases src <;> decide
  simp only [List.cons_append, List.nil_append, decodeVexBody, YmmReg.enc,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.not_false,
    decodeYmmSib_encodeDispTail_none src.isExt base.isExt src.low3 hsl base disp rest,
    decodeDispTail_encodeDispTail src.low3 hsl base disp hwf rest,
    YmmReg.ofExtLow3_eq, List.length_append, List.length_cons, List.length_nil]

private theorem decodeSuperoptExtPrefix_vmovdquLoadIdx (dst : YmmReg) (base idx : Gpr)
    (hi : idx ≠ .rsp) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.vmovdquLoadIdx dst base idx) ++ rest) =
      some (.vmovdquLoadIdx dst base idx, (encodeSuperoptInst (.vmovdquLoadIdx dst base idx)).length) := by
  unfold encodeSuperoptInst
  rw [List.append_assoc, List.append_assoc, decodeSuperoptExtPrefix_vex]
  have hv := decodeVexPrefix_encodeVex256 dst.isExt idx.isExt base.isExt .ymm0 0x02 (Or.inr rfl)
    ([0x6f] ++ (encodeYmmSibTail dst base idx ++ rest))
  change decodeVexPrefix (encodeVex256 dst.isExt idx.isExt base.isExt YmmReg.ymm0.enc 0x02 ++
    ([0x6f] ++ (encodeYmmSibTail dst base idx ++ rest))) = _
  rw [hv]
  simp only [List.cons_append, List.nil_append, decodeVexBody, YmmReg.enc,
    beq_self_eq_true, Bool.and_self, ↓reduceIte,
    decodeYmmSib_encodeYmmSibTail dst base idx hi rest,
    List.length_append, List.length_cons, List.length_nil]

private theorem decodeSuperoptExtPrefix_vmovdquStoreIdx (base idx : Gpr) (src : YmmReg)
    (hi : idx ≠ .rsp) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.vmovdquStoreIdx base idx src) ++ rest) =
      some (.vmovdquStoreIdx base idx src, (encodeSuperoptInst (.vmovdquStoreIdx base idx src)).length) := by
  unfold encodeSuperoptInst
  rw [List.append_assoc, List.append_assoc, decodeSuperoptExtPrefix_vex]
  have hv := decodeVexPrefix_encodeVex256 src.isExt idx.isExt base.isExt .ymm0 0x02 (Or.inr rfl)
    ([0x7f] ++ (encodeYmmSibTail src base idx ++ rest))
  change decodeVexPrefix (encodeVex256 src.isExt idx.isExt base.isExt YmmReg.ymm0.enc 0x02 ++
    ([0x7f] ++ (encodeYmmSibTail src base idx ++ rest))) = _
  rw [hv]
  simp only [List.cons_append, List.nil_append, decodeVexBody, YmmReg.enc,
    beq_self_eq_true, Bool.and_self, ↓reduceIte,
    decodeYmmSib_encodeYmmSibTail src base idx hi rest,
    List.length_append, List.length_cons, List.length_nil]

private theorem decodeSuperoptExtPrefix_vpaddd (dst src1 src2 : YmmReg) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.vpaddd dst src1 src2) ++ rest) =
      some (.vpaddd dst src1 src2, (encodeSuperoptInst (.vpaddd dst src1 src2)).length) := by
  unfold encodeSuperoptInst
  rw [List.append_assoc, decodeSuperoptExtPrefix_vex]
  rw [decodeVexPrefix_encodeVex256 dst.isExt false src2.isExt src1 0x01 (Or.inl rfl)
      ([(0xfe : UInt8), (0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3] ++ rest)]
  have hmod : (((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3) >>> 6) = 3 ∧
      ((((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3) >>> 3) &&& 7) = dst.low3 ∧
      (((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3) &&& 7) = src2.low3 := by
    cases dst <;> cases src2 <;> decide
  simp only [List.cons_append, List.nil_append, decodeVexBody, hmod.1, hmod.2.1, hmod.2.2,
    beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte,
    YmmReg.ofExtLow3_eq, YmmReg.ofEnc?_enc, List.length_append, List.length_cons, List.length_nil]

private theorem decodeSuperoptExtPrefix_vpxor (dst src1 src2 : YmmReg) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.vpxor dst src1 src2) ++ rest) =
      some (.vpxor dst src1 src2, (encodeSuperoptInst (.vpxor dst src1 src2)).length) := by
  unfold encodeSuperoptInst
  rw [List.append_assoc, decodeSuperoptExtPrefix_vex]
  rw [decodeVexPrefix_encodeVex256 dst.isExt false src2.isExt src1 0x01 (Or.inl rfl)
      ([(0xef : UInt8), (0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3] ++ rest)]
  have hmod : (((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3) >>> 6) = 3 ∧
      ((((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3) >>> 3) &&& 7) = dst.low3 ∧
      (((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3) &&& 7) = src2.low3 := by
    cases dst <;> cases src2 <;> decide
  simp only [List.cons_append, List.nil_append, decodeVexBody, hmod.1, hmod.2.1, hmod.2.2,
    beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte,
    YmmReg.ofExtLow3_eq, YmmReg.ofEnc?_enc, List.length_append, List.length_cons, List.length_nil]

private theorem decodeSuperoptExtPrefix_rexW_dispatch (r b : Bool) (tail : List UInt8) :
    decodeSuperoptExtPrefix (rexByte true r false b :: tail) =
      decodeSuperoptRexW (rexByte true r false b) tail := by
  cases r <;> cases b <;> rfl

private theorem decodeSuperoptRexW_bits (r b : Bool) :
    ((rexByte true r false b &&& 4) != 0) = r ∧
    ((rexByte true r false b &&& 2) != 0) = false ∧
    ((rexByte true r false b &&& 1) != 0) = b := by
  cases r <;> cases b <;> decide

private theorem decodeSuperoptExtPrefix_optRexLow (r b f : Bool) (op : UInt8) (tail : List UInt8)
    (hop : op = 0x0f ∨ op = 0x8b ∨ op = 0x88 ∨ op = 0x89) :
    decodeSuperoptExtPrefix (optRexLow r b f ++ op :: tail) =
      decodeSuperoptLowOps (r || b || f) r b (if r || b || f then 1 else 0) (op :: tail) := by
  rcases hop with rfl | rfl | rfl | rfl <;> cases r <;> cases b <;> cases f <;> rfl

private theorem decodeSuperoptExtPrefix_loadMemDisp (w : MemWidth) (dst base : Gpr) (disp : DispKind)
    (hwf : wfDispBase base disp) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.loadMemDisp w dst base disp) ++ rest) =
      some (.loadMemDisp w dst base disp, (encodeSuperoptInst (.loadMemDisp w dst base disp)).length) := by
  have hdl : dst.low3.toNat < 8 := by cases dst <;> decide
  cases w with
  | u64 =>
    unfold encodeSuperoptInst
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [decodeSuperoptExtPrefix_rexW_dispatch dst.isExt base.isExt]
    have hbits := decodeSuperoptRexW_bits dst.isExt base.isExt
    simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte,
      decodeDispTail_encodeDispTail dst.low3 hdl base disp hwf rest, Gpr.ofExtLow3_eq,
      List.length_append, List.length_cons, List.length_nil]
    congr 2; omega
  | u8 =>
    unfold encodeSuperoptInst
    rw [List.append_assoc, List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_optRexLow dst.isExt base.isExt false 0x0f _ (Or.inl rfl)]
    simp only [decodeSuperoptLowOps, Bool.or_false, beq_self_eq_true, ↓reduceIte,
      decodeDispTail_encodeDispTail dst.low3 hdl base disp hwf rest, Gpr.ofExtLow3_eq]
    cases dst.isExt <;> cases base.isExt <;>
      simp [optRexLow, List.length_append, List.length_cons, List.length_nil] <;> omega
  | u16 =>
    unfold encodeSuperoptInst
    rw [List.append_assoc, List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_optRexLow dst.isExt base.isExt false 0x0f _ (Or.inl rfl)]
    simp only [decodeSuperoptLowOps, Bool.or_false, beq_self_eq_true, ↓reduceIte,
      decodeDispTail_encodeDispTail dst.low3 hdl base disp hwf rest, Gpr.ofExtLow3_eq]
    cases dst.isExt <;> cases base.isExt <;>
      simp [optRexLow, List.length_append, List.length_cons, List.length_nil] <;> omega
  | u32 =>
    unfold encodeSuperoptInst
    rw [List.append_assoc, List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_optRexLow dst.isExt base.isExt false 0x8b _ (Or.inr (Or.inl rfl))]
    simp only [decodeSuperoptLowOps, Bool.or_false, beq_self_eq_true, ↓reduceIte,
      decodeDispTail_encodeDispTail dst.low3 hdl base disp hwf rest, Gpr.ofExtLow3_eq]
    cases dst.isExt <;> cases base.isExt <;>
      simp [optRexLow, List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem encodeDispTail_mod_ne3 (reg : UInt8) (hreg : reg.toNat < 8)
    (base : Gpr) (disp : DispKind) :
    match encodeDispTail reg base disp with
    | modrm :: _ => ((modrm >>> 6) == 3) = false
    | [] => False := by
  have hhead : ∀ (m : UInt8), (m = 0 ∨ m = 0x40 ∨ m = 0x80) →
      ∀ (r3 : UInt8), r3.toNat < 8 → ∀ (b : Gpr),
      (((m ||| ((r3 &&& 7) <<< 3) ||| b.low3) >>> 6) == 3) = false := by
    intro m hm r3 hr3 b
    rcases hm with rfl | rfl | rfl <;>
      rcases uint8_lt8_cases r3 hr3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> decide
  cases disp with
  | zero =>
    unfold encodeDispTail
    simp only [List.cons_append, List.nil_append]
    simpa [show (0 : UInt8) ||| ((reg &&& 7) <<< 3) = ((reg &&& 7) <<< 3) by
      apply UInt8.eq_of_toBitVec_eq; simp] using hhead 0 (Or.inl rfl) reg hreg base
  | disp8 d =>
    unfold encodeDispTail
    simp only [List.cons_append, List.nil_append]
    exact hhead 0x40 (Or.inr (Or.inl rfl)) reg hreg base
  | disp32 d =>
    unfold encodeDispTail
    simp only [List.cons_append, List.nil_append]
    exact hhead 0x80 (Or.inr (Or.inr rfl)) reg hreg base

private theorem decodeSuperoptExtPrefix_storeMemDisp (w : MemWidth) (base : Gpr) (disp : DispKind)
    (src : Gpr) (hwf : wfDispBase base disp) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.storeMemDisp w base disp src) ++ rest) =
      some (.storeMemDisp w base disp src, (encodeSuperoptInst (.storeMemDisp w base disp src)).length) := by
  have hsl : src.low3.toNat < 8 := by cases src <;> decide
  cases w with
  | u64 =>
    unfold encodeSuperoptInst
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [decodeSuperoptExtPrefix_rexW_dispatch src.isExt base.isExt]
    have hbits := decodeSuperoptRexW_bits src.isExt base.isExt
    simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte,
      decodeDispTail_encodeDispTail src.low3 hsl base disp hwf rest, Gpr.ofExtLow3_eq,
      List.length_append, List.length_cons, List.length_nil]
    congr 2; omega
  | u8 =>
    unfold encodeSuperoptInst
    rw [List.append_assoc, List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_optRexLow src.isExt base.isExt (decide (src.enc.toNat ≥ 4)) 0x88 _
        (Or.inr (Or.inr (Or.inl rfl)))]
    simp only [decodeSuperoptLowOps, decodeDispTail_encodeDispTail src.low3 hsl base disp hwf rest,
      Gpr.ofExtLow3_eq, beq_self_eq_true, ↓reduceIte]
    cases src.isExt <;> cases base.isExt <;> cases decide (src.enc.toNat ≥ 4) <;>
      simp [optRexLow, List.length_append, List.length_cons, List.length_nil] <;> omega
  | u16 =>
    unfold encodeSuperoptInst
    have h66 : decodeSuperoptExtPrefix (([0x66] ++ optRexLow src.isExt base.isExt false ++ [0x89] ++
        encodeDispTail src.low3 base disp) ++ rest) =
        decodeSuperopt66 (optRexLow src.isExt base.isExt false ++ 0x89 :: (encodeDispTail src.low3 base disp ++ rest)) := by
      simp [List.append_assoc, decodeSuperoptExtPrefix]
    rw [h66]
    have hdisp := decodeDispTail_encodeDispTail src.low3 hsl base disp hwf rest
    cases hs : src.isExt <;> cases hb : base.isExt
    · rw [hb] at hdisp
      have hsrc : Gpr.ofExtLow3 false src.low3 = some src := by rw [← hs]; exact Gpr.ofExtLow3_eq src
      simp only [hs, hb, optRexLow, Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        decodeSuperopt66, hdisp, hsrc, List.length_append, List.length_cons, List.length_nil]
      try (congr 2; omega)
    · rw [hb] at hdisp
      have hsrc : Gpr.ofExtLow3 false src.low3 = some src := by rw [← hs]; exact Gpr.ofExtLow3_eq src
      have hrex : rexByte false false false true = 0x41 := rfl
      simp only [hs, hb, optRexLow, Bool.or_false, Bool.or_true, ↓reduceIte, List.cons_append, List.nil_append,
        hrex, decodeSuperopt66_41, hdisp, hsrc, List.length_append, List.length_cons, List.length_nil]
      try (congr 2; omega)
    · rw [hb] at hdisp
      have hsrc : Gpr.ofExtLow3 true src.low3 = some src := by rw [← hs]; exact Gpr.ofExtLow3_eq src
      have hrex : rexByte false true false false = 0x44 := rfl
      simp only [hs, hb, optRexLow, Bool.or_false, Bool.or_true, ↓reduceIte, List.cons_append, List.nil_append,
        hrex, decodeSuperopt66_44, hdisp, hsrc, List.length_append, List.length_cons, List.length_nil]
      try (congr 2; omega)
    · rw [hb] at hdisp
      have hsrc : Gpr.ofExtLow3 true src.low3 = some src := by rw [← hs]; exact Gpr.ofExtLow3_eq src
      have hrex : rexByte false true false true = 0x45 := rfl
      simp only [hs, hb, optRexLow, Bool.or_false, Bool.or_true, ↓reduceIte, List.cons_append, List.nil_append,
        hrex, decodeSuperopt66_45, hdisp, hsrc, List.length_append, List.length_cons, List.length_nil]
      try (congr 2; omega)
  | u32 =>
    unfold encodeSuperoptInst
    rw [List.append_assoc, List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_optRexLow src.isExt base.isExt false 0x89 _
        (Or.inr (Or.inr (Or.inr rfl)))]
    have hne3 := encodeDispTail_mod_ne3 src.low3 hsl base disp
    have hdt := decodeDispTail_encodeDispTail src.low3 hsl base disp hwf rest
    cases htail : encodeDispTail src.low3 base disp with
    | nil => rw [htail] at hne3; exact False.elim hne3
    | cons modrm drest =>
      rw [htail, List.cons_append] at hdt
      rw [htail] at hne3
      simp only [List.cons_append, decodeSuperoptLowOps, Bool.or_false, beq_self_eq_true,
        hne3, Bool.false_eq_true, ↓reduceIte, hdt, Gpr.ofExtLow3_eq]
      cases hs : src.isExt <;> cases hb : base.isExt <;>
        (simp only [hs, hb, optRexLow, htail, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or,
          Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil];
         try (congr 2; omega))

private theorem decodeSuperoptExtPrefix_leaDisp (dst base : Gpr) (disp : DispKind)
    (hwf : wfDispBase base disp) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.leaDisp dst base disp) ++ rest) =
      some (.leaDisp dst base disp, (encodeSuperoptInst (.leaDisp dst base disp)).length) := by
  have hdl : dst.low3.toNat < 8 := by cases dst <;> decide
  unfold encodeSuperoptInst
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  rw [decodeSuperoptExtPrefix_rexW_dispatch dst.isExt base.isExt]
  have hbits := decodeSuperoptRexW_bits dst.isExt base.isExt
  simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte,
    decodeDispTail_encodeDispTail dst.low3 hdl base disp hwf rest, Gpr.ofExtLow3_eq,
    List.length_append, List.length_cons, List.length_nil]
  congr 2; omega

private theorem decodeSuperoptExtPrefix_imulRRI8 (dst src : Gpr) (imm8 : BitVec 8) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.imulRRI8 dst src imm8) ++ rest) =
      some (.imulRRI8 dst src imm8, (encodeSuperoptInst (.imulRRI8 dst src imm8)).length) := by
  unfold encodeSuperoptInst
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  rw [decodeSuperoptExtPrefix_rexW_dispatch dst.isExt src.isExt]
  have hbits := decodeSuperoptRexW_bits dst.isExt src.isExt
  have hmod : (((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3) >>> 6) = 3 ∧
      ((((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3) >>> 3) &&& 7) = dst.low3 ∧
      (((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3) &&& 7) = src.low3 := by
    cases dst <;> cases src <;> decide
  simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, hmod.1, hmod.2.1, hmod.2.2,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Gpr.ofExtLow3_eq, UInt8.toBitVec_ofBitVec]

private theorem decodeSuperoptExtPrefix_imulRRI32 (dst src : Gpr) (imm32 : BitVec 32) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.imulRRI32 dst src imm32) ++ rest) =
      some (.imulRRI32 dst src imm32, (encodeSuperoptInst (.imulRRI32 dst src imm32)).length) := by
  unfold encodeSuperoptInst u32ToLeBytes
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  rw [decodeSuperoptExtPrefix_rexW_dispatch dst.isExt src.isExt]
  have hbits := decodeSuperoptRexW_bits dst.isExt src.isExt
  have hmod : (((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3) >>> 6) = 3 ∧
      ((((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3) >>> 3) &&& 7) = dst.low3 ∧
      (((0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3) &&& 7) = src.low3 := by
    cases dst <;> cases src <;> decide
  simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, hmod.1, hmod.2.1, hmod.2.2,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Gpr.ofExtLow3_eq, leBytesToU32_extract]

private theorem decodeSuperoptExtPrefix_mov32ZextRR (dst src : Gpr) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.mov32ZextRR dst src) ++ rest) =
      some (.mov32ZextRR dst src, (encodeSuperoptInst (.mov32ZextRR dst src)).length) := by
  unfold encodeSuperoptInst
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append]
  rw [decodeSuperoptExtPrefix_optRexLow src.isExt dst.isExt false 0x89 _
      (Or.inr (Or.inr (Or.inr rfl)))]
  have hmod : (((0xc0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3) >>> 6) = 3 ∧
      ((((0xc0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3) >>> 3) &&& 7) = src.low3 ∧
      (((0xc0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3) &&& 7) = dst.low3 := by
    cases dst <;> cases src <;> decide
  simp only [decodeSuperoptLowOps, Bool.or_false, beq_self_eq_true, hmod.1, hmod.2.1, hmod.2.2,
    ↓reduceIte, Gpr.ofExtLow3_eq]
  cases src.isExt <;> cases dst.isExt <;> rfl

private theorem decodeSuperoptExtPrefix_shiftOne (op : ShiftOp) (dst : Gpr) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeSuperoptInst (.shiftOne op dst) ++ rest) =
      some (.shiftOne op dst, (encodeSuperoptInst (.shiftOne op dst)).length) := by
  cases op <;> cases dst <;> rfl

private theorem decodeDispTail_sib_none (bBit : Bool) (r b i : Gpr)
    (hi : i ≠ .rsp) (hx : i.isExt = false) (rest : List UInt8) :
    decodeDispTail bBit (encodeSibTail r b i ++ rest) = none := by
  have hsibNe : ((i.low3 <<< 3) ||| b.low3) ≠ 0x24 := by
    cases i <;> first | exact absurd rfl hi | (cases b <;> decide) | (exfalso; simp_all [Gpr.isExt, Gpr.enc])
  have hr : (((0x44 : UInt8) ||| (r.low3 <<< 3)) >>> 6) = 1 ∧
      (((0x44 : UInt8) ||| (r.low3 <<< 3)) &&& 7) = 4 ∧
      (((0x04 : UInt8) ||| (r.low3 <<< 3)) >>> 6) = 0 ∧
      (((0x04 : UInt8) ||| (r.low3 <<< 3)) &&& 7) = 4 := by
    cases r <;> decide
  have hm44 := hr.1; have hr44 := hr.2.1; have hm04 := hr.2.2.1; have hr04 := hr.2.2.2
  have hof4f : Gpr.ofExtLow3 false 4 = some .rsp := rfl
  have hof4t : Gpr.ofExtLow3 true 4 = some .r12 := rfl
  have hnot24 : ∀ (t : List UInt8),
      (match ((i.low3 <<< 3) ||| b.low3) :: t with | 0x24 :: u => some (u, 1) | _ => none) = none := by
    intro t
    split
    · rename_i heq; exact absurd (List.cons.inj heq).1 hsibNe
    · rfl
  unfold encodeSibTail
  by_cases h5 : b.low3 == 5
  · simp only [h5, ↓reduceIte, List.cons_append, List.nil_append, decodeDispTail, hm44, hr44,
      show ((1 : UInt8) == 3) = false by decide, Bool.false_eq_true, beq_self_eq_true]
    cases bBit
    · simp only [hof4f, show (Gpr.rsp == .rbp) = false by rfl, Bool.false_eq_true, ↓reduceIte, hnot24]
    · simp only [hof4t, show (Gpr.r12 == .rbp) = false by rfl, Bool.false_eq_true, ↓reduceIte, hnot24]
  · simp only [h5, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, decodeDispTail,
      hm04, hr04, show ((0 : UInt8) == 3) = false by decide, beq_self_eq_true]
    cases bBit
    · simp only [hof4f, show (Gpr.rsp == .rbp) = false by rfl, Bool.false_eq_true, ↓reduceIte, hnot24]
    · simp only [hof4t, show (Gpr.r12 == .rbp) = false by rfl, Bool.false_eq_true, ↓reduceIte, hnot24]

private theorem decodeDispTail_mod3_none (bBit : Bool) (modrm : UInt8) (tail : List UInt8)
    (hmod : modrm >>> 6 = 3) :
    decodeDispTail bBit (modrm :: tail) = none := by
  simp [decodeDispTail, hmod]

private theorem decodeDispTail_rbp_none (modrm : UInt8) (tail : List UInt8)
    (hrm : modrm &&& 7 = 5) :
    decodeDispTail false (modrm :: tail) = none := by
  have h5 : Gpr.ofExtLow3 false 5 = some .rbp := rfl
  unfold decodeDispTail
  cases h3 : (modrm >>> 6 == 3) <;> simp [h3, hrm, h5]

private theorem decodeSuperoptExtPrefix_base_none (inst : X86Inst) (hwf : wfInst inst) (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeInst inst ++ rest) = none := by
  cases inst with
  | pushReg r | popReg r | xorSelf32 r | testSelf r | incReg r | movzxAl r =>
    cases r <;> rfl
  | movImm64 dst _ | movImm32Z dst _ | movImm32S dst _ | cmpRI8 dst _ | cmpRI32 dst _ =>
    cases dst <;> rfl
  | aluRR op dst src => cases op <;> cases dst <;> cases src <;> rfl
  | aluRI8 op dst _ | aluRI32 op dst _ | shiftCl op dst | shiftImm8 op dst _ =>
    cases op <;> cases dst <;> rfl
  | imulRR dst src | cmpRR dst src => cases dst <;> cases src <;> rfl
  | setccAl cc => cases cc <;> rfl
  | jccRel32 cc _ => cases cc <;> rfl
  | jmpRel32 _ | ret => rfl
  | movRR dst src =>
    have hmod : (((0xc0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3) >>> 6) = 3 := by
      cases dst <;> cases src <;> decide
    unfold encodeInst; simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_rexW_dispatch src.isExt dst.isExt]
    have hbits := decodeSuperoptRexW_bits src.isExt dst.isExt
    simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte]
    rw [decodeDispTail_mod3_none dst.isExt _ rest hmod]
  | loadSpill dst d =>
    have hrm : (((0x45 : UInt8) ||| (dst.low3 <<< 3)) &&& 7) = 5 := by cases dst <;> decide
    unfold encodeInst; simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_rexW_dispatch dst.isExt false]
    have hbits := decodeSuperoptRexW_bits dst.isExt false
    simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte]
    rw [decodeDispTail_rbp_none _ _ hrm]
  | storeSpill d src =>
    have hrm : (((0x45 : UInt8) ||| (src.low3 <<< 3)) &&& 7) = 5 := by cases src <;> decide
    unfold encodeInst; simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_rexW_dispatch src.isExt false]
    have hbits := decodeSuperoptRexW_bits src.isExt false
    simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte]
    rw [decodeDispTail_rbp_none _ _ hrm]
  | loadMemIdx dst base idx =>
    have hi : idx ≠ .rsp := hwf
    have htail : encodeInst (.loadMemIdx dst base idx) =
        rexByte true dst.isExt idx.isExt base.isExt :: 0x8b :: encodeSibTail dst base idx := by
      dsimp only [encodeInst, encodeSibTail]; split <;> rfl
    rw [htail]; simp only [List.cons_append]
    cases hx : idx.isExt
    · rw [decodeSuperoptExtPrefix_rexW_dispatch dst.isExt base.isExt]
      have hbits := decodeSuperoptRexW_bits dst.isExt base.isExt
      simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte]
      rw [decodeDispTail_sib_none base.isExt dst base idx hi hx rest]
    · cases dst.isExt <;> cases base.isExt <;> rfl
  | storeMemIdx base idx src =>
    have hi : idx ≠ .rsp := hwf
    have htail : encodeInst (.storeMemIdx base idx src) =
        rexByte true src.isExt idx.isExt base.isExt :: 0x89 :: encodeSibTail src base idx := by
      dsimp only [encodeInst, encodeSibTail]; split <;> rfl
    rw [htail]; simp only [List.cons_append]
    cases hx : idx.isExt
    · rw [decodeSuperoptExtPrefix_rexW_dispatch src.isExt base.isExt]
      have hbits := decodeSuperoptRexW_bits src.isExt base.isExt
      simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte]
      rw [decodeDispTail_sib_none base.isExt src base idx hi hx rest]
    · cases src.isExt <;> cases base.isExt <;> rfl

private theorem rexByte_false_val (r b : Bool) :
    rexByte false r false b =
      if r then (if b then 0x45 else 0x44) else (if b then 0x41 else 0x40) := by
  cases r <;> cases b <;> rfl

private theorem decodeSuperoptExtPrefix_linked_none (inst : LinkedX86Inst) (hwf : wfLinkedInst inst)
    (rest : List UInt8) :
    decodeSuperoptExtPrefix (encodeLinkedInst inst ++ rest) = none := by
  cases inst with
  | base b => exact decodeSuperoptExtPrefix_base_none b hwf rest
  | callRel32 _ => rfl
  | bswap16Reg r | bswap32Reg r | bswap64Reg r => cases r <;> rfl
  | loadSpillNeg128 dst =>
    have hrm : (((0x45 : UInt8) ||| (dst.low3 <<< 3)) &&& 7) = 5 := by cases dst <;> decide
    unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_rexW_dispatch dst.isExt false]
    have hbits := decodeSuperoptRexW_bits dst.isExt false
    simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte]
    rw [decodeDispTail_rbp_none _ _ hrm]
  | storeSpillNeg128 src =>
    have hrm : (((0x45 : UInt8) ||| (src.low3 <<< 3)) &&& 7) = 5 := by cases src <;> decide
    unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_rexW_dispatch src.isExt false]
    have hbits := decodeSuperoptRexW_bits src.isExt false
    simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte]
    rw [decodeDispTail_rbp_none _ _ hrm]
  | loadSpill32 dst disp32 =>
    have hrm : (((0x85 : UInt8) ||| (dst.low3 <<< 3)) &&& 7) = 5 := by cases dst <;> decide
    unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_rexW_dispatch dst.isExt false]
    have hbits := decodeSuperoptRexW_bits dst.isExt false
    simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte]
    rw [decodeDispTail_rbp_none _ _ hrm]
  | storeSpill32 disp32 src =>
    have hrm : (((0x85 : UInt8) ||| (src.low3 <<< 3)) &&& 7) = 5 := by cases src <;> decide
    unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
    rw [decodeSuperoptExtPrefix_rexW_dispatch src.isExt false]
    have hbits := decodeSuperoptRexW_bits src.isExt false
    simp only [decodeSuperoptRexW, hbits.1, hbits.2.1, hbits.2.2, Bool.false_eq_true, ↓reduceIte]
    rw [decodeDispTail_rbp_none _ _ hrm]
  | loadMemSub w dst base idx =>
    have hi : idx ≠ .rsp := hwf
    cases w with
    | u8 =>
      unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
      cases hx : idx.isExt
      · rw [rexByte_false_val]
        cases hr : dst.isExt <;> cases hb : base.isExt <;>
          (simp only [↓reduceIte, Bool.false_eq_true, decodeSuperoptExtPrefix, decodeSuperoptLowOps,
            Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true, beq_self_eq_true,
            decodeDispTail_sib_none false dst base idx hi hx rest,
            decodeDispTail_sib_none true dst base idx hi hx rest]; try rfl)
      · cases dst.isExt <;> cases base.isExt <;> rfl
    | u16 =>
      unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
      cases hx : idx.isExt
      · rw [rexByte_false_val]
        cases hr : dst.isExt <;> cases hb : base.isExt <;>
          (simp only [↓reduceIte, Bool.false_eq_true, decodeSuperoptExtPrefix, decodeSuperoptLowOps,
            Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true, beq_self_eq_true,
            decodeDispTail_sib_none false dst base idx hi hx rest,
            decodeDispTail_sib_none true dst base idx hi hx rest]; try rfl)
      · cases dst.isExt <;> cases base.isExt <;> rfl
    | u32 =>
      unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
      cases hx : idx.isExt
      · rw [rexByte_false_val]
        cases hr : dst.isExt <;> cases hb : base.isExt <;>
          (simp only [↓reduceIte, Bool.false_eq_true, decodeSuperoptExtPrefix, decodeSuperoptLowOps,
            Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true, beq_self_eq_true,
            decodeDispTail_sib_none false dst base idx hi hx rest,
            decodeDispTail_sib_none true dst base idx hi hx rest]; try rfl)
      · cases dst.isExt <;> cases base.isExt <;> rfl
  | storeMemSub w base idx src =>
    have hi : idx ≠ .rsp := hwf
    cases w with
    | u8 =>
      unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
      cases hx : idx.isExt
      · rw [rexByte_false_val]
        cases hr : src.isExt <;> cases hb : base.isExt <;>
          (simp only [↓reduceIte, Bool.false_eq_true, decodeSuperoptExtPrefix, decodeSuperoptLowOps,
            decodeDispTail_sib_none false src base idx hi hx rest,
            decodeDispTail_sib_none true src base idx hi hx rest]; try rfl)
      · cases src.isExt <;> cases base.isExt <;> rfl
    | u16 =>
      unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
      cases hx : idx.isExt
      · rw [rexByte_false_val]
        cases hr : src.isExt <;> cases hb : base.isExt <;>
          simp only [↓reduceIte, Bool.false_eq_true, decodeSuperoptExtPrefix,
            decodeSuperopt66_40, decodeSuperopt66_41, decodeSuperopt66_44, decodeSuperopt66_45,
            decodeDispTail_sib_none false src base idx hi hx rest,
            decodeDispTail_sib_none true src base idx hi hx rest]
      · cases src.isExt <;> cases base.isExt <;> rfl
    | u32 =>
      unfold encodeLinkedInst; simp only [List.cons_append, List.nil_append]
      have hne3 : match encodeSibTail src base idx with
          | modrm :: _ => ((modrm >>> 6) == 3) = false
          | [] => False := by
        unfold encodeSibTail
        by_cases h5 : base.low3 == 5
        · simp only [h5, ↓reduceIte]; cases src <;> decide
        · simp only [h5, Bool.false_eq_true, ↓reduceIte]; cases src <;> decide
      cases hs : encodeSibTail src base idx with
      | nil => rw [hs] at hne3; exact False.elim hne3
      | cons modrm srest =>
        rw [hs] at hne3
        cases hx : idx.isExt
        · rw [rexByte_false_val]
          have hdnF := decodeDispTail_sib_none false src base idx hi hx rest
          have hdnT := decodeDispTail_sib_none true src base idx hi hx rest
          rw [hs, List.cons_append] at hdnF hdnT
          cases hr : src.isExt <;> cases hb : base.isExt <;>
            (simp only [↓reduceIte, Bool.false_eq_true, decodeSuperoptExtPrefix, decodeSuperoptLowOps,
              List.cons_append, hne3, Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
              beq_self_eq_true, hdnF, hdnT]; try rfl)
        · cases src.isExt <;> cases base.isExt <;> rfl

/-- **Master Prefix-Free Decode Roundtrip Theorem for `SuperoptInst`**:
every well-formed scalar, immediate-operand, `[base + disp]`, `lea`, `imul`, or AVX2 VEX
instruction decodes uniquely from its exact raw x86-64 machine bytes regardless of trailing bytes! -/
theorem decodeSuperoptPrefix_encodeSuperoptInst (inst : SuperoptInst) (hwf : wfSuperoptInst inst)
    (rest : List UInt8) :
    decodeSuperoptPrefix (encodeSuperoptInst inst ++ rest) =
      some (inst, (encodeSuperoptInst inst).length) := by
  cases inst with
  | linked li =>
    unfold decodeSuperoptPrefix encodeSuperoptInst
    rw [decodeSuperoptExtPrefix_linked_none li hwf rest,
        X86_64RegAllocLinkedSem.decodeLinkedPrefix_encodeLinkedInst li hwf rest]
  | loadMemDisp w dst base disp =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_loadMemDisp w dst base disp hwf rest]
  | storeMemDisp w base disp src =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_storeMemDisp w base disp src hwf rest]
  | leaDisp dst base disp =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_leaDisp dst base disp hwf rest]
  | imulRRI8 dst src imm8 =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_imulRRI8 dst src imm8 rest]
  | imulRRI32 dst src imm32 =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_imulRRI32 dst src imm32 rest]
  | mov32ZextRR dst src =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_mov32ZextRR dst src rest]
  | shiftOne op dst =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_shiftOne op dst rest]
  | vmovdquLoad dst base disp =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_vmovdquLoad dst base disp hwf rest]
  | vmovdquLoadIdx dst base idx =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_vmovdquLoadIdx dst base idx hwf rest]
  | vmovdquStore base disp src =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_vmovdquStore base disp src hwf rest]
  | vmovdquStoreIdx base idx src =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_vmovdquStoreIdx base idx src hwf rest]
  | vpaddd dst src1 src2 =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_vpaddd dst src1 src2 rest]
  | vpxor dst src1 src2 =>
    unfold decodeSuperoptPrefix
    rw [decodeSuperoptExtPrefix_vpxor dst src1 src2 rest]
  | vzeroupper => rfl

/-- Decode an instruction embedded inside `pfx ++ encodeSuperoptInst inst ++ sfx` at `pc = pfx.length`. -/
theorem decodeSuperoptAt_embed (pfx sfx : List UInt8) (inst : SuperoptInst)
    (hwf : wfSuperoptInst inst) :
    decodeSuperoptAt (pfx ++ encodeSuperoptInst inst ++ sfx) pfx.length =
      some (inst, pfx.length + (encodeSuperoptInst inst).length) := by
  unfold decodeSuperoptAt
  rw [List.append_assoc, List.drop_left, decodeSuperoptPrefix_encodeSuperoptInst inst hwf sfx]

/-! ============================================================================
    SECTION 3: Superopt x86-64 + AVX2 Machine State & Execution Semantics
    ============================================================================ -/

/-- Architectural state of the superoptimized x86-64 + AVX2 machine. -/
structure SuperoptState where
  regs   : RegFile
  ymms   : YmmFile
  flags  : X86Flags
  mem    : Mem
  pc     : Nat
  halted : Bool
  steps  : Nat

/-- Execute a single decoded `X86Inst` on `SuperoptState` (preserving `ymms`). -/
def stepBaseInst (inst : X86Inst) (st : SuperoptState) (nextPc : Nat) : SuperoptState :=
  match inst with
  | .pushReg r =>
    let newRsp := st.regs .rsp - 8#64
    { st with
      regs  := updateReg st.regs .rsp newRsp
      mem   := writeMem64Le st.mem newRsp (st.regs r)
      pc    := nextPc
      steps := st.steps + 1 }
  | .popReg r =>
    let curRsp := st.regs .rsp
    let v := readMem64Le st.mem curRsp
    { st with
      regs  := updateReg (updateReg st.regs r v) .rsp (curRsp + 8#64)
      pc    := nextPc
      steps := st.steps + 1 }
  | .movRR dst src =>
    { st with regs := updateReg st.regs dst (st.regs src), pc := nextPc, steps := st.steps + 1 }
  | .movImm64 dst imm =>
    { st with regs := updateReg st.regs dst imm, pc := nextPc, steps := st.steps + 1 }
  | .movImm32Z dst imm =>
    { st with regs := updateReg st.regs dst (BitVec.zeroExtend 64 imm), pc := nextPc, steps := st.steps + 1 }
  | .movImm32S dst imm =>
    { st with regs := updateReg st.regs dst (BitVec.signExtend 64 imm), pc := nextPc, steps := st.steps + 1 }
  | .xorSelf32 dst =>
    { st with
      regs  := updateReg st.regs dst 0#64
      flags := flagsOfTest 0#64
      pc    := nextPc
      steps := st.steps + 1 }
  | .aluRR op dst src =>
    let res := evalAluOp op (st.regs dst) (st.regs src)
    { st with
      regs  := updateReg st.regs dst res
      flags := flagsOfTest res
      pc    := nextPc
      steps := st.steps + 1 }
  | .aluRI8 op dst imm8 =>
    let res := evalAluOp op (st.regs dst) (BitVec.signExtend 64 imm8)
    { st with
      regs  := updateReg st.regs dst res
      flags := flagsOfTest res
      pc    := nextPc
      steps := st.steps + 1 }
  | .aluRI32 op dst imm32 =>
    let res := evalAluOp op (st.regs dst) (BitVec.signExtend 64 imm32)
    { st with
      regs  := updateReg st.regs dst res
      flags := flagsOfTest res
      pc    := nextPc
      steps := st.steps + 1 }
  | .imulRR dst src =>
    { st with
      regs  := updateReg st.regs dst (st.regs dst * st.regs src)
      pc    := nextPc
      steps := st.steps + 1 }
  | .shiftCl op dst =>
    let sh := (st.regs .rcx).toNat % 64
    let res := evalShiftOp op (st.regs dst) sh
    { st with
      regs  := updateReg st.regs dst res
      flags := flagsOfTest res
      pc    := nextPc
      steps := st.steps + 1 }
  | .shiftImm8 op dst shamt =>
    let res := evalShiftOp op (st.regs dst) (shamt.toNat % 64)
    { st with
      regs  := updateReg st.regs dst res
      flags := flagsOfTest res
      pc    := nextPc
      steps := st.steps + 1 }
  | .cmpRR lhs rhs =>
    { st with flags := flagsOfSub (st.regs lhs) (st.regs rhs), pc := nextPc, steps := st.steps + 1 }
  | .cmpRI8 lhs imm8 =>
    { st with flags := flagsOfSub (st.regs lhs) (BitVec.signExtend 64 imm8), pc := nextPc, steps := st.steps + 1 }
  | .cmpRI32 lhs imm32 =>
    { st with flags := flagsOfSub (st.regs lhs) (BitVec.signExtend 64 imm32), pc := nextPc, steps := st.steps + 1 }
  | .testSelf r =>
    { st with flags := flagsOfTest (st.regs r), pc := nextPc, steps := st.steps + 1 }
  | .incReg r =>
    let res := st.regs r + 1#64
    { st with regs := updateReg st.regs r res, flags := flagsOfTest res, pc := nextPc, steps := st.steps + 1 }
  | .setccAl cc =>
    let bit : BitVec 64 := if evalCond cc st.flags then 1#64 else 0#64
    let oldRax := st.regs .rax
    let newRax := (oldRax &&& (0xffffffffffffff00#64)) ||| bit
    { st with regs := updateReg st.regs .rax newRax, pc := nextPc, steps := st.steps + 1 }
  | .movzxAl dst =>
    let lo8 := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 (st.regs .rax))
    { st with regs := updateReg st.regs dst lo8, pc := nextPc, steps := st.steps + 1 }
  | .loadSpill dst disp8 =>
    let addr := st.regs .rbp - BitVec.ofNat 64 disp8.toNat
    { st with regs := updateReg st.regs dst (readMem64Le st.mem addr), pc := nextPc, steps := st.steps + 1 }
  | .storeSpill disp8 src =>
    let addr := st.regs .rbp - BitVec.ofNat 64 disp8.toNat
    { st with mem := writeMem64Le st.mem addr (st.regs src), pc := nextPc, steps := st.steps + 1 }
  | .loadMemIdx dst base idx =>
    let addr := st.regs base + st.regs idx
    { st with regs := updateReg st.regs dst (readMem64Le st.mem addr), pc := nextPc, steps := st.steps + 1 }
  | .storeMemIdx base idx src =>
    let addr := st.regs base + st.regs idx
    { st with mem := writeMem64Le st.mem addr (st.regs src), pc := nextPc, steps := st.steps + 1 }
  | .jccRel32 cc rel32 =>
    let dstPc := if evalCond cc st.flags then (X86_64RegAllocSem.applyRel32 nextPc rel32).getD nextPc else nextPc
    { st with pc := dstPc, steps := st.steps + 1 }
  | .jmpRel32 rel32 =>
    { st with pc := (X86_64RegAllocSem.applyRel32 nextPc rel32).getD nextPc, steps := st.steps + 1 }
  | .ret =>
    { st with
      regs   := updateReg st.regs .rsp (st.regs .rsp + 8#64)
      pc     := nextPc
      halted := true
      steps  := st.steps + 1 }

/-- Execute a single decoded `SuperoptInst` on `SuperoptState`. -/
def stepSuperoptInst (inst : SuperoptInst) (st : SuperoptState) (nextPc : Nat) : Option SuperoptState :=
  match inst with
  | .linked (.base b) => some (stepBaseInst b st nextPc)
  | .linked (.loadMemSub w dst base idx) =>
    let addr := st.regs base + st.regs idx
    let v := readLoadWidth st.mem addr w.toLoadWidth
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .linked (.storeMemSub w base idx src) =>
    let addr := st.regs base + st.regs idx
    let m' := writeStoreWidth st.mem addr w.toStoreWidth (st.regs src)
    some { st with mem := m', pc := nextPc, steps := st.steps + 1 }
  | .linked (.bswap16Reg r) =>
    some { st with regs := updateReg st.regs r (X86_64StoreWorldSem.bswap16In64 (st.regs r)), pc := nextPc, steps := st.steps + 1 }
  | .linked (.bswap32Reg r) =>
    some { st with regs := updateReg st.regs r (X86_64StoreWorldSem.bswap32Zext64 (st.regs r)), pc := nextPc, steps := st.steps + 1 }
  | .linked (.bswap64Reg r) =>
    some { st with regs := updateReg st.regs r (X86_64StoreWorldSem.bswap64 (st.regs r)), pc := nextPc, steps := st.steps + 1 }
  | .linked (.loadSpillNeg128 dst) =>
    let addr := st.regs .rbp - 128#64
    some { st with regs := updateReg st.regs dst (readMem64Le st.mem addr), pc := nextPc, steps := st.steps + 1 }
  | .linked (.storeSpillNeg128 src) =>
    let addr := st.regs .rbp - 128#64
    some { st with mem := writeMem64Le st.mem addr (st.regs src), pc := nextPc, steps := st.steps + 1 }
  | .linked (.loadSpill32 dst disp32) =>
    let addr := st.regs .rbp - BitVec.ofNat 64 disp32
    some { st with regs := updateReg st.regs dst (readMem64Le st.mem addr), pc := nextPc, steps := st.steps + 1 }
  | .linked (.storeSpill32 disp32 src) =>
    let addr := st.regs .rbp - BitVec.ofNat 64 disp32
    some { st with mem := writeMem64Le st.mem addr (st.regs src), pc := nextPc, steps := st.steps + 1 }
  | .linked (.callRel32 _) => none
  | .loadMemDisp w dst base disp =>
    let addr := st.regs base + disp.toBV64
    let v := readLoadWidth st.mem addr w.toLoadWidth
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .storeMemDisp w base disp src =>
    let addr := st.regs base + disp.toBV64
    let m' := writeStoreWidth st.mem addr w.toStoreWidth (st.regs src)
    some { st with mem := m', pc := nextPc, steps := st.steps + 1 }
  | .leaDisp dst base disp =>
    let v := st.regs base + disp.toBV64
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .imulRRI8 dst src imm8 =>
    let v := st.regs src * BitVec.signExtend 64 imm8
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .imulRRI32 dst src imm32 =>
    let v := st.regs src * BitVec.signExtend 64 imm32
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .mov32ZextRR dst src =>
    let v := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (st.regs src))
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .shiftOne op dst =>
    let res := evalShiftOp op (st.regs dst) 1
    some { st with regs := updateReg st.regs dst res, flags := flagsOfTest res, pc := nextPc, steps := st.steps + 1 }
  | .vmovdquLoad dst base disp =>
    let addr := st.regs base + disp.toBV64
    let v := readYmm256 st.mem addr
    some { st with ymms := updateYmm st.ymms dst v, pc := nextPc, steps := st.steps + 1 }
  | .vmovdquLoadIdx dst base idx =>
    let addr := st.regs base + st.regs idx
    let v := readYmm256 st.mem addr
    some { st with ymms := updateYmm st.ymms dst v, pc := nextPc, steps := st.steps + 1 }
  | .vmovdquStore base disp src =>
    let addr := st.regs base + disp.toBV64
    let m' := writeYmm256 st.mem addr (st.ymms src)
    some { st with mem := m', pc := nextPc, steps := st.steps + 1 }
  | .vmovdquStoreIdx base idx src =>
    let addr := st.regs base + st.regs idx
    let m' := writeYmm256 st.mem addr (st.ymms src)
    some { st with mem := m', pc := nextPc, steps := st.steps + 1 }
  | .vpaddd dst src1 src2 =>
    let v := vpadddVal (st.ymms src1) (st.ymms src2)
    some { st with ymms := updateYmm st.ymms dst v, pc := nextPc, steps := st.steps + 1 }
  | .vpxor dst src1 src2 =>
    let v := vpxorVal (st.ymms src1) (st.ymms src2)
    some { st with ymms := updateYmm st.ymms dst v, pc := nextPc, steps := st.steps + 1 }
  | .vzeroupper =>
    some { st with ymms := vzeroupperFile st.ymms, pc := nextPc, steps := st.steps + 1 }

/-- Single raw-byte fetch-decode-execute step on `code : List UInt8`. -/
def stepSuperopt (code : List UInt8) (st : SuperoptState) : Option SuperoptState :=
  if st.halted then some st
  else
    match decodeSuperoptAt code st.pc with
    | some (inst, nextPc) => stepSuperoptInst inst st nextPc
    | none => none

/-- Multi-step bounded execution of `code : List UInt8` for `fuel` steps. -/
def execSuperopt (code : List UInt8) : Nat → SuperoptState → Option SuperoptState
  | 0, st => some st
  | n + 1, st =>
    if st.halted then some st
    else
      match stepSuperopt code st with
      | some st' => execSuperopt code n st'
      | none => none

private theorem execSuperopt_succ (code : List UInt8) (n : Nat) (st : SuperoptState) :
    execSuperopt code (n + 1) st =
      if st.halted then some st
      else match stepSuperopt code st with
           | some st' => execSuperopt code n st'
           | none => none := rfl

theorem execSuperopt_add (code : List UInt8) (n m : Nat) (st st1 : SuperoptState)
    (h1 : execSuperopt code n st = some st1) :
    execSuperopt code (n + m) st = execSuperopt code m st1 := by
  induction n generalizing st with
  | zero =>
    simp only [Nat.zero_add, execSuperopt, Option.some.injEq] at h1 ⊢
    rw [h1]
  | succ k ih =>
    rw [Nat.succ_add, execSuperopt_succ]
    rw [execSuperopt_succ] at h1
    cases hh : st.halted
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases hs : stepSuperopt code st with
      | none => simp [hs] at h1
      | some st' =>
        simp only [hs] at h1 ⊢
        exact ih st' h1
    · simp only [hh, ↓reduceIte, Option.some.injEq] at h1 ⊢
      subst h1
      cases m with
      | zero => rfl
      | succ m' => rw [execSuperopt_succ]; simp [hh]

private theorem execSuperopt_step (code : List UInt8) (n : Nat) (st st' : SuperoptState)
    (hnh : st.halted = false) (hstep : stepSuperopt code st = some st') :
    execSuperopt code (n + 1) st = execSuperopt code n st' := by
  rw [execSuperopt_succ]
  simp only [hnh, Bool.false_eq_true, ↓reduceIte, hstep]

/-! ============================================================================
    SECTION 4: Family A — Immediate-Operand & Compact x86-64 Encodings
               Refinement Equivalence to `StoreWorldStmt` Semantics
    ============================================================================ -/

/-- Map `AluOp` to the matching `StoreWorld` `ScalarBinOp`. -/
def aluOpToScalarBinOp : AluOp → ScalarBinOp
  | .add  => .add
  | .sub  => .sub
  | .band => .band
  | .bor  => .bor
  | .bxor => .bxor

/-- Map `ShiftOp` to the matching `StoreWorld` `ScalarBinOp`. -/
def shiftOpToScalarBinOp : ShiftOp → ScalarBinOp
  | .shl => .shl
  | .shr => .shr

private theorem evalAluOp_eq_evalScalarBinOp (op : AluOp) (a b : BitVec 64) :
    evalAluOp op a b = evalScalarBinOp (aluOpToScalarBinOp op) a b := by
  cases op <;> rfl

private theorem evalShiftOp_eq_evalScalarBinOp (op : ShiftOp) (a : BitVec 64) (sh : Nat) (hsh : sh < 64) :
    evalShiftOp op a sh = evalScalarBinOp (shiftOpToScalarBinOp op) a (BitVec.ofNat 64 sh) := by
  cases op <;> simp only [evalShiftOp, evalScalarBinOp, shiftOpToScalarBinOp,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sh < 2 ^ 64 by omega), Nat.mod_eq_of_lt hsh]

/-- **Family A.1 — Compact 4-byte `aluRI8` (`add/sub/and/or/xor r64, imm8`) refines `StoreWorldStmt.binOp`**
without materializing `imm` via 10-byte `movabs` + register shuffle! -/
theorem imm_alu_ri8_refines_sw
    (op : AluOp) (dst : Gpr) (imm8 : BitVec 8)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (dstSlot rhsSlot : Nat)
    (hdst : st.regs dst = env dstSlot) (hrhs : env rhsSlot = BitVec.signExtend 64 imm8) :
    let code := pfx ++ encodeSuperoptInst (.linked (.base (.aluRI8 op dst imm8))) ++ sfx
    let (env', w') := evalStoreWorldStmt [] (.binOp (aluOpToScalarBinOp op) dstSlot dstSlot rhsSlot) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs dst = env' dstSlot ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ w'.mem = w.mem ∧
      st'.pc = pfx.length + 4 := by
  intro code
  have hlen : (encodeSuperoptInst (.linked (.base (.aluRI8 op dst imm8)))).length = 4 := by
    cases op <;> cases dst <;> rfl
  have hdec := decodeSuperoptAt_embed pfx sfx (.linked (.base (.aluRI8 op dst imm8))) trivial
  simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte]
  refine ⟨stepBaseInst (.aluRI8 op dst imm8) st (pfx.length + 4), ?_, ?_, ?_, rfl, trivial, rfl⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec, hlen]; rfl
  · simp [stepBaseInst, hdst, hrhs, evalAluOp_eq_evalScalarBinOp]
  · intro r hne; simp [stepBaseInst, updateReg_ne _ _ hne]

/-- **Family A.2 — Compact 7-byte `aluRI32` (`add/sub/and/or/xor r64, imm32`) refines `StoreWorldStmt.binOp`**. -/
theorem imm_alu_ri32_refines_sw
    (op : AluOp) (dst : Gpr) (imm32 : BitVec 32)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (dstSlot rhsSlot : Nat)
    (hdst : st.regs dst = env dstSlot) (hrhs : env rhsSlot = BitVec.signExtend 64 imm32) :
    let code := pfx ++ encodeSuperoptInst (.linked (.base (.aluRI32 op dst imm32))) ++ sfx
    let (env', w') := evalStoreWorldStmt [] (.binOp (aluOpToScalarBinOp op) dstSlot dstSlot rhsSlot) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs dst = env' dstSlot ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ w'.mem = w.mem ∧
      st'.pc = pfx.length + 7 := by
  intro code
  have hlen : (encodeSuperoptInst (.linked (.base (.aluRI32 op dst imm32)))).length = 7 := by
    cases op <;> cases dst <;> rfl
  have hdec := decodeSuperoptAt_embed pfx sfx (.linked (.base (.aluRI32 op dst imm32))) trivial
  simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte]
  refine ⟨stepBaseInst (.aluRI32 op dst imm32) st (pfx.length + 7), ?_, ?_, ?_, rfl, trivial, rfl⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec, hlen]; rfl
  · simp [stepBaseInst, hdst, hrhs, evalAluOp_eq_evalScalarBinOp]
  · intro r hne; simp [stepBaseInst, updateReg_ne _ _ hne]

/-- **Family A.3 — Compact 5–6 byte zero-extending `movImm32Z` (`mov r32, imm32`) refines `StoreWorldStmt.setConst`**. -/
theorem imm_mov32z_refines_sw
    (dst : Gpr) (imm32 : BitVec 32)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (dstSlot : Nat) :
    let code := pfx ++ encodeSuperoptInst (.linked (.base (.movImm32Z dst imm32))) ++ sfx
    let (env', _) := evalStoreWorldStmt [] (.setConst dstSlot (BitVec.zeroExtend 64 imm32)) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs dst = env' dstSlot ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem := by
  intro code
  have hdec := decodeSuperoptAt_embed pfx sfx (.linked (.base (.movImm32Z dst imm32))) trivial
  simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte]
  refine ⟨stepBaseInst (.movImm32Z dst imm32) st (pfx.length + (encodeSuperoptInst (.linked (.base (.movImm32Z dst imm32)))).length),
          ?_, ?_, ?_, rfl⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec]; rfl
  · simp [stepBaseInst]
  · intro r hne; simp [stepBaseInst, updateReg_ne _ _ hne]

/-- **Family A.4 — Compact 4-byte `shiftImm8` (`shl/shr r64, imm8`) refines `StoreWorldStmt.binOp` without clobbering `rcx`**. -/
theorem imm_shift_refines_sw
    (op : ShiftOp) (dst : Gpr) (shamt : UInt8) (hsh : shamt.toNat < 64)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (dstSlot shSlot : Nat)
    (hdst : st.regs dst = env dstSlot) (hrhs : env shSlot = BitVec.ofNat 64 shamt.toNat) :
    let code := pfx ++ encodeSuperoptInst (.linked (.base (.shiftImm8 op dst shamt))) ++ sfx
    let (env', _) := evalStoreWorldStmt [] (.binOp (shiftOpToScalarBinOp op) dstSlot dstSlot shSlot) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs dst = env' dstSlot ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧
      st'.pc = pfx.length + 4 := by
  intro code
  have hlen : (encodeSuperoptInst (.linked (.base (.shiftImm8 op dst shamt)))).length = 4 := by
    cases op <;> cases dst <;> rfl
  have hdec := decodeSuperoptAt_embed pfx sfx (.linked (.base (.shiftImm8 op dst shamt))) trivial
  simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte]
  refine ⟨stepBaseInst (.shiftImm8 op dst shamt) st (pfx.length + 4), ?_, ?_, ?_, rfl, rfl⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec, hlen]; rfl
  · simp only [stepBaseInst, updateReg_eq, hdst, hrhs, Nat.mod_eq_of_lt hsh]
    exact evalShiftOp_eq_evalScalarBinOp op (env dstSlot) shamt.toNat hsh
  · intro r hne; simp [stepBaseInst, updateReg_ne _ _ hne]

/-- **Family A.5 — Ultra-compact 3-byte `shiftOne` (`shl/shr r64, 1`) refines `StoreWorldStmt.binOp`**. -/
theorem imm_shiftOne_refines_sw
    (op : ShiftOp) (dst : Gpr)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (dstSlot shSlot : Nat)
    (hdst : st.regs dst = env dstSlot) (hrhs : env shSlot = 1#64) :
    let code := pfx ++ encodeSuperoptInst (.shiftOne op dst) ++ sfx
    let (env', _) := evalStoreWorldStmt [] (.binOp (shiftOpToScalarBinOp op) dstSlot dstSlot shSlot) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs dst = env' dstSlot ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧
      st'.pc = pfx.length + 3 := by
  intro code
  have hlen : (encodeSuperoptInst (.shiftOne op dst)).length = 3 := by
    cases op <;> cases dst <;> rfl
  have hdec := decodeSuperoptAt_embed pfx sfx (.shiftOne op dst) trivial
  simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte]
  refine ⟨{ st with regs := updateReg st.regs dst (evalShiftOp op (st.regs dst) 1),
                    flags := flagsOfTest (evalShiftOp op (st.regs dst) 1),
                    pc := pfx.length + 3, steps := st.steps + 1 }, ?_, ?_, ?_, rfl, rfl⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec, hlen]; simp [stepSuperoptInst, hnh]
  · simp only [updateReg_eq, hdst, hrhs]
    exact evalShiftOp_eq_evalScalarBinOp op (env dstSlot) 1 (by omega)
  · intro r hne; simp [updateReg_ne _ _ hne]

/-- **Family A.6 — Compact `cmpRI8` (`cmp r64, imm8`) sets exact architectural flags matching
all unsigned/signed comparisons against `BitVec.signExtend 64 imm8`**. -/
theorem imm_cmp_ri8_flags_sound
    (lhs : Gpr) (imm8 : BitVec 8)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length) :
    let code := pfx ++ encodeSuperoptInst (.linked (.base (.cmpRI8 lhs imm8))) ++ sfx
    ∃ st', stepSuperopt code st = some st' ∧
      st'.flags = flagsOfSub (st.regs lhs) (BitVec.signExtend 64 imm8) ∧
      st'.regs = st.regs ∧ st'.mem = st.mem ∧
      st'.pc = pfx.length + 4 := by
  intro code
  have hlen : (encodeSuperoptInst (.linked (.base (.cmpRI8 lhs imm8)))).length = 4 := by
    cases lhs <;> rfl
  have hdec := decodeSuperoptAt_embed pfx sfx (.linked (.base (.cmpRI8 lhs imm8))) trivial
  refine ⟨stepBaseInst (.cmpRI8 lhs imm8) st (pfx.length + 4), ?_, rfl, rfl, rfl, rfl⟩
  unfold stepSuperopt; rw [hnh, hpc, hdec, hlen]; rfl

/-- **Family A.7 — Direct `[base + 0/disp8/disp32]` memory load refines `StoreWorldStmt.load .ram`**
for ALL 4 widths (`u8, u16, u32, u64`), eliminating `movabs` + SIB register overhead! -/
theorem disp_load_refines_sw
    (mw : MemWidth) (dst base : Gpr) (disp : DispKind) (hwf : wfDispBase base disp)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (dstSlot baseSlot idxSlot : Nat)
    (hbase : st.regs base = env baseSlot) (hidx : env idxSlot = disp.toBV64)
    (hmem : st.mem = w.mem) :
    let code := pfx ++ encodeSuperoptInst (.loadMemDisp mw dst base disp) ++ sfx
    let (env', w') := evalStoreWorldStmt [] (.load .ram mw.toLoadWidth dstSlot baseSlot idxSlot) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs dst = env' dstSlot ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = w'.mem := by
  intro code
  have hdec := decodeSuperoptAt_embed pfx sfx (.loadMemDisp mw dst base disp) hwf
  simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte]
  refine ⟨{ st with
      regs := updateReg st.regs dst (readLoadWidth st.mem (st.regs base + disp.toBV64) mw.toLoadWidth),
      pc := pfx.length + (encodeSuperoptInst (.loadMemDisp mw dst base disp)).length,
      steps := st.steps + 1 }, ?_, ?_, ?_, hmem⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec]; simp [stepSuperoptInst, hnh]
  · simp [hbase, hidx, hmem]
  · intro r hne; simp [updateReg_ne _ _ hne]

/-- **Family A.8 — Direct `[base + 0/disp8/disp32]` memory store refines `StoreWorldStmt.store .ram`**
for ALL 4 widths (`u8, u16, u32, u64`) with exact frame preservation! -/
theorem disp_store_refines_sw
    (mw : MemWidth) (base src : Gpr) (disp : DispKind) (hwf : wfDispBase base disp)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (baseSlot idxSlot valSlot : Nat)
    (hbase : st.regs base = env baseSlot) (hidx : env idxSlot = disp.toBV64)
    (hval : st.regs src = env valSlot) (hmem : st.mem = w.mem) :
    let code := pfx ++ encodeSuperoptInst (.storeMemDisp mw base disp src) ++ sfx
    let (_, w') := evalStoreWorldStmt [] (.store .ram mw.toStoreWidth baseSlot idxSlot valSlot) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs = st.regs ∧
      st'.mem = w'.mem := by
  intro code
  have hdec := decodeSuperoptAt_embed pfx sfx (.storeMemDisp mw base disp src) hwf
  simp only [evalStoreWorldStmt]
  refine ⟨{ st with
      mem := writeStoreWidth st.mem (st.regs base + disp.toBV64) mw.toStoreWidth (st.regs src),
      pc := pfx.length + (encodeSuperoptInst (.storeMemDisp mw base disp src)).length,
      steps := st.steps + 1 }, ?_, rfl, ?_⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec]; simp [stepSuperoptInst, hnh]
  · simp [hbase, hidx, hval, hmem]

/-- **Family A.9 — 3-operand `lea dst, [base + disp]` refines `StoreWorldStmt.binOp .add`**
in a single instruction with zero register copy and zero flag clobber! -/
theorem lea_disp_refines_sw_add
    (dst base : Gpr) (disp : DispKind) (hwf : wfDispBase base disp)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (dstSlot baseSlot idxSlot : Nat)
    (hbase : st.regs base = env baseSlot) (hidx : env idxSlot = disp.toBV64) :
    let code := pfx ++ encodeSuperoptInst (.leaDisp dst base disp) ++ sfx
    let (env', _) := evalStoreWorldStmt [] (.binOp .add dstSlot baseSlot idxSlot) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs dst = env' dstSlot ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.flags = st.flags ∧ st'.mem = st.mem := by
  intro code
  have hdec := decodeSuperoptAt_embed pfx sfx (.leaDisp dst base disp) hwf
  simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, evalScalarBinOp]
  refine ⟨{ st with
      regs := updateReg st.regs dst (st.regs base + disp.toBV64),
      pc := pfx.length + (encodeSuperoptInst (.leaDisp dst base disp)).length,
      steps := st.steps + 1 }, ?_, ?_, ?_, rfl, rfl⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec]; simp [stepSuperoptInst, hnh]
  · simp [hbase, hidx]
  · intro r hne; simp [updateReg_ne _ _ hne]

/-- **Family A.10 — 3-operand `imul dst, src, imm8/imm32` refines `StoreWorldStmt.binOp .mul`**
(4–7 bytes vs 12–14 bytes `mov + mov imm + imul`, directly accelerating ML-KEM NTT Barrett/q muls!). -/
theorem imul_ri32_refines_sw
    (dst src : Gpr) (imm32 : BitVec 32)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (dstSlot srcSlot rhsSlot : Nat)
    (hsrc : st.regs src = env srcSlot) (hrhs : env rhsSlot = BitVec.signExtend 64 imm32) :
    let code := pfx ++ encodeSuperoptInst (.imulRRI32 dst src imm32) ++ sfx
    let (env', _) := evalStoreWorldStmt [] (.binOp .mul dstSlot srcSlot rhsSlot) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs dst = env' dstSlot ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ st'.pc = pfx.length + 7 := by
  intro code
  have hlen : (encodeSuperoptInst (.imulRRI32 dst src imm32)).length = 7 := by
    cases dst <;> cases src <;> rfl
  have hdec := decodeSuperoptAt_embed pfx sfx (.imulRRI32 dst src imm32) trivial
  simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, evalScalarBinOp]
  refine ⟨{ st with
      regs := updateReg st.regs dst (st.regs src * BitVec.signExtend 64 imm32),
      pc := pfx.length + 7, steps := st.steps + 1 }, ?_, ?_, ?_, rfl, rfl⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec, hlen]; simp [stepSuperoptInst, hnh]
  · simp [hsrc, hrhs]
  · intro r hne; simp [updateReg_ne _ _ hne]

/-- **Family A.11 — 2–3 byte `mov dst32, src32` refines `StoreWorldStmt.binOp .band` with `0xFFFFFFFF`**
(replacing 8-byte `mov ecx, 0xffffffff; and reg, rcx` in ChaCha20/Keccak/ML-KEM!). -/
theorem mov32zext_refines_sw_mask32
    (dst src : Gpr)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (env : SlotEnv) (w : World) (dstSlot srcSlot maskSlot : Nat)
    (hsrc : st.regs src = env srcSlot) (hmask : env maskSlot = 0xffffffff#64) :
    let code := pfx ++ encodeSuperoptInst (.mov32ZextRR dst src) ++ sfx
    let (env', _) := evalStoreWorldStmt [] (.binOp .band dstSlot srcSlot maskSlot) env w
    ∃ st', stepSuperopt code st = some st' ∧
      st'.regs dst = env' dstSlot ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem := by
  intro code
  have hdec := decodeSuperoptAt_embed pfx sfx (.mov32ZextRR dst src) trivial
  have hbv : ∀ x : BitVec 64, BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 x) = x &&& 0xffffffff#64 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, Nat.zero_add]
    have hm : (0xffffffff#64 : BitVec 64).getLsbD i = decide (i < 32) := by
      have : ∀ k : Fin 64, (0xffffffff#64 : BitVec 64).getLsbD k.val = decide (k.val < 32) := by decide
      exact this ⟨i, hi⟩
    rw [hm]
    by_cases h32 : i < 32 <;> simp [hi, h32]
  simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, evalScalarBinOp]
  refine ⟨{ st with
      regs := updateReg st.regs dst (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (st.regs src))),
      pc := pfx.length + (encodeSuperoptInst (.mov32ZextRR dst src)).length,
      steps := st.steps + 1 }, ?_, ?_, ?_, rfl⟩
  · unfold stepSuperopt; rw [hnh, hpc, hdec]; simp [stepSuperoptInst, hnh]
  · simp [hsrc, hmask, hbv]
  · intro r hne; simp [updateReg_ne _ _ hne]

/-! ============================================================================
    SECTION 5: Family B — Verified AVX2 256-Bit SIMD Vector Primitives &
               Vector-to-Scalar `StoreWorldStmt` Equivalence Theorems
    ============================================================================ -/

/-- No forward loop-carried RAW dependence between `dst` and `src` across a 32-byte vector span:
holds for ALL disjoint buffers (`rangesDisjoint dst 32 src 32`), ALL in-place updates (`dst = src`),
and ALL backward-overlapping buffers! -/
def NoForwardOverlap32 (dst src : BitVec 64) : Prop :=
  ∀ k j : Nat, k < j → j < 32 → dst + BitVec.ofNat 64 k ≠ src + BitVec.ofNat 64 j

theorem noForwardOverlap32_self (addr : BitVec 64) : NoForwardOverlap32 addr addr := by
  intro k j hkj hj
  exact addr_add_ne_of_lt (by omega) hj (by omega)

theorem noForwardOverlap32_of_disjoint {dst src : BitVec 64}
    (hdisj : X86_64RegAllocSem.rangesDisjoint dst 32 src 32) :
    NoForwardOverlap32 dst src := by
  intro k j hkj hj
  exact hdisj k j (by omega) hj

/-- Canonical 32-byte scalar XOR loop in `StoreWorldStmt`:
- slot 0: `dst`, slot 1: `src1`, slot 2: `src2`, slot 3: `count (= 32)`, slot 4: `iter`
- slot 5: `a`, slot 6: `b`, slot 7: `x`. -/
def scalarXor32Stmt : StoreWorldStmt :=
  .forLoop 3 4
    (.pair (.load .ram .u8 5 1 4)
      (.pair (.load .ram .u8 6 2 4)
        (.pair (.binOp .bxor 7 5 6)
               (.store .ram .u8 0 4 7))))

/-- Exact 5-instruction AVX2 256-bit machine-byte sequence for 32-byte XOR:
`vmovdqu ymm0, [src1 + disp]; vmovdqu ymm1, [src2 + disp]; vpxor ymm0, ymm0, ymm1;
 vmovdqu [dst + disp], ymm0; vzeroupper`. -/
def avx2Xor32Bytes (dstBase src1Base src2Base : Gpr) (disp : DispKind) : List UInt8 :=
  encodeSuperoptInst (.vmovdquLoad .ymm0 src1Base disp) ++
  encodeSuperoptInst (.vmovdquLoad .ymm1 src2Base disp) ++
  encodeSuperoptInst (.vpxor .ymm0 .ymm0 .ymm1) ++
  encodeSuperoptInst (.vmovdquStore dstBase disp .ymm0) ++
  encodeSuperoptInst .vzeroupper

private theorem scalarXor32_iter_mem
    (dst src1 src2 : BitVec 64)
    (hno1 : NoForwardOverlap32 dst src1) (hno2 : NoForwardOverlap32 dst src2)
    (m0 : Mem) (base : Nat) (k : Nat) (hbk : base + k ≤ 32) (env : SlotEnv)
    (he0 : env 0 = dst) (he1 : env 1 = src1) (he2 : env 2 = src2)
    (he4 : env 4 = BitVec.ofNat 64 base)
    (hm : m0 = writeYmm256Aux m0 dst (vpxorVal (readYmm256 m0 src1) (readYmm256 m0 src2)) 0) :
    ∀ (mCur : Mem),
      mCur = writeYmm256Aux m0 dst (vpxorVal (readYmm256 m0 src1) (readYmm256 m0 src2)) base →
      let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e1, w1) := evalStoreWorldStmt []
          (.pair (.load .ram .u8 5 1 4)
            (.pair (.load .ram .u8 6 2 4)
              (.pair (.binOp .bxor 7 5 6) (.store .ram .u8 0 4 7)))) e w0
        (updateSlot e1 4 (i + 1#64), w1)
      (evalSWForIter stepFn base k env { mem := mCur }).2.mem =
        writeYmm256Aux m0 dst (vpxorVal (readYmm256 m0 src1) (readYmm256 m0 src2)) (base + k) := by
  induction k generalizing base env with
  | zero =>
    intro mCur hCur; simp [evalSWForIter, hCur]
  | succ n ih =>
    intro mCur hCur
    unfold evalSWForIter
    dsimp only [evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth]
    have hupd : ∀ (s1 s2 : Nat) (e : SlotEnv) (v : BitVec 64), s1 ≠ s2 → updateSlot e s1 v s2 = e s2 := by
      intro s1 s2 e v hne; simp [updateSlot, beq_false_of_ne hne.symm]
    simp only [updateSlot, beq_self_eq_true, ↓reduceIte,
      show (1 == 5) = false by decide, show (2 == 5) = false by decide,
      show (4 == 5) = false by decide, show (5 == 6) = false by decide,
      show (0 == 7) = false by decide, show (0 == 6) = false by decide, show (0 == 5) = false by decide,
      show (4 == 7) = false by decide, show (4 == 6) = false by decide,
      Bool.false_eq_true, he0, he1, he2, he4]
    have hread1 : mCur (src1 + BitVec.ofNat 64 base) = m0 (src1 + BitVec.ofNat 64 base) := by
      rw [hCur]
      exact writeYmm256Aux_outside m0 dst _ base _ (fun j hj => (hno1 j base hj (by omega)).symm)
    have hread2 : mCur (src2 + BitVec.ofNat 64 base) = m0 (src2 + BitVec.ofNat 64 base) := by
      rw [hCur]
      exact writeYmm256Aux_outside m0 dst _ base _ (fun j hj => (hno2 j base hj (by omega)).symm)
    have hbyteEq :
        BitVec.extractLsb' 0 8
          (BitVec.zeroExtend 64 (readU8Bv mCur (src1 + BitVec.ofNat 64 base)) ^^^
           BitVec.zeroExtend 64 (readU8Bv mCur (src2 + BitVec.ofNat 64 base))) =
        getByte (vpxorVal (readYmm256 m0 src1) (readYmm256 m0 src2)) base := by
      rw [getByte_vpxor, getByte_readYmm256 m0 src1 base (by omega),
          getByte_readYmm256 m0 src2 base (by omega)]
      simp only [readU8Bv, hread1, hread2]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [hb, show b < 64 by omega]
    rw [hbyteEq, hCur]
    have hstepMem :
        writeU8Bv (writeYmm256Aux m0 dst (vpxorVal (readYmm256 m0 src1) (readYmm256 m0 src2)) base)
          (dst + BitVec.ofNat 64 base)
          (getByte (vpxorVal (readYmm256 m0 src1) (readYmm256 m0 src2)) base) =
        writeYmm256Aux m0 dst (vpxorVal (readYmm256 m0 src1) (readYmm256 m0 src2)) (base + 1) := rfl
    rw [hstepMem]
    have hnext4 : BitVec.ofNat 64 base + 1#64 = BitVec.ofNat 64 (base + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show base < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show base + 1 < 2 ^ 64 by omega)]
    rw [show base + (n + 1) = base + 1 + n by omega]
    exact ih (base + 1) (by omega) _
      (by simp [updateSlot, he0]) (by simp [updateSlot, he1]) (by simp [updateSlot, he2])
      (by simp [updateSlot, hnext4]) _ rfl

/-- **Flagship AVX2 Vector-to-Scalar Equivalence Theorem 1 (`simd_xor32_bytes_eq_scalar_loop`)**:
Decoding and executing the exact 5-instruction AVX2 machine-byte sequence
(`vmovdqu` load × 2 + `vpxor` + `vmovdqu` store + `vzeroupper`) produces bit-for-bit identical
memory across ALL `2^64` addresses as the 32-iteration scalar byte-by-byte XOR `StoreWorldStmt`
loop, preserves ALL 16 GPRs, clears upper 128 bits of ALL 16 YMM registers, and preserves
`memFramePreserved` on authorized writable ranges! -/
theorem simd_xor32_bytes_eq_scalar_loop
    (dstBase src1Base src2Base : Gpr) (disp : DispKind)
    (hwfD : wfDispBase dstBase disp) (hwf1 : wfDispBase src1Base disp) (hwf2 : wfDispBase src2Base disp)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (hno1 : NoForwardOverlap32 (st.regs dstBase + disp.toBV64) (st.regs src1Base + disp.toBV64))
    (hno2 : NoForwardOverlap32 (st.regs dstBase + disp.toBV64) (st.regs src2Base + disp.toBV64)) :
    let code := pfx ++ avx2Xor32Bytes dstBase src1Base src2Base disp ++ sfx
    let dst  := st.regs dstBase  + disp.toBV64
    let src1 := st.regs src1Base + disp.toBV64
    let src2 := st.regs src2Base + disp.toBV64
    let wScalar := (evalStoreWorldStmt [] scalarXor32Stmt (initSlotEnv dst src1 src2 32#64) { mem := st.mem }).2
    ∃ st', execSuperopt code 5 st = some st' ∧
      (∀ addr : BitVec 64, st'.mem addr = wScalar.mem addr) ∧
      st'.regs = st.regs ∧
      st'.halted = false ∧
      st'.pc = pfx.length + (avx2Xor32Bytes dstBase src1Base src2Base disp).length ∧
      (∀ r bit, bit < 256 → (st'.ymms r).getLsbD bit = if bit < 128 then (st'.ymms r).getLsbD bit else false) ∧
      (∀ writable, inAnyRangeSpanB dst 32 writable = true → memFramePreserved st.mem st'.mem writable) := by
  intro code dst src1 src2
  let i1 := SuperoptInst.vmovdquLoad .ymm0 src1Base disp
  let i2 := SuperoptInst.vmovdquLoad .ymm1 src2Base disp
  let i3 := SuperoptInst.vpxor .ymm0 .ymm0 .ymm1
  let i4 := SuperoptInst.vmovdquStore dstBase disp .ymm0
  let i5 := SuperoptInst.vzeroupper
  let b1 := encodeSuperoptInst i1
  let b2 := encodeSuperoptInst i2
  let b3 := encodeSuperoptInst i3
  let b4 := encodeSuperoptInst i4
  let b5 := encodeSuperoptInst i5
  have hcode1 : code = pfx ++ b1 ++ (b2 ++ b3 ++ b4 ++ b5 ++ sfx) := by
    simp [code, avx2Xor32Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hcode2 : code = (pfx ++ b1) ++ b2 ++ (b3 ++ b4 ++ b5 ++ sfx) := by
    simp [code, avx2Xor32Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hcode3 : code = (pfx ++ b1 ++ b2) ++ b3 ++ (b4 ++ b5 ++ sfx) := by
    simp [code, avx2Xor32Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hcode4 : code = (pfx ++ b1 ++ b2 ++ b3) ++ b4 ++ (b5 ++ sfx) := by
    simp [code, avx2Xor32Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hcode5 : code = (pfx ++ b1 ++ b2 ++ b3 ++ b4) ++ b5 ++ sfx := by
    simp [code, avx2Xor32Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hd1 : decodeSuperoptAt code pfx.length = some (i1, pfx.length + b1.length) := by
    rw [hcode1]; exact decodeSuperoptAt_embed pfx _ i1 hwf1
  have hd2 : decodeSuperoptAt code (pfx.length + b1.length) =
      some (i2, pfx.length + b1.length + b2.length) := by
    rw [hcode2, ← List.length_append]; exact decodeSuperoptAt_embed (pfx ++ b1) _ i2 hwf2
  have hd3 : decodeSuperoptAt code (pfx.length + b1.length + b2.length) =
      some (i3, pfx.length + b1.length + b2.length + b3.length) := by
    rw [hcode3, ← List.length_append, ← List.length_append]
    exact decodeSuperoptAt_embed (pfx ++ b1 ++ b2) _ i3 trivial
  have hd4 : decodeSuperoptAt code (pfx.length + b1.length + b2.length + b3.length) =
      some (i4, pfx.length + b1.length + b2.length + b3.length + b4.length) := by
    rw [hcode4, ← List.length_append, ← List.length_append, ← List.length_append]
    exact decodeSuperoptAt_embed (pfx ++ b1 ++ b2 ++ b3) _ i4 hwfD
  have hd5 : decodeSuperoptAt code (pfx.length + b1.length + b2.length + b3.length + b4.length) =
      some (i5, pfx.length + b1.length + b2.length + b3.length + b4.length + b5.length) := by
    rw [hcode5, ← List.length_append, ← List.length_append, ← List.length_append, ← List.length_append]
    exact decodeSuperoptAt_embed (pfx ++ b1 ++ b2 ++ b3 ++ b4) _ i5 trivial
  let v0 := readYmm256 st.mem src1
  let v1 := readYmm256 st.mem src2
  let vx := vpxorVal v0 v1
  let ymms1 := updateYmm st.ymms .ymm0 v0
  let ymms2 := updateYmm ymms1 .ymm1 v1
  let ymms3 := updateYmm ymms2 .ymm0 vx
  let stFinal : SuperoptState :=
    { regs := st.regs
      ymms := vzeroupperFile ymms3
      flags := st.flags
      mem := writeYmm256 st.mem dst vx
      pc := pfx.length + b1.length + b2.length + b3.length + b4.length + b5.length
      halted := st.halted
      steps := st.steps + 5 }
  have hexec : execSuperopt code 5 st = some stFinal := by
    let st1 : SuperoptState :=
      { st with ymms := ymms1, pc := pfx.length + b1.length, steps := st.steps + 1 }
    let st2 : SuperoptState :=
      { st1 with ymms := ymms2, pc := pfx.length + b1.length + b2.length, steps := st.steps + 2 }
    let st3 : SuperoptState :=
      { st2 with ymms := ymms3, pc := pfx.length + b1.length + b2.length + b3.length, steps := st.steps + 3 }
    let st4 : SuperoptState :=
      { st3 with mem := writeYmm256 st.mem dst vx,
                 pc := pfx.length + b1.length + b2.length + b3.length + b4.length, steps := st.steps + 4 }
    have hs1 : stepSuperopt code st = some st1 := by
      unfold stepSuperopt; rw [hnh, hpc, hd1]; simp [stepSuperoptInst, i1, st1, ymms1, v0, src1, hnh]
    have hs2 : stepSuperopt code st1 = some st2 := by
      unfold stepSuperopt; rw [show st1.halted = false from hnh, show st1.pc = pfx.length + b1.length from rfl, hd2]
      simp [stepSuperoptInst, i2, st2, st1, ymms2, v1, src2, hnh]
    have hs3 : stepSuperopt code st2 = some st3 := by
      unfold stepSuperopt; rw [show st2.halted = false from hnh, show st2.pc = pfx.length + b1.length + b2.length from rfl, hd3]
      simp [stepSuperoptInst, i3, st3, st2, st1, ymms3, ymms2, ymms1, vx, hnh,
        updateYmm_ne _ _ (by decide : YmmReg.ymm0 ≠ .ymm1)]
    have hs4 : stepSuperopt code st3 = some st4 := by
      unfold stepSuperopt; rw [show st3.halted = false from hnh, show st3.pc = pfx.length + b1.length + b2.length + b3.length from rfl, hd4]
      simp [stepSuperoptInst, i4, st4, st3, st2, st1, ymms3, dst, hnh]
    have hs5 : stepSuperopt code st4 = some stFinal := by
      unfold stepSuperopt; rw [show st4.halted = false from hnh, show st4.pc = pfx.length + b1.length + b2.length + b3.length + b4.length from rfl, hd5]
      simp [stepSuperoptInst, i5, stFinal, st4, st3, st2, st1, hnh]
    rw [execSuperopt_step code 4 st st1 hnh hs1,
        execSuperopt_step code 3 st1 st2 hnh hs2,
        execSuperopt_step code 2 st2 st3 hnh hs3,
        execSuperopt_step code 1 st3 st4 hnh hs4,
        execSuperopt_step code 0 st4 stFinal hnh hs5]
    rfl
  have hscalar : (evalStoreWorldStmt [] scalarXor32Stmt (initSlotEnv dst src1 src2 32#64) { mem := st.mem }).2.mem =
      writeYmm256 st.mem dst vx := by
    unfold scalarXor32Stmt evalStoreWorldStmt
    have h32 : (initSlotEnv dst src1 src2 32#64 3).toNat = 32 := rfl
    rw [h32]
    exact scalarXor32_iter_mem dst src1 src2 hno1 hno2 st.mem 0 32 (by omega)
      (updateSlot (initSlotEnv dst src1 src2 32#64) 4 0#64)
      (by rfl) (by rfl) (by rfl) (by rfl) rfl st.mem rfl
  refine ⟨stFinal, hexec, ?_, rfl, hnh, ?_, ?_, ?_⟩
  · intro addr
    change writeYmm256 st.mem dst vx addr =
      (evalStoreWorldStmt [] scalarXor32Stmt (initSlotEnv dst src1 src2 32#64) { mem := st.mem }).2.mem addr
    rw [hscalar]
  · simp [stFinal, avx2Xor32Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.length_append]
    omega
  · intro r bit hbit
    have hvz := vzeroupper_clears_upper128 ymms3 r bit hbit
    simp only [stFinal, hvz]
    by_cases h128 : bit < 128 <;> simp [h128]
  · intro writable hauth
    exact writeYmm256_preserves_frame st.mem dst vx writable hauth

/-- Canonical 8×u32 lane-addition loop in `StoreWorldStmt` (exact model of ChaCha20 state finalization!):
- slot 0: `dst`, slot 1: `src1`, slot 2: `src2`, slot 3: `count (= 8)`, slot 4: `iter`
- slot 5: `const 2`, slot 6: `const 0xFFFFFFFF`
- slot 7: `off = i << 2`, slot 8: `a`, slot 9: `b`, slot 10: `sum`, slot 11: `masked`. -/
def scalarAdd32x8Stmt : StoreWorldStmt :=
  .pair (.setConst 5 2#64)
    (.pair (.setConst 6 0xffffffff#64)
      (.forLoop 3 4
        (.pair (.binOp .shl 7 4 5)
          (.pair (.load .ram .u32 8 1 7)
            (.pair (.load .ram .u32 9 2 7)
              (.pair (.binOp .add 10 8 9)
                (.pair (.binOp .band 11 10 6)
                       (.store .ram .u32 0 7 11))))))))

/-- Exact 5-instruction AVX2 256-bit machine-byte sequence for 8×u32 lane addition:
`vmovdqu ymm0, [src1 + disp]; vmovdqu ymm1, [src2 + disp]; vpaddd ymm0, ymm0, ymm1;
 vmovdqu [dst + disp], ymm0; vzeroupper`. -/
def avx2Add32x8Bytes (dstBase src1Base src2Base : Gpr) (disp : DispKind) : List UInt8 :=
  encodeSuperoptInst (.vmovdquLoad .ymm0 src1Base disp) ++
  encodeSuperoptInst (.vmovdquLoad .ymm1 src2Base disp) ++
  encodeSuperoptInst (.vpaddd .ymm0 .ymm0 .ymm1) ++
  encodeSuperoptInst (.vmovdquStore dstBase disp .ymm0) ++
  encodeSuperoptInst .vzeroupper

private theorem writeU32_eq_four_bytes (m : Mem) (addr : BitVec 64) (v : Ymm) (i : Nat) (hi : i < 8) :
    writeU32 (writeYmm256Aux m addr v (4 * i)) (addr + BitVec.ofNat 64 (4 * i)) (getDword v i) =
      writeYmm256Aux m addr v (4 * (i + 1)) := by
  have hadd : ∀ c : Nat, c < 4 →
      addr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 c =
      addr + BitVec.ofNat 64 (4 * i + c) := by
    intro c hc
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show 4 * i < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 4 * i + c < 2 ^ 64 by omega)]
  have hex : ∀ c : Nat, c < 4 →
      BitVec.extractLsb' (8 * c) 8 (getDword v i) = getByte v (4 * i + c) := by
    intro c hc
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [getDword, getByte, BitVec.getLsbD_extractLsb', hb,
      show 8 * c + b < 32 by omega, show 32 * i + (8 * c + b) = 8 * (4 * i + c) + b by omega,
      decide_true, Bool.true_and]
  have h4 : 4 * (i + 1) = ((((4 * i) + 1) + 1) + 1) + 1 := by omega
  rw [h4]
  simp only [writeU32, writeYmm256Aux]
  have he0 := hex 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at he0
  have he1 := hex 1 (by omega)
  have he2 := hex 2 (by omega)
  have he3 := hex 3 (by omega)
  rw [he0, he1, he2, he3, hadd 1 (by omega), hadd 2 (by omega), hadd 3 (by omega)]

private theorem add32_mask_eq_bv32 (a b : BitVec 32) :
    BitVec.extractLsb' 0 32 ((BitVec.zeroExtend 64 a + BitVec.zeroExtend 64 b) &&& 0xffffffff#64) =
      a + b := by
  apply BitVec.eq_of_toNat_eq
  have hmask : ∀ x : BitVec 64, BitVec.extractLsb' 0 32 (x &&& 0xffffffff#64) = BitVec.extractLsb' 0 32 x := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, Nat.zero_add]
    have hm : (0xffffffff#64 : BitVec 64).getLsbD i = decide (i < 32) := by
      have : ∀ k : Fin 64, (0xffffffff#64 : BitVec 64).getLsbD k.val = decide (k.val < 32) := by decide
      exact this ⟨i, by omega⟩
    simp [hi, hm]
  have hex32 : ∀ x : BitVec 64, (BitVec.extractLsb' 0 32 x).toNat = x.toNat % 2 ^ 32 := by
    intro x
    have hsw : BitVec.extractLsb' 0 32 x = BitVec.setWidth 32 x := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]
    rw [hsw, BitVec.toNat_setWidth]
  rw [hmask, hex32, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2 ^ 64 by omega)]

private theorem updateSlot_eq (e : SlotEnv) (k : Nat) (v : BitVec 64) :
    updateSlot e k v k = v := by simp [updateSlot]

private theorem updateSlot_ne (e : SlotEnv) (k j : Nat) (v : BitVec 64) (h : (j == k) = false) :
    updateSlot e k v j = e j := by simp [updateSlot, h]

private theorem scalarAdd32x8_iter_mem
    (dst src1 src2 : BitVec 64)
    (hno1 : NoForwardOverlap32 dst src1) (hno2 : NoForwardOverlap32 dst src2)
    (m0 : Mem) (base : Nat) (k : Nat) (hbk : base + k ≤ 8) (env : SlotEnv)
    (he0 : env 0 = dst) (he1 : env 1 = src1) (he2 : env 2 = src2)
    (he4 : env 4 = BitVec.ofNat 64 base)
    (he5 : env 5 = 2#64) (he6 : env 6 = 0xffffffff#64) :
    ∀ (mCur : Mem),
      mCur = writeYmm256Aux m0 dst (vpadddVal (readYmm256 m0 src1) (readYmm256 m0 src2)) (4 * base) →
      let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e1, w1) := evalStoreWorldStmt []
          (.pair (.binOp .shl 7 4 5)
            (.pair (.load .ram .u32 8 1 7)
              (.pair (.load .ram .u32 9 2 7)
                (.pair (.binOp .add 10 8 9)
                  (.pair (.binOp .band 11 10 6) (.store .ram .u32 0 7 11)))))) e w0
        (updateSlot e1 4 (i + 1#64), w1)
      (evalSWForIter stepFn base k env { mem := mCur }).2.mem =
        writeYmm256Aux m0 dst (vpadddVal (readYmm256 m0 src1) (readYmm256 m0 src2)) (4 * (base + k)) := by
  induction k generalizing base env with
  | zero =>
    intro mCur hCur; simp [evalSWForIter, hCur]
  | succ n ih =>
    intro mCur hCur
    unfold evalSWForIter
    dsimp only [evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth]
    simp only [updateSlot, beq_self_eq_true, ↓reduceIte,
      show (1 == 7) = false by decide, show (2 == 7) = false by decide, show (2 == 8) = false by decide,
      show (7 == 8) = false by decide, show (8 == 9) = false by decide, show (6 == 10) = false by decide,
      show (6 == 9) = false by decide, show (6 == 8) = false by decide, show (6 == 7) = false by decide,
      show (0 == 11) = false by decide, show (0 == 10) = false by decide, show (0 == 9) = false by decide,
      show (0 == 8) = false by decide, show (0 == 7) = false by decide,
      show (7 == 11) = false by decide, show (7 == 10) = false by decide, show (7 == 9) = false by decide,
      Bool.false_eq_true, he0, he1, he2, he4, he5, he6]
    have hshl : BitVec.ofNat 64 base <<< ((2#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (4 * base) := by
      apply BitVec.eq_of_toNat_eq
      have h2 : (2#64 : BitVec 64).toNat % 64 = 2 := rfl
      rw [h2, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show base < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 4 * base < 2 ^ 64 by omega)]
      omega
    rw [hshl]
    have hreadU32Eq : ∀ (src : BitVec 64), NoForwardOverlap32 dst src →
        readU32 mCur (src + BitVec.ofNat 64 (4 * base)) = readU32 m0 (src + BitVec.ofNat 64 (4 * base)) := by
      intro src hno
      have hb : ∀ c : Nat, c < 4 →
          mCur (src + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 c) =
          m0 (src + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 c) := by
        intro c hc
        have ha : src + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 c =
            src + BitVec.ofNat 64 (4 * base + c) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show 4 * base < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show 4 * base + c < 2 ^ 64 by omega)]
        rw [ha, hCur]
        exact writeYmm256Aux_outside m0 dst _ (4 * base) _ (fun j hj => (hno j (4 * base + c) (by omega) (by omega)).symm)
      have hb0 : mCur (src + BitVec.ofNat 64 (4 * base)) = m0 (src + BitVec.ofNat 64 (4 * base)) := by
        simpa [BitVec.add_zero] using hb 0 (by omega)
      unfold readU32
      rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    rw [hreadU32Eq src1 hno1, hreadU32Eq src2 hno2, add32_mask_eq_bv32,
        ← getDword_readYmm256 m0 src1 base (by omega),
        ← getDword_readYmm256 m0 src2 base (by omega),
        ← getDword_vpaddd (readYmm256 m0 src1) (readYmm256 m0 src2) base (by omega),
        hCur, writeU32_eq_four_bytes m0 dst _ base (by omega)]
    have hnext4 : BitVec.ofNat 64 base + 1#64 = BitVec.ofNat 64 (base + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show base < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show base + 1 < 2 ^ 64 by omega)]
    rw [show base + (n + 1) = base + 1 + n by omega]
    refine ih (base + 1) (by omega) _ ?_ ?_ ?_ ?_ ?_ ?_ _ rfl
    · repeat rw [updateSlot_ne _ _ _ _ (by decide)]
      exact he0
    · repeat rw [updateSlot_ne _ _ _ _ (by decide)]
      exact he1
    · repeat rw [updateSlot_ne _ _ _ _ (by decide)]
      exact he2
    · rw [updateSlot_eq]; exact hnext4
    · repeat rw [updateSlot_ne _ _ _ _ (by decide)]
      exact he5
    · repeat rw [updateSlot_ne _ _ _ _ (by decide)]
      exact he6

/-- **Flagship AVX2 Vector-to-Scalar Equivalence Theorem 2 (`simd_add32_8x_eq_scalar_lanes`)**:
Decoding and executing the exact 5-instruction AVX2 machine-byte sequence
(`vmovdqu` load × 2 + `vpaddd` + `vmovdqu` store + `vzeroupper`) produces bit-for-bit identical
memory across ALL `2^64` addresses as the 8-iteration scalar 32-bit lane-addition `StoreWorldStmt`
loop, preserves ALL 16 GPRs, clears upper 128 bits of ALL 16 YMM registers, and preserves
`memFramePreserved` on authorized writable ranges! -/
theorem simd_add32_8x_eq_scalar_lanes
    (dstBase src1Base src2Base : Gpr) (disp : DispKind)
    (hwfD : wfDispBase dstBase disp) (hwf1 : wfDispBase src1Base disp) (hwf2 : wfDispBase src2Base disp)
    (pfx sfx : List UInt8) (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pfx.length)
    (hno1 : NoForwardOverlap32 (st.regs dstBase + disp.toBV64) (st.regs src1Base + disp.toBV64))
    (hno2 : NoForwardOverlap32 (st.regs dstBase + disp.toBV64) (st.regs src2Base + disp.toBV64)) :
    let code := pfx ++ avx2Add32x8Bytes dstBase src1Base src2Base disp ++ sfx
    let dst  := st.regs dstBase  + disp.toBV64
    let src1 := st.regs src1Base + disp.toBV64
    let src2 := st.regs src2Base + disp.toBV64
    let wScalar := (evalStoreWorldStmt [] scalarAdd32x8Stmt (initSlotEnv dst src1 src2 8#64) { mem := st.mem }).2
    ∃ st', execSuperopt code 5 st = some st' ∧
      (∀ addr : BitVec 64, st'.mem addr = wScalar.mem addr) ∧
      st'.regs = st.regs ∧
      st'.halted = false ∧
      st'.pc = pfx.length + (avx2Add32x8Bytes dstBase src1Base src2Base disp).length ∧
      (∀ r bit, bit < 256 → (st'.ymms r).getLsbD bit = if bit < 128 then (st'.ymms r).getLsbD bit else false) ∧
      (∀ writable, inAnyRangeSpanB dst 32 writable = true → memFramePreserved st.mem st'.mem writable) := by
  intro code dst src1 src2
  let i1 := SuperoptInst.vmovdquLoad .ymm0 src1Base disp
  let i2 := SuperoptInst.vmovdquLoad .ymm1 src2Base disp
  let i3 := SuperoptInst.vpaddd .ymm0 .ymm0 .ymm1
  let i4 := SuperoptInst.vmovdquStore dstBase disp .ymm0
  let i5 := SuperoptInst.vzeroupper
  let b1 := encodeSuperoptInst i1
  let b2 := encodeSuperoptInst i2
  let b3 := encodeSuperoptInst i3
  let b4 := encodeSuperoptInst i4
  let b5 := encodeSuperoptInst i5
  have hcode1 : code = pfx ++ b1 ++ (b2 ++ b3 ++ b4 ++ b5 ++ sfx) := by
    simp [code, avx2Add32x8Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hcode2 : code = (pfx ++ b1) ++ b2 ++ (b3 ++ b4 ++ b5 ++ sfx) := by
    simp [code, avx2Add32x8Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hcode3 : code = (pfx ++ b1 ++ b2) ++ b3 ++ (b4 ++ b5 ++ sfx) := by
    simp [code, avx2Add32x8Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hcode4 : code = (pfx ++ b1 ++ b2 ++ b3) ++ b4 ++ (b5 ++ sfx) := by
    simp [code, avx2Add32x8Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hcode5 : code = (pfx ++ b1 ++ b2 ++ b3 ++ b4) ++ b5 ++ sfx := by
    simp [code, avx2Add32x8Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.append_assoc]
  have hd1 : decodeSuperoptAt code pfx.length = some (i1, pfx.length + b1.length) := by
    rw [hcode1]; exact decodeSuperoptAt_embed pfx _ i1 hwf1
  have hd2 : decodeSuperoptAt code (pfx.length + b1.length) =
      some (i2, pfx.length + b1.length + b2.length) := by
    rw [hcode2, ← List.length_append]; exact decodeSuperoptAt_embed (pfx ++ b1) _ i2 hwf2
  have hd3 : decodeSuperoptAt code (pfx.length + b1.length + b2.length) =
      some (i3, pfx.length + b1.length + b2.length + b3.length) := by
    rw [hcode3, ← List.length_append, ← List.length_append]
    exact decodeSuperoptAt_embed (pfx ++ b1 ++ b2) _ i3 trivial
  have hd4 : decodeSuperoptAt code (pfx.length + b1.length + b2.length + b3.length) =
      some (i4, pfx.length + b1.length + b2.length + b3.length + b4.length) := by
    rw [hcode4, ← List.length_append, ← List.length_append, ← List.length_append]
    exact decodeSuperoptAt_embed (pfx ++ b1 ++ b2 ++ b3) _ i4 hwfD
  have hd5 : decodeSuperoptAt code (pfx.length + b1.length + b2.length + b3.length + b4.length) =
      some (i5, pfx.length + b1.length + b2.length + b3.length + b4.length + b5.length) := by
    rw [hcode5, ← List.length_append, ← List.length_append, ← List.length_append, ← List.length_append]
    exact decodeSuperoptAt_embed (pfx ++ b1 ++ b2 ++ b3 ++ b4) _ i5 trivial
  let v0 := readYmm256 st.mem src1
  let v1 := readYmm256 st.mem src2
  let va := vpadddVal v0 v1
  let ymms1 := updateYmm st.ymms .ymm0 v0
  let ymms2 := updateYmm ymms1 .ymm1 v1
  let ymms3 := updateYmm ymms2 .ymm0 va
  let stFinal : SuperoptState :=
    { regs := st.regs
      ymms := vzeroupperFile ymms3
      flags := st.flags
      mem := writeYmm256 st.mem dst va
      pc := pfx.length + b1.length + b2.length + b3.length + b4.length + b5.length
      halted := st.halted
      steps := st.steps + 5 }
  have hexec : execSuperopt code 5 st = some stFinal := by
    let st1 : SuperoptState :=
      { st with ymms := ymms1, pc := pfx.length + b1.length, steps := st.steps + 1 }
    let st2 : SuperoptState :=
      { st1 with ymms := ymms2, pc := pfx.length + b1.length + b2.length, steps := st.steps + 2 }
    let st3 : SuperoptState :=
      { st2 with ymms := ymms3, pc := pfx.length + b1.length + b2.length + b3.length, steps := st.steps + 3 }
    let st4 : SuperoptState :=
      { st3 with mem := writeYmm256 st.mem dst va,
                 pc := pfx.length + b1.length + b2.length + b3.length + b4.length, steps := st.steps + 4 }
    have hs1 : stepSuperopt code st = some st1 := by
      unfold stepSuperopt; rw [hnh, hpc, hd1]; simp [stepSuperoptInst, i1, st1, ymms1, v0, src1, hnh]
    have hs2 : stepSuperopt code st1 = some st2 := by
      unfold stepSuperopt; rw [show st1.halted = false from hnh, show st1.pc = pfx.length + b1.length from rfl, hd2]
      simp [stepSuperoptInst, i2, st2, st1, ymms2, v1, src2, hnh]
    have hs3 : stepSuperopt code st2 = some st3 := by
      unfold stepSuperopt; rw [show st2.halted = false from hnh, show st2.pc = pfx.length + b1.length + b2.length from rfl, hd3]
      simp [stepSuperoptInst, i3, st3, st2, st1, ymms3, ymms2, ymms1, va, hnh,
        updateYmm_ne _ _ (by decide : YmmReg.ymm0 ≠ .ymm1)]
    have hs4 : stepSuperopt code st3 = some st4 := by
      unfold stepSuperopt; rw [show st3.halted = false from hnh, show st3.pc = pfx.length + b1.length + b2.length + b3.length from rfl, hd4]
      simp [stepSuperoptInst, i4, st4, st3, st2, st1, ymms3, dst, hnh]
    have hs5 : stepSuperopt code st4 = some stFinal := by
      unfold stepSuperopt; rw [show st4.halted = false from hnh, show st4.pc = pfx.length + b1.length + b2.length + b3.length + b4.length from rfl, hd5]
      simp [stepSuperoptInst, i5, stFinal, st4, st3, st2, st1, hnh]
    rw [execSuperopt_step code 4 st st1 hnh hs1,
        execSuperopt_step code 3 st1 st2 hnh hs2,
        execSuperopt_step code 2 st2 st3 hnh hs3,
        execSuperopt_step code 1 st3 st4 hnh hs4,
        execSuperopt_step code 0 st4 stFinal hnh hs5]
    rfl
  have hscalar : (evalStoreWorldStmt [] scalarAdd32x8Stmt (initSlotEnv dst src1 src2 8#64) { mem := st.mem }).2.mem =
      writeYmm256 st.mem dst va := by
    have hstep :
        evalStoreWorldStmt [] scalarAdd32x8Stmt (initSlotEnv dst src1 src2 8#64) { mem := st.mem } =
        evalStoreWorldStmt []
          (.forLoop 3 4
            (.pair (.binOp .shl 7 4 5)
              (.pair (.load .ram .u32 8 1 7)
                (.pair (.load .ram .u32 9 2 7)
                  (.pair (.binOp .add 10 8 9)
                    (.pair (.binOp .band 11 10 6) (.store .ram .u32 0 7 11)))))))
          (updateSlot (updateSlot (initSlotEnv dst src1 src2 8#64) 5 2#64) 6 0xffffffff#64)
          { mem := st.mem } := rfl
    rw [hstep]
    unfold evalStoreWorldStmt
    have h8 : (updateSlot (updateSlot (initSlotEnv dst src1 src2 8#64) 5 2#64) 6 0xffffffff#64 3).toNat = 8 := rfl
    rw [h8]
    exact scalarAdd32x8_iter_mem dst src1 src2 hno1 hno2 st.mem 0 8 (by omega)
      (updateSlot (updateSlot (updateSlot (initSlotEnv dst src1 src2 8#64) 5 2#64) 6 0xffffffff#64) 4 0#64)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) st.mem rfl
  refine ⟨stFinal, hexec, ?_, rfl, hnh, ?_, ?_, ?_⟩
  · intro addr
    change writeYmm256 st.mem dst va addr =
      (evalStoreWorldStmt [] scalarAdd32x8Stmt (initSlotEnv dst src1 src2 8#64) { mem := st.mem }).2.mem addr
    rw [hscalar]
  · simp [stFinal, avx2Add32x8Bytes, b1, b2, b3, b4, b5, i1, i2, i3, i4, i5, List.length_append]
    omega
  · intro r bit hbit
    have hvz := vzeroupper_clears_upper128 ymms3 r bit hbit
    simp only [stFinal, hvz]
    by_cases h128 : bit < 128 <;> simp [h128]
  · intro writable hauth
    exact writeYmm256_preserves_frame st.mem dst va writable hauth

/-- Concrete standalone 20-byte System V AMD64 AVX2 32-byte XOR kernel (`rdi=dst, rsi=src1, rdx=src2`):
`C5 FE 6F 06` (`vmovdqu ymm0, [rsi]`) | `C5 FE 6F 0A` (`vmovdqu ymm1, [rdx]`) |
`C5 FD EF C1` (`vpxor ymm0, ymm0, ymm1`) | `C5 FE 7F 07` (`vmovdqu [rdi], ymm0`) |
`C5 F8 77` (`vzeroupper`) | `C3` (`ret`). -/
def avx2Xor32KernelBytes : List UInt8 :=
  [ 0xc5, 0xfe, 0x6f, 0x06,
    0xc5, 0xfe, 0x6f, 0x0a,
    0xc5, 0xfd, 0xef, 0xc1,
    0xc5, 0xfe, 0x7f, 0x07,
    0xc5, 0xf8, 0x77,
    0xc3 ]

/-- Concrete standalone 20-byte System V AMD64 AVX2 8×u32 ADD kernel (`rdi=dst, rsi=src1, rdx=src2`). -/
def avx2Add32x8KernelBytes : List UInt8 :=
  [ 0xc5, 0xfe, 0x6f, 0x06,
    0xc5, 0xfe, 0x6f, 0x0a,
    0xc5, 0xfd, 0xfe, 0xc1,
    0xc5, 0xfe, 0x7f, 0x07,
    0xc5, 0xf8, 0x77,
    0xc3 ]

theorem avx2Xor32KernelBytes_eq_encoded :
    avx2Xor32KernelBytes = avx2Xor32Bytes .rdi .rsi .rdx .zero ++ [0xc3] := rfl

theorem avx2Add32x8KernelBytes_eq_encoded :
    avx2Add32x8KernelBytes = avx2Add32x8Bytes .rdi .rsi .rdx .zero ++ [0xc3] := rfl

/-- End-to-end concrete theorem on the exact 20 raw machine bytes `avx2Xor32KernelBytes`! -/
theorem avx2Xor32Kernel_end_to_end_sound
    (st : SuperoptState) (hnh : st.halted = false) (hpc : st.pc = 0)
    (hno1 : NoForwardOverlap32 (st.regs .rdi) (st.regs .rsi))
    (hno2 : NoForwardOverlap32 (st.regs .rdi) (st.regs .rdx)) :
    let wScalar := (evalStoreWorldStmt [] scalarXor32Stmt
      (initSlotEnv (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) 32#64) { mem := st.mem }).2
    ∃ st', execSuperopt avx2Xor32KernelBytes 6 st = some st' ∧
      st'.halted = true ∧
      (∀ addr : BitVec 64, st'.mem addr = wScalar.mem addr) ∧
      (∀ r : Gpr, r.isCalleeSaved = true → st'.regs r = st.regs r) ∧
      st'.regs .rsp = st.regs .rsp + 8#64 := by
  have hd : st.regs .rdi + DispKind.zero.toBV64 = st.regs .rdi := BitVec.add_zero _
  have hs1 : st.regs .rsi + DispKind.zero.toBV64 = st.regs .rsi := BitVec.add_zero _
  have hs2 : st.regs .rdx + DispKind.zero.toBV64 = st.regs .rdx := BitVec.add_zero _
  have hbase := simd_xor32_bytes_eq_scalar_loop .rdi .rsi .rdx .zero
    ⟨by decide, fun _ => by decide⟩ ⟨by decide, fun _ => by decide⟩ ⟨by decide, fun _ => by decide⟩
    [] [0xc3] st hnh hpc (by rw [hd, hs1]; exact hno1) (by rw [hd, hs2]; exact hno2)
  rcases hbase with ⟨st5, hex5, hmem5, hregs5, hnh5, hpc5, _, _⟩
  simp only [List.nil_append] at hex5
  dsimp only at hmem5 ⊢
  rw [hd, hs1, hs2] at hmem5
  rw [← avx2Xor32KernelBytes_eq_encoded] at hex5
  have hex6 := execSuperopt_add avx2Xor32KernelBytes 5 1 st st5 hex5
  have hdecRet : decodeSuperoptAt avx2Xor32KernelBytes 19 = some (.linked (.base .ret), 20) := rfl
  have hpc19 : st5.pc = 19 := hpc5
  have hstepRet : stepSuperopt avx2Xor32KernelBytes st5 = some (stepBaseInst .ret st5 20) := by
    unfold stepSuperopt; rw [hnh5, hpc19, hdecRet]; rfl
  refine ⟨stepBaseInst .ret st5 20, ?_, rfl, ?_, ?_, ?_⟩
  · rw [show (6 : Nat) = 5 + 1 from rfl, hex6, execSuperopt_step _ 0 _ _ hnh5 hstepRet]; rfl
  · intro addr; exact hmem5 addr
  · intro r hcs
    have hne : r ≠ .rsp := by cases r <;> simp_all [Gpr.isCalleeSaved]
    simp [stepBaseInst, updateReg_ne _ _ hne, hregs5]
  · simp [stepBaseInst, hregs5]

/-- End-to-end concrete theorem on the exact 20 raw machine bytes `avx2Add32x8KernelBytes`! -/
theorem avx2Add32x8Kernel_end_to_end_sound
    (st : SuperoptState) (hnh : st.halted = false) (hpc : st.pc = 0)
    (hno1 : NoForwardOverlap32 (st.regs .rdi) (st.regs .rsi))
    (hno2 : NoForwardOverlap32 (st.regs .rdi) (st.regs .rdx)) :
    let wScalar := (evalStoreWorldStmt [] scalarAdd32x8Stmt
      (initSlotEnv (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) 8#64) { mem := st.mem }).2
    ∃ st', execSuperopt avx2Add32x8KernelBytes 6 st = some st' ∧
      st'.halted = true ∧
      (∀ addr : BitVec 64, st'.mem addr = wScalar.mem addr) ∧
      (∀ r : Gpr, r.isCalleeSaved = true → st'.regs r = st.regs r) ∧
      st'.regs .rsp = st.regs .rsp + 8#64 := by
  have hd : st.regs .rdi + DispKind.zero.toBV64 = st.regs .rdi := BitVec.add_zero _
  have hs1 : st.regs .rsi + DispKind.zero.toBV64 = st.regs .rsi := BitVec.add_zero _
  have hs2 : st.regs .rdx + DispKind.zero.toBV64 = st.regs .rdx := BitVec.add_zero _
  have hbase := simd_add32_8x_eq_scalar_lanes .rdi .rsi .rdx .zero
    ⟨by decide, fun _ => by decide⟩ ⟨by decide, fun _ => by decide⟩ ⟨by decide, fun _ => by decide⟩
    [] [0xc3] st hnh hpc (by rw [hd, hs1]; exact hno1) (by rw [hd, hs2]; exact hno2)
  rcases hbase with ⟨st5, hex5, hmem5, hregs5, hnh5, hpc5, _, _⟩
  simp only [List.nil_append] at hex5
  dsimp only at hmem5 ⊢
  rw [hd, hs1, hs2] at hmem5
  rw [← avx2Add32x8KernelBytes_eq_encoded] at hex5
  have hex6 := execSuperopt_add avx2Add32x8KernelBytes 5 1 st st5 hex5
  have hdecRet : decodeSuperoptAt avx2Add32x8KernelBytes 19 = some (.linked (.base .ret), 20) := rfl
  have hpc19 : st5.pc = 19 := hpc5
  have hstepRet : stepSuperopt avx2Add32x8KernelBytes st5 = some (stepBaseInst .ret st5 20) := by
    unfold stepSuperopt; rw [hnh5, hpc19, hdecRet]; rfl
  refine ⟨stepBaseInst .ret st5 20, ?_, rfl, ?_, ?_, ?_⟩
  · rw [show (6 : Nat) = 5 + 1 from rfl, hex6, execSuperopt_step _ 0 _ _ hnh5 hstepRet]; rfl
  · intro addr; exact hmem5 addr
  · intro r hcs
    have hne : r ≠ .rsp := by cases r <;> simp_all [Gpr.isCalleeSaved]
    simp [stepBaseInst, updateReg_ne _ _ hne, hregs5]
  · simp [stepBaseInst, hregs5]

/-! ============================================================================
    SECTION 6: Fail-Closed Negative Controls (Buggy VEX Opcodes & Tampered Streams)
    ============================================================================ -/

/-- Exact byte-sequence validator matching a raw byte stream against an expected `SuperoptInst` list. -/
def validateSuperoptSeq : List SuperoptInst → List UInt8 → Bool
  | [], [] => true
  | i :: is, bs =>
    match decodeSuperoptPrefix bs with
    | some (decI, len) => decI == i && validateSuperoptSeq is (bs.drop len)
    | none => false
  | _, _ => false

/-- Positive sanity check: exact 20-byte `avx2Xor32KernelBytes` validates cleanly! -/
theorem pos_ctrl_avx2Xor32Kernel_validates :
    validateSuperoptSeq
      [.vmovdquLoad .ymm0 .rsi .zero,
       .vmovdquLoad .ymm1 .rdx .zero,
       .vpxor .ymm0 .ymm0 .ymm1,
       .vmovdquStore .rdi .zero .ymm0,
       .vzeroupper,
       .linked (.base .ret)]
      avx2Xor32KernelBytes = true := rfl

/-- Negative Control 1: buggy/unsupported VEX opcode `0xEB` (`vpor`) rejected fail-closed! -/
theorem neg_ctrl_bad_vex_opcode_vpor_rejected :
    decodeSuperoptPrefix [0xc5, 0xfd, 0xeb, 0xc1] = none := rfl

/-- Negative Control 2: corrupt 1-bit flipped VEX opcode `0xEE` rejected fail-closed! -/
theorem neg_ctrl_bad_vex_opcode_corrupt_rejected :
    decodeSuperoptPrefix [0xc5, 0xfd, 0xee, 0xc1] = none := rfl

/-- Negative Control 3: 128-bit VEX (`L=0`: `0xC5 0xF9 0xEF 0xC1` instead of 256-bit `L=1` `0xFD`) rejected! -/
theorem neg_ctrl_vex_128bit_L0_rejected :
    decodeSuperoptPrefix [0xc5, 0xf9, 0xef, 0xc1] = none := rfl

/-- Negative Control 4: 3-byte VEX `0xC4` with wrong opcode map `mmmmm = 0x02` (`0F38`) rejected! -/
theorem neg_ctrl_bad_vex3_map_rejected :
    decodeSuperoptPrefix [0xc4, 0xc2, 0x7d, 0xef, 0xc1] = none := rfl

/-- Negative Control 5: wrong opcode (`vpaddd` `0xFE` substituted for `vpxor` `0xEF` in XOR kernel)
rejected fail-closed by `validateSuperoptSeq`! -/
theorem neg_ctrl_tampered_avx2_xor_to_add_rejected :
    validateSuperoptSeq
      [.vmovdquLoad .ymm0 .rsi .zero,
       .vmovdquLoad .ymm1 .rdx .zero,
       .vpxor .ymm0 .ymm0 .ymm1,
       .vmovdquStore .rdi .zero .ymm0,
       .vzeroupper,
       .linked (.base .ret)]
      avx2Add32x8KernelBytes = false := rfl

end X86_64RegAllocSuperoptSem
