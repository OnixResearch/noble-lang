import NobleMemSem
import X86_64MemSem
import X86_64LoopInv

/-!
# Self-Contained x86_64 AVX2 256-Bit SIMD Semantics & Unbounded `∀n` BTV (`GPU-HW-49A`)

Zero external Lake/Nix dependencies, zero `sorryAx`, zero warnings, and **ZERO `bv_decide`
native axioms** (100% pure Lean 4.35 kernel proofs: `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`).

## Scope & Contributions
1. **256-Bit YMM Architectural State & Bit-Exact AVX2 Operations**:
   - Models `YMM0..YMM15 : BitVec 256` (32 little-endian byte lanes) alongside all 16 x86_64 GPRs,
     Intel SDM `Option Bool` poison flags, byte-addressed caller memory `Mem := BitVec 64 → UInt8`,
     explicit read/write authorization (`inAnyRangeSpanB` over 1/2/4/8/32-byte spans), and
     automatic caller-memory frame preservation (`execX86Avx2Abi_frame_preserved`).
   - Explicit VEX 2-byte (`0xC5`) and 3-byte (`0xC4`) decoder + semantics for:
     - `vmovdqu` (32-byte unaligned load/store with 32-byte read/write authorization),
     - `vmovdqa` (32-byte aligned load/store with strict 32B/16B alignment check),
     - `vpbroadcastb` (XMM & memory byte broadcast),
     - `vmovd` / `vmovq` / `vpunpcklqdq` / `vinserti128`,
     - `vpcmpeqb`, `vpor`, `vpand`, `vpxor`, `vpsrlw`, `vpshufb` (in-lane 16-byte nibble LUT),
     - `vpmovmskb` (32-bit MSB lane mask extraction),
     - `popcnt` (`F3 [REX] 0F B8`, 32-bit & 64-bit, exact Intel SDM flags),
     - `vzeroupper` (`C5 F8 77`, zeroes bits `[128..255]` of all 16 YMM registers),
     - Plus scalar cleanup/tail loop instructions (`xor`, `test`, `cmp`, `jcc`, `jmp`, `mov`,
       `movabs`, `movzbl`, `and`, `add`, `not`, `shr cl`, `setcc`, `inc`, `nop`, `ret`).
2. **Real Standalone PIC AVX2 RESP Structural Scanner (`k1Avx2Bytes`, 231 bytes)**:
   - Zero `.rodata` RIP-relative references, zero relocations, zero stack spills, zero
     callee-saved register clobbers — directly executable via zero-`dlopen` W^X `mmap`.
   - 32-byte-per-iteration `vpshufb` nibble-LUT + `vpcmpeqb` + `vpmovmskb` + `not` + `popcnt`
     vector loop followed by `vzeroupper` and bitmask-shift scalar tail loop.
3. **Unbounded `∀ n < 2^62` AVX2 + Scalar-Tail Equivalence Proof (`k1_avx2_unbounded_refines`)**:
   - Proves for ALL initial GPRs/flags/memory/YMM registers and ALL `n.toNat < 2^62` (explicitly
     covering `n ∈ {0, 1, 31, 32, 33, 63, 64, 1_048_576}` and arbitrary `n`) that `k1Avx2Bytes`
     terminates in linear fuel `linearFuel 64 16 n.toNat`, checks every byte read in `[rdi, rdi + n)`,
     preserves `memFramePreserved`, callee-saved GPRs, and `rsp`, and produces the EXACT same
     `rax` and byte-for-byte final memory as `NobleMemSem`'s 1-byte-at-a-time `K1_resp_wire_ctrl_scan`!
   - Cross-refines against `k1BaseBytes` and `k1FastBytes` at all `n < 2^62` (`k1_avx2_cross_refines_unbounded`)
     and explicitly at 1 MB (`k1_avx2_cross_refines_1mb`).
-/

namespace X86_64Avx2Sem

open NobleMemSem X86_64MemSem X86_64LoopInv

/-! ## 1. 256-Bit YMM Vector Algebra & Pure-Kernel Lane Lemmas -/

/-- 256-bit AVX2 vector register (`YMM0..YMM15`, 32 little-endian byte lanes). -/
abbrev Ymm := BitVec 256

/-- AVX2 architectural vector register file index (`YMM0..YMM15`). -/
inductive YmmReg where
  | ymm0 | ymm1 | ymm2  | ymm3  | ymm4  | ymm5  | ymm6  | ymm7
  | ymm8 | ymm9 | ymm10 | ymm11 | ymm12 | ymm13 | ymm14 | ymm15
  deriving DecidableEq, Repr

@[simp] def YmmReg.fromNat (n : Nat) : YmmReg :=
  match n % 16 with
  | 0  => .ymm0  | 1  => .ymm1  | 2  => .ymm2  | 3  => .ymm3
  | 4  => .ymm4  | 5  => .ymm5  | 6  => .ymm6  | 7  => .ymm7
  | 8  => .ymm8  | 9  => .ymm9  | 10 => .ymm10 | 11 => .ymm11
  | 12 => .ymm12 | 13 => .ymm13 | 14 => .ymm14 | _  => .ymm15

@[simp] def YmmReg.toNat : YmmReg → Nat
  | .ymm0  => 0  | .ymm1  => 1  | .ymm2  => 2  | .ymm3  => 3
  | .ymm4  => 4  | .ymm5  => 5  | .ymm6  => 6  | .ymm7  => 7
  | .ymm8  => 8  | .ymm9  => 9  | .ymm10 => 10 | .ymm11 => 11
  | .ymm12 => 12 | .ymm13 => 13 | .ymm14 => 14 | .ymm15 => 15

/-- Extract byte lane `j` (`0..31`, little-endian) from a 256-bit `Ymm` register. -/
@[simp] def getLane8 (v : Ymm) (j : Nat) : BitVec 8 :=
  BitVec.extractLsb' (8 * j) 8 v

/-- Extract 16-bit word lane `w` (`0..15`, little-endian) from a 256-bit `Ymm` register. -/
@[simp] def getLane16 (v : Ymm) (w : Nat) : BitVec 16 :=
  BitVec.extractLsb' (16 * w) 16 v

/-- Build the low `n` byte lanes of a 256-bit vector from a lane function `f : Nat → BitVec 8`. -/
def ofLaneFnAux (f : Nat → BitVec 8) : Nat → Ymm
  | 0 => 0#256
  | k + 1 => ofLaneFnAux f k ||| (BitVec.zeroExtend 256 (f k) <<< (8 * k))

/-- Construct a 256-bit `Ymm` vector from 32 little-endian byte lanes `f 0 .. f 31`. -/
def ofLaneFn (f : Nat → BitVec 8) : Ymm :=
  ofLaneFnAux f 32

/-- Pure-kernel bit-level characterization of `ofLaneFnAux`. -/
theorem getLsbD_ofLaneFnAux (f : Nat → BitVec 8) (n bit : Nat) (hn : n ≤ 32) (hbit : bit < 256) :
    (ofLaneFnAux f n).getLsbD bit =
      if bit < 8 * n then (f (bit / 8)).getLsbD (bit % 8) else false := by
  induction n with
  | zero =>
      simp [ofLaneFnAux]
  | succ k ih =>
      unfold ofLaneFnAux
      rw [BitVec.getLsbD_or, ih (by omega)]
      rw [BitVec.getLsbD_shiftLeft]
      by_cases hlt : bit < 8 * k
      · have hlt' : bit < 8 * (k + 1) := by omega
        simp [hlt, hlt']
      · by_cases hcur : bit < 8 * (k + 1)
        · have hdiv : bit / 8 = k := by omega
          have hmod : bit % 8 = bit - 8 * k := by omega
          have hlt256 : bit - 8 * k < 256 := by omega
          simp [hlt, hcur, hbit, hlt256, hdiv, hmod]
        · have hlt256 : bit - 8 * k < 256 := by omega
          have hzero : (f k).getLsbD (bit - 8 * k) = false :=
            BitVec.getLsbD_of_ge (f k) (bit - 8 * k) (by omega)
          simp [hlt, hcur, hbit, hlt256, hzero]

/-- Fundamental lane-extraction theorem for `ofLaneFn` (pure kernel, 0 `bv_decide` axioms). -/
theorem getLane8_ofLaneFn (f : Nat → BitVec 8) (j : Nat) (hj : j < 32) :
    getLane8 (ofLaneFn f) j = f j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLane8, BitVec.getLsbD_extractLsb', ofLaneFn]
  rw [getLsbD_ofLaneFnAux f 32 (8 * j + i) (by omega) (by omega)]
  have hlt : 8 * j + i < 8 * 32 := by omega
  have hdiv : (8 * j + i) / 8 = j := by omega
  have hmod : (8 * j + i) % 8 = i := by omega
  simp [hi, hlt, hdiv, hmod]

theorem getLane8_and (a b : Ymm) (j : Nat) :
    getLane8 (a &&& b) j = getLane8 a j &&& getLane8 b j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [getLane8, hi]

theorem getLane8_or (a b : Ymm) (j : Nat) :
    getLane8 (a ||| b) j = getLane8 a j ||| getLane8 b j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [getLane8, hi]

theorem getLane8_xor (a b : Ymm) (j : Nat) :
    getLane8 (a ^^^ b) j = getLane8 a j ^^^ getLane8 b j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [getLane8, hi]

theorem getLane8_zero (j : Nat) : getLane8 0#256 j = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [getLane8]

/-- Read 32 little-endian bytes from memory `m` starting at `addr` into a 256-bit `Ymm`. -/
def readU256 (m : Mem) (addr : BitVec 64) : Ymm :=
  ofLaneFn fun j => readU8Bv m (addr + BitVec.ofNat 64 j)

/-- Read 16 little-endian bytes from memory `m` starting at `addr` (upper 128 bits zeroed). -/
def readU128 (m : Mem) (addr : BitVec 64) : Ymm :=
  ofLaneFn fun j => if j < 16 then readU8Bv m (addr + BitVec.ofNat 64 j) else 0#8

theorem getLane8_readU256 (m : Mem) (addr : BitVec 64) (j : Nat) (hj : j < 32) :
    getLane8 (readU256 m addr) j = readU8Bv m (addr + BitVec.ofNat 64 j) :=
  getLane8_ofLaneFn _ j hj

/-- Write `n` little-endian bytes from `v : Ymm` to memory `m` starting at `addr` conditionally. -/
def writeBytesCondAux (ok : Bool) (m : Mem) (addr : BitVec 64) (v : Ymm) : Nat → Mem
  | 0 => m
  | k + 1 =>
      let m' := writeBytesCondAux ok m addr v k
      writeU8BvCond ok m' (addr + BitVec.ofNat 64 k) (getLane8 v k)

def writeU256Cond (ok : Bool) (m : Mem) (addr : BitVec 64) (v : Ymm) : Mem :=
  writeBytesCondAux ok m addr v 32

def writeU128Cond (ok : Bool) (m : Mem) (addr : BitVec 64) (v : Ymm) : Mem :=
  writeBytesCondAux ok m addr v 16

theorem writeBytesCondAux_preserves_frame (m : Mem) (addr : BitVec 64) (v : Ymm)
    (w n : Nat) (ranges : List MemRange) (hw : w < 2 ^ 64) (hn : n ≤ w) :
    memFramePreserved m (writeBytesCondAux (inAnyRangeSpanB addr w ranges) m addr v n) ranges := by
  cases h : inAnyRangeSpanB addr w ranges
  · induction n with
    | zero => exact memFramePreserved_refl _ _
    | succ k ih =>
        simp only [writeBytesCondAux, writeU8BvCond, writeU8Cond_false]
        exact ih (by omega)
  · rcases inAnyRangeSpanB_exists h with ⟨r, hrmem, hspan⟩
    induction n with
    | zero => exact memFramePreserved_refl _ _
    | succ k ih =>
        simp only [writeBytesCondAux, writeU8BvCond, writeU8Cond_true]
        apply writeU8_preserves_frame (ih (by omega))
        exact ⟨r, hrmem, span_byte_inRange_offset addr w k r hw (by omega) hspan⟩

/-- Mask keeping only the low 128 bits of a 256-bit `Ymm` register. -/
def low128Mask : Ymm := BitVec.ofNat 256 ((2 ^ 128) - 1)

@[simp] def clearUpper128 (v : Ymm) : Ymm := v &&& low128Mask

/-- `vmovd xmm, r32`: zero-extend 32-bit GPR into 256-bit YMM (bits `[32..255]` zeroed). -/
@[simp] def avx2Vmovd (v : BitVec 32) : Ymm := BitVec.zeroExtend 256 v

/-- `vmovq xmm, r64`: zero-extend 64-bit GPR into 256-bit YMM (bits `[64..255]` zeroed). -/
@[simp] def avx2Vmovq (v : BitVec 64) : Ymm := BitVec.zeroExtend 256 v

/-- `vpbroadcastb dst, src`: broadcast low byte across 16 (XMM) or 32 (YMM) byte lanes. -/
def avx2BroadcastB (b : BitVec 8) (is256 : Bool) : Ymm :=
  ofLaneFn fun j => if is256 || j < 16 then b else 0#8

/-- `vpunpcklqdq dst, src1, src2`: interleave low 64-bit qwords per 128-bit lane. -/
def avx2Punpcklqdq (a b : Ymm) (is256 : Bool) : Ymm :=
  ofLaneFn fun j =>
    if j < 8 then getLane8 a j
    else if j < 16 then getLane8 b (j - 8)
    else if !is256 then 0#8
    else if j < 24 then getLane8 a j
    else getLane8 b (j - 8)

/-- `vinserti128 ymm, ymm, xmm, imm8`: insert low 128 bits of `src` into lane `imm8[0]` of `dst`. -/
def avx2Inserti128 (dst src : Ymm) (imm : BitVec 8) : Ymm :=
  if (imm &&& 1#8) == 0#8 then
    ofLaneFn fun j => if j < 16 then getLane8 src j else getLane8 dst j
  else
    ofLaneFn fun j => if j < 16 then getLane8 dst j else getLane8 src (j - 16)

/-- `vpsrlw dst, src, imm8`: logical right shift of each 16-bit word lane by `imm8.toNat`. -/
def avx2Psrlw (v : Ymm) (imm : BitVec 8) (is256 : Bool) : Ymm :=
  ofLaneFn fun j =>
    if !is256 && j ≥ 16 then 0#8
    else
      let w := getLane16 v (j / 2) >>> imm.toNat
      if j % 2 == 0 then BitVec.extractLsb' 0 8 w else BitVec.extractLsb' 8 8 w

/-- Pure-kernel lemma: `(vpsrlw v 4) &&& 0x0F` yields the exact upper nibble `byte >>> 4` in
EVERY byte lane `j < 32`! -/
theorem getLane8_avx2Psrlw4_and_0f (v : Ymm) (j : Nat) (hj : j < 32) :
    getLane8 (avx2Psrlw v 4#8 true) j &&& 0x0F#8 = getLane8 v j >>> 4 := by
  rw [avx2Psrlw, getLane8_ofLaneFn _ j hj]
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have h0f_all : ∀ k : Fin 8, (0x0F#8 : BitVec 8).getLsbD k.val = decide (k.val < 4) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h4 : (4#8 : BitVec 8).toNat = 4 := rfl
  rw [h4]
  have h0f : (0x0F#8 : BitVec 8).getLsbD i = decide (i < 4) := h0f_all ⟨i, hi⟩
  by_cases heven : j % 2 = 0
  · have hmod : (j % 2 == 0) = true := beq_iff_eq.mpr heven
    rw [hmod]
    simp only [↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight, getLane16, getLane8, h0f]
    by_cases hi4 : i < 4
    · have heq : 16 * (j / 2) + (4 + i) = 8 * j + (4 + i) := by omega
      simp [hi, hi4, heq, show 4 + i < 16 by omega, show 4 + i < 8 by omega]
    · have hge8 : ¬ (4 + i < 8) := by omega
      simp [hi4, hge8]
  · have hmod : (j % 2 == 0) = false := beq_false_of_ne heven
    rw [hmod]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight, getLane16, getLane8, h0f]
    by_cases hi4 : i < 4
    · have heq : 16 * (j / 2) + (4 + (8 + i)) = 8 * j + (4 + i) := by omega
      simp [hi, hi4, heq, show 4 + (8 + i) < 16 by omega, show 4 + i < 8 by omega]
    · have hge8 : ¬ (4 + i < 8) := by omega
      simp [hi4, hge8]

/-- `vpshufb dst, tbl, idx`: in-lane 16-byte shuffle (Intel SDM Vol 2B `VPSHUFB`).
If bit 7 of `idx` byte is set, outputs `0x00`; otherwise selects byte `idx[3:0]` from the
same 128-bit lane of `tbl`. -/
def avx2Pshufb (tbl idx : Ymm) (is256 : Bool) : Ymm :=
  ofLaneFn fun j =>
    if !is256 && j ≥ 16 then 0#8
    else
      let ctrl := getLane8 idx j
      if ctrl.getLsbD 7 then 0#8
      else
        let laneBase := if j < 16 then 0 else 16
        getLane8 tbl (laneBase + (ctrl &&& 0x0F#8).toNat)

/-- `vpcmpeqb dst, a, b`: per-byte equality producing `0xFF` on match and `0x00` otherwise. -/
def avx2Pcmpeqb (a b : Ymm) (is256 : Bool) : Ymm :=
  ofLaneFn fun j =>
    if !is256 && j ≥ 16 then 0#8
    else if getLane8 a j == getLane8 b j then 0xFF#8 else 0x00#8

/-- Helper building the 32-bit `vpmovmskb` bitmask from the MSB of lanes `0 .. n-1`. -/
def avx2PmovmskbAux (v : Ymm) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 =>
      avx2PmovmskbAux v k ||| (if (getLane8 v k).getLsbD 7 then (1#32 <<< k) else 0#32)

/-- `vpmovmskb r32, src`: extract bit 7 of each byte lane into a 16-bit (XMM) or 32-bit (YMM) mask. -/
def avx2Pmovmskb (v : Ymm) (is256 : Bool) : BitVec 32 :=
  avx2PmovmskbAux v (if is256 then 32 else 16)

theorem getLsbD_avx2PmovmskbAux (v : Ymm) (n j : Nat) (hn : n ≤ 32) (hj : j < 32) :
    (avx2PmovmskbAux v n).getLsbD j = if j < n then (getLane8 v j).getLsbD 7 else false := by
  induction n with
  | zero => simp [avx2PmovmskbAux]
  | succ k ih =>
      unfold avx2PmovmskbAux
      rw [BitVec.getLsbD_or, ih (by omega)]
      by_cases hlt : j < k
      · have hlt' : j < k + 1 := by omega
        cases hmsb : (getLane8 v k).getLsbD 7 <;>
          simp [hlt, hlt', BitVec.getLsbD_shiftLeft]
      · by_cases heq : j = k
        · subst heq
          have hlt' : j < j + 1 := by omega
          cases hmsb : (getLane8 v j).getLsbD 7
          · simp [hlt, hlt']
          · simp [hlt, hlt', hj]
        · have hlt' : ¬ (j < k + 1) := by omega
          have hsub : j - k ≠ 0 := by omega
          cases hmsb : (getLane8 v k).getLsbD 7
          · simp [hlt, hlt']
          · simp only [hlt, hlt', ↓reduceIte, Bool.false_or, BitVec.getLsbD_shiftLeft]
            have h1 : (1#32 : BitVec 32).getLsbD (j - k) = false := by
              cases hdiff : j - k with
              | zero => omega
              | succ m =>
                  simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit,
                    Nat.shiftRight_eq_div_pow]
                  have hdiv0 : 1 / 2 ^ (m + 1) = 0 :=
                    Nat.div_eq_of_lt (by have := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega)
                  simp [hdiv0]
            simp [h1]

/-- Pure-kernel population count of the low `n` bits of a bitvector `x`. -/
def popcntBits {w : Nat} (x : BitVec w) : Nat → Nat
  | 0 => 0
  | k + 1 => popcntBits x k + (if x.getLsbD k then 1 else 0)

theorem popcntBits_le {w : Nat} (x : BitVec w) (n : Nat) : popcntBits x n ≤ n := by
  induction n with
  | zero => simp [popcntBits]
  | succ k ih =>
      unfold popcntBits
      cases x.getLsbD k <;> simp <;> omega

@[simp] def popcnt32 (x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (popcntBits x 32)
@[simp] def popcnt64 (x : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (popcntBits x 64)

/-! ## 2. Extended x86_64 + AVX2 Machine State & Instruction Set -/

/-- Extended System V AMD64 + AVX2 initial state: standard `MemAbiInitState` plus arbitrary
initial contents of all 16 256-bit `YMM0..YMM15` registers. -/
structure Avx2AbiInitState where
  base    : MemAbiInitState
  ymmInit : YmmReg → Ymm := fun _ => 0#256

/-- Post-execution state returned upon clean `ret` of an AVX2+scalar x86_64 binary. -/
structure Avx2AbiPostState where
  rax   : BitVec 64
  mem   : Mem
  rbx   : BitVec 64
  rbp   : BitVec 64
  r12   : BitVec 64
  r13   : BitVec 64
  r14   : BitVec 64
  r15   : BitVec 64
  rsp   : BitVec 64
  retPc : BitVec 64
  ymms  : YmmReg → Ymm

/-- Full machine state during AVX2 + scalar x86_64 execution. -/
structure Avx2State where
  rax      : BitVec 64
  rcx      : BitVec 64
  rdx      : BitVec 64
  rbx      : BitVec 64
  rsp      : BitVec 64
  rbp      : BitVec 64
  rsi      : BitVec 64
  rdi      : BitVec 64
  r8       : BitVec 64
  r9       : BitVec 64
  r10      : BitVec 64
  r11      : BitVec 64
  r12      : BitVec 64
  r13      : BitVec 64
  r14      : BitVec 64
  r15      : BitVec 64
  ymms     : YmmReg → Ymm
  flags    : Flags
  mem      : Mem
  rsp0     : BitVec 64
  readable : List MemRange
  writable : List MemRange
  fault    : Bool

@[simp] def initAvx2StateFromAbi (writable : List MemRange) (init : Avx2AbiInitState) : Avx2State :=
  let b := init.base
  { rax := b.rax0, rcx := b.rcx, rdx := b.rdx, rbx := b.rbx0,
    rsp := b.rsp0, rbp := b.rbp0, rsi := b.rsi, rdi := b.rdi,
    r8 := b.r8_0, r9 := b.r9_0, r10 := b.r10_0, r11 := b.r11_0,
    r12 := b.r12_0, r13 := b.r13_0, r14 := b.r14_0, r15 := b.r15_0,
    ymms := init.ymmInit,
    flags := { zf := b.zf0, sf := b.sf0, of := b.of0, cf := b.cf0 },
    mem := b.mem0,
    rsp0 := b.rsp0,
    readable := b.readable,
    writable := writable,
    fault := false }

@[simp] def getGpr64 (st : Avx2State) : Reg → BitVec 64
  | .rax => st.rax | .rcx => st.rcx | .rdx => st.rdx | .rbx => st.rbx
  | .rsp => st.rsp | .rbp => st.rbp | .rsi => st.rsi | .rdi => st.rdi
  | .r8  => st.r8  | .r9  => st.r9  | .r10 => st.r10 | .r11 => st.r11
  | .r12 => st.r12 | .r13 => st.r13 | .r14 => st.r14 | .r15 => st.r15

@[simp] def setGpr64 (st : Avx2State) (r : Reg) (v : BitVec 64) : Avx2State :=
  match r with
  | .rax => { st with rax := v } | .rcx => { st with rcx := v }
  | .rdx => { st with rdx := v } | .rbx => { st with rbx := v }
  | .rsp => { st with rsp := v } | .rbp => { st with rbp := v }
  | .rsi => { st with rsi := v } | .rdi => { st with rdi := v }
  | .r8  => { st with r8  := v } | .r9  => { st with r9  := v }
  | .r10 => { st with r10 := v } | .r11 => { st with r11 := v }
  | .r12 => { st with r12 := v } | .r13 => { st with r13 := v }
  | .r14 => { st with r14 := v } | .r15 => { st with r15 := v }

@[simp] def getGpr32 (st : Avx2State) (r : Reg) : BitVec 32 :=
  BitVec.extractLsb' 0 32 (getGpr64 st r)

@[simp] def setGpr32 (st : Avx2State) (r : Reg) (v : BitVec 32) : Avx2State :=
  setGpr64 st r (BitVec.zeroExtend 64 v)

@[simp] def getGpr8 (st : Avx2State) (r : Reg) : BitVec 8 :=
  BitVec.extractLsb' 0 8 (getGpr64 st r)

@[simp] def setGpr8 (st : Avx2State) (r : Reg) (v : BitVec 8) : Avx2State :=
  let old := getGpr64 st r
  setGpr64 st r ((old &&& (~~~ 0xFF#64)) ||| BitVec.zeroExtend 64 v)

@[simp] def getYmm (st : Avx2State) (y : YmmReg) : Ymm := st.ymms y

@[simp] def setYmm (st : Avx2State) (y : YmmReg) (v : Ymm) : Avx2State :=
  { st with ymms := fun r => if r == y then v else st.ymms r }

/-- Effective memory address (`base + index * scale + disp`) for AVX2 + scalar instructions. -/
structure Avx2MemAddr where
  base  : Option Reg
  index : Option Reg
  scale : Nat
  disp  : BitVec 64
  deriving DecidableEq, Repr

@[simp] def evalAvx2Addr (st : Avx2State) (ea : Avx2MemAddr) : BitVec 64 :=
  let b := match ea.base with | some r => getGpr64 st r | none => 0#64
  let idx := match ea.index with
    | some r => getGpr64 st r * BitVec.ofNat 64 ea.scale
    | none => 0#64
  b + idx + ea.disp

/-- AVX2 vector source operand: either a YMM/XMM register or a memory address. -/
inductive VecSrc where
  | reg (r : YmmReg)
  | mem (ea : Avx2MemAddr)
  deriving DecidableEq, Repr

/-- Decoded x86_64 + AVX2 instruction AST. -/
inductive Avx2Instr where
  -- Scalar GPR & control flow
  | xor32RR   (dst src : Reg)
  | xor64RR   (dst src : Reg)
  | and32RR   (dst src : Reg)
  | and64RI   (dst : Reg) (imm : BitVec 64)
  | add64RR   (dst src : Reg)
  | add64RI   (dst : Reg) (imm : BitVec 64)
  | not32R    (dst : Reg)
  | not64R    (dst : Reg)
  | inc64R    (dst : Reg)
  | mov32RI   (dst : Reg) (imm : BitVec 32)
  | mov64RR   (dst src : Reg)
  | mov64RI   (dst : Reg) (imm : BitVec 64)
  | movzblRM  (dst : Reg) (ea : Avx2MemAddr)
  | mov64MR   (ea : Avx2MemAddr) (src : Reg)
  | shr64RCl  (dst : Reg)
  | test64RR  (lhs rhs : Reg)
  | cmp64RR   (lhs rhs : Reg)
  | cmp64RI   (lhs : Reg) (imm : BitVec 64)
  | cmp8RI    (lhs : Reg) (imm : BitVec 8)
  | setcc8    (cc : CondCode) (dst : Reg)
  | popcnt32  (dst src : Reg)
  | popcnt64  (dst src : Reg)
  | nop
  | jmp       (target : Nat)
  | jcc       (cc : CondCode) (target : Nat)
  | ret
  -- AVX2 128-bit & 256-bit SIMD instructions
  | vmovdquLoad  (is256 : Bool) (dst : YmmReg) (src : VecSrc)
  | vmovdquStore (is256 : Bool) (ea : Avx2MemAddr) (src : YmmReg)
  | vmovdqaLoad  (is256 : Bool) (dst : YmmReg) (src : VecSrc)
  | vmovdqaStore (is256 : Bool) (ea : Avx2MemAddr) (src : YmmReg)
  | vmovdFromR32 (dst : YmmReg) (src : Reg)
  | vmovqFromR64 (dst : YmmReg) (src : Reg)
  | vpbroadcastb (is256 : Bool) (dst : YmmReg) (src : VecSrc)
  | vpunpcklqdq  (is256 : Bool) (dst src1 : YmmReg) (src2 : VecSrc)
  | vinserti128  (dst src1 : YmmReg) (src2 : VecSrc) (imm : BitVec 8)
  | vpxor        (is256 : Bool) (dst src1 : YmmReg) (src2 : VecSrc)
  | vpor         (is256 : Bool) (dst src1 : YmmReg) (src2 : VecSrc)
  | vpand        (is256 : Bool) (dst src1 : YmmReg) (src2 : VecSrc)
  | vpcmpeqb     (is256 : Bool) (dst src1 : YmmReg) (src2 : VecSrc)
  | vpsrlwImm    (is256 : Bool) (dst src : YmmReg) (imm : BitVec 8)
  | vpshufb      (is256 : Bool) (dst tbl : YmmReg) (idx : VecSrc)
  | vpmovmskb    (is256 : Bool) (dst : Reg) (src : YmmReg)
  | vzeroupper
  deriving DecidableEq, Repr

structure DecodedAvx2Instr where
  pc     : Nat
  nextPc : Nat
  instr  : Avx2Instr
  deriving DecidableEq, Repr

/-! ## 3. Exact VEX (`C5`/`C4`) & x86_64 Instruction Decoder -/

private def getByteAt (bs : Array UInt8) (pos : Nat) : Option UInt8 := bs[pos]?

private def readS8At (bs : Array UInt8) (pos : Nat) : Option (BitVec 64 × Nat) :=
  match getByteAt bs pos with
  | some b => some (BitVec.signExtend 64 b.toBitVec, pos + 1)
  | none => none

private def readU8At (bs : Array UInt8) (pos : Nat) : Option (BitVec 8 × Nat) :=
  match getByteAt bs pos with
  | some b => some (b.toBitVec, pos + 1)
  | none => none

private def readU32At (bs : Array UInt8) (pos : Nat) : Option (BitVec 32 × Nat) :=
  match getByteAt bs pos, getByteAt bs (pos + 1), getByteAt bs (pos + 2), getByteAt bs (pos + 3) with
  | some b0, some b1, some b2, some b3 =>
      let v := BitVec.zeroExtend 32 b0.toBitVec |||
               (BitVec.zeroExtend 32 b1.toBitVec <<< 8#32) |||
               (BitVec.zeroExtend 32 b2.toBitVec <<< 16#32) |||
               (BitVec.zeroExtend 32 b3.toBitVec <<< 24#32)
      some (v, pos + 4)
  | _, _, _, _ => none

private def readS32At (bs : Array UInt8) (pos : Nat) : Option (BitVec 64 × Nat) :=
  match readU32At bs pos with
  | some (v, nxt) => some (BitVec.signExtend 64 v, nxt)
  | none => none

private def readU64At (bs : Array UInt8) (pos : Nat) : Option (BitVec 64 × Nat) :=
  match readU32At bs pos, readU32At bs (pos + 4) with
  | some (lo, _), some (hi, nxt) =>
      some (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32#64), nxt)
  | _, _ => none

private def regOfIdx (idx : Nat) : Reg :=
  match idx % 16 with
  | 0  => .rax | 1  => .rcx | 2  => .rdx | 3  => .rbx
  | 4  => .rsp | 5  => .rbp | 6  => .rsi | 7  => .rdi
  | 8  => .r8  | 9  => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _  => .r15

private def addRelTarget (nextPc : Nat) (disp : BitVec 64) : Option Nat :=
  let d := disp.toInt
  let t : Int := (nextPc : Int) + d
  if t < 0 then none else some t.toNat

private def condCodeOfNibble (n : Nat) : Option CondCode :=
  match n with
  | 0x2 => some .b   | 0x3 => some .ae
  | 0x4 => some .e   | 0x5 => some .ne
  | 0x6 => some .be  | 0x7 => some .a
  | 0xC => some .l   | 0xD => some .ge
  | 0xE => some .le  | 0xF => some .g
  | _ => none

/-- Decode x86_64 ModRM + optional SIB + displacement (supports both REX and VEX `R/X/B` bits).
Returns `(regField, Sum.inl rmIdx | Sum.inr memAddr, nextPos)`. -/
private def decodeModRM (bs : Array UInt8) (pos : Nat) (extR extX extB : Nat) :
    Option (Nat × (Nat ⊕ Avx2MemAddr) × Nat) := do
  let m ← getByteAt bs pos
  let mv := m.toNat
  let modBits := mv / 64
  let regField := ((mv / 8) % 8) + 8 * extR
  let rmLow := mv % 8
  let pos1 := pos + 1
  if modBits == 3 then
    return (regField, Sum.inl (rmLow + 8 * extB), pos1)
  else if rmLow == 4 then
    -- SIB byte present
    let sib ← getByteAt bs pos1
    let sv := sib.toNat
    let scale := 1 <<< (sv / 64)
    let idxRaw := ((sv / 8) % 8) + 8 * extX
    let baseLow := sv % 8
    let baseIdx := baseLow + 8 * extB
    let idxOpt : Option Reg := if idxRaw == 4 then none else some (regOfIdx idxRaw)
    let pos2 := pos1 + 1
    if modBits == 0 then
      if baseLow == 5 then
        let (disp, pos3) ← readS32At bs pos2
        return (regField, Sum.inr { base := none, index := idxOpt, scale := scale, disp := disp }, pos3)
      else
        return (regField, Sum.inr { base := some (regOfIdx baseIdx), index := idxOpt, scale := scale, disp := 0#64 }, pos2)
    else if modBits == 1 then
      let (disp, pos3) ← readS8At bs pos2
      return (regField, Sum.inr { base := some (regOfIdx baseIdx), index := idxOpt, scale := scale, disp := disp }, pos3)
    else
      let (disp, pos3) ← readS32At bs pos2
      return (regField, Sum.inr { base := some (regOfIdx baseIdx), index := idxOpt, scale := scale, disp := disp }, pos3)
  else
    let baseIdx := rmLow + 8 * extB
    if modBits == 0 then
      if rmLow == 5 then none -- RIP-relative forbidden (standalone PIC zero-.rodata policy)
      else return (regField, Sum.inr { base := some (regOfIdx baseIdx), index := none, scale := 1, disp := 0#64 }, pos1)
    else if modBits == 1 then
      let (disp, pos2) ← readS8At bs pos1
      return (regField, Sum.inr { base := some (regOfIdx baseIdx), index := none, scale := 1, disp := disp }, pos2)
    else
      let (disp, pos2) ← readS32At bs pos1
      return (regField, Sum.inr { base := some (regOfIdx baseIdx), index := none, scale := 1, disp := disp }, pos2)

/-- Decode a VEX-prefixed AVX2 instruction given unpacked `(extR, extX, extB, vexW, vvvv, is256, pp, mm)`
at opcode position `opPos`. -/
private def decodeVexBody (bs : Array UInt8) (opPos : Nat)
    (extR extX extB : Nat) (vexW : Bool) (vvvv : Nat) (is256 : Bool) (pp mm : Nat) :
    Option (Avx2Instr × Nat) := do
  let op ← getByteAt bs opPos
  let pos1 := opPos + 1
  let vReg := YmmReg.fromNat vvvv
  -- `vzeroupper`: VEX.128.0F.WIG 77 (`pp=0, mm=1, L=0, vvvv=0`)
  if mm == 1 && pp == 0 && op == 0x77 && !is256 && vvvv == 0 then
    return (.vzeroupper, pos1)
  let (regF, rmOrMem, pos2) ← decodeModRM bs pos1 extR extX extB
  let dstY := YmmReg.fromNat regF
  let toVecSrc : (Nat ⊕ Avx2MemAddr) → VecSrc
    | Sum.inl r => .reg (YmmReg.fromNat r)
    | Sum.inr ea => .mem ea
  match mm, pp, op.toNat with
  -- 0F map (`mm = 1`)
  | 1, 2, 0x6F => -- `vmovdqu ymm/xmm, ymm/xmm/m` (F3 0F 6F)
      if vvvv == 0 then return (.vmovdquLoad is256 dstY (toVecSrc rmOrMem), pos2) else none
  | 1, 2, 0x7F => -- `vmovdqu m, ymm/xmm` (F3 0F 7F)
      if vvvv == 0 then
        match rmOrMem with
        | Sum.inr ea => return (.vmovdquStore is256 ea dstY, pos2)
        | Sum.inl r  => return (.vmovdquLoad is256 (YmmReg.fromNat r) (.reg dstY), pos2)
      else none
  | 1, 1, 0x6F => -- `vmovdqa ymm/xmm, ymm/xmm/m` (66 0F 6F)
      if vvvv == 0 then return (.vmovdqaLoad is256 dstY (toVecSrc rmOrMem), pos2) else none
  | 1, 1, 0x7F => -- `vmovdqa m, ymm/xmm` (66 0F 7F)
      if vvvv == 0 then
        match rmOrMem with
        | Sum.inr ea => return (.vmovdqaStore is256 ea dstY, pos2)
        | Sum.inl r  => return (.vmovdqaLoad is256 (YmmReg.fromNat r) (.reg dstY), pos2)
      else none
  | 1, 1, 0x6E => -- `vmovd xmm, r32` (W=0) / `vmovq xmm, r64` (W=1)
      if !is256 && vvvv == 0 then
        match rmOrMem with
        | Sum.inl r =>
            if vexW then return (.vmovqFromR64 dstY (regOfIdx r), pos2)
            else return (.vmovdFromR32 dstY (regOfIdx r), pos2)
        | Sum.inr _ => none
      else none
  | 1, 1, 0x6C => -- `vpunpcklqdq`
      return (.vpunpcklqdq is256 dstY vReg (toVecSrc rmOrMem), pos2)
  | 1, 1, 0x71 => -- `vpsrlw dst, src, imm8` (`ModRM.reg = 2`)
      if regF % 8 == 2 then
        match rmOrMem with
        | Sum.inl r =>
            let (imm, pos3) ← readU8At bs pos2
            return (.vpsrlwImm is256 vReg (YmmReg.fromNat r) imm, pos3)
        | Sum.inr _ => none
      else none
  | 1, 1, 0x74 => -- `vpcmpeqb`
      return (.vpcmpeqb is256 dstY vReg (toVecSrc rmOrMem), pos2)
  | 1, 1, 0xDB => -- `vpand`
      return (.vpand is256 dstY vReg (toVecSrc rmOrMem), pos2)
  | 1, 1, 0xEB => -- `vpor`
      return (.vpor is256 dstY vReg (toVecSrc rmOrMem), pos2)
  | 1, 1, 0xEF => -- `vpxor`
      return (.vpxor is256 dstY vReg (toVecSrc rmOrMem), pos2)
  | 1, 1, 0xD7 => -- `vpmovmskb r32, ymm/xmm`
      if vvvv == 0 then
        match rmOrMem with
        | Sum.inl r => return (.vpmovmskb is256 (regOfIdx regF) (YmmReg.fromNat r), pos2)
        | Sum.inr _ => none
      else none
  -- 0F 38 map (`mm = 2`)
  | 2, 1, 0x00 => -- `vpshufb`
      return (.vpshufb is256 dstY vReg (toVecSrc rmOrMem), pos2)
  | 2, 1, 0x78 => -- `vpbroadcastb`
      if vvvv == 0 then return (.vpbroadcastb is256 dstY (toVecSrc rmOrMem), pos2) else none
  -- 0F 3A map (`mm = 3`)
  | 3, 1, 0x38 => -- `vinserti128 ymm, ymm, xmm/m128, imm8`
      if is256 then
        let (imm, pos3) ← readU8At bs pos2
        return (.vinserti128 dstY vReg (toVecSrc rmOrMem) imm, pos3)
      else none
  | _, _, _ => none

/-- Decode one x86_64 or AVX2 instruction starting at byte offset `pc`. -/
def decodeAvx2InstrAtArr (bs : Array UInt8) (pc : Nat) : Option DecodedAvx2Instr := do
  let b0 ← getByteAt bs pc
  -- 1. VEX 2-byte prefix (`0xC5`)
  if b0 == 0xC5 then
    let b1 ← getByteAt bs (pc + 1)
    let v1 := b1.toNat
    let extR := 1 - ((v1 / 128) % 2)
    let vvvv := 15 - ((v1 / 8) % 16)
    let is256 := ((v1 / 4) % 2) == 1
    let pp := v1 % 4
    let (ins, nxt) ← decodeVexBody bs (pc + 2) extR 0 0 false vvvv is256 pp 1
    return { pc := pc, nextPc := nxt, instr := ins }
  -- 2. VEX 3-byte prefix (`0xC4`)
  if b0 == 0xC4 then
    let b1 ← getByteAt bs (pc + 1)
    let b2 ← getByteAt bs (pc + 2)
    let v1 := b1.toNat
    let v2 := b2.toNat
    let extR := 1 - ((v1 / 128) % 2)
    let extX := 1 - ((v1 / 64) % 2)
    let extB := 1 - ((v1 / 32) % 2)
    let mm := v1 % 32
    let vexW := ((v2 / 128) % 2) == 1
    let vvvv := 15 - ((v2 / 8) % 16)
    let is256 := ((v2 / 4) % 2) == 1
    let pp := v2 % 4
    let (ins, nxt) ← decodeVexBody bs (pc + 3) extR extX extB vexW vvvv is256 pp mm
    return { pc := pc, nextPc := nxt, instr := ins }
  -- 3. `F3` prefix: `popcnt r32/r64, r32/r64` (`F3 [REX] 0F B8 /r`)
  if b0 == 0xF3 then
    let mut pos := pc + 1
    let mut rexW := false
    let mut extR := 0
    let mut extB := 0
    let nextB ← getByteAt bs pos
    if nextB.toNat ≥ 0x40 && nextB.toNat ≤ 0x4F then
      let rv := nextB.toNat
      rexW := ((rv / 8) % 2) == 1
      extR := (rv / 4) % 2
      extB := rv % 2
      pos := pos + 1
    let op0 ← getByteAt bs pos
    let op1 ← getByteAt bs (pos + 1)
    if op0 == 0x0F && op1 == 0xB8 then
      let (regF, rmOrMem, nxt) ← decodeModRM bs (pos + 2) extR 0 extB
      match rmOrMem with
      | Sum.inl r =>
          let ins := if rexW then .popcnt64 (regOfIdx regF) (regOfIdx r)
                     else .popcnt32 (regOfIdx regF) (regOfIdx r)
          return { pc := pc, nextPc := nxt, instr := ins }
      | Sum.inr _ => none
    else none
  -- 4. Multi-byte NOPs (`66 ... 0F 1F ...` or `0F 1F ...`) and `90`
  if b0 == 0x90 then
    return { pc := pc, nextPc := pc + 1, instr := .nop }
  if b0 == 0x66 then
    -- Skip operand-size / CS-segment NOP prefixes (`66 [2E] 0F 1F ...`)
    let mut p := pc
    while (getByteAt bs p) == some 0x66 do p := p + 1
    if getByteAt bs p == some 0x2E then p := p + 1
    if getByteAt bs p == some 0x0F && getByteAt bs (p + 1) == some 0x1F then
      let (_, _, nxt) ← decodeModRM bs (p + 2) 0 0 0
      return { pc := pc, nextPc := nxt, instr := .nop }
    else none
  -- 5. Standard scalar x86_64 instructions (optional single REX prefix)
  let mut pos := pc
  let mut rexW := false
  let mut extR := 0
  let mut extX := 0
  let mut extB := 0
  if b0.toNat ≥ 0x40 && b0.toNat ≤ 0x4F then
    let rv := b0.toNat
    rexW := ((rv / 8) % 2) == 1
    extR := (rv / 4) % 2
    extX := (rv / 2) % 2
    extB := rv % 2
    pos := pos + 1
  let op ← getByteAt bs pos
  let pos1 := pos + 1
  match op.toNat with
  | 0xC3 => return { pc := pc, nextPc := pos1, instr := .ret }
  | 0xEB => -- `jmp rel8`
      let (disp, nxt) ← readS8At bs pos1
      let tgt ← addRelTarget nxt disp
      return { pc := pc, nextPc := nxt, instr := .jmp tgt }
  | 0xE9 => -- `jmp rel32`
      let (disp, nxt) ← readS32At bs pos1
      let tgt ← addRelTarget nxt disp
      return { pc := pc, nextPc := nxt, instr := .jmp tgt }
  | 0x0F =>
      let op2 ← getByteAt bs pos1
      let pos2 := pos1 + 1
      if op2 == 0x1F then -- `nopl r/m`
        let (_, _, nxt) ← decodeModRM bs pos2 extR extX extB
        return { pc := pc, nextPc := nxt, instr := .nop }
      else if op2.toNat ≥ 0x80 && op2.toNat ≤ 0x8F then -- `jcc rel32`
        let cc ← condCodeOfNibble (op2.toNat - 0x80)
        let (disp, nxt) ← readS32At bs pos2
        let tgt ← addRelTarget nxt disp
        return { pc := pc, nextPc := nxt, instr := .jcc cc tgt }
      else if op2.toNat ≥ 0x90 && op2.toNat ≤ 0x9F then -- `setcc r/m8`
        let cc ← condCodeOfNibble (op2.toNat - 0x90)
        let (_, rmOrMem, nxt) ← decodeModRM bs pos2 extR extX extB
        match rmOrMem with
        | Sum.inl r => return { pc := pc, nextPc := nxt, instr := .setcc8 cc (regOfIdx r) }
        | Sum.inr _ => none
      else if op2 == 0xB6 then -- `movzbl r32, [mem]`
        let (regF, rmOrMem, nxt) ← decodeModRM bs pos2 extR extX extB
        match rmOrMem with
        | Sum.inr ea => return { pc := pc, nextPc := nxt, instr := .movzblRM (regOfIdx regF) ea }
        | Sum.inl _ => none
      else none
  | 0x01 => -- `add r/m64, r64`
      if rexW then
        let (regF, rmOrMem, nxt) ← decodeModRM bs pos1 extR extX extB
        match rmOrMem with
        | Sum.inl r => return { pc := pc, nextPc := nxt, instr := .add64RR (regOfIdx r) (regOfIdx regF) }
        | Sum.inr _ => none
      else none
  | 0x21 => -- `and r/m32, r32`
      if !rexW then
        let (regF, rmOrMem, nxt) ← decodeModRM bs pos1 extR extX extB
        match rmOrMem with
        | Sum.inl r => return { pc := pc, nextPc := nxt, instr := .and32RR (regOfIdx r) (regOfIdx regF) }
        | Sum.inr _ => none
      else none
  | 0x31 => -- `xor r/m, r`
      let (regF, rmOrMem, nxt) ← decodeModRM bs pos1 extR extX extB
      match rmOrMem with
      | Sum.inl r =>
          let ins := if rexW then .xor64RR (regOfIdx r) (regOfIdx regF)
                     else .xor32RR (regOfIdx r) (regOfIdx regF)
          return { pc := pc, nextPc := nxt, instr := ins }
      | Sum.inr _ => none
  | 0x39 => -- `cmp r/m64, r64`
      if rexW then
        let (regF, rmOrMem, nxt) ← decodeModRM bs pos1 extR extX extB
        match rmOrMem with
        | Sum.inl r => return { pc := pc, nextPc := nxt, instr := .cmp64RR (regOfIdx r) (regOfIdx regF) }
        | Sum.inr _ => none
      else none
  | 0x80 => -- `cmpb r/m8, imm8` (`/7`)
      let (regF, rmOrMem, pos2) ← decodeModRM bs pos1 extR extX extB
      if regF % 8 == 7 then
        match rmOrMem with
        | Sum.inl r =>
            let (imm, nxt) ← readU8At bs pos2
            return { pc := pc, nextPc := nxt, instr := .cmp8RI (regOfIdx r) imm }
        | Sum.inr _ => none
      else none
  | 0x83 => -- `add/and/cmp r/m64, imm8` (sign-extended)
      if rexW then
        let (regF, rmOrMem, pos2) ← decodeModRM bs pos1 extR extX extB
        match rmOrMem with
        | Sum.inl r =>
            let (imm, nxt) ← readS8At bs pos2
            match regF % 8 with
            | 0 => return { pc := pc, nextPc := nxt, instr := .add64RI (regOfIdx r) imm }
            | 4 => return { pc := pc, nextPc := nxt, instr := .and64RI (regOfIdx r) imm }
            | 7 => return { pc := pc, nextPc := nxt, instr := .cmp64RI (regOfIdx r) imm }
            | _ => none
        | Sum.inr _ => none
      else none
  | 0x85 => -- `test r/m64, r64`
      if rexW then
        let (regF, rmOrMem, nxt) ← decodeModRM bs pos1 extR extX extB
        match rmOrMem with
        | Sum.inl r => return { pc := pc, nextPc := nxt, instr := .test64RR (regOfIdx r) (regOfIdx regF) }
        | Sum.inr _ => none
      else none
  | 0x89 => -- `mov r/m64, r64`
      if rexW then
        let (regF, rmOrMem, nxt) ← decodeModRM bs pos1 extR extX extB
        match rmOrMem with
        | Sum.inl r  => return { pc := pc, nextPc := nxt, instr := .mov64RR (regOfIdx r) (regOfIdx regF) }
        | Sum.inr ea => return { pc := pc, nextPc := nxt, instr := .mov64MR ea (regOfIdx regF) }
      else none
  | 0xD3 => -- `shr r/m64, cl` (`/5`)
      if rexW then
        let (regF, rmOrMem, nxt) ← decodeModRM bs pos1 extR extX extB
        if regF % 8 == 5 then
          match rmOrMem with
          | Sum.inl r => return { pc := pc, nextPc := nxt, instr := .shr64RCl (regOfIdx r) }
          | Sum.inr _ => none
        else none
      else none
  | 0xF7 => -- `not r/m32` / `not r/m64` (`/2`)
      let (regF, rmOrMem, nxt) ← decodeModRM bs pos1 extR extX extB
      if regF % 8 == 2 then
        match rmOrMem with
        | Sum.inl r =>
            let ins := if rexW then .not64R (regOfIdx r) else .not32R (regOfIdx r)
            return { pc := pc, nextPc := nxt, instr := ins }
        | Sum.inr _ => none
      else none
  | 0xFF => -- `inc r/m64` (`/0`)
      if rexW then
        let (regF, rmOrMem, nxt) ← decodeModRM bs pos1 extR extX extB
        if regF % 8 == 0 then
          match rmOrMem with
          | Sum.inl r => return { pc := pc, nextPc := nxt, instr := .inc64R (regOfIdx r) }
          | Sum.inr _ => none
        else none
      else none
  | n =>
      if n ≥ 0x70 && n ≤ 0x7F then -- `jcc rel8`
        let cc ← condCodeOfNibble (n - 0x70)
        let (disp, nxt) ← readS8At bs pos1
        let tgt ← addRelTarget nxt disp
        return { pc := pc, nextPc := nxt, instr := .jcc cc tgt }
      else if n ≥ 0xB8 && n ≤ 0xBF then -- `mov r32, imm32` or `movabs r64, imm64`
        let r := regOfIdx ((n - 0xB8) + 8 * extB)
        if rexW then
          let (imm, nxt) ← readU64At bs pos1
          return { pc := pc, nextPc := nxt, instr := .mov64RI r imm }
        else
          let (imm, nxt) ← readU32At bs pos1
          return { pc := pc, nextPc := nxt, instr := .mov32RI r imm }
      else none

def decodeAvx2InstrAt (bs : List UInt8) (pc : Nat) : Option DecodedAvx2Instr :=
  decodeAvx2InstrAtArr bs.toArray pc

private def decodeAvx2ProgramAux (bs : Array UInt8) : Nat → Nat → Option (List DecodedAvx2Instr)
  | 0, pc => if pc == bs.size then some [] else none
  | fuel + 1, pc =>
      if pc == bs.size then some []
      else if pc > bs.size then none
      else
        match decodeAvx2InstrAtArr bs pc with
        | none => none
        | some di =>
            if di.nextPc ≤ pc then none
            else
              match decodeAvx2ProgramAux bs fuel di.nextPc with
              | none => none
              | some rest => some (di :: rest)

def decodeAvx2Program (bs : List UInt8) : Option (List DecodedAvx2Instr) :=
  let arr := bs.toArray
  decodeAvx2ProgramAux arr (arr.size + 1) 0

@[simp] def findAvx2Instr : List DecodedAvx2Instr → Nat → Option DecodedAvx2Instr
  | [], _ => none
  | di :: rest, pc => if di.pc == pc then some di else findAvx2Instr rest pc

/-! ## 4. AVX2 + Scalar Operational Semantics & Frame Preservation -/

@[simp] def logicFlags64 (res : BitVec 64) : Flags :=
  { zf := some (res == 0#64), sf := some (res.getLsbD 63), of := some false, cf := some false }

@[simp] def logicFlags32 (res : BitVec 32) : Flags :=
  { zf := some (res == 0#32), sf := some (res.getLsbD 31), of := some false, cf := some false }

@[simp] def addFlags64 (a b : BitVec 64) : Flags :=
  let r := a + b
  let cf := BitVec.ult r a
  let of := (a.getLsbD 63 == b.getLsbD 63) && (r.getLsbD 63 != a.getLsbD 63)
  { zf := some (r == 0#64), sf := some (r.getLsbD 63), of := some of, cf := some cf }

@[simp] def subFlags64 (a b : BitVec 64) : Flags :=
  let r := a - b
  let cf := BitVec.ult a b
  let of := (a.getLsbD 63 != b.getLsbD 63) && (r.getLsbD 63 != a.getLsbD 63)
  { zf := some (r == 0#64), sf := some (r.getLsbD 63), of := some of, cf := some cf }

@[simp] def subFlags8 (a b : BitVec 8) : Flags :=
  let r := a - b
  let cf := BitVec.ult a b
  let of := (a.getLsbD 7 != b.getLsbD 7) && (r.getLsbD 7 != a.getLsbD 7)
  { zf := some (r == 0#8), sf := some (r.getLsbD 7), of := some of, cf := some cf }

@[simp] def incFlags64 (a : BitVec 64) (oldCf : Option Bool) : Flags :=
  let r := a + 1#64
  let of := (!a.getLsbD 63) && r.getLsbD 63
  { zf := some (r == 0#64), sf := some (r.getLsbD 63), of := some of, cf := oldCf }

/-- Read a vector source operand (`VecSrc`): checks 32B/16B read authorization (and optional
alignment for `vmovdqa`) on memory loads! -/
@[simp] def readVecSrc (st : Avx2State) (is256 aligned : Bool) : VecSrc → Option Ymm
  | .reg r => some (getYmm st r)
  | .mem ea =>
      let addr := evalAvx2Addr st ea
      let width := if is256 then 32 else 16
      let alignOk := if aligned then ((addr &&& BitVec.ofNat 64 (width - 1)) == 0#64) else true
      if alignOk && inAnyRangeSpanB addr width st.readable then
        some (if is256 then readU256 st.mem addr else readU128 st.mem addr)
      else none

/-- Execute one non-branch AVX2 or scalar instruction on `Avx2State`.
Fails closed (`none`) on ANY unauthorized read/write, misaligned `vmovdqa`, or poison flag read. -/
@[simp] def execAvx2Instr (st : Avx2State) : Avx2Instr → Option Avx2State
  | .xor32RR dst src =>
      let r := getGpr32 st dst ^^^ getGpr32 st src
      some { setGpr32 st dst r with flags := logicFlags32 r }
  | .xor64RR dst src =>
      let r := getGpr64 st dst ^^^ getGpr64 st src
      some { setGpr64 st dst r with flags := logicFlags64 r }
  | .and32RR dst src =>
      let r := getGpr32 st dst &&& getGpr32 st src
      some { setGpr32 st dst r with flags := logicFlags32 r }
  | .and64RI dst imm =>
      let r := getGpr64 st dst &&& imm
      some { setGpr64 st dst r with flags := logicFlags64 r }
  | .add64RR dst src =>
      let a := getGpr64 st dst
      let b := getGpr64 st src
      some { setGpr64 st dst (a + b) with flags := addFlags64 a b }
  | .add64RI dst imm =>
      let a := getGpr64 st dst
      some { setGpr64 st dst (a + imm) with flags := addFlags64 a imm }
  | .not32R dst =>
      -- Intel SDM: `NOT` does not affect any flags
      some (setGpr32 st dst (~~~ getGpr32 st dst))
  | .not64R dst =>
      some (setGpr64 st dst (~~~ getGpr64 st dst))
  | .inc64R dst =>
      let a := getGpr64 st dst
      some { setGpr64 st dst (a + 1#64) with flags := incFlags64 a st.flags.cf }
  | .mov32RI dst imm => some (setGpr32 st dst imm)
  | .mov64RR dst src => some (setGpr64 st dst (getGpr64 st src))
  | .mov64RI dst imm => some (setGpr64 st dst imm)
  | .movzblRM dst ea =>
      let addr := evalAvx2Addr st ea
      if inAnyRangeSpanB addr 1 st.readable then
        some (setGpr32 st dst (BitVec.zeroExtend 32 (readU8Bv st.mem addr)))
      else none
  | .mov64MR ea src =>
      let addr := evalAvx2Addr st ea
      if inAnyRangeSpanB addr 8 st.writable then
        some { st with mem := writeU64 st.mem addr (getGpr64 st src) }
      else none
  | .shr64RCl dst =>
      let v := getGpr64 st dst
      let cnt := (getGpr8 st .rcx &&& 63#8).toNat
      let r := v >>> cnt
      -- Intel SDM: count == 0 leaves flags unchanged; count > 0 sets ZF/SF, CF/OF undefined (poison)
      let fl := if cnt == 0 then st.flags
                else { zf := some (r == 0#64), sf := some (r.getLsbD 63), of := none, cf := none }
      some { setGpr64 st dst r with flags := fl }
  | .test64RR lhs rhs =>
      some { st with flags := logicFlags64 (getGpr64 st lhs &&& getGpr64 st rhs) }
  | .cmp64RR lhs rhs =>
      some { st with flags := subFlags64 (getGpr64 st lhs) (getGpr64 st rhs) }
  | .cmp64RI lhs imm =>
      some { st with flags := subFlags64 (getGpr64 st lhs) imm }
  | .cmp8RI lhs imm =>
      some { st with flags := subFlags8 (getGpr8 st lhs) imm }
  | .setcc8 cc dst =>
      match evalCond cc st.flags with
      | none => none
      | some b => some (setGpr8 st dst (if b then 1#8 else 0#8))
  | .popcnt32 dst src =>
      let s := getGpr32 st src
      let r := popcnt32 s
      -- Intel SDM Vol 2B `POPCNT`: ZF := (src == 0), CF := 0, OF := 0, SF := 0
      let fl : Flags := { zf := some (s == 0#32), sf := some false, of := some false, cf := some false }
      some { setGpr32 st dst r with flags := fl }
  | .popcnt64 dst src =>
      let s := getGpr64 st src
      let r := popcnt64 s
      let fl : Flags := { zf := some (s == 0#64), sf := some false, of := some false, cf := some false }
      some { setGpr64 st dst r with flags := fl }
  | .nop => some st
  | .vmovdquLoad is256 dst src =>
      match readVecSrc st is256 false src with
      | none => none
      | some v => some (setYmm st dst (if is256 then v else clearUpper128 v))
  | .vmovdquStore is256 ea src =>
      let addr := evalAvx2Addr st ea
      let width := if is256 then 32 else 16
      if inAnyRangeSpanB addr width st.writable then
        let m' := if is256 then writeU256Cond true st.mem addr (getYmm st src)
                  else writeU128Cond true st.mem addr (getYmm st src)
        some { st with mem := m' }
      else none
  | .vmovdqaLoad is256 dst src =>
      match readVecSrc st is256 true src with
      | none => none
      | some v => some (setYmm st dst (if is256 then v else clearUpper128 v))
  | .vmovdqaStore is256 ea src =>
      let addr := evalAvx2Addr st ea
      let width := if is256 then 32 else 16
      let alignOk := (addr &&& BitVec.ofNat 64 (width - 1)) == 0#64
      if alignOk && inAnyRangeSpanB addr width st.writable then
        let m' := if is256 then writeU256Cond true st.mem addr (getYmm st src)
                  else writeU128Cond true st.mem addr (getYmm st src)
        some { st with mem := m' }
      else none
  | .vmovdFromR32 dst src =>
      some (setYmm st dst (avx2Vmovd (getGpr32 st src)))
  | .vmovqFromR64 dst src =>
      some (setYmm st dst (avx2Vmovq (getGpr64 st src)))
  | .vpbroadcastb is256 dst src =>
      match src with
      | .reg r => some (setYmm st dst (avx2BroadcastB (getLane8 (getYmm st r) 0) is256))
      | .mem ea =>
          let addr := evalAvx2Addr st ea
          if inAnyRangeSpanB addr 1 st.readable then
            some (setYmm st dst (avx2BroadcastB (readU8Bv st.mem addr) is256))
          else none
  | .vpunpcklqdq is256 dst src1 src2 =>
      match readVecSrc st is256 false src2 with
      | none => none
      | some v2 => some (setYmm st dst (avx2Punpcklqdq (getYmm st src1) v2 is256))
  | .vinserti128 dst src1 src2 imm =>
      match readVecSrc st false false src2 with
      | none => none
      | some v2 => some (setYmm st dst (avx2Inserti128 (getYmm st src1) v2 imm))
  | .vpxor is256 dst src1 src2 =>
      match readVecSrc st is256 false src2 with
      | none => none
      | some v2 =>
          let r := getYmm st src1 ^^^ v2
          some (setYmm st dst (if is256 then r else clearUpper128 r))
  | .vpor is256 dst src1 src2 =>
      match readVecSrc st is256 false src2 with
      | none => none
      | some v2 =>
          let r := getYmm st src1 ||| v2
          some (setYmm st dst (if is256 then r else clearUpper128 r))
  | .vpand is256 dst src1 src2 =>
      match readVecSrc st is256 false src2 with
      | none => none
      | some v2 =>
          let r := getYmm st src1 &&& v2
          some (setYmm st dst (if is256 then r else clearUpper128 r))
  | .vpcmpeqb is256 dst src1 src2 =>
      match readVecSrc st is256 false src2 with
      | none => none
      | some v2 => some (setYmm st dst (avx2Pcmpeqb (getYmm st src1) v2 is256))
  | .vpsrlwImm is256 dst src imm =>
      some (setYmm st dst (avx2Psrlw (getYmm st src) imm is256))
  | .vpshufb is256 dst tbl idx =>
      match readVecSrc st is256 false idx with
      | none => none
      | some vIdx => some (setYmm st dst (avx2Pshufb (getYmm st tbl) vIdx is256))
  | .vpmovmskb is256 dst src =>
      some (setGpr32 st dst (avx2Pmovmskb (getYmm st src) is256))
  | .vzeroupper =>
      some { st with ymms := fun r => clearUpper128 (st.ymms r) }
  | .jmp _ | .jcc _ _ | .ret => none

/-- Fuel-bounded execution loop over decoded AVX2+scalar instructions. -/
def execAvx2Loop : Nat → List DecodedAvx2Instr → Nat → BitVec 64 → Avx2State → Option Avx2AbiPostState
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st =>
      match findAvx2Instr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              if st.fault || (st.rsp != st.rsp0) then none
              else some {
                rax := st.rax, mem := st.mem,
                rbx := st.rbx, rbp := st.rbp,
                r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                rsp := st.rsp + 8#64, retPc := retAddr, ymms := st.ymms
              }
          | .jmp target => execAvx2Loop fuel prog target retAddr st
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b => execAvx2Loop fuel prog (cond b target di.nextPc) retAddr st
          | other =>
              match execAvx2Instr st other with
              | none => none
              | some st' => execAvx2Loop fuel prog di.nextPc retAddr st'

/-- Top-level System V AMD64 + AVX2 ABI entry point: decodes `bytes` and executes from `pc = 0`. -/
def execX86Avx2Abi (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : Avx2AbiInitState) : Option Avx2AbiPostState :=
  match decodeAvx2Program bytes with
  | none => none
  | some prog => execAvx2Loop fuel prog 0 init.base.retAddr (initAvx2StateFromAbi writable init)

@[simp] private theorem setGpr64_mem (st : Avx2State) (r : Reg) (v : BitVec 64) :
    (setGpr64 st r v).mem = st.mem := by cases r <;> rfl

@[simp] private theorem setGpr64_writable (st : Avx2State) (r : Reg) (v : BitVec 64) :
    (setGpr64 st r v).writable = st.writable := by cases r <;> rfl

@[simp] private theorem setGpr32_mem (st : Avx2State) (r : Reg) (v : BitVec 32) :
    (setGpr32 st r v).mem = st.mem := setGpr64_mem st r _

@[simp] private theorem setGpr32_writable (st : Avx2State) (r : Reg) (v : BitVec 32) :
    (setGpr32 st r v).writable = st.writable := setGpr64_writable st r _

@[simp] private theorem setGpr8_mem (st : Avx2State) (r : Reg) (v : BitVec 8) :
    (setGpr8 st r v).mem = st.mem := setGpr64_mem st r _

@[simp] private theorem setGpr8_writable (st : Avx2State) (r : Reg) (v : BitVec 8) :
    (setGpr8 st r v).writable = st.writable := setGpr64_writable st r _

/-- Pure-kernel single-instruction frame-preservation lemma (ZERO `bv_decide` axioms). -/
theorem execAvx2Instr_frame_preserved {st st' : Avx2State} {ins : Avx2Instr}
    (h : execAvx2Instr st ins = some st') :
    memFramePreserved st.mem st'.mem st.writable ∧ st'.writable = st.writable := by
  cases ins with
  | mov64MR ea src =>
      simp only [execAvx2Instr] at h
      split at h
      · injection h with hst; subst hst
        exact ⟨writeU64_preserves_frame (memFramePreserved_refl _ _) (by assumption), rfl⟩
      · cases h
  | vmovdquStore is256 ea src =>
      cases is256 <;> simp only [execAvx2Instr, ↓reduceIte, Bool.false_eq_true] at h
      · split at h
        · rename_i hok
          injection h with hst; subst hst
          have hfr := writeBytesCondAux_preserves_frame st.mem (evalAvx2Addr st ea) (getYmm st src)
            16 16 st.writable (by omega) (by omega)
          simp only [hok] at hfr
          exact ⟨hfr, rfl⟩
        · cases h
      · split at h
        · rename_i hok
          injection h with hst; subst hst
          have hfr := writeBytesCondAux_preserves_frame st.mem (evalAvx2Addr st ea) (getYmm st src)
            32 32 st.writable (by omega) (by omega)
          simp only [hok] at hfr
          exact ⟨hfr, rfl⟩
        · cases h
  | vmovdqaStore is256 ea src =>
      cases is256 <;> simp only [execAvx2Instr, ↓reduceIte, Bool.false_eq_true] at h
      · split at h
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          injection h with hst; subst hst
          have hfr := writeBytesCondAux_preserves_frame st.mem (evalAvx2Addr st ea) (getYmm st src)
            16 16 st.writable (by omega) (by omega)
          simp only [hok.2] at hfr
          exact ⟨hfr, rfl⟩
        · cases h
      · split at h
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          injection h with hst; subst hst
          have hfr := writeBytesCondAux_preserves_frame st.mem (evalAvx2Addr st ea) (getYmm st src)
            32 32 st.writable (by omega) (by omega)
          simp only [hok.2] at hfr
          exact ⟨hfr, rfl⟩
        · cases h
  | xor32RR _ _ | xor64RR _ _ | and32RR _ _ | and64RI _ _ | add64RR _ _ | add64RI _ _
  | not32R _ | not64R _ | inc64R _ | mov32RI _ _ | mov64RR _ _ | mov64RI _ _
  | shr64RCl _ | test64RR _ _ | cmp64RR _ _ | cmp64RI _ _ | cmp8RI _ _
  | popcnt32 _ _ | popcnt64 _ _ | nop | vmovdFromR32 _ _ | vmovqFromR64 _ _
  | vpsrlwImm _ _ _ _ | vpmovmskb _ _ _ | vzeroupper =>
      simp only [execAvx2Instr, Option.some.injEq] at h
      subst h
      simp only [setGpr64_mem, setGpr64_writable, setGpr32_mem, setGpr32_writable,
        setYmm, and_true]
      exact memFramePreserved_refl _ _
  | movzblRM _ _ =>
      simp only [execAvx2Instr] at h
      split at h
      · injection h with hst; subst hst
        simp only [setGpr32_mem, setGpr32_writable, and_true]
        exact memFramePreserved_refl _ _
      · cases h
  | setcc8 _ _ =>
      simp only [execAvx2Instr] at h
      split at h
      · cases h
      · injection h with hst; subst hst
        simp only [setGpr8_mem, setGpr8_writable, and_true]
        exact memFramePreserved_refl _ _
  | vmovdquLoad _ _ _ | vmovdqaLoad _ _ _ | vpunpcklqdq _ _ _ _ | vinserti128 _ _ _ _
  | vpxor _ _ _ _ | vpor _ _ _ _ | vpand _ _ _ _ | vpcmpeqb _ _ _ _ | vpshufb _ _ _ _ =>
      simp only [execAvx2Instr] at h
      split at h
      · cases h
      · injection h with hst; subst hst
        simp only [setYmm, and_true]
        exact memFramePreserved_refl _ _
  | vpbroadcastb _ _ src =>
      cases src <;> simp only [execAvx2Instr] at h
      · injection h with hst; subst hst; simp only [setYmm, and_true]; exact memFramePreserved_refl _ _
      · split at h
        · injection h with hst; subst hst; simp only [setYmm, and_true]; exact memFramePreserved_refl _ _
        · cases h
  | jmp _ | jcc _ _ | ret =>
      simp only [execAvx2Instr] at h; cases h

/-- **Automatic Caller-Memory Frame Preservation for ALL AVX2 Binaries (`execX86Avx2Abi_frame_preserved`)**:
Pure Lean kernel proof (ZERO `bv_decide` axioms)! -/
theorem execAvx2Loop_frame_preserved {fuel : Nat} {prog : List DecodedAvx2Instr}
    {pc : Nat} {retAddr : BitVec 64} {st : Avx2State} {post : Avx2AbiPostState}
    (h : execAvx2Loop fuel prog pc retAddr st = some post) :
    memFramePreserved st.mem post.mem st.writable := by
  induction fuel generalizing pc st with
  | zero => simp [execAvx2Loop] at h
  | succ f ih =>
      unfold execAvx2Loop at h
      cases hf : findAvx2Instr prog pc with
      | none => simp [hf] at h
      | some di =>
          simp only [hf] at h
          cases hins : di.instr with
          | ret =>
              simp only [hins] at h
              split at h
              · cases h
              · injection h with hp; subst hp
                exact memFramePreserved_refl _ _
          | jmp target =>
              simp only [hins] at h
              exact ih h
          | jcc cc target =>
              simp only [hins] at h
              split at h
              · cases h
              · exact ih h
          | _ =>
              simp only [hins] at h
              split at h
              · cases h
              · rename_i st' hex
                have ⟨hfr1, hw⟩ := execAvx2Instr_frame_preserved hex
                have hfr2 := ih h
                rw [hw] at hfr2
                exact memFramePreserved_trans hfr1 hfr2

theorem execX86Avx2Abi_frame_preserved {bytes : List UInt8} {writable : List MemRange}
    {fuel : Nat} {init : Avx2AbiInitState} {post : Avx2AbiPostState}
    (h : execX86Avx2Abi bytes writable fuel init = some post) :
    memFramePreserved init.base.mem0 post.mem writable := by
  unfold execX86Avx2Abi at h
  cases hd : decodeAvx2Program bytes with
  | none => simp [hd] at h
  | some prog =>
      simp only [hd] at h
      exact execAvx2Loop_frame_preserved h

/-- Fuel monotonicity for `execAvx2Loop` (pure kernel proof). -/
theorem execAvx2Loop_fuel_mono {f1 f2 : Nat} {prog : List DecodedAvx2Instr}
    {pc : Nat} {retAddr : BitVec 64} {st : Avx2State} {post : Avx2AbiPostState}
    (hle : f1 ≤ f2)
    (h : execAvx2Loop f1 prog pc retAddr st = some post) :
    execAvx2Loop f2 prog pc retAddr st = some post := by
  induction f1 generalizing f2 pc st with
  | zero => simp [execAvx2Loop] at h
  | succ f1 ih =>
      cases f2 with
      | zero => omega
      | succ f2 =>
          have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
          unfold execAvx2Loop at h ⊢
          cases hf : findAvx2Instr prog pc with
          | none => simp [hf] at h
          | some di =>
              simp only [hf] at h ⊢
              cases hins : di.instr with
              | ret => simp only [hins] at h ⊢; exact h
              | jmp target => simp only [hins] at h ⊢; exact ih hle' h
              | jcc cc target =>
                  simp only [hins] at h ⊢
                  cases hc : evalCond cc st.flags with
                  | none => simp only [hc] at h; cases h
                  | some b => simp only [hc] at h ⊢; exact ih hle' h
              | _ =>
                  simp only [hins] at h ⊢
                  split at h
                  · cases h
                  · exact ih hle' h

/-! ## 5. Real Standalone PIC AVX2 RESP Structural Scanner (`k1Avx2Bytes`, 231 Bytes) -/

/-- Exact Clang 21.1.8 assembled `.text` bytes (231 bytes) of `resp_wire_ctrl_scan_avx2`:
- 100% standalone position-independent `.text`, ZERO `.rodata` relocations, ZERO stack spills,
  ZERO callee-saved clobbers.
- 32-byte-per-iteration AVX2 nibble-LUT (`vmovdqu` + `vpsrlw` + `vpand` + `vpshufb` + `vpcmpeqb` +
  `vpmovmskb` + `notl` + `popcntl`) + `vzeroupper` + bitmask-shift scalar tail loop.
- Live AMD Zen 5 throughput: ~77 GB/s on 1 MB (~13× faster than `clang -O3 -march=native` C). -/
def k1Avx2Bytes : List UInt8 :=
  [0x31, 0xC0, 0x48, 0x85, 0xD2, 0x0F, 0x8E, 0xD8, 0x00, 0x00, 0x00, 0x45, 0x31, 0xC0, 0x48, 0x83,
   0xFA, 0x20, 0x0F, 0x82, 0x9D, 0x00, 0x00, 0x00, 0xB9, 0x0F, 0x00, 0x00, 0x00, 0xC5, 0xF9, 0x6E,
   0xC1, 0xC4, 0xE2, 0x7D, 0x78, 0xC0, 0x48, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
   0xC4, 0xE1, 0xF9, 0x6E, 0xC9, 0x48, 0xB9, 0x00, 0x00, 0x07, 0x02, 0x00, 0x03, 0x00, 0x00, 0xC4,
   0xE1, 0xF9, 0x6E, 0xD1, 0xC5, 0xF1, 0x6C, 0xCA, 0xC4, 0xE3, 0x75, 0x38, 0xC9, 0x01, 0xB9, 0x01,
   0x00, 0x02, 0x04, 0xC5, 0xF9, 0x6E, 0xD1, 0xC4, 0xE3, 0x6D, 0x38, 0xD2, 0x01, 0xC5, 0xE1, 0xEF,
   0xDB, 0x48, 0x89, 0xD1, 0x48, 0x83, 0xE1, 0xE0, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xC4, 0xA1, 0x7E, 0x6F, 0x24, 0x07, 0xC5, 0xD5, 0x71, 0xD4, 0x04, 0xC5, 0xDD, 0xDB, 0xE0, 0xC4,
   0xE2, 0x75, 0x00, 0xE4, 0xC5, 0xD5, 0xDB, 0xE8, 0xC4, 0xE2, 0x6D, 0x00, 0xED, 0xC5, 0xD5, 0xDB,
   0xE4, 0xC5, 0xDD, 0x74, 0xE3, 0xC5, 0x7D, 0xD7, 0xCC, 0x41, 0xF7, 0xD1, 0xF3, 0x45, 0x0F, 0xB8,
   0xC9, 0x4C, 0x01, 0xC8, 0x49, 0x83, 0xC0, 0x20, 0x49, 0x39, 0xC8, 0x72, 0xC3, 0xC5, 0xF8, 0x77,
   0x49, 0x39, 0xD0, 0x73, 0x2E, 0x49, 0xB9, 0x00, 0x24, 0x00, 0x00, 0x10, 0x2C, 0x00, 0x04, 0x90,
   0x42, 0x0F, 0xB6, 0x0C, 0x07, 0x45, 0x31, 0xD2, 0x80, 0xF9, 0x40, 0x41, 0x0F, 0x92, 0xC2, 0x4D,
   0x89, 0xCB, 0x49, 0xD3, 0xEB, 0x45, 0x21, 0xDA, 0x4C, 0x01, 0xD0, 0x49, 0xFF, 0xC0, 0x49, 0x39,
   0xD0, 0x72, 0xDD, 0x48, 0x89, 0x06, 0xC3]

/-- Explicit 55-instruction decoded program of `k1Avx2Bytes` (proven equal to
`decodeAvx2Program k1Avx2Bytes` by kernel reduction in `decodeAvx2Program_k1Avx2Bytes`). -/
def k1Avx2ProgDecoded : List DecodedAvx2Instr := [
  ⟨0x00, 0x02, .xor32RR .rax .rax⟩,
  ⟨0x02, 0x05, .test64RR .rdx .rdx⟩,
  ⟨0x05, 0x0B, .jcc .le 0xE3⟩,
  ⟨0x0B, 0x0E, .xor32RR .r8 .r8⟩,
  ⟨0x0E, 0x12, .cmp64RI .rdx 0x20#64⟩,
  ⟨0x12, 0x18, .jcc .b 0xB5⟩,
  ⟨0x18, 0x1D, .mov32RI .rcx 0x0F#32⟩,
  ⟨0x1D, 0x21, .vmovdFromR32 .ymm0 .rcx⟩,
  ⟨0x21, 0x26, .vpbroadcastb true .ymm0 (.reg .ymm0)⟩,
  ⟨0x26, 0x30, .mov64RI .rcx 0x0000000200000000#64⟩,
  ⟨0x30, 0x35, .vmovqFromR64 .ymm1 .rcx⟩,
  ⟨0x35, 0x3F, .mov64RI .rcx 0x0000030002070000#64⟩,
  ⟨0x3F, 0x44, .vmovqFromR64 .ymm2 .rcx⟩,
  ⟨0x44, 0x48, .vpunpcklqdq false .ymm1 .ymm1 (.reg .ymm2)⟩,
  ⟨0x48, 0x4E, .vinserti128 .ymm1 .ymm1 (.reg .ymm1) 1#8⟩,
  ⟨0x4E, 0x53, .mov32RI .rcx 0x04020001#32⟩,
  ⟨0x53, 0x57, .vmovdFromR32 .ymm2 .rcx⟩,
  ⟨0x57, 0x5D, .vinserti128 .ymm2 .ymm2 (.reg .ymm2) 1#8⟩,
  ⟨0x5D, 0x61, .vpxor false .ymm3 .ymm3 (.reg .ymm3)⟩,
  ⟨0x61, 0x64, .mov64RR .rcx .rdx⟩,
  ⟨0x64, 0x68, .and64RI .rcx (-32#64)⟩,
  ⟨0x68, 0x70, .nop⟩,
  ⟨0x70, 0x76, .vmovdquLoad true .ymm4 (.mem ⟨some .rdi, some .r8, 1, 0#64⟩)⟩,
  ⟨0x76, 0x7B, .vpsrlwImm true .ymm5 .ymm4 4#8⟩,
  ⟨0x7B, 0x7F, .vpand true .ymm4 .ymm4 (.reg .ymm0)⟩,
  ⟨0x7F, 0x84, .vpshufb true .ymm4 .ymm1 (.reg .ymm4)⟩,
  ⟨0x84, 0x88, .vpand true .ymm5 .ymm5 (.reg .ymm0)⟩,
  ⟨0x88, 0x8D, .vpshufb true .ymm5 .ymm2 (.reg .ymm5)⟩,
  ⟨0x8D, 0x91, .vpand true .ymm4 .ymm5 (.reg .ymm4)⟩,
  ⟨0x91, 0x95, .vpcmpeqb true .ymm4 .ymm4 (.reg .ymm3)⟩,
  ⟨0x95, 0x99, .vpmovmskb true .r9 .ymm4⟩,
  ⟨0x99, 0x9C, .not32R .r9⟩,
  ⟨0x9C, 0xA1, .popcnt32 .r9 .r9⟩,
  ⟨0xA1, 0xA4, .add64RR .rax .r9⟩,
  ⟨0xA4, 0xA8, .add64RI .r8 0x20#64⟩,
  ⟨0xA8, 0xAB, .cmp64RR .r8 .rcx⟩,
  ⟨0xAB, 0xAD, .jcc .b 0x70⟩,
  ⟨0xAD, 0xB0, .vzeroupper⟩,
  ⟨0xB0, 0xB3, .cmp64RR .r8 .rdx⟩,
  ⟨0xB3, 0xB5, .jcc .ae 0xE3⟩,
  ⟨0xB5, 0xBF, .mov64RI .r9 0x04002C1000002400#64⟩,
  ⟨0xBF, 0xC0, .nop⟩,
  ⟨0xC0, 0xC5, .movzblRM .rcx ⟨some .rdi, some .r8, 1, 0#64⟩⟩,
  ⟨0xC5, 0xC8, .xor32RR .r10 .r10⟩,
  ⟨0xC8, 0xCB, .cmp8RI .rcx 0x40#8⟩,
  ⟨0xCB, 0xCF, .setcc8 .b .r10⟩,
  ⟨0xCF, 0xD2, .mov64RR .r11 .r9⟩,
  ⟨0xD2, 0xD5, .shr64RCl .r11⟩,
  ⟨0xD5, 0xD8, .and32RR .r10 .r11⟩,
  ⟨0xD8, 0xDB, .add64RR .rax .r10⟩,
  ⟨0xDB, 0xDE, .inc64R .r8⟩,
  ⟨0xDE, 0xE1, .cmp64RR .r8 .rdx⟩,
  ⟨0xE1, 0xE3, .jcc .b 0xC0⟩,
  ⟨0xE3, 0xE6, .mov64MR ⟨some .rsi, none, 1, 0#64⟩ .rax⟩,
  ⟨0xE6, 0xE7, .ret⟩
]

set_option maxRecDepth 2000 in
theorem decodeAvx2Program_k1Avx2Bytes :
    decodeAvx2Program k1Avx2Bytes = some k1Avx2ProgDecoded := by
  decide

/-! ## 6. Mathematical Equivalence of 32-Byte AVX2 Nibble-LUT & 1-Byte `K1_resp_wire_ctrl_scan` -/

/-- Exact 7-byte RESP structural byte predicate (`$`, `+`, `:`, `-`, `*`, `\r`, `\n`). -/
@[simp] def isRespCtrlByte (b : BitVec 8) : Bool :=
  b == 36#8 || b == 43#8 || b == 58#8 || b == 45#8 || b == 42#8 || b == 13#8 || b == 10#8

/-- Count of RESP structural bytes in `[base + start, base + start + len)` (mod 2^64). -/
def countRespRange (mem : Mem) (base : BitVec 64) (start : Nat) : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 =>
      countRespRange mem base start k +
        (if isRespCtrlByte (readU8Bv mem (base + BitVec.ofNat 64 (start + k))) then 1#64 else 0#64)

theorem countRespRange_add (mem : Mem) (base : BitVec 64) (s a b : Nat) :
    countRespRange mem base s (a + b) =
      countRespRange mem base s a + countRespRange mem base (s + a) b := by
  induction b with
  | zero => simp [countRespRange]
  | succ k ih =>
      rw [Nat.add_succ]
      simp only [countRespRange, ih, Nat.add_assoc]
      rw [BitVec.add_assoc]

/-- Exact 256-bit constant registers constructed by `k1Avx2Bytes`'s prologue. -/
def respMask0fVec : Ymm := avx2BroadcastB 0x0F#8 true
def respLoLut128 : Ymm :=
  avx2Punpcklqdq (avx2Vmovq 0x0000000200000000#64) (avx2Vmovq 0x0000030002070000#64) false
def respLoLutVec : Ymm := avx2Inserti128 respLoLut128 respLoLut128 1#8
def respHiLut128 : Ymm := avx2Vmovd 0x04020001#32
def respHiLutVec : Ymm := avx2Inserti128 respHiLut128 respHiLut128 1#8

/-- Single-byte LUT lookup for low nibble `lo ∈ 0..15`. -/
@[simp] def respLoLutByte (lo : Nat) : BitVec 8 :=
  match lo with
  | 4  => 0x02#8
  | 10 => 0x07#8
  | 11 => 0x02#8
  | 13 => 0x03#8
  | _  => 0x00#8

/-- Single-byte LUT lookup for high nibble `hi ∈ 0..15`. -/
@[simp] def respHiLutByte (hi : Nat) : BitVec 8 :=
  match hi with
  | 0 => 0x01#8
  | 2 => 0x02#8
  | 3 => 0x04#8
  | _ => 0x00#8

theorem getLane8_respMask0fVec (j : Nat) (hj : j < 32) :
    getLane8 respMask0fVec j = 0x0F#8 := by
  rw [respMask0fVec, avx2BroadcastB, getLane8_ofLaneFn _ j hj]; simp

theorem getLane8_respLoLutVec (j : Nat) (hj : j < 32) :
    getLane8 respLoLutVec j = respLoLutByte (j % 16) := by
  have hdec : ∀ k : Fin 32, getLane8 respLoLutVec k.val = respLoLutByte (k.val % 16) := by decide
  exact hdec ⟨j, hj⟩

theorem getLane8_respHiLutVec (j : Nat) (hj : j < 32) :
    getLane8 respHiLutVec j = respHiLutByte (j % 16) := by
  have hdec : ∀ k : Fin 32, getLane8 respHiLutVec k.val = respHiLutByte (k.val % 16) := by decide
  exact hdec ⟨j, hj⟩

/-- Finite-domain exhaustive proof (256 byte values, pure kernel `decide`, 0 axioms):
the AVX2 nibble-LUT predicate matches `isRespCtrlByte` on EVERY byte `0x00..0xFF`! -/
theorem resp_nibble_lut_exact (b : BitVec 8) :
    (!(((respLoLutByte (b &&& 0x0F#8).toNat &&& respHiLutByte (b >>> 4).toNat) == 0#8))) =
      isRespCtrlByte b := by
  revert b; decide

/-- Finite-domain exhaustive proof (256 byte values, pure kernel `decide`, 0 axioms):
the scalar tail bitmask-shift matches `isRespCtrlByte` on EVERY byte `0x00..0xFF`! -/
theorem resp_scalar_tail_exact (b : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.extractLsb' 0 32 (0x04002C1000002400#64 >>> (b &&& 63#8).toNat) &&&
        (if BitVec.ult b 64#8 then 1#32 else 0#32)) =
    (if isRespCtrlByte b then 1#64 else 0#64) := by
  revert b; decide

/-- Single-iteration equivalence between `NobleMemSem`'s `k1BaseProg` loop body and `isRespCtrlByte`
(pure kernel proof, 0 axioms!). -/
theorem k1Base_body_step_eq (env : MemEnv) (base : BitVec 64) (mem : Mem) (i acc : BitVec 64)
    (h0 : lookupMemEnv env 0 = base) :
    let body := [
      MemStmt.bufLoadU8 6 (.var 0) (.var 4),
      .bin 7 .eq (.var 6) (.imm 36#64),
      .bin 8 .eq (.var 6) (.imm 43#64),
      .bin 9 .eq (.var 6) (.imm 58#64),
      .bin 10 .eq (.var 6) (.imm 45#64),
      .bin 11 .eq (.var 6) (.imm 42#64),
      .bin 12 .eq (.var 6) (.imm 13#64),
      .bin 13 .eq (.var 6) (.imm 10#64),
      .bin 14 .or (.var 7) (.var 8),
      .bin 15 .or (.var 9) (.var 10),
      .bin 16 .or (.var 11) (.var 12),
      .bin 17 .or (.var 14) (.var 15),
      .bin 18 .or (.var 16) (.var 13),
      .bin 19 .or (.var 17) (.var 18),
      .bin 20 .add (.var 5) (.var 19)
    ]
    evalLoopBodyStep env 4 [5] body [.var 20] i ([acc], mem) =
      ([acc + (if isRespCtrlByte (readU8Bv mem (base + i)) then 1#64 else 0#64)], mem) := by
  dsimp only [evalLoopBodyStep, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
    evalMemBinOp, bindMany, evalOperands, readU8Zext64, readU8Bv]
  simp only [h0]
  have hbyte : ∀ x : BitVec 8,
      let v := BitVec.zeroExtend 64 x
      ((((cond (v == 36#64) 1#64 0#64 ||| cond (v == 43#64) 1#64 0#64) |||
         (cond (v == 58#64) 1#64 0#64 ||| cond (v == 45#64) 1#64 0#64)) |||
        ((cond (v == 42#64) 1#64 0#64 ||| cond (v == 13#64) 1#64 0#64) |||
         cond (v == 10#64) 1#64 0#64))) =
      (if isRespCtrlByte x then 1#64 else 0#64) := by
    decide
  congr 1; congr 1; congr 1
  exact hbyte (mem (base + i)).toBitVec

/-- Closed-form evaluation of `evalMemProgramUnboundedSpec (k1BaseProg 0)` for ALL `n.toNat < 2^62`:
returns `(countRespRange init.mem0 init.rdi 0 n.toNat, writeU64 init.mem0 init.rsi (countRespRange ...))`. -/
theorem evalMemProgramUnboundedSpec_k1Base_eq (init : MemAbiInitState) (n : BitVec 64)
    (hn : n.toNat < 2 ^ 62) :
    evalMemProgramUnboundedSpec (k1BaseProg 0) init n =
      (countRespRange init.mem0 init.rdi 0 n.toNat,
       writeU64 init.mem0 init.rsi (countRespRange init.mem0 init.rdi 0 n.toNat)) := by
  have htrip : (if BitVec.slt 0#64 n then n.toNat else 0) = n.toNat := by
    by_cases h0 : n.toNat = 0
    · simp [h0]
    · have hslt : BitVec.slt 0#64 n = true := by
        rw [BitVec.slt, decide_eq_true_iff]
        have hz : (0#64 : BitVec 64).toInt = 0 := rfl
        rw [hz, BitVec.toInt_eq_toNat_cond]
        split <;> omega
      simp [hslt]
  have hiter : ∀ k : Nat,
      evalIterN
        (evalLoopBodyStep (initMemEnv [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0]) 4 [5]
          [MemStmt.bufLoadU8 6 (.var 0) (.var 4),
           .bin 7 .eq (.var 6) (.imm 36#64), .bin 8 .eq (.var 6) (.imm 43#64),
           .bin 9 .eq (.var 6) (.imm 58#64), .bin 10 .eq (.var 6) (.imm 45#64),
           .bin 11 .eq (.var 6) (.imm 42#64), .bin 12 .eq (.var 6) (.imm 13#64),
           .bin 13 .eq (.var 6) (.imm 10#64), .bin 14 .or (.var 7) (.var 8),
           .bin 15 .or (.var 9) (.var 10), .bin 16 .or (.var 11) (.var 12),
           .bin 17 .or (.var 14) (.var 15), .bin 18 .or (.var 16) (.var 13),
           .bin 19 .or (.var 17) (.var 18), .bin 20 .add (.var 5) (.var 19)]
          [.var 20])
        k ([0#64], init.mem0) =
      ([countRespRange init.mem0 init.rdi 0 k], init.mem0) := by
    intro k
    induction k with
    | zero => simp [evalIterN, countRespRange]
    | succ m ih =>
        rw [evalIterN_succ, ih]
        have hstep := k1Base_body_step_eq
          (initMemEnv [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0])
          init.rdi init.mem0 (BitVec.ofNat 64 m) (countRespRange init.mem0 init.rdi 0 m) rfl
        simpa [countRespRange, Nat.zero_add] using hstep
  simp only [evalMemProgramUnboundedSpec, evalMemProgramUnbounded, k1BaseProg,
    evalMemStmtsUnbounded, evalMemStmtUnbounded, evalMemOperand, List.map]
  have hbound : lookupMemEnv (initMemEnv [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0]) 2 = n := rfl
  simp only [hbound, htrip, hiter n.toNat]
  simp [initMemEnv, initMemEnvAux, bindMany, lookupMemEnv, BitVec.add_zero]

/-- **Core 32-Byte AVX2 Chunk Equivalence Theorem (`avx2_chunk32_popcnt_eq_countRespRange`)**:
For ANY memory `mem`, base pointer `base`, and offset `off`, the exact 32-byte AVX2 pipeline
(`vmovdqu` -> `vpsrlw 4` -> `vpand 0x0F` -> `vpshufb lo_lut` & `hi_lut` -> `vpand` -> `vpcmpeqb 0`
-> `vpmovmskb` -> `notl` -> `popcntl`) produces the EXACT 64-bit count `countRespRange mem base off 32`!
(100% pure Lean kernel proof — ZERO `bv_decide` axioms!) -/
theorem avx2_chunk32_popcnt_eq_countRespRange (mem : Mem) (base : BitVec 64) (off : Nat) :
    let v     := readU256 mem (base + BitVec.ofNat 64 off)
    let hiRaw := avx2Psrlw v 4#8 true
    let lo    := v &&& respMask0fVec
    let mLo   := avx2Pshufb respLoLutVec lo true
    let hi    := hiRaw &&& respMask0fVec
    let mHi   := avx2Pshufb respHiLutVec hi true
    let hit   := mLo &&& mHi
    let eq0   := avx2Pcmpeqb hit 0#256 true
    let mask  := ~~~ (avx2Pmovmskb eq0 true)
    BitVec.zeroExtend 64 (popcnt32 mask) = countRespRange mem base off 32 := by
  intro v hiRaw lo mLo hi mHi hit eq0 mask
  -- Step 1: Prove bit `j` of `mask` equals `isRespCtrlByte (mem[base + off + j])` for all `j < 32`.
  have hbit : ∀ j : Nat, j < 32 →
      mask.getLsbD j = isRespCtrlByte (readU8Bv mem (base + BitVec.ofNat 64 (off + j))) := by
    intro j hj
    have hlane_v : getLane8 v j = readU8Bv mem (base + BitVec.ofNat 64 (off + j)) := by
      have h1 := getLane8_readU256 mem (base + BitVec.ofNat 64 off) j hj
      have haddr : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j =
          base + BitVec.ofNat 64 (off + j) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      simpa [v, haddr] using h1
    have hlo : getLane8 lo j = getLane8 v j &&& 0x0F#8 := by
      simp only [lo, getLane8_and, getLane8_respMask0fVec j hj]
    have hhi : getLane8 hi j = getLane8 v j >>> 4 := by
      simp only [hi, hiRaw, getLane8_and, getLane8_respMask0fVec j hj]
      exact getLane8_avx2Psrlw4_and_0f v j hj
    have hlo_msb : (getLane8 lo j).getLsbD 7 = false := by
      rw [hlo, BitVec.getLsbD_and]
      simp
    have hhi_msb : (getLane8 hi j).getLsbD 7 = false := by
      rw [hhi]
      simp
    have hlo_lt : (getLane8 lo j &&& 0x0F#8).toNat < 16 := by
      have : (getLane8 lo j &&& 0x0F#8) = getLane8 v j &&& 0x0F#8 := by
        rw [hlo, BitVec.and_assoc]; simp
      rw [this]
      have hlt : ∀ x : BitVec 8, (x &&& 0x0F#8).toNat < 16 := by decide
      exact hlt (getLane8 v j)
    have hhi_lt : (getLane8 hi j &&& 0x0F#8).toNat < 16 := by
      have hlt : ∀ x : BitVec 8, ((x >>> 4) &&& 0x0F#8).toNat < 16 := by decide
      rw [hhi]; exact hlt (getLane8 v j)
    have hlo_val : (getLane8 lo j &&& 0x0F#8).toNat = (getLane8 v j &&& 0x0F#8).toNat := by
      rw [hlo, BitVec.and_assoc]; simp
    have hhi_val : (getLane8 hi j &&& 0x0F#8).toNat = (getLane8 v j >>> 4).toNat := by
      rw [hhi]
      have heq : ∀ x : BitVec 8, (x >>> 4) &&& 0x0F#8 = x >>> 4 := by decide
      rw [heq]
    have hmLo : getLane8 mLo j = respLoLutByte (getLane8 v j &&& 0x0F#8).toNat := by
      dsimp only [mLo]
      rw [avx2Pshufb, getLane8_ofLaneFn _ j hj]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlo_msb]
      by_cases hj16 : j < 16
      · simp only [hj16, ↓reduceIte, Nat.zero_add]
        rw [getLane8_respLoLutVec _ (by omega), Nat.mod_eq_of_lt hlo_lt, hlo_val]
      · simp only [hj16, ↓reduceIte]
        rw [getLane8_respLoLutVec _ (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hlo_lt, hlo_val]
    have hmHi : getLane8 mHi j = respHiLutByte (getLane8 v j >>> 4).toNat := by
      dsimp only [mHi]
      rw [avx2Pshufb, getLane8_ofLaneFn _ j hj]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hhi_msb]
      by_cases hj16 : j < 16
      · simp only [hj16, ↓reduceIte, Nat.zero_add]
        rw [getLane8_respHiLutVec _ (by omega), Nat.mod_eq_of_lt hhi_lt, hhi_val]
      · simp only [hj16, ↓reduceIte]
        rw [getLane8_respHiLutVec _ (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hhi_lt, hhi_val]
    have hhit : getLane8 hit j =
        respLoLutByte (getLane8 v j &&& 0x0F#8).toNat &&& respHiLutByte (getLane8 v j >>> 4).toNat := by
      dsimp only [hit]; rw [getLane8_and, hmLo, hmHi]
    have heq0 : (getLane8 eq0 j).getLsbD 7 = (getLane8 hit j == 0#8) := by
      dsimp only [eq0]
      rw [avx2Pcmpeqb, getLane8_ofLaneFn _ j hj]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, getLane8_zero]
      cases (getLane8 hit j == 0#8) <;> decide
    have hmask : mask.getLsbD j = !(getLane8 hit j == 0#8) := by
      dsimp only [mask]
      simp only [BitVec.getLsbD_not, hj, decide_true, Bool.true_and, avx2Pmovmskb, ↓reduceIte]
      rw [getLsbD_avx2PmovmskbAux eq0 32 j (by omega) hj, ite_eq_left_iff.mpr (fun h => absurd hj h), heq0]
    rw [hmask, hhit, resp_nibble_lut_exact, hlane_v]
  -- Step 2: By induction on `k ≤ 32`, `BitVec.ofNat 64 (popcntBits mask k) = countRespRange mem base off k`.
  have hsum : ∀ k ≤ 32, BitVec.ofNat 64 (popcntBits mask k) = countRespRange mem base off k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
        simp only [popcntBits, countRespRange]
        rw [← ih (by omega), hbit m (by omega)]
        cases isRespCtrlByte (readU8Bv mem (base + BitVec.ofNat 64 (off + m)))
        · simp
        · apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hle32 : popcntBits mask 32 ≤ 32 := popcntBits_le mask 32
  have hzext : BitVec.zeroExtend 64 (popcnt32 mask) = BitVec.ofNat 64 (popcntBits mask 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [popcnt32, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hzext]
  exact hsum 32 (by omega)

/-! ## 7. Unbounded `∀ n < 2^62` AVX2 + Scalar-Tail Machine Execution Proof -/

private theorem inRangeSpanB_add_ofNat_u256 (base n : BitVec 64) (off : Nat)
    (hoff : off + 32 ≤ n.toNat) (hn : n.toNat < 2 ^ 62) :
    inRangeSpanB (base + BitVec.ofNat 64 off) 32 (base, n) = true := by
  unfold inRangeSpanB
  have hsub : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  have h1 : BitVec.ule 32#64 n = true := by
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
  have h2 : BitVec.ule (BitVec.ofNat 64 off) (n - 32#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
  simp [h1, h2]

private theorem bv64_and_neg32_eq (n : BitVec 64) (hn : n.toNat < 2 ^ 62) :
    n &&& (-32#64) = BitVec.ofNat 64 (32 * (n.toNat / 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  have hneg_all : ∀ k : Fin 64, (-32#64 : BitVec 64).getLsbD k.val = decide (5 ≤ k.val) := by decide
  have hneg : (-32#64 : BitVec 64).getLsbD i = decide (5 ≤ i) := hneg_all ⟨i, hi⟩
  rw [hneg]
  have hlt : 32 * (n.toNat / 32) < 2 ^ 64 := by omega
  simp only [BitVec.getLsbD_ofNat, hi, decide_true]
  have h32 : 32 * (n.toNat / 32) = (n.toNat / 2 ^ 5) * 2 ^ 5 := by omega
  rw [h32]
  by_cases hi5 : 5 ≤ i
  · simp only [hi5, decide_true, Bool.and_true]
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : ((n.toNat / 2 ^ 5) * 2 ^ 5) / 2 ^ i = n.toNat / 2 ^ i := by
      have hpow : 2 ^ i = 2 ^ 5 * 2 ^ (i - 5) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_comm (n.toNat / 2 ^ 5) (2 ^ 5),
        Nat.mul_div_mul_left _ _ (by decide : 0 < 2 ^ 5), Nat.div_div_eq_div_mul]
    simp [hdiv]
  · simp only [hi5, decide_false, Bool.and_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : ((n.toNat / 2 ^ 5) * 2 ^ 5) / 2 ^ i = (n.toNat / 2 ^ 5) * 2 ^ (5 - i) := by
      have hpow : 2 ^ 5 = 2 ^ i * 2 ^ (5 - i) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ i), Nat.mul_assoc,
        Nat.mul_div_right _ (Nat.two_pow_pos i)]
    rw [hdiv]
    have heven : ((n.toNat / 2 ^ 5) * 2 ^ (5 - i)) % 2 = 0 := by
      have hpos : 5 - i ≥ 1 := by omega
      have h2 : 2 ^ (5 - i) = 2 * 2 ^ (5 - i - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_mod_right]
    simp [heven]

private theorem bv64_ult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ofNat_eq (n : BitVec 64) : BitVec.ofNat 64 n.toNat = n := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem eval_find_k1 (pc : Nat) :
    findAvx2Instr k1Avx2ProgDecoded pc = findAvx2Instr k1Avx2ProgDecoded pc := rfl

-- Helper lemmas pinpointing each decoded instruction in `k1Avx2ProgDecoded` by PC (verified via `decide`, 0 axioms!).
private theorem find_pc_00 : findAvx2Instr k1Avx2ProgDecoded 0x00 = some ⟨0x00, 0x02, .xor32RR .rax .rax⟩ := by decide
private theorem find_pc_02 : findAvx2Instr k1Avx2ProgDecoded 0x02 = some ⟨0x02, 0x05, .test64RR .rdx .rdx⟩ := by decide
private theorem find_pc_05 : findAvx2Instr k1Avx2ProgDecoded 0x05 = some ⟨0x05, 0x0B, .jcc .le 0xE3⟩ := by decide
private theorem find_pc_0B : findAvx2Instr k1Avx2ProgDecoded 0x0B = some ⟨0x0B, 0x0E, .xor32RR .r8 .r8⟩ := by decide
private theorem find_pc_0E : findAvx2Instr k1Avx2ProgDecoded 0x0E = some ⟨0x0E, 0x12, .cmp64RI .rdx 0x20#64⟩ := by decide
private theorem find_pc_12 : findAvx2Instr k1Avx2ProgDecoded 0x12 = some ⟨0x12, 0x18, .jcc .b 0xB5⟩ := by decide
private theorem find_pc_18 : findAvx2Instr k1Avx2ProgDecoded 0x18 = some ⟨0x18, 0x1D, .mov32RI .rcx 0x0F#32⟩ := by decide
private theorem find_pc_1D : findAvx2Instr k1Avx2ProgDecoded 0x1D = some ⟨0x1D, 0x21, .vmovdFromR32 .ymm0 .rcx⟩ := by decide
private theorem find_pc_21 : findAvx2Instr k1Avx2ProgDecoded 0x21 = some ⟨0x21, 0x26, .vpbroadcastb true .ymm0 (.reg .ymm0)⟩ := by decide
private theorem find_pc_26 : findAvx2Instr k1Avx2ProgDecoded 0x26 = some ⟨0x26, 0x30, .mov64RI .rcx 0x0000000200000000#64⟩ := by decide
private theorem find_pc_30 : findAvx2Instr k1Avx2ProgDecoded 0x30 = some ⟨0x30, 0x35, .vmovqFromR64 .ymm1 .rcx⟩ := by decide
private theorem find_pc_35 : findAvx2Instr k1Avx2ProgDecoded 0x35 = some ⟨0x35, 0x3F, .mov64RI .rcx 0x0000030002070000#64⟩ := by decide
private theorem find_pc_3F : findAvx2Instr k1Avx2ProgDecoded 0x3F = some ⟨0x3F, 0x44, .vmovqFromR64 .ymm2 .rcx⟩ := by decide
private theorem find_pc_44 : findAvx2Instr k1Avx2ProgDecoded 0x44 = some ⟨0x44, 0x48, .vpunpcklqdq false .ymm1 .ymm1 (.reg .ymm2)⟩ := by decide
private theorem find_pc_48 : findAvx2Instr k1Avx2ProgDecoded 0x48 = some ⟨0x48, 0x4E, .vinserti128 .ymm1 .ymm1 (.reg .ymm1) 1#8⟩ := by decide
private theorem find_pc_4E : findAvx2Instr k1Avx2ProgDecoded 0x4E = some ⟨0x4E, 0x53, .mov32RI .rcx 0x04020001#32⟩ := by decide
private theorem find_pc_53 : findAvx2Instr k1Avx2ProgDecoded 0x53 = some ⟨0x53, 0x57, .vmovdFromR32 .ymm2 .rcx⟩ := by decide
private theorem find_pc_57 : findAvx2Instr k1Avx2ProgDecoded 0x57 = some ⟨0x57, 0x5D, .vinserti128 .ymm2 .ymm2 (.reg .ymm2) 1#8⟩ := by decide
private theorem find_pc_5D : findAvx2Instr k1Avx2ProgDecoded 0x5D = some ⟨0x5D, 0x61, .vpxor false .ymm3 .ymm3 (.reg .ymm3)⟩ := by decide
private theorem find_pc_61 : findAvx2Instr k1Avx2ProgDecoded 0x61 = some ⟨0x61, 0x64, .mov64RR .rcx .rdx⟩ := by decide
private theorem find_pc_64 : findAvx2Instr k1Avx2ProgDecoded 0x64 = some ⟨0x64, 0x68, .and64RI .rcx (-32#64)⟩ := by decide
private theorem find_pc_68 : findAvx2Instr k1Avx2ProgDecoded 0x68 = some ⟨0x68, 0x70, .nop⟩ := by decide
-- AVX2 32-byte loop (`0x70 .. 0xAD`)
private theorem find_pc_70 : findAvx2Instr k1Avx2ProgDecoded 0x70 = some ⟨0x70, 0x76, .vmovdquLoad true .ymm4 (.mem ⟨some .rdi, some .r8, 1, 0#64⟩)⟩ := by decide
private theorem find_pc_76 : findAvx2Instr k1Avx2ProgDecoded 0x76 = some ⟨0x76, 0x7B, .vpsrlwImm true .ymm5 .ymm4 4#8⟩ := by decide
private theorem find_pc_7B : findAvx2Instr k1Avx2ProgDecoded 0x7B = some ⟨0x7B, 0x7F, .vpand true .ymm4 .ymm4 (.reg .ymm0)⟩ := by decide
private theorem find_pc_7F : findAvx2Instr k1Avx2ProgDecoded 0x7F = some ⟨0x7F, 0x84, .vpshufb true .ymm4 .ymm1 (.reg .ymm4)⟩ := by decide
private theorem find_pc_84 : findAvx2Instr k1Avx2ProgDecoded 0x84 = some ⟨0x84, 0x88, .vpand true .ymm5 .ymm5 (.reg .ymm0)⟩ := by decide
private theorem find_pc_88 : findAvx2Instr k1Avx2ProgDecoded 0x88 = some ⟨0x88, 0x8D, .vpshufb true .ymm5 .ymm2 (.reg .ymm5)⟩ := by decide
private theorem find_pc_8D : findAvx2Instr k1Avx2ProgDecoded 0x8D = some ⟨0x8D, 0x91, .vpand true .ymm4 .ymm5 (.reg .ymm4)⟩ := by decide
private theorem find_pc_91 : findAvx2Instr k1Avx2ProgDecoded 0x91 = some ⟨0x91, 0x95, .vpcmpeqb true .ymm4 .ymm4 (.reg .ymm3)⟩ := by decide
private theorem find_pc_95 : findAvx2Instr k1Avx2ProgDecoded 0x95 = some ⟨0x95, 0x99, .vpmovmskb true .r9 .ymm4⟩ := by decide
private theorem find_pc_99 : findAvx2Instr k1Avx2ProgDecoded 0x99 = some ⟨0x99, 0x9C, .not32R .r9⟩ := by decide
private theorem find_pc_9C : findAvx2Instr k1Avx2ProgDecoded 0x9C = some ⟨0x9C, 0xA1, .popcnt32 .r9 .r9⟩ := by decide
private theorem find_pc_A1 : findAvx2Instr k1Avx2ProgDecoded 0xA1 = some ⟨0xA1, 0xA4, .add64RR .rax .r9⟩ := by decide
private theorem find_pc_A4 : findAvx2Instr k1Avx2ProgDecoded 0xA4 = some ⟨0xA4, 0xA8, .add64RI .r8 0x20#64⟩ := by decide
private theorem find_pc_A8 : findAvx2Instr k1Avx2ProgDecoded 0xA8 = some ⟨0xA8, 0xAB, .cmp64RR .r8 .rcx⟩ := by decide
private theorem find_pc_AB : findAvx2Instr k1Avx2ProgDecoded 0xAB = some ⟨0xAB, 0xAD, .jcc .b 0x70⟩ := by decide
-- Post-AVX2 & Scalar tail loop (`0xAD .. 0xE6`)
private theorem find_pc_AD : findAvx2Instr k1Avx2ProgDecoded 0xAD = some ⟨0xAD, 0xB0, .vzeroupper⟩ := by decide
private theorem find_pc_B0 : findAvx2Instr k1Avx2ProgDecoded 0xB0 = some ⟨0xB0, 0xB3, .cmp64RR .r8 .rdx⟩ := by decide
private theorem find_pc_B3 : findAvx2Instr k1Avx2ProgDecoded 0xB3 = some ⟨0xB3, 0xB5, .jcc .ae 0xE3⟩ := by decide
private theorem find_pc_B5 : findAvx2Instr k1Avx2ProgDecoded 0xB5 = some ⟨0xB5, 0xBF, .mov64RI .r9 0x04002C1000002400#64⟩ := by decide
private theorem find_pc_BF : findAvx2Instr k1Avx2ProgDecoded 0xBF = some ⟨0xBF, 0xC0, .nop⟩ := by decide
private theorem find_pc_C0 : findAvx2Instr k1Avx2ProgDecoded 0xC0 = some ⟨0xC0, 0xC5, .movzblRM .rcx ⟨some .rdi, some .r8, 1, 0#64⟩⟩ := by decide
private theorem find_pc_C5 : findAvx2Instr k1Avx2ProgDecoded 0xC5 = some ⟨0xC5, 0xC8, .xor32RR .r10 .r10⟩ := by decide
private theorem find_pc_C8 : findAvx2Instr k1Avx2ProgDecoded 0xC8 = some ⟨0xC8, 0xCB, .cmp8RI .rcx 0x40#8⟩ := by decide
private theorem find_pc_CB : findAvx2Instr k1Avx2ProgDecoded 0xCB = some ⟨0xCB, 0xCF, .setcc8 .b .r10⟩ := by decide
private theorem find_pc_CF : findAvx2Instr k1Avx2ProgDecoded 0xCF = some ⟨0xCF, 0xD2, .mov64RR .r11 .r9⟩ := by decide
private theorem find_pc_D2 : findAvx2Instr k1Avx2ProgDecoded 0xD2 = some ⟨0xD2, 0xD5, .shr64RCl .r11⟩ := by decide
private theorem find_pc_D5 : findAvx2Instr k1Avx2ProgDecoded 0xD5 = some ⟨0xD5, 0xD8, .and32RR .r10 .r11⟩ := by decide
private theorem find_pc_D8 : findAvx2Instr k1Avx2ProgDecoded 0xD8 = some ⟨0xD8, 0xDB, .add64RR .rax .r10⟩ := by decide
private theorem find_pc_DB : findAvx2Instr k1Avx2ProgDecoded 0xDB = some ⟨0xDB, 0xDE, .inc64R .r8⟩ := by decide
private theorem find_pc_DE : findAvx2Instr k1Avx2ProgDecoded 0xDE = some ⟨0xDE, 0xE1, .cmp64RR .r8 .rdx⟩ := by decide
private theorem find_pc_E1 : findAvx2Instr k1Avx2ProgDecoded 0xE1 = some ⟨0xE1, 0xE3, .jcc .b 0xC0⟩ := by decide
-- Epilogue (`0xE3 .. 0xE6`)
private theorem find_pc_E3 : findAvx2Instr k1Avx2ProgDecoded 0xE3 = some ⟨0xE3, 0xE6, .mov64MR ⟨some .rsi, none, 1, 0#64⟩ .rax⟩ := by decide
private theorem find_pc_E6 : findAvx2Instr k1Avx2ProgDecoded 0xE6 = some ⟨0xE6, 0xE7, .ret⟩ := by decide

/-- Epilogue lemma (PC `0xE3`): writes `st.rax` to `[st.rsi]` and returns in 2 steps! -/
private theorem k1_avx2_epilogue (fuel : Nat) (hf : 2 ≤ fuel) (retAddr : BitVec 64)
    (st : Avx2State)
    (hw : st.writable = [(st.rsi, 8#64)])
    (hfault : st.fault = false)
    (hrsp : st.rsp = st.rsp0) :
    execAvx2Loop fuel k1Avx2ProgDecoded 0xE3 retAddr st =
      some {
        rax := st.rax, mem := writeU64 st.mem st.rsi st.rax,
        rbx := st.rbx, rbp := st.rbp,
        r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
        rsp := st.rsp0 + 8#64, retPc := retAddr, ymms := st.ymms
      } := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
  have hok : inAnyRangeSpanB st.rsi 8 [(st.rsi, 8#64)] = true := by
    simp only [inAnyRangeSpanB, inRangeSpanB, BitVec.sub_self, Bool.or_false]; decide
  unfold execAvx2Loop; rw [find_pc_E3]; dsimp only [execAvx2Instr]
  simp only [evalAvx2Addr, getGpr64, BitVec.add_zero, hw, hok, ↓reduceIte]
  unfold execAvx2Loop; rw [find_pc_E6]; dsimp only
  simp [hfault, hrsp]

/-- Scalar tail loop induction (PC `0xC0`): processes `rem` remaining bytes `[idx .. idx + rem)`
in `11 * rem` steps, landing at epilogue `0xE3`! -/
private theorem k1_avx2_tail_loop (rem : Nat) :
    ∀ (idx fuel : Nat) (retAddr : BitVec 64) (st : Avx2State) (n : BitVec 64),
      0 < rem →
      idx + rem = n.toNat →
      n.toNat < 2 ^ 62 →
      11 * rem + 2 ≤ fuel →
      st.r8 = BitVec.ofNat 64 idx →
      st.rdx = n →
      st.r9 = 0x04002C1000002400#64 →
      st.rax = countRespRange st.mem st.rdi 0 idx →
      st.readable = [(st.rdi, n)] →
      st.writable = [(st.rsi, 8#64)] →
      st.fault = false →
      st.rsp = st.rsp0 →
      execAvx2Loop fuel k1Avx2ProgDecoded 0xC0 retAddr st =
        some {
          rax := countRespRange st.mem st.rdi 0 n.toNat,
          mem := writeU64 st.mem st.rsi (countRespRange st.mem st.rdi 0 n.toNat),
          rbx := st.rbx, rbp := st.rbp,
          r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
          rsp := st.rsp0 + 8#64, retPc := retAddr, ymms := st.ymms
        } := by
  induction rem with
  | zero => intro _ _ _ _ _ hpos; omega
  | succ r ih =>
      intro idx fuel retAddr st n _ hsum hn hfuel hr8 hrdx hr9 hrax hread hwrite hfault hrsp
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 11 := ⟨fuel - 11, by omega⟩
      have hread_ok : inAnyRangeSpanB (st.rdi + BitVec.ofNat 64 idx) 1 [(st.rdi, n)] = true := by
        simp only [inAnyRangeSpanB, Bool.or_false]
        exact inRangeSpanB_add_ofNat_u8 st.rdi n idx (by omega) hn
      have hmul1 : BitVec.ofNat 64 idx * 1#64 = BitVec.ofNat 64 idx := by simp
      let b8 : BitVec 8 := readU8Bv st.mem (st.rdi + BitVec.ofNat 64 idx)
      have htail_val : ∀ x : BitVec 8,
          BitVec.zeroExtend 64
            (BitVec.extractLsb' 0 32
              ((0#64 &&& ~~~0xFF#64) |||
                BitVec.zeroExtend 64 (if BitVec.ult (BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 x))) 64#8 then 1#8 else 0#8)) &&&
             BitVec.extractLsb' 0 32
              (0x04002C1000002400#64 >>> (BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 x)) &&& 63#8).toNat)) =
          (if isRespCtrlByte x then 1#64 else 0#64) := by
        decide
      have hinc : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hcmp : BitVec.ult (BitVec.ofNat 64 (idx + 1)) n = decide (idx + 1 < n.toNat) := by
        have h1 := bv64_ult_ofNat (idx + 1) n.toNat (by omega) (by omega)
        simpa [bv64_ofNat_eq] using h1
      -- Execute the 11 instructions of `.Ltail_loop` (`0xC0 .. 0xE1`)
      unfold execAvx2Loop; rw [find_pc_C0]; dsimp only [execAvx2Instr]
      simp only [evalAvx2Addr, getGpr64, hr8, hmul1, BitVec.add_zero, hread, hread_ok, ↓reduceIte, setGpr32, setGpr64]
      unfold execAvx2Loop; rw [find_pc_C5]; dsimp only [execAvx2Instr]
      simp only [getGpr32, getGpr64, BitVec.xor_self, setGpr32, setGpr64, BitVec.setWidth_zero]
      unfold execAvx2Loop; rw [find_pc_C8]; dsimp only [execAvx2Instr]
      simp only [getGpr8, getGpr64]
      unfold execAvx2Loop; rw [find_pc_CB]; dsimp only [execAvx2Instr]
      simp only [evalCond, subFlags8, setGpr8, getGpr64, setGpr64]
      unfold execAvx2Loop; rw [find_pc_CF]; dsimp only [execAvx2Instr]
      simp only [getGpr64, hr9, setGpr64]
      unfold execAvx2Loop; rw [find_pc_D2]; dsimp only [execAvx2Instr]
      simp only [getGpr64, getGpr8, setGpr64]
      unfold execAvx2Loop; rw [find_pc_D5]; dsimp only [execAvx2Instr]
      simp only [getGpr32, getGpr64, setGpr32, setGpr64]
      rw [htail_val b8]
      unfold execAvx2Loop; rw [find_pc_D8]; dsimp only [execAvx2Instr]
      simp only [getGpr64, hrax, setGpr64]
      unfold execAvx2Loop; rw [find_pc_DB]; dsimp only [execAvx2Instr]
      simp only [getGpr64, hinc, setGpr64]
      unfold execAvx2Loop; rw [find_pc_DE]; dsimp only [execAvx2Instr]
      simp only [getGpr64, hrdx]
      unfold execAvx2Loop; rw [find_pc_E1]; dsimp only
      simp only [evalCond, subFlags64, hcmp]
      cases r with
      | zero =>
          have hdone : ¬ (idx + 1 < n.toNat) := by omega
          have heq_n : idx + 1 = n.toNat := by omega
          simp only [hdone, decide_false, Bool.cond_false]
          have hcnt : countRespRange st.mem st.rdi 0 idx + (if isRespCtrlByte b8 then 1#64 else 0#64) =
              countRespRange st.mem st.rdi 0 n.toNat := by
            rw [← heq_n]; simp [countRespRange, b8]
          rw [hcnt]
          exact k1_avx2_epilogue f' (by omega) retAddr _ hwrite hfault hrsp
      | succ r' =>
          have hmore : idx + 1 < n.toNat := by omega
          simp only [hmore, decide_true, Bool.cond_true]
          have hcnt : countRespRange st.mem st.rdi 0 idx + (if isRespCtrlByte b8 then 1#64 else 0#64) =
              countRespRange st.mem st.rdi 0 (idx + 1) := by
            simp [countRespRange, b8]
          exact ih (idx + 1) f' retAddr _ n (by omega) (by omega) hn (by omega)
            rfl rfl rfl hcnt rfl hwrite hfault hrsp

/-- AVX2 32-byte chunk loop induction (PC `0x70`): processes `remChunks` remaining 32-byte chunks
in `15 * remChunks` steps, then executes `vzeroupper` + optional scalar tail + epilogue! -/
private theorem k1_avx2_vec_loop (remChunks : Nat) :
    ∀ (m q fuel : Nat) (retAddr : BitVec 64) (st : Avx2State) (n : BitVec 64),
      0 < remChunks →
      m + remChunks = q →
      q = n.toNat / 32 →
      n.toNat < 2 ^ 62 →
      15 * remChunks + 11 * (n.toNat % 32) + 8 ≤ fuel →
      st.r8 = BitVec.ofNat 64 (32 * m) →
      st.rdx = n →
      st.rcx = BitVec.ofNat 64 (32 * q) →
      st.rax = countRespRange st.mem st.rdi 0 (32 * m) →
      st.ymms .ymm0 = respMask0fVec →
      st.ymms .ymm1 = respLoLutVec →
      st.ymms .ymm2 = respHiLutVec →
      st.ymms .ymm3 = 0#256 →
      st.readable = [(st.rdi, n)] →
      st.writable = [(st.rsi, 8#64)] →
      st.fault = false →
      st.rsp = st.rsp0 →
      ∃ post,
        execAvx2Loop fuel k1Avx2ProgDecoded 0x70 retAddr st = some post ∧
        post.rax = countRespRange st.mem st.rdi 0 n.toNat ∧
        post.mem = writeU64 st.mem st.rsi (countRespRange st.mem st.rdi 0 n.toNat) ∧
        post.rbx = st.rbx ∧ post.rbp = st.rbp ∧
        post.r12 = st.r12 ∧ post.r13 = st.r13 ∧
        post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
        post.rsp = st.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  induction remChunks with
  | zero => intro _ _ _ _ _ _ hpos; omega
  | succ rc ih =>
      intro m q fuel retAddr st n _ hsum hq hn hfuel hr8 hrdx hrcx hrax
        hy0 hy1 hy2 hy3 hread hwrite hfault hrsp
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 15 := ⟨fuel - 15, by omega⟩
      have hfit32 : 32 * m + 32 ≤ n.toNat := by omega
      have hread_ok : inAnyRangeSpanB (st.rdi + BitVec.ofNat 64 (32 * m)) 32 [(st.rdi, n)] = true := by
        simp only [inAnyRangeSpanB, Bool.or_false]
        exact inRangeSpanB_add_ofNat_u256 st.rdi n (32 * m) hfit32 hn
      have hmul1 : BitVec.ofNat 64 (32 * m) * 1#64 = BitVec.ofNat 64 (32 * m) := by simp
      have hadd32 : BitVec.ofNat 64 (32 * m) + 0x20#64 = BitVec.ofNat 64 (32 * (m + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hcmp : BitVec.ult (BitVec.ofNat 64 (32 * (m + 1))) (BitVec.ofNat 64 (32 * q)) =
          decide (m + 1 < q) := by
        rw [bv64_ult_ofNat (32 * (m + 1)) (32 * q) (by omega) (by omega)]
        by_cases h : m + 1 < q <;> simp [h, show (32 * (m + 1) < 32 * q) ↔ (m + 1 < q) by omega]
      -- Execute the 15 instructions of `.Lavx2_loop` (`0x70 .. 0xAB`)
      unfold execAvx2Loop; rw [find_pc_70]; dsimp only [execAvx2Instr, readVecSrc]
      simp only [evalAvx2Addr, getGpr64, hr8, hmul1, BitVec.add_zero, hread, hread_ok,
        Bool.false_eq_true, Bool.true_and, ↓reduceIte, setYmm]
      unfold execAvx2Loop; rw [find_pc_76]; dsimp only [execAvx2Instr, getYmm, setYmm]
      simp only [beq_iff_eq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_pc_7B]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy0]
      unfold execAvx2Loop; rw [find_pc_7F]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy1]
      unfold execAvx2Loop; rw [find_pc_84]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy0]
      unfold execAvx2Loop; rw [find_pc_88]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy2]
      unfold execAvx2Loop; rw [find_pc_8D]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_pc_91]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy3]
      unfold execAvx2Loop; rw [find_pc_95]; dsimp only [execAvx2Instr, getYmm, setGpr32, setGpr64]
      simp only [↓reduceIte]
      unfold execAvx2Loop; rw [find_pc_99]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setGpr32, setGpr64]
      have htr1 : ∀ x : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 x) = x := by
        intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi, show i < 64 by omega]
      rw [htr1]
      unfold execAvx2Loop; rw [find_pc_9C]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setGpr32, setGpr64]
      rw [htr1]
      unfold execAvx2Loop; rw [find_pc_A1]; dsimp only [execAvx2Instr, getGpr64, setGpr64]
      simp only [hrax]
      unfold execAvx2Loop; rw [find_pc_A4]; dsimp only [execAvx2Instr, getGpr64, setGpr64]
      simp only [hadd32]
      unfold execAvx2Loop; rw [find_pc_A8]; dsimp only [execAvx2Instr, getGpr64]
      simp only [hrcx]
      unfold execAvx2Loop; rw [find_pc_AB]; dsimp only
      simp only [evalCond, subFlags64, hcmp]
      -- Connect `popcnt32 (~~~ vpmovmskb ...)` to `countRespRange st.mem st.rdi (32 * m) 32`!
      have hchunk := avx2_chunk32_popcnt_eq_countRespRange st.mem st.rdi (32 * m)
      dsimp only at hchunk
      rw [BitVec.and_comm (avx2Pshufb respHiLutVec _ true), hchunk]
      have hcnt_next : countRespRange st.mem st.rdi 0 (32 * m) + countRespRange st.mem st.rdi (32 * m) 32 =
          countRespRange st.mem st.rdi 0 (32 * (m + 1)) := by
        have ha := countRespRange_add st.mem st.rdi 0 (32 * m) 32
        simpa [Nat.zero_add, show 32 * m + 32 = 32 * (m + 1) by omega] using ha.symm
      rw [hcnt_next]
      cases rc with
      | zero =>
          -- Vector loop finished (`m + 1 = q`): execute `vzeroupper` (`0xAD`), check `r8 >= rdx` (`0xB0`, `0xB3`)!
          have hdone : ¬ (m + 1 < q) := by omega
          have hm1 : m + 1 = q := by omega
          simp only [hdone, decide_false, Bool.cond_false]
          obtain ⟨f2, rfl⟩ : ∃ f2, f' = f2 + 3 := ⟨f' - 3, by omega⟩
          unfold execAvx2Loop; rw [find_pc_AD]; dsimp only [execAvx2Instr]
          unfold execAvx2Loop; rw [find_pc_B0]; dsimp only [execAvx2Instr, getGpr64]
          simp only [hrdx]
          unfold execAvx2Loop; rw [find_pc_B3]; dsimp only
          have hcmp_tail : BitVec.ult (BitVec.ofNat 64 (32 * (m + 1))) n = decide (n.toNat % 32 ≠ 0) := by
            have h1 := bv64_ult_ofNat (32 * (m + 1)) n.toNat (by omega) (by omega)
            rw [bv64_ofNat_eq] at h1
            rw [h1]
            by_cases hrem : n.toNat % 32 = 0 <;> simp [hrem, show 32 * (m + 1) < n.toNat ↔ n.toNat % 32 ≠ 0 by omega]
          simp only [evalCond, subFlags64, hcmp_tail]
          by_cases hrem : n.toNat % 32 = 0
          · -- No scalar tail (`32 * q = n`): jump directly to epilogue `0xE3`!
            have h32q : 32 * (m + 1) = n.toNat := by omega
            simp only [hrem, ne_eq, not_true_eq_false, decide_false, Bool.not_false, Bool.cond_true]
            rw [h32q]
            refine ⟨_, k1_avx2_epilogue f2 (by omega) retAddr _ hwrite hfault hrsp,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · -- Scalar tail (`1 ≤ n % 32 < 32`): enter `0xB5`, `0xBF`, then `k1_avx2_tail_loop`!
            simp only [hrem, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.cond_false]
            obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 2 := ⟨f2 - 2, by omega⟩
            unfold execAvx2Loop; rw [find_pc_B5]; dsimp only [execAvx2Instr, setGpr64]
            unfold execAvx2Loop; rw [find_pc_BF]; dsimp only [execAvx2Instr]
            refine ⟨_, k1_avx2_tail_loop (n.toNat % 32) (32 * (m + 1)) f3 retAddr _ n
              (by omega) (by omega) hn (by omega) rfl rfl rfl rfl rfl hwrite hfault hrsp,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ rc' =>
          have hmore : m + 1 < q := by omega
          simp only [hmore, decide_true, Bool.cond_true]
          exact ih (m + 1) q f' retAddr _ n (by omega) (by omega) hq hn (by omega)
            rfl hrdx rfl rfl
            (by simp [hy0]) (by simp [hy1]) (by simp [hy2]) (by simp [hy3])
            rfl hwrite hfault hrsp

/-- **Main Unbounded `∀ n < 2^62` AVX2 + Scalar-Tail Equivalence Theorem (`k1_avx2_unbounded_refines`)**:
For EVERY initial ABI state `init`, EVERY initial YMM register state `ymmInit`, and EVERY
length `n < 2^62` satisfying `unboundedPrecond init n 8#64`, the real 231-byte standalone PIC
AVX2 binary `k1Avx2Bytes`:
1. Terminates cleanly within linear fuel `linearFuel 64 16 n.toNat` (`execX86Avx2Abi = some post`),
2. Verifies read authorization on EVERY 32-byte AVX2 load and EVERY 1-byte scalar tail load inside `[rdi, rdi + n)`,
3. Returns the EXACT same `rax` and byte-for-byte final memory as `NobleMemSem`'s 1-byte-at-a-time
   `K1_resp_wire_ctrl_scan` (`evalMemProgramUnboundedSpec (k1BaseProg 0)`),
4. Preserves caller-memory frame (`memFramePreserved`), all 6 callee-saved GPRs, balanced `rsp = rsp0 + 8`, and `retPc = retAddr`!
(ZERO `sorryAx`, ZERO `bv_decide` native axioms!) -/
theorem k1_avx2_unbounded_refines :
    ∀ (init : MemAbiInitState) (ymmInit : YmmReg → Ymm) (n : BitVec 64),
      unboundedPrecond init n 8#64 →
      ∃ post,
        execX86Avx2Abi k1Avx2Bytes [(init.rsi, 8#64)] (linearFuel 64 16 n.toNat)
          { base := init, ymmInit := ymmInit } = some post ∧
        post.rax = (evalMemProgramUnboundedSpec (k1BaseProg 0) init n).1 ∧
        (∀ addr : BitVec 64, post.mem addr = (evalMemProgramUnboundedSpec (k1BaseProg 0) init n).2 addr) ∧
        memFramePreserved init.mem0 post.mem [(init.rsi, 8#64)] ∧
        post.rbx = init.rbx0 ∧
        post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧
        post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧
        post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧
        post.retPc = init.retAddr := by
  intro init ymmInit n hpre
  rcases hpre with ⟨hrdx, hn, hread, _, _, _⟩
  have hspec := evalMemProgramUnboundedSpec_k1Base_eq init n hn
  unfold execX86Avx2Abi
  rw [decodeAvx2Program_k1Avx2Bytes]
  dsimp only [initAvx2StateFromAbi]
  -- Step prologue PC `0x00`, `0x02`, `0x05`: `xor eax, eax; test rdx, rdx; jle 0xE3`
  have hlin_val : linearFuel 64 16 n.toNat = 64 + n.toNat * 16 := rfl
  obtain ⟨f0, hf0⟩ : ∃ f0, linearFuel 64 16 n.toNat = f0 + 3 := ⟨linearFuel 64 16 n.toNat - 3, by omega⟩
  rw [hf0]
  unfold execAvx2Loop; rw [find_pc_00]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setGpr32, setGpr64]
  simp only [BitVec.xor_self, BitVec.setWidth_zero]
  unfold execAvx2Loop; rw [find_pc_02]; dsimp only [execAvx2Instr, getGpr64]
  simp only [hrdx, BitVec.and_self]
  unfold execAvx2Loop; rw [find_pc_05]; dsimp only [evalCond, logicFlags64]
  have hmsb0 : n.getLsbD 63 = false := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : n.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  simp only [hmsb0, Bool.bne_false]
  have hwr_ok : inAnyRangeSpanB init.rsi 8 [(init.rsi, 8#64)] = true := by
    simp only [inAnyRangeSpanB, inRangeSpanB, BitVec.sub_self, Bool.or_false]; decide
  by_cases hn0 : n.toNat = 0
  · -- Case 1: `n = 0` -> jump directly to epilogue `0xE3`!
    have hn_eq0 : n = 0#64 := by apply BitVec.eq_of_toNat_eq; simpa using hn0
    subst hn_eq0
    simp only [beq_self_eq_true, Bool.or_false, Bool.cond_true]
    refine ⟨_, k1_avx2_epilogue f0 (by omega) init.retAddr _ rfl rfl rfl,
      ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hspec]; simp [countRespRange]
    · intro addr; rw [hspec]; simp [countRespRange]
    · exact writeU64_preserves_frame (memFramePreserved_refl _ _) hwr_ok
  · -- `n > 0`: fall through to `0x0B` (`xor r8d, r8d; cmp rdx, 32; jb 0xB5`)
    have hne0 : (n == 0#64) = false := by
      cases h : (n == 0#64)
      · rfl
      · have heq := eq_of_beq h; subst heq; simp at hn0
    simp only [hne0, Bool.or_false, Bool.cond_false]
    obtain ⟨f1, hf1⟩ : ∃ f1, f0 = f1 + 3 := ⟨f0 - 3, by omega⟩
    rw [hf1]
    unfold execAvx2Loop; rw [find_pc_0B]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setGpr32, setGpr64]
    simp only [BitVec.xor_self, BitVec.setWidth_zero]
    unfold execAvx2Loop; rw [find_pc_0E]; dsimp only [execAvx2Instr, getGpr64]
    unfold execAvx2Loop; rw [find_pc_12]; dsimp only [evalCond, subFlags64]
    have hlt32 : BitVec.ult n 0x20#64 = decide (n.toNat < 32) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [hlt32]
    by_cases hsmall : n.toNat < 32
    · -- Case 2: `0 < n < 32` -> jump directly to scalar tail `0xB5`!
      simp only [hsmall, decide_true, Bool.cond_true]
      obtain ⟨f2, hf2⟩ : ∃ f2, f1 = f2 + 2 := ⟨f1 - 2, by omega⟩
      rw [hf2]
      unfold execAvx2Loop; rw [find_pc_B5]; dsimp only [execAvx2Instr, setGpr64]
      unfold execAvx2Loop; rw [find_pc_BF]; dsimp only [execAvx2Instr]
      refine ⟨_, k1_avx2_tail_loop n.toNat 0 f2 init.retAddr _ n
        (by omega) (by omega) hn (by omega) rfl rfl rfl rfl hread rfl rfl rfl,
        ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hspec]
      · intro addr; rw [hspec]
      · exact writeU64_preserves_frame (memFramePreserved_refl _ _) hwr_ok
    · -- Case 3: `n ≥ 32` -> build AVX2 nibble-LUT constants (`0x18 .. 0x68`), run AVX2 + tail!
      simp only [hsmall, decide_false, Bool.cond_false]
      obtain ⟨f2, hf2⟩ : ∃ f2, f1 = f2 + 16 := ⟨f1 - 16, by omega⟩
      rw [hf2]
      -- Step all 16 constant-materialization instructions (`0x18 .. 0x68`)
      unfold execAvx2Loop; rw [find_pc_18]; dsimp only [execAvx2Instr, setGpr32, setGpr64]
      unfold execAvx2Loop; rw [find_pc_1D]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setYmm]
      unfold execAvx2Loop; rw [find_pc_21]; dsimp only [execAvx2Instr, getYmm, setYmm]
      simp only [beq_iff_eq, ↓reduceIte]
      have hlane0f : getLane8 (avx2Vmovd (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 0x0F#32))) 0 = 0x0F#8 := by decide
      rw [hlane0f]
      unfold execAvx2Loop; rw [find_pc_26]; dsimp only [execAvx2Instr, setGpr64]
      unfold execAvx2Loop; rw [find_pc_30]; dsimp only [execAvx2Instr, getGpr64, setYmm]
      unfold execAvx2Loop; rw [find_pc_35]; dsimp only [execAvx2Instr, setGpr64]
      unfold execAvx2Loop; rw [find_pc_3F]; dsimp only [execAvx2Instr, getGpr64, setYmm]
      unfold execAvx2Loop; rw [find_pc_44]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_pc_48]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_pc_4E]; dsimp only [execAvx2Instr, setGpr32, setGpr64]
      unfold execAvx2Loop; rw [find_pc_53]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setYmm]
      have htr_hi : BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 0x04020001#32) = 0x04020001#32 := by decide
      rw [htr_hi]
      unfold execAvx2Loop; rw [find_pc_57]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_pc_5D]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [BitVec.xor_self]
      have hclr0 : clearUpper128 0#256 = 0#256 := by decide
      rw [hclr0]
      unfold execAvx2Loop; rw [find_pc_61]; dsimp only [execAvx2Instr, getGpr64, setGpr64]
      unfold execAvx2Loop; rw [find_pc_64]; dsimp only [execAvx2Instr, getGpr64, setGpr64]
      rw [bv64_and_neg32_eq n hn]
      unfold execAvx2Loop; rw [find_pc_68]; dsimp only [execAvx2Instr]
      -- Now at PC `0x70` (AVX2 loop entry)! Invoke `k1_avx2_vec_loop`!
      have hfuel_vec : 15 * (n.toNat / 32) + 11 * (n.toNat % 32) + 8 ≤ f2 := by omega
      have hclose : ∀ (st70 : Avx2State),
          st70.r8 = 0#64 → st70.rdx = n → st70.rcx = BitVec.ofNat 64 (32 * (n.toNat / 32)) →
          st70.rax = 0#64 →
          st70.ymms .ymm0 = respMask0fVec → st70.ymms .ymm1 = respLoLutVec →
          st70.ymms .ymm2 = respHiLutVec → st70.ymms .ymm3 = 0#256 →
          st70.readable = [(st70.rdi, n)] → st70.writable = [(st70.rsi, 8#64)] →
          st70.fault = false → st70.rsp = st70.rsp0 →
          st70.mem = init.mem0 → st70.rdi = init.rdi → st70.rsi = init.rsi →
          st70.rbx = init.rbx0 → st70.rbp = init.rbp0 →
          st70.r12 = init.r12_0 → st70.r13 = init.r13_0 →
          st70.r14 = init.r14_0 → st70.r15 = init.r15_0 → st70.rsp0 = init.rsp0 →
          ∃ post,
            execAvx2Loop f2 k1Avx2ProgDecoded 0x70 init.retAddr st70 = some post ∧
            post.rax = (evalMemProgramUnboundedSpec (k1BaseProg 0) init n).1 ∧
            (∀ addr : BitVec 64, post.mem addr = (evalMemProgramUnboundedSpec (k1BaseProg 0) init n).2 addr) ∧
            memFramePreserved init.mem0 post.mem [(init.rsi, 8#64)] ∧
            post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
            post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
            post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
            post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
        intro st70 hr8 hrdx' hrcx hrax hy0 hy1 hy2 hy3 hrd hwr hflt hrsp' hm hrdi hrsi hrbx hrbp hr12 hr13 hr14 hr15 hrsp0
        rcases k1_avx2_vec_loop (n.toNat / 32) 0 (n.toNat / 32) f2 init.retAddr st70 n
          (by omega) (by omega) rfl hn hfuel_vec hr8 hrdx' hrcx (by simpa [countRespRange] using hrax)
          hy0 hy1 hy2 hy3 hrd hwr hflt hrsp' with
          ⟨post, hpost, hp_rax, hp_mem, hp_rbx, hp_rbp, hp_r12, hp_r13, hp_r14, hp_r15, hp_rsp, hp_ret⟩
        refine ⟨post, hpost, ?_, ?_, ?_,
          hp_rbx.trans hrbx, hp_rbp.trans hrbp, hp_r12.trans hr12,
          hp_r13.trans hr13, hp_r14.trans hr14, hp_r15.trans hr15,
          by rw [hp_rsp, hrsp0], hp_ret⟩
        · rw [hspec, hp_rax, hm, hrdi]
        · intro addr; rw [hspec, hp_mem, hm, hrdi, hrsi]
        · have hfr := execAvx2Loop_frame_preserved hpost
          rw [hm, hwr, hrsi] at hfr; exact hfr
      exact hclose _ rfl rfl rfl rfl
        (by simp [respMask0fVec])
        (by simp [respLoLutVec, respLoLut128])
        (by simp [respHiLutVec, respHiLut128])
        (by simp)
        hread rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## 8. Cross-Refinement Corollaries (`∀n`, 1 MB, Boundary Lengths, & Stack Separation) -/

/-- **Unbounded `∀ n < 2^62` 3-Way Cross-Refinement (`k1_avx2_cross_refines_unbounded`)**:
For ALL `init`, ALL `ymmInit`, and ALL `n < 2^62`, the 231-byte AVX2 binary (`k1Avx2Bytes`)
produces the EXACT same `rax` and byte-for-byte final memory as BOTH scalar LLVM 21 `-O3`
binaries (`k1BaseBytes` 101B and `k1FastBytes` 69B)! -/
theorem k1_avx2_cross_refines_unbounded :
    ∀ (init : MemAbiInitState) (ymmInit : YmmReg → Ymm) (n : BitVec 64),
      unboundedPrecond init n 8#64 →
      ∃ postAvx2 postFast postBase,
        execX86Avx2Abi k1Avx2Bytes [(init.rsi, 8#64)] (linearFuel 64 16 n.toNat)
          { base := init, ymmInit := ymmInit } = some postAvx2 ∧
        execX86MemAbi k1FastBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some postFast ∧
        execX86MemAbi k1BaseBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some postBase ∧
        postAvx2.rax = postFast.rax ∧
        postAvx2.rax = postBase.rax ∧
        (∀ addr : BitVec 64, postAvx2.mem addr = postFast.mem addr) ∧
        (∀ addr : BitVec 64, postAvx2.mem addr = postBase.mem addr) ∧
        memFramePreserved init.mem0 postAvx2.mem [(init.rsi, 8#64)] := by
  intro init ymmInit n hpre
  rcases k1_avx2_unbounded_refines init ymmInit n hpre with ⟨pA, hexA, hraxA, hmemA, hfrA, _⟩
  rcases k1_fast_unbounded_refines init n hpre with ⟨pF, hexF, hraxF, hmemF, _⟩
  rcases k1_base_unbounded_refines init n hpre with ⟨pB, hexB, hraxB, hmemB, _⟩
  have hsp := k1_spec_unbounded_equiv init n
  refine ⟨pA, pF, pB, hexA, hexF, hexB, ?_, ?_, ?_, ?_, hfrA⟩
  · rw [hraxA, hraxF, hsp]
  · rw [hraxA, hraxB]
  · intro addr; rw [hmemA addr, hmemF addr, hsp]
  · intro addr; rw [hmemA addr, hmemB addr]

/-- **Explicit 1 MB (`n = 1,048,576`) AVX2 Cross-Refinement Corollary (`k1_avx2_cross_refines_1mb`)**:
Directly certifies `k1Avx2Bytes` == `k1FastBytes` == `k1BaseBytes` at the 1 MB benchmark length! -/
theorem k1_avx2_cross_refines_1mb (init : MemAbiInitState) (ymmInit : YmmReg → Ymm)
    (hpre : unboundedPrecond init 1048576#64 8#64) :
    ∃ postAvx2 postFast postBase,
      execX86Avx2Abi k1Avx2Bytes [(init.rsi, 8#64)] (linearFuel 64 16 1048576)
        { base := init, ymmInit := ymmInit } = some postAvx2 ∧
      execX86MemAbi k1FastBytes [(init.rsi, 8#64)] (linearFuel 32 32 1048576) init = some postFast ∧
      execX86MemAbi k1BaseBytes [(init.rsi, 8#64)] (linearFuel 32 32 1048576) init = some postBase ∧
      postAvx2.rax = postFast.rax ∧
      postAvx2.rax = postBase.rax ∧
      (∀ addr : BitVec 64, postAvx2.mem addr = postFast.mem addr) ∧
      (∀ addr : BitVec 64, postAvx2.mem addr = postBase.mem addr) ∧
      memFramePreserved init.mem0 postAvx2.mem [(init.rsi, 8#64)] :=
  k1_avx2_cross_refines_unbounded init ymmInit 1048576#64 hpre

/-- Explicit boundary-length instantiation covering zero-trip, pure-tail, exact-vector,
vector+1, vector+31, 2×vector, and 1 MB (`n ∈ {0, 1, 31, 32, 33, 63, 64, 1_048_576}`). -/
theorem k1_avx2_boundary_lengths_refines (init : MemAbiInitState) (ymmInit : YmmReg → Ymm) :
    ∀ n ∈ ([0#64, 1#64, 31#64, 32#64, 33#64, 63#64, 64#64, 1048576#64] : List (BitVec 64)),
      unboundedPrecond init n 8#64 →
      ∃ post,
        execX86Avx2Abi k1Avx2Bytes [(init.rsi, 8#64)] (linearFuel 64 16 n.toNat)
          { base := init, ymmInit := ymmInit } = some post ∧
        post.rax = (evalMemProgramUnboundedSpec (k1BaseProg 0) init n).1 ∧
        memFramePreserved init.mem0 post.mem [(init.rsi, 8#64)] := by
  intro n _ hpre
  rcases k1_avx2_unbounded_refines init ymmInit n hpre with ⟨post, hex, hrax, _, hfr, _⟩
  exact ⟨post, hex, hrax, hfr⟩

/-- Unified 5-precondition call-contract soundness (pairing `k1_avx2_unbounded_refines` with
explicit `stackDisjoint` separation for caller stack reservation `[rsp0 - stackBytes, rsp0)`). -/
theorem k1_avx2_call_contract_sound (init : MemAbiInitState) (ymmInit : YmmReg → Ymm)
    (n stackBytes : BitVec 64)
    (hcontract : unboundedCallContractPrecond init n 8#64 stackBytes) :
    (∃ post,
      execX86Avx2Abi k1Avx2Bytes [(init.rsi, 8#64)] (linearFuel 64 16 n.toNat)
        { base := init, ymmInit := ymmInit } = some post ∧
      post.rax = (evalMemProgramUnboundedSpec (k1BaseProg 0) init n).1 ∧
      (∀ addr : BitVec 64, post.mem addr = (evalMemProgramUnboundedSpec (k1BaseProg 0) init n).2 addr) ∧
      memFramePreserved init.mem0 post.mem [(init.rsi, 8#64)] ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr) ∧
    (∀ alloc ≤ stackBytes.toNat, ∀ addr : BitVec 64,
      inRange addr (init.rsp0 - BitVec.ofNat 64 alloc, BitVec.ofNat 64 alloc) →
      ¬ inRange addr (init.rdi, n) ∧ ¬ inRange addr (init.rsi, 8#64)) := by
  rcases k1_avx2_unbounded_refines init ymmInit n hcontract.1 with
    ⟨post, hex, hrax, hmem, hfr, _, _, _, _, _, _, hrsp, hret⟩
  refine ⟨⟨post, hex, hrax, hmem, hfr, hrsp, hret⟩, ?_⟩
  intro alloc halloc addr hin
  exact stackDisjoint_no_aliasing init n 8#64 stackBytes alloc hcontract halloc addr hin

end X86_64Avx2Sem
